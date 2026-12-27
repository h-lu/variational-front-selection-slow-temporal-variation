"""Check the declared numerical inputs, scope and reused byte-identical files offline."""
from __future__ import annotations

import csv
import hashlib
from importlib import metadata
import json
import math
import os
from pathlib import Path
import platform

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
NUMERICS = ("code/branches.py", "code/front.py")
TABLES = ("grids", "levels", "limits", "waves")
OUTPUTS = tuple(f"data/branch_{key}.csv" for key in TABLES)
RECORDS = ("parent-requirements.txt", "audit.txt", "comparison.txt",
           "branches.log.txt", "generated.sha256", "generators.sha256")
FIELDS = {
    "grids": "kappa T dx dt left right cut min_u max_u left_deficit last_nonlinear",
    "levels": "kappa T dx dt s d r cb position_gap speed_gap slope "
              "limiting_position_gap limiting_speed_gap",
    "limits": "kappa s d r position_gap speed_gap",
    "waves": "kappa s b B p_half residual shooting_delta spline_delta",
}
KEY_SIZE = {"grids": 4, "levels": 5, "limits": 2, "waves": 2}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint(obj):
    # One convention for compound hashes. No terminal newline.
    buf = json.dumps(obj, sort_keys=True, ensure_ascii=True, allow_nan=False,
                     separators=(",", ":")).encode("ascii")
    return hashlib.sha256(buf).hexdigest()


def manifest(path):
    rows = [line.split("  ", 1) for line in path.read_text().splitlines()]
    result = {name: digest for digest, name in rows}
    require(len(result) == len(rows), f"duplicate entry in {path.name}")
    return result


def tables():
    result = {}
    for key, name in zip(TABLES, OUTPUTS, strict=True):
        with (ROOT / name).open(encoding="ascii", newline="") as stream:
            source = csv.DictReader(stream)
            require(source.fieldnames == FIELDS[key].split(), f"columns in {key}")
            rows = [{k: float(v) for k, v in row.items()} for row in source]
        require(all(math.isfinite(v) for row in rows for v in row.values()), name)
        result[key] = rows
    return result


def coverage(data, spec):
    """Validate key multisets, including both distinct meshes at T=1600."""
    model, obs = spec["model"], spec["observations"]
    expected = {key: [] for key in TABLES}
    for kappa in model["kappas"]:
        n = spec["shooting"]["intervals"]
        expected["waves"].extend((kappa, i/n) for i in range(n+1))
        n = obs["limiting_intervals"]
        expected["limits"].extend((kappa, i/n) for i in range(n+1))
        if kappa > 0.5:
            early, = set(row["d"] for row in data["limits"] if row["kappa"] == kappa)
            require(0 < early < model["s_f"], "early crossing outside range")
            expected["limits"].append((kappa, early))
        for variant in ("main", "refined"):
            mesh = spec["mesh"][variant]
            for T in mesh["T"]:
                point = (kappa, T, mesh["dx"], mesh["dt"])
                expected["grids"].append(point)
                start, stop = obs["sample_first_hundredth"], obs["sample_last_hundredth"]
                expected["levels"].extend((*point, i/100) for i in range(start, stop+1))

    def key(values):
        return [format(x, obs["float_format"]) for x in values]

    output = {}
    for name, rows in data.items():
        fields = FIELDS[name].split()
        coords = fields[:KEY_SIZE[name]]
        got = sorted(key(row[f] for f in coords) for row in rows)
        require(got == sorted(map(key, expected[name])), f"observation grid in {name}")
        require(len(got) == len(set(map(tuple, got))), f"duplicate key in {name}")
        output[name] = {"columns": fields, "key_fields": coords, "rows": len(got),
                        "sorted_keys_sha256": fingerprint(got)}
    return output


def local_record():
    """Bind exact historical file hashes to explicit inputs and row coverage."""
    spec = json.loads((EVIDENCE / "inputs.json").read_text())
    data = tables()
    algorithms = {name: sha(ROOT/name) for name in NUMERICS}
    outputs = {name: sha(ROOT/name) for name in OUTPUTS}
    records = {name: sha(EVIDENCE/name) for name in RECORDS}
    old_code = manifest(EVIDENCE/"generators.sha256")
    old_data = manifest(EVIDENCE/"generated.sha256")
    matches = (EVIDENCE/"comparison.txt").read_text().splitlines()
    for name, digest in algorithms.items():
        require(old_code[name] == digest, f"generator changed: {name}")
    for name, digest in outputs.items():
        require(old_data[name] == digest, f"table changed: {name}")
        require(matches.count("MATCH " + name) == 1, f"missing comparison: {name}")
    require(len((EVIDENCE/"branches.log.txt").read_text().splitlines()) == 12,
            "incomplete historical run log")
    deps = spec.pop("dependencies")
    requirements = (EVIDENCE/"parent-requirements.txt").read_text().splitlines()
    for name, version in deps["numerical_packages"].items():
        require(f"{name}=={version}" in requirements, f"pin for {name}")
    groups = {
        "numerical_inputs": spec,
        "algorithm": algorithms,
        "dependencies": {"runtime": deps, "pins_sha256": records["parent-requirements.txt"],
                         "driver_sha256": old_code["code/reproduce.py"]},
        "coverage": coverage(data, spec),
        "outputs": outputs,
        "historical_checks": records,
    }
    return {"group_sha256": {key: fingerprint(obj) for key, obj in groups.items()},
            "files": algorithms | outputs, "inputs_json_sha256": sha(EVIDENCE/"inputs.json"),
            "coverage": groups["coverage"], "driver_sha256": old_code["code/reproduce.py"]}


def runtime():
    expected = json.loads((EVIDENCE / "inputs.json").read_text())["dependencies"]
    actual = {"os": platform.system(), "arch": platform.machine(),
              "libc": list(platform.libc_ver()),
              "runtime": [platform.python_implementation(), platform.python_version()],
              "numerical_packages": {k: metadata.version(k)
                                     for k in expected["numerical_packages"]},
              "threads": {k: os.environ.get(k) for k in expected["threads"]}}
    if actual != expected:
        print("Local numerical environment differs from the reference:", actual)
    else:
        print("Local numerical environment matches the recorded versions and thread counts.")
    return actual == expected


def check():
    saved = json.loads((EVIDENCE / "lineage.json").read_text())
    result = local_record()
    require(result == saved["portable_record"], "inconsistent numerical provenance")
    print("Verified byte identity against historical hashes and all four comparison entries.")
    for key, digest in result["group_sha256"].items():
        print(key, digest)
    print("Observed row counts:", {k: v["rows"] for k, v in result["coverage"].items()})
    runtime()


if __name__ == "__main__":
    check()
