"""Check failure paths solely on in-memory data or fresh throwaway copies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"code"))
from provenance import (EVIDENCE, NUMERICS, OUTPUTS, RECORDS,
                        coverage, require, tables)


def exercise_scope():
    grid = tables()
    spec = json.loads((EVIDENCE/"inputs.json").read_text())
    coverage(grid, spec)
    for name in ("levels", "grids", "limits", "waves"):
        # Duplicate a row without changing row count. A total-only check would pass.
        bad = grid.copy()
        bad[name] = [*grid[name][:-1], grid[name][-2]]
        try:
            coverage(bad, spec)
        except ValueError as error:
            require("observation grid in " + name in str(error), str(error))
            print("Detected changed coverage with unchanged row count:", name)
        else:
            raise ValueError("unnoticed coverage change")


def exercise_files():
    (ROOT/"build").mkdir(exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix="controls-", dir=ROOT/"build"))
    for name in (*NUMERICS,*OUTPUTS,"code/provenance.py",
                 *("evidence/"+key for key in (*RECORDS,"lineage.json","inputs.json"))):
        (output/name).parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT/name,output/name)

    def run(reason):
        completed = subprocess.run([sys.executable,"-B","code/provenance.py"],cwd=output,
                                   text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if reason:
            require(completed.returncode != 0 and f"ValueError: {reason}" in completed.stderr,
                    f"expected {reason}, got {completed.stderr}")
        else:
            require(completed.returncode == 0, completed.stderr)

    run(None)
    cases = [
        ("input", "evidence/inputs.json", b"0.015", b"0.016", "inconsistent numerical provenance"),
        ("dependency", "evidence/inputs.json", b"3.14.4", b"3.14.5", "inconsistent numerical provenance"),
        ("algorithm", "code/front.py", b"sigmas: float = 11.", b"sigmas: float = 10.", "generator changed"),
        ("stored value", "data/branch_levels.csv", b"0.6206555214474", b"0.6206555214475", "table changed"),
        ("old comparison", "evidence/comparison.txt", b"MATCH data/branch_grids", b"DIFFERENCE data/branch_grids", "missing comparison"),
        ("old log", "evidence/branches.log.txt", b"0.0703072014558046", b"0.0703072014558045", "inconsistent numerical provenance"),
    ]
    for name,path,old,new,reason in cases:
        synthetic = output/path
        clean = synthetic.read_bytes()
        require(old in clean, path)
        synthetic.write_bytes(clean.replace(old,new,1))
        run(reason)
        synthetic.write_bytes(clean)
        print("Detected changed", name)
    run(None)
    print("Positive control passed before and after synthetic variations.")


if __name__ == "__main__":
    exercise_scope()
    exercise_files()
