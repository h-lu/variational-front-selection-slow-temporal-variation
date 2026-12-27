"""Generate figures and compile in a new tree. Optionally recompute all 12 PDE runs."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from provenance import NUMERICS, OUTPUTS, ROOT, require, sha

FIGURES = ("figures/prefix.pdf", "figures/branches.pdf")
READING_COPY = "Front-selection-illustrated.pdf"


def compare_pde(fresh):
    keys = {str(p.relative_to(fresh)) for p in (fresh/"data").glob("branch_*.csv")}
    require(keys == set(OUTPUTS), "missing or unexpected branch table")
    for name in OUTPUTS:
        require(sha(fresh/name) == sha(ROOT/name), f"byte mismatch for {name}")
        print("MATCH",name)


def target():
    for name in (READING_COPY,"handoff/"+READING_COPY,"build/tex/main.pdf"):
        path = ROOT/name
        if path.is_file():
            return path
    raise FileNotFoundError("No reference PDF. Build one with make paper in an author tree.")


def build(pde):
    reference = target()
    (ROOT/"build").mkdir(exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="fresh-",dir=ROOT/"build"))
    print("Fresh directory",stage.relative_to(ROOT),flush=True)
    for name in ("code","data","paper","figures","build/tmp","build/mpl"):
        (stage/name).mkdir(parents=True)
    for name in [*NUMERICS, "code/figures.py","Makefile"]:
        shutil.copyfile(ROOT/name,stage/name)
    for src in (ROOT/"paper").iterdir():
        if src.suffix in (".tex", ".tikz"):
            shutil.copyfile(src,stage/"paper"/src.name)

    env = os.environ.copy()
    env.update(PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               OMP_NUM_THREADS="1", MPLCONFIGDIR=str(stage/"build/mpl"),
               TMPDIR=str(stage/"build/tmp"), SOURCE_DATE_EPOCH="1798329600",
               FORCE_SOURCE_DATE="1")
    def execute(command, basename):
        log = stage/"build"/(basename+".log")
        with log.open("w",encoding="utf-8") as stream:
            result = subprocess.run(command,cwd=stage,env=env,stdout=stream,
                                    stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text(errors="replace")[-2400:],file=sys.stderr)
            raise RuntimeError(f"{basename} failed, see {log}")

    if pde:
        print("Starting full branch calculation. Log is in build/branches.log in the fresh tree.",
              flush=True)
        execute([sys.executable,"-u","code/branches.py"],"branches")
        compare_pde(stage)
    else:
        for name in OUTPUTS:
            shutil.copyfile(ROOT/name,stage/name)
            require(sha(stage/name)==sha(ROOT/name), name)
        print("Reused four verified tables. No full PDE regeneration.")
    execute([sys.executable,"-B","code/figures.py"],"figures")
    require(set(p.name for p in (stage/"figures").iterdir()) ==
            {Path(n).name for n in FIGURES}, "figure list")
    for name in FIGURES:
        require(sha(stage/name)==sha(ROOT/name), "figure byte mismatch: "+name)
        print("MATCH",name)
    execute(["make","paper"],"paper")
    # Parse the fresh artifact and its own auxiliary files.
    from check_pdf import check
    check(stage)
    require(sha(stage/"build/tex/main.pdf")==sha(reference), "reading copy byte mismatch")
    print("MATCH", reference.relative_to(ROOT))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--pde",action="store_true",help="generate the four numerical tables afresh")
    modes.add_argument("--compare-pde",type=Path,help="compare completed numerical run only")
    args = parser.parse_args()
    # Check the input digests even when invoked outside the Makefile.
    from provenance import check
    check()
    if args.compare_pde is None:
        build(args.pde)
    else:
        compare_pde(args.compare_pde.resolve())
