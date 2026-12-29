"""Local compatibility audit; does not contact Prove2Me or upload any data."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
pin = "0df444a360eaa60ab8c11dca51a86af692955474"
toolchain = "leanprover/lean4:v4.33.1"
log = root / "analytic_4331_verification.txt"
manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
if mathlib["rev"] != pin or (root / "lean-toolchain").read_text().strip() != toolchain:
    sys.exit("Incorrect pinned environment.")
expected = json.loads((root / "source_hashes.json").read_text())
for name, digest in expected.items():
    if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
        sys.exit("Source mismatch: " + name)
imports = sorted({imp for name in expected for imp in re.findall(r"^import (Mathlib\.\S+)", (root / name).read_text(encoding="utf-8"), re.M)})
with log.open("w", encoding="utf-8") as out:
    def write(s):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()
    def run(title, args):
        write("\n=== " + title + " ===")
        with subprocess.Popen(args, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace") as proc:
            for line in proc.stdout:
                write(line.rstrip("\r\n"))
            rc = proc.wait()
        if rc:
            write("STOP: " + title + " exited " + str(rc))
            sys.exit(rc)
    try:
        run("Pinned Lean version", ["elan", "run", toolchain, "lean", "--version"])
        run("Fetch pinned Mathlib artifacts (may take time)", ["elan","run",toolchain,"lake","exe","cache","get",*imports])
        run("Confirm pinned Mathlib checkout", ["git","-C",str(root/".lake"/"packages"/"mathlib"),"rev-parse","HEAD"])
        actual = subprocess.check_output(["git","-C",str(root/".lake"/"packages"/"mathlib"),"rev-parse","HEAD"],text=True).strip()
        if actual != pin:
            write("STOP: Incorrect Mathlib checkout.")
            sys.exit(1)
        run("Build all three analytic modules", ["elan","run",toolchain,"lake","build"])
        run("Audit 46 analytic theorem axioms", [sys.executable,"audit.py"])
        write("ANALYTIC LEAN 4.33.1 COMPATIBILITY SUCCESS: all 46 analytic theorems audited.")
        write("Local only. No Prove2Me requests. No complete PDE theorem claimed.")
    except OSError as exc:
        write("STOP: " + str(exc))
        sys.exit(1)
