"""Generate and validate the Prove2Me-compatible split of the analytic development.
No Prove2Me access or upload. Run --prepare on any machine; --validate in lake env
on the GitHub runner. Writes only generated files under analytic_split/.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STAGE = ROOT / "analytic_split"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE = "https://github.com/Riemann15/Mazya43-Lame-Lean/blob/3bdc4455565417fdad84c1e3f4faa4cee0bf80b9/analytic/"
MODULES = [
    ("Mazya43Analytic", "Mazya43Analytic", "RafikMazya43_Analytic", 33),
    ("FourierBridge", "Mazya43Fourier", "RafikMazya43_Fourier", 11),
    ("EnergyBridge", "Mazya43Energy", "RafikMazya43_Energy", 20),
]
RENAME = {"Mazya43Analytic.v₁_lower": "Mazya43Analytic.v1_lower"}
SCOPE = "Partial formalization of the analytic and periodic Fourier reduction; not a complete proof of the Lamé PDE counterexample."
DECL = re.compile(r"^(?:@\[fun_prop\] )?(?:theorem |def |abbrev |instance )", re.M)
THEOREM = re.compile(r"^(?:@\[fun_prop\] )?theorem ([^\s]+)")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(b): return hashlib.sha256(b).hexdigest()
def read(p): return p.read_text(encoding="utf-8")
def write(path, s):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(s,encoding="utf-8",newline="\n")
def write_json(path, obj): write(path,json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def module_path(name): return "Theorems.Thm_" + name.replace(".","_")
def def_path(name): return "Definitions.Def_" + name
def lean_path(name): return STAGE / (name.replace(".","/")+".lean")
def split_body(text):
    # Only top-level source declarations are moved. Drop adjacent top-level
    # documentation comments (not any mathematical code).
    text = text.split("\nend\n",1)[0]
    matches = list(DECL.finditer(text))
    for i,m in enumerate(matches):
        end = matches[i+1].start() if i+1<len(matches) else len(text)
        raw = text[m.start():end].rstrip()
        # Comments ahead of the next declaration start at column 0.
        raw = re.split(r"\n(?:/[-]|--)",raw,1)[0].rstrip()
        yield raw,text.count("\n",0,m.start())+1

def imports_for(text): return [line for line in text.splitlines() if line.startswith("import Mathlib.")]
def make_preamble(imports, ns, dependencies, def_names, attr_names):
    rows=list(dict.fromkeys(imports+["import "+def_path(x) for x in def_names]+["import "+module_path(x) for x in dependencies]))
    rows += ["", "set_option autoImplicit false"]
    if ns=="Mazya43Energy": rows += ["set_option maxHeartbeats 1000000"]
    rows += ["open MeasureTheory","open scoped BigOperators","open "+ns]
    if ns=="Mazya43Energy": rows += ["open Mazya43Fourier"]
    # The original @[fun_prop] helpers are re-registered only for the files
    # whose proofs use fun_prop. Local registration avoids exported duplicates.
    for name in attr_names: rows += ["attribute [local fun_prop] "+name]
    return "\n".join(rows)+"\n\n"

def prepare():
    hashes=json.loads(read(ROOT/"source_hashes.json"))
    if set(hashes)!={m[0]+".lean" for m in MODULES}: raise SystemExit("Unexpected source manifest")
    if any(digest((ROOT/n).read_bytes())!=h for n,h in hashes.items()): raise SystemExit("Source hash mismatch")
    manifest=json.loads(read(ROOT/"lake-manifest.json"))
    if next(p for p in manifest["packages"] if p["name"]=="mathlib")["rev"]!=PIN: raise SystemExit("Wrong Mathlib revision")
    if read(ROOT/"lean-toolchain").strip()!="leanprover/lean4:v4.33.1": raise SystemExit("Wrong Lean version")
    records=[]; bundles=[]; all_imports=[]; annotated=[]
    for mod,ns,bundle,expected in MODULES:
        text=read(ROOT/(mod+".lean"))
        declarations=list(split_body(text))
        authored=[(d,line) for d,line in declarations if THEOREM.match(d)]
        if len(authored)!=expected: raise SystemExit("Unexpected theorem count: "+mod)
        own_imports=imports_for(text)
        all_imports.extend(x for x in own_imports if x not in all_imports)
        # Definitions are independent of the authored theorems, including the two
        # explicit IsFiniteMeasure instances. Preserve their original relative order.
        defreq=[b["definition_name"] for b in bundles] if ns=="Mazya43Energy" else []
        pre=list(dict.fromkeys((all_imports if ns=="Mazya43Energy" else own_imports)+["import "+def_path(x) for x in defreq]))
        pre += ["", "set_option autoImplicit false","open MeasureTheory","open scoped BigOperators","namespace "+ns]
        if ns=="Mazya43Energy": pre += ["open Mazya43Fourier"]
        pre += ["noncomputable section",""]
        defbody="\n\n".join(d for d,_ in declarations if not THEOREM.match(d))
        definition="\n".join(pre)+"\n"+defbody+"\n\nend\nend "+ns+"\n"
        write(lean_path(def_path(bundle)),definition)
        bundles.append({"definition_name":bundle,"definition_title":ns+" analytic definitions",
                        "definition":definition,"env":PIN,"private":True,"source":SOURCE+mod+".lean",
                        "tags":["mazya43-lame-analytic-zeraoulia"],"natural_language_statement":SCOPE})
        for decl,line in authored:
            m=THEOREM.match(decl); oldname=ns+"."+m[1]; name=RENAME.get(oldname,oldname)
            # Do not rename the original unicode field name, only its theorem.
            raw=decl[m.end():]
            split=raw.find(" :=")
            if split<0: raise SystemExit("No proof boundary: "+oldname)
            head=raw[:split]; proof=raw[split+3:]
            # Preserve all binder/type text, rename only references to the ASCII
            # platform theorem name.
            proof=proof.replace("v₁_lower","v1_lower")
            deps=[]
            for prior in records:
                short=prior["original_name"].rsplit(".",1)[1]
                newshort=prior["name"].rsplit(".",1)[1]
                if any(re.search(r"(?<![\w])"+re.escape(n)+r"(?![\w])",head+proof) for n in {short,newshort}):
                    deps.append(prior["name"])
            attrs=[x for x in annotated if "fun_prop" in proof]
            for a in attrs:
                if a not in deps: deps.append(a)
            # The order follows the original source and all referenced proof
            # modules occur strictly earlier.
            defnames=[bundle] if ns!="Mazya43Energy" else [b["definition_name"] for b in bundles]
            preamble=make_preamble(all_imports if ns=="Mazya43Energy" else own_imports,ns,deps,defnames,attrs)
            statement="theorem "+name+head+" := by sorry"
            named=preamble+"theorem "+name+head+" :="+proof+"\n"
            sol=preamble+"theorem solution"+head+" :="+proof+"\n"
            write(lean_path(module_path(name)),named)
            write(STAGE/"Solutions"/("Sol_"+name.replace(".","_")+".lean"),sol)
            write(STAGE/"Statements"/("Stmt_"+name.replace(".","_")+".lean"),preamble+statement+"\n")
            records.append({"name":name,"original_name":oldname,"original_module":mod,
                            "source_line":line,"preamble":preamble,"formal_statement":statement,
                            "dependencies":deps,"audited_milestone":bool(re.search(r"^#print axioms "+re.escape(m[1])+r"$",text,re.M)),
                            "env":PIN,"private":True})
            if decl.startswith("@[fun_prop]"): annotated.append(name)
    if len(records)!=64 or sum(r["audited_milestone"] for r in records)!=46: raise SystemExit("Unexpected milestone count")
    write_json(STAGE/"plan.json",{"mathlib_rev":PIN,"source_hashes":hashes,"definitions":bundles,"theorems":records})
    # Avoid ever dispatching a server request from the generator.
    print("SPLIT PREPARED: 3 definition bundles, 64 theorem files (46 milestones and 18 helpers).",flush=True)
    return bundles,records

def validate(bundles,records):
    env=os.environ.copy()
    paths=[str(STAGE)]
    # lake env sets LEAN_PATH to pinned Mathlib's built artifacts; normalize
    # any relative entries before moving to the split directory.
    paths += [str((ROOT/entry).resolve()) for entry in env.get("LEAN_PATH","").split(os.pathsep) if entry]
    env["LEAN_PATH"]=os.pathsep.join(paths)
    log=ROOT/"analytic_split_verification.txt"
    with log.open("w",encoding="utf-8") as f:
        def emit(s):
            print(s,flush=True)
            f.write(s+"\n");f.flush()
        def run(path, output=None, cwd=STAGE, extra_env=None):
            args=["lean", "--root="+str(cwd)]
            if output is not None: args += ["-o",str(output)]
            args += [str(path)]
            p=subprocess.run(args,cwd=cwd,env=extra_env or env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
            if p.stdout.strip(): emit(p.stdout.rstrip())
            if p.returncode: raise SystemExit("Lean check failed: "+str(path))
            return p.stdout
        def audit(text,name):
            m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",text)
            if m:
                axioms={s.strip() for s in m.group(1).split(",") if s.strip()}
                if not axioms<=ALLOWED: raise SystemExit("Unexpected axioms: "+name+" "+str(axioms))
            elif "'"+name+"' does not depend on any axioms" not in text: raise SystemExit("Missing audit: "+name)
        for bundle in bundles:
            p=lean_path(def_path(bundle["definition_name"]))
            emit("DEFINITION: "+bundle["definition_name"])
            run(p,p.with_suffix(".olean"))
        solution_types = {}
        for i,r in enumerate(records,1):
            n=r["name"]; p=lean_path(module_path(n))
            emit(f"THEOREM {i}/64: {n}")
            # Build the named theorem with its real proof (never a sorry stub).
            original=read(p)
            write(p,original+"\n#print axioms "+n+"\n")
            try: out=run(p,p.with_suffix(".olean"));audit(out,n)
            finally: write(p,original)
            # Independently check the exact upload-format proof, with no import
            # of its own target theorem.
            sol=STAGE/"Solutions"/("Sol_"+n.replace(".","_")+".lean")
            tmp=STAGE/"AuditSolution.lean"
            outtype=STAGE/"solution_type.txt"
            tail = ("\n#print axioms solution\nopen Lean Meta\n"
                    "set_option pp.fullNames true\nset_option pp.universes true\n"
                    "set_option pp.explicit true\nset_option pp.notation false\n"
                    "run_meta do\n  let ci ← getConstInfo `solution\n"
                    "  let t ← ppExpr ci.type\n"
                    "  IO.FS.writeFile "+json.dumps(str(outtype))+" t.pretty\n")
            write(tmp,read(sol)+tail)
            out=run(tmp);audit(out,"solution")
            solution_types[n]=read(outtype)
            emit("PASS: "+n)
        # Independently compare fully qualified elaborated types of all named
        # originals and their split copies, in separate Lean environments.
        def typefile(imports,names,output):
            ls=["import "+x for x in imports]+["","open Lean Meta","set_option pp.fullNames true","set_option pp.universes true","set_option pp.explicit true","set_option pp.notation false","run_meta do"]
            ls+=["  let names : List Name := ["+", ".join("`"+n for n in names)+"]",
                 "  let mut fields : Array (String × Json) := #[]",
                 "  for n in names do", "    let ci ← getConstInfo n", "    let t ← ppExpr ci.type",
                 "    fields := fields.push (n.toString, Json.str t.pretty)",
                 "  IO.FS.writeFile "+json.dumps(str(output))+" (Json.mkObj fields.toList).pretty"]
            return "\n".join(ls)+"\n"
        a=STAGE/"original_types.json"; b=STAGE/"split_types.json"
        orig=ROOT/"AuditOriginalAnalyticTypes.lean"
        write(orig,typefile([m[0] for m in MODULES],[r["original_name"] for r in records],a))
        try: run(orig,cwd=ROOT)
        finally: orig.unlink(missing_ok=True)
        spl=STAGE/"AuditSplitAnalyticTypes.lean"
        write(spl,typefile([module_path(r["name"]) for r in records],[r["name"] for r in records],b))
        run(spl)
        originals=json.loads(read(a)); splits=json.loads(read(b))
        for r in records:
            if not (originals[r["original_name"]]==splits[r["name"]]==solution_types[r["name"]]):
                emit("TYPE MISMATCH: "+r["name"]);raise SystemExit(1)
        write_json(STAGE/"solution_types.json",solution_types)
        emit("SPLIT VERIFICATION SUCCESS: 3 definition bundles, 64 named proofs, 64 solution proofs, 64 matching types.")
        emit("46 audited milestones plus 18 supporting lemmas. No sorryAx or nonstandard axioms in proofs. No platform submissions.")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--validate",action="store_true",help="Compile under lake env; requires pinned Mathlib")
    args=parser.parse_args()
    bundles,records=prepare()
    if args.validate:validate(bundles,records)
