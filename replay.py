#!/usr/bin/env python3
"""Compile the L-meta-97013 proof and inspect the final theorems' axioms."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile


UPSTREAM_COMMIT = "5ba1e089e8c30217a4ad5d6cf4d60796cac99bce"
SOURCE = Path(__file__).resolve().parent / "src"
FINAL = "VerifyCircuit97013ExactLower13"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def module_graph():
    sources = {file.stem: file for file in sorted(SOURCE.glob("*.lean"))}
    dependencies = {}
    upstream_modules = set()
    for name, file in sources.items():
        imports = set(re.findall(r"^import ([\w.]+)$", file.read_text(encoding="utf-8"), re.M))
        dependencies[name] = sorted(imports & sources.keys())
        upstream_modules.update(imports - sources.keys())
    return sources, TopologicalSorter(dependencies), sorted(upstream_modules)


def compile_module(name, file, output, upstream, env):
    result = subprocess.run(
        ["lean", "-R", SOURCE, "-j", "1", "-M", "4800",
         "-DwarningAsError=true", "-DautoImplicit=false", "-o", output / f"{name}.olean", file],
        cwd=upstream, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode:
        raise RuntimeError(f"{name} failed with code {result.returncode}\n{result.stdout}")
    return result.stdout


def check_axioms(result):
    axioms = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result))
    for theorem in ("lower13", "bounds"):
        key = f"{FINAL}.{theorem}"
        if key not in axioms or set(axioms[key].split(", ")) != AXIOMS:
            raise RuntimeError(f"Unexpected axiom report for {key}: {axioms.get(key)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="root of the pinned pequalnp-proofs checkout")
    parser.add_argument("--jobs", type=int, default=2, help="number of Lean processes (default: 2)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    checkout = args.upstream.resolve()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if commit != UPSTREAM_COMMIT:
        parser.error(f"upstream checkout must be at {UPSTREAM_COMMIT}")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "lean"], cwd=checkout, check=True)

    upstream = checkout / "lean"
    sources, graph, upstream_modules = module_graph()
    subprocess.run(["lake", "build", *(f"+{name}" for name in upstream_modules)], cwd=upstream, check=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    dependencies = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=upstream, env=env, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="circuit97013-lean-") as temp:
        output = Path(temp)
        env["LEAN_PATH"] = os.pathsep.join((str(output), dependencies))
        graph.prepare()
        running = {}
        checked = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            while graph.is_active():
                for name in graph.get_ready():
                    job = workers.submit(compile_module, name, sources[name], output, upstream, env)
                    running[job] = name
                completed, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in completed:
                    name = running.pop(job)
                    result = job.result()
                    checked += 1
                    print(f"[{checked}/{len(sources)}] {name}", flush=True)
                    if result:
                        print(result, end="", flush=True)
                    if name == FINAL:
                        check_axioms(result)
                    graph.done(name)
    print("Replayed the 13–17 gate bounds for L-meta-97013.")


if __name__ == "__main__":
    main()
