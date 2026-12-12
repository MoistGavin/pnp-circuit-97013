"""Regenerate orbit representatives and replay the four-gate exclusion."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def run_part(part, parts, records, library, work):
    journal = work / f"part-{part}.ndjson"
    command = [
        sys.executable, "-Bu", str(ROOT / "verify.py"),
        "--representatives", str(records), "--library", str(library),
        "--shards", str(parts), "--part", str(part), "--journal", str(journal),
    ]
    log = work / f"part-{part}.log"
    with log.open("w", encoding="utf-8") as output:
        result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(encoding="utf-8"), file=sys.stderr)
        result.check_returncode()
    return [json.loads(line) for line in journal.read_text(encoding="utf-8").splitlines()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    with TemporaryDirectory(prefix="circuit97013-two-reused4-") as directory:
        work = Path(directory)
        library = work / "formula.so"
        records = work / "pairs4.json"
        subprocess.run([args.cc, "-O3", "-shared", "-fPIC", "-o", str(library),
                        str(ROOT / "formula.c")], check=True)
        subprocess.run([sys.executable, "-B", str(ROOT / "verify.py"), "--prepare", str(records)], check=True)
        data = json.loads(records.read_text(encoding="utf-8"))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = [pool.submit(run_part, part, args.jobs, records, library, work)
                       for part in range(args.jobs)]
            costs = {}
            for part, future in enumerate(futures):
                shard = future.result()
                assert [row["index"] for row in shard] == list(range(part, data["orbits"], args.jobs))
                costs.update((row["index"], row["outer"]) for row in shard)

        assert sorted(costs) == list(range(data["orbits"]))
        result = {key: value for key, value in data.items() if key != "representatives"}
        result["histogram"] = sorted([cost, count] for cost, count in Counter(costs.values()).items())
        result["minimum"] = min(costs.values())
        limit = 15 - data["gates"]
        result["survivors"] = [[i, *data["representatives"][i], costs[i]] for i in sorted(costs) if costs[i] <= limit]
        expected = json.loads((ROOT / "result.json").read_text(encoding="utf-8"))
        assert result == expected, (result, expected)
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
