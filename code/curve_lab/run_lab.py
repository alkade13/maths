"""Run the exact square finder over all curve families; write data/lab.csv."""
import csv, json, math, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import curves

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "square_finder", "target", "release", "square_finder")
DATA = os.path.join(HERE, "data")


def finder(poly, name, *opts):
    os.makedirs(os.path.join(DATA, "poly"), exist_ok=True)
    path = os.path.join(DATA, "poly", name + ".txt")
    with open(path, "w") as f:
        f.writelines(f"{x} {y}\n" for x, y in poly)
    r = subprocess.run([BIN, path, "--json", "--threads", "1", *map(str, opts)],
                       capture_output=True, text=True, check=True)
    return json.loads(r.stdout)


def job(a):
    name, d = a
    poly, _ = curves.to_int(curves.FAMILIES[name](d))
    return name, d, finder(poly, f"{name}_d{d}")


if __name__ == "__main__":
    maxd = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    jobs = [(n, d) for n in curves.FAMILIES for d in range(maxd + 1)
            if not (n.startswith("snowflake") and d > 4)]
    with ThreadPoolExecutor(4) as ex, open(os.path.join(DATA, "lab.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow("family depth n simple squares cyclic_ccw families s_max_over_diam robust_over_diam".split())
        for name, d, r in ex.map(job, jobs):
            row = [name, d, r["n"], r["simple"], r["num_squares"], r["num_cyclic_ccw"], r["num_families"],
                   f"{r['s_max_over_diam']:.9f}", f"{r['max_robust_radius'] / r['diam']:.3e}"]
            w.writerow(row)
            print(*row)
