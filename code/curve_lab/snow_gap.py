"""snow_gap.py H DEPTH MIN_SIDE: gap certificate search for the limit snowflake with bump height H.
Limit error: each refinement moves points by <= H*edge (parametrising each bump by projection
to its chord) and edges shrink by 1/3, so |limit - P_k| <= 1.5*H*edge_k."""
import math, os, subprocess, sys
import curves
h, d, ms = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
z = curves.snowflake(d, h=h)
p, f = curves.to_int(z)
ell = max(abs(b - a) for a, b in zip(z, z[1:] + z[:1]))
delta = math.ceil(1.5 * h * ell * f) + 2
here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, "data", "poly", f"snow_h{h}_d{d}.txt")
open(path, "w").writelines(f"{x} {y}\n" for x, y in p)
print(f"h={h} depth={d} delta={delta}")
print(subprocess.run([os.path.join(here, "../square_finder/target/release/gap"), path, str(delta), str(round(ms * f)), "1"], capture_output=True, text=True).stdout)
