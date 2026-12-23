//! Track B: try to pinch every inscribed square.
//!
//! Minimise s_max(P) over Jordan polygons P that enclose the unit disc about
//! the origin.  (Normalising by the diameter alone is meaningless: thin
//! triangles have s_max/diam -> 0.)  Simulated annealing on vertices; every
//! evaluation of s_max is exact.
//!
//! usage: pinch SEED ITERS N_VERTICES [START_FILE] [--even] [--lock]   (writes best polygon to stdout)
use num_traits::ToPrimitive;
use square_finder::*;

const UNIT: f64 = 1_000_000.0; // unit disc radius in integer units
const BOX: i64 = 20_000_000;

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
    fn n(&mut self) -> f64 { (-2.0 * (1.0 - self.f()).ln()).sqrt() * (std::f64::consts::TAU * self.f()).cos() }
}

/// Exact: does the closed polygon enclose the open unit disc about 0?
fn encloses(poly: &[Pt]) -> bool {
    let n = poly.len();
    let r2 = (UNIT * UNIT) as i128;
    let mut wind = 0;
    for i in 0..n {
        let (p, q) = (poly[i], poly[(i + 1) % n]);
        let (px, py, qx, qy) = (p.0 as i128, p.1 as i128, q.0 as i128, q.1 as i128);
        let (dx, dy) = (qx - px, qy - py);
        let t = -(px * dx + py * dy);
        let l = dx * dx + dy * dy;
        let c = px * qy - py * qx;
        let ok = if t <= 0 { px * px + py * py >= r2 } else if t >= l { qx * qx + qy * qy >= r2 } else { c * c >= r2 * l };
        if !ok { return false; }
        if py <= 0 && qy > 0 && c > 0 { wind += 1; }
        if py > 0 && qy <= 0 && c < 0 { wind -= 1; }
    }
    wind != 0
}

fn score(poly: &[Pt]) -> f64 {
    find_squares(poly, 0, 1).s_max2().map(|s| s.to_f64().unwrap().sqrt() / UNIT).unwrap_or(0.0)
}

/// Number of isolated squares whose closed hull contains the disc centre 0.
fn central(poly: &[Pt]) -> usize {
    let n = poly.len();
    find_squares(poly, 0, 1).squares.iter().filter(|s| {
        let v: Vec<(f64, f64)> = (0..4).map(|j| {
            let (p, q, t) = (poly[s.edges[j]], poly[(s.edges[j] + 1) % n], s.t[j].to_f64().unwrap());
            (p.0 as f64 + t * (q.0 - p.0) as f64, p.1 as f64 + t * (q.1 - p.1) as f64)
        }).collect();
        (0..4).all(|j| v[j].0 * v[(j + 1) % 4].1 - v[j].1 * v[(j + 1) % 4].0 >= 0.0)
    }).count()
}

fn main() {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    // --even: start in the sector with an even number of squares containing 0.
    let even = a.iter().any(|x| x == "--even");
    // --lock: additionally never leave that sector.
    let lock = a.iter().any(|x| x == "--lock");
    a.retain(|x| x != "--even" && x != "--lock");
    let even = even || lock;
    let seed: u64 = a[0].parse().unwrap();
    let iters: usize = a[1].parse().unwrap();
    let n: usize = a[2].parse().unwrap();
    let t0 = std::time::Instant::now();
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    for _ in 0..10 { rng.f(); }
    let mut cur: Vec<Pt> = if a.len() > 3 {
        parse(&std::fs::read_to_string(&a[3]).unwrap()).unwrap()
    } else {
        loop {
            let v: Vec<Pt> = (0..n).map(|k| {
                let th = std::f64::consts::TAU * (k as f64 + 0.6 * rng.f()) / n as f64;
                let r = UNIT * (1.1 + if even { 7.0 * rng.f().powi(3) } else { 3.0 * rng.f() });
                ((r * th.cos()) as i64, (r * th.sin()) as i64)
            }).collect();
            if is_simple(&v) && encloses(&v) && (!even || central(&v) % 2 == 0) { break v; }
        }
    };
    assert!(is_simple(&cur) && encloses(&cur), "bad start polygon");
    let mut fc = score(&cur);
    let (mut best, mut fb) = (cur.clone(), fc);
        // The cooling schedule follows whichever budget (iterations / 40 s) runs out first.
    let mut it = 0;
    loop {
        let frac = (it as f64 / iters as f64).max(t0.elapsed().as_secs_f64() / 40.0);
        if frac >= 1.0 { break; }
        it += 1;
        let temp = 0.03 * (1.0 - frac).powi(2) + 1e-5;
        let scale = UNIT * 10f64.powf(-0.2 - 3.5 * frac * rng.f() - rng.f());
        let mut c = cur.clone();
        let u = rng.f();
        let k = (rng.f() * c.len() as f64) as usize % c.len();
        if u < 0.90 || c.len() < 4 {
            for j in 0..(if u < 0.6 { 1 } else { 2 }) {
                let m = (k + j) % c.len();
                c[m].0 += (scale * rng.n()) as i64;
                c[m].1 += (scale * rng.n()) as i64;
            }
        } else if u < 0.95 && c.len() < n {
            let r = c[(k + 1) % c.len()];
            c.insert(k + 1, ((c[k].0 + r.0) / 2 + (scale * 0.1 * rng.n()) as i64, (c[k].1 + r.1) / 2 + (scale * 0.1 * rng.n()) as i64));
        } else { c.remove(k); }
        if c.iter().any(|p| p.0.abs() > BOX || p.1.abs() > BOX) { continue; }
        if (0..c.len()).any(|i| c[i] == c[(i + 1) % c.len()]) { continue; }
        if !is_simple(&c) || !encloses(&c) { continue; }
        let f = score(&c);
        if lock && central(&c) % 2 == 1 { continue; }
        if f <= fc || rng.f() < ((fc - f) / temp).exp() {
            cur = c; fc = f;
            if f < fb { fb = f; best = cur.clone(); }
        }
    }
    eprintln!("seed {seed} iters {it} n {} best s_max/inradius {fb:.6}  central squares {}  ({:.1}s)", best.len(), central(&best), t0.elapsed().as_secs_f64());
    println!("# s_max (unit = radius of enclosed disc = {UNIT}) = {fb:.9}");
    for p in best { println!("{} {}", p.0, p.1); }
}
