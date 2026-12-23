//! Exact enumeration of *all* squares inscribed in a closed polygon with
//! integer vertices.
//!
//! Every accept/reject decision is made in exact integer or rational
//! arithmetic; floating point is used only to print approximate values and to
//! *estimate* the robustness radius (which `verify_certificate.py` re-checks
//! exactly).
//!
//! Method.  Identify R^2 with C.  A counter-clockwise square is determined by
//! two adjacent vertices p, q:  s = p + i(q-p),  r = q + i(q-p).  Put p = A + u U
//! on edge `a` and q = B + v V on edge `b`.  "s lies on the line of edge c" and
//! "r lies on the line of edge d" are two *linear* equations in (u, v), so each
//! 4-tuple of edges reduces to an exact 2x2 system.  Tuples are pruned by exact
//! integer bounding boxes, which can never discard a real solution.  A singular
//! system is handled by exact clipping of the unit (u,v)-square, which yields the
//! whole (convex) solution family.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};

/// Coordinates must satisfy |x|,|y| <= COORD_MAX so all i128 arithmetic is safe
/// (`overflow-checks` is on in release as a second line of defence).
pub const COORD_MAX: i64 = 1 << 27;

pub type Pt = (i64, i64);

#[derive(Clone, Debug)]
pub struct Square {
    /// Edge indices carrying p, q, r, s (counter-clockwise order).
    pub edges: [usize; 4],
    /// Edge parameters of p, q, r, s, each in [0,1).
    pub t: [BigRational; 4],
    /// Exact squared side length.
    pub side2: BigRational,
}

/// A positive-dimensional family of squares on one 4-tuple of edges, given by
/// the extreme points (u,v) of its parameter polytope.
#[derive(Clone, Debug)]
pub struct Family {
    pub edges: [usize; 4],
    pub vertices: Vec<(BigRational, BigRational)>,
    /// max of side^2 over the family (convex, so attained at a vertex).
    pub max_side2: BigRational,
}

#[derive(Default, Debug)]
pub struct Report {
    pub squares: Vec<Square>,
    pub families: Vec<Family>,
    pub tuples_tested: u64,
}

impl Report {
    pub fn s_max2(&self) -> Option<BigRational> {
        self.squares.iter().map(|s| s.side2.clone())
            .chain(self.families.iter().map(|f| f.max_side2.clone()))
            .max()
    }
}

fn q(n: i128) -> BigRational { BigRational::from_integer(BigInt::from(n)) }
fn cross(a: (i128, i128), b: (i128, i128)) -> i128 { a.0 * b.1 - a.1 * b.0 }
fn dot(a: (i128, i128), b: (i128, i128)) -> i128 { a.0 * b.0 + a.1 * b.1 }

/// Affine map (u,v) -> k + u e + v f into the plane.
#[derive(Clone, Copy)]
struct Aff { k: (i128, i128), e: (i128, i128), f: (i128, i128) }

struct Edge { a: (i128, i128), d: (i128, i128), lo: Pt, hi: Pt }

/// Uniform grid over edge bounding boxes (conservative candidate lookup).
struct Grid { x0: i64, y0: i64, cell: i64, nx: i64, ny: i64, cells: Vec<Vec<u32>> }

impl Grid {
    fn new(edges: &[Edge]) -> Grid {
        let x0 = edges.iter().map(|e| e.lo.0).min().unwrap();
        let y0 = edges.iter().map(|e| e.lo.1).min().unwrap();
        let x1 = edges.iter().map(|e| e.hi.0).max().unwrap();
        let y1 = edges.iter().map(|e| e.hi.1).max().unwrap();
        let g = ((edges.len() as f64).sqrt() as i64).clamp(1, 256);
        let cell = ((x1 - x0).max(y1 - y0) / g + 1).max(1);
        let nx = (x1 - x0) / cell + 1;
        let ny = (y1 - y0) / cell + 1;
        let mut cells = vec![Vec::new(); (nx * ny) as usize];
        for (i, e) in edges.iter().enumerate() {
            for cx in (e.lo.0 - x0) / cell..=(e.hi.0 - x0) / cell {
                for cy in (e.lo.1 - y0) / cell..=(e.hi.1 - y0) / cell {
                    cells[(cy * nx + cx) as usize].push(i as u32);
                }
            }
        }
        Grid { x0, y0, cell, nx, ny, cells }
    }
    /// All edges with index >= amin whose box meets [lo,hi]; sorted, unique.
    fn query(&self, edges: &[Edge], lo: Pt, hi: Pt, amin: usize, out: &mut Vec<u32>) {
        out.clear();
        let cx0 = (lo.0 - self.x0).div_euclid(self.cell).max(0);
        let cx1 = (hi.0 - self.x0).div_euclid(self.cell).min(self.nx - 1);
        let cy0 = (lo.1 - self.y0).div_euclid(self.cell).max(0);
        let cy1 = (hi.1 - self.y0).div_euclid(self.cell).min(self.ny - 1);
        for cy in cy0..=cy1 {
            for cx in cx0..=cx1 {
                for &i in &self.cells[(cy * self.nx + cx) as usize] {
                    let e = &edges[i as usize];
                    if i as usize >= amin && e.lo.0 <= hi.0 && e.hi.0 >= lo.0
                        && e.lo.1 <= hi.1 && e.hi.1 >= lo.1 { out.push(i); }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
    }
}

fn mk_edges(poly: &[Pt]) -> Vec<Edge> {
    let n = poly.len();
    (0..n).map(|i| {
        let (p, r) = (poly[i], poly[(i + 1) % n]);
        assert!(p.0.abs() <= COORD_MAX && p.1.abs() <= COORD_MAX, "coordinate too large");
        assert!(p != r, "repeated consecutive vertex at index {i}");
        Edge {
            a: (p.0 as i128, p.1 as i128),
            d: ((r.0 - p.0) as i128, (r.1 - p.1) as i128),
            lo: (p.0.min(r.0), p.1.min(r.1)), hi: (p.0.max(r.0), p.1.max(r.1)),
        }
    }).collect()
}

/// Enumerate every inscribed non-degenerate square. `min_side` (in input units)
/// may be used to skip squares that are certainly smaller; use 0 for all.
pub fn find_squares(poly: &[Pt], min_side: i64, threads: usize) -> Report {
    let edges = mk_edges(poly);
    let grid = Grid::new(&edges);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let mut rep = Report::default();
        loop {
            let a = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if a >= edges.len() { break; }
            scan_edge(&edges, &grid, a, min_side, &mut rep);
        }
        rep
    };
    let mut total = Report::default();
    if threads <= 1 {
        total = work();
    } else {
        std::thread::scope(|sc| {
            let hs: Vec<_> = (0..threads).map(|_| sc.spawn(work)).collect();
            for h in hs {
                let r = h.join().expect("worker panicked");
                total.squares.extend(r.squares);
                total.families.extend(r.families);
                total.tuples_tested += r.tuples_tested;
            }
        });
    }
    total.squares.sort_by(|x, y| y.side2.cmp(&x.side2).then(x.edges.cmp(&y.edges)));
    total.families.sort_by(|x, y| y.max_side2.cmp(&x.max_side2).then(x.edges.cmp(&y.edges)));
    total
}

fn rng(a: i64, b: i64) -> (i64, i64) { (a.min(b), a.max(b)) }

fn scan_edge(edges: &[Edge], grid: &Grid, a: usize, min_side: i64, rep: &mut Report) {
    let ea = &edges[a];
    let (mut cs, mut ds) = (Vec::new(), Vec::new());
    let pt = |z: (i128, i128)| (z.0 as i64, z.1 as i64);
    let (p0, p1) = (pt(ea.a), pt((ea.a.0 + ea.d.0, ea.a.1 + ea.d.1)));
    // Ranges of linear forms over p in edge a.
    let psum = rng(p0.0 + p0.1, p1.0 + p1.1); // px + py
    let pdif = rng(p0.1 - p0.0, p1.1 - p1.0); // py - px
    // Canonical labelling: p carries the smallest edge index (ties broken later).
    for b in a..edges.len() {
        let eb = &edges[b];
        if min_side > 0 {
            let far = |l0: i64, h0: i64, l1: i64, h1: i64| (h0 - l1).abs().max((h1 - l0).abs()) as i128;
            let dx = far(ea.lo.0, ea.hi.0, eb.lo.0, eb.hi.0);
            let dy = far(ea.lo.1, ea.hi.1, eb.lo.1, eb.hi.1);
            if dx * dx + dy * dy < (min_side as i128).pow(2) { continue; }
        }
        let (q0, q1) = (pt(eb.a), pt((eb.a.0 + eb.d.0, eb.a.1 + eb.d.1)));
        // s = (px+py-qy, py-px+qx),  r = (qx-qy+py, qy+qx-px)
        let slo = (psum.0 - eb.hi.1, pdif.0 + eb.lo.0);
        let shi = (psum.1 - eb.lo.1, pdif.1 + eb.hi.0);
        grid.query(edges, slo, shi, a, &mut cs);
        if cs.is_empty() { continue; }
        let qd = rng(q0.0 - q0.1, q1.0 - q1.1);
        let qs = rng(q0.0 + q0.1, q1.0 + q1.1);
        let rlo = (qd.0 + ea.lo.1, qs.0 - ea.hi.0);
        let rhi = (qd.1 + ea.hi.1, qs.1 - ea.lo.0);
        grid.query(edges, rlo, rhi, a, &mut ds);
        for &c in &cs {
            let ec = &edges[c as usize];
            for &d in &ds {
                let ed = &edges[d as usize];
                // r - s = q - p: boxes of the two differences must overlap.
                if ed.lo.0 - ec.hi.0 > eb.hi.0 - ea.lo.0 || ed.hi.0 - ec.lo.0 < eb.lo.0 - ea.hi.0
                    || ed.lo.1 - ec.hi.1 > eb.hi.1 - ea.lo.1 || ed.hi.1 - ec.lo.1 < eb.lo.1 - ea.hi.1 {
                    continue;
                }
                rep.tuples_tested += 1;
                solve(edges, [a, b, d as usize, c as usize], rep);
            }
        }
    }
}

/// tuple = [edge of p, edge of q, edge of r, edge of s].
fn solve(edges: &[Edge], tup: [usize; 4], rep: &mut Report) {
    let [ea, eb, er, es] = tup.map(|i| &edges[i]);
    let (ka, u, kb, v) = (ea.a, ea.d, eb.a, eb.d);
    // s = (1-i)p + i q ; r = -i p + (1+i) q
    let s = Aff {
        k: (ka.0 + ka.1 - kb.1 - es.a.0, ka.1 - ka.0 + kb.0 - es.a.1),
        e: (u.0 + u.1, u.1 - u.0), f: (-v.1, v.0),
    };
    let r = Aff {
        k: (ka.1 + kb.0 - kb.1 - er.a.0, -ka.0 + kb.0 + kb.1 - er.a.1),
        e: (u.1, -u.0), f: (v.0 - v.1, v.0 + v.1),
    };
    // Equations: E*u + F*v + K = 0.
    let (e1, f1, k1) = (cross(s.e, es.d), cross(s.f, es.d), cross(s.k, es.d));
    let (e2, f2, k2) = (cross(r.e, er.d), cross(r.f, er.d), cross(r.k, er.d));
    let det = e1 * f2 - e2 * f1;
    if det == 0 { return solve_singular(edges, tup, &s, &r, (e1, f1, k1), (e2, f2, k2), rep); }
    let (mut nu, mut nv, mut dt) = (f1 * k2 - f2 * k1, e2 * k1 - e1 * k2, det);
    if dt < 0 { nu = -nu; nv = -nv; dt = -dt; }
    if nu < 0 || nu >= dt || nv < 0 || nv >= dt { return; }
    // Parameters of s and r on their edges: exact, via BigInt.
    let b = |x: i128| BigInt::from(x);
    let par = |m: &Aff, d: (i128, i128)| -> Option<BigRational> {
        let num = b(dot(m.k, d)) * b(dt) + b(dot(m.e, d)) * b(nu) + b(dot(m.f, d)) * b(nv);
        if num.is_negative() { return None; }
        let den = b(dot(d, d)) * b(dt);
        if num >= den { return None; }
        Some(BigRational::new(num, den))
    };
    let ts = match par(&s, es.d) { Some(t) => t, None => return };
    let tr = match par(&r, er.d) { Some(t) => t, None => return };
    let tu = BigRational::new(b(nu), b(dt));
    let tv = BigRational::new(b(nv), b(dt));
    let side2 = side2_at(edges, tup[0], tup[1], &tu, &tv);
    if side2.is_zero() { return; }
    let t = [tu, tv, tr, ts];
    // Canonical label: (edge, t) of p is the least among the four vertices.
    if (1..4).any(|j| (tup[j], &t[j]) < (tup[0], &t[0])) { return; }
    rep.squares.push(Square { edges: tup, t, side2 });
}

fn side2_at(edges: &[Edge], a: usize, bb: usize, u: &BigRational, v: &BigRational) -> BigRational {
    let (ea, eb) = (&edges[a], &edges[bb]);
    let dx = q(eb.a.0 - ea.a.0) + q(eb.d.0) * v - q(ea.d.0) * u;
    let dy = q(eb.a.1 - ea.a.1) + q(eb.d.1) * v - q(ea.d.1) * u;
    &dx * &dx + &dy * &dy
}

type RP = (BigRational, BigRational);

/// Clip a convex polygon (possibly degenerate) by e*u + f*v + k >= 0, exactly.
fn clip(poly: Vec<RP>, e: &BigInt, f: &BigInt, k: &BigInt) -> Vec<RP> {
    let val = |p: &RP| -> BigRational { &p.0 * e + &p.1 * f + k };
    let mut out: Vec<RP> = Vec::new();
    let n = poly.len();
    for i in 0..n {
        let (p, r) = (&poly[i], &poly[(i + 1) % n]);
        let (vp, vr) = (val(p), val(r));
        if !vp.is_negative() { out.push(p.clone()); }
        if (vp.is_positive() && vr.is_negative()) || (vp.is_negative() && vr.is_positive()) {
            let l = &vp / (&vp - &vr);
            out.push((&p.0 + (&r.0 - &p.0) * &l, &p.1 + (&r.1 - &p.1) * &l));
        }
    }
    out.dedup();
    while out.len() > 1 && out.first() == out.last() { out.pop(); }
    out
}

fn solve_singular(edges: &[Edge], tup: [usize; 4], s: &Aff, r: &Aff,
                  l1: (i128, i128, i128), l2: (i128, i128, i128), rep: &mut Report) {
    let one = q(1);
    let z = q(0);
    let mut poly = vec![(z.clone(), z.clone()), (one.clone(), z.clone()), (one.clone(), one.clone()), (z, one)];
    let mut half = |e: i128, f: i128, k: i128| -> bool {
        let p = std::mem::take(&mut poly);
        poly = clip(p, &e.into(), &f.into(), &k.into());
        !poly.is_empty()
    };
    for (e, f, k) in [l1, l2] {
        if !half(e, f, k) || !half(-e, -f, -k) { return; }
    }
    for (m, d) in [(s, edges[tup[3]].d), (r, edges[tup[2]].d)] {
        let (e, f, k) = (dot(m.e, d), dot(m.f, d), dot(m.k, d));
        if !half(e, f, k) || !half(-e, -f, dot(d, d) - k) { return; }
    }
    let ms = poly.iter().map(|(u, v)| side2_at(edges, tup[0], tup[1], u, v)).max().unwrap();
    if ms.is_zero() { return; }
    let mut vs = poly;
    vs.sort();
    vs.dedup();
    rep.families.push(Family { edges: tup, vertices: vs, max_side2: ms });
}

/// For every 4-tuple of edges that can carry a square whose four vertices are
/// within `delta` of the polygon, return an interval (in side length) containing
/// the sides of all such squares.  Intervals that lie below `min_side` are
/// dropped; everything else is conservative (outward).  Hence any s0 >= min_side
/// outside the union is the side of *no* delta-approximate square.
pub fn delta_side_ranges(poly: &[Pt], delta: i64, min_side: i64, threads: usize) -> Vec<(f64, f64)> {
    let edges = mk_edges(poly);
    let grid = Grid::new(&edges);
    // s=(1-i)p+iq, r=-ip+(1+i)q : total error at most (2+sqrt2) delta < 3.4143 delta.
    let w = (delta * 34143 + 9999) / 10000;
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let mut out = vec![];
        loop {
            let a = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if a >= edges.len() { return out; }
            ranges_edge(&edges, &grid, a, delta, w, min_side, &mut out);
        }
    };
    let mut all: Vec<(f64, f64)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads.max(1)).map(|_| sc.spawn(work)).collect();
        hs.into_iter().flat_map(|h| h.join().expect("worker panicked")).collect()
    });
    all.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let mut m: Vec<(f64, f64)> = vec![];
    for (l, h) in all {
        match m.last_mut() { Some(p) if l <= p.1 => p.1 = p.1.max(h), _ => m.push((l, h)) }
    }
    m
}

fn ranges_edge(edges: &[Edge], grid: &Grid, a: usize, delta: i64, w: i64, min_side: i64, out: &mut Vec<(f64, f64)>) {
    let ea = &edges[a];
    let (mut cs, mut ds) = (Vec::new(), Vec::new());
    let p0 = (ea.a.0 as i64, ea.a.1 as i64);
    let p1 = (p0.0 + ea.d.0 as i64, p0.1 + ea.d.1 as i64);
    let psum = rng(p0.0 + p0.1, p1.0 + p1.1);
    let pdif = rng(p0.1 - p0.0, p1.1 - p1.0);
    for b in a..edges.len() {
        let eb = &edges[b];
        let far = |l0: i64, h0: i64, l1: i64, h1: i64| (h0 - l1).abs().max((h1 - l0).abs()) as i128;
        let (dx, dy) = (far(ea.lo.0, ea.hi.0, eb.lo.0, eb.hi.0), far(ea.lo.1, ea.hi.1, eb.lo.1, eb.hi.1));
        if dx * dx + dy * dy < ((min_side - 2 * delta).max(0) as i128).pow(2) { continue; }
        let q0 = (eb.a.0 as i64, eb.a.1 as i64);
        let q1 = (q0.0 + eb.d.0 as i64, q0.1 + eb.d.1 as i64);
        grid.query(edges, (psum.0 - eb.hi.1 - w, pdif.0 + eb.lo.0 - w), (psum.1 - eb.lo.1 + w, pdif.1 + eb.hi.0 + w), a, &mut cs);
        if cs.is_empty() { continue; }
        let (qd, qs) = (rng(q0.0 - q0.1, q1.0 - q1.1), rng(q0.0 + q0.1, q1.0 + q1.1));
        grid.query(edges, (qd.0 + ea.lo.1 - w, qs.0 - ea.hi.0 - w), (qd.1 + ea.hi.1 + w, qs.1 - ea.lo.0 + w), a, &mut ds);
        for &c in &cs { for &d in &ds {
            let (ec, ed) = (&edges[c as usize], &edges[d as usize]);
            let z = 4 * delta; // error of (r-s)-(q-p)
            if ed.lo.0 - ec.hi.0 > eb.hi.0 - ea.lo.0 + z || ed.hi.0 - ec.lo.0 < eb.lo.0 - ea.hi.0 - z
                || ed.lo.1 - ec.hi.1 > eb.hi.1 - ea.lo.1 + z || ed.hi.1 - ec.lo.1 < eb.lo.1 - ea.hi.1 - z { continue; }
            let (ka, u, kb, v) = (ea.a, ea.d, eb.a, eb.d);
            let s = Aff { k: (ka.0 + ka.1 - kb.1 - ec.a.0, ka.1 - ka.0 + kb.0 - ec.a.1), e: (u.0 + u.1, u.1 - u.0), f: (-v.1, v.0) };
            let r = Aff { k: (ka.1 + kb.0 - kb.1 - ed.a.0, -ka.0 + kb.0 + kb.1 - ed.a.1), e: (u.1, -u.0), f: (v.0 - v.1, v.0 + v.1) };
            let mut poly = vec![(q(0), q(0)), (q(1), q(0)), (q(1), q(1)), (q(0), q(1))];
            let mut half = |e: i128, f: i128, k: i128| -> bool {
                let p = std::mem::take(&mut poly);
                poly = clip(p, &e.into(), &f.into(), &k.into());
                !poly.is_empty()
            };
            let mut ok = true;
            for (m, dd) in [(&s, ec.d), (&r, ed.d)] {
                let l2 = dot(dd, dd);
                let tol = w as i128 * (num_integer::Roots::sqrt(&l2) + 1);
                let (e, f, k) = (cross(m.e, dd), cross(m.f, dd), cross(m.k, dd));
                ok = ok && half(e, f, k + tol) && half(-e, -f, tol - k);
                let (e, f, k) = (dot(m.e, dd), dot(m.f, dd), dot(m.k, dd));
                ok = ok && half(e, f, k + tol) && half(-e, -f, l2 - k + tol);
                if !ok { break; }
            }
            if !ok { continue; }
            // Image of the clipped polygon under q - p; its norm range gives the sides.
            let im: Vec<(f64, f64)> = poly.iter().map(|(x, y)| {
                let gx = q(kb.0 - ka.0) + q(v.0) * y - q(u.0) * x;
                let gy = q(kb.1 - ka.1) + q(v.1) * y - q(u.1) * x;
                (gx.to_f64().unwrap(), gy.to_f64().unwrap())
            }).collect();
            let hi = im.iter().map(|z| z.0.hypot(z.1)).fold(0.0, f64::max);
            let n = im.len();
            let (mut lo, mut pos, mut neg) = (f64::INFINITY, false, false);
            for i in 0..n {
                let (g, h) = (im[i], im[(i + 1) % n]);
                let e = (h.0 - g.0, h.1 - g.1);
                let l = e.0 * e.0 + e.1 * e.1;
                let t = if l > 0.0 { (-(g.0 * e.0 + g.1 * e.1) / l).clamp(0.0, 1.0) } else { 0.0 };
                lo = lo.min((g.0 + t * e.0).hypot(g.1 + t * e.1));
                let c = g.0 * h.1 - g.1 * h.0;
                pos |= c > 0.0; neg |= c < 0.0;
            }
            if n >= 3 && !(pos && neg) { lo = 0.0; }
            // two extra units dominate every f64 rounding error (coordinates < 2^28)
            let sl = 2.0 * delta as f64 + 2.0;
            if hi + sl >= min_side as f64 { out.push(((lo - sl).max(0.0), hi + sl)); }
        } }
    }
}

/// Exact test that the closed polygon is simple (a Jordan curve).
pub fn is_simple(poly: &[Pt]) -> bool {
    let edges = mk_edges(poly);
    let grid = Grid::new(&edges);
    let n = edges.len();
    if n < 3 { return false; }
    let mut out = Vec::new();
    let orient = |a: (i128, i128), b: (i128, i128), c: (i128, i128)|
        cross((b.0 - a.0, b.1 - a.1), (c.0 - a.0, c.1 - a.1)).signum();
    for i in 0..n {
        let e = &edges[i];
        let e1 = (e.a.0 + e.d.0, e.a.1 + e.d.1);
        grid.query(&edges, e.lo, e.hi, i + 1, &mut out);
        for &j in &out {
            let j = j as usize;
            let g = &edges[j];
            let g1 = (g.a.0 + g.d.0, g.a.1 + g.d.1);
            if j == i + 1 || (i == 0 && j == n - 1) {
                // Adjacent edges may only share their common endpoint: reject folding back.
                if cross(e.d, g.d) == 0 && dot(e.d, g.d) < 0 { return false; }
                continue;
            }
            let (o1, o2) = (orient(e.a, e1, g.a), orient(e.a, e1, g1));
            let (o3, o4) = (orient(g.a, g1, e.a), orient(g.a, g1, e1));
            // Boxes already overlap, so this covers the collinear case too.
            if o1 * o2 <= 0 && o3 * o4 <= 0 { return false; }
        }
    }
    true
}

pub fn diam2(poly: &[Pt]) -> i128 {
    let mut m = 0;
    for i in 0..poly.len() { for j in 0..i {
        let d = ((poly[i].0 - poly[j].0) as i128, (poly[i].1 - poly[j].1) as i128);
        m = m.max(dot(d, d));
    } }
    m
}

pub fn twice_area(poly: &[Pt]) -> i128 {
    let n = poly.len();
    (0..n).map(|i| {
        let (p, r) = (poly[i], poly[(i + 1) % n]);
        p.0 as i128 * r.1 as i128 - p.1 as i128 * r.0 as i128
    }).sum()
}

/// How the counter-clockwise vertices p,q,r,s are met along the polygon:
/// +1 in cyclic order p,q,r,s ; -1 in reverse cyclic order ; 0 otherwise.
pub fn cyclic_type(sq: &Square) -> i32 {
    let key: Vec<BigRational> = (0..4).map(|j| q(sq.edges[j] as i128) + &sq.t[j]).collect();
    let mut idx = [0usize, 1, 2, 3];
    idx.sort_by(|&x, &y| key[x].cmp(&key[y]));
    let k = idx.iter().position(|&x| x == 0).unwrap();
    match (idx[(k + 1) % 4], idx[(k + 2) % 4]) { (1, 2) => 1, (3, 2) => -1, _ => 0 }
}

/// f64 estimate of the robustness radius (see Theorem "certificate" in the paper):
/// every continuous curve that stays delta-close to the four edges has a square.
pub fn robust_radius(poly: &[Pt], sq: &Square) -> f64 {
    let n = poly.len();
    let d: Vec<(f64, f64)> = sq.edges.iter().map(|&e| {
        let (p, r) = (poly[e], poly[(e + 1) % n]);
        ((r.0 - p.0) as f64, (r.1 - p.1) as f64)
    }).collect();
    // Unknowns (tp,tq,tr,ts); equations s-(1-i)p-iq=0, r+ip-(1+i)q=0.
    let (p, qq, r, s) = (d[0], d[1], d[2], d[3]);
    let mut m = [
        [-(p.0 + p.1), qq.1, 0.0, s.0], [p.0 - p.1, -qq.0, 0.0, s.1],
        [-p.1, -(qq.0 - qq.1), r.0, 0.0], [p.0, -(qq.0 + qq.1), r.1, 0.0]];
    let mut inv = [[0.0; 4]; 4];
    for i in 0..4 { inv[i][i] = 1.0; }
    for c in 0..4 {
        let pv = (c..4).max_by(|&i, &j| m[i][c].abs().total_cmp(&m[j][c].abs())).unwrap();
        m.swap(c, pv); inv.swap(c, pv);
        let x = m[c][c];
        if x == 0.0 { return 0.0; }
        for j in 0..4 { m[c][j] /= x; inv[c][j] /= x; }
        for i in 0..4 { if i != c {
            let y = m[i][c];
            for j in 0..4 { m[i][j] -= y * m[c][j]; inv[i][j] -= y * inv[c][j]; }
        } }
    }
    let t: Vec<f64> = sq.t.iter().map(|x| x.to_f64().unwrap()).collect();
    let mut best = f64::INFINITY;
    let mut shift = [0.0; 4]; // point displacement per unit delta
    for j in 0..4 {
        let w = inv[j];
        // coefficient functionals of the errors at p,q,r,s
        let cs = (w[0].hypot(w[1]), w[2].hypot(w[3]));
        let cp = (-w[0] + w[1] + w[3]).hypot(-w[0] - w[1] - w[2]);
        let cq = (-w[1] - w[2] - w[3]).hypot(w[0] + w[2] - w[3]);
        let c = cs.0 + cs.1 + cp + cq;
        best = best.min(t[j].min(1.0 - t[j]) / c);
        shift[j] = c * d[j].0.hypot(d[j].1) + 1.0;
    }
    let side = sq.side2.to_f64().unwrap().sqrt();
    // also keep the perturbed square non-degenerate
    let sh = (0..4).map(|j| shift[j] + shift[(j + 1) % 4]).fold(f64::INFINITY, f64::min);
    best.min(0.999 * side / sh)
}

/// Parse "x y" integer pairs, one per line; '#' starts a comment.
pub fn parse(s: &str) -> Result<Vec<Pt>, String> {
    let mut v = Vec::new();
    for (i, l) in s.lines().enumerate() {
        let l = l.split('#').next().unwrap().trim();
        if l.is_empty() { continue; }
        let mut it = l.split(|c: char| c.is_whitespace() || c == ',').filter(|x| !x.is_empty()).map(|x| x.parse::<i64>());
        match (it.next(), it.next(), it.next()) {
            (Some(Ok(x)), Some(Ok(y)), None) => v.push((x, y)),
            _ => return Err(format!("line {}: expected two integers", i + 1)),
        }
    }
    if v.len() < 3 { return Err("need at least 3 vertices".into()); }
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Independent brute force: every ordered 4-tuple of edges, no pruning.
    fn brute(poly: &[Pt]) -> Report {
        let e = mk_edges(poly);
        let n = e.len();
        let mut rep = Report::default();
        for a in 0..n { for b in a..n { for c in a..n { for d in a..n { solve(&e, [a, b, c, d], &mut rep); } } } }
        rep.squares.sort_by(|x, y| y.side2.cmp(&x.side2).then(x.edges.cmp(&y.edges)));
        rep
    }
    fn lcg(s: &mut u64) -> f64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (*s >> 33) as f64 / (1u64 << 31) as f64 }

    #[test]
    fn right_triangle() {
        // legs 3,6: corner square has side ab/(a+b)=2; hypotenuse square abc/(ab+c^2)
        let r = find_squares(&[(0, 0), (6, 0), (0, 3)], 0, 1);
        assert_eq!(r.squares.len() + r.families.len() >= 2, true);
        assert_eq!(r.s_max2().unwrap(), q(4));
    }
    #[test]
    fn square_is_a_family_with_full_side() {
        let r = find_squares(&[(0, 0), (10, 0), (10, 10), (0, 10)], 0, 1);
        assert!(!r.families.is_empty());
        assert_eq!(r.s_max2().unwrap(), q(100));
    }
    #[test]
    fn obtuse_triangle_has_one_square() {
        let r = find_squares(&[(0, 0), (1000, 0), (-300, 400)], 0, 1);
        assert_eq!(r.squares.len(), 1);
    }
    #[test]
    fn pruned_equals_brute_force_and_parity_odd() {
        let mut seed = 12345u64;
        let mut done = 0;
        while done < 60 {
            let n = 5 + (lcg(&mut seed) * 8.0) as usize;
            let poly: Vec<Pt> = (0..n).map(|k| {
                let th = std::f64::consts::TAU * (k as f64 + 0.7 * lcg(&mut seed)) / n as f64;
                let r = 1e6 * (0.15 + lcg(&mut seed));
                ((r * th.cos()) as i64, (r * th.sin()) as i64)
            }).collect();
            if !is_simple(&poly) || twice_area(&poly) <= 0 { continue; }
            let x = find_squares(&poly, 0, 1);
            let y = brute(&poly);
            assert_eq!(x.squares.len(), y.squares.len());
            for (p, w) in x.squares.iter().zip(&y.squares) { assert_eq!(p.side2, w.side2); }
            if x.families.is_empty() {
                let c = x.squares.iter().filter(|s| cyclic_type(s) == 1).count();
                assert_eq!(c % 2, 1, "ccw cyclic squares must be odd");
                let c = x.squares.iter().filter(|s| cyclic_type(s) == -1).count();
                assert_eq!(c % 2, 0, "cw cyclic squares must be even");
            }
            done += 1;
        }
    }
    #[test]
    fn delta_ranges_contain_all_squares() {
        let p = [(0, 0), (1000, 0), (870, 700), (400, 560), (-200, 900)];
        let rs = delta_side_ranges(&p, 3, 0, 1);
        for s in find_squares(&p, 0, 1).squares {
            let x = s.side2.to_f64().unwrap().sqrt();
            assert!(rs.iter().any(|r| r.0 <= x && x <= r.1));
        }
    }
    #[test]
    fn simplicity() {
        assert!(is_simple(&[(0, 0), (4, 0), (4, 4), (0, 4)]));
        assert!(!is_simple(&[(0, 0), (4, 4), (4, 0), (0, 4)]));
        assert!(!is_simple(&[(0, 0), (4, 0), (2, 0), (2, 5)]));
    }
}
