//! gap FILE DELTA MIN_SIDE [THREADS]
//! Certified gaps: scales s0 >= MIN_SIDE at which no square with vertices within
//! DELTA of the polygon exists, with the parity of the squares above each gap.
//! Odd parity => every closed curve uniformly DELTA-close to the polygon inscribes
//! a square of side > s0 (Theorem "gap certificate").
use num_traits::ToPrimitive;
use square_finder::*;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let poly = parse(&std::fs::read_to_string(&a[0]).unwrap()).unwrap();
    let (delta, ms): (i64, i64) = (a[1].parse().unwrap(), a[2].parse().unwrap());
    let th = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(4);
    let diam = (diam2(&poly) as f64).sqrt();
    let rep = find_squares(&poly, 0, th);
    let sides: Vec<f64> = rep.squares.iter().map(|s| s.side2.to_f64().unwrap().sqrt()).collect();
    println!("n {} simple {} delta/diam {:.3e} squares {} families {}", poly.len(), is_simple(&poly), delta as f64 / diam, sides.len(), rep.families.len());
    let mut last = ms as f64;
    let show = |lo: f64, hi: f64| {
        let s0 = ((lo + hi) / 2.0).floor();
        if hi - lo < 4.0 { return; }
        let above = rep.squares.iter().zip(&sides).filter(|(_, &x)| x > s0);
        let cnt = above.clone().count();
        let bad = above.filter(|(s, _)| s.t.iter().any(|t| t.numer().to_i64() == Some(0))).count()
            + rep.families.iter().filter(|f| f.max_side2.to_f64().unwrap().sqrt() > s0).count();
        println!("GAP ({lo:.0}, {hi:.0}) = ({:.5}, {:.5})*diam  s0 {s0:.0}  squares above {cnt}  nongeneric {bad}  {}", lo / diam, hi / diam,
            if cnt % 2 == 1 && bad == 0 { "CERTIFIED" } else { "-" });
    };
    for (l, h) in delta_side_ranges(&poly, delta, ms, th) {
        if l > last { show(last, l); }
        last = last.max(h);
    }
}
