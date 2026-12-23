use num_traits::ToPrimitive;
use square_finder::*;

const USAGE: &str = "usage: square_finder FILE [--min-side N] [--threads N] [--top N] [--json]
FILE has one integer vertex 'x y' per line.  All squares are enumerated exactly.";

fn main() {
    let mut args = std::env::args().skip(1);
    let (mut file, mut min_side, mut threads, mut top, mut json) = (None, 0i64, 4usize, 10usize, false);
    while let Some(a) = args.next() {
        let mut num = || args.next().and_then(|x| x.parse::<i64>().ok()).unwrap_or_else(|| die(USAGE));
        match a.as_str() {
            "--min-side" => min_side = num(),
            "--threads" => threads = num() as usize,
            "--top" => top = num() as usize,
            "--json" => json = true,
            _ if a.starts_with("--") => die(USAGE),
            _ => file = Some(a),
        }
    }
    let file = file.unwrap_or_else(|| die(USAGE));
    let txt = std::fs::read_to_string(&file).unwrap_or_else(|e| die(&format!("{file}: {e}")));
    let poly = parse(&txt).unwrap_or_else(|e| die(&e));
    let simple = is_simple(&poly);
    let sgn = twice_area(&poly).signum() as i32;
    let r = find_squares(&poly, min_side, threads);
    let diam = (diam2(&poly) as f64).sqrt();
    let smax2 = r.s_max2();
    let ratio = smax2.as_ref().map(|s| s.to_f64().unwrap().sqrt() / diam).unwrap_or(0.0);
    let ct: Vec<i32> = r.squares.iter().map(|s| sgn * cyclic_type(s)).collect();
    let graceful = ct.iter().filter(|&&c| c == 1).count();
    let rob = r.squares.iter().map(|s| robust_radius(&poly, s)).fold(0.0, f64::max);
    if json {
        let sq: Vec<String> = r.squares.iter().zip(&ct).take(top).map(|(s, c)| format!(
            "{{\"edges\":{:?},\"t\":[{}],\"side2\":\"{}\",\"side\":{},\"cyclic\":{},\"robust_radius\":{:e}}}",
            s.edges, s.t.iter().map(|t| format!("\"{t}\"")).collect::<Vec<_>>().join(","),
            s.side2, s.side2.to_f64().unwrap().sqrt(), c, robust_radius(&poly, s))).collect();
        println!("{{\"n\":{},\"simple\":{},\"diam\":{},\"num_squares\":{},\"num_cyclic_ccw\":{},\"num_families\":{},\"s_max2\":\"{}\",\"s_max_over_diam\":{},\"max_robust_radius\":{:e},\"tuples_tested\":{},\"min_side\":{},\"squares\":[{}]}}",
            poly.len(), simple, diam, r.squares.len(), graceful, r.families.len(),
            smax2.map(|s| s.to_string()).unwrap_or("0".into()), ratio, rob, r.tuples_tested, min_side, sq.join(","));
    } else {
        println!("vertices {}  simple(exact) {}  diam {:.6}", poly.len(), simple, diam);
        println!("isolated squares {}  (positively cyclic: {})  degenerate families {}  tuples solved {}", r.squares.len(), graceful, r.families.len(), r.tuples_tested);
        println!("s_max/diam = {ratio:.9}   best robustness radius/diam = {:.3e}", rob / diam);
        for (s, c) in r.squares.iter().zip(&ct).take(top) {
            println!("  side/diam {:.9} edges {:?} cyclic {:+} robust/diam {:.3e}", s.side2.to_f64().unwrap().sqrt() / diam, s.edges, c, robust_radius(&poly, s) / diam);
        }
        for f in r.families.iter().take(top) {
            println!("  family edges {:?} max side/diam {:.9} ({} extreme points)", f.edges, f.max_side2.to_f64().unwrap().sqrt() / diam, f.vertices.len());
        }
    }
}

fn die(m: &str) -> ! { eprintln!("{m}"); std::process::exit(2) }
