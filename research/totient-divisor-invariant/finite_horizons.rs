use std::time::Instant;

fn totient_sieve(limit: usize) -> Vec<u32> {
    let mut totients: Vec<_> = (0..=limit as u32).collect();
    for prime in 2..=limit {
        if totients[prime] == prime as u32 {
            for multiple in (prime..=limit).step_by(prime) {
                totients[multiple] -= totients[multiple] / prime as u32;
            }
        }
    }
    totients
}

fn apply_layer(states: &mut Vec<u32>, index: u32, totients: &[u32]) {
    for state in states.iter_mut() {
        *state = totients[(2 * index + 1 + *state) as usize];
    }
    states.sort_unstable();
    states.dedup();
}

fn main() {
    let start = Instant::now();
    let upper: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!((10_000..=2_000_000).contains(&upper));
    let cut = 400;
    let mut totients = totient_sieve((4 * upper).max(2_005_000) as usize);
    let mut states = Vec::new();
    let mut max_states = 0;
    let mut max_argument = 0;
    for index in (cut..upper).rev() {
        // The horizon at index + 1 enters here with its empty tail.
        states.push(0);
        max_argument = max_argument.max(2 * index + 1 + states.iter().max().unwrap());
        if max_argument as usize >= totients.len() {
            totients = totient_sieve(2 * max_argument as usize);
        }
        apply_layer(&mut states, index, &totients);
        max_states = max_states.max(states.len());
    }

    states.push(0);
    let max_at_cut = *states.iter().max().unwrap();
    for index in (0..cut).rev() {
        apply_layer(&mut states, index, &totients);
    }
    assert_eq!(states, [20]);

    for horizon in 319..cut {
        let mut value = 0;
        for index in (0..horizon).rev() {
            value = totients[(2 * index + 1 + value) as usize];
        }
        let expected = if horizon == 319 { 48 } else { 20 };
        assert_eq!(value, expected, "horizon {horizon}");
    }

    println!(
        "horizons=320..={upper} all_20=true value_at_319=48 max_states={max_states} \
         max_inner_argument={max_argument} max_at_cut_{cut}={max_at_cut} elapsed_ms={}",
        start.elapsed().as_millis()
    );
}
