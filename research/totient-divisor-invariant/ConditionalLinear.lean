import TotientBounds

namespace XausaOdd

theorem linearInvariantFromDivisor {D : ℕ}
    (hD : 1 < D)
    (actual : ∀ i top : ℕ, 400 ≤ i → i+1 < top →
      ∃ d : ℕ, 1 < d ∧ d ≤ D ∧ d ∣ 2*i+1+segment (i+1) top) :
    ∀ i top : ℕ, 400 ≤ i → i ≤ top → segment i top ≤ 2*D*(i+D) := by
  intro i top hlo hhi
  induction k : top - i generalizing i with
  | zero =>
    have equ : i = top := by omega
    have drop_all : (List.range top).drop top = [] := List.drop_eq_nil_of_le (by simp)
    simp [segment, equ, drop_all]
  | succ k ih =>
    have hlt : i < top := by omega
    have step : (List.range top).drop i = i :: (List.range top).drop (i+1) :=
      (List.drop_eq_getElem_cons (by simpa using hlt)).trans
        (congrArg (fun x => x :: (List.range top).drop (i+1)) (List.getElem_range (by simpa using hlt)))
    by_cases seedCase : top = i+1
    · have drop_all : (List.range top).drop (i+1) = [] :=
        List.drop_eq_nil_of_le (by simp [seedCase])
      unfold segment
      rw [step, drop_all, List.foldr_cons, List.foldr_nil]
      simp only [applyOdd, Nat.add_zero]
      have hbase := Nat.totient_le (2*i+1)
      have hcap : 2*i+1 ≤ 2*D*(i+D) := by nlinarith
      exact hbase.trans hcap
    obtain ⟨d, hd, dD, div⟩ := actual i top hlo (by omega)
    have tail := ih (i+1) (by omega) (by omega) (by omega)
    have ds : 0 < d := by omega
    let t := segment (i+1) top
    have tcap : t ≤ 2*D*(i+1+D) := tail
    have upper : (d-1)*(2*i+1+t) ≤ d * (2*D*(i+D)) := by
      have Dn : d - 1 + 1 = d := by omega
      have w1 : (d-1)*(2*i+1+t) ≤ (d-1)*(2*i+1+2*D*(i+1+D)) :=
        Nat.mul_le_mul_left _ (by omega)
      have w2 : d * (2*D*(i+D)) =
          (d-1) * (2*D*(i+D)) + 2*D*(i+D) := by
        calc
          d * (2*D*(i+D)) = (d-1+1) * (2*D*(i+D)) := by rw [Dn]
          _ = _ := by rw [Nat.add_mul, one_mul]
      have w3 : (d-1)*(2*i+1+2*D) ≤ 2*D*(i+D) := by
        have h := Nat.mul_le_mul_right (2*i+1+2*D) (show d-1 ≤ D-1 by omega)
        have eq : D-1+1=D := by omega
        nlinarith
      calc
        _ ≤ (d-1)*(2*i+1+2*D*(i+1+D)) := w1
        _ = (d-1)*(2*D*(i+D)) + (d-1)*(2*i+1+2*D) := by ring
        _ ≤ _ := by rw [w2]; exact Nat.add_le_add_left w3 _
    unfold segment
    rw [step, List.foldr_cons]
    exact inner_step_bound hd div upper

end XausaOdd

#print axioms XausaOdd.linearInvariantFromDivisor

namespace XausaOdd

theorem no_uniform_divisor_at_seed (D : ℕ) :
    ¬ (∀ i top : ℕ, 400 ≤ i → i < top →
      ∃ d : ℕ, 1 < d ∧ d ≤ D ∧ d ∣ 2*i+1+segment (i+1) top) := by
  intro h
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (D + 803)
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨d, hd, hD, hdvd⟩ := h i (i + 1) (by omega) (by omega)
  have drop_all : (List.range (i + 1)).drop (i + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  have seed : segment (i + 1) (i + 1) = 0 := by simp [segment, drop_all]
  rw [seed, Nat.add_zero, ← hi] at hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · omega
  · omega

end XausaOdd

#print axioms XausaOdd.no_uniform_divisor_at_seed
