import Horizon

namespace XausaOdd

open Finset

theorem totient_divisor_bound {n d : ℕ} (hn : 0 < n) (hd : 1 < d) (hdiv : d ∣ n) :
    n.totient + n / d ≤ n := by
  let good := (range n).filter (fun x => n.Coprime x)
  let bad := (range n).filter (fun x => d ∣ x + 1)
  have hbad : bad.card = n / d := Nat.card_multiples n d
  have hgood : good.card = n.totient := (Nat.totient_eq_card_coprime n).symm
  let f : ℕ → ℕ := fun x => if x + 1 = n then 0 else x + 1
  let actualBad := (range n).filter (fun x => d ∣ x)
  have maps : Set.MapsTo f (↑bad : Set ℕ) (↑actualBad : Set ℕ) := by
    intro x hx
    have hx' := mem_filter.mp hx
    have xlt := mem_range.mp hx'.1
    change f x ∈ actualBad
    apply mem_filter.mpr
    by_cases hxn : x + 1 = n
    · simp [f, hxn, hn]
    · exact ⟨mem_range.mpr (by dsimp [f]; rw [ite_eq_right hxn]; omega),
        by simpa [f, hxn] using hx'.2⟩
  have injective : (↑bad : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    dsimp [f] at hxy
    split at hxy <;> split at hxy <;> omega
  have hcard := card_le_card_of_injOn f maps injective
  have hdis : Disjoint good actualBad := by
    apply disjoint_left.mpr
    intro x hx hy
    have hp := (mem_filter.mp hx).2
    exact Nat.not_coprime_of_dvd_of_dvd hd hdiv (mem_filter.mp hy).2 hp
  have hsub : good ∪ actualBad ⊆ range n := by
    intro x hx
    rcases mem_union.mp hx with hm | hm
    · exact (mem_filter.mp hm).1
    · exact (mem_filter.mp hm).1
  have hu := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_range] at hu
  omega

theorem inner_step_bound {i t d M : ℕ} (hd : 1 < d)
    (hdiv : d ∣ 2*i+1+t) (hcap : (d-1)*(2*i+1+t) ≤ d*M) :
    applyOdd i t ≤ M := by
  have raw := totient_divisor_bound (by positivity : 0 < 2*i+1+t) hd hdiv
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  have hn := Nat.mod_add_div (2*i+1+t) d
  have hle := Nat.mul_le_mul_left d raw
  have eq : d * ((2*i+1+t) / d) = 2*i+1+t := by omega
  have tot : d * (2*i+1+t).totient ≤ (d-1)*(2*i+1+t) := by
    rw [Nat.mul_add, eq] at hle
    rw [Nat.sub_mul, one_mul]
    omega
  exact (Nat.le_of_mul_le_mul_left (tot.trans hcap) (by omega : 0 < d))

theorem all_horizons_from_invariant (start : ℕ) (limit : ℕ → ℕ)
    (closed : ∀ i ≥ start, ∀ t ≤ limit (i+1), applyOdd i t ≤ limit i)
    (outer : ∀ t ≤ limit start, (List.range start).foldr applyOdd t = 20) :
    ∀ top, start ≤ top → xausaOdd top = 20 := by
  have inv (top i : ℕ) (lo : start ≤ i) (hi : i ≤ top) : segment i top ≤ limit i := by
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
      unfold segment
      rw [step, List.foldr_cons]
      exact closed i lo _ (ih (i+1) (by omega) (by omega) (by omega))
  intro top htop
  exact (split_at_cut top start htop).trans (outer _ (inv top start le_rfl htop))

#print axioms totient_divisor_bound
#print axioms inner_step_bound
#print axioms all_horizons_from_invariant
end XausaOdd
