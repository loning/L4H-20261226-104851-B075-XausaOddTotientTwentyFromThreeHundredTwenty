import Target
import Mathlib

namespace XausaOdd

def applyOdd (i t : ℕ) : ℕ := Nat.totient (2*i+1+t)

def segment (cut top : ℕ) : ℕ :=
  ((List.range top).drop cut).foldr applyOdd 0

lemma split_at_cut (top cut : ℕ) (le : cut ≤ top) :
    xausaOdd top = (List.range cut).foldr applyOdd (segment cut top) := by
  unfold xausaOdd segment applyOdd
  conv_lhs => rw [← List.take_append_drop cut (List.range top)]
  rw [List.foldr_append, List.take_range, Nat.min_eq_left le]

def horizons (top : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (insert 0 (horizons top k)).image (applyOdd (top-(k+1)))

lemma horizon_contains (stop cut top : ℕ) (below : cut ≤ top) (above : top ≤ stop) :
    segment cut top ∈ insert 0 (horizons stop (stop-cut)) := by
  have lift (k : ℕ) (hle : k ≤ stop) :
      (stop-k) ≤ top → segment (stop-k) top ∈ insert 0 (horizons stop k) := by
    induction k with
    | zero =>
      intro _
      have drop_all : (List.range top).drop stop = [] := List.drop_eq_nil_of_le (by simpa using above)
      simp [segment, horizons, drop_all]
    | succ k ih =>
      intro lower
      by_cases equal : stop-(k+1) = top
      · have drop_all : (List.range top).drop top = [] := List.drop_eq_nil_of_le (by simp)
        simp [segment, equal, drop_all]
      have next_lt : stop-(k+1) < top := by omega
      have sub_index : stop-k = stop-(k+1)+1 := by omega
      have drop_cons (m n : ℕ) (lt : m < n) :
          (List.range n).drop m = m :: (List.range n).drop (m+1) := by
        exact List.drop_eq_getElem_cons (by simpa) |>.trans
          (congrArg (fun x => x :: (List.range n).drop (m+1)) (List.getElem_range (by simpa)))
      unfold segment
      rw [drop_cons _ _ next_lt, List.foldr_cons, ← sub_index, horizons]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (ih (by omega) (by omega))
  have max_cut : cut ≤ stop := below.trans above
  simpa [Nat.sub_sub_self max_cut] using lift (stop-cut) (by omega) (by omega)

theorem finiteBlockTransfer (start stop : ℕ)
    (check : ∀ t ∈ insert 0 (horizons stop (stop-start)),
      (List.range start).foldr applyOdd t = 20) :
    ∀ top, start ≤ top → top ≤ stop → xausaOdd top = 20 := by
  intro top lo hi
  exact (split_at_cut top start lo).trans (check _ (horizon_contains stop start top lo hi))



theorem horizon_only_reachable (stop k t : ℕ) (hle : k ≤ stop)
    (member : t ∈ insert 0 (horizons stop k)) :
    ∃ top, stop-k ≤ top ∧ top ≤ stop ∧ segment (stop-k) top = t := by
  induction k generalizing t with
  | zero =>
    have eq : t = 0 := by simpa [horizons] using member
    subst t
    refine ⟨stop, by omega, le_rfl, ?_⟩
    have drop_all : (List.range stop).drop stop = [] := List.drop_eq_nil_of_le (by simp)
    simp [segment, drop_all]
  | succ k ih =>
    rw [horizons, Finset.mem_insert] at member
    rcases member with zero | member
    · subst t
      refine ⟨stop-(k+1), le_rfl, by omega, ?_⟩
      have drop_all : (List.range (stop-(k+1))).drop (stop-(k+1)) = [] :=
        List.drop_eq_nil_of_le (by simp)
      simp [segment, drop_all]
    · obtain ⟨u, inside, exact_value⟩ := Finset.mem_image.mp member
      subst t
      obtain ⟨top, lo, hi, equ⟩ := ih u (by omega) inside
      have sub_index : stop-k = stop-(k+1)+1 := by omega
      refine ⟨top, by omega, hi, ?_⟩
      have lt : stop-(k+1) < top := by omega
      have drop_cons (m n : ℕ) (lt : m < n) :
          (List.range n).drop m = m :: (List.range n).drop (m+1) := by
        exact List.drop_eq_getElem_cons (by simpa) |>.trans
          (congrArg (fun x => x :: (List.range n).drop (m+1)) (List.getElem_range (by simpa)))
      unfold segment at equ ⊢
      rw [drop_cons _ _ lt, List.foldr_cons, ← sub_index, equ]

theorem exact_horizons (stop cut t : ℕ) (hle : cut ≤ stop) :
    t ∈ insert 0 (horizons stop (stop-cut)) ↔
      ∃ top, cut ≤ top ∧ top ≤ stop ∧ segment cut top = t := by
  constructor
  · intro member
    simpa [Nat.sub_sub_self hle] using horizon_only_reachable stop (stop-cut) t (by omega) member
  · rintro ⟨top, lo, hi, rfl⟩
    exact horizon_contains stop cut top lo hi

end XausaOdd

#print axioms XausaOdd.finiteBlockTransfer
#print axioms XausaOdd.exact_horizons
