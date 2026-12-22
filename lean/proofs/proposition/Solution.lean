import Target
import Histogram
import LogMinimum
import Compute
import Marginal

private theorem nNonnegative (p : Fin 2 → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∀ ω : NAtom, 0 ≤ familyLaw 2 p ω := by
  intro ω
  have eq : familyLaw 2 p ω = ∑ j : Fin 2, if nEdge j ω then p j else 0 := rfl
  rw [eq]
  exact Finset.sum_nonneg (fun j _ => by split; exact hp j; exact le_rfl)

theorem wishpool_solution : wishpool_target_prop := by
  have hs : (∑ j : Fin 2, (![1/10,1/40] : Fin 2 → ℝ) j) = 1/8 := by
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨⟨nNonnegative _ ?_,necklaceAB _ hs⟩,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num
  · rw [nFamilyValue _ hs]
    convert necklaceLogAt using 2 <;> norm_num
  · intro p hpos hp
    rw [nFamilyValue p hp]
    apply necklaceLogBound
    · exact mul_nonneg (by norm_num) (hpos _)
    · exact mul_nonneg (by norm_num) (hpos _)
    · rw [Fin.sum_univ_two] at hp
      linarith
