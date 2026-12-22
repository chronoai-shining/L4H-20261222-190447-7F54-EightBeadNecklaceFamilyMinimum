import Target
import Histogram
import EntropyAB

theorem necklaceAB (p : Fin 2 → ℝ) (hp : ∑ j, p j = 1/8) :
    ∀ a b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, familyLaw 2 p (a,b,c,d) = necklaceLaw 4 (a,b) := by
  have hg : ∀ a b : Fin 4,
      nProfile nABMap (a,b) =
        if b.val = a.val ∨ b.val = (a.val+1)%4 then (1,1) else (0,0) := by
    decide +kernel
  intro a b
  -- Read the fibre sum by grouping its first two coordinates.
  have heq : (∑ ω ∈ Finset.univ.filter (fun ω : NAtom => nABMap ω = (a,b)), familyLaw 2 p ω) =
      ∑ c : Fin 4, ∑ d : Fin 4, familyLaw 2 p (a,b,c,d) := by
    rw [Finset.sum_filter]
    simp only [nABMap, Prod.mk.injEq]
    have hsplit : (∑ ω : NAtom, if ω.1 = a ∧ ω.2.1 = b then familyLaw 2 p ω else 0) =
      ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        if a' = a ∧ b'=b then familyLaw 2 p (a',b',c,d) else 0 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a' _
      rw [← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b' _
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [hsplit]
    symm
    calc
      _ = ∑ a' : Fin 4, if a'=a then ∑ c : Fin 4, ∑ d : Fin 4, familyLaw 2 p (a,b,c,d) else 0 := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a' _
        by_cases ha : a'=a
        · subst a'; simp
        · simp [ha]
  rw [← heq,nFiber,hg]
  rw [Fin.sum_univ_two] at hp
  unfold necklaceLaw
  change _ = if b.val = a.val ∨ b.val = (a.val+1)%4 then _ else _
  split <;> norm_num
  exact hp
