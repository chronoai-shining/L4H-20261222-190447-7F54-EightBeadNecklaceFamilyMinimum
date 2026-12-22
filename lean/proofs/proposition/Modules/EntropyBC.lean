import Target
import Histogram

def nBCMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.2.1, ω.2.2.1)
def nBCProfiles : Finset (ℕ × ℕ) := {(1,1), (0,0)}
theorem nBCClassify : ∀ y : Fin 4 × Fin 4, nProfile nBCMap y ∈ nBCProfiles := by decide +kernel

theorem nBCCount0 : nCount nBCMap (1, 1) = 8 := by decide +kernel
theorem nBCCount1 : nCount nBCMap (0, 0) = 8 := by decide +kernel

theorem nBCEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nBCMap = 8 * nValue p (1, 1) := by
  rw [nHistogram p nBCMap nBCProfiles nBCClassify]
  unfold nBCProfiles
  norm_num [Finset.sum_insert, nBCCount0, nBCCount1, nValue, Real.negMulLog_zero]
