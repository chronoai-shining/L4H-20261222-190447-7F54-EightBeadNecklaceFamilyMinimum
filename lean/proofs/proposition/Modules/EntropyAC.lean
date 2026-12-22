import Target
import Histogram

def nACMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.1, ω.2.2.1)
def nACProfiles : Finset (ℕ × ℕ) := {(2,0), (0,1), (0,0)}
theorem nACClassify : ∀ y : Fin 4 × Fin 4, nProfile nACMap y ∈ nACProfiles := by decide +kernel

theorem nACCount0 : nCount nACMap (2, 0) = 4 := by decide +kernel
theorem nACCount1 : nCount nACMap (0, 1) = 8 := by decide +kernel
theorem nACCount2 : nCount nACMap (0, 0) = 4 := by decide +kernel

theorem nACEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nACMap = 4 * nValue p (2, 0) + 8 * nValue p (0, 1) := by
  rw [nHistogram p nACMap nACProfiles nACClassify]
  unfold nACProfiles
  norm_num [Finset.sum_insert, nACCount0, nACCount1, nACCount2, nValue, Real.negMulLog_zero]
