import Target
import Histogram

def nABCMap : NAtom → Fin 4 × Fin 4 × Fin 4 := fun ω => (ω.1, ω.2.1, ω.2.2.1)
def nABCProfiles : Finset (ℕ × ℕ) := {(1,0), (0,1), (0,0)}
theorem nABCClassify : ∀ y : Fin 4 × Fin 4 × Fin 4, nProfile nABCMap y ∈ nABCProfiles := by decide +kernel

theorem nABCCount0 : nCount nABCMap (1, 0) = 8 := by decide +kernel
theorem nABCCount1 : nCount nABCMap (0, 1) = 8 := by decide +kernel
theorem nABCCount2 : nCount nABCMap (0, 0) = 48 := by decide +kernel

theorem nABCEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nABCMap = 8 * nValue p (1, 0) + 8 * nValue p (0, 1) := by
  rw [nHistogram p nABCMap nABCProfiles nABCClassify]
  unfold nABCProfiles
  norm_num [Finset.sum_insert, nABCCount0, nABCCount1, nABCCount2, nValue, Real.negMulLog_zero]
