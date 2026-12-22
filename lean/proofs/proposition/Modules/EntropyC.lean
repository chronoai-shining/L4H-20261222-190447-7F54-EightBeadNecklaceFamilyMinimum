import Target
import Histogram

def nCMap : NAtom → Fin 4 := fun ω => ω.2.2.1
def nCProfiles : Finset (ℕ × ℕ) := {(2,2)}
theorem nCClassify : ∀ y : Fin 4, nProfile nCMap y ∈ nCProfiles := by decide +kernel

theorem nCCount0 : nCount nCMap (2, 2) = 4 := by decide +kernel

theorem nCEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nCMap = 4 * nValue p (2, 2) := by
  rw [nHistogram p nCMap nCProfiles nCClassify]
  unfold nCProfiles
  norm_num [Finset.sum_insert, nCCount0, nValue, Real.negMulLog_zero]
