import Target
import Histogram

def nAMap : NAtom → Fin 4 := fun ω => ω.1
def nAProfiles : Finset (ℕ × ℕ) := {(2,2)}
theorem nAClassify : ∀ y : Fin 4, nProfile nAMap y ∈ nAProfiles := by decide +kernel

theorem nACount0 : nCount nAMap (2, 2) = 4 := by decide +kernel

theorem nAEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nAMap = 4 * nValue p (2, 2) := by
  rw [nHistogram p nAMap nAProfiles nAClassify]
  unfold nAProfiles
  norm_num [Finset.sum_insert, nACount0, nValue, Real.negMulLog_zero]
