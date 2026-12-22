import Target
import Histogram

def nBMap : NAtom → Fin 4 := fun ω => ω.2.1
def nBProfiles : Finset (ℕ × ℕ) := {(2,2)}
theorem nBClassify : ∀ y : Fin 4, nProfile nBMap y ∈ nBProfiles := by decide +kernel

theorem nBCount0 : nCount nBMap (2, 2) = 4 := by decide +kernel

theorem nBEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nBMap = 4 * nValue p (2, 2) := by
  rw [nHistogram p nBMap nBProfiles nBClassify]
  unfold nBProfiles
  norm_num [Finset.sum_insert, nBCount0, nValue, Real.negMulLog_zero]
