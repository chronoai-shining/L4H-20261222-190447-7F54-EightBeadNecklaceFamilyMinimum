import Target
import Histogram

def nDMap : NAtom → Fin 4 := fun ω => ω.2.2.2
def nDProfiles : Finset (ℕ × ℕ) := {(2,2)}
theorem nDClassify : ∀ y : Fin 4, nProfile nDMap y ∈ nDProfiles := by decide +kernel

theorem nDCount0 : nCount nDMap (2, 2) = 4 := by decide +kernel

theorem nDEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nDMap = 4 * nValue p (2, 2) := by
  rw [nHistogram p nDMap nDProfiles nDClassify]
  unfold nDProfiles
  norm_num [Finset.sum_insert, nDCount0, nValue, Real.negMulLog_zero]
