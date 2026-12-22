import Target
import Histogram

def nADMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.1, ω.2.2.2)
def nADProfiles : Finset (ℕ × ℕ) := {(1,1), (0,0)}
theorem nADClassify : ∀ y : Fin 4 × Fin 4, nProfile nADMap y ∈ nADProfiles := by decide +kernel

theorem nADCount0 : nCount nADMap (1, 1) = 8 := by decide +kernel
theorem nADCount1 : nCount nADMap (0, 0) = 8 := by decide +kernel

theorem nADEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nADMap = 8 * nValue p (1, 1) := by
  rw [nHistogram p nADMap nADProfiles nADClassify]
  unfold nADProfiles
  norm_num [Finset.sum_insert, nADCount0, nADCount1, nValue, Real.negMulLog_zero]
