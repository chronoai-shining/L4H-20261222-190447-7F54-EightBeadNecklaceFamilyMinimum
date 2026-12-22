import Target
import Histogram

def nCDMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.2.2.1, ω.2.2.2)
def nCDProfiles : Finset (ℕ × ℕ) := {(1,0), (0,1)}
theorem nCDClassify : ∀ y : Fin 4 × Fin 4, nProfile nCDMap y ∈ nCDProfiles := by decide +kernel

theorem nCDCount0 : nCount nCDMap (1, 0) = 8 := by decide +kernel
theorem nCDCount1 : nCount nCDMap (0, 1) = 8 := by decide +kernel

theorem nCDEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nCDMap = 8 * nValue p (1, 0) + 8 * nValue p (0, 1) := by
  rw [nHistogram p nCDMap nCDProfiles nCDClassify]
  unfold nCDProfiles
  norm_num [Finset.sum_insert, nCDCount0, nCDCount1, nValue, Real.negMulLog_zero]
