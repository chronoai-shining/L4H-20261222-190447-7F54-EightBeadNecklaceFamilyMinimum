import Target
import Histogram

def nBDMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.2.1, ω.2.2.2)
def nBDProfiles : Finset (ℕ × ℕ) := {(2,0), (0,1), (0,0)}
theorem nBDClassify : ∀ y : Fin 4 × Fin 4, nProfile nBDMap y ∈ nBDProfiles := by decide +kernel

theorem nBDCount0 : nCount nBDMap (2, 0) = 4 := by decide +kernel
theorem nBDCount1 : nCount nBDMap (0, 1) = 8 := by decide +kernel
theorem nBDCount2 : nCount nBDMap (0, 0) = 4 := by decide +kernel

theorem nBDEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nBDMap = 4 * nValue p (2, 0) + 8 * nValue p (0, 1) := by
  rw [nHistogram p nBDMap nBDProfiles nBDClassify]
  unfold nBDProfiles
  norm_num [Finset.sum_insert, nBDCount0, nBDCount1, nBDCount2, nValue, Real.negMulLog_zero]
