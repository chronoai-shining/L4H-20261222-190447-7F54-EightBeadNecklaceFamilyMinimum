import Target
import Histogram

def nABDMap : NAtom → Fin 4 × Fin 4 × Fin 4 := fun ω => (ω.1, ω.2.1, ω.2.2.2)
def nABDProfiles : Finset (ℕ × ℕ) := {(1,0), (0,1), (0,0)}
theorem nABDClassify : ∀ y : Fin 4 × Fin 4 × Fin 4, nProfile nABDMap y ∈ nABDProfiles := by decide +kernel

theorem nABDCount0 : nCount nABDMap (1, 0) = 8 := by decide +kernel
theorem nABDCount1 : nCount nABDMap (0, 1) = 8 := by decide +kernel
theorem nABDCount2 : nCount nABDMap (0, 0) = 48 := by decide +kernel

theorem nABDEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nABDMap = 8 * nValue p (1, 0) + 8 * nValue p (0, 1) := by
  rw [nHistogram p nABDMap nABDProfiles nABDClassify]
  unfold nABDProfiles
  norm_num [Finset.sum_insert, nABDCount0, nABDCount1, nABDCount2, nValue, Real.negMulLog_zero]
