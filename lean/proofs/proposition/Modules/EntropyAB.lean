import Target
import Histogram

def nABMap : NAtom → Fin 4 × Fin 4 := fun ω => (ω.1, ω.2.1)
def nABProfiles : Finset (ℕ × ℕ) := {(1,1), (0,0)}
theorem nABClassify : ∀ y : Fin 4 × Fin 4, nProfile nABMap y ∈ nABProfiles := by decide +kernel

theorem nABCount0 : nCount nABMap (1, 1) = 8 := by decide +kernel
theorem nABCount1 : nCount nABMap (0, 0) = 8 := by decide +kernel

theorem nABEntropy (p : Fin 2 → ℝ) : entropyOfMap (familyLaw 2 p) nABMap = 8 * nValue p (1, 1) := by
  rw [nHistogram p nABMap nABProfiles nABClassify]
  unfold nABProfiles
  norm_num [Finset.sum_insert, nABCount0, nABCount1, nValue, Real.negMulLog_zero]
