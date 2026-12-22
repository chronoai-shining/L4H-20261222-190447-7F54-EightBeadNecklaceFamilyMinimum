import Target
import Histogram
import Reduce
import EntropyA
import EntropyB
import EntropyC
import EntropyD
import EntropyAB
import EntropyAC
import EntropyBC
import EntropyAD
import EntropyBD
import EntropyABC
import EntropyABD
import EntropyCD

theorem nFamilyValue (p : Fin 2 → ℝ) (hp : ∑ j, p j = 1/8) :
    ingletonValue (familyLaw 2 p) =
      (8 * p 0) * Real.log (8 * p 0) + (8 * p 1) * Real.log (8 * p 1) + (8 * p 1) * Real.log 4 := by
  rw [Fin.sum_univ_two] at hp
  unfold ingletonValue mutualInfoOf condMutualInfoOf
  change
    - (entropyOfMap (familyLaw 2 p) nAMap + entropyOfMap (familyLaw 2 p) nBMap -
        entropyOfMap (familyLaw 2 p) nABMap) +
        (entropyOfMap (familyLaw 2 p) nACMap + entropyOfMap (familyLaw 2 p) nBCMap -
          entropyOfMap (familyLaw 2 p) nABCMap - entropyOfMap (familyLaw 2 p) nCMap) +
        (entropyOfMap (familyLaw 2 p) nADMap + entropyOfMap (familyLaw 2 p) nBDMap -
          entropyOfMap (familyLaw 2 p) nABDMap - entropyOfMap (familyLaw 2 p) nDMap) +
        (entropyOfMap (familyLaw 2 p) nCMap + entropyOfMap (familyLaw 2 p) nDMap -
          entropyOfMap (familyLaw 2 p) nCDMap) = _
  simp only [nAEntropy,nBEntropy,nCEntropy,nDEntropy,nABEntropy,nACEntropy,nBCEntropy,nADEntropy,
    nBDEntropy,nABCEntropy,nABDEntropy,nCDEntropy]
  rw [nValue11 p hp,nValue22 p hp]
  linarith only [nObjective p hp]
