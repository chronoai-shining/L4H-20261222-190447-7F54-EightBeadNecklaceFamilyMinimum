import Target
import Histogram
import LogMinimum

theorem necklaceUniformTerm (m : ℝ) (hm : 0 < m) : m * Real.negMulLog (1/m) = Real.log m := by
  rw [Real.negMulLog,one_div,Real.log_inv]
  field_simp

theorem nValue22 (p : Fin 2 → ℝ) (h : p 0 + p 1 = 1/8) :
    4 * nValue p (2,2) = Real.log 4 := by
  have e : 2 * p 0 + 2 * p 1 = 1/4 := by linarith
  simpa [nValue,e] using necklaceUniformTerm 4 (by norm_num)

theorem nValue11 (p : Fin 2 → ℝ) (h : p 0 + p 1 = 1/8) :
    8 * nValue p (1,1) = Real.log 8 := by
  simpa [nValue,h] using necklaceUniformTerm 8 (by norm_num)

theorem nLogScale (x : ℝ) (m : ℝ) (hm : 0 < m) :
    m * Real.negMulLog (x/m) = -x * Real.log x + x * Real.log m := by
  by_cases e : x = 0
  · simp [e]
  rw [Real.negMulLog, Real.log_div e hm.ne']
  field_simp
  ring

theorem nObjective (p : Fin 2 → ℝ) (hp : p 0 + p 1 = 1/8) :
    3 * Real.log 8 - 2 * Real.log 4 +
        8 * nValue p (2,0) - 24 * nValue p (1,0) - 8 * nValue p (0,1) =
    (8 * p 0) * Real.log (8 * p 0) + (8 * p 1) * Real.log (8 * p 1) + (8 * p 1) * Real.log 4 := by
  have e₁ : 8 * nValue p (2,0) = -(16 * p 0) * Real.log (16 * p 0) + (16 * p 0) * Real.log 8 := by
    have h := nLogScale (16 * p 0) 8 (by norm_num)
    have hEq : 16 * p 0 / 8 = 2 * p 0 := by ring
    rw [hEq] at h
    simpa [nValue] using h
  have e₂ : 8 * nValue p (1,0) = -(8 * p 0) * Real.log (8 * p 0) + (8 * p 0) * Real.log 8 := by
    have h := nLogScale (8 * p 0) 8 (by norm_num)
    simpa [nValue] using h
  have e₃ : 8 * nValue p (0,1) = -(8 * p 1) * Real.log (8 * p 1) + (8 * p 1) * Real.log 8 := by
    have h := nLogScale (8 * p 1) 8 (by norm_num)
    simpa [nValue] using h
  have e₄ : (16 * p 0) * Real.log (16 * p 0) =
      (16 * p 0) * Real.log (8 * p 0) + (16 * p 0) * Real.log 2 := by
    by_cases h : p 0 = 0
    · simp [h]
    rw [show (16 : ℝ) * p 0 = 2 * (8 * p 0) by ring, Real.log_mul (by norm_num) (by simpa)]
    ring
  have e₅ : Real.log (8 : ℝ) = Real.log (4 : ℝ) + Real.log 2 := by
    rw [show (8 : ℝ) = 4*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e₆ : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hsum (L : ℝ) : (p 0 + p 1)*L = L/8 := by rw [hp]; ring
  nlinarith only [e₁,e₂,e₃,e₄,e₅,e₆,hsum (Real.log 8),hsum (Real.log 2),
    congrArg (fun z => p 1*z) e₆]
