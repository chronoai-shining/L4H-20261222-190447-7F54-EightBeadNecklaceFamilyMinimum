import Target

theorem necklaceLogBound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) :
    Real.log (4/5) ≤ x * Real.log x + y * Real.log y + y * Real.log 4 := by
  have ht (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
      a * Real.log a ≥ a * Real.log b + a - b := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; linarith
    · have hq := Real.log_le_sub_one_of_pos (div_pos hb h)
      rw [Real.log_div hb.ne' h.ne'] at hq
      have hm := mul_le_mul_of_nonneg_left hq ha
      have hr : a * (b / a - 1) = b-a := by field_simp
      rw [hr] at hm
      linarith
  have h₁ := ht x (4/5) hx (by norm_num)
  have h₂ := ht y (1/5) hy (by norm_num)
  have he : Real.log (4/5) = Real.log (1/5) + Real.log 4 := by
    rw [show (4/5 : ℝ) = (1/5)*4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hsum : x * Real.log (4/5) + y * Real.log (4/5) = Real.log (4/5) := by
    rw [← add_mul,hxy,one_mul]
  nlinarith only [h₁,h₂,he,hsum,hxy,congrArg (fun z => y*z) he]

theorem necklaceLogAt : (4/5 : ℝ) * Real.log (4/5) + (1/5 : ℝ) * Real.log (1/5) +
    (1/5 : ℝ) * Real.log 4 = Real.log (4/5) := by
  have he : Real.log (4/5) = Real.log (1/5) + Real.log 4 := by
    rw [show (4/5 : ℝ) = (1/5)*4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith
