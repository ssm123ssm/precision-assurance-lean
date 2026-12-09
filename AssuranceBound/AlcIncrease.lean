import AssuranceBound.Averaging

/-!
# A certified increase in average length

Under a `Beta(0.005, 2)` prior with 95% equal-tailed intervals, `ALC(1) > ALC(0)`. The beta
distribution functions with second shape `2` or `3` have closed forms in `x ^ α`. At the points
`x = r ^ 200` with rational `r` and `α = 1 / 200` they are rational, so `norm_num` decides every
comparison that bounds the quantiles.

Paper Section 7.1, the claim after Eq. (14), for equal-tailed intervals at the first
observation.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace AssuranceBound

/-- The beta distribution function from an antiderivative of the density on `(0, x)`. -/
lemma cdf_beta_eq_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx0 : 0 ≤ x)
    {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 x))
    (hd : ∀ t ∈ Ioo 0 x, HasDerivAt G (betaPDFReal α β t) t) :
    cdf (betaMeasure α β) x = G x - G 0 := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, betaMeasure_real_eq_integral hα hβ measurableSet_Iic,
    integral_indicator measurableSet_Iic,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (Ioc_subset_Iic_self : Ioc 0 x ⊆ Iic x) (fun t ht => ?_),
    ← intervalIntegral.integral_of_le hx0]
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hG hd
      (integrable_betaPDFReal hα hβ).intervalIntegrable
  · have ht0 : t ≤ 0 := by
      by_contra h
      exact ht.2 ⟨not_le.1 h, ht.1⟩
    simp [betaPDFReal, not_lt.2 ht0]

lemma beta_one_right {α : ℝ} (hα : 0 < α) : beta α 1 = 1 / α := by
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  unfold beta
  rw [Real.Gamma_one, Real.Gamma_add_one hα.ne']
  field_simp

lemma beta_two_right {α : ℝ} (hα : 0 < α) : beta α 2 = 1 / (α * (α + 1)) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, beta_add_one_right hα one_pos, beta_one_right hα]
  have : α + 1 ≠ 0 := by linarith
  field_simp

lemma beta_three_right {α : ℝ} (hα : 0 < α) : beta α 3 = 2 / (α * (α + 1) * (α + 2)) := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, beta_add_one_right hα two_pos, beta_two_right hα]
  have : α + 1 ≠ 0 := by linarith
  have : α + 2 ≠ 0 := by linarith
  field_simp

lemma rpow_eq_mul_rpow_sub_one {t : ℝ} (ht : 0 < t) (α : ℝ) : t ^ α = t ^ (α - 1) * t := by
  rw [← Real.rpow_add_one ht.ne']
  ring_nf

/-- `F(x) = x^α {(α + 1) - α x}` for `Beta(α, 2)` on `[0, 1]`. -/
lemma cdf_beta_two {α : ℝ} (hα : 0 < α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (betaMeasure α 2) x = x ^ α * ((α + 1) - α * x) := by
  rw [cdf_beta_eq_sub hα two_pos hx0 (G := fun t => t ^ α * ((α + 1) - α * t))]
  · simp [Real.zero_rpow hα.ne']
  · exact ((Real.continuous_rpow_const hα.le).mul (by fun_prop)).continuousOn
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx1
    have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht0.ne')).mul
      (((hasDerivAt_id' t).const_mul α).const_sub (α + 1))
    refine hd.congr_deriv ?_
    simp only [betaPDFReal, ht0, ht1, and_self, ite_true]
    rw [beta_two_right hα, rpow_eq_mul_rpow_sub_one ht0 α, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
    field_simp
    ring

/-- `F(x) = x^α {(α + 1)(α + 2)/2 - α(α + 2) x + α(α + 1)/2 x²}` for `Beta(α, 3)` on `[0, 1]`. -/
lemma cdf_beta_three {α : ℝ} (hα : 0 < α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (betaMeasure α 3) x
      = x ^ α * ((α + 1) * (α + 2) / 2 - α * (α + 2) * x + α * (α + 1) / 2 * x ^ 2) := by
  rw [cdf_beta_eq_sub hα three_pos hx0
    (G := fun t => t ^ α * ((α + 1) * (α + 2) / 2 - α * (α + 2) * t + α * (α + 1) / 2 * t ^ 2))]
  · simp [Real.zero_rpow hα.ne']
  · exact ((Real.continuous_rpow_const hα.le).mul (by fun_prop)).continuousOn
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx1
    have hp : HasDerivAt (fun t : ℝ => (α + 1) * (α + 2) / 2 - α * (α + 2) * t
        + α * (α + 1) / 2 * t ^ 2) (-(α * (α + 2)) + α * (α + 1) / 2 * (2 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (α * (α + 2))).const_sub ((α + 1) * (α + 2) / 2)
      have h2 := (hasDerivAt_pow 2 t).const_mul (α * (α + 1) / 2)
      exact (h1.add h2).congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht0.ne')).mul hp
    refine hd.congr_deriv ?_
    simp only [betaPDFReal, ht0, ht1, and_self, ite_true]
    rw [beta_three_right hα, rpow_eq_mul_rpow_sub_one ht0 α,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
    ring

lemma rpow_inv200 {r : ℝ} (hr : 0 ≤ r) : (r ^ 200) ^ (1 / 200 : ℝ) = r := by
  rw [show (1 / 200 : ℝ) = ((200 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hr (by norm_num)

lemma pow200_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r ^ 200 ≤ 1 := pow_le_one₀ hr0 hr1

/-- `F(r^200) = r {(201/200) - (1/200) r^200}` for `Beta(1/200, 2)`. -/
lemma cdf_a2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cdf (betaMeasure (1 / 200) 2) (r ^ 200) = r * ((1 / 200 + 1) - 1 / 200 * r ^ 200) := by
  rw [cdf_beta_two (by norm_num) (by positivity) (pow200_le_one hr0 hr1), rpow_inv200 hr0]

/-- `F(r^200) = r^201 {(1/200 + 2) - (1/200 + 1) r^200}` for `Beta(1/200 + 1, 2)`. -/
lemma cdf_a12 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cdf (betaMeasure (1 / 200 + 1) 2) (r ^ 200)
      = r * r ^ 200 * ((1 / 200 + 1 + 1) - (1 / 200 + 1) * r ^ 200) := by
  rw [cdf_beta_two (by norm_num) (by positivity) (pow200_le_one hr0.le hr1),
    Real.rpow_add_one (by positivity), rpow_inv200 hr0.le]

/-- The distribution function of `Beta(1/200, 3)` at `r^200`. -/
lemma cdf_a3 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cdf (betaMeasure (1 / 200) 3) (r ^ 200)
      = r * ((1 / 200 + 1) * (1 / 200 + 2) / 2 - 1 / 200 * (1 / 200 + 2) * r ^ 200
          + 1 / 200 * (1 / 200 + 1) / 2 * (r ^ 200) ^ 2) := by
  rw [cdf_beta_three (by norm_num) (by positivity) (pow200_le_one hr0 hr1), rpow_inv200 hr0]

lemma cdf_beta_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : cdf (betaMeasure α β) 0 = 0 := by
  rw [cdf_beta_eq_sub hα hβ le_rfl (G := fun _ => 0) continuousOn_const
    (fun t ht => absurd ht.2 (not_lt.2 ht.1.le))]
  simp

/-- `W(1/200, 2) ≤ (971/1000)^200`. -/
lemma width_a2_le : etWidth (1 / 200) 2 (1 / 40) ≤ (971 / 1000 : ℝ) ^ 200 := by
  have hup : quantile (betaMeasure (1 / 200) 2) (1 - 1 / 40) ≤ (971 / 1000 : ℝ) ^ 200 := by
    refine quantile_le (by norm_num) ?_
    rw [cdf_a2 (by norm_num) (by norm_num)]
    norm_num
  have hlow : 0 ≤ quantile (betaMeasure (1 / 200) 2) (1 / 40) := by
    refine le_quantile (by norm_num) ?_
    rw [cdf_beta_zero (by norm_num) two_pos]
    norm_num
  unfold etWidth
  linarith

/-- `W(1/200 + 1, 2) ≥ (999/1000)^200 - (98/100)^200`. -/
lemma width_a12_ge :
    (999 / 1000 : ℝ) ^ 200 - (98 / 100 : ℝ) ^ 200 ≤ etWidth (1 / 200 + 1) 2 (1 / 40) := by
  have hup : (999 / 1000 : ℝ) ^ 200 ≤ quantile (betaMeasure (1 / 200 + 1) 2) (1 - 1 / 40) := by
    refine le_quantile (by norm_num) ?_
    rw [cdf_a12 (by norm_num) (by norm_num)]
    norm_num
  have hlow : quantile (betaMeasure (1 / 200 + 1) 2) (1 / 40) ≤ (98 / 100 : ℝ) ^ 200 := by
    refine quantile_le (by norm_num) ?_
    rw [cdf_a12 (by norm_num) (by norm_num)]
    norm_num
  unfold etWidth
  linarith

/-- `W(1/200, 3) ≥ (967/1000)^200 - (1/40)^200`. -/
lemma width_a3_ge :
    (967 / 1000 : ℝ) ^ 200 - (1 / 40 : ℝ) ^ 200 ≤ etWidth (1 / 200) (2 + 1) (1 / 40) := by
  rw [show (2 : ℝ) + 1 = 3 by norm_num]
  have hup : (967 / 1000 : ℝ) ^ 200 ≤ quantile (betaMeasure (1 / 200) 3) (1 - 1 / 40) := by
    refine le_quantile (by norm_num) ?_
    rw [cdf_a3 (by norm_num) (by norm_num)]
    norm_num
  have hlow : quantile (betaMeasure (1 / 200) 3) (1 / 40) ≤ (1 / 40 : ℝ) ^ 200 := by
    refine quantile_le (by norm_num) ?_
    rw [cdf_a3 (by norm_num) (by norm_num)]
    norm_num
  unfold etWidth
  linarith

/-- `Δ(1/200, 2) > 0` for 95% equal-tailed intervals.
Paper Eq. (21) at the prior shapes, so Proposition 3 gives `ALC(1) > ALC(0)`. -/
theorem alcGap_et_pos : 0 < alcGap (fun α β => etWidth α β (1 / 40)) (1 / 200) 2 := by
  have h1 := width_a12_ge
  have h2 := width_a3_ge
  have h3 := width_a2_le
  have hnum : (971 / 1000 : ℝ) ^ 200 < (1 / 200 * ((999 / 1000 : ℝ) ^ 200 - (98 / 100 : ℝ) ^ 200)
      + 2 * ((967 / 1000 : ℝ) ^ 200 - (1 / 40 : ℝ) ^ 200)) / (1 / 200 + 2) := by
    norm_num
  unfold alcGap
  have hc : (0 : ℝ) < 1 / 200 + 2 := by norm_num
  have : (1 / 200 * ((999 / 1000 : ℝ) ^ 200 - (98 / 100 : ℝ) ^ 200)
      + 2 * ((967 / 1000 : ℝ) ^ 200 - (1 / 40 : ℝ) ^ 200)) / (1 / 200 + 2)
      ≤ (1 / 200 * etWidth (1 / 200 + 1) 2 (1 / 40) + 2 * etWidth (1 / 200) (2 + 1) (1 / 40))
        / (1 / 200 + 2) :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  linarith

/-- `ALC(0) < ALC(1)` under `Beta(0.005, 2)` with 95% equal-tailed intervals.
Paper Section 7.1, after Eq. (14). -/
theorem alc_increase :
    alc (1 / 200) 2 (fun α β => etWidth α β (1 / 40)) 0
      < alc (1 / 200) 2 (fun α β => etWidth α β (1 / 40)) 1 := by
  have h := alc_first_step (a := 1 / 200) (b := 2) (by norm_num) (by norm_num)
    (fun α β => etWidth α β (1 / 40))
  have := alcGap_et_pos
  linarith

end AssuranceBound
