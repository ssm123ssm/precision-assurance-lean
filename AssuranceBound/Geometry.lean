import AssuranceBound.Criteria

/-!
# Posterior geometry

Results for Section 4.1 of the paper. The reflection `θ ↦ 1 - θ` exchanges the two shapes of a
beta distribution. Its distribution function and quantiles reflect accordingly, so the
equal-tailed width is symmetric in the shapes. At a fixed concentration `c` this is the symmetry
of the width curve about posterior mean `1/2`. The reflection also preserves window lengths and
probabilities, so the shortest width is symmetric in the shapes (Section 4.3).
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace AssuranceBound

variable {α β : ℝ}

/-- The density of `Beta(β, α)` at `t` is the density of `Beta(α, β)` at `1 - t`. -/
lemma betaPDFReal_reflect (α β t : ℝ) : betaPDFReal β α t = betaPDFReal α β (1 - t) := by
  unfold betaPDFReal
  by_cases h : 0 < t ∧ t < 1
  · have h' : 0 < 1 - t ∧ 1 - t < 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'),
      beta_comm α β, sub_sub_cancel]
    ring
  · have h' : ¬ (0 < 1 - t ∧ 1 - t < 1) :=
      fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

/-- An expectation under `Beta(β, α)` is the expectation of the reflected function under
`Beta(α, β)`. -/
lemma integral_beta_reflect (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂(betaMeasure β α) = ∫ x, g (1 - x) ∂(betaMeasure α β) := by
  rw [integral_betaMeasure hβ hα, integral_betaMeasure hα hβ]
  have h := integral_sub_left_eq_self (fun s => betaPDFReal α β s * g (1 - s))
    (volume : Measure ℝ) 1
  simp only [sub_sub_cancel] at h
  rw [← h]
  congr 1
  ext t
  rw [betaPDFReal_reflect]

/-- `F_{β, α}(x) = 1 - F_{α, β}(1 - x)`. -/
lemma cdf_beta_reflect (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (betaMeasure β α) x = 1 - cdf (betaMeasure α β) (1 - x) := by
  have := isProbabilityMeasureBeta hα hβ
  have := isProbabilityMeasureBeta hβ hα
  rw [cdf_eq_real, cdf_eq_real, ← integral_indicator_one measurableSet_Iic,
    integral_beta_reflect hα hβ]
  have hind : (fun s => (Iic x).indicator (1 : ℝ → ℝ) (1 - s)) = (Ici (1 - x)).indicator 1 := by
    ext s
    by_cases hs : 1 - s ≤ x
    · rw [indicator_of_mem (show 1 - s ∈ Iic x from hs),
        indicator_of_mem (show s ∈ Ici (1 - x) from show 1 - x ≤ s by linarith)]
      rfl
    · rw [indicator_of_notMem (show 1 - s ∉ Iic x from hs),
        indicator_of_notMem (show s ∉ Ici (1 - x) from fun h => hs (by
          have : 1 - x ≤ s := h
          show 1 - s ≤ x
          linarith))]
  rw [hind, integral_indicator_one measurableSet_Ici, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' (betaMeasure_singleton α β (1 - x)))]

/-- `Q_v(β, α) = 1 - Q_{1-v}(α, β)` for `0 < v < 1`. -/
lemma quantile_beta_reflect (hα : 0 < α) (hβ : 0 < β) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    quantile (betaMeasure β α) v = 1 - quantile (betaMeasure α β) (1 - v) := by
  have hv' : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨x, hx, hxv⟩ := exists_cdf_beta_eq hα hβ hv'
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hF : cdf (betaMeasure β α) (1 - x) = v := by
    rw [cdf_beta_reflect hα hβ, sub_sub_cancel, hxv]
    ring
  have h1 : quantile (betaMeasure β α) v = 1 - x := by
    rw [← hF]
    exact quantile_cdf_beta hβ hα hx'
  have h2 : quantile (betaMeasure α β) (1 - v) = x := by
    rw [← hxv]
    exact quantile_cdf_beta hα hβ hx
  rw [h1, h2]

/-- The equal-tailed width is symmetric in the shapes, `W_u(α, β) = W_u(β, α)`.
Paper Section 4.1, the reflection before Eq. (7). -/
theorem etWidth_symm (hα : 0 < α) (hβ : 0 < β) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    etWidth α β u = etWidth β α u := by
  unfold etWidth
  rw [quantile_beta_reflect hα hβ (v := 1 - u) ⟨by linarith, by linarith⟩,
    quantile_beta_reflect hα hβ (v := u) ⟨hu0, hu1⟩, sub_sub_cancel]
  ring

/-- The width curve is symmetric about posterior mean `1/2`, `W_u(α) = W_u(c - α)`.
Paper Eq. (7). -/
theorem widthCurve_symm {c u : ℝ} (hα : 0 < α) (hαc : α < c) (hu0 : 0 < u) (hu1 : u < 1) :
    widthCurve c u α = widthCurve c u (c - α) := by
  unfold widthCurve
  rw [sub_sub_cancel]
  exact etWidth_symm hα (by linarith) hu0 hu1

/-- Every count lies on the width curve at concentration `c = a + b + n`,
`W(y, n) = W_u(a + y)`.
Paper Section 4.1, the sentence after the definition of `W_u(α)`. -/
theorem W_eq_widthCurve (a b u : ℝ) {n y : ℕ} (hy : y ≤ n) :
    W a b u n y = widthCurve (a + b + n) u (a + y) := by
  unfold W widthCurve
  congr 1
  rw [Nat.cast_sub hy]
  ring

/-! ## Shortest intervals (paper Section 4.3) -/

/-- A window under `Beta(β, α)` carries the probability of its reflection under `Beta(α, β)`,
`P_{β, α}[t, t + l] = P_{α, β}[1 - t - l, 1 - t]`. -/
lemma window_beta_reflect (hα : 0 < α) (hβ : 0 < β) (t l : ℝ) :
    (betaMeasure β α).real (Icc t (t + l))
      = (betaMeasure α β).real (Icc (1 - t - l) (1 - t)) := by
  have hind : (fun x => (Icc t (t + l)).indicator (1 : ℝ → ℝ) (1 - x))
      = (Icc (1 - t - l) (1 - t)).indicator 1 := by
    ext x
    have hmem : 1 - x ∈ Icc t (t + l) ↔ x ∈ Icc (1 - t - l) (1 - t) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Icc (1 - t - l) (1 - t)
    · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem (fun h => hx (hmem.1 h)), indicator_of_notMem hx]
  rw [← integral_indicator_one measurableSet_Icc, integral_beta_reflect hα hβ, hind,
    integral_indicator_one measurableSet_Icc]

/-- The shortest width is symmetric in the shapes at every probability level. -/
lemma shortestWidth_beta_symm (hα : 0 < α) (hβ : 0 < β) (p : ℝ) :
    shortestWidth (betaMeasure β α) p = shortestWidth (betaMeasure α β) p := by
  unfold shortestWidth
  congr 1
  ext l
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨1 - t - l, ?_⟩
    rw [window_beta_reflect hα hβ] at ht
    rw [show (1 : ℝ) - t - l + l = 1 - t by ring]
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨1 - t - l, ?_⟩
    rw [window_beta_reflect hα hβ, show (1 : ℝ) - (1 - t - l) - l = t by ring,
      show (1 : ℝ) - (1 - t - l) = t + l by ring]
    exact ht

/-- Count `n - y` under `Beta(b, a)` has the shortest width of count `y` under `Beta(a, b)`. -/
lemma Wsh_reflect (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    Wsh b a u n (n - y) = Wsh a b u n y := by
  unfold Wsh
  rw [Nat.sub_sub_self hy]
  exact shortestWidth_beta_symm (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)) _

end AssuranceBound
