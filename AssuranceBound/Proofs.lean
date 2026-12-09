import AssuranceBound.Definitions

/-!
# Proofs

Width bounds, the stopping point and `A(n) = 1`. The Cantelli route is proved from Mathlib's
beta distribution. The sub-Gaussian route takes `MarchalArbelBound` as an argument, which
`AssuranceBound/MarchalArbel.lean` proves.

The file formalizes Proposition 1 of the paper and its proof in Appendix B.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace AssuranceBound

/-! ## Quantiles -/

lemma bddBelow_quantileSet (μ : Measure ℝ) {v : ℝ} (hv : 0 < v) :
    BddBelow {x | v ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hv))
  refine ⟨a, fun x hx => ?_⟩
  by_contra hxa
  exact absurd (show v ≤ cdf μ x from hx) (not_le.2 (ha x (not_le.1 hxa).le))

lemma nonempty_quantileSet (μ : Measure ℝ) {v : ℝ} (hv : v < 1) :
    {x | v ≤ cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hv))
  exact ⟨a, (ha a le_rfl).le⟩

lemma quantile_le {μ : Measure ℝ} {v x : ℝ} (hv : 0 < v) (hx : v ≤ cdf μ x) :
    quantile μ v ≤ x :=
  csInf_le (bddBelow_quantileSet μ hv) hx

lemma le_quantile {μ : Measure ℝ} {v a : ℝ} (hv : v < 1) (h : cdf μ a < v) :
    a ≤ quantile μ v := by
  refine le_csInf (nonempty_quantileSet μ hv) (fun x hx => ?_)
  by_contra hxa
  exact absurd (show v ≤ cdf μ x from hx)
    (not_le.2 (lt_of_le_of_lt ((cdf μ).mono (not_le.1 hxa).le) h))

/-- If each tail beyond distance `t'` from `m` has probability below `u` for every `t' > t`,
then the `u` and `1 - u` quantiles are at most `2 t` apart.
Paper Appendix B, first step of the proof of Proposition 1, `W_u(α) ≤ 2t`. -/
lemma width_le_of_tails (μ : Measure ℝ) [IsProbabilityMeasure μ] {m t u : ℝ} (hu1 : u < 1)
    (hlow : ∀ t', t < t' → μ.real (Iic (m - t')) < u)
    (hup : ∀ t', t < t' → μ.real (Ici (m + t')) < u) :
    quantile μ (1 - u) - quantile μ u ≤ 2 * t := by
  have hQup : quantile μ (1 - u) ≤ m + t := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have h1 : 1 - u ≤ cdf μ (m + (t + ε)) := by
      rw [cdf_eq_real]
      have hc : μ.real (Iic (m + (t + ε))) = 1 - μ.real (Ioi (m + (t + ε))) := by
        rw [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
      have hsub : μ.real (Ioi (m + (t + ε))) ≤ μ.real (Ici (m + (t + ε))) :=
        measureReal_mono Ioi_subset_Ici_self
      have := hup (t + ε) (by linarith)
      linarith
    have := quantile_le (by linarith) h1
    linarith
  have hQlow : m - t ≤ quantile μ u := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have h1 : cdf μ (m - (t + ε)) < u := by
      rw [cdf_eq_real]
      exact hlow (t + ε) (by linarith)
    have := le_quantile hu1 h1
    linarith
  linarith

/-! ## Beta moments -/

lemma beta_add_one_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta (α + 1) β = α / (α + β) * beta α β := by
  have hG : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hc : α + β ≠ 0 := by linarith
  unfold beta
  rw [show α + 1 + β = (α + β) + 1 by ring, Real.Gamma_add_one hα.ne', Real.Gamma_add_one hc]
  field_simp

lemma betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 hα hβ).le
  · simp [betaPDFReal, h]

/-- `x f_{α,β}(x) = α / (α + β) f_{α+1,β}(x)`. -/
lemma mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    x * betaPDFReal α β x = α / (α + β) * betaPDFReal (α + 1) β x := by
  unfold betaPDFReal
  split_ifs with h
  · have hB := beta_pos hα hβ
    have hc : α + β ≠ 0 := by linarith
    rw [beta_add_one_left hα hβ, show α + 1 - 1 = (α - 1) + 1 by ring,
      Real.rpow_add_one h.1.ne']
    field_simp
  · simp

lemma integral_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂(betaMeasure α β) = ∫ x, betaPDFReal α β x * g x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    ext x
    rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg hα hβ x), smul_eq_mul]
  · exact (measurable_betaPDFReal α β).ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

lemma integral_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, betaPDFReal α β x = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  have h := integral_betaMeasure hα hβ (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

lemma integral_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂(betaMeasure α β) = α / (α + β) := by
  rw [integral_betaMeasure hα hβ]
  simp_rw [mul_comm (betaPDFReal α β _) _, mul_betaPDFReal hα hβ]
  rw [integral_const_mul, integral_betaPDFReal (by linarith) hβ, mul_one]

lemma integral_sq_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ^ 2 ∂(betaMeasure α β) = α / (α + β) * ((α + 1) / (α + 1 + β)) := by
  rw [integral_betaMeasure hα hβ]
  have hα1 : 0 < α + 1 := by linarith
  have key : ∀ x, betaPDFReal α β x * x ^ 2
      = α / (α + β) * ((α + 1) / (α + 1 + β) * betaPDFReal (α + 1 + 1) β x) := by
    intro x
    calc betaPDFReal α β x * x ^ 2 = x * (x * betaPDFReal α β x) := by ring
      _ = x * (α / (α + β) * betaPDFReal (α + 1) β x) := by rw [mul_betaPDFReal hα hβ]
      _ = α / (α + β) * (x * betaPDFReal (α + 1) β x) := by ring
      _ = _ := by rw [mul_betaPDFReal hα1 hβ]
  simp_rw [key]
  rw [integral_const_mul, integral_const_mul, integral_betaPDFReal (by linarith) hβ, mul_one]

/-- A beta variable lies in `[0, 1]` almost surely. -/
lemma ae_mem_Icc_betaMeasure (α β : ℝ) : ∀ᵐ x ∂(betaMeasure α β), x ∈ Icc (0 : ℝ) 1 := by
  rw [betaMeasure, ae_withDensity_iff
    (show Measurable (betaPDF α β) from (measurable_betaPDFReal α β).ennreal_ofReal)]
  refine ae_of_all _ (fun x hx => ⟨?_, ?_⟩)
  · by_contra h
    exact hx (betaPDF_eq_zero_of_nonpos (not_le.1 h).le)
  · by_contra h
    exact hx (betaPDF_eq_zero_of_one_le (not_le.1 h).le)

lemma integrable_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : ℝ) (k : ℕ) :
    Integrable (fun x => (x - c) ^ k) (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine Integrable.of_bound (by fun_prop) ((1 + |c|) ^ k) ?_
  filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  have h1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  calc |x - c| ≤ |x| + |c| := abs_sub _ _
    _ ≤ 1 + |c| := by linarith

/-- `x^j (1 - x)^k f_{α,β}(x) = B(α + j, β + k) / B(α, β) f_{α+j,β+k}(x)`. -/
lemma pow_mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j k : ℕ) (x : ℝ) :
    x ^ j * (1 - x) ^ k * betaPDFReal α β x
      = beta (α + j) (β + k) / beta α β * betaPDFReal (α + j) (β + k) x := by
  unfold betaPDFReal
  split_ifs with h
  · have hx : 0 < x := h.1
    have h1x : 0 < 1 - x := by linarith [h.2]
    have hB := beta_pos hα hβ
    have hB' := beta_pos (α := α + j) (β := β + k) (by positivity) (by positivity)
    rw [show α + j - 1 = (α - 1) + (j : ℝ) by ring, show β + k - 1 = (β - 1) + (k : ℝ) by ring,
      Real.rpow_add hx, Real.rpow_add h1x, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  · simp

lemma integral_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j k : ℕ) :
    ∫ x, x ^ j * (1 - x) ^ k ∂(betaMeasure α β) = beta (α + j) (β + k) / beta α β := by
  rw [integral_betaMeasure hα hβ]
  simp_rw [mul_comm (betaPDFReal α β _) _, pow_mul_betaPDFReal hα hβ]
  rw [integral_const_mul, integral_betaPDFReal (by positivity) (by positivity), mul_one]

lemma integrable_binomial_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j k : ℕ) :
    Integrable (fun x : ℝ => x ^ j * (1 - x) ^ k) (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _)
    (pow_nonneg (by linarith [hx.2]) _))]
  calc x ^ j * (1 - x) ^ k ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ hx.1 hx.2) (pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1]))
          (pow_nonneg (by linarith [hx.2]) _) zero_le_one
    _ = 1 := one_mul 1

/-- Two numbers with sum `c` have product at most `c ^ 2 / 4`. No sign condition is needed.
Paper Section 5, the reason given after the variance display before Proposition 1. -/
lemma mul_le_sq_add_div_four (α β : ℝ) : α * β ≤ (α + β) ^ 2 / 4 := by
  nlinarith [sq_nonneg (α - β)]

/-- The variance of `Beta(α, β)` is `α β / ((α + β) ^ 2 (α + β + 1))`.
Paper Section 5, the variance display before Proposition 1. -/
lemma variance_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, (x - α / (α + β)) ^ 2 ∂(betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  set m := α / (α + β)
  have hx1 : Integrable (fun x : ℝ => x) (betaMeasure α β) := by
    simpa using integrable_pow_betaMeasure hα hβ 0 1
  have hx2 : Integrable (fun x : ℝ => x ^ 2) (betaMeasure α β) := by
    simpa using integrable_pow_betaMeasure hα hβ 0 2
  have hexp : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 + (-2 * m) * x + m ^ 2 := by
    ext x; ring
  have h12 : Integrable (fun x : ℝ => x ^ 2 + (-2 * m) * x) (betaMeasure α β) :=
    hx2.add (hx1.const_mul _)
  have e1 : ∫ x, (x ^ 2 + (-2 * m) * x + m ^ 2) ∂(betaMeasure α β)
      = ∫ x, (x ^ 2 + (-2 * m) * x) ∂(betaMeasure α β) + ∫ _, m ^ 2 ∂(betaMeasure α β) :=
    integral_add h12 (integrable_const _)
  have e2 : ∫ x, (x ^ 2 + (-2 * m) * x) ∂(betaMeasure α β)
      = ∫ x, x ^ 2 ∂(betaMeasure α β) + ∫ x, (-2 * m) * x ∂(betaMeasure α β) :=
    integral_add hx2 (hx1.const_mul _)
  rw [hexp, e1, e2, integral_const_mul, integral_sq_betaMeasure hα hβ,
    integral_id_betaMeasure hα hβ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hc : 0 < α + β := by linarith
  have hid : α / (α + β) * ((α + 1) / (α + 1 + β)) + -2 * m * (α / (α + β)) + m ^ 2
      = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
    simp only [m]
    have : α + 1 + β ≠ 0 := by linarith
    have : α + β ≠ 0 := hc.ne'
    field_simp
    ring
  rw [hid]

/-- The variance of `Beta(α, β)` is at most `1 / (4 (α + β + 1))`, because the product of the
shapes is at most `(α + β) ^ 2 / 4`.
Paper Section 5, the variance display before Proposition 1. -/
lemma variance_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, (x - α / (α + β)) ^ 2 ∂(betaMeasure α β) ≤ 1 / (4 * (α + β + 1)) := by
  have hc : 0 < α + β := by linarith
  have hc1 : 0 < α + β + 1 := by linarith
  rw [variance_eq hα hβ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod := mul_le_mul_of_nonneg_right (mul_le_sq_add_div_four α β)
    (by positivity : (0 : ℝ) ≤ 4 * (α + β + 1))
  linarith

#print axioms variance_bound
/-! ## Cantelli's inequality -/

/-- Cantelli's inequality for a centred variable with second moment at most `V`.
Paper Appendix B, the tail bound `σ² / (σ² + t²)` in the proof of Proposition 1. -/
lemma cantelli {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℝ → ℝ} {V t : ℝ}
    (hY : Integrable Y μ) (hY2 : Integrable (fun x => Y x ^ 2) μ)
    (hmean : ∫ x, Y x ∂μ = 0) (hvar : ∫ x, Y x ^ 2 ∂μ ≤ V) (hV : 0 ≤ V) (ht : 0 < t) :
    μ.real {x | t ≤ Y x} ≤ V / (V + t ^ 2) := by
  set s := V / t with hs_def
  have hs : 0 ≤ s := div_nonneg hV ht.le
  have hts : 0 < t + s := by linarith
  have hexp : (fun x => (Y x + s) ^ 2) = fun x => Y x ^ 2 + (2 * s) * Y x + s ^ 2 := by
    ext x; ring
  have hint : Integrable (fun x => (Y x + s) ^ 2) μ := by
    rw [hexp]
    exact (hY2.add (hY.const_mul _)).add (integrable_const _)
  have hint_eq : ∫ x, (Y x + s) ^ 2 ∂μ = ∫ x, Y x ^ 2 ∂μ + s ^ 2 := by
    have e1 : ∫ x, (Y x ^ 2 + (2 * s) * Y x + s ^ 2) ∂μ
        = ∫ x, (Y x ^ 2 + (2 * s) * Y x) ∂μ + ∫ _, s ^ 2 ∂μ :=
      integral_add (hY2.add (hY.const_mul _)) (integrable_const _)
    have e2 : ∫ x, (Y x ^ 2 + (2 * s) * Y x) ∂μ = ∫ x, Y x ^ 2 ∂μ + ∫ x, (2 * s) * Y x ∂μ :=
      integral_add hY2 (hY.const_mul _)
    rw [hexp, e1, e2, integral_const_mul, hmean]
    simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => sq_nonneg (Y x + s))) hint ((t + s) ^ 2)
  have hsub : {x | t ≤ Y x} ⊆ {x | (t + s) ^ 2 ≤ (Y x + s) ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact pow_le_pow_left₀ hts.le (by linarith) 2
  have hmono : μ.real {x | t ≤ Y x} ≤ μ.real {x | (t + s) ^ 2 ≤ (Y x + s) ^ 2} :=
    measureReal_mono hsub
  have hpos : 0 < (t + s) ^ 2 := by positivity
  have key : μ.real {x | t ≤ Y x} ≤ (V + s ^ 2) / (t + s) ^ 2 := by
    rw [le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right hmono hpos.le]
  have hval : (V + s ^ 2) / (t + s) ^ 2 = V / (V + t ^ 2) := by
    rw [hs_def]
    have : V + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-! ## Width bounds for a single beta distribution -/

lemma sq_lt_of_sqrt_lt {A t' : ℝ} (hA : 0 ≤ A) (h : Real.sqrt A < t') : A < t' ^ 2 := by
  have h0 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
    _ < t' ^ 2 := pow_lt_pow_left₀ h h0 two_ne_zero

lemma two_mul_sqrt (A : ℝ) : 2 * Real.sqrt A = Real.sqrt (4 * A) := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Cantelli route, `W ≤ √(((1 - u) / u) / (α + β + 1))`.
Paper Appendix B, the first width display in the proof of Proposition 1. -/
theorem etWidth_le_cantelli {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu0 : 0 < u) (hu1 : u < 1) :
    etWidth α β u ≤ Real.sqrt (((1 - u) / u) / (α + β + 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  set m := α / (α + β)
  set V := 1 / (4 * (α + β + 1)) with hV_def
  have hV : 0 ≤ V := by positivity
  set A := V * (1 - u) / u
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hV (by linarith)) hu0.le
  have hY : Integrable (fun x : ℝ => x - m) (betaMeasure α β) := by
    simpa using integrable_pow_betaMeasure hα hβ m 1
  have hY2 : Integrable (fun x : ℝ => (x - m) ^ 2) (betaMeasure α β) :=
    integrable_pow_betaMeasure hα hβ m 2
  have hmean : ∫ x, (x - m) ∂(betaMeasure α β) = 0 := by
    rw [integral_sub (by simpa using integrable_pow_betaMeasure hα hβ 0 1) (integrable_const _),
      integral_id_betaMeasure hα hβ]
    simp [m]
  have hvar := variance_bound hα hβ
  -- the Cantelli tail bound is below `u` beyond `√A`
  have tail_lt : ∀ t', Real.sqrt A < t' → V / (V + t' ^ 2) < u := by
    intro t' ht'
    have hA' := sq_lt_of_sqrt_lt hA ht'
    have hpos : 0 < V + t' ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have : V * (1 - u) < u * t' ^ 2 := by
      have := (div_lt_iff₀ hu0).1 (show V * (1 - u) / u < t' ^ 2 from hA')
      linarith
    nlinarith
  have hw := width_le_of_tails (betaMeasure α β) (m := m) (t := Real.sqrt A) hu1
    (fun t' ht' => by
      have ht'0 : 0 < t' := lt_of_le_of_lt (Real.sqrt_nonneg _) ht'
      have hset : Iic (m - t') = {x : ℝ | t' ≤ -(x - m)} := by
        ext x; simp only [mem_Iic, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset]
      have hY2n : Integrable (fun x : ℝ => (-(x - m)) ^ 2) (betaMeasure α β) := by
        simp_rw [neg_sq]; exact hY2
      have hvarn : ∫ x, (-(x - m)) ^ 2 ∂(betaMeasure α β) ≤ V := by
        simp_rw [neg_sq]; exact hvar
      have hc := cantelli (μ := betaMeasure α β) (Y := fun x => -(x - m)) hY.neg
        hY2n (by rw [integral_neg, hmean, neg_zero]) hvarn hV ht'0
      exact lt_of_le_of_lt hc (tail_lt t' ht'))
    (fun t' ht' => by
      have ht'0 : 0 < t' := lt_of_le_of_lt (Real.sqrt_nonneg _) ht'
      have hset : Ici (m + t') = {x : ℝ | t' ≤ x - m} := by
        ext x; simp only [mem_Ici, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset]
      exact lt_of_le_of_lt (cantelli hY hY2 hmean hvar hV ht'0) (tail_lt t' ht'))
  refine le_trans hw (le_of_eq ?_)
  rw [two_mul_sqrt]
  congr 1
  simp only [A, V]
  field_simp

/-- Sub-Gaussian route, `W ≤ √(2 log(1 / u) / (α + β + 1))`, given `MarchalArbelBound`.
Paper Appendix B, the second width display in the proof of Proposition 1. -/
theorem etWidth_le_subgaussian (hMA : MarchalArbelBound) {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu0 : 0 < u) (hu1 : u < 1) :
    etWidth α β u ≤ Real.sqrt (2 * Real.log (1 / u) / (α + β + 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  set m := α / (α + β)
  have hc1 : 0 < α + β + 1 := by linarith
  have hL : 0 < Real.log (1 / u) := Real.log_pos (by rw [lt_div_iff₀ hu0]; linarith)
  set A := Real.log (1 / u) / (2 * (α + β + 1))
  have hA : 0 ≤ A := by positivity
  have hproxy : ((Real.toNNReal (1 / (4 * (α + β + 1))) : NNReal) : ℝ) = 1 / (4 * (α + β + 1)) :=
    Real.coe_toNNReal _ (by positivity)
  -- the sub-Gaussian tail bound is below `u` beyond `√A`
  have tail_lt : ∀ t', Real.sqrt A < t' →
      Real.exp (-t' ^ 2 / (2 * (1 / (4 * (α + β + 1))))) < u := by
    intro t' ht'
    have hA' := sq_lt_of_sqrt_lt hA ht'
    have hlog : Real.log (1 / u) < 2 * (α + β + 1) * t' ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (α + β + 1))).1 hA'
      linarith
    have hexp : -t' ^ 2 / (2 * (1 / (4 * (α + β + 1)))) < -Real.log (1 / u) := by
      have : -t' ^ 2 / (2 * (1 / (4 * (α + β + 1)))) = -(2 * (α + β + 1) * t' ^ 2) := by
        field_simp; ring
      rw [this]
      linarith
    calc Real.exp (-t' ^ 2 / (2 * (1 / (4 * (α + β + 1)))))
        < Real.exp (-Real.log (1 / u)) := Real.exp_lt_exp.2 hexp
      _ = u := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hSG := hMA α β hα hβ
  have hw := width_le_of_tails (betaMeasure α β) (m := m) (t := Real.sqrt A) hu1
    (fun t' ht' => by
      have ht'0 : 0 ≤ t' := (Real.sqrt_nonneg _).trans ht'.le
      have hset : Iic (m - t') = {x : ℝ | t' ≤ (-(fun x => x - m)) x} := by
        ext x; simp only [mem_Iic, Set.mem_ofPred_eq, Pi.neg_apply]
        constructor <;> intro h <;> linarith
      rw [hset]
      have h := hSG.neg.measure_ge_le ht'0
      rw [hproxy] at h
      exact lt_of_le_of_lt h (tail_lt t' ht'))
    (fun t' ht' => by
      have ht'0 : 0 ≤ t' := (Real.sqrt_nonneg _).trans ht'.le
      have hset : Ici (m + t') = {x : ℝ | t' ≤ (fun x => x - m) x} := by
        ext x; simp only [mem_Ici, Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hset]
      have h := hSG.measure_ge_le ht'0
      rw [hproxy] at h
      exact lt_of_le_of_lt h (tail_lt t' ht'))
  refine le_trans hw (le_of_eq ?_)
  rw [two_mul_sqrt]
  congr 1
  simp only [A]
  field_simp
  ring

/-- Both tails of `Beta(α, β)` beyond distance `t ≥ 0` from the mean have probability at most
`exp(-2 (α + β + 1) t ^ 2)`, given `MarchalArbelBound`. This is the exponential Markov
inequality with variance proxy `1 / (4 (α + β + 1))`.
Paper Appendix B, the exponential tail bound in the proof of Proposition 1. -/
theorem beta_tails_subgaussian (hMA : MarchalArbelBound) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    (betaMeasure α β).real (Iic (α / (α + β) - t)) ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) ∧
      (betaMeasure α β).real (Ici (α / (α + β) + t)) ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) := by
  have := isProbabilityMeasureBeta hα hβ
  have hc1 : 0 < α + β + 1 := by linarith
  have hproxy : ((Real.toNNReal (1 / (4 * (α + β + 1))) : NNReal) : ℝ) = 1 / (4 * (α + β + 1)) :=
    Real.coe_toNNReal _ (by positivity)
  have hexp : -t ^ 2 / (2 * (1 / (4 * (α + β + 1)))) = -2 * (α + β + 1) * t ^ 2 := by
    field_simp; ring
  have hSG := hMA α β hα hβ
  constructor
  · have hset : Iic (α / (α + β) - t) = {x : ℝ | t ≤ (-(fun x => x - α / (α + β))) x} := by
      ext x; simp only [mem_Iic, Set.mem_ofPred_eq, Pi.neg_apply]
      constructor <;> intro h <;> linarith
    rw [hset]
    have h := hSG.neg.measure_ge_le ht
    rwa [hproxy, hexp] at h
  · have hset : Ici (α / (α + β) + t) = {x : ℝ | t ≤ (fun x => x - α / (α + β)) x} := by
      ext x; simp only [mem_Ici, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset]
    have h := hSG.measure_ge_le ht
    rwa [hproxy, hexp] at h

/-- Beta quantiles lie in `[0, 1]`, so every equal-tailed width is at most one.
Paper Appendix B, the case `w* ≥ 1` at the end of the proof of Proposition 1. -/
theorem etWidth_le_one {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu0 : 0 < u) (hu1 : u < 1) :
    etWidth α β u ≤ 1 := by
  have := isProbabilityMeasureBeta hα hβ
  have hIic : betaMeasure α β (Iic 0) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic (fun x hx => betaPDF_eq_zero_of_nonpos hx)
  have hIoi : betaMeasure α β (Ioi 1) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi
      (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx))
  have hup : quantile (betaMeasure α β) (1 - u) ≤ 1 := by
    refine quantile_le (by linarith) ?_
    rw [cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def,
      hIoi]
    simp [hu0.le]
  have hlow : 0 ≤ quantile (betaMeasure α β) u := by
    refine le_quantile hu1 ?_
    rw [cdf_eq_real, measureReal_def, hIic]
    simpa using hu0
  unfold etWidth
  linarith

/-! ## Posterior widths and the stopping point -/

/-- Posterior shapes are positive and sum to `c = a + b + n`.
Paper Section 2 and the substitution `α = a + y` in Appendix B. -/
lemma posterior_shapes {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    0 < a + y ∧ 0 < b + ((n - y : ℕ) : ℝ) ∧ a + y + (b + ((n - y : ℕ) : ℝ)) = a + b + n := by
  refine ⟨by positivity, by positivity, ?_⟩
  rw [Nat.cast_sub hy]
  ring

/-- The posterior `Beta(a + y, b + n - y)` has mean `(a + y) / c` and variance
`(a + y) (b + n - y) / (c ^ 2 (c + 1))`, with `c = a + b + n`.
Paper Section 5, the variance display before Proposition 1. -/
lemma posterior_moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    ∫ x, x ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))) = (a + y) / (a + b + n) ∧
      ∫ x, (x - (a + y) / (a + b + n)) ^ 2 ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))
        = (a + y) * (b + ((n - y : ℕ) : ℝ)) / ((a + b + n) ^ 2 * (a + b + n + 1)) := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have h1 := integral_id_betaMeasure hα hβ
  have h2 := variance_eq hα hβ
  rw [hsum] at h1 h2
  exact ⟨h1, h2⟩

/-- The posterior shapes have product at most `c ^ 2 / 4`, so the posterior variance is at most
`1 / (4 (c + 1))`, with `c = a + b + n`.
Paper Section 5, the variance display before Proposition 1 and the sentence after it. -/
lemma posterior_variance_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    (a + y) * (b + ((n - y : ℕ) : ℝ)) ≤ (a + b + n) ^ 2 / 4 ∧
      ∫ x, (x - (a + y) / (a + b + n)) ^ 2 ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))
        ≤ 1 / (4 * (a + b + n + 1)) := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have h1 := mul_le_sq_add_div_four (a + y) (b + ((n - y : ℕ) : ℝ))
  have h2 := variance_bound hα hβ
  rw [hsum] at h1 h2
  exact ⟨h1, h2⟩

/-- Uniform width bound, Cantelli route. Holds unconditionally.
Paper Eq. (10) with the first term of `K_u` only. -/
theorem uniform_width_bound_cantelli {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) (n y : ℕ) (hy : y ≤ n) :
    W a b u n y ≤ Real.sqrt (((1 - u) / u) / (a + b + n + 1)) := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have := etWidth_le_cantelli hα hβ hu0 hu1
  rwa [hsum] at this

/-- Uniform width bound, sub-Gaussian route, given `MarchalArbelBound`.
Paper Eq. (10) with the second term of `K_u` only. -/
theorem uniform_width_bound_subgaussian (hMA : MarchalArbelBound) {a b u : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) (n y : ℕ) (hy : y ≤ n) :
    W a b u n y ≤ Real.sqrt (2 * Real.log (1 / u) / (a + b + n + 1)) := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have := etWidth_le_subgaussian hMA hα hβ hu0 hu1
  rwa [hsum] at this

/-- Uniform width bound, given `MarchalArbelBound`.
Paper Eq. (10). -/
theorem uniform_width_bound (hMA : MarchalArbelBound) {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) (n y : ℕ) (hy : y ≤ n) :
    W a b u n y ≤ Real.sqrt (K u / (a + b + n + 1)) := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have h1 := etWidth_le_cantelli hα hβ hu0 hu1
  have h2 := etWidth_le_subgaussian hMA hα hβ hu0 hu1
  rw [hsum] at h1 h2
  unfold W K
  rcases min_choice ((1 - u) / u) (2 * Real.log (1 / u)) with h | h <;> rw [h] <;> assumption

/-- Every equal-tailed posterior width is at most one.
Paper Appendix B, the case `w* ≥ 1` at the end of the proof of Proposition 1. -/
theorem W_le_one {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) {n y : ℕ}
    (hy : y ≤ n) : W a b u n y ≤ 1 := by
  obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb hy
  exact etWidth_le_one hα hβ hu0 hu1

/-- `K_u > 0` for `0 < u < 1`.
Paper Proposition 1. -/
lemma K_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < K u := by
  have hL : 0 < Real.log (1 / u) := Real.log_pos (by rw [lt_div_iff₀ hu0]; linarith)
  unfold K
  exact lt_min (div_pos (by linarith) hu0) (by linarith)

/-- The variance bound `1 / (4 (c + 1))` and the width bound `√(K_u / (c + 1))` both decrease as
`n` grows, with `c = a + b + n`.
Paper Section 5, the opening paragraph and the sentence after the variance display, and
Appendix B, the end of the proof of Proposition 1. -/
lemma bounds_antitone {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1) :
    Antitone (fun n : ℕ => 1 / (4 * (a + b + n + 1))) ∧
      Antitone (fun n : ℕ => Real.sqrt (K u / (a + b + n + 1))) := by
  have hK := (K_pos hu0 hu1).le
  refine ⟨fun m n hmn => ?_, fun m n hmn => ?_⟩
  · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp only
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp only
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK (by positivity) (by linarith))

/-- Past the stopping point the width bound is at most `w`.
Paper Appendix B, the step from Eq. (10) to Eq. (11). -/
lemma sqrt_le_of_nCert_le {Kv a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hw1 : w < 1)
    {n : ℕ} (hn : nCert Kv a b w ≤ n) :
    Real.sqrt (Kv / (a + b + n + 1)) ≤ w := by
  have hn' : ⌈Kv / w ^ 2 - (a + b) - 1⌉.toNat ≤ n := by
    simpa [nCert, not_le.2 hw1] using hn
  have hr : Kv / w ^ 2 - (a + b) - 1 ≤ n := by
    have h1 := Int.le_ceil (Kv / w ^ 2 - (a + b) - 1)
    have h2 : (⌈Kv / w ^ 2 - (a + b) - 1⌉ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Int.self_le_toNat _).trans (by exact_mod_cast hn')
    linarith
  have hc : 0 < a + b + n + 1 := by positivity
  have hK : Kv / (a + b + n + 1) ≤ w ^ 2 := by
    rw [div_le_iff₀ hc]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < w ^ 2)).1 (show Kv / w ^ 2 ≤ a + b + n + 1 by
      linarith)
    linarith
  calc Real.sqrt (Kv / (a + b + n + 1)) ≤ Real.sqrt (w ^ 2) := Real.sqrt_le_sqrt hK
    _ = w := Real.sqrt_sq hw.le

/-- For `0 < w < 1`, `n ≥ n_cert` exactly when `√(Kv / (a + b + n + 1)) ≤ w`, so `n_cert` is the
smallest `n` at which the bound is at most `w`.
Paper Section 5, the sentence after Proposition 1, and Appendix B, the step from Eq. (10) to
Eq. (11). -/
theorem nCert_le_iff {Kv a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hw1 : w < 1)
    (n : ℕ) : nCert Kv a b w ≤ n ↔ Real.sqrt (Kv / (a + b + n + 1)) ≤ w := by
  refine ⟨fun hn => sqrt_le_of_nCert_le ha hb hw hw1 hn, fun h => ?_⟩
  have hc : 0 < a + b + n + 1 := by positivity
  have h2 : Kv ≤ w ^ 2 * (a + b + n + 1) :=
    (div_le_iff₀ hc).1 ((Real.sqrt_le_left hw.le).1 h)
  have h3 : Kv / w ^ 2 - (a + b) - 1 ≤ n := by
    have : Kv / w ^ 2 ≤ a + b + n + 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h4 : ⌈Kv / w ^ 2 - (a + b) - 1⌉ ≤ (n : ℤ) := Int.ceil_le.2 (by exact_mod_cast h3)
  simpa [nCert, not_le.2 hw1] using Int.toNat_le.2 h4

/-- Every outcome meets the width target from `n_cert` on, with the Cantelli constant
`(1 - u) / u`. Holds unconditionally.
Paper Proposition 1, first claim, with the first term of `K_u` only. -/
theorem all_pass_cantelli {a b τ w : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hw : 0 < w) {n : ℕ} (hn : nCert ((1 - τ / 2) / (τ / 2)) a b w ≤ n) (y : ℕ) (hy : y ≤ n) :
    W a b (τ / 2) n y ≤ w := by
  have hu0 : 0 < τ / 2 := by linarith
  have hu1 : τ / 2 < 1 := by linarith
  by_cases hw1 : 1 ≤ w
  · obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb hy
    exact (etWidth_le_one hα hβ hu0 hu1).trans hw1
  · exact (uniform_width_bound_cantelli ha hb hu0 hu1 n y hy).trans
      (sqrt_le_of_nCert_le ha hb hw (not_le.1 hw1) hn)

/-- Given `MarchalArbelBound`, every outcome meets the width target at every sample size
`n ≥ n_cert` with `K_u = min {(1 - u) / u, 2 log(1 / u)}`.
Paper Proposition 1, first claim. -/
theorem all_pass (hMA : MarchalArbelBound) {a b τ w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w) {n : ℕ} (hn : nCert (K (τ / 2)) a b w ≤ n)
    (y : ℕ) (hy : y ≤ n) :
    W a b (τ / 2) n y ≤ w := by
  have hu0 : 0 < τ / 2 := by linarith
  have hu1 : τ / 2 < 1 := by linarith
  by_cases hw1 : 1 ≤ w
  · obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb hy
    exact (etWidth_le_one hα hβ hu0 hu1).trans hw1
  · exact (uniform_width_bound hMA ha hb hu0 hu1 n y hy).trans
      (sqrt_le_of_nCert_le ha hb hw (not_le.1 hw1) hn)

/-! ## Predictive distribution and assurance -/

/-- The predictive probabilities sum to one.
Paper Eq. (2). -/
theorem sum_predictive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∑ y ∈ Finset.range (n + 1), predictive a b n y = 1 := by
  have := isProbabilityMeasureBeta ha hb
  have hterm : ∀ y ∈ Finset.range (n + 1), predictive a b n y
      = ∫ x, (n.choose y : ℝ) * (x ^ y * (1 - x) ^ (n - y)) ∂(betaMeasure a b) := by
    intro y _
    rw [integral_const_mul, integral_pow_betaMeasure ha hb, predictive, mul_div_assoc]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _
    (fun y _ => (integrable_binomial_betaMeasure ha hb y (n - y)).const_mul _)]
  have hbin : ∀ x : ℝ,
      ∑ y ∈ Finset.range (n + 1), (n.choose y : ℝ) * (x ^ y * (1 - x) ^ (n - y)) = 1 := by
    intro x
    have h := add_pow x (1 - x) n
    rw [show x + (1 - x) = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl (fun y _ => by ring)).trans h.symm
  simp_rw [hbin]
  simp

/-- `A(n) = 1` when every count passes.
Paper Eq. (4) with `S(n) = {0, …, n}`. -/
lemma assurance_eq_one_of_all_pass {a b u w : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (h : ∀ y ≤ n, W a b u n y ≤ w) : assurance a b u w n = 1 := by
  unfold assurance
  rw [Finset.filter_true_of_mem
    (fun y hy => h y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)))]
  exact sum_predictive ha hb n

/-- `A(n) = 1` from the Cantelli stopping point on. Holds unconditionally.
Paper Proposition 1, final claim, with the first term of `K_u` only. -/
theorem assurance_eq_one_cantelli {a b τ w : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hw : 0 < w) {n : ℕ} (hn : nCert ((1 - τ / 2) / (τ / 2)) a b w ≤ n) :
    assurance a b (τ / 2) w n = 1 :=
  assurance_eq_one_of_all_pass ha hb (all_pass_cantelli ha hb hτ0 hτ1 hw hn)

/-- Given `MarchalArbelBound`, `A(n) = 1` for every `n ≥ n_cert`.
Paper Proposition 1, final claim. -/
theorem assurance_eq_one (hMA : MarchalArbelBound) {a b τ w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w) {n : ℕ} (hn : nCert (K (τ / 2)) a b w ≤ n) :
    assurance a b (τ / 2) w n = 1 :=
  assurance_eq_one_of_all_pass ha hb (all_pass hMA ha hb hτ0 hτ1 hw hn)

end AssuranceBound
