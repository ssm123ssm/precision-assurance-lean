import AssuranceBound.Proofs

/-!
# The Marchal and Arbel bound

Proof of `MarchalArbelBound`. For `X ~ Beta(α, β)`, `c = α + β`, `μ = α / c` and
`s = 1 / (4 (c + 1))`, the moment-generating function `M(t) = E exp(t X)` satisfies Kummer's
equation `t M'' + (c - t) M' - α M = 0`. The function `g(t) = exp(μ t + s t ^ 2 / 2)` satisfies
`t g'' + (c - t) g' - α g = t g(t) (s t + μ - 1 / 2) ^ 2`, which is nonnegative for `t ≥ 0`. A
comparison argument then gives `M ≤ g` on `t ≥ 0`, and the reflection `1 - X ~ Beta(β, α)` gives
`t < 0`. The comparison argument replaces the one in Marchal and Arbel (2017, Section 2.3.2) and
covers `α = β` without a separate proof.

The paper does not prove this bound. It cites it in Appendix B, in the proof of Proposition 1.
Only `marchalArbel` corresponds to a statement in the paper. The lemmas before it follow the
argument of Marchal and Arbel (2017, Section 2.3).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace AssuranceBound

/-! ## A comparison principle -/

/-- If `u(0) ≥ 0` and `x u'' + (c - x) u' - a u ≥ 0` for `x > 0`, with `c > 0` and `a ≥ 0`, then
`u ≥ 0` on `[0, ∞)`. -/
theorem ode_comparison {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    (h0 : 0 ≤ u 0) (hL : ∀ x, 0 < x → 0 ≤ x * u'' x + (c - x) * u' x - a * u x) :
    ∀ x, 0 ≤ x → 0 ≤ u x := by
  set F : ℝ → ℝ := fun x => x ^ c * Real.exp (-x) * u' x with hF
  have hucont : Continuous u := continuous_iff_continuousAt.2 (fun x => (hu x).continuousAt)
  have hu'cont : Continuous u' := continuous_iff_continuousAt.2 (fun x => (hu' x).continuousAt)
  have hpow_cont : Continuous (fun x : ℝ => x ^ c) :=
    continuous_iff_continuousAt.2 (fun x => Real.continuousAt_rpow_const x c (Or.inr hc.le))
  have hFcont : Continuous F :=
    (hpow_cont.mul (Real.continuous_exp.comp continuous_neg)).mul hu'cont
  have hFderiv : ∀ x, 0 < x →
      HasDerivAt F (x ^ (c - 1) * Real.exp (-x) * (x * u'' x + (c - x) * u' x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x ^ c) (c * x ^ (c - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h3 := (h1.mul h2).mul (hu' x)
    convert h3 using 1
    have : x ^ c = x ^ (c - 1) * x := by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    simp only [Pi.mul_apply]
    rw [this]
    ring
  have hFlow : ∀ x, 0 < x → a * (x ^ (c - 1) * Real.exp (-x)) * u x
      ≤ x ^ (c - 1) * Real.exp (-x) * (x * u'' x + (c - x) * u' x) := by
    intro x hx
    have hpos : 0 ≤ x ^ (c - 1) * Real.exp (-x) := by positivity
    have := mul_nonneg hpos (hL x hx)
    nlinarith
  set s : Set ℝ := {x | 0 ≤ u x ∧ 0 ≤ F x} with hs
  have hs_closed : IsClosed s :=
    (isClosed_le continuous_const hucont).inter (isClosed_le continuous_const hFcont)
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hc.ne']
  have h0s : (0 : ℝ) ∈ s := ⟨h0, hF0.ge⟩
  have step : ∀ x, 0 ≤ x → x ∈ s → s ∈ 𝓝[>] x := by
    intro x hx hxs
    set h : ℝ := min 1 (c / (2 * (a + 1) * Real.exp (x + 1))) with hh
    have hhpos : 0 < h := lt_min one_pos (by positivity)
    have hh1 : h ≤ 1 := min_le_left _ _
    have hh2 : h ≤ c / (2 * (a + 1) * Real.exp (x + 1)) := min_le_right _ _
    set K : ℝ := a / c * Real.exp (x + 1) with hK
    have hK0 : 0 ≤ K := by positivity
    have hKh : K * h < 1 := by
      calc K * h ≤ K * (c / (2 * (a + 1) * Real.exp (x + 1))) :=
            mul_le_mul_of_nonneg_left hh2 hK0
        _ = a / (2 * (a + 1)) := by
          simp only [K]
          field_simp
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    set J := Icc x (x + h) with hJ
    have hxJ : x ∈ J := left_mem_Icc.2 (by linarith)
    obtain ⟨ystar, hystar, hmin⟩ :=
      (isCompact_Icc (a := x) (b := x + h)).exists_isMinOn (nonempty_Icc.2 (by linarith))
        hucont.continuousOn
    set N := max 0 (-u ystar) with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    have huN : ∀ y ∈ J, -N ≤ u y := by
      intro y hy
      have h1 : u ystar ≤ u y := hmin hy
      have h2 : -u ystar ≤ N := le_max_right _ _
      linarith
    have hint : interior J = Ioo x (x + h) := interior_Icc
    -- `F + (a N / c) y ^ c` is monotone on `J`
    have hG : MonotoneOn (fun y => F y + a * N / c * y ^ c) J := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f := fun y => F y + a * N / c * y ^ c)
        ((hFcont.add (continuous_const.mul hpow_cont)).continuousOn)
        (f' := fun y => y ^ (c - 1) * Real.exp (-y) * (y * u'' y + (c - y) * u' y)
          + a * N / c * (c * y ^ (c - 1)))
      · intro y hy
        rw [hint] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        exact ((hFderiv y hy0).add
          ((Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul _)).hasDerivWithinAt
      · intro y hy
        rw [hint] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        have h1 := hFlow y hy0
        have h2 := huN y (Ioo_subset_Icc_self hy)
        have hp : 0 ≤ y ^ (c - 1) := Real.rpow_nonneg hy0.le _
        have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have he0 : 0 < Real.exp (-y) := Real.exp_pos _
        have hcN : a * N / c * (c * y ^ (c - 1)) = a * N * y ^ (c - 1) := by
          field_simp
        rw [hcN]
        have h3 : -N ≤ Real.exp (-y) * u y := by nlinarith
        have h4 : a * y ^ (c - 1) * (-N) ≤ a * y ^ (c - 1) * (Real.exp (-y) * u y) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hp)
        nlinarith
    have hFJ : ∀ y ∈ J, -(a * N / c) * y ^ c ≤ F y := by
      intro y hy
      have hmono := hG hxJ hy hy.1
      have hFx : 0 ≤ F x := hxs.2
      have hxc : 0 ≤ a * N / c * x ^ c := by
        have : 0 ≤ x ^ c := Real.rpow_nonneg hx _
        positivity
      simp only at hmono
      linarith
    have hu'J : ∀ y ∈ Ioo x (x + h), -(K * N) ≤ u' y := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hyc : 0 < y ^ c := Real.rpow_pos_of_pos hy0 c
      have hFy : -(a * N / c) * y ^ c ≤ y ^ c * Real.exp (-y) * u' y :=
        hFJ y (Ioo_subset_Icc_self hy)
      have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have key : -(a * N / c) * Real.exp y ≤ u' y := by
        have h1 : -(a * N / c) * y ^ c * Real.exp y
            ≤ y ^ c * Real.exp (-y) * u' y * Real.exp y :=
          mul_le_mul_of_nonneg_right hFy (Real.exp_pos y).le
        have h2 : y ^ c * Real.exp (-y) * u' y * Real.exp y = y ^ c * u' y := by
          calc _ = y ^ c * u' y * (Real.exp (-y) * Real.exp y) := by ring
            _ = _ := by rw [he, mul_one]
        have h3 : -(a * N / c) * y ^ c * Real.exp y = y ^ c * (-(a * N / c) * Real.exp y) := by
          ring
        rw [h2, h3] at h1
        exact le_of_mul_le_mul_left h1 hyc
      have hey : Real.exp y ≤ Real.exp (x + 1) := Real.exp_le_exp.2 (by linarith [hy.2])
      have h5 : a * N / c * Real.exp y ≤ a * N / c * Real.exp (x + 1) :=
        mul_le_mul_of_nonneg_left hey (by positivity)
      have h6 : a * N / c * Real.exp (x + 1) = K * N := by simp only [K]; ring
      linarith
    have hH : MonotoneOn (fun y => u y + K * N * y) J := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f := fun y => u y + K * N * y)
        ((hucont.add (continuous_const.mul continuous_id)).continuousOn)
        (f' := fun y => u' y + K * N)
      · intro y _
        exact (((hu y).add ((hasDerivAt_id y).const_mul (K * N))).congr_deriv
          (by simp)).hasDerivWithinAt
      · intro y hy
        rw [hint] at hy
        have := hu'J y hy
        linarith
    have huJ : ∀ y ∈ J, -(K * N * h) ≤ u y := by
      intro y hy
      have h1 := hH hxJ hy hy.1
      have hux : 0 ≤ u x := hxs.1
      have h2 : K * N * y ≤ K * N * (x + h) :=
        mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hK0 hN0)
      simp only at h1
      nlinarith
    have hNle : N ≤ K * N * h := by
      rcases le_total (-u ystar) 0 with hneg | hneg
      · rw [hN, max_eq_left hneg]
        exact mul_nonneg (mul_nonneg hK0 le_rfl) hhpos.le
      · rw [hN, max_eq_right hneg]
        have := huJ ystar hystar
        have h7 : K * max 0 (-u ystar) * h = K * (-u ystar) * h := by rw [max_eq_right hneg]
        nlinarith
    have hNzero : N = 0 := by
      have h1 : N * (1 - K * h) ≤ 0 := by nlinarith
      have h2 : 0 < 1 - K * h := by linarith
      nlinarith
    have hu0J : ∀ y ∈ J, 0 ≤ u y := fun y hy => by
      have := huN y hy
      rw [hNzero] at this
      linarith
    have hFmono : MonotoneOn F J := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f := F) hFcont.continuousOn
        (f' := fun y => y ^ (c - 1) * Real.exp (-y) * (y * u'' y + (c - y) * u' y))
      · intro y hy
        rw [hint] at hy
        exact (hFderiv y (by linarith [hy.1])).hasDerivWithinAt
      · intro y hy
        rw [hint] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        have h1 := hFlow y hy0
        have hp : 0 ≤ a * (y ^ (c - 1) * Real.exp (-y)) * u y :=
          mul_nonneg (mul_nonneg ha (mul_nonneg (Real.rpow_nonneg hy0.le _)
            (Real.exp_pos _).le)) (hu0J y (Ioo_subset_Icc_self hy))
        linarith
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨x + h, by simp only [mem_Ioi]; linarith, fun y hy => ⟨hu0J y (Ioo_subset_Icc_self hy), ?_⟩⟩
    have := hFmono hxJ (Ioo_subset_Icc_self hy) hy.1.le
    linarith [hxs.2]
  intro x hx
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := x) (s := s)
    (hs_closed.inter isClosed_Icc) h0s (fun y hy => step y hy.2.1 hy.1)
  exact (hsub (right_mem_Icc.2 hx)).1

/-! ## The beta moment-generating function -/

/-- `∫ x ^ k exp(t x) dBeta(α, β)`, the `k`-th derivative of the moment-generating function. -/
def bmom (α β : ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ x, x ^ k * Real.exp (t * x) ∂(betaMeasure α β)

lemma integrable_pow_mul_exp_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (t * x)) (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine Integrable.of_bound (by fun_prop) (Real.exp |t|) ?_
  filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
  have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
  have h2 : Real.exp (t * x) ≤ Real.exp |t| := Real.exp_le_exp.2 (by
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul _ _
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      _ = |t| := mul_one _)
  calc |x| ^ k * Real.exp (t * x) ≤ 1 * Real.exp |t| :=
        mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = Real.exp |t| := one_mul _

lemma hasDerivAt_bmom {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (t : ℝ) :
    HasDerivAt (bmom α β k) (bmom α β (k + 1) t) t := by
  have hset : integrableExpSet id (betaMeasure α β) = univ := by
    refine Set.eq_univ_of_forall (fun t' => ?_)
    show Integrable (fun ω => Real.exp (t' * id ω)) (betaMeasure α β)
    simpa using integrable_pow_mul_exp_beta hα hβ 0 t'
  have h := hasDerivAt_integral_pow_mul_exp_real (X := id) (μ := betaMeasure α β) (t := t)
    (by rw [hset, interior_univ]; trivial) k
  show HasDerivAt (fun t => ∫ x, x ^ k * Real.exp (t * x) ∂(betaMeasure α β))
    (∫ x, x ^ (k + 1) * Real.exp (t * x) ∂(betaMeasure α β)) t
  simpa using h

lemma bmom_zero_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : bmom α β 0 0 = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  simp [bmom]

/-- Kummer's equation `t M'' + (c - t) M' - α M = 0` for the beta moment-generating function. -/
theorem kummer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    t * bmom α β 2 t + (α + β - t) * bmom α β 1 t - α * bmom α β 0 t = 0 := by
  have := isProbabilityMeasureBeta hα hβ
  have hB := beta_pos hα hβ
  set q : ℝ → ℝ := fun θ => (α + (t - (α + β)) * θ - t * θ ^ 2) * Real.exp (t * θ) with hq
  set F : ℝ → ℝ := fun θ => θ ^ α * (1 - θ) ^ β * Real.exp (t * θ) with hF
  set F' : ℝ → ℝ := fun θ => beta α β * (q θ * betaPDFReal α β θ) with hF'
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have h0 : 0 < θ := hθ.1
    have h1 : 0 < 1 - θ := by linarith [hθ.2]
    have d1 : HasDerivAt (fun θ : ℝ => θ ^ α) (α * θ ^ (α - 1)) θ :=
      Real.hasDerivAt_rpow_const (Or.inl h0.ne')
    have d2 : HasDerivAt (fun θ : ℝ => (1 - θ) ^ β) (-1 * β * (1 - θ) ^ (β - 1)) θ :=
      ((hasDerivAt_id θ).const_sub 1).rpow_const (Or.inl h1.ne')
    have d3 : HasDerivAt (fun θ : ℝ => Real.exp (t * θ)) (Real.exp (t * θ) * (t * 1)) θ :=
      ((hasDerivAt_id θ).const_mul t).exp
    convert (d1.mul d2).mul d3 using 1
    simp only [Pi.mul_apply, F', q, betaPDFReal, ite_eq_left (show 0 < θ ∧ θ < 1 from hθ)]
    have e1 : θ ^ α = θ ^ (α - 1) * θ := by rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
    have e2 : (1 - θ) ^ β = (1 - θ) ^ (β - 1) * (1 - θ) := by
      rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
    rw [e1, e2]
    field_simp
    ring
  have hFcont : Continuous F :=
    ((Real.continuous_rpow_const hα.le).mul
      ((Real.continuous_rpow_const hβ.le).comp (continuous_const.sub continuous_id))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hpdf_int : Integrable (betaPDFReal α β) :=
    Integrable.of_integral_ne_zero (by rw [integral_betaPDFReal hα hβ]; norm_num)
  have hqcont : Continuous q := by
    simp only [q]
    fun_prop
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hqcont.continuousOn
  have hint : IntervalIntegrable F' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.const_mul ?_ _
    refine Integrable.bdd_mul (c := C) hpdf_int.integrableOn hqcont.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => hC x (Ioc_subset_Icc_self hx))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hFcont.continuousOn hderiv hint
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow hβ.ne']
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hα.ne']
  have hzero_out : ∀ θ ∉ Ioc (0 : ℝ) 1, F' θ = 0 := by
    intro θ hθ
    have : ¬ (0 < θ ∧ θ < 1) := fun h => hθ ⟨h.1, h.2.le⟩
    simp [F', betaPDFReal, this]
  have hall : ∫ θ, F' θ = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      ← intervalIntegral.integral_of_le zero_le_one, hFTC, hF1, hF0, sub_zero]
  have hq0 : ∫ θ, betaPDFReal α β θ * q θ = 0 := by
    have h1 : ∫ θ, F' θ = beta α β * ∫ θ, q θ * betaPDFReal α β θ := integral_const_mul _ _
    rw [h1] at hall
    have h2 := (mul_eq_zero.1 hall).resolve_left hB.ne'
    rw [← h2]
    exact integral_congr_ae (ae_of_all _ (fun θ => mul_comm _ _))
  rw [← integral_betaMeasure hα hβ] at hq0
  have I0 := integrable_pow_mul_exp_beta hα hβ 0 t
  have I1 := integrable_pow_mul_exp_beta hα hβ 1 t
  have I2 := integrable_pow_mul_exp_beta hα hβ 2 t
  have hsplit : ∫ θ, q θ ∂(betaMeasure α β)
      = α * bmom α β 0 t + (t - (α + β)) * bmom α β 1 t - t * bmom α β 2 t := by
    have e0 : ∫ θ, q θ ∂(betaMeasure α β) = ∫ θ, (α * (θ ^ 0 * Real.exp (t * θ))
        + (t - (α + β)) * (θ ^ 1 * Real.exp (t * θ))
        - t * (θ ^ 2 * Real.exp (t * θ))) ∂(betaMeasure α β) :=
      integral_congr_ae (ae_of_all _ (fun θ => by simp only [q]; ring))
    have e1 : ∫ θ, (α * (θ ^ 0 * Real.exp (t * θ))
        + (t - (α + β)) * (θ ^ 1 * Real.exp (t * θ))
        - t * (θ ^ 2 * Real.exp (t * θ))) ∂(betaMeasure α β)
        = ∫ θ, (α * (θ ^ 0 * Real.exp (t * θ))
          + (t - (α + β)) * (θ ^ 1 * Real.exp (t * θ))) ∂(betaMeasure α β)
          - ∫ θ, t * (θ ^ 2 * Real.exp (t * θ)) ∂(betaMeasure α β) :=
      integral_sub ((I0.const_mul _).add (I1.const_mul _)) (I2.const_mul _)
    have e2 : ∫ θ, (α * (θ ^ 0 * Real.exp (t * θ))
        + (t - (α + β)) * (θ ^ 1 * Real.exp (t * θ))) ∂(betaMeasure α β)
        = ∫ θ, α * (θ ^ 0 * Real.exp (t * θ)) ∂(betaMeasure α β)
          + ∫ θ, (t - (α + β)) * (θ ^ 1 * Real.exp (t * θ)) ∂(betaMeasure α β) :=
      integral_add (I0.const_mul _) (I1.const_mul _)
    rw [e0, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hsplit] at hq0
  linarith

/-! ## The bound for `t ≥ 0` -/

/-- `exp(m t + s t ^ 2 / 2)`. -/
def gauss (m s t : ℝ) : ℝ := Real.exp (m * t + s * t ^ 2 / 2)

lemma hasDerivAt_gauss (m s t : ℝ) :
    HasDerivAt (gauss m s) ((m + s * t) * gauss m s t) t := by
  have h1 : HasDerivAt (fun t => m * t + s * t ^ 2 / 2) (m + s * t) t := by
    have h := ((hasDerivAt_id t).const_mul m).add
      (((hasDerivAt_pow 2 t).const_mul s).div_const 2)
    exact h.congr_deriv (by norm_num; ring)
  show HasDerivAt (fun t => Real.exp (m * t + s * t ^ 2 / 2))
    ((m + s * t) * Real.exp (m * t + s * t ^ 2 / 2)) t
  exact h1.exp.congr_deriv (mul_comm _ _)

lemma hasDerivAt_gauss' (m s t : ℝ) :
    HasDerivAt (fun t => (m + s * t) * gauss m s t)
      ((s + (m + s * t) ^ 2) * gauss m s t) t := by
  have h := ((hasDerivAt_const t m).add ((hasDerivAt_id t).const_mul s)).mul
    (hasDerivAt_gauss m s t)
  exact h.congr_deriv (by simp only [Pi.add_apply, id]; ring)

/-- `M(t) ≤ exp(μ t + s t ^ 2 / 2)` for `t ≥ 0`. -/
theorem bmom_le_gauss {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    bmom α β 0 t ≤ gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t := by
  have hc : 0 < α + β := by linarith
  have hc1 : 0 < α + β + 1 := by linarith
  have hm : α / (α + β) * (α + β) = α := by field_simp
  have hs : 1 / (4 * (α + β + 1)) * (α + β + 1) = 1 / 4 := by field_simp
  have key := ode_comparison (c := α + β) (a := α) hc hα.le
    (u := fun t => gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t - bmom α β 0 t)
    (u' := fun t => (α / (α + β) + 1 / (4 * (α + β + 1)) * t)
      * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t - bmom α β 1 t)
    (u'' := fun t => (1 / (4 * (α + β + 1)) + (α / (α + β) + 1 / (4 * (α + β + 1)) * t) ^ 2)
      * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t - bmom α β 2 t)
    (fun t => (hasDerivAt_gauss _ _ t).sub (hasDerivAt_bmom hα hβ 0 t))
    (fun t => (hasDerivAt_gauss' _ _ t).sub (hasDerivAt_bmom hα hβ 1 t))
    (by simp [gauss, bmom_zero_zero hα hβ])
    (fun x hx => by
      have hk := kummer hα hβ x
      have hg : 0 < gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x := Real.exp_pos _
      have hsq : 0 ≤ x * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x
          * (1 / (4 * (α + β + 1)) * x + α / (α + β) - 1 / 2) ^ 2 := by positivity
      have hLg : x * ((1 / (4 * (α + β + 1)) + (α / (α + β) + 1 / (4 * (α + β + 1)) * x) ^ 2)
            * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x)
          + (α + β - x) * ((α / (α + β) + 1 / (4 * (α + β + 1)) * x)
            * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x)
          - α * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x
          = x * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x
            * (1 / (4 * (α + β + 1)) * x + α / (α + β) - 1 / 2) ^ 2 := by
        linear_combination
          (x * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x) * hs
          + gauss (α / (α + β)) (1 / (4 * (α + β + 1))) x * hm
      linarith)
    t ht
  linarith

/-! ## Reflection and the bound for all `t` -/

lemma beta_comm (α β : ℝ) : beta α β = beta β α := by
  unfold beta
  rw [mul_comm, add_comm]

lemma betaPDFReal_one_sub (α β y : ℝ) : betaPDFReal α β (1 - y) = betaPDFReal β α y := by
  unfold betaPDFReal
  by_cases h : 0 < y ∧ y < 1
  · rw [ite_eq_left (show 0 < 1 - y ∧ 1 - y < 1 from ⟨by linarith [h.2], by linarith [h.1]⟩),
      ite_eq_left h, beta_comm, sub_sub_cancel]
    ring
  · have h' : ¬ (0 < 1 - y ∧ 1 - y < 1) := fun h'' => h ⟨by linarith [h''.2], by linarith [h''.1]⟩
    simp only [h, h', ↓reduceIte]

/-- `E exp(t X) = exp(t) E exp(-t (1 - X))`, with `1 - X ~ Beta(β, α)`. -/
lemma bmom_reflect {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    bmom α β 0 t = Real.exp t * bmom β α 0 (-t) := by
  simp only [bmom, pow_zero, one_mul]
  rw [integral_betaMeasure hα hβ, integral_betaMeasure hβ hα, ← integral_const_mul]
  have h := integral_sub_left_eq_self (fun x => betaPDFReal α β x * Real.exp (t * x))
    (volume : Measure ℝ) 1
  rw [← h]
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  show betaPDFReal α β (1 - y) * Real.exp (t * (1 - y))
    = Real.exp t * (betaPDFReal β α y * Real.exp (-t * y))
  rw [betaPDFReal_one_sub, show t * (1 - y) = t + (-t) * y by ring, Real.exp_add]
  ring

theorem bmom_le_gauss_all {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    bmom α β 0 t ≤ gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t := by
  rcases le_total 0 t with ht | ht
  · exact bmom_le_gauss hα hβ ht
  · rw [bmom_reflect hα hβ]
    have h := bmom_le_gauss hβ hα (t := -t) (by linarith)
    have hc : α + β ≠ 0 := by linarith
    calc Real.exp t * bmom β α 0 (-t)
        ≤ Real.exp t * gauss (β / (β + α)) (1 / (4 * (β + α + 1))) (-t) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
      _ = gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t := by
          simp only [gauss]
          rw [← Real.exp_add]
          congr 1
          rw [add_comm β α]
          field_simp
          ring

/-! ## Marchal and Arbel (2017, Theorem 1) -/

/-- `MarchalArbelBound` holds.
Paper Appendix B, the cited bound `E exp(λ(X - μ)) ≤ exp(λ² / {8(c + 1)})`. -/
theorem marchalArbel : MarchalArbelBound := by
  intro α β hα hβ
  have := isProbabilityMeasureBeta hα hβ
  have hs : ((Real.toNNReal (1 / (4 * (α + β + 1))) : NNReal) : ℝ) = 1 / (4 * (α + β + 1)) :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h := (integrable_pow_mul_exp_beta hα hβ 0 t).const_mul (Real.exp (-(t * (α / (α + β)))))
    refine h.congr (ae_of_all _ (fun x => ?_))
    simp only [pow_zero, one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [hs]
    have hmgf : mgf (fun x => x - α / (α + β)) (betaMeasure α β) t
        = Real.exp (-(t * (α / (α + β)))) * bmom α β 0 t := by
      simp only [mgf, bmom, pow_zero, one_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmgf]
    calc Real.exp (-(t * (α / (α + β)))) * bmom α β 0 t
        ≤ Real.exp (-(t * (α / (α + β)))) * gauss (α / (α + β)) (1 / (4 * (α + β + 1))) t :=
          mul_le_mul_of_nonneg_left (bmom_le_gauss_all hα hβ t) (Real.exp_pos _).le
      _ = Real.exp (1 / (4 * (α + β + 1)) * t ^ 2 / 2) := by
          simp only [gauss]
          rw [← Real.exp_add]
          congr 1
          ring

end AssuranceBound
