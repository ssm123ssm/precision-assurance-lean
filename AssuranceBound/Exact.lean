import AssuranceBound.BetaCdf

/-!
# Exact reversals

The `Beta(1, 1)` shortest-interval reversal of Section 4.3 and two equal-tailed reversals of
Appendix C. Every posterior has integer shapes, so its distribution function is a polynomial
(`BetaCdf.cdf_nat`) and every probability below is an exact rational computation. Equal-tailed
widths are bracketed by rational points, using `quantile_le` and `le_quantile`.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace AssuranceBound
namespace Exact

open BetaCdf

/-! ## Predictive probabilities with integer prior shapes -/

lemma predictive_nat {a b : ℝ} (p q : ℕ) (ha : a = p + 1) (hb : b = q + 1) (n y : ℕ) :
    predictive a b n y = (n.choose y : ℝ)
      * (((p + y).factorial * (q + (n - y)).factorial : ℝ) / (p + y + (q + (n - y)) + 1).factorial)
      / ((p.factorial * q.factorial : ℝ) / (p + q + 1).factorial) := by
  subst ha hb
  unfold predictive
  rw [show (p : ℝ) + 1 + (y : ℝ) = ((p + y : ℕ) : ℝ) + 1 by push_cast; ring,
    show (q : ℝ) + 1 + ((n - y : ℕ) : ℝ) = ((q + (n - y) : ℕ) : ℝ) + 1 by push_cast; ring,
    beta_nat, beta_nat]

/-- Under the uniform prior every count has predictive probability `1 / (n + 1)`.
Paper Section 4.3. -/
lemma predictive_one_one {n y : ℕ} (hy : y ≤ n) : predictive 1 1 n y = 1 / (n + 1) := by
  rw [predictive_nat 0 0 (by norm_num) (by norm_num)]
  simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  rw [Nat.add_sub_cancel' hy, Nat.factorial_succ]
  have h := Nat.choose_mul_factorial_mul_factorial hy
  have h' : (n.choose y : ℝ) * y.factorial * (n - y).factorial = n.factorial := by exact_mod_cast h
  have hC : (0 : ℝ) < n.choose y := by exact_mod_cast Nat.choose_pos hy
  have hy' : (0 : ℝ) < y.factorial := by exact_mod_cast Nat.factorial_pos y
  have hny : (0 : ℝ) < (n - y).factorial := by exact_mod_cast Nat.factorial_pos (n - y)
  push_cast
  rw [← h']
  field_simp

/-! ## Clamped distribution functions -/

lemma cdf_clamp {α β : ℝ} (i j : ℕ) (hα : α = i + 1) (hβ : β = j + 1) (x : ℝ) :
    cdf (betaMeasure α β) x = (cdfPoly i j).eval (max 0 (min x 1)) := by
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_nonpos hα0 hβ0 hx, show max 0 (min x 1) = 0 by
      rw [max_eq_left (le_trans (min_le_left _ _) hx)], eval_cdfPoly_zero]
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [cdf_one_le hα0 hβ0 hx1, show max 0 (min x 1) = 1 by
      rw [min_eq_right hx1, max_eq_right zero_le_one]]
    subst hα hβ
    rw [← cdf_nat i j zero_le_one le_rfl, cdf_one_le hα0 hβ0 le_rfl]
  · rw [show max 0 (min x 1) = x by rw [min_eq_left hx1.le, max_eq_right hx.le]]
    subst hα hβ
    exact cdf_nat i j hx.le hx1.le

lemma clamp_mono {s t : ℝ} (h : s ≤ t) : max 0 (min s 1) ≤ max 0 (min t 1) :=
  max_le_max le_rfl (min_le_min h le_rfl)

lemma clamp_sub_le (t l : ℝ) (hl : 0 ≤ l) : max 0 (min (t + l) 1) - max 0 (min t 1) ≤ l := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma clamp_nonneg (x : ℝ) : 0 ≤ max 0 (min x 1) := le_max_left _ _

lemma clamp_le_one (x : ℝ) : max 0 (min x 1) ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

/-! ## Shortest-interval widths -/

/-- One window carrying probability `p` bounds the shortest width. -/
lemma shortestWidth_le_of_window {μ : Measure ℝ} {p t w : ℝ} (hp : 0 < p)
    (h : p ≤ μ.real (Icc t (t + w))) : shortestWidth μ p ≤ w := by
  refine csInf_le ⟨0, ?_⟩ ⟨t, h⟩
  rintro l ⟨t', ht'⟩
  by_contra hl
  rw [Icc_eq_empty (by linarith), measureReal_empty] at ht'
  linarith

/-- If every window carrying probability `p` has length at least `l₀`, the shortest width is at
least `l₀`. -/
lemma le_shortestWidth {μ : Measure ℝ} {p l₀ : ℝ} (hne : p ≤ μ.real (Icc 0 (0 + 1)))
    (h : ∀ t l, p ≤ μ.real (Icc t (t + l)) → l₀ ≤ l) : l₀ ≤ shortestWidth μ p :=
  le_csInf ⟨1, 0, hne⟩ (fun l ⟨t, ht⟩ => h t l ht)

lemma window_eq {α β : ℝ} (i j : ℕ) (hα : α = i + 1) (hβ : β = j + 1) {t l : ℝ} (hl : 0 ≤ l) :
    (betaMeasure α β).real (Icc t (t + l))
      = (cdfPoly i j).eval (max 0 (min (t + l) 1)) - (cdfPoly i j).eval (max 0 (min t 1)) := by
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  rw [real_Icc hα0 hβ0 (by linarith), cdf_clamp i j hα hβ, cdf_clamp i j hα hβ]

lemma unit_window {α β : ℝ} (i j : ℕ) (hα : α = i + 1) (hβ : β = j + 1) :
    (betaMeasure α β).real (Icc 0 (0 + 1)) = 1 := by
  rw [window_eq i j hα hβ zero_le_one, zero_add, min_self, max_eq_right zero_le_one,
    min_eq_left zero_le_one, max_self, eval_cdfPoly_zero, sub_zero]
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have := cdf_clamp i j hα hβ 1
  rw [cdf_one_le hα0 hβ0 le_rfl, min_self, max_eq_right zero_le_one] at this
  exact this.symm

/-- A passing count: the window `[t, t + w]` inside `[0, 1]` carries probability `p`. -/
lemma shortest_pass {α β : ℝ} (i j : ℕ) (hα : α = i + 1) (hβ : β = j + 1) {p t w : ℝ}
    (hp : 0 < p) (ht0 : 0 ≤ t) (hw : 0 ≤ w) (htw : t + w ≤ 1)
    (h : p ≤ (cdfPoly i j).eval (t + w) - (cdfPoly i j).eval t) :
    shortestWidth (betaMeasure α β) p ≤ w := by
  refine shortestWidth_le_of_window (t := t) hp ?_
  rw [window_eq i j hα hβ hw, min_eq_left htw, max_eq_right (by linarith),
    min_eq_left (by linarith), max_eq_right ht0]
  exact h

lemma eval_cdfPoly_zero_zero (x : ℝ) : (cdfPoly 0 0).eval x = x := by
  rw [eval_cdfPoly]; simp

lemma eval_cdfPoly_one_one (x : ℝ) : (cdfPoly 1 1).eval x = 3 * x ^ 2 - 2 * x ^ 3 := by
  rw [eval_cdfPoly]; simp [Finset.sum_range_succ]; ring

/-- The uniform posterior: a window of length `l` carries at most `l`.
Paper Section 4.3, the case `n = 0`. -/
lemma uniform_window (t l : ℝ) : (betaMeasure 1 1).real (Icc t (t + l)) ≤ max 0 l := by
  rcases le_or_gt 0 l with hl | hl
  · rw [window_eq 0 0 (by norm_num) (by norm_num) hl, eval_cdfPoly_zero_zero,
      eval_cdfPoly_zero_zero, max_eq_right hl]
    exact clamp_sub_le t l hl
  · rw [Icc_eq_empty (by linarith), measureReal_empty]
    exact le_max_left _ _

/-- `G(e) - G(s) ≤ L (3/2 - L²/2)` for `G x = 3x² - 2x³`, `0 ≤ s ≤ e ≤ 1`, `e - s ≤ L ≤ 1`. -/
lemma poly_window {s e L : ℝ} (_hs : 0 ≤ s) (hse : s ≤ e) (_he : e ≤ 1) (hd : e - s ≤ L)
    (hL : L ≤ 1) :
    (3 * e ^ 2 - 2 * e ^ 3) - (3 * s ^ 2 - 2 * s ^ 3) ≤ L * (3 / 2 - L ^ 2 / 2) := by
  have key : (3 * e ^ 2 - 2 * e ^ 3) - (3 * s ^ 2 - 2 * s ^ 3)
      = (e - s) * (3 * (e + s) - 3 * (e + s) ^ 2 / 2 - (e - s) ^ 2 / 2) := by ring
  have h1 : 3 * (e + s) - 3 * (e + s) ^ 2 / 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (e + s - 1)]
  have hd0 : 0 ≤ e - s := by linarith
  have h2 : (e - s) * (3 * (e + s) - 3 * (e + s) ^ 2 / 2 - (e - s) ^ 2 / 2)
      ≤ (e - s) * (3 / 2 - (e - s) ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hd0
  have hid : L * (3 / 2 - L ^ 2 / 2) - (e - s) * (3 / 2 - (e - s) ^ 2 / 2)
      = (L - (e - s)) * (3 / 2 - (L ^ 2 + L * (e - s) + (e - s) ^ 2) / 2) := by ring
  have hsq : L ^ 2 + L * (e - s) + (e - s) ^ 2 ≤ 3 := by
    have hL0 : 0 ≤ L := le_trans hd0 hd
    nlinarith [mul_le_mul hL hL hL0 zero_le_one, mul_le_mul hL hd (hd0) zero_le_one,
      mul_le_mul hd hd hd0 hL0]
  have h3 : 0 ≤ (L - (e - s)) * (3 / 2 - (L ^ 2 + L * (e - s) + (e - s) ^ 2) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Every window of length `l ≤ L` under `Beta(2, 2)` carries at most `L (3/2 - L²/2)`. -/
lemma beta22_window (t l L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hl : l ≤ L) :
    (betaMeasure 2 2).real (Icc t (t + l)) ≤ L * (3 / 2 - L ^ 2 / 2) := by
  have hpos : 0 ≤ L * (3 / 2 - L ^ 2 / 2) := mul_nonneg hL0 (by nlinarith)
  rcases le_or_gt 0 l with hl0 | hl0
  · rw [window_eq 1 1 (by norm_num) (by norm_num) hl0, eval_cdfPoly_one_one,
      eval_cdfPoly_one_one]
    exact poly_window (clamp_nonneg t) (clamp_mono (by linarith)) (clamp_le_one _)
      ((clamp_sub_le t l hl0).trans hl) hL1
  · rw [Icc_eq_empty (by linarith), measureReal_empty]
    exact hpos

/-- The centred window for `Beta(2, 2)`.
Paper Section 4.3, the count `y = 1` at `n = 2`. -/
theorem beta22_centred : (betaMeasure 2 2).real (Icc (3 / 20) (17 / 20)) = 1757 / 2000 := by
  have h := window_eq (α := 2) (β := 2) (t := 3 / 20) (l := 7 / 10) 1 1 (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 : ℝ) / 20 + 7 / 10 = 17 / 20 by norm_num] at h
  rw [h, eval_cdfPoly_one_one, eval_cdfPoly_one_one]
  norm_num [max_def, min_def]

/-- No window of length `0.70` under `Beta(2, 2)` carries more than `0.8785`.
Paper Section 4.3, the count `y = 1` at `n = 2`. -/
theorem beta22_maxWindow (t : ℝ) : (betaMeasure 2 2).real (Icc t (t + 7 / 10)) ≤ 1757 / 2000 := by
  have := beta22_window t (7 / 10) (7 / 10) (by norm_num) (by norm_num) le_rfl
  norm_num at this ⊢
  linarith

/-- Paper Section 4.3, the window `[0, 0.70]` for `Beta(1, 2)` and `Beta(2, 3)`. -/
theorem passing_windows :
    (betaMeasure 1 2).real (Icc 0 (7 / 10)) = 91 / 100 ∧
      (betaMeasure 2 3).real (Icc 0 (7 / 10)) = 9163 / 10000 := by
  constructor
  · have h := window_eq (α := 1) (β := 2) (t := 0) (l := 7 / 10) 0 1 (by norm_num) (by norm_num) (by norm_num)
    rw [zero_add] at h
    rw [h, eval_cdfPoly, eval_cdfPoly]
    norm_num [max_def, min_def, Finset.sum_range_succ]
  · have h := window_eq (α := 2) (β := 3) (t := 0) (l := 7 / 10) 1 2 (by norm_num) (by norm_num) (by norm_num)
    rw [zero_add] at h
    rw [h, eval_cdfPoly, eval_cdfPoly]
    norm_num [max_def, min_def, Finset.sum_range_succ, Nat.choose]

/-! ## The `Beta(1, 1)` shortest-interval example

Paper Section 4.3. Each `wsh_n_y` checks count `y` at sample size `n`. -/

lemma wsh_0_0 : ¬ Wsh 1 1 (1 / 20) 0 0 ≤ 7 / 10 := by
  unfold Wsh
  have hb : betaMeasure (1 + ((0 : ℕ) : ℝ)) (1 + ((0 - 0 : ℕ) : ℝ)) = betaMeasure 1 1 := by
    norm_num
  rw [hb, not_le]
  refine lt_of_lt_of_le (by norm_num : (7 : ℝ) / 10 < 9 / 10) (le_shortestWidth ?_ ?_)
  · rw [unit_window 0 0 (by norm_num) (by norm_num)]; norm_num
  · intro t l ht
    have := uniform_window t l
    have hmax : (9 : ℝ) / 10 ≤ max 0 l := by linarith
    rcases le_or_gt 0 l with hl | hl
    · rwa [max_eq_right hl] at hmax
    · rw [max_eq_left hl.le] at hmax; norm_num at hmax

lemma wsh_2_1 : ¬ Wsh 1 1 (1 / 20) 2 1 ≤ 7 / 10 := by
  unfold Wsh
  have hb : betaMeasure (1 + ((1 : ℕ) : ℝ)) (1 + ((2 - 1 : ℕ) : ℝ)) = betaMeasure 2 2 := by
    norm_num
  rw [hb, not_le]
  refine lt_of_lt_of_le (by norm_num : (7 : ℝ) / 10 < 71 / 100) (le_shortestWidth ?_ ?_)
  · rw [unit_window 1 1 (by norm_num) (by norm_num)]; norm_num
  · intro t l ht
    by_contra hl
    have := beta22_window t l (71 / 100) (by norm_num) (by norm_num) (not_le.1 hl).le
    norm_num at ht this
    linarith

lemma wsh_1_0 : Wsh 1 1 (1 / 20) 1 0 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 0) 0 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ]

lemma wsh_1_1 : Wsh 1 1 (1 / 20) 1 1 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 3 / 10) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ]

lemma wsh_2_0 : Wsh 1 1 (1 / 20) 2 0 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 0) 0 2 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ, Nat.choose]

lemma wsh_2_2 : Wsh 1 1 (1 / 20) 2 2 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 3 / 10) 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ]

lemma wsh_3_0 : Wsh 1 1 (1 / 20) 3 0 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 0) 0 3 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ, Nat.choose]

lemma wsh_3_1 : Wsh 1 1 (1 / 20) 3 1 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 0) 1 2 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ, Nat.choose]

lemma wsh_3_2 : Wsh 1 1 (1 / 20) 3 2 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 3 / 10) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ, Nat.choose]

lemma wsh_3_3 : Wsh 1 1 (1 / 20) 3 3 ≤ 7 / 10 := by
  unfold Wsh
  refine shortest_pass (t := 3 / 10) 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  rw [eval_cdfPoly, eval_cdfPoly]; norm_num [Finset.sum_range_succ]

/-- Paper Section 4.3, the display of `A^sh(0), …, A^sh(3)`. -/
theorem shortest_values :
    assuranceSh 1 1 (1 / 20) (7 / 10) 0 = 0 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 1 = 1 ∧
      assuranceSh 1 1 (1 / 20) (7 / 10) 2 = 2 / 3 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 3 = 1 := by
  simp only [assuranceSh, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  simp only [wsh_0_0, wsh_1_0, wsh_1_1, wsh_2_0, wsh_2_1, wsh_2_2, wsh_3_0, wsh_3_1, wsh_3_2,
    wsh_3_3, ite_true, ite_false]
  rw [predictive_one_one (by norm_num), predictive_one_one (by norm_num),
    predictive_one_one (by norm_num), predictive_one_one (by norm_num),
    predictive_one_one (by norm_num), predictive_one_one (by norm_num),
    predictive_one_one (by norm_num), predictive_one_one (by norm_num)]
  norm_num

/-- Paper Section 4.3, the paragraph after the `A^sh` display. -/
theorem shortest_woc :
    (∀ y ≤ 1, Wsh 1 1 (1 / 20) 1 y ≤ 7 / 10) ∧ ¬ (∀ y ≤ 2, Wsh 1 1 (1 / 20) 2 y ≤ 7 / 10) ∧
      (∀ y ≤ 3, Wsh 1 1 (1 / 20) 3 y ≤ 7 / 10) := by
  refine ⟨fun y hy => ?_, fun h => wsh_2_1 (h 1 (by norm_num)), fun y hy => ?_⟩
  · interval_cases y
    exacts [wsh_1_0, wsh_1_1]
  · interval_cases y
    exacts [wsh_3_0, wsh_3_1, wsh_3_2, wsh_3_3]

/-- Paper Section 4.3, the paragraph after the `A^sh` display. -/
theorem shortest_levels (q : ℝ) (hq : 2 / 3 < q) (hq1 : q ≤ 1) :
    q ≤ assuranceSh 1 1 (1 / 20) (7 / 10) 1 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 2 < q ∧
      q ≤ assuranceSh 1 1 (1 / 20) (7 / 10) 3 := by
  obtain ⟨-, h1, h2, h3⟩ := shortest_values
  rw [h1, h2, h3]
  exact ⟨hq1, hq, hq1⟩

/-! ## Equal-tailed widths

Paper Table 4, the `Beta(2, 5)` and `Beta(1, 10)` rows. Each `W25_n_y` and `W110_n_y` checks
count `y` at sample size `n`. -/

lemma etWidth_le_of {α β u xlo xhi w : ℝ} (_hu0 : 0 < u) (hu1 : u < 1)
    (hlo : cdf (betaMeasure α β) xlo < u) (hhi : 1 - u ≤ cdf (betaMeasure α β) xhi)
    (hw : xhi - xlo ≤ w) : etWidth α β u ≤ w := by
  have h1 := quantile_le (by linarith : (0 : ℝ) < 1 - u) hhi
  have h2 := le_quantile hu1 hlo
  unfold etWidth
  linarith

lemma lt_etWidth_of {α β u ylo yhi w : ℝ} (hu0 : 0 < u) (_hu1 : u < 1)
    (hlo : u ≤ cdf (betaMeasure α β) ylo) (hhi : cdf (betaMeasure α β) yhi < 1 - u)
    (hw : w < yhi - ylo) : w < etWidth α β u := by
  have h1 := le_quantile (by linarith : 1 - u < 1) hhi
  have h2 := quantile_le hu0 hlo
  unfold etWidth
  linarith

/-- Evaluate the integer-shape distribution function at a rational point. -/
macro "beta_cdf" i:num j:num : tactic =>
  `(tactic| (rw [cdf_nat' $i $j (by norm_num) (by norm_num) (by norm_num) (by norm_num)];
              norm_num [Finset.sum_range_succ, Nat.choose]))

lemma W25_2_0 : W 2 5 (1 / 20) 2 0 ≤ 11 / 25 := by
  unfold W
  refine etWidth_le_of (xlo := 46 / 1000) (xhi := 471 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 1 6

lemma W25_2_1 : ¬ W 2 5 (1 / 20) 2 1 ≤ 11 / 25 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 112 / 1000) (yhi := 599 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 2 5

lemma W25_2_2 : ¬ W 2 5 (1 / 20) 2 2 ≤ 11 / 25 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 193 / 1000) (yhi := 710 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 3 4

lemma W25_3_0 : W 2 5 (1 / 20) 3 0 ≤ 11 / 25 := by
  unfold W
  refine etWidth_le_of (xlo := 41 / 1000) (xhi := 430 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 1 7

lemma W25_3_1 : ¬ W 2 5 (1 / 20) 3 1 ≤ 11 / 25 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 98 / 1000) (yhi := 549 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 2 6

lemma W25_3_2 : ¬ W 2 5 (1 / 20) 3 2 ≤ 11 / 25 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 169 / 1000) (yhi := 655 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 3 5

lemma W25_3_3 : ¬ W 2 5 (1 / 20) 3 3 ≤ 11 / 25 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 252 / 1000) (yhi := 748 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 4 4

lemma W110_1_0 : W 1 10 (1 / 20) 1 0 ≤ 1 / 4 := by
  unfold W
  refine etWidth_le_of (xlo := 4 / 1000) (xhi := 239 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 0 10

lemma W110_1_1 : ¬ W 1 10 (1 / 20) 1 1 ≤ 1 / 4 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 34 / 1000) (yhi := 364 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 1 9

lemma W110_2_0 : W 1 10 (1 / 20) 2 0 ≤ 1 / 4 := by
  unfold W
  refine etWidth_le_of (xlo := 4 / 1000) (xhi := 221 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 0 11

lemma W110_2_1 : ¬ W 1 10 (1 / 20) 2 1 ≤ 1 / 4 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 31 / 1000) (yhi := 338 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 1 10

lemma W110_2_2 : ¬ W 1 10 (1 / 20) 2 2 ≤ 1 / 4 := by
  unfold W; rw [not_le]
  refine lt_etWidth_of (ylo := 72 / 1000) (yhi := 438 / 1000) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> beta_cdf 2 9

/-- Paper Table 4, the `Beta(2, 5)` row. -/
theorem et_median_values :
    assurance 2 5 (1 / 20) (11 / 25) 2 = 15 / 28 ∧ assurance 2 5 (1 / 20) (11 / 25) 3 = 5 / 12 := by
  simp only [assurance, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [W25_2_0, W25_2_1, W25_2_2, W25_3_0, W25_3_1, W25_3_2, W25_3_3, ite_true, ite_false,
    add_zero]
  rw [predictive_nat 1 4 (by norm_num) (by norm_num), predictive_nat 1 4 (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

/-- Paper Table 4, the `Beta(1, 10)` row. -/
theorem et_assurance_values :
    assurance 1 10 (1 / 20) (1 / 4) 1 = 10 / 11 ∧ assurance 1 10 (1 / 20) (1 / 4) 2 = 5 / 6 := by
  simp only [assurance, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [W110_1_0, W110_1_1, W110_2_0, W110_2_1, W110_2_2, ite_true, ite_false, add_zero]
  rw [predictive_nat 0 9 (by norm_num) (by norm_num), predictive_nat 0 9 (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

end Exact
end AssuranceBound
