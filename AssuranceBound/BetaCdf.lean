import AssuranceBound.Transition
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Beta distribution functions with integer shapes

For `Beta(i + 1, j + 1)` the distribution function is the binomial upper tail
`∑_{k > i} C(N, k) x^k (1 - x)^(N - k)` with `N = i + j + 1`. The proof differentiates the sum
of Bernstein polynomials, which telescopes to the density, and applies the fundamental theorem
of calculus.

Paper Section 4.3 and Appendix C cite this form from Olver et al. (2010, Eq. 8.17.5).
-/

open MeasureTheory ProbabilityTheory Set Filter Polynomial

noncomputable section

namespace AssuranceBound
namespace BetaCdf

/-- `B(i + 1, j + 1) = i! j! / (i + j + 1)!`. -/
lemma beta_nat (i j : ℕ) :
    beta ((i : ℝ) + 1) ((j : ℝ) + 1) = (i.factorial * j.factorial : ℝ) / (i + j + 1).factorial := by
  unfold beta
  rw [show (i : ℝ) + 1 + ((j : ℝ) + 1) = ((i + j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- `1 / B(i + 1, j + 1) = (i + j + 1) C(i + j, i)`. -/
lemma one_div_beta_nat (i j : ℕ) :
    1 / beta ((i : ℝ) + 1) ((j : ℝ) + 1) = ((i + j + 1 : ℕ) : ℝ) * ((i + j).choose i : ℝ) := by
  rw [beta_nat]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at h
  have h' : ((i + j).choose i : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast h
  have hf : ((i + j + 1).factorial : ℝ) = ((i + j + 1 : ℕ) : ℝ) * (i + j).factorial := by
    exact_mod_cast Nat.factorial_succ (i + j)
  have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [hf, ← h']
  field_simp

/-- `∑_{ν ≤ j} b_{N, i + ν + 1}` with `N = i + j + 1`. -/
def cdfPoly (i j : ℕ) : ℝ[X] :=
  ∑ ν ∈ Finset.range (j + 1), bernsteinPolynomial ℝ (i + j + 1) (i + ν + 1)

lemma derivative_cdfPoly (i j : ℕ) :
    derivative (cdfPoly i j) = ((i + j + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (i + j) i := by
  unfold cdfPoly
  rw [derivative_sum]
  simp_rw [bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel]
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.sum_range_sub' (fun ν => bernsteinPolynomial ℝ (i + j) (i + ν)) (j + 1)
  simp only [add_zero] at this
  rw [show i + (j + 1) = i + j + 1 by ring,
    bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self (i + j)), sub_zero] at this
  rw [← this]
  rfl

lemma eval_cdfPoly (i j : ℕ) (x : ℝ) :
    (cdfPoly i j).eval x = ∑ ν ∈ Finset.range (j + 1),
      ((i + j + 1).choose (i + ν + 1) : ℝ) * x ^ (i + ν + 1) * (1 - x) ^ (j - ν) := by
  simp only [cdfPoly, eval_finsetSum, bernsteinPolynomial, eval_mul, eval_pow, eval_sub, eval_one,
    eval_X, eval_natCast]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  rw [show i + j + 1 - (i + ν + 1) = j - ν by omega]

lemma eval_derivative_cdfPoly (i j : ℕ) (x : ℝ) :
    (derivative (cdfPoly i j)).eval x
      = ((i + j + 1 : ℕ) : ℝ) * ((i + j).choose i : ℝ) * (x ^ i * (1 - x) ^ j) := by
  rw [derivative_cdfPoly]
  simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_natCast,
    Nat.add_sub_cancel_left]
  ring

lemma eval_cdfPoly_zero (i j : ℕ) : (cdfPoly i j).eval 0 = 0 := by
  rw [eval_cdfPoly]
  refine Finset.sum_eq_zero (fun ν _ => ?_)
  simp

lemma betaPDFReal_nat {i j : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    betaPDFReal ((i : ℝ) + 1) ((j : ℝ) + 1) t = (derivative (cdfPoly i j)).eval t := by
  rw [eval_derivative_cdfPoly, betaPDFReal, ite_eq_left ⟨ht0, ht1⟩, one_div_beta_nat,
    show (i : ℝ) + 1 - 1 = (i : ℕ) by ring, show (j : ℝ) + 1 - 1 = (j : ℕ) by ring,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- `F(x) = μ (-∞, x]` as a set integral of the density. -/
lemma cdf_eq_setIntegral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (betaMeasure α β) x = ∫ t in Iic x, betaPDFReal α β t := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, integral_betaMeasure hα hβ,
    ← integral_indicator measurableSet_Iic]
  congr 1
  ext t
  by_cases ht : t ∈ Iic x <;> simp [ht]

/-- The distribution function of `Beta(i + 1, j + 1)` on `[0, 1]`.
Paper Section 4.3, Olver et al. (2010, Eq. 8.17.5). -/
theorem cdf_nat (i j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (betaMeasure ((i : ℝ) + 1) ((j : ℝ) + 1)) x = (cdfPoly i j).eval x := by
  have hα : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hβ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [cdf_eq_setIntegral hα hβ]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
    (fun t ht => by
      have : t ≤ 0 := by
        by_contra h
        exact ht.2 ⟨lt_of_not_ge h, ht.1⟩
      simp [betaPDFReal, not_lt.2 this])]
  rw [integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo
      (fun t ht => betaPDFReal_nat (i := i) (j := j) ht.1 (lt_of_lt_of_le ht.2 hx1)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Polynomial.hasDerivAt _ t)
      ((Polynomial.continuous _).intervalIntegrable _ _),
    eval_cdfPoly_zero, sub_zero]

/-- The challenge form of `cdf_nat`, the binomial upper tail.
Paper Section 4.3, Olver et al. (2010, Eq. 8.17.5). -/
theorem cdf_nat_Icc (i j : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (betaMeasure ((i : ℝ) + 1) ((j : ℝ) + 1)) x
      = ∑ k ∈ Finset.Icc (i + 1) (i + j + 1),
          ((i + j + 1).choose k : ℝ) * x ^ k * (1 - x) ^ (i + j + 1 - k) := by
  rw [cdf_nat i j hx0 hx1, eval_cdfPoly, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show i + j + 1 + 1 - (i + 1) = j + 1 by omega]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  rw [show i + 1 + ν = i + ν + 1 by ring, show i + j + 1 - (i + ν + 1) = j - ν by omega]

/-- `cdf_nat` for shapes given as reals equal to `i + 1` and `j + 1`. -/
theorem cdf_nat' {α β : ℝ} (i j : ℕ) (hα : α = i + 1) (hβ : β = j + 1) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    cdf (betaMeasure α β) x = ∑ ν ∈ Finset.range (j + 1),
      ((i + j + 1).choose (i + ν + 1) : ℝ) * x ^ (i + ν + 1) * (1 - x) ^ (j - ν) := by
  subst hα hβ
  rw [cdf_nat i j hx0 hx1, eval_cdfPoly]

lemma cdf_nonpos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : x ≤ 0) :
    cdf (betaMeasure α β) x = 0 := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_setIntegral hα hβ]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
  have : ¬ (0 < t) := not_lt.2 (le_trans (mem_Iic.1 ht) hx)
  simp [betaPDFReal, this]

lemma cdf_one_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    cdf (betaMeasure α β) x = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  refine le_antisymm (cdf_le_one _ _) ?_
  have hae := ae_mem_Icc_betaMeasure α β
  rw [cdf_eq_real, measureReal_def, ← ENNReal.toReal_one]
  have h1 : betaMeasure α β (Iic x) = 1 := by
    rw [← measure_univ (μ := betaMeasure α β)]
    refine measure_congr ?_
    filter_upwards [hae] with t ht
    simp only [eq_iff_iff]
    exact ⟨fun _ => trivial, fun _ => le_trans ht.2 hx⟩
  rw [h1]

lemma nullSingleton_beta (α β : ℝ) : NullSingletonClass (betaMeasure α β) := by
  unfold betaMeasure; infer_instance

/-- `μ [s, t] = F(t) - F(s)` for `s ≤ t`. -/
lemma real_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {s t : ℝ} (hst : s ≤ t) :
    (betaMeasure α β).real (Icc s t) = cdf (betaMeasure α β) t - cdf (betaMeasure α β) s := by
  have := isProbabilityMeasureBeta hα hβ
  have := nullSingleton_beta α β
  rw [measureReal_def, ← measure_congr (Ioc_ae_eq_Icc (μ := betaMeasure α β)), ← measureReal_def,
    cdf_eq_real, cdf_eq_real]
  have hset : Iic t \ Iic s = Ioc s t := by
    ext z; simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le]; tauto
  rw [← hset, measureReal_sdiff (Iic_subset_Iic.2 hst) measurableSet_Iic]

end BetaCdf
end AssuranceBound
