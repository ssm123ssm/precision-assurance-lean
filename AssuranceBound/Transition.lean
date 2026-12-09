import AssuranceBound.Definitions
import AssuranceBound.Proofs

/-!
# The beta-binomial one-step transition

Every sequence of `n` outcomes extends by a failure or a success. The predictive probability of
count `y` at `n + 1` collects the failure extensions of count `y` and the success extensions of
count `y - 1` at `n`. `predictive_extension` states this for an arbitrary function of the count.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace AssuranceBound

lemma beta_add_one_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta α (β + 1) = β / (α + β) * beta α β := by
  have hc : α + β ≠ 0 := by linarith
  have hG : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold beta
  rw [show α + (β + 1) = (α + β) + 1 by ring, Real.Gamma_add_one hβ.ne', Real.Gamma_add_one hc]
  field_simp

lemma predictive_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n y : ℕ) :
    0 ≤ predictive a b n y := by
  unfold predictive
  have := beta_pos ha hb
  have : 0 < beta (a + y) (b + ((n - y : ℕ) : ℝ)) := beta_pos (by positivity) (by positivity)
  positivity

lemma predictive_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    0 < predictive a b n y := by
  unfold predictive
  have := beta_pos ha hb
  have : 0 < beta (a + y) (b + ((n - y : ℕ) : ℝ)) := beta_pos (by positivity) (by positivity)
  have : (0 : ℝ) < n.choose y := by exact_mod_cast Nat.choose_pos hy
  positivity

/-- The predictive probability of any set of counts is at most one.
Paper Eq. (4), so `A(n) ≤ 1`. -/
lemma sum_predictive_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) : ∑ y ∈ S, predictive a b n y ≤ 1 := by
  rw [← sum_predictive ha hb n]
  exact sum_le_sum_of_subset_of_nonneg hS (fun y _ _ => predictive_nonneg ha hb n y)

lemma assuranceOf_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ) :
    assuranceOf a b Wf w n ≤ 1 :=
  sum_predictive_le_one ha hb n (filter_subset _ _)

lemma assuranceOf_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n : ℕ) : 0 ≤ assuranceOf a b Wf w n :=
  sum_nonneg (fun y _ => predictive_nonneg ha hb n y)

/-- Paper Eq. (4). -/
lemma assurance_eq_assuranceOf (a b u w : ℝ) (n : ℕ) :
    assurance a b u w n = assuranceOf a b (W a b u) w n := rfl

/-- Paper Eq. (4) with `W^sh`, Section 4.3. -/
lemma assuranceSh_eq_assuranceOf (a b u w : ℝ) (n : ℕ) :
    assuranceSh a b u w n = assuranceOf a b (Wsh a b u) w n := rfl

/-- `m_n(y) {1 - p_n(y)} = C(n, y) B(a + y, b + n + 1 - y) / B(a, b)`, the failure extensions.
Paper Section 4.2. -/
lemma predictive_mul_fail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    predictive a b n y * (1 - succProb a b n y)
      = (n.choose y : ℝ) * beta (a + y) (b + ((n + 1 - y : ℕ) : ℝ)) / beta a b := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have hc : (0 : ℝ) < a + b + n := by positivity
  have hcast : ((n + 1 - y : ℕ) : ℝ) = ((n - y : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - y = (n - y) + 1 by omega]; push_cast; ring
  rw [hcast, ← add_assoc, beta_add_one_right hα hβ, hsum]
  unfold predictive succProb
  have hB := beta_pos ha hb
  rw [Nat.cast_sub hy]
  field_simp
  ring

/-- `m_n(y) p_n(y) = C(n, y) B(a + y + 1, b + n - y) / B(a, b)`, the success extensions.
Paper Section 4.2. -/
lemma predictive_mul_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy : y ≤ n) :
    predictive a b n y * succProb a b n y
      = (n.choose y : ℝ) * beta (a + y + 1) (b + ((n - y : ℕ) : ℝ)) / beta a b := by
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy
  have hc : (0 : ℝ) < a + b + n := by positivity
  rw [beta_add_one_left hα hβ, hsum]
  unfold predictive succProb
  have hB := beta_pos ha hb
  field_simp

/-- The one-step transition. For every function `g` of the count,
`∑_y m_{n+1}(y) g(y) = ∑_y m_n(y) [{1 - p_n(y)} g(y) + p_n(y) g(y + 1)]`.
Paper Section 4.2, with `p_n(y)` of Eq. (9). -/
theorem predictive_extension {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (g : ℕ → ℝ) :
    ∑ y ∈ range (n + 2), predictive a b (n + 1) y * g y
      = ∑ y ∈ range (n + 1), predictive a b n y
          * ((1 - succProb a b n y) * g y + succProb a b n y * g (y + 1)) := by
  set F : ℕ → ℝ := fun y => (n.choose y : ℝ) * beta (a + y) (b + ((n + 1 - y : ℕ) : ℝ)) / beta a b
  set S : ℕ → ℝ := fun y => (n.choose y : ℝ) * beta (a + y + 1) (b + ((n - y : ℕ) : ℝ)) / beta a b
  have hpred0 : predictive a b (n + 1) 0 = F 0 := by simp [predictive, F]
  have hpred : ∀ y ∈ range (n + 1), predictive a b (n + 1) (y + 1) = F (y + 1) + S y := by
    intro y _
    simp only [predictive, F, S, Nat.choose_succ_succ', Nat.cast_add, Nat.cast_succ]
    rw [show n + 1 - (y + 1) = n - y by omega]
    ring_nf
  have hF : F (n + 1) = 0 := by simp [F, Nat.choose_succ_self]
  have hrhs : ∀ y ∈ range (n + 1), predictive a b n y
      * ((1 - succProb a b n y) * g y + succProb a b n y * g (y + 1)) = F y * g y + S y * g (y + 1) := by
    intro y hy
    have hy' : y ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hy)
    rw [mul_add, ← mul_assoc, ← mul_assoc, predictive_mul_fail ha hb hy',
      predictive_mul_succ ha hb hy']
  rw [sum_congr rfl hrhs, sum_add_distrib, sum_range_succ' _ (n + 1), hpred0,
    sum_congr rfl (fun y hy => by rw [hpred y hy])]
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_succ (fun x => F (x + 1) * g (x + 1)) n, sum_range_succ' (fun x => F x * g x) n,
    hF]
  ring

/-- The pointwise transition `m_{n+1}(y) = m_n(y) {1 - p_n(y)} + m_n(y - 1) p_n(y - 1)` for
`1 ≤ y ≤ n`.
Paper Section 4.2, with `p_n(y)` of Eq. (9). -/
theorem predictive_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ} (hy1 : 1 ≤ y)
    (hyn : y ≤ n) :
    predictive a b (n + 1) y = predictive a b n y * (1 - succProb a b n y)
      + predictive a b n (y - 1) * succProb a b n (y - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  rw [predictive_mul_fail ha hb hyn, predictive_mul_succ ha hb (by omega)]
  simp only [predictive, Nat.choose_succ_succ', Nat.add_sub_cancel]
  rw [show n + 1 - (k + 1) = n - k by omega, show n - k = (n - (k + 1)) + 1 by omega]
  push_cast
  ring_nf

end AssuranceBound
