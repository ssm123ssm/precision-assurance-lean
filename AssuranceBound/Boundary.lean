import AssuranceBound.Transition

/-!
# Passing boundaries

The change in assurance from `n` to `n + 1` is the probability of extensions that enter the
passing set minus that of extensions that leave it. The block identities of Section 4.2 follow
because only the boundary groups change their contribution. None of this uses the shape of the
width function.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open Finset

noncomputable section

namespace AssuranceBound
namespace Boundary

lemma sum_eq_sum_indicator {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range (n + 1)) (f : ℕ → ℝ) :
    ∑ y ∈ S, f y = ∑ y ∈ range (n + 1), f y * (if y ∈ S then 1 else 0) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, inter_eq_right.2 hS]

lemma assuranceOf_eq_sum (a b : ℝ) (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ) :
    assuranceOf a b Wf w n
      = ∑ y ∈ range (n + 1), predictive a b n y * (if y ∈ passSetOf Wf w n then 1 else 0) :=
  sum_eq_sum_indicator (filter_subset _ _) _

/-- `A(n + 1) - A(n)` is the probability of extensions entering the passing set minus that
of extensions leaving it.
Paper Section 4.2, the paragraph after Eq. (9). -/
theorem assuranceChange {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ) :
    assuranceOf a b Wf w (n + 1) - assuranceOf a b Wf w n
      = ∑ y ∈ range (n + 1), predictive a b n y *
          ((1 - succProb a b n y) *
              ((if y ∈ passSetOf Wf w (n + 1) then 1 else 0)
                - (if y ∈ passSetOf Wf w n then 1 else 0))
            + succProb a b n y *
              ((if y + 1 ∈ passSetOf Wf w (n + 1) then 1 else 0)
                - (if y ∈ passSetOf Wf w n then 1 else 0))) := by
  rw [assuranceOf_eq_sum, assuranceOf_eq_sum, predictive_extension ha hb n, ← sum_sub_distrib]
  exact sum_congr rfl (fun y _ => by ring)

/-- A fixed lower block loses the success extensions of count `j - 1`.
Paper Section 4.2, the display `A(n + 1) = A(n) - m_n(j - 1) p_n(j - 1)`. -/
theorem lowerBlockFixed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hS : passSetOf Wf w n = range j) (hS' : passSetOf Wf w (n + 1) = range j) :
    assuranceOf a b Wf w (n + 1)
      = assuranceOf a b Wf w n - predictive a b n (j - 1) * succProb a b n (j - 1) := by
  have h := assuranceChange ha hb Wf w n
  rw [hS, hS', sum_eq_single (j - 1)] at h
  · simp only [mem_range] at h
    split_ifs at h <;> first | linear_combination h | (exfalso; omega)
  · intro y hy hne
    simp only [mem_range] at hy ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- An expanding lower block gains the failure extensions of count `j`.
Paper Section 4.2, the display `A(n + 1) = A(n) + m_n(j) {1 - p_n(j)}`. -/
theorem lowerBlockExpands {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n j : ℕ) (hjn : j ≤ n)
    (hS : passSetOf Wf w n = range j) (hS' : passSetOf Wf w (n + 1) = range (j + 1)) :
    assuranceOf a b Wf w (n + 1)
      = assuranceOf a b Wf w n + predictive a b n j * (1 - succProb a b n j) := by
  have h := assuranceChange ha hb Wf w n
  rw [hS, hS', sum_eq_single j] at h
  · simp only [mem_range] at h
    split_ifs at h <;> first | linear_combination h | (exfalso; omega)
  · intro y hy hne
    simp only [mem_range] at hy ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- A fixed upper block loses the failure extensions of count `k`.
Paper Section 4.2, an upper block treated as a lower block for the failure count. -/
theorem upperBlockFixed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n k : ℕ) (hkn : k ≤ n)
    (hS : passSetOf Wf w n = Icc k n) (hS' : passSetOf Wf w (n + 1) = Icc (k + 1) (n + 1)) :
    assuranceOf a b Wf w (n + 1)
      = assuranceOf a b Wf w n - predictive a b n k * (1 - succProb a b n k) := by
  have h := assuranceChange ha hb Wf w n
  rw [hS, hS', sum_eq_single k] at h
  · simp only [mem_Icc] at h
    split_ifs at h <;> first | linear_combination h | (exfalso; omega)
  · intro y hy hne
    simp only [mem_range, mem_Icc] at hy ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- An expanding upper block gains the success extensions of count `k - 1`.
Paper Section 4.2, an upper block treated as a lower block for the failure count. -/
theorem upperBlockExpands {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
    (hS : passSetOf Wf w n = Icc k n) (hS' : passSetOf Wf w (n + 1) = Icc k (n + 1)) :
    assuranceOf a b Wf w (n + 1)
      = assuranceOf a b Wf w n + predictive a b n (k - 1) * succProb a b n (k - 1) := by
  have h := assuranceChange ha hb Wf w n
  rw [hS, hS', sum_eq_single (k - 1)] at h
  · simp only [mem_Icc] at h
    split_ifs at h <;> first | linear_combination h | (exfalso; omega)
  · intro y hy hne
    simp only [mem_range, mem_Icc] at hy ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- Two fixed blocks lose at both boundaries.
Paper Section 4.2, two passing blocks of the form of Eq. (8). -/
theorem twoBlocksFixed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Wf : ℕ → ℕ → ℝ) (w : ℝ)
    (n j k : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n)
    (hS : passSetOf Wf w n = range j ∪ Icc k n)
    (hS' : passSetOf Wf w (n + 1) = range j ∪ Icc (k + 1) (n + 1)) :
    assuranceOf a b Wf w (n + 1)
      = assuranceOf a b Wf w n - predictive a b n (j - 1) * succProb a b n (j - 1)
          - predictive a b n k * (1 - succProb a b n k) := by
  have h := assuranceChange ha hb Wf w n
  rw [hS, hS', sum_eq_add_of_mem (j - 1) k (mem_range.2 (by omega)) (mem_range.2 (by omega))
    (by omega)] at h
  · simp only [mem_union, mem_range, mem_Icc] at h
    split_ifs at h <;> first | linear_combination h | (exfalso; omega)
  · intro y hy hne
    simp only [mem_range, mem_union, mem_Icc] at hy ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)

end Boundary
end AssuranceBound
