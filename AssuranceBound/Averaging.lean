import AssuranceBound.Transition

/-!
# Averaging criteria

The one-step identity for average length, its sufficient monotonicity condition and the sharpness
of that condition (paper Appendix D), and monotonicity of optimized average coverage under a
common beta prior (paper Proposition 2).
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace AssuranceBound

/-! ## Average length -/

/-- Paper Proposition 3. -/
theorem alc_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (𝒲 : ℝ → ℝ → ℝ) (n : ℕ) :
    alc a b 𝒲 (n + 1) - alc a b 𝒲 n
      = ∑ y ∈ range (n + 1), predictive a b n y * alcGap 𝒲 (a + y) (b + ((n - y : ℕ) : ℝ)) := by
  have h := predictive_extension ha hb n (fun y => 𝒲 (a + y) (b + ((n + 1 - y : ℕ) : ℝ)))
  unfold alc
  rw [show n + 1 + 1 = n + 2 from rfl, h, ← sum_sub_distrib]
  refine sum_congr rfl (fun y hy => ?_)
  have hy' : y ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hy)
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy'
  have h1 : b + ((n + 1 - y : ℕ) : ℝ) = b + ((n - y : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - y = (n - y) + 1 by omega]; push_cast; ring
  have h2 : b + ((n + 1 - (y + 1) : ℕ) : ℝ) = b + ((n - y : ℕ) : ℝ) := by
    rw [show n + 1 - (y + 1) = n - y by omega]
  have h3 : a + ((y + 1 : ℕ) : ℝ) = a + y + 1 := by push_cast; ring
  simp only [h1, h2, h3]
  unfold alcGap succProb
  rw [← hsum]
  generalize a + (y : ℝ) = α at hα ⊢
  generalize b + ((n - y : ℕ) : ℝ) = β at hβ ⊢
  have hc : α + β ≠ 0 := by linarith
  field_simp
  ring

/-- `ALC(1) - ALC(0) = Δ(a, b)`.
Paper Proposition 3, last sentence. -/
theorem alc_first_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (𝒲 : ℝ → ℝ → ℝ) :
    alc a b 𝒲 1 - alc a b 𝒲 0 = alcGap 𝒲 a b := by
  rw [alc_step ha hb 𝒲 0]
  have hB := beta_pos ha hb
  simp [predictive, hB.ne']

/-- Paper Appendix D, the reachable shapes `(a + i, b + j)` in the proof of Corollary 4. -/
lemma min_le_posterior_min {a b : ℝ} {n y : ℕ} (_hy : y ≤ n) :
    min a b ≤ min (a + y) (b + ((n - y : ℕ) : ℝ)) := by
  have h1 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have h2 : (0 : ℝ) ≤ ((n - y : ℕ) : ℝ) := Nat.cast_nonneg _
  exact min_le_min (by linarith) (by linarith)

/-- Paper Corollary 4. -/
theorem alc_antitone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (𝒲 : ℝ → ℝ → ℝ)
    (ht : alcThreshold 𝒲 < ((min a b : ℝ) : EReal)) : Antitone (alc a b 𝒲) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have hstep := alc_step ha hb 𝒲 n
  have hle : ∑ y ∈ range (n + 1), predictive a b n y * alcGap 𝒲 (a + y) (b + ((n - y : ℕ) : ℝ))
      ≤ 0 := by
    refine sum_nonpos (fun y hy => ?_)
    have hy' : y ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hy)
    obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb hy'
    refine mul_nonpos_of_nonneg_of_nonpos (predictive_nonneg ha hb n y) ?_
    by_contra hpos
    have hmem : ((min (a + y) (b + ((n - y : ℕ) : ℝ)) : ℝ) : EReal)
        ∈ insert (0 : EReal) ((fun p : ℝ × ℝ => ((min p.1 p.2 : ℝ) : EReal)) ''
          {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < alcGap 𝒲 p.1 p.2}) :=
      Set.mem_insert_of_mem _ ⟨(a + y, b + ((n - y : ℕ) : ℝ)), ⟨hα, hβ, not_le.1 hpos⟩, rfl⟩
    have h1 : ((min (a + y) (b + ((n - y : ℕ) : ℝ)) : ℝ) : EReal) ≤ alcThreshold 𝒲 :=
      le_sSup hmem
    have h2 : ((min a b : ℝ) : EReal) ≤ ((min (a + y) (b + ((n - y : ℕ) : ℝ)) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (min_le_posterior_min hy')
    exact absurd (h2.trans h1) (not_le.2 ht)
  linarith

/-- The cutoff is sharp.
Paper Appendix D, the paragraph after Corollary 4. -/
theorem alc_sharp (𝒲 : ℝ → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (hst : (s : EReal) < alcThreshold 𝒲) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ s < min a b ∧ alc a b 𝒲 0 < alc a b 𝒲 1 := by
  obtain ⟨e, he, hse⟩ := lt_sSup_iff.1 hst
  rcases (Set.mem_insert_iff.1 he) with rfl | ⟨p, ⟨hp1, hp2, hgap⟩, rfl⟩
  · exact absurd hse (not_lt.2 (by exact_mod_cast hs))
  · refine ⟨p.1, p.2, hp1, hp2, EReal.coe_lt_coe_iff.1 hse, ?_⟩
    have := alc_first_step hp1 hp2 𝒲
    linarith

/-! ## The posterior-probability martingale -/

/-- `(1 - x) f_{α,β}(x) = β / (α + β) f_{α,β+1}(x)`. -/
lemma one_sub_mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    (1 - x) * betaPDFReal α β x = β / (α + β) * betaPDFReal α (β + 1) x := by
  unfold betaPDFReal
  split_ifs with h
  · have hB := beta_pos hα hβ
    have hc : α + β ≠ 0 := by linarith
    rw [beta_add_one_right hα hβ, show β + 1 - 1 = (β - 1) + 1 by ring,
      Real.rpow_add_one (by linarith [h.2] : (1 - x) ≠ 0)]
    field_simp
  · simp

lemma integrable_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (betaPDFReal α β) := by
  by_contra h
  have := integral_betaPDFReal hα hβ
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- The probability of a measurable set under `Beta(α, β)` as an integral of the density. -/
lemma betaMeasure_real_eq_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {I : Set ℝ}
    (hI : MeasurableSet I) : (betaMeasure α β).real I = ∫ x, I.indicator (betaPDFReal α β) x := by
  have := isProbabilityMeasureBeta hα hβ
  rw [← integral_indicator_one hI, integral_betaMeasure hα hβ]
  congr 1
  ext x
  by_cases hx : x ∈ I <;> simp [hx]

/-- The posterior probability of a set is the predictive average of its probability after the
next observation.
Paper Eq. (19) for beta-binomial sampling. -/
theorem betaMeasure_real_mixture {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {I : Set ℝ}
    (hI : MeasurableSet I) :
    (betaMeasure α β).real I
      = α / (α + β) * (betaMeasure (α + 1) β).real I
        + β / (α + β) * (betaMeasure α (β + 1)).real I := by
  rw [betaMeasure_real_eq_integral hα hβ hI, betaMeasure_real_eq_integral (by linarith) hβ hI,
    betaMeasure_real_eq_integral hα (by linarith) hI, ← integral_const_mul, ← integral_const_mul,
    ← integral_add]
  · congr 1
    ext x
    by_cases hx : x ∈ I
    · simp only [Set.indicator_of_mem hx]
      have h1 := mul_betaPDFReal hα hβ x
      have h2 := one_sub_mul_betaPDFReal hα hβ x
      linarith
    · simp [hx]
  · exact ((integrable_betaPDFReal (by linarith) hβ).indicator hI).const_mul _
  · exact ((integrable_betaPDFReal hα (by linarith)).indicator hI).const_mul _

/-! ## Optimized average coverage -/

/-- The largest probability that `Beta(α, β)` gives a set `f i`. -/
def idxCoverage {κ : Type*} (f : κ → Set ℝ) (α β : ℝ) : ℝ :=
  ⨆ i, (betaMeasure α β).real (f i)

lemma idxCoverage_nonneg {κ : Type*} (f : κ → Set ℝ) (α β : ℝ) : 0 ≤ idxCoverage f α β :=
  Real.iSup_nonneg (fun _ => measureReal_nonneg)

lemma le_idxCoverage {κ : Type*} (f : κ → Set ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i : κ) :
    (betaMeasure α β).real (f i) ≤ idxCoverage f α β := by
  have := isProbabilityMeasureBeta hα hβ
  exact le_ciSup (f := fun i => (betaMeasure α β).real (f i))
    ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩ i

/-- The supremum of the mixture is at most the mixture of the suprema.
Paper Eq. (20), one step. -/
lemma idxCoverage_le_mixture {κ : Type*} (f : κ → Set ℝ) (hf : ∀ i, MeasurableSet (f i))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    idxCoverage f α β
      ≤ α / (α + β) * idxCoverage f (α + 1) β + β / (α + β) * idxCoverage f α (β + 1) := by
  have hc : 0 < α + β := by linarith
  refine Real.iSup_le (fun i => ?_) (by
    have := idxCoverage_nonneg f (α + 1) β
    have := idxCoverage_nonneg f α (β + 1)
    positivity)
  rw [betaMeasure_real_mixture hα hβ (hf i)]
  have h1 := le_idxCoverage f (by linarith : 0 < α + 1) hβ i
  have h2 := le_idxCoverage f hα (by linarith : 0 < β + 1) i
  have := div_pos hα hc
  have := div_pos hβ hc
  nlinarith

/-- `∑_y m_n(y) C(a + y, b + n - y)` with `C = idxCoverage f`. -/
def idxAcc {κ : Type*} (a b : ℝ) (f : κ → Set ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ range (n + 1), predictive a b n y * idxCoverage f (a + y) (b + ((n - y : ℕ) : ℝ))

/-- Paper Proposition 2 for an indexed family of sets. -/
theorem idxAcc_monotone {κ : Type*} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : κ → Set ℝ)
    (hf : ∀ i, MeasurableSet (f i)) : Monotone (idxAcc a b f) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  have h := predictive_extension ha hb n
    (fun y => idxCoverage f (a + y) (b + ((n + 1 - y : ℕ) : ℝ)))
  unfold idxAcc
  rw [show n + 1 + 1 = n + 2 from rfl, h]
  refine sum_le_sum (fun y hy => ?_)
  have hy' : y ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hy)
  obtain ⟨hα, hβ, hsum⟩ := posterior_shapes ha hb hy'
  have h1 : b + ((n + 1 - y : ℕ) : ℝ) = b + ((n - y : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - y = (n - y) + 1 by omega]; push_cast; ring
  have h2 : b + ((n + 1 - (y + 1) : ℕ) : ℝ) = b + ((n - y : ℕ) : ℝ) := by
    rw [show n + 1 - (y + 1) = n - y by omega]
  have h3 : a + ((y + 1 : ℕ) : ℝ) = a + y + 1 := by push_cast; ring
  simp only [h1, h2, h3]
  refine mul_le_mul_of_nonneg_left ?_ (predictive_nonneg ha hb n y)
  have hmix := idxCoverage_le_mixture f hf hα hβ
  unfold succProb
  rw [← hsum]
  have hc : a + y + (b + ((n - y : ℕ) : ℝ)) ≠ 0 := by linarith
  have e1 : 1 - (a + y) / (a + y + (b + ((n - y : ℕ) : ℝ)))
      = (b + ((n - y : ℕ) : ℝ)) / (a + y + (b + ((n - y : ℕ) : ℝ))) := by
    field_simp; ring
  rw [e1]
  linarith

/-- Paper Proposition 2 for a fixed family of measurable sets. -/
theorem accFam_monotone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (𝓘 : Set (Set ℝ))
    (h𝓘 : ∀ I ∈ 𝓘, MeasurableSet I) : Monotone (accFam a b 𝓘) :=
  idxAcc_monotone ha hb (fun I : 𝓘 => (I : Set ℝ)) (fun I => h𝓘 I I.2)

/-- Paper Proposition 2. -/
theorem acc_monotone {a b : ℝ} (l : ℝ) (ha : 0 < a) (hb : 0 < b) : Monotone (acc a b l) :=
  idxAcc_monotone ha hb (fun t : ℝ => Set.Icc t (t + l)) (fun _ => measurableSet_Icc)

end AssuranceBound
