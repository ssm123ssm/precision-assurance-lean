import AssuranceBound.Selection

/-!
# Precision criteria as assurance conditions

Results for Section 3 and Appendix A of the paper. The first part holds for any finite
predictive distribution. The second part proves that equal-tailed and shortest beta widths are
monotone and continuous in the posterior probability, which the MCC equivalence needs, and
specializes every result to the beta-binomial model.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace AssuranceBound


/-! ## Finite predictive distributions -/

section Finite

variable {ι : Type*} {s : Finset ι} {m X : ι → ℝ}

lemma probLE_mono (hm : ∀ y ∈ s, 0 ≤ m y) {l l' : ℝ} (h : l ≤ l') :
    probLE s m X l ≤ probLE s m X l' := by
  unfold probLE
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => hm y (Finset.mem_filter.1 hy).1)
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.trans h⟩

lemma probLE_le_one (hm : ∀ y ∈ s, 0 ≤ m y) (hsum : ∑ y ∈ s, m y = 1) (l : ℝ) :
    probLE s m X l ≤ 1 := by
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y hy _ => hm y hy)

lemma probLE_add_compl (l : ℝ) :
    probLE s m X l + ∑ y ∈ s.filter (fun y => ¬ X y ≤ l), m y = ∑ y ∈ s, m y :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-- If `q ≤ Pr{X ≤ t}` with `q > 0`, the largest value of `X` at most `t` gives the same
probability. -/
lemma exists_value_le (hq : 0 < q) {t : ℝ} (ht : q ≤ probLE s m X t) :
    ∃ y ∈ s, X y ≤ t ∧ probLE s m X (X y) = probLE s m X t := by
  have hne : (s.filter (fun y => X y ≤ t)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp only [probLE, h, Finset.sum_empty] at ht
    linarith
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ X hne
  rw [Finset.mem_filter] at hy
  refine ⟨y, hy.1, hy.2, ?_⟩
  unfold probLE
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hz, hzy⟩
    exact ⟨hz, hzy.trans hy.2⟩
  · rintro ⟨hz, hzt⟩
    exact ⟨hz, hmax z (Finset.mem_filter.2 ⟨hz, hzt⟩)⟩

lemma isLeast_lowerQuantileSet (hsum : ∑ y ∈ s, m y = 1) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsLeast {l | q ≤ probLE s m X l} (lowerQuantile s m X q) := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  set V := (s.filter (fun y => q ≤ probLE s m X (X y))).image X
  have hV : V.Nonempty := by
    obtain ⟨y, hy, -⟩ := Finset.exists_max_image s X hs
    obtain ⟨z, hz, -, hzeq⟩ := exists_value_le (X := X) hq0
      (show q ≤ probLE s m X (s.sup' hs X) by
        rw [show probLE s m X (s.sup' hs X) = 1 by
          unfold probLE
          rw [Finset.filter_true_of_mem (fun z hz => Finset.le_sup' X hz), hsum]]
        exact hq1)
    refine ⟨X z, Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, ?_⟩, rfl⟩⟩
    rw [hzeq, show probLE s m X (s.sup' hs X) = 1 by
      unfold probLE
      rw [Finset.filter_true_of_mem (fun z hz => Finset.le_sup' X hz), hsum]]
    exact hq1
  have hleast : IsLeast {l | q ≤ probLE s m X l} (V.min' hV) := by
    constructor
    · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.1 (V.min'_mem hV)
      rw [← hyeq]
      exact (Finset.mem_filter.1 hy).2
    · intro t ht
      obtain ⟨y, hy, hyt, hyeq⟩ := exists_value_le hq0 ht
      refine (V.min'_le (X y) (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩, rfl⟩)).trans
        hyt
      rw [hyeq]
      exact ht
  rw [lowerQuantile, hleast.csInf_eq]
  exact hleast

/-- The lower quantile is attained.
Paper Appendix A, the sentence after Eq. (17). -/
theorem lowerQuantile_le_iff (hm : ∀ y ∈ s, 0 ≤ m y) (hsum : ∑ y ∈ s, m y = 1) {q l : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) : lowerQuantile s m X q ≤ l ↔ q ≤ probLE s m X l := by
  have h := isLeast_lowerQuantileSet (X := X) hsum hq0 hq1
  exact ⟨fun hl => h.1.trans (probLE_mono hm hl), fun hl => h.2 hl⟩

lemma probGE_eq_probLE_neg (l : ℝ) : probGE s m X l = probLE s m (fun y => -X y) (-l) := by
  unfold probGE probLE
  congr 1
  ext y
  simp only [Finset.mem_filter, neg_le_neg_iff]

/-- The upper quantile is attained.
Paper Appendix A, the upper median of coverage used for MCC. -/
theorem le_upperQuantile_iff (hm : ∀ y ∈ s, 0 ≤ m y) (hsum : ∑ y ∈ s, m y = 1) {q l : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) : l ≤ upperQuantile s m X q ↔ q ≤ probGE s m X l := by
  have h := isLeast_lowerQuantileSet (m := m) (X := fun y => -X y) hsum hq0 hq1
  set L := lowerQuantile s m (fun y => -X y) q
  have hG : IsGreatest {l | q ≤ probGE s m X l} (-L) := by
    constructor
    · show q ≤ probGE s m X (-L)
      rw [probGE_eq_probLE_neg, neg_neg]
      exact h.1
    · intro l hl
      have : q ≤ probLE s m (fun y => -X y) (-l) := by rwa [← probGE_eq_probLE_neg]
      have := h.2 this
      linarith
  rw [upperQuantile, hG.csSup_eq]
  constructor
  · intro hl
    rw [probGE_eq_probLE_neg]
    exact h.1.trans (probLE_mono hm (by linarith))
  · intro hl
    exact hG.2 hl

/-- With every mass positive, the full mass sits at or below `l` exactly when every value does. -/
lemma probLE_eq_one_iff (hm : ∀ y ∈ s, 0 < m y) (hsum : ∑ y ∈ s, m y = 1) (l : ℝ) :
    probLE s m X l = 1 ↔ ∀ y ∈ s, X y ≤ l := by
  constructor
  · intro h y hy
    by_contra hyl
    have hc := probLE_add_compl (m := m) (X := X) (s := s) l
    have hpos : m y ≤ ∑ z ∈ s.filter (fun z => ¬ X z ≤ l), m z :=
      Finset.single_le_sum (fun z hz => (hm z (Finset.mem_filter.1 hz).1).le)
        (Finset.mem_filter.2 ⟨hy, hyl⟩)
    have := hm y hy
    linarith
  · intro h
    unfold probLE
    rw [Finset.filter_true_of_mem h, hsum]

/-- `L_1` is the largest value.
Paper Appendix A, `L_1(n) = max_y W(y, n)`. -/
theorem isGreatest_lowerQuantile_one (hm : ∀ y ∈ s, 0 < m y) (hsum : ∑ y ∈ s, m y = 1) :
    IsGreatest (X '' ↑s) (lowerQuantile s m X 1) := by
  have hm' : ∀ y ∈ s, 0 ≤ m y := fun y hy => (hm y hy).le
  have key : ∀ l, lowerQuantile s m X 1 ≤ l ↔ ∀ y ∈ s, X y ≤ l := by
    intro l
    rw [lowerQuantile_le_iff hm' hsum one_pos le_rfl, ← probLE_eq_one_iff hm hsum]
    exact ⟨fun h => le_antisymm (probLE_le_one hm' hsum l) h, fun h => h.ge⟩
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s X hs
  have hle : lowerQuantile s m X 1 ≤ X y := (key _).2 hmax
  have hge : ∀ z ∈ s, X z ≤ lowerQuantile s m X 1 := (key _).1 le_rfl
  refine ⟨⟨y, hy, le_antisymm (hge y hy) hle⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hge z hz

/-- WOC is `A(n) = 1` when every outcome has positive predictive probability.
Paper Appendix A. -/
theorem woc_iff (hm : ∀ y ∈ s, 0 < m y) (hsum : ∑ y ∈ s, m y = 1) (w : ℝ) :
    (∀ y ∈ s, X y ≤ w) ↔ probLE s m X w = 1 :=
  (probLE_eq_one_iff hm hsum w).symm

/-- The width–coverage inverse relation. For a width family that is monotone and continuous in
the posterior probability on `(0, 1)`, `W_p ≤ l ↔ C_l ≥ p`.
Paper Appendix A, the display after Eq. (18). -/
theorem le_coverage_iff {Wp : ℝ → ℝ} (hmono : MonotoneOn Wp (Ioo 0 1))
    (hcont : ContinuousOn Wp (Ioo 0 1)) {p l : ℝ} (hp : p ∈ Ioo 0 1) :
    Wp p ≤ l ↔ p ≤ coverage Wp l := by
  have hbdd : BddAbove {p | p ∈ Ioo (0 : ℝ) 1 ∧ Wp p ≤ l} := ⟨1, fun x hx => hx.1.2.le⟩
  constructor
  · intro h
    exact le_csSup hbdd ⟨hp, h⟩
  · intro h
    by_contra hlt
    push Not at hlt
    have hca : ContinuousAt Wp p := hcont.continuousAt (isOpen_Ioo.mem_nhds hp)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hca.eventually (lt_mem_nhds hlt))
    have hub : ∀ x ∈ {p | p ∈ Ioo (0 : ℝ) 1 ∧ Wp p ≤ l}, x ≤ p - ε / 2 := by
      rintro x ⟨hx, hxl⟩
      by_contra hxp
      push Not at hxp
      rcases le_or_gt p x with hpx | hxp'
      · have := hmono hp hx hpx
        linarith
      · have := hball (show dist x p < ε by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        linarith
    rcases eq_empty_or_nonempty {p | p ∈ Ioo (0 : ℝ) 1 ∧ Wp p ≤ l} with he | hne
    · rw [coverage, he, Real.sSup_empty] at h
      linarith [hp.1]
    · have := csSup_le hne hub
      rw [coverage] at h
      linarith

/-- MCC with the upper median of coverage is `A(n) ≥ 1/2`.
Paper Appendix A. -/
theorem mcc_iff (hm : ∀ y ∈ s, 0 ≤ m y) (hsum : ∑ y ∈ s, m y = 1) {Wp : ι → ℝ → ℝ}
    (hreg : ∀ y ∈ s, MonotoneOn (Wp y) (Ioo 0 1) ∧ ContinuousOn (Wp y) (Ioo 0 1)) {w p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    p ≤ upperQuantile s m (fun y => coverage (Wp y) w) (1 / 2)
      ↔ 1 / 2 ≤ probLE s m (fun y => Wp y p) w := by
  rw [le_upperQuantile_iff hm hsum (by norm_num) (by norm_num)]
  have : probGE s m (fun y => coverage (Wp y) w) p = probLE s m (fun y => Wp y p) w := by
    unfold probGE probLE
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, ((le_coverage_iff (hreg y hy).1 (hreg y hy).2 hp).2 h)⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, ((le_coverage_iff (hreg y hy).1 (hreg y hy).2 hp).1 h)⟩
  rw [this]

/-- Region-form MWOC implies `A(n) ≥ 1 - γ`.
Paper Appendix A, last paragraph. -/
theorem regionMWOC_le (hm : ∀ y ∈ s, 0 ≤ m y) {W : ι → ℝ} {w γ : ℝ} {R : Finset ι}
    (h : RegionMWOC s m W w γ R) : 1 - γ ≤ probLE s m W w := by
  obtain ⟨hRs, hmass, hpass⟩ := h
  refine hmass.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ =>
    hm y (Finset.mem_filter.1 hy).1))
  intro y hy
  exact Finset.mem_filter.2 ⟨hRs hy, hpass y hy⟩

/-- Probability-form MWOC is `A(n) ≥ 1 - γ`.
Paper Section 3 and Appendix A, last paragraph. -/
theorem probMWOC_iff (hm : ∀ y ∈ s, 0 ≤ m y) (W : ι → ℝ) (w γ : ℝ) :
    ProbMWOC s m W w γ ↔ 1 - γ ≤ probLE s m W w := by
  constructor
  · rintro ⟨R, hR⟩
    exact regionMWOC_le hm hR
  · intro h
    exact ⟨s.filter (fun y => W y ≤ w), Finset.filter_subset _ _, h,
      fun y hy => (Finset.mem_filter.1 hy).2⟩

end Finite

/-- Region-form MWOC with the most probable outcomes can fail while the probability form holds.
Paper Section 3 and Appendix A, where the converse need not hold. -/
theorem regionMWOC_counterexample :
    ∃ (m W : Fin 5 → ℝ) (w γ t : ℝ),
      (∀ y, 0 ≤ m y) ∧ ∑ y, m y = 1 ∧ 0 < γ ∧ γ < 1 ∧
      1 - γ ≤ ∑ y ∈ topRegion Finset.univ m t, m y ∧
      (∀ t', t < t' → ∑ y ∈ topRegion Finset.univ m t', m y < 1 - γ) ∧
      1 - γ ≤ probLE Finset.univ m W w ∧
      ¬ RegionMWOC Finset.univ m W w γ (topRegion Finset.univ m t) := by
  refine ⟨![7 / 20, 3 / 10, 1 / 5, 1 / 10, 1 / 20], ![0, 0, 0, 1, 0], 1 / 2, 3 / 25, 1 / 10,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro y; fin_cases y <;> norm_num
  · simp [Fin.sum_univ_five]; norm_num
  · simp only [topRegion, Finset.sum_filter, Fin.sum_univ_five]
    norm_num
  · intro t' ht'
    have hsub : topRegion Finset.univ ![(7 : ℝ) / 20, 3 / 10, 1 / 5, 1 / 10, 1 / 20] t'
        ⊆ {0, 1, 2} := by
      intro y hy
      simp only [topRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      fin_cases y <;> simp at hy ⊢ <;> linarith
    calc _ ≤ ∑ y ∈ ({0, 1, 2} : Finset (Fin 5)), ![(7 : ℝ) / 20, 3 / 10, 1 / 5, 1 / 10, 1 / 20] y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => by fin_cases y <;> norm_num)
      _ < 1 - 3 / 25 := by simp; norm_num
  · simp only [probLE, Finset.sum_filter, Fin.sum_univ_five]
    norm_num
  · rintro ⟨-, -, hpass⟩
    have := hpass 3 (by simp [topRegion])
    norm_num at this

/-! ## Regularity of equal-tailed beta widths -/

section Regularity

variable {α β : ℝ}

lemma betaMeasure_singleton (α β x : ℝ) : betaMeasure α β {x} = 0 := by
  rw [betaMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

lemma betaMeasure_Iic_zero (α β : ℝ) : betaMeasure α β (Iic 0) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic (fun x hx => betaPDF_eq_zero_of_nonpos hx)

lemma betaMeasure_Ioi_one (α β : ℝ) : betaMeasure α β (Ioi 1) = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
  exact setLIntegral_eq_zero measurableSet_Ioi
    (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx))

lemma cdf_beta_zero (hα : 0 < α) (hβ : 0 < β) : cdf (betaMeasure α β) 0 = 0 := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, measureReal_def, betaMeasure_Iic_zero]
  rfl

lemma cdf_beta_one (hα : 0 < α) (hβ : 0 < β) : cdf (betaMeasure α β) 1 = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def,
    betaMeasure_Ioi_one]
  simp

lemma continuous_cdf_beta (hα : 0 < α) (hβ : 0 < β) : Continuous (cdf (betaMeasure α β)) := by
  have := isProbabilityMeasureBeta hα hβ
  set F := cdf (betaMeasure α β)
  refine continuous_iff_continuousAt.2 (fun x => ?_)
  have hleft : Function.leftLim F x = F x := by
    have h := F.measure_singleton x
    rw [measure_cdf, betaMeasure_singleton] at h
    have h1 : F x - Function.leftLim F x ≤ 0 := ENNReal.ofReal_eq_zero.1 h.symm
    have h2 : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
    linarith
  have hl : ContinuousWithinAt F (Iio x) x :=
    (F.mono.continuousWithinAt_Iio_iff_leftLim_eq).2 hleft
  have hr : ContinuousWithinAt F (Ioi x) x := (F.right_continuous x).mono Ioi_subset_Ici_self
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hl, hr⟩

lemma cdf_beta_strictMonoOn (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (cdf (betaMeasure α β)) (Icc 0 1) := by
  have := isProbabilityMeasureBeta hα hβ
  intro x hx y hy hxy
  set F := cdf (betaMeasure α β)
  have h := F.measure_Ioc x y
  rw [measure_cdf] at h
  have hpos : betaMeasure α β (Ioc x y) ≠ 0 := by
    rw [betaMeasure, Ne, withDensity_apply_eq_zero'
      (show Measurable (betaPDF α β) from (measurable_betaPDFReal α β).ennreal_ofReal).aemeasurable]
    intro h0
    have hsub : Ioo x y ⊆ {z | betaPDF α β z ≠ 0} ∩ Ioc x y := by
      intro z hz
      refine ⟨?_, Ioo_subset_Ioc_self hz⟩
      simp only [mem_ofPred_eq, betaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact betaPDFReal_pos (by linarith [hx.1, hz.1]) (by linarith [hy.2, hz.2]) hα hβ
    have := measure_mono_null hsub h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [h, Ne, ENNReal.ofReal_eq_zero, not_le] at hpos
  linarith

/-- If each tail of `Beta(α, β)` beyond distance `t` from a point `m` has probability at most
`u`, then `Q_u ≥ m - t` and `Q_{1-u} ≤ m + t`, so the equal-tailed width is at most `2 t`. For a
general measure the lower endpoint can fall below `m - t` when the distribution function is flat
at level `u`. A beta distribution function is strictly increasing on `[0, 1]`, which rules this
out.
Paper Section 5, the paragraph before Proposition 1, and Appendix B, the first step of the proof
of Proposition 1. -/
theorem etWidth_le_of_tails_le (hα : 0 < α) (hβ : 0 < β) {u m t : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) (hlow : (betaMeasure α β).real (Iic (m - t)) ≤ u)
    (hup : (betaMeasure α β).real (Ici (m + t)) ≤ u) :
    m - t ≤ quantile (betaMeasure α β) u ∧ quantile (betaMeasure α β) (1 - u) ≤ m + t ∧
      etWidth α β u ≤ 2 * t := by
  have := isProbabilityMeasureBeta hα hβ
  have hQup : quantile (betaMeasure α β) (1 - u) ≤ m + t := by
    refine quantile_le (by linarith) ?_
    rw [cdf_eq_real]
    have hc : (betaMeasure α β).real (Iic (m + t)) = 1 - (betaMeasure α β).real (Ioi (m + t)) := by
      rw [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
    have hsub : (betaMeasure α β).real (Ioi (m + t)) ≤ (betaMeasure α β).real (Ici (m + t)) :=
      measureReal_mono Ioi_subset_Ici_self
    linarith
  -- every point below `m - t` has distribution function below `u`
  have hbelow : ∀ s, s < m - t → cdf (betaMeasure α β) s < u := by
    intro s hs
    rcases le_or_gt s 0 with hs0 | hs0
    · calc cdf (betaMeasure α β) s ≤ cdf (betaMeasure α β) 0 := (cdf (betaMeasure α β)).mono hs0
        _ = 0 := cdf_beta_zero hα hβ
        _ < u := hu0
    · have hlow' : cdf (betaMeasure α β) (m - t) ≤ u := by rw [cdf_eq_real]; exact hlow
      have hmt1 : m - t < 1 := by
        by_contra h
        have h1 := (cdf (betaMeasure α β)).mono (not_lt.1 h)
        rw [cdf_beta_one hα hβ] at h1
        linarith
      calc cdf (betaMeasure α β) s < cdf (betaMeasure α β) (m - t) :=
            cdf_beta_strictMonoOn hα hβ ⟨hs0.le, by linarith⟩ ⟨by linarith, hmt1.le⟩ hs
        _ ≤ u := hlow'
  have hQlow : m - t ≤ quantile (betaMeasure α β) u := by
    by_contra h
    have h' := not_le.1 h
    have := le_quantile hu1 (hbelow _ (by linarith : (quantile (betaMeasure α β) u + (m - t)) / 2
      < m - t))
    linarith
  refine ⟨hQlow, hQup, ?_⟩
  unfold etWidth
  linarith

lemma quantile_mono_of(μ : Measure ℝ) {v v' : ℝ} (hv0 : 0 < v) (hvv : v ≤ v') (hv1 : v' < 1) :
    quantile μ v ≤ quantile μ v' :=
  csInf_le_csInf (bddBelow_quantileSet μ hv0) (nonempty_quantileSet μ hv1)
    (fun _ hx => hvv.trans hx)

lemma quantile_cdf_beta (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    quantile (betaMeasure α β) (cdf (betaMeasure α β) x) = x := by
  set F := cdf (betaMeasure α β)
  have hsm := cdf_beta_strictMonoOn hα hβ
  have hleast : IsLeast {x' | F x ≤ F x'} x := by
    refine ⟨show F x ≤ F x from le_rfl, fun x' hx' => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases le_or_gt 0 x' with h0 | h0
    · have := hsm ⟨h0, by linarith [hx.2]⟩ ⟨hx.1.le, hx.2.le⟩ hlt
      exact absurd hx' (not_le.2 this)
    · have h1 : F x' ≤ F 0 := F.mono h0.le
      have h2 : F 0 < F x := hsm ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      exact absurd hx' (not_le.2 (h1.trans_lt h2))
  exact hleast.csInf_eq

lemma exists_cdf_beta_eq (hα : 0 < α) (hβ : 0 < β) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, cdf (betaMeasure α β) x = v := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_cdf_beta hα hβ).continuousOn
  rw [cdf_beta_zero hα hβ, cdf_beta_one hα hβ] at hivt
  obtain ⟨x, hx, hxv⟩ := hivt ⟨hv.1.le, hv.2.le⟩
  refine ⟨x, ⟨?_, ?_⟩, hxv⟩
  · rcases hx.1.lt_or_eq with h | h
    · exact h
    · rw [← h, cdf_beta_zero hα hβ] at hxv; linarith [hv.1]
  · rcases hx.2.lt_or_eq with h | h
    · exact h
    · rw [h, cdf_beta_one hα hβ] at hxv; linarith [hv.2]

lemma quantile_beta_mem (hα : 0 < α) (hβ : 0 < β) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    quantile (betaMeasure α β) v ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_cdf_beta_eq hα hβ hv
  rw [quantile_cdf_beta hα hβ hx]
  exact hx

lemma continuousOn_quantile_beta (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (quantile (betaMeasure α β)) (Ioo 0 1) := by
  intro v hv
  refine (continuousAt_of_monotoneOn_of_image_mem_nhds
    (fun v hv v' hv' hvv => quantile_mono_of _ hv.1 hvv hv'.2)
    (isOpen_Ioo.mem_nhds hv) ?_).continuousWithinAt
  refine mem_of_superset (isOpen_Ioo.mem_nhds (quantile_beta_mem hα hβ hv)) ?_
  intro x hx
  have hF : cdf (betaMeasure α β) x ∈ Ioo (0 : ℝ) 1 := by
    have hsm := cdf_beta_strictMonoOn hα hβ
    constructor
    · rw [← cdf_beta_zero hα hβ]
      exact hsm ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    · rw [← cdf_beta_one hα hβ]
      exact hsm ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2
  exact ⟨_, hF, quantile_cdf_beta hα hβ hx⟩

/-- The equal-tailed width of `Beta(α, β)` is monotone and continuous in the posterior
probability on `(0, 1)`.
Paper Appendix A, the regularity of equal-tailed widths before Eq. (18). -/
theorem etFamily_regular (hα : 0 < α) (hβ : 0 < β) :
    MonotoneOn (etFamily α β) (Ioo 0 1) ∧ ContinuousOn (etFamily α β) (Ioo 0 1) := by
  have hQ := continuousOn_quantile_beta hα hβ
  have hfam : etFamily α β = fun p => quantile (betaMeasure α β) (1 - (1 - p) / 2)
      - quantile (betaMeasure α β) ((1 - p) / 2) := by
    funext p
    unfold etFamily etWidth
    norm_num
  rw [hfam]
  constructor
  · intro p hp p' hp' hpp
    dsimp only
    have h1 : quantile (betaMeasure α β) (1 - (1 - p) / 2)
        ≤ quantile (betaMeasure α β) (1 - (1 - p') / 2) :=
      quantile_mono_of _ (by linarith [hp.1, hp.2]) (by linarith) (by linarith [hp'.2])
    have h2 : quantile (betaMeasure α β) ((1 - p') / 2)
        ≤ quantile (betaMeasure α β) ((1 - p) / 2) :=
      quantile_mono_of _ (by linarith [hp'.2]) (by linarith) (by linarith [hp.1])
    linarith
  · intro p hp
    have hup : ContinuousWithinAt (fun p => quantile (betaMeasure α β) (1 - (1 - p) / 2))
        (Ioo 0 1) p := by
      have hin : 1 - (1 - p) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have hc : ContinuousAt (fun p : ℝ => 1 - (1 - p) / 2) p := by fun_prop
      exact (ContinuousAt.comp (f := fun p : ℝ => 1 - (1 - p) / 2)
        (hQ.continuousAt (isOpen_Ioo.mem_nhds hin)) hc).continuousWithinAt
    have hlo : ContinuousWithinAt (fun p => quantile (betaMeasure α β) ((1 - p) / 2))
        (Ioo 0 1) p := by
      have hin : (1 - p) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
      have hc : ContinuousAt (fun p : ℝ => (1 - p) / 2) p := by fun_prop
      exact (ContinuousAt.comp (f := fun p : ℝ => (1 - p) / 2)
        (hQ.continuousAt (isOpen_Ioo.mem_nhds hin)) hc).continuousWithinAt
    exact hup.sub hlo

end Regularity

/-! ## Regularity of shortest beta widths

The shortest width inverts the window maximum `M(l)`, the largest probability of a window of
length `l`. `M` is continuous by compactness and strictly increasing on `[0, 1]` because the beta
distribution function is continuous and strictly increasing there. -/

section ShortestRegularity

variable {α β : ℝ}

lemma cdf_beta_eq_zero (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : x ≤ 0) :
    cdf (betaMeasure α β) x = 0 :=
  le_antisymm ((cdf _).mono hx |>.trans (cdf_beta_zero hα hβ).le) (cdf_nonneg _ x)

lemma cdf_beta_eq_one (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    cdf (betaMeasure α β) x = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  exact le_antisymm (cdf_le_one _ x) ((cdf_beta_one hα hβ).symm.le.trans ((cdf _).mono hx))

/-- The probability of the window `[t, t + l]` is `F(t + l) - F(t)`. -/
lemma beta_window_eq (hα : 0 < α) (hβ : 0 < β) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (betaMeasure α β).real (Icc t (t + l))
      = cdf (betaMeasure α β) (t + l) - cdf (betaMeasure α β) t := by
  have := isProbabilityMeasureBeta hα hβ
  rw [← measureReal_congr (Ioc_ae_eq_Icc' (betaMeasure_singleton α β t)), measureReal_def]
  have h := (cdf (betaMeasure α β)).measure_Ioc t (t + l)
  rw [measure_cdf] at h
  rw [h, ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf _).mono (by linarith)))]

/-- The largest window probability over windows `[t, t + l]` that start in `[0, 1]`. -/
def windowMax (α β l : ℝ) : ℝ :=
  sSup ((fun t => cdf (betaMeasure α β) (t + l) - cdf (betaMeasure α β) t) '' Icc 0 1)

lemma continuous_windowMax (hα : 0 < α) (hβ : 0 < β) : Continuous (windowMax α β) := by
  have hF := continuous_cdf_beta hα hβ
  exact isCompact_Icc.continuous_sSup
    (f := fun l t => cdf (betaMeasure α β) (t + l) - cdf (betaMeasure α β) t)
    (show Continuous (fun p : ℝ × ℝ => cdf (betaMeasure α β) (p.2 + p.1)
      - cdf (betaMeasure α β) p.2) by fun_prop)

/-- Moving a window of length `l ≤ 1` inside `[0, 1]` does not lower its probability. -/
lemma window_clamp (hα : 0 < α) (hβ : 0 < β) {l : ℝ} (hl1 : l ≤ 1) (t : ℝ) :
    ∃ t₀ ∈ Icc 0 (1 - l), cdf (betaMeasure α β) (t + l) - cdf (betaMeasure α β) t
      ≤ cdf (betaMeasure α β) (t₀ + l) - cdf (betaMeasure α β) t₀ := by
  set F := cdf (betaMeasure α β)
  rcases lt_or_ge t 0 with ht | ht
  · refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [cdf_beta_eq_zero hα hβ ht.le, cdf_beta_zero hα hβ]
    linarith [F.mono (show t + l ≤ 0 + l by linarith)]
  rcases le_or_gt t (1 - l) with ht' | ht'
  · exact ⟨t, ⟨ht, ht'⟩, le_rfl⟩
  · refine ⟨1 - l, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [show 1 - l + l = 1 by ring, cdf_beta_one hα hβ]
    have := isProbabilityMeasureBeta hα hβ
    linarith [cdf_le_one (betaMeasure α β) (t + l), F.mono ht'.le]

/-- For `0 ≤ l ≤ 1` the window maximum is attained at a window inside `[0, 1]`, and it bounds
the probability of every window of length `l`. -/
lemma windowMax_spec (hα : 0 < α) (hβ : 0 < β) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∃ t ∈ Icc 0 (1 - l),
      windowMax α β l = cdf (betaMeasure α β) (t + l) - cdf (betaMeasure α β) t ∧
      ∀ t', cdf (betaMeasure α β) (t' + l) - cdf (betaMeasure α β) t' ≤ windowMax α β l := by
  set F := cdf (betaMeasure α β)
  have hF := continuous_cdf_beta hα hβ
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show (0 : ℝ) ≤ 1 - l by linarith))
    (show Continuous (fun t => F (t + l) - F t) by fun_prop).continuousOn
  have hall : ∀ t', F (t' + l) - F t' ≤ F (t + l) - F t := by
    intro t'
    obtain ⟨t₀, ht₀, hle⟩ := window_clamp hα hβ hl1 t'
    exact hle.trans (hmax ht₀)
  have heq : windowMax α β l = F (t + l) - F t := by
    refine le_antisymm (csSup_le ((nonempty_Icc.2 zero_le_one).image _) ?_)
      (le_csSup ⟨F (t + l) - F t, ?_⟩ (mem_image_of_mem _ ⟨ht.1, by linarith [ht.2]⟩))
    · rintro _ ⟨t', -, rfl⟩
      exact hall t'
    · rintro _ ⟨t', -, rfl⟩
      exact hall t'
  exact ⟨t, ht, heq, fun t' => heq ▸ hall t'⟩

lemma windowMax_zero (hα : 0 < α) (hβ : 0 < β) : windowMax α β 0 = 0 := by
  obtain ⟨t, -, h, -⟩ := windowMax_spec hα hβ le_rfl zero_le_one
  rw [h, add_zero, sub_self]

lemma windowMax_one (hα : 0 < α) (hβ : 0 < β) : windowMax α β 1 = 1 := by
  have := isProbabilityMeasureBeta hα hβ
  obtain ⟨t, -, h, hall⟩ := windowMax_spec hα hβ zero_le_one le_rfl
  refine le_antisymm ?_ ?_
  · rw [h]
    linarith [cdf_le_one (betaMeasure α β) (t + 1), cdf_nonneg (betaMeasure α β) t]
  · have := hall 0
    rwa [zero_add, cdf_beta_one hα hβ, cdf_beta_zero hα hβ, sub_zero] at this

lemma windowMax_strictMonoOn (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (windowMax α β) (Icc 0 1) := by
  have := isProbabilityMeasureBeta hα hβ
  set F := cdf (betaMeasure α β)
  have hsm := cdf_beta_strictMonoOn hα hβ
  intro l hl l' hl' hll
  obtain ⟨t, ht, h, -⟩ := windowMax_spec hα hβ hl.1 hl.2
  obtain ⟨-, -, -, hall'⟩ := windowMax_spec hα hβ hl'.1 hl'.2
  rw [h]
  rcases le_or_gt t (1 - l') with htl | htl
  · have : F (t + l) < F (t + l') :=
      hsm ⟨by linarith [ht.1, hl.1], by linarith [ht.2]⟩ ⟨by linarith [ht.1, hl'.1], by linarith⟩
        (by linarith)
    linarith [hall' t]
  · have h1 : F (1 - l') < F t :=
      hsm ⟨by linarith [hl'.2], by linarith [hl'.1]⟩ ⟨ht.1, by linarith [ht.2, hl.1]⟩ htl
    have h2 := hall' (1 - l')
    rw [show 1 - l' + l' = 1 by ring, cdf_beta_one hα hβ] at h2
    linarith [cdf_le_one (betaMeasure α β) (t + l)]

lemma windowMax_mem_Ioo (hα : 0 < α) (hβ : 0 < β) {l : ℝ} (hl : l ∈ Ioo 0 1) :
    windowMax α β l ∈ Ioo 0 1 := by
  have hsm := windowMax_strictMonoOn hα hβ
  have h0 := hsm ⟨le_rfl, zero_le_one⟩ ⟨hl.1.le, hl.2.le⟩ hl.1
  have h1 := hsm ⟨hl.1.le, hl.2.le⟩ ⟨zero_le_one, le_rfl⟩ hl.2
  rw [windowMax_zero hα hβ] at h0
  rw [windowMax_one hα hβ] at h1
  exact ⟨h0, h1⟩

/-- The shortest width at probability `M(l)` is `l`, so the shortest width inverts the window
maximum. -/
lemma shortestWidth_windowMax (hα : 0 < α) (hβ : 0 < β) {l : ℝ} (hl : l ∈ Ioo 0 1) :
    shortestWidth (betaMeasure α β) (windowMax α β l) = l := by
  have hpos := (windowMax_mem_Ioo hα hβ hl).1
  obtain ⟨t, -, h, -⟩ := windowMax_spec hα hβ hl.1.le hl.2.le
  have hwin : windowMax α β l ≤ (betaMeasure α β).real (Icc t (t + l)) := by
    rw [beta_window_eq hα hβ t hl.1.le, h]
  refine le_antisymm (shortestWidth_le_of_window _ hpos hwin) (le_csInf ⟨l, t, hwin⟩ ?_)
  rintro l' ⟨t', ht'⟩
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge l' 0 with hneg | hnn
  · rw [Icc_eq_empty (by linarith), measureReal_empty] at ht'
    linarith
  · obtain ⟨-, -, -, hall'⟩ := windowMax_spec hα hβ hnn (by linarith [hl.2])
    rw [beta_window_eq hα hβ t' hnn] at ht'
    have := windowMax_strictMonoOn hα hβ ⟨hnn, by linarith [hl.2]⟩ ⟨hl.1.le, hl.2.le⟩ hlt
    linarith [hall' t']

lemma exists_windowMax_eq (hα : 0 < α) (hβ : 0 < β) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ l ∈ Ioo (0 : ℝ) 1, windowMax α β l = p := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) (continuous_windowMax hα hβ).continuousOn
  rw [windowMax_zero hα hβ, windowMax_one hα hβ] at hivt
  obtain ⟨l, hl, hlp⟩ := hivt ⟨hp.1.le, hp.2.le⟩
  refine ⟨l, ⟨?_, ?_⟩, hlp⟩
  · rcases hl.1.lt_or_eq with h | h
    · exact h
    · rw [← h, windowMax_zero hα hβ] at hlp; linarith [hp.1]
  · rcases hl.2.lt_or_eq with h | h
    · exact h
    · rw [h, windowMax_one hα hβ] at hlp; linarith [hp.2]

/-- For `p ∈ (0, 1)` some window of length `shortestWidth (Beta(α, β)) p` carries probability
`p`, so the infimum defining the shortest width is attained. -/
lemma exists_shortest_window (hα : 0 < α) (hβ : 0 < β) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ t, p ≤ (betaMeasure α β).real (Icc t (t + shortestWidth (betaMeasure α β) p)) := by
  obtain ⟨l, hl, rfl⟩ := exists_windowMax_eq hα hβ hp
  obtain ⟨t, -, h, -⟩ := windowMax_spec hα hβ hl.1.le hl.2.le
  refine ⟨t, ?_⟩
  rw [shortestWidth_windowMax hα hβ hl, beta_window_eq hα hβ t hl.1.le, h]

/-- For `p ∈ (0, 1)` the shortest width is at most `w` exactly when some window `[t, t + w]`
carries probability at least `p`. -/
theorem shortestWidth_le_iff (hα : 0 < α) (hβ : 0 < β) {p : ℝ} (hp : p ∈ Ioo 0 1) (w : ℝ) :
    shortestWidth (betaMeasure α β) p ≤ w
      ↔ ∃ t, p ≤ (betaMeasure α β).real (Icc t (t + w)) := by
  have := isProbabilityMeasureBeta hα hβ
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := exists_shortest_window hα hβ hp
    exact ⟨t, ht.trans (measureReal_mono (Icc_subset_Icc_right (by linarith)))⟩
  · rintro ⟨t, ht⟩
    exact shortestWidth_le_of_window _ hp.1 ht

/-- The shortest width of `Beta(α, β)` is monotone and continuous in the posterior probability
on `(0, 1)`.
Paper Appendix A, the regularity of shortest widths before Eq. (18). -/
theorem shortestFamily_regular (hα : 0 < α) (hβ : 0 < β) :
    MonotoneOn (shortestWidth (betaMeasure α β)) (Ioo 0 1) ∧
      ContinuousOn (shortestWidth (betaMeasure α β)) (Ioo 0 1) := by
  have hmono : MonotoneOn (shortestWidth (betaMeasure α β)) (Ioo 0 1) := by
    intro p hp p' hp' hpp
    obtain ⟨l, hl, rfl⟩ := exists_windowMax_eq hα hβ hp
    obtain ⟨l', hl', rfl⟩ := exists_windowMax_eq hα hβ hp'
    rw [shortestWidth_windowMax hα hβ hl, shortestWidth_windowMax hα hβ hl']
    exact ((windowMax_strictMonoOn hα hβ).le_iff_le ⟨hl.1.le, hl.2.le⟩
      ⟨hl'.1.le, hl'.2.le⟩).1 hpp
  refine ⟨hmono, fun p hp => (continuousAt_of_monotoneOn_of_image_mem_nhds hmono
    (isOpen_Ioo.mem_nhds hp) ?_).continuousWithinAt⟩
  obtain ⟨l, hl, rfl⟩ := exists_windowMax_eq hα hβ hp
  rw [shortestWidth_windowMax hα hβ hl]
  refine mem_of_superset (isOpen_Ioo.mem_nhds hl) (fun l' hl' => ?_)
  exact ⟨_, windowMax_mem_Ioo hα hβ hl', shortestWidth_windowMax hα hβ hl'⟩

end ShortestRegularity

/-! ## Beta-binomial criteria -/

section BetaBinomial

variable {a b : ℝ}

lemma predictive_nonneg' (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∀ y ∈ Finset.range (n + 1), 0 ≤ predictive a b n y :=
  fun y _ => predictive_nonneg ha hb n y

lemma predictive_pos' (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∀ y ∈ Finset.range (n + 1), 0 < predictive a b n y :=
  fun _ hy => predictive_pos ha hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))

lemma assurance_eq_probLE (a b u w : ℝ) (n : ℕ) :
    assurance a b u w n = probLE (Finset.range (n + 1)) (predictive a b n) (W a b u n) w := rfl

lemma assurance_bddBelow (ha : 0 < a) (hb : 0 < b) (u w : ℝ) (N : Set ℕ) :
    BddBelow (assurance a b u w '' N) :=
  ⟨0, by rintro _ ⟨m, _, rfl⟩; exact assuranceOf_nonneg ha hb _ w m⟩

/-- Paper Table 1, MLC row. -/
theorem mlc_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w : ℝ) (n : ℕ) :
    lowerQuantile (Finset.range (n + 1)) (predictive a b n) (W a b u n) (1 / 2) ≤ w
      ↔ 1 / 2 ≤ assurance a b u w n :=
  lowerQuantile_le_iff (predictive_nonneg' ha hb n) (sum_predictive ha hb n) (by norm_num)
    (by norm_num)

#print axioms mlc_betaBinomial

/-- Paper Table 1, WOC row. -/
theorem woc_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w : ℝ) (n : ℕ) :
    (∀ y ≤ n, W a b u n y ≤ w) ↔ assurance a b u w n = 1 := by
  rw [assurance_eq_probLE, ← woc_iff (predictive_pos' ha hb n) (sum_predictive ha hb n)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Paper Table 1, MCC row. -/
theorem mcc_betaBinomial (ha : 0 < a) (hb : 0 < b) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (w : ℝ) (n : ℕ) :
    1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (etCoverage a b w n) (1 / 2)
      ↔ 1 / 2 ≤ assurance a b (τ / 2) w n := by
  have h := mcc_iff (predictive_nonneg' ha hb n) (sum_predictive ha hb n)
    (Wp := fun y : ℕ => etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) (w := w) (p := 1 - τ)
    (fun y hy => by
      obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
      exact etFamily_regular hα hβ)
    ⟨by linarith, by linarith⟩
  rw [show etCoverage a b w n = fun y : ℕ => coverage (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) w
    from rfl, h]
  have : (fun y : ℕ => etFamily (a + y) (b + ((n - y : ℕ) : ℝ)) (1 - τ)) = W a b (τ / 2) n := by
    ext y
    simp only [etFamily, W]
    congr 1
    ring
  rw [this, assurance_eq_probLE]

/-- Paper Table 1, MWOC probability-form row. -/
theorem probMWOC_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w γ : ℝ) (n : ℕ) :
    ProbMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ
      ↔ 1 - γ ≤ assurance a b u w n :=
  probMWOC_iff (predictive_nonneg' ha hb n) _ w γ

/-- Paper Table 1, MWOC region-form row. -/
theorem regionMWOC_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w γ : ℝ) (n : ℕ)
    (R : Finset ℕ) (h : RegionMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ R) :
    1 - γ ≤ assurance a b u w n :=
  regionMWOC_le (predictive_nonneg' ha hb n) h

lemma assuranceSh_eq_probLE (a b u w : ℝ) (n : ℕ) :
    assuranceSh a b u w n = probLE (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) w :=
  rfl

/-- Paper Table 1, MLC row, with shortest intervals. -/
theorem mlc_shortest_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w : ℝ) (n : ℕ) :
    lowerQuantile (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) (1 / 2) ≤ w
      ↔ 1 / 2 ≤ assuranceSh a b u w n :=
  lowerQuantile_le_iff (predictive_nonneg' ha hb n) (sum_predictive ha hb n) (by norm_num)
    (by norm_num)

/-- Paper Table 1, WOC row, with shortest intervals. -/
theorem woc_shortest_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w : ℝ) (n : ℕ) :
    (∀ y ≤ n, Wsh a b u n y ≤ w) ↔ assuranceSh a b u w n = 1 := by
  rw [assuranceSh_eq_probLE, ← woc_iff (predictive_pos' ha hb n) (sum_predictive ha hb n)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Paper Table 1, MCC row, with shortest intervals. -/
theorem mcc_shortest_betaBinomial (ha : 0 < a) (hb : 0 < b) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (w : ℝ) (n : ℕ) :
    1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (shCoverage a b w n) (1 / 2)
      ↔ 1 / 2 ≤ assuranceSh a b (τ / 2) w n := by
  have h := mcc_iff (predictive_nonneg' ha hb n) (sum_predictive ha hb n)
    (Wp := fun y : ℕ => shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))))
    (w := w) (p := 1 - τ)
    (fun y hy => by
      obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
      exact shortestFamily_regular hα hβ)
    ⟨by linarith, by linarith⟩
  rw [show shCoverage a b w n = fun y : ℕ =>
    coverage (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))) w from rfl, h]
  have : (fun y : ℕ => shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))) (1 - τ))
      = Wsh a b (τ / 2) n := by
    ext y
    simp only [Wsh]
    congr 1
    ring
  rw [this, assuranceSh_eq_probLE]

/-- Paper Table 1, MWOC probability-form row, with shortest intervals. -/
theorem probMWOC_shortest_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w γ : ℝ) (n : ℕ) :
    ProbMWOC (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) w γ
      ↔ 1 - γ ≤ assuranceSh a b u w n :=
  probMWOC_iff (predictive_nonneg' ha hb n) _ w γ

/-- Paper Table 1, MWOC region-form row, with shortest intervals. -/
theorem regionMWOC_shortest_betaBinomial (ha : 0 < a) (hb : 0 < b) (u w γ : ℝ) (n : ℕ)
    (R : Finset ℕ)
    (h : RegionMWOC (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) w γ R) :
    1 - γ ≤ assuranceSh a b u w n :=
  regionMWOC_le (predictive_nonneg' ha hb n) h

/-- The beta-binomial model meets every model hypothesis of the general criteria results.
Paper Appendix A. -/
theorem betaBinomial_assumptions (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∀ y ∈ Finset.range (n + 1), 0 < predictive a b n y) ∧
    ∑ y ∈ Finset.range (n + 1), predictive a b n y = 1 ∧
    (∀ y ∈ Finset.range (n + 1),
      MonotoneOn (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) (Ioo 0 1) ∧
        ContinuousOn (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) (Ioo 0 1)) ∧
    (∀ y ∈ Finset.range (n + 1),
      MonotoneOn (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))) (Ioo 0 1) ∧
        ContinuousOn (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))) (Ioo 0 1)) :=
  ⟨predictive_pos' ha hb n, sum_predictive ha hb n,
    fun _ hy => by
      obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
      exact etFamily_regular hα hβ,
    fun _ hy => by
      obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
      exact shortestFamily_regular hα hβ⟩

/-- A criterion equivalent to `A(n) ≥ q` at every admissible `n` selects `n^fc` and `n^sus`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem selections_of_iff {N : Set ℕ} {A : ℕ → ℝ} (hA : BddBelow (A '' N)) {P : ℕ → Prop}
    {q : ℝ} (h : ∀ n ∈ N, P n ↔ q ≤ A n) :
    firstAdmissible N P = nFC N A q ∧ sustainedAdmissible N P = nSus N A q := by
  refine ⟨firstAdmissible_congr h, ?_⟩
  rw [nSus_eq_firstAdmissible hA, sustainedAdmissible]
  exact firstAdmissible_congr (fun n _ => ⟨fun hP m hm hnm => (h m hm).1 (hP m hm hnm),
    fun hq m hm hnm => (h m hm).2 (hq m hm hnm)⟩)

/-- A criterion that implies `A(n) ≥ q` selects no earlier than `n^fc` and `n^sus`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem selections_of_imp {N : Set ℕ} {A : ℕ → ℝ} (hA : BddBelow (A '' N)) {P : ℕ → Prop}
    {q : ℝ} (h : ∀ n ∈ N, P n → q ≤ A n) :
    nFC N A q ≤ firstAdmissible N P ∧ nSus N A q ≤ sustainedAdmissible N P := by
  refine ⟨firstAdmissible_mono h, ?_⟩
  rw [nSus_eq_firstAdmissible hA, sustainedAdmissible]
  exact firstAdmissible_mono (fun n _ hP m hm hnm => h m hm (hP m hm hnm))

end BetaBinomial

end AssuranceBound
