import AssuranceBound.Transition
import AssuranceBound.MarchalArbel

/-!
# Sustained assurance and finite selection

Results for Sections 2 and 5 and Appendix B of the paper. The abstract results hold for any function
`A : ℕ → ℝ` and admissible set `N ⊆ ℕ`. The beta-binomial results combine them with the stopping
point of Proposition 1 from `AssuranceBound.Proofs`.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace AssuranceBound

/-! ## Selections in `ℕ∞` -/

section First

variable {N : Set ℕ} {P Q : ℕ → Prop}

lemma firstAdmissible_le {n : ℕ} (hn : n ∈ N) (hP : P n) : firstAdmissible N P ≤ n :=
  sInf_le ⟨n, ⟨hn, hP⟩, rfl⟩

lemma le_firstAdmissible_iff {k : ℕ∞} : k ≤ firstAdmissible N P ↔ ∀ n ∈ N, P n → k ≤ n := by
  simp only [firstAdmissible, le_sInf_iff, mem_image, mem_ofPred_eq]
  constructor
  · intro h n hn hP
    exact h _ ⟨n, ⟨hn, hP⟩, rfl⟩
  · rintro h _ ⟨n, ⟨hn, hP⟩, rfl⟩
    exact h n hn hP

lemma firstAdmissible_mono (h : ∀ n ∈ N, P n → Q n) :
    firstAdmissible N Q ≤ firstAdmissible N P :=
  le_firstAdmissible_iff.2 (fun n hn hP => firstAdmissible_le hn (h n hn hP))

lemma firstAdmissible_congr (h : ∀ n ∈ N, P n ↔ Q n) :
    firstAdmissible N P = firstAdmissible N Q :=
  le_antisymm (firstAdmissible_mono (fun n hn hq => (h n hn).2 hq))
    (firstAdmissible_mono (fun n hn hp => (h n hn).1 hp))

/-- The selection is attained when it is finite. -/
lemma firstAdmissible_spec {k : ℕ} (hk : firstAdmissible N P = k) : k ∈ N ∧ P k := by
  have hne : ((fun n : ℕ => (n : ℕ∞)) '' {n | n ∈ N ∧ P n}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [firstAdmissible, h] at hk
  obtain ⟨n, hn, hnk⟩ := csInf_mem hne
  rw [show sInf _ = firstAdmissible N P from rfl, hk] at hnk
  rw [← Nat.cast_inj.1 hnk]
  exact hn

end First

/-! ## Sustained assurance -/

section Sustained

variable {N : Set ℕ} {A : ℕ → ℝ}

lemma tail_nonempty {n : ℕ} (hn : n ∈ N) : (A '' {m | m ∈ N ∧ n ≤ m}).Nonempty :=
  ⟨A n, n, ⟨hn, le_rfl⟩, rfl⟩

lemma tail_bddBelow (hA : BddBelow (A '' N)) (n : ℕ) : BddBelow (A '' {m | m ∈ N ∧ n ≤ m}) :=
  hA.mono (image_mono fun _ hm => hm.1)

/-- `A^sus ≤ A` on `N`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem susAssurance_le (hA : BddBelow (A '' N)) {n : ℕ} (hn : n ∈ N) :
    susAssurance N A n ≤ A n :=
  csInf_le (tail_bddBelow hA n) ⟨n, ⟨hn, le_rfl⟩, rfl⟩

/-- `A^sus` is nondecreasing on `N`, since its tail sets shrink.
Paper Appendix B, after the proof of Proposition 1. -/
theorem susAssurance_monotoneOn (hA : BddBelow (A '' N)) : MonotoneOn (susAssurance N A) N := by
  intro n _ n' hn' hnn'
  exact csInf_le_csInf (tail_bddBelow hA n) (tail_nonempty hn')
    (image_mono fun _ hm => ⟨hm.1, hnn'.trans hm.2⟩)

/-- Every nondecreasing `g ≤ A` on `N` lies below `A^sus`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem le_susAssurance {g : ℕ → ℝ} (hg : MonotoneOn g N) (hgA : ∀ n ∈ N, g n ≤ A n) {n : ℕ}
    (hn : n ∈ N) : g n ≤ susAssurance N A n :=
  le_csInf (tail_nonempty hn) (by
    rintro _ ⟨m, ⟨hm, hnm⟩, rfl⟩
    exact (hg hn hm hnm).trans (hgA m hm))

/-- `A^sus(n) ≥ q` exactly when `A(m) ≥ q` at every admissible `m ≥ n`.
Paper Section 2, the sentence after Eq. (6). -/
theorem le_susAssurance_iff (hA : BddBelow (A '' N)) {n : ℕ} (hn : n ∈ N) (q : ℝ) :
    q ≤ susAssurance N A n ↔ ∀ m ∈ N, n ≤ m → q ≤ A m := by
  rw [susAssurance, le_csInf_iff (tail_bddBelow hA n) (tail_nonempty hn)]
  constructor
  · intro h m hm hnm
    exact h _ ⟨m, ⟨hm, hnm⟩, rfl⟩
  · rintro h _ ⟨m, ⟨hm, hnm⟩, rfl⟩
    exact h m hm hnm

/-- `n^sus` is the first admissible size from which every admissible size meets `q`.
Paper Eq. (6). -/
theorem nSus_eq_firstAdmissible (hA : BddBelow (A '' N)) (q : ℝ) :
    nSus N A q = firstAdmissible N (fun n => ∀ m ∈ N, n ≤ m → q ≤ A m) :=
  firstAdmissible_congr (fun _ hn => le_susAssurance_iff hA hn q)

/-- `n^fc ≤ n^sus`.
Paper Eqs. (5) and (6). -/
theorem nFC_le_nSus (hA : BddBelow (A '' N)) (q : ℝ) : nFC N A q ≤ nSus N A q :=
  firstAdmissible_mono (fun _ hn h => h.trans (susAssurance_le hA hn))

/-- `A^sus = A` on `N` when `A` is nondecreasing.
Paper Appendix B, after the proof of Proposition 1. -/
theorem susAssurance_eq_of_monotoneOn (hA : BddBelow (A '' N)) (hmono : MonotoneOn A N)
    {n : ℕ} (hn : n ∈ N) : susAssurance N A n = A n :=
  le_antisymm (susAssurance_le hA hn) (le_susAssurance hmono (fun _ _ => le_rfl) hn)

/-- The two rules agree for every `q ∈ (0, 1)` exactly when `A` is nondecreasing on `N`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem nFC_eq_nSus_iff (h01 : ∀ n, 0 ≤ A n ∧ A n ≤ 1) :
    (∀ q : ℝ, 0 < q → q < 1 → nFC N A q = nSus N A q) ↔ MonotoneOn A N := by
  have hA : BddBelow (A '' N) := ⟨0, by rintro _ ⟨m, _, rfl⟩; exact (h01 m).1⟩
  constructor
  · intro h n hn m hm hnm
    by_contra hlt
    push Not at hlt
    set q := (A n + A m) / 2
    have hq0 : 0 < q := by have := (h01 m).1; simp only [q]; linarith
    have hq1 : q < 1 := by have := (h01 n).2; simp only [q]; linarith
    have hfc : nFC N A q ≤ n := firstAdmissible_le hn (by simp only [q]; linarith)
    have hsus : ((m + 1 : ℕ) : ℕ∞) ≤ nSus N A q := by
      refine le_firstAdmissible_iff.2 (fun k hk hqk => ?_)
      by_contra hkm
      push Not at hkm
      have hkm' : k ≤ m := by exact_mod_cast Order.lt_add_one_iff.1 (by exact_mod_cast hkm)
      have := (le_susAssurance_iff hA hk q).1 hqk m hm hkm'
      simp only [q] at this
      linarith
    have := h q hq0 hq1
    rw [this] at hfc
    have h' : ((m + 1 : ℕ) : ℕ∞) ≤ n := hsus.trans hfc
    have : m + 1 ≤ n := by exact_mod_cast h'
    omega
  · intro hmono q _ _
    exact firstAdmissible_congr (fun n hn => by rw [susAssurance_eq_of_monotoneOn hA hmono hn])

/-- A pointwise larger assurance curve has a larger sustained assurance.
Paper Appendix B, after the proof of Proposition 1. -/
theorem susAssurance_mono_curve {B : ℕ → ℝ} (hA : BddBelow (A '' N)) (hAB : ∀ n, A n ≤ B n)
    {n : ℕ} (hn : n ∈ N) : susAssurance N A n ≤ susAssurance N B n :=
  le_csInf (tail_nonempty hn) (by
    rintro _ ⟨m, hm, rfl⟩
    exact (csInf_le (tail_bddBelow hA n) ⟨m, hm, rfl⟩).trans (hAB m))

/-- A pointwise larger curve gives selections that are no later.
Paper Appendix B, after the proof of Proposition 1. -/
theorem selections_mono_curve {B : ℕ → ℝ} (hA : BddBelow (A '' N)) (hAB : ∀ n, A n ≤ B n)
    (q : ℝ) : nFC N B q ≤ nFC N A q ∧ nSus N B q ≤ nSus N A q :=
  ⟨firstAdmissible_mono (fun _ _ h => h.trans (hAB _)),
    firstAdmissible_mono (fun _ hn h => h.trans (susAssurance_mono_curve hA hAB hn))⟩

end Sustained

/-! ## The finite suffix and the backward scan -/

section Finite

variable {A : ℕ → ℝ} {nc : ℕ}

/-- Paper Eq. (12). -/
theorem susAssurance_finite (_hA1 : ∀ n, A n ≤ 1) (hcert : ∀ n, nc ≤ n → A n = 1) :
    (∀ n, n ≤ nc → susAssurance univ A n = sInf (A '' Icc n nc)) ∧
      ∀ n, nc ≤ n → susAssurance univ A n = 1 := by
  constructor
  · intro n hn
    unfold susAssurance
    congr 1
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨m, hnm, rfl⟩
      by_cases hm : m ≤ nc
      · exact ⟨m, ⟨hnm, hm⟩, rfl⟩
      · exact ⟨nc, ⟨hn, le_rfl⟩, by rw [hcert nc le_rfl, hcert m (by omega)]⟩
    · rintro ⟨m, ⟨hnm, _⟩, rfl⟩
      exact ⟨m, hnm, rfl⟩
  · intro n hn
    unfold susAssurance
    have : A '' {m | m ∈ univ ∧ n ≤ m} = {1} := by
      ext v
      simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, mem_singleton_iff]
      constructor
      · rintro ⟨m, hnm, rfl⟩
        exact hcert m (hn.trans hnm)
      · rintro rfl
        exact ⟨n, le_rfl, hcert n hn⟩
    rw [this, csInf_singleton]

lemma suffixMin_length (l : List ℝ) : (suffixMin l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [suffixMin, ih]

lemma backwardScan_length (l : List ℝ) : (backwardScan l).length = l.length + 1 := by
  simp [backwardScan, suffixMin_length]

/-- Scanning an empty list returns only the appended `1`.
Paper Section 5, step 2. -/
lemma backwardScan_nil : backwardScan [] = [1] := by
  simp [backwardScan, suffixMin]

/-- One step of the scan. The new entry is the minimum of `x` and the first entry of the scan
of `xs`.
Paper Section 5, step 3. -/
lemma backwardScan_cons (x : ℝ) (xs : List ℝ) :
    backwardScan (x :: xs) = min x ((backwardScan xs).headD 1) :: backwardScan xs := by
  have hne : suffixMin (xs ++ [1]) ≠ [] := by
    intro h; have := suffixMin_length (xs ++ [1]); rw [h] at this; simp at this
  obtain ⟨s, ss, hss⟩ := List.exists_cons_of_ne_nil hne
  simp only [backwardScan, List.cons_append, suffixMin, hss, List.headD_cons]

/-- Entry `i` of the scan is the minimum of `l[i], l[i+1], …` and the appended `1`.
Paper Section 5, step 3. -/
lemma backwardScan_getD (l : List ℝ) (i : ℕ) (hi : i ≤ l.length) :
    (backwardScan l).getD i 0 = (l.drop i).foldr min 1 := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [backwardScan_nil]
  | cons x xs ih =>
    cases i with
    | zero =>
      have h0 := ih 0 (Nat.zero_le _)
      have hne : backwardScan xs ≠ [] := by
        intro h; have := backwardScan_length xs; rw [h] at this; simp at this
      obtain ⟨s, ss, hss⟩ := List.exists_cons_of_ne_nil hne
      rw [hss] at h0
      simp only [backwardScan_cons, hss, List.headD_cons, List.getD_cons_zero, List.drop_zero,
        List.foldr_cons] at h0 ⊢
      rw [h0]
    | succ k =>
      simp only [backwardScan_cons, List.getD_cons_succ, List.drop_succ_cons]
      exact ih k (by simpa using hi)

lemma foldr_min_range (A : ℕ → ℝ) (nc i : ℕ) (hi : i ≤ nc) (h1 : A nc = 1) :
    (((List.range nc).map A).drop i).foldr min 1 = sInf (A '' Icc i nc) := by
  induction h : nc - i generalizing i with
  | zero =>
    obtain rfl : i = nc := by omega
    have hd : ((List.range i).map A).drop i = [] := by
      apply List.drop_eq_nil_of_le; simp
    rw [hd, Icc_self, image_singleton, csInf_singleton, h1]
    rfl
  | succ k ih =>
    have hi' : i < nc := by omega
    have hlen : i < ((List.range nc).map A).length := by simpa using hi'
    rw [List.drop_eq_getElem_cons hlen, List.foldr_cons, ih (i + 1) (by omega) (by omega)]
    have hIcc : Icc i nc = insert i (Icc (i + 1) nc) := by
      ext m; simp only [mem_Icc, mem_insert_iff]; omega
    rw [hIcc, image_insert_eq, csInf_insert ((finite_Icc _ _).image A).bddBelow
      ((nonempty_Icc.2 (by omega)).image A)]
    simp

/-- The scan computes `A^sus(k)` for every `k ≤ n_cert`.
Paper Section 5, step 3. -/
theorem backwardScan_eq_susAssurance (hA1 : ∀ n, A n ≤ 1) (hcert : ∀ n, nc ≤ n → A n = 1)
    {k : ℕ} (hk : k ≤ nc) :
    (backwardScan ((List.range nc).map A)).getD k 0 = susAssurance univ A k := by
  rw [backwardScan_getD _ _ (by simpa using hk), foldr_min_range A nc k hk (hcert nc le_rfl),
    (susAssurance_finite hA1 hcert).1 k hk]

/-- The selected index has `A^sus ≥ q`, every earlier index has `A^sus < q`, and the index is
`n^sus`.
Paper Section 5, the selection in step 3. -/
theorem scanSelect_spec (hA1 : ∀ n, A n ≤ 1) (hcert : ∀ n, nc ≤ n → A n = 1) {q : ℝ}
    (hq : q ≤ 1) :
    (scanSelect ((List.range nc).map A) q : ℕ∞) = nSus univ A q ∧
      q ≤ susAssurance univ A (scanSelect ((List.range nc).map A) q) ∧
      ∀ k < scanSelect ((List.range nc).map A) q, susAssurance univ A k < q := by
  set l := (List.range nc).map A
  set i := scanSelect l q
  have hlen : (backwardScan l).length = nc + 1 := by simp [l, backwardScan_length]
  have hlast : (backwardScan l).getD nc 0 = 1 := by
    rw [backwardScan_eq_susAssurance hA1 hcert le_rfl, (susAssurance_finite hA1 hcert).2 nc le_rfl]
  have hex : ∃ x ∈ backwardScan l, decide (q ≤ x) = true := by
    refine ⟨1, ?_, by simpa using hq⟩
    rw [← hlast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    exact List.getElem_mem _
  have hilt : i < (backwardScan l).length := List.findIdx_lt_length_of_exists hex
  have hi : i ≤ nc := by omega
  have hqi : q ≤ susAssurance univ A i := by
    have h := List.findIdx_getElem (w := hilt)
    rw [← backwardScan_eq_susAssurance hA1 hcert hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hilt, Option.getD_some]
    exact of_decide_eq_true h
  have hbefore : ∀ k < i, susAssurance univ A k < q := by
    intro k hk
    have h := List.not_of_lt_findIdx hk
    rw [← backwardScan_eq_susAssurance hA1 hcert (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hk.trans hilt), Option.getD_some]
    exact not_le.1 (of_decide_eq_false h)
  refine ⟨le_antisymm (le_firstAdmissible_iff.2 (fun n _ hn => ?_))
    (firstAdmissible_le (mem_univ _) hqi), hqi, hbefore⟩
  by_contra h
  push Not at h
  exact absurd hn (not_le.2 (hbefore n (by exact_mod_cast h)))

end Finite

/-! ## Shortest intervals -/

/-- The quantile attains its level: `v ≤ F(Q_v)` for `0 < v < 1`. -/
lemma le_cdf_quantile (μ : Measure ℝ) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    v ≤ cdf μ (quantile μ v) := by
  have hne := nonempty_quantileSet μ hv1
  have hbdd := bddBelow_quantileSet μ hv0
  have hright : ∀ x, quantile μ v < x → v ≤ cdf μ x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact hy.trans ((cdf μ).mono hyx.le)
  have ht : Tendsto (cdf μ) (𝓝[>] quantile μ v) (𝓝 (cdf μ (quantile μ v))) :=
    ((cdf μ).right_continuous _).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall (fun x hx => hright x hx))

lemma cdf_lt_of_lt_quantile (μ : Measure ℝ) {v x : ℝ} (hv0 : 0 < v) (hx : x < quantile μ v) :
    cdf μ x < v := by
  by_contra h
  exact absurd (quantile_le hv0 (not_lt.1 h)) (not_le.2 hx)

lemma shortestWidth_le_of_window (μ : Measure ℝ) {p l t : ℝ} (hp : 0 < p)
    (h : p ≤ μ.real (Icc t (t + l))) : shortestWidth μ p ≤ l := by
  refine csInf_le ⟨0, fun l' hl' => ?_⟩ ⟨t, h⟩
  obtain ⟨t', ht'⟩ := hl'
  by_contra hneg
  push Not at hneg
  rw [Icc_eq_empty (by linarith), measureReal_empty] at ht'
  linarith

/-- The shortest interval carrying `1 - 2u` is no wider than the equal-tailed interval.
Paper Section 5, the sentence before Eq. (13). -/
theorem shortestWidth_le_quantile_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    shortestWidth μ (1 - 2 * u) ≤ quantile μ (1 - u) - quantile μ u := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set qhi := quantile μ (1 - u)
  set qlo := quantile μ u
  have hhi : 1 - u ≤ cdf μ qhi := le_cdf_quantile μ (by linarith) (by linarith)
  have hlo : cdf μ (qlo - ε) < u := cdf_lt_of_lt_quantile μ hu0 (by linarith)
  have hord : qlo - ε ≤ qhi := by
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    linarith
  refine shortestWidth_le_of_window μ (t := qlo - ε) (by linarith) ?_
  rw [show qlo - ε + (qhi - qlo + ε) = qhi by ring]
  have hIoc : μ.real (Ioc (qlo - ε) qhi) = cdf μ qhi - cdf μ (qlo - ε) := by
    have h := (cdf μ).measure_Ioc (qlo - ε) qhi
    rw [measure_cdf] at h
    rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith [(cdf μ).mono hord])]
  have hsub : μ.real (Ioc (qlo - ε) qhi) ≤ μ.real (Icc (qlo - ε) qhi) :=
    measureReal_mono Ioc_subset_Icc_self
  linarith

lemma isProbabilityMeasure_posterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n y : ℕ}
    (hy : y ≤ n) : IsProbabilityMeasure (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))) := by
  obtain ⟨hα, hβ, -⟩ := posterior_shapes ha hb hy
  exact isProbabilityMeasureBeta hα hβ

/-- `W^sh(y, n) ≤ W(y, n)`.
Paper Eq. (13), first inequality. -/
theorem Wsh_le_W {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu0 : 0 < u) (hu1 : u < 1 / 2)
    {n y : ℕ} (hy : y ≤ n) : Wsh a b u n y ≤ W a b u n y := by
  have := isProbabilityMeasure_posterior ha hb hy
  unfold Wsh
  rw [show 1 - u - u = 1 - 2 * u by ring]
  exact shortestWidth_le_quantile_sub _ hu0 hu1

/-- `A(n) ≤ A^sh(n)`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem assurance_le_assuranceSh {a b u w : ℝ} (ha : 0 < a) (hb : 0 < b) (hu0 : 0 < u)
    (hu1 : u < 1 / 2) (n : ℕ) : assurance a b u w n ≤ assuranceSh a b u w n := by
  unfold assurance assuranceSh
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => predictive_nonneg ha hb n y)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
  exact ⟨hy.1, (Wsh_le_W ha hb hu0 hu1 (Nat.lt_succ_iff.1 hy.1)).trans hy.2⟩

lemma assuranceSh_le_one {a b u w : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    assuranceSh a b u w n ≤ 1 :=
  assuranceOf_le_one ha hb _ w n

lemma assurance_le_one' {a b u w : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    assurance a b u w n ≤ 1 :=
  assuranceOf_le_one ha hb _ w n

/-- Every count passes the shortest-interval target from `n_cert` on, and `A^sh(n) = 1`.
Paper Section 5, the sentence after Eq. (13). -/
theorem shortest_all_pass {a b τ w : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hw : 0 < w) {n : ℕ} (hn : nCert (K (τ / 2)) a b w ≤ n) :
    (∀ y, y ≤ n → Wsh a b (τ / 2) n y ≤ w) ∧ assuranceSh a b (τ / 2) w n = 1 := by
  have hall : ∀ y, y ≤ n → Wsh a b (τ / 2) n y ≤ w := fun y hy =>
    (Wsh_le_W ha hb (by linarith) (by linarith) hy).trans
      (all_pass marchalArbel ha hb hτ0 hτ1 hw hn y hy)
  refine ⟨hall, ?_⟩
  unfold assuranceSh
  rw [Finset.filter_true_of_mem (fun y hy => hall y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)))]
  exact sum_predictive ha hb n

/-! ## Beta-binomial selections -/

section BetaBinomial

variable {a b τ w : ℝ}

lemma assurance_cert (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w) :
    ∀ n, nCert (K (τ / 2)) a b w ≤ n → assurance a b (τ / 2) w n = 1 :=
  fun _ hn => assurance_eq_one marchalArbel ha hb hτ0 hτ1 hw hn

lemma assuranceSh_cert (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w) :
    ∀ n, nCert (K (τ / 2)) a b w ≤ n → assuranceSh a b (τ / 2) w n = 1 :=
  fun _ hn => (shortest_all_pass ha hb hτ0 hτ1 hw hn).2

/-- Paper Eq. (12) with `n_c = n_cert`. -/
theorem betaBinomial_sustained (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hw : 0 < w) :
    (∀ n, n ≤ nCert (K (τ / 2)) a b w →
        susAssurance univ (assurance a b (τ / 2) w) n
          = sInf (assurance a b (τ / 2) w '' Icc n (nCert (K (τ / 2)) a b w))) ∧
      ∀ n, nCert (K (τ / 2)) a b w ≤ n → susAssurance univ (assurance a b (τ / 2) w) n = 1 :=
  susAssurance_finite (fun n => assurance_le_one' ha hb n) (assurance_cert ha hb hτ0 hτ1 hw)

/-- Paper Section 5, the three steps after Eq. (12). -/
theorem betaBinomial_scan (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w)
    {q : ℝ} (hq : q ≤ 1) :
    (scanSelect ((List.range (nCert (K (τ / 2)) a b w)).map (assurance a b (τ / 2) w)) q : ℕ∞)
      = nSus univ (assurance a b (τ / 2) w) q :=
  (scanSelect_spec (fun n => assurance_le_one' ha hb n) (assurance_cert ha hb hτ0 hτ1 hw) hq).1

/-- The stopping point is conservative. For every `q ≤ 1`, `n^sus ≤ n_cert`.
Paper Section 5, the sentence after Proposition 1. -/
theorem nSus_le_nCert (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hw : 0 < w)
    {q : ℝ} (hq : q ≤ 1) :
    nSus univ (assurance a b (τ / 2) w) q ≤ nCert (K (τ / 2)) a b w := by
  unfold nSus
  refine firstAdmissible_le (mem_univ _) ?_
  show q ≤ susAssurance univ (assurance a b (τ / 2) w) (nCert (K (τ / 2)) a b w)
  rw [(betaBinomial_sustained ha hb hτ0 hτ1 hw).2 _ le_rfl]
  exact hq

/-- Paper Section 5, the sentence after Eq. (13). -/
theorem betaBinomial_sustained_sh (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hw : 0 < w) :
    (∀ n, n ≤ nCert (K (τ / 2)) a b w →
        susAssurance univ (assuranceSh a b (τ / 2) w) n
          = sInf (assuranceSh a b (τ / 2) w '' Icc n (nCert (K (τ / 2)) a b w))) ∧
      ∀ n, nCert (K (τ / 2)) a b w ≤ n → susAssurance univ (assuranceSh a b (τ / 2) w) n = 1 :=
  susAssurance_finite (fun n => assuranceSh_le_one ha hb n) (assuranceSh_cert ha hb hτ0 hτ1 hw)

/-- Paper Section 5, the sentence after Eq. (13). -/
theorem betaBinomial_scan_sh (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hw : 0 < w) {q : ℝ} (hq : q ≤ 1) :
    (scanSelect ((List.range (nCert (K (τ / 2)) a b w)).map (assuranceSh a b (τ / 2) w)) q
      : ℕ∞) = nSus univ (assuranceSh a b (τ / 2) w) q :=
  (scanSelect_spec (fun n => assuranceSh_le_one ha hb n) (assuranceSh_cert ha hb hτ0 hτ1 hw)
    hq).1

/-- Paper Appendix B, after the proof of Proposition 1. -/
theorem betaBinomial_selections_sh (ha : 0 < a) (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (N : Set ℕ) (q : ℝ) :
    nFC N (assuranceSh a b (τ / 2) w) q ≤ nFC N (assurance a b (τ / 2) w) q ∧
      nSus N (assuranceSh a b (τ / 2) w) q ≤ nSus N (assurance a b (τ / 2) w) q :=
  selections_mono_curve ⟨0, by rintro _ ⟨m, _, rfl⟩; exact assuranceOf_nonneg ha hb _ w m⟩
    (fun n => assurance_le_assuranceSh ha hb (by linarith) (by linarith) n) q

end BetaBinomial

end AssuranceBound
