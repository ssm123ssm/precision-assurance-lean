import AssuranceBound.Definitions
import AssuranceBound.MarchalArbel
import AssuranceBound.Criteria
import AssuranceBound.Geometry
import AssuranceBound.Selection
import AssuranceBound.Boundary
import AssuranceBound.Exact
import AssuranceBound.AlcIncrease
import AssuranceBound.PosteriorSup

/-!
# Theorems for the paper

These 97 proved statements are the public results to compare with the manuscript. They
appear in the order of the paper, each where the paper first states it, so results first
stated in an appendix come after the main text.
Their mathematical definitions are in `Definitions.lean`. Each statement includes its hypotheses.
The short proof terms refer to the detailed proof modules imported above.
`AxiomAudit.lean` checks the dependencies of every theorem in this file.
Each docstring ends with the paper reference, numbered as in the key in `Definitions.lean`.
-/

open MeasureTheory ProbabilityTheory

namespace AssuranceBound

/-! ## Section 2. Precision assurance for the beta binomial model

Paper Section 2. -/

/-- `assuranceOf` with the equal-tailed width is the paper's `A(n)`.
Paper Eq. (4). -/
theorem assurance_eq_assuranceOf_holds :
    ∀ (a b u w : ℝ) (n : ℕ), assurance a b u w n = assuranceOf a b (W a b u) w n :=
  fun a b u w n => assurance_eq_assuranceOf a b u w n

/-- `n^fc ≤ n^sus`, where either side may be `⊤`.
Paper Eqs. (5) and (6). -/
theorem nFC_le_nSus_holds :
    ∀ (N : Set ℕ) (A : ℕ → ℝ) (q : ℝ), BddBelow (A '' N) → nFC N A q ≤ nSus N A q :=
  fun _ _ q hA => nFC_le_nSus hA q

/-- `A^sus(n) ≥ q` exactly when `A(m) ≥ q` at every admissible `m ≥ n`.
Paper Section 2, the sentence after Eq. (6). -/
theorem susAssurance_ge_iff_holds :
    ∀ (N : Set ℕ) (A : ℕ → ℝ), BddBelow (A '' N) → ∀ n ∈ N, ∀ q : ℝ,
      (q ≤ susAssurance N A n ↔ ∀ m ∈ N, n ≤ m → q ≤ A m) :=
  fun _ _ hA _ hn q => le_susAssurance_iff hA hn q

/-! ## Section 3. Existing precision criteria

Paper Section 3 and Table 1. -/

/-! ### The two forms of MWOC -/

/-- Probability-form MWOC is `A(n) ≥ 1 - γ`.
Paper Section 3 and Appendix A, last paragraph. -/
theorem probMWOC_holds :
    ∀ {ι : Type} (s : Finset ι) (m W : ι → ℝ) (w γ : ℝ),
      (∀ y ∈ s, 0 ≤ m y) → (ProbMWOC s m W w γ ↔ 1 - γ ≤ probLE s m W w) :=
  fun _ _ W w γ hm => probMWOC_iff hm W w γ

/-- Region-form MWOC implies probability-form MWOC. A passing region of mass at least `1 - γ` is
itself a witness for the probability form, with no condition on the masses.
Paper Section 3, where the region form is stricter. -/
theorem regionMWOC_imp_probMWOC_holds :
    ∀ {ι : Type} (s : Finset ι) (m W : ι → ℝ) (w γ : ℝ) (R : Finset ι),
      RegionMWOC s m W w γ R → ProbMWOC s m W w γ :=
  fun _ _ _ _ _ R h => ⟨R, h⟩

/-- The converse fails. Five outcomes with predictive probabilities `0.35, 0.30, 0.20, 0.10,
0.05` and `γ = 0.12`. The most probable outcomes of total probability at least `0.88` are the
first four, and the region form fails because the fourth outcome fails, while the passing set has
probability `0.90 ≥ 0.88`.
Paper Section 3 and Appendix A, where the converse need not hold. -/
theorem regionMWOC_counterexample_holds :
    ∃ (m W : Fin 5 → ℝ) (w γ t : ℝ),
      (∀ y, 0 ≤ m y) ∧ ∑ y, m y = 1 ∧ 0 < γ ∧ γ < 1 ∧
      1 - γ ≤ ∑ y ∈ topRegion Finset.univ m t, m y ∧
      (∀ t', t < t' → ∑ y ∈ topRegion Finset.univ m t', m y < 1 - γ) ∧
      1 - γ ≤ probLE Finset.univ m W w ∧
      ¬ RegionMWOC Finset.univ m W w γ (topRegion Finset.univ m t) :=
  regionMWOC_counterexample

/-! ### Table 1 with equal-tailed intervals -/

/-- MLC is `A(n) ≥ 1/2`.
Paper Table 1, MLC row. -/
theorem mlcBetaBinomial_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (lowerQuantile (Finset.range (n + 1)) (predictive a b n) (W a b u n) (1 / 2) ≤ w
        ↔ 1 / 2 ≤ assurance a b u w n) :=
  fun _ _ u w ha hb n => mlc_betaBinomial ha hb u w n

/-- MCC with equal-tailed intervals is `A(n) ≥ 1/2`.
Paper Table 1, MCC row. -/
theorem mccBetaBinomial_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → ∀ n : ℕ,
      (1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (etCoverage a b w n) (1 / 2)
        ↔ 1 / 2 ≤ assurance a b (τ / 2) w n) :=
  fun _ _ _ w ha hb hτ0 hτ1 n => mcc_betaBinomial ha hb hτ0 hτ1 w n

/-- WOC is `A(n) = 1`.
Paper Table 1, WOC row. -/
theorem wocBetaBinomial_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      ((∀ y ≤ n, W a b u n y ≤ w) ↔ assurance a b u w n = 1) :=
  fun _ _ u w ha hb n => woc_betaBinomial ha hb u w n

/-- Probability-form MWOC is `A(n) ≥ 1 - γ`.
Paper Table 1, MWOC probability-form row. -/
theorem probMWOCBetaBinomial_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (ProbMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ
        ↔ 1 - γ ≤ assurance a b u w n) :=
  fun _ _ u w γ ha hb n => probMWOC_betaBinomial ha hb u w γ n

/-- Region-form MWOC implies `A(n) ≥ 1 - γ`.
Paper Table 1, MWOC region-form row. -/
theorem regionMWOCBetaBinomial_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ (n : ℕ) (R : Finset ℕ),
      RegionMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ R →
      1 - γ ≤ assurance a b u w n :=
  fun _ _ u w γ ha hb n R h => regionMWOC_betaBinomial ha hb u w γ n R h

/-! ### Table 1 with shortest intervals -/

/-- MLC with shortest intervals is `A^sh(n) ≥ 1/2`.
Paper Table 1, MLC row, with shortest intervals. -/
theorem mlcShortestBetaBinomial_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (lowerQuantile (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) (1 / 2) ≤ w
        ↔ 1 / 2 ≤ assuranceSh a b u w n) :=
  fun _ _ u w ha hb n => mlc_shortest_betaBinomial ha hb u w n

/-- MCC with shortest intervals is `A^sh(n) ≥ 1/2`.
Paper Table 1, MCC row, with shortest intervals. -/
theorem mccShortestBetaBinomial_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → ∀ n : ℕ,
      (1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (shCoverage a b w n) (1 / 2)
        ↔ 1 / 2 ≤ assuranceSh a b (τ / 2) w n) :=
  fun _ _ _ w ha hb hτ0 hτ1 n => mcc_shortest_betaBinomial ha hb hτ0 hτ1 w n

/-- WOC with shortest intervals is `A^sh(n) = 1`.
Paper Table 1, WOC row, with shortest intervals. -/
theorem wocShortestBetaBinomial_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      ((∀ y ≤ n, Wsh a b u n y ≤ w) ↔ assuranceSh a b u w n = 1) :=
  fun _ _ u w ha hb n => woc_shortest_betaBinomial ha hb u w n

/-- Probability-form MWOC with shortest intervals is `A^sh(n) ≥ 1 - γ`.
Paper Table 1, MWOC probability-form row, with shortest intervals. -/
theorem probMWOCShortestBetaBinomial_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (ProbMWOC (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) w γ
        ↔ 1 - γ ≤ assuranceSh a b u w n) :=
  fun _ _ u w γ ha hb n => probMWOC_shortest_betaBinomial ha hb u w γ n

/-- Region-form MWOC with shortest intervals implies `A^sh(n) ≥ 1 - γ`.
Paper Table 1, MWOC region-form row, with shortest intervals. -/
theorem regionMWOCShortestBetaBinomial_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ (n : ℕ) (R : Finset ℕ),
      RegionMWOC (Finset.range (n + 1)) (predictive a b n) (Wsh a b u n) w γ R →
      1 - γ ≤ assuranceSh a b u w n :=
  fun _ _ u w γ ha hb n R h => regionMWOC_shortest_betaBinomial ha hb u w γ n R h

/-! ### Selections for each criterion -/

/-- MLC selects `n^fc` and `n^sus` at level `1/2`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem mlcSelections_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ N : Set ℕ,
      firstAdmissible N
          (fun n => lowerQuantile (Finset.range (n + 1)) (predictive a b n) (W a b u n) (1 / 2) ≤ w)
        = nFC N (assurance a b u w) (1 / 2) ∧
      sustainedAdmissible N
          (fun n => lowerQuantile (Finset.range (n + 1)) (predictive a b n) (W a b u n) (1 / 2) ≤ w)
        = nSus N (assurance a b u w) (1 / 2) :=
  fun _ _ u w ha hb N =>
    selections_of_iff (assurance_bddBelow ha hb u w N) (fun n _ => mlc_betaBinomial ha hb u w n)

/-- MCC selects `n^fc` and `n^sus` at level `1/2`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem mccSelections_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → ∀ N : Set ℕ,
      firstAdmissible N (fun n =>
          1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (etCoverage a b w n) (1 / 2))
        = nFC N (assurance a b (τ / 2) w) (1 / 2) ∧
      sustainedAdmissible N (fun n =>
          1 - τ ≤ upperQuantile (Finset.range (n + 1)) (predictive a b n) (etCoverage a b w n) (1 / 2))
        = nSus N (assurance a b (τ / 2) w) (1 / 2) :=
  fun _ _ _ w ha hb hτ0 hτ1 N =>
    selections_of_iff (assurance_bddBelow ha hb _ w N)
      (fun n _ => mcc_betaBinomial ha hb hτ0 hτ1 w n)

/-- WOC selects `n^fc` and `n^sus` at level `1`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem wocSelections_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ N : Set ℕ,
      firstAdmissible N (fun n => ∀ y ≤ n, W a b u n y ≤ w) = nFC N (assurance a b u w) 1 ∧
      sustainedAdmissible N (fun n => ∀ y ≤ n, W a b u n y ≤ w) = nSus N (assurance a b u w) 1 :=
  fun _ _ u w ha hb N =>
    selections_of_iff (assurance_bddBelow ha hb u w N) (fun n _ =>
      (woc_betaBinomial ha hb u w n).trans
        ⟨fun h => h.ge, fun h => le_antisymm (assurance_le_one' ha hb n) h⟩)

/-- Probability-form MWOC selects `n^fc` and `n^sus` at level `1 - γ`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem probMWOCSelections_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ N : Set ℕ,
      firstAdmissible N
          (fun n => ProbMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ)
        = nFC N (assurance a b u w) (1 - γ) ∧
      sustainedAdmissible N
          (fun n => ProbMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ)
        = nSus N (assurance a b u w) (1 - γ) :=
  fun _ _ u w γ ha hb N =>
    selections_of_iff (assurance_bddBelow ha hb u w N)
      (fun n _ => probMWOC_betaBinomial ha hb u w γ n)

/-- Region-form MWOC, for any choice of regions `R n`, selects no earlier than `n^fc` and
`n^sus` at level `1 - γ`.
Paper Section 3, with the rules of Eqs. (5) and (6). -/
theorem regionMWOCSelections_holds :
    ∀ a b u w γ : ℝ, 0 < a → 0 < b → ∀ (N : Set ℕ) (R : ℕ → Finset ℕ),
      nFC N (assurance a b u w) (1 - γ)
          ≤ firstAdmissible N
              (fun n => RegionMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ (R n)) ∧
      nSus N (assurance a b u w) (1 - γ)
          ≤ sustainedAdmissible N
              (fun n => RegionMWOC (Finset.range (n + 1)) (predictive a b n) (W a b u n) w γ (R n)) :=
  fun _ _ u w γ ha hb N R =>
    selections_of_imp (assurance_bddBelow ha hb u w N)
      (fun n _ h => regionMWOC_betaBinomial ha hb u w γ n (R n) h)

/-! ## Section 4. Why precision assurance can fall -/

/-! ### Section 4.1. Posterior geometry and the passing set

Paper Section 4.1. -/

/-- The equal-tailed width is symmetric in the shapes. Reflection `θ ↦ 1 - θ` maps
`Beta(α, β)` to `Beta(β, α)`, so `Q_v(β, α) = 1 - Q_{1-v}(α, β)` and the two widths agree.
Paper Section 4.1, the reflection before Eq. (7). -/
theorem etWidthSymm_holds :
    ∀ α β u : ℝ, 0 < α → 0 < β → 0 < u → u < 1 → etWidth α β u = etWidth β α u :=
  fun _ _ _ hα hβ hu0 hu1 => etWidth_symm hα hβ hu0 hu1

/-- The width curve at concentration `c` is symmetric about posterior mean `1/2`,
`W_u(α) = W_u(c - α)` for `0 < α < c`.
Paper Eq. (7). -/
theorem widthCurveSymm_holds :
    ∀ c u α : ℝ, 0 < α → α < c → 0 < u → u < 1 → widthCurve c u α = widthCurve c u (c - α) :=
  fun _ _ _ hα hαc hu0 hu1 => widthCurve_symm hα hαc hu0 hu1

/-- Every count lies on one width curve. At concentration `c = a + b + n`,
`W(y, n) = W_u(a + y)` for every `y ≤ n`.
Paper Section 4.1, the sentence after the definition of `W_u(α)`. -/
theorem countsOnWidthCurve_holds :
    ∀ (a b u : ℝ) (n y : ℕ), y ≤ n → W a b u n y = widthCurve (a + b + n) u (a + y) :=
  fun a b u _ _ hy => W_eq_widthCurve a b u hy

/-! ### Section 4.2. Passing boundaries and changes in assurance

Paper Section 4.2. -/

/-- Extension of every sequence by a failure or a success. For every function `g` of the count,
`∑_y m_{n+1}(y) g(y) = ∑_y m_n(y) [{1 - p_n(y)} g(y) + p_n(y) g(y + 1)]`.
Paper Section 4.2, the extension argument around Eq. (9). -/
theorem predictiveExtension_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (n : ℕ) (g : ℕ → ℝ),
      ∑ y ∈ Finset.range (n + 2), predictive a b (n + 1) y * g y
        = ∑ y ∈ Finset.range (n + 1), predictive a b n y
            * ((1 - succProb a b n y) * g y + succProb a b n y * g (y + 1)) :=
  fun _ _ ha hb n g => predictive_extension ha hb n g

/-- The pointwise transition `m_{n+1}(y) = m_n(y) {1 - p_n(y)} + m_n(y - 1) p_n(y - 1)`.
Paper Section 4.2, with `p_n(y)` of Eq. (9). -/
theorem predictiveStep_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ n y : ℕ, 1 ≤ y → y ≤ n →
      predictive a b (n + 1) y = predictive a b n y * (1 - succProb a b n y)
        + predictive a b n (y - 1) * succProb a b n (y - 1) :=
  fun _ _ ha hb _ _ h1 hn => predictive_succ ha hb h1 hn

/-- The change in assurance from `n` to `n + 1` is the probability of extensions that enter the
passing set minus the probability of extensions that leave it.
Paper Section 4.2, the paragraph after Eq. (9). -/
theorem assuranceChange_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ),
      assuranceOf a b Wf w (n + 1) - assuranceOf a b Wf w n
        = ∑ y ∈ Finset.range (n + 1), predictive a b n y *
            ((1 - succProb a b n y) *
                ((if y ∈ passSetOf Wf w (n + 1) then 1 else 0)
                  - (if y ∈ passSetOf Wf w n then 1 else 0))
              + succProb a b n y *
                ((if y + 1 ∈ passSetOf Wf w (n + 1) then 1 else 0)
                  - (if y ∈ passSetOf Wf w n then 1 else 0))) :=
  fun _ _ ha hb Wf w n => Boundary.assuranceChange ha hb Wf w n

/-- A lower block `{0, …, j - 1}` that stays fixed loses the success extensions of count
`j - 1`. `A(n + 1) = A(n) - m_n(j - 1) p_n(j - 1)`.
Paper Section 4.2, the fixed lower-block display. With `n = 3` and `j = 1` it is
`A(4) = A(3) - m_3(0) p_3(0)`. -/
theorem lowerBlockFixed_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n j : ℕ), 1 ≤ j → j ≤ n + 1 →
      passSetOf Wf w n = Finset.range j → passSetOf Wf w (n + 1) = Finset.range j →
      assuranceOf a b Wf w (n + 1)
        = assuranceOf a b Wf w n - predictive a b n (j - 1) * succProb a b n (j - 1) :=
  fun _ _ ha hb Wf w n j hj1 hjn hS hS' => Boundary.lowerBlockFixed ha hb Wf w n j hj1 hjn hS hS'

/-- A lower block that expands from `{0, …, j - 1}` to `{0, …, j}` gains the failure extensions
of count `j`. `A(n + 1) = A(n) + m_n(j) {1 - p_n(j)}`.
Paper Section 4.2, the expanding lower-block display. With `n = 4` and `j = 1` it gives
`A(5)`. -/
theorem lowerBlockExpands_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n j : ℕ), j ≤ n →
      passSetOf Wf w n = Finset.range j → passSetOf Wf w (n + 1) = Finset.range (j + 1) →
      assuranceOf a b Wf w (n + 1)
        = assuranceOf a b Wf w n + predictive a b n j * (1 - succProb a b n j) :=
  fun _ _ ha hb Wf w n j hjn hS hS' => Boundary.lowerBlockExpands ha hb Wf w n j hjn hS hS'

/-- An upper block `{k, …, n}` that stays fixed in the failure count, becoming
`{k + 1, …, n + 1}`, loses the failure extensions of count `k`.
Paper Section 4.2, an upper block treated as a lower block for the failure count. -/
theorem upperBlockFixed_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n k : ℕ), k ≤ n →
      passSetOf Wf w n = Finset.Icc k n → passSetOf Wf w (n + 1) = Finset.Icc (k + 1) (n + 1) →
      assuranceOf a b Wf w (n + 1)
        = assuranceOf a b Wf w n - predictive a b n k * (1 - succProb a b n k) :=
  fun _ _ ha hb Wf w n k hkn hS hS' => Boundary.upperBlockFixed ha hb Wf w n k hkn hS hS'

/-- An upper block that expands from `{k, …, n}` to `{k, …, n + 1}` gains the success
extensions of count `k - 1`.
Paper Section 4.2, an upper block treated as a lower block for the failure count. -/
theorem upperBlockExpands_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n k : ℕ), 1 ≤ k → k ≤ n + 1 →
      passSetOf Wf w n = Finset.Icc k n → passSetOf Wf w (n + 1) = Finset.Icc k (n + 1) →
      assuranceOf a b Wf w (n + 1)
        = assuranceOf a b Wf w n + predictive a b n (k - 1) * succProb a b n (k - 1) :=
  fun _ _ ha hb Wf w n k hk1 hkn hS hS' =>
    Boundary.upperBlockExpands ha hb Wf w n k hk1 hkn hS hS'

/-- Two fixed blocks account for both boundaries.
Paper Section 4.2, two passing blocks of the form of Eq. (8). -/
theorem twoBlocksFixed_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n j k : ℕ), 1 ≤ j → j ≤ k → k ≤ n →
      passSetOf Wf w n = Finset.range j ∪ Finset.Icc k n →
      passSetOf Wf w (n + 1) = Finset.range j ∪ Finset.Icc (k + 1) (n + 1) →
      assuranceOf a b Wf w (n + 1)
        = assuranceOf a b Wf w n - predictive a b n (j - 1) * succProb a b n (j - 1)
            - predictive a b n k * (1 - succProb a b n k) :=
  fun _ _ ha hb Wf w n j k hj1 hjk hkn hS hS' =>
    Boundary.twoBlocksFixed ha hb Wf w n j k hj1 hjk hkn hS hS'

/-! ### Section 4.3. Shortest and highest posterior density intervals

Paper Section 4.3. -/

/-- `assuranceOf` with the shortest width is `A^sh(n)`.
Paper Eq. (4) with `W^sh`, Section 4.3. -/
theorem assuranceSh_eq_assuranceOf_holds :
    ∀ (a b u w : ℝ) (n : ℕ), assuranceSh a b u w n = assuranceOf a b (Wsh a b u) w n :=
  fun a b u w n => assuranceSh_eq_assuranceOf a b u w n

/-- With integer shapes the beta distribution function is a polynomial, the upper tail of a
binomial distribution (Olver et al. 2010, Eq. 8.17.5).
Paper Section 4.3 and Appendix C. -/
theorem betaCdfInteger_holds :
    ∀ (i j : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      cdf (betaMeasure ((i : ℝ) + 1) ((j : ℝ) + 1)) x
        = ∑ k ∈ Finset.Icc (i + 1) (i + j + 1),
            ((i + j + 1).choose k : ℝ) * x ^ k * (1 - x) ^ (i + j + 1 - k) :=
  fun i j x hx0 hx1 => BetaCdf.cdf_nat_Icc i j x hx0 hx1

/-- The shortest width is symmetric in the shapes at every probability level `p`. Reflection
`θ ↦ 1 - θ` maps each window of `Beta(β, α)` to a window of the same length that carries the
same probability under `Beta(α, β)`.
Paper Section 4.3, the reflection argument for the symmetric prior. -/
theorem shortestWidthSymm_holds :
    ∀ α β p : ℝ, 0 < α → 0 < β →
      shortestWidth (betaMeasure α β) p = shortestWidth (betaMeasure β α) p :=
  fun _ _ p hα hβ => (shortestWidth_beta_symm hα hβ p).symm

/-- Under a symmetric prior `Beta(a, a)` counts `y` and `n - y` have the same shortest width,
so they pass or fail together at every target `w`.
Paper Section 4.3, the sentence on the symmetric prior. -/
theorem shortestCountSymm_holds :
    ∀ a u : ℝ, 0 < a → ∀ n y : ℕ, y ≤ n →
      Wsh a a u n (n - y) = Wsh a a u n y ∧
        ∀ w : ℝ, (Wsh a a u n y ≤ w ↔ Wsh a a u n (n - y) ≤ w) :=
  fun a u ha _ _ hy =>
    ⟨Wsh_reflect a a u ha ha hy, fun _ => by rw [Wsh_reflect a a u ha ha hy]⟩

/-- With shortest intervals at credibility `1 - 2u`, count `y` passes exactly when some window
`[t, t + w]` carries posterior probability at least `1 - 2u`. One such window shows that a count
passes, and a count fails only when every window of length `w` falls short.
Paper Section 4.3, the sentence before the case `n = 0`. -/
theorem shortestPassWindow_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → 0 < u → u < 1 / 2 → ∀ n y : ℕ, y ≤ n →
      (Wsh a b u n y ≤ w ↔
        ∃ t, 1 - 2 * u ≤ (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))).real (Set.Icc t (t + w))) :=
  fun _ _ u w ha hb hu0 hu1 n y _ => by
    rw [show (1 : ℝ) - 2 * u = 1 - u - u by ring]
    exact shortestWidth_le_iff (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg y))
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - y))) ⟨by linarith, by linarith⟩ w

/-- The window `[0, 0.70]` carries `0.91` under `Beta(1, 2)` and `0.9163` under `Beta(2, 3)`.
Paper Section 4.3, the passing counts at `n = 1, 2, 3`. -/
theorem passingWindows_holds :
    (betaMeasure 1 2).real (Set.Icc 0 (7 / 10)) = 91 / 100 ∧
      (betaMeasure 2 3).real (Set.Icc 0 (7 / 10)) = 9163 / 10000 :=
  Exact.passing_windows

/-- The failing count at `n = 2`. Under `Beta(2, 2)` the centred window `[0.15, 0.85]` carries
`0.8785`, and no window of length `0.70` carries more.
Paper Section 4.3, the count `y = 1` at `n = 2`. -/
theorem maxWindowBeta22_holds :
    (betaMeasure 2 2).real (Set.Icc (3 / 20) (17 / 20)) = 1757 / 2000 ∧
      ∀ t : ℝ, (betaMeasure 2 2).real (Set.Icc t (t + 7 / 10)) ≤ 1757 / 2000 :=
  ⟨Exact.beta22_centred, Exact.beta22_maxWindow⟩

/-- `Beta(1, 1)` prior, 90% shortest intervals and `w* = 0.70` give assurance
`0, 1, 2/3, 1` at `n = 0, 1, 2, 3`.
Paper Section 4.3, the display of `A^sh(0), …, A^sh(3)`. -/
theorem shortestReversal_holds :
    assuranceSh 1 1 (1 / 20) (7 / 10) 0 = 0 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 1 = 1 ∧
      assuranceSh 1 1 (1 / 20) (7 / 10) 2 = 2 / 3 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 3 = 1 :=
  Exact.shortest_values

/-- WOC holds at `n = 1`, fails at `n = 2` and holds again at `n = 3`.
Paper Section 4.3, the paragraph after the `A^sh` display. -/
theorem shortestWOC_holds :
    (∀ y ≤ 1, Wsh 1 1 (1 / 20) 1 y ≤ 7 / 10) ∧ ¬ (∀ y ≤ 2, Wsh 1 1 (1 / 20) 2 y ≤ 7 / 10) ∧
      (∀ y ≤ 3, Wsh 1 1 (1 / 20) 3 y ≤ 7 / 10) :=
  Exact.shortest_woc

/-- Every required level `q ∈ (2/3, 1]` holds at `n = 1`, fails at `n = 2` and holds
again at `n = 3`.
Paper Section 4.3, the paragraph after the `A^sh` display. -/
theorem shortestLevels_holds :
    ∀ q : ℝ, 2 / 3 < q → q ≤ 1 →
      q ≤ assuranceSh 1 1 (1 / 20) (7 / 10) 1 ∧ assuranceSh 1 1 (1 / 20) (7 / 10) 2 < q ∧
        q ≤ assuranceSh 1 1 (1 / 20) (7 / 10) 3 :=
  fun q hq hq1 => Exact.shortest_levels q hq hq1

/-- Both forms of MWOC with `0 ≤ γ` and `1 - γ > 2/3` hold at `n = 1`, fail at `n = 2` and
hold again at `n = 3`. The region form is stated for any rule `R` that assigns each sample size
a set of counts of predictive probability at least `1 - γ`. No width enters the choice of `R`.
Paper Section 4.3, the paragraph after the `A^sh` display. -/
theorem shortestMWOC_holds :
    ∀ γ : ℝ, 0 ≤ γ → 2 / 3 < 1 - γ →
      (ProbMWOC (Finset.range 2) (predictive 1 1 1) (Wsh 1 1 (1 / 20) 1) (7 / 10) γ ∧
        ¬ ProbMWOC (Finset.range 3) (predictive 1 1 2) (Wsh 1 1 (1 / 20) 2) (7 / 10) γ ∧
        ProbMWOC (Finset.range 4) (predictive 1 1 3) (Wsh 1 1 (1 / 20) 3) (7 / 10) γ) ∧
      ∀ R : ℕ → Finset ℕ,
        (∀ n, R n ⊆ Finset.range (n + 1) ∧ 1 - γ ≤ ∑ y ∈ R n, predictive 1 1 n y) →
        RegionMWOC (Finset.range 2) (predictive 1 1 1) (Wsh 1 1 (1 / 20) 1) (7 / 10) γ (R 1) ∧
          ¬ RegionMWOC (Finset.range 3) (predictive 1 1 2) (Wsh 1 1 (1 / 20) 2) (7 / 10) γ
              (R 2) ∧
          RegionMWOC (Finset.range 4) (predictive 1 1 3) (Wsh 1 1 (1 / 20) 3) (7 / 10) γ
            (R 3) := by
  intro γ hγ0 hγ
  obtain ⟨-, h1, h2, h3⟩ := Exact.shortest_values
  obtain ⟨w1, -, w3⟩ := Exact.shortest_woc
  have hp := fun n =>
    probMWOC_shortest_betaBinomial (a := 1) (b := 1) one_pos one_pos (1 / 20) (7 / 10) γ n
  refine ⟨⟨(hp 1).2 (by rw [h1]; linarith), fun h => ?_, (hp 3).2 (by rw [h3]; linarith)⟩,
    fun R hR => ⟨⟨(hR 1).1, (hR 1).2, fun y hy => w1 y ?_⟩, fun h => ?_,
      ⟨(hR 3).1, (hR 3).2, fun y hy => w3 y ?_⟩⟩⟩
  · have := (hp 2).1 h
    rw [h2] at this
    linarith
  · have := Finset.mem_range.1 ((hR 1).1 hy)
    omega
  · have := regionMWOC_shortest_betaBinomial (a := 1) (b := 1) one_pos one_pos (1 / 20) (7 / 10)
      γ 2 (R 2) h
    rw [h2] at this
    linarith
  · have := Finset.mem_range.1 ((hR 3).1 hy)
    omega

/-! ## Section 5. Sustained guarantees and a finite bound

Paper Section 5. The proof steps of Proposition 1 in Appendix B appear here, where Section 5
first states them. -/

/-! ### Why a uniform width bound settles assurance -/

/-- If every count passes at `n`, then `A(n) = 1`.
Paper Section 5, the opening paragraph. -/
theorem allPassAssuranceOne_holds :
    ∀ a b u w : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (∀ y : ℕ, y ≤ n → W a b u n y ≤ w) → assurance a b u w n = 1 :=
  fun _ _ _ _ ha hb _ h => assurance_eq_one_of_all_pass ha hb h

/-- A width can increase at a single step. Under a `Beta(1, 10)` prior with 90% equal-tailed
intervals, count 0 at `n = 1` has width at most 1/4, while its extension to count 1 at `n = 2`
has width above 1/4.
Paper Section 5, the second paragraph. The example is the `Beta(1, 10)` row of Table 4. -/
theorem widthIncrease_holds :
    W 1 10 (1 / 20) 1 0 ≤ 1 / 4 ∧ 1 / 4 < W 1 10 (1 / 20) 2 1 :=
  ⟨Exact.W110_1_0, not_le.1 Exact.W110_2_1⟩

/-! ### The posterior variance bound -/

/-- Every posterior `Beta(a + y, b + n - y)` has positive shapes with sum `c = a + b + n`,
whatever the count `y`.
Paper Section 5, the second paragraph. -/
theorem posteriorShapes_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ n y : ℕ, y ≤ n →
      0 < a + y ∧ 0 < b + ((n - y : ℕ) : ℝ) ∧ a + y + (b + ((n - y : ℕ) : ℝ)) = a + b + n :=
  fun _ _ ha hb _ _ hy => posterior_shapes ha hb hy

/-- The posterior `Beta(a + y, b + n - y)` has mean `(a + y) / c` and variance
`(a + y) (b + n - y) / (c ^ 2 (c + 1))`, with `c = a + b + n`.
Paper Section 5, the equality in the variance display before Proposition 1. -/
theorem posteriorMoments_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ n y : ℕ, y ≤ n →
      ∫ x, x ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))) = (a + y) / (a + b + n) ∧
        ∫ x, (x - (a + y) / (a + b + n)) ^ 2 ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))
          = (a + y) * (b + ((n - y : ℕ) : ℝ)) / ((a + b + n) ^ 2 * (a + b + n + 1)) :=
  fun _ _ ha hb _ _ hy => posterior_moments ha hb hy

/-- The posterior shapes have product at most `c ^ 2 / 4`, so the posterior variance is at most
`1 / (4 (c + 1))`, with `c = a + b + n`.
Paper Section 5, the inequality in the variance display before Proposition 1 and the sentence
after it. -/
theorem posteriorVarianceBound_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ n y : ℕ, y ≤ n →
      (a + y) * (b + ((n - y : ℕ) : ℝ)) ≤ (a + b + n) ^ 2 / 4 ∧
        ∫ x, (x - (a + y) / (a + b + n)) ^ 2 ∂(betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))
          ≤ 1 / (4 * (a + b + n + 1)) :=
  fun _ _ ha hb _ _ hy => posterior_variance_bound ha hb hy

/-- The variance bound `1 / (4 (c + 1))` and the width bound of Eq. (10) both decrease as `n`
grows, with `c = a + b + n`.
Paper Section 5, the opening paragraph and the sentence after the variance display, and
Appendix B, the end of the proof of Proposition 1. -/
theorem uniformBoundsAntitone_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      Antitone (fun n : ℕ => 1 / (4 * (a + b + n + 1))) ∧
        Antitone (fun n : ℕ => Real.sqrt (K (τ / 2) / (a + b + n + 1))) :=
  fun _ _ _ ha hb hτ0 hτ1 => bounds_antitone ha hb (by linarith) (by linarith)

/-! ### From tail bounds to width bounds -/

/-- If each tail of `Beta(α, β)` beyond distance `t` from a point `m` has probability at most
`u`, both equal-tailed endpoints lie within `t` of `m`, so the width is at most `2 t`. The point
`m` can be the mean or any other point. For the posterior, `W a b u n y` is
`etWidth (a + y) (b + n - y) u` by definition.
Paper Section 5, the paragraph before Proposition 1, and Appendix B, the first step of the proof
of Proposition 1. -/
theorem etWidthOfTails_holds :
    ∀ α β u m t : ℝ, 0 < α → 0 < β → 0 < u → u < 1 →
      (betaMeasure α β).real (Set.Iic (m - t)) ≤ u →
        (betaMeasure α β).real (Set.Ici (m + t)) ≤ u →
          m - t ≤ quantile (betaMeasure α β) u ∧ quantile (betaMeasure α β) (1 - u) ≤ m + t ∧
            etWidth α β u ≤ 2 * t :=
  fun _ _ _ _ _ hα hβ hu0 hu1 hlow hup => etWidth_le_of_tails_le hα hβ hu0 hu1 hlow hup

/-- Cantelli's inequality. If `Y` has mean zero and `E Y ^ 2 ≤ V`, then
`Pr{Y ≥ t} ≤ V / (V + t ^ 2)` for `t > 0`. Applied to `Y` and `-Y` it bounds both tails.
Paper Section 5, the paragraph before Proposition 1, and Appendix B, the tail bound
`σ² / (σ² + t²)` in the proof of Proposition 1. -/
theorem cantelli_holds :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (Y : ℝ → ℝ) (V t : ℝ),
      Integrable Y μ → Integrable (fun x => Y x ^ 2) μ → ∫ x, Y x ∂μ = 0 →
        ∫ x, Y x ^ 2 ∂μ ≤ V → 0 ≤ V → 0 < t → μ.real {x | t ≤ Y x} ≤ V / (V + t ^ 2) :=
  fun _ _ _ _ _ hY hY2 hmean hvar hV ht => cantelli hY hY2 hmean hvar hV ht

/-- The width bound with the Cantelli constant `(1 - u) / u` in place of `K_u`. Its proof does
not use `MarchalArbelBound`.
Paper Eq. (10) with the first term of `K_u` only. -/
theorem uniformWidthBoundCantelli_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n y : ℕ, y ≤ n →
        W a b (τ / 2) n y ≤ Real.sqrt (((1 - τ / 2) / (τ / 2)) / (a + b + n + 1)) :=
  fun _ _ _ ha hb hτ0 hτ1 n y hy =>
    uniform_width_bound_cantelli ha hb (by linarith) (by linarith) n y hy

/-- Marchal and Arbel (2017, Theorem 1).
Paper Appendix B, cited in the proof of Proposition 1. -/
theorem marchalArbelBound_holds : MarchalArbelBound :=
  marchalArbel

/-- Both tails of `Beta(α, β)` beyond distance `t ≥ 0` from the mean `α / (α + β)` have
probability at most `exp(-2 (α + β + 1) t ^ 2)`. The proof applies the exponential Markov
inequality to the bound of Marchal and Arbel.
Paper Section 5, the paragraph before Proposition 1, and Appendix B, the exponential tail bound
in the proof of Proposition 1. -/
theorem betaTailsSubgaussian_holds :
    ∀ α β t : ℝ, 0 < α → 0 < β → 0 ≤ t →
      (betaMeasure α β).real (Set.Iic (α / (α + β) - t)) ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) ∧
        (betaMeasure α β).real (Set.Ici (α / (α + β) + t))
          ≤ Real.exp (-2 * (α + β + 1) * t ^ 2) :=
  fun _ _ _ hα hβ ht => beta_tails_subgaussian marchalArbel hα hβ ht

/-- The width bound with the sub-Gaussian constant `2 log(1 / u)` in place of `K_u`.
Paper Eq. (10) with the second term of `K_u` only. -/
theorem uniformWidthBoundSubgaussian_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n y : ℕ, y ≤ n →
        W a b (τ / 2) n y ≤ Real.sqrt (2 * Real.log (1 / (τ / 2)) / (a + b + n + 1)) :=
  fun _ _ _ ha hb hτ0 hτ1 n y hy =>
    uniform_width_bound_subgaussian marchalArbel ha hb (by linarith) (by linarith) n y hy

/-! ### Proposition 1 and the stopping point -/

/-- Paper Eq. (10) in Proposition 1. -/
theorem uniformWidthBound_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n y : ℕ, y ≤ n →
        W a b (τ / 2) n y ≤ Real.sqrt (K (τ / 2) / (a + b + n + 1)) :=
  fun _ _ _ ha hb hτ0 hτ1 n y hy =>
    uniform_width_bound marchalArbel ha hb (by linarith) (by linarith) n y hy

/-- Every equal-tailed posterior width is at most one, so every count passes from `n = 0` when
`w* ≥ 1`.
Paper Eq. (11), the case `w* ≥ 1`, and Appendix B, the end of the proof of Proposition 1. -/
theorem widthLeOne_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n y : ℕ, y ≤ n → W a b (τ / 2) n y ≤ 1 :=
  fun _ _ _ ha hb hτ0 hτ1 _ _ hy => W_le_one ha hb (by linarith) (by linarith) hy

/-- For every `n ≥ n_cert`, every count meets the width target and `A(n) = 1`.
Paper Proposition 1 with `n_cert` of Eq. (11). -/
theorem stoppingPoint_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w →
      ∀ n : ℕ, nCert (K (τ / 2)) a b w ≤ n →
        (∀ y : ℕ, y ≤ n → W a b (τ / 2) n y ≤ w) ∧ assurance a b (τ / 2) w n = 1 :=
  fun _ _ _ _ ha hb hτ0 hτ1 hw _ hn =>
    ⟨fun y hy => all_pass marchalArbel ha hb hτ0 hτ1 hw hn y hy,
      assurance_eq_one marchalArbel ha hb hτ0 hτ1 hw hn⟩

/-- The stopping point with the Cantelli constant `(1 - u) / u` in place of `K_u`. Its proof
does not use `MarchalArbelBound`.
Paper Proposition 1 with the first term of `K_u` only. -/
theorem stoppingPointCantelli_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w →
      ∀ n : ℕ, nCert ((1 - τ / 2) / (τ / 2)) a b w ≤ n →
        (∀ y : ℕ, y ≤ n → W a b (τ / 2) n y ≤ w) ∧ assurance a b (τ / 2) w n = 1 :=
  fun _ _ _ _ ha hb hτ0 hτ1 hw _ hn =>
    ⟨fun y hy => all_pass_cantelli ha hb hτ0 hτ1 hw hn y hy,
      assurance_eq_one_cantelli ha hb hτ0 hτ1 hw hn⟩

/-- For `0 < w < 1` and any constant `Kv`, `n ≥ n_cert` exactly when
`√(Kv / (a + b + n + 1)) ≤ w`. So `n_cert` is the smallest sample size at which the bound is at
most `w`, for `K_u` and for the Cantelli constant alike.
Paper Section 5, the sentence after Proposition 1, and Appendix B, the step from Eq. (10) to
Eq. (11). -/
theorem nCert_le_iff_holds :
    ∀ Kv a b w : ℝ, 0 < a → 0 < b → 0 < w → w < 1 →
      ∀ n : ℕ, nCert Kv a b w ≤ n ↔ Real.sqrt (Kv / (a + b + n + 1)) ≤ w :=
  fun _ _ _ _ ha hb hw hw1 n => nCert_le_iff ha hb hw hw1 n

/-- The stopping point is conservative. For every `q ≤ 1`, `n^sus ≤ n_cert`.
Paper Section 5, the sentence after Proposition 1. -/
theorem nSus_le_nCert_holds :
    ∀ a b τ w q : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w → q ≤ 1 →
      nSus Set.univ (assurance a b (τ / 2) w) q ≤ (nCert (K (τ / 2)) a b w : ℕ∞) :=
  fun _ _ _ _ _ ha hb hτ0 hτ1 hw hq => nSus_le_nCert ha hb hτ0 hτ1 hw hq

/-! ### The finite calculation of sustained assurance -/

/-- If `A ≤ 1` and `A(n) = 1` from `n_c` on, then
`A^sus(n) = min_{n ≤ m ≤ n_c} A(m)` for `n ≤ n_c`, and `A^sus(n) = 1` for `n ≥ n_c`.
Paper Eq. (12), for any curve with a stopping point. -/
theorem finiteSustained_holds :
    ∀ (A : ℕ → ℝ) (nc : ℕ), (∀ n, A n ≤ 1) → (∀ n, nc ≤ n → A n = 1) →
      (∀ n, n ≤ nc → susAssurance Set.univ A n = sInf (A '' Set.Icc n nc)) ∧
        ∀ n, nc ≤ n → susAssurance Set.univ A n = 1 :=
  fun _ _ hA1 hcert => susAssurance_finite hA1 hcert

/-- The beta-binomial model with `N = ℕ₀`. The stopping point of Proposition 1 turns the
infinite infimum into a finite minimum.
Paper Eq. (12) with `n_c = n_cert`. -/
theorem sustainedBetaBinomial_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w →
      (∀ n : ℕ, n ≤ nCert (K (τ / 2)) a b w →
        susAssurance Set.univ (assurance a b (τ / 2) w) n
          = sInf (assurance a b (τ / 2) w '' Set.Icc n (nCert (K (τ / 2)) a b w))) ∧
      ∀ n : ℕ, nCert (K (τ / 2)) a b w ≤ n → susAssurance Set.univ (assurance a b (τ / 2) w) n = 1 :=
  fun _ _ _ _ ha hb hτ0 hτ1 hw => betaBinomial_sustained ha hb hτ0 hτ1 hw

/-- The three-step calculation. The backward scan of `[A(0), …, A(n_c - 1)]` with the appended
value `1` returns `A^sus(k)` at every `k ≤ n_c`. For every `q ≤ 1`, including `q = 1`, the
selected index is `n^sus`, meets `A^sus ≥ q`, and every smaller index has `A^sus < q`.
Paper Section 5, the three steps after Eq. (12). -/
theorem backwardScan_holds :
    ∀ (A : ℕ → ℝ) (nc : ℕ), (∀ n, A n ≤ 1) → (∀ n, nc ≤ n → A n = 1) →
      (∀ k, k ≤ nc →
        (backwardScan ((List.range nc).map A)).getD k 0 = susAssurance Set.univ A k) ∧
      ∀ q : ℝ, q ≤ 1 →
        (scanSelect ((List.range nc).map A) q : ℕ∞) = nSus Set.univ A q ∧
        q ≤ susAssurance Set.univ A (scanSelect ((List.range nc).map A) q) ∧
        ∀ k < scanSelect ((List.range nc).map A) q, susAssurance Set.univ A k < q :=
  fun _ _ hA1 hcert => ⟨fun _ hk => backwardScan_eq_susAssurance hA1 hcert hk,
    fun _ hq => scanSelect_spec hA1 hcert hq⟩

/-- The backward scan over `A(0), …, A(n_cert - 1)` selects `n^sus` for every
`q ≤ 1`.
Paper Section 5, the three steps after Eq. (12). -/
theorem backwardScanBetaBinomial_holds :
    ∀ a b τ w q : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w → q ≤ 1 →
      (scanSelect ((List.range (nCert (K (τ / 2)) a b w)).map (assurance a b (τ / 2) w)) q : ℕ∞)
        = nSus Set.univ (assurance a b (τ / 2) w) q :=
  fun _ _ _ _ _ ha hb hτ0 hτ1 hw hq => betaBinomial_scan ha hb hτ0 hτ1 hw hq

/-! ### Shortest intervals -/

/-- For any probability measure on `ℝ` and `0 < u < 1/2`, the shortest interval carrying
`1 - 2u` is no wider than the equal-tailed interval `[Q_u, Q_{1-u}]`.
Paper Section 5, the sentence before Eq. (13). -/
theorem shortestLeEqualTailed_holds :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ), 0 < u → u < 1 / 2 →
      shortestWidth μ (1 - 2 * u) ≤ quantile μ (1 - u) - quantile μ u :=
  fun μ _ _ hu0 hu1 => shortestWidth_le_quantile_sub μ hu0 hu1

/-- Paper Eq. (13), first inequality. -/
theorem shortestWidthLe_holds :
    ∀ a b τ : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n y : ℕ, y ≤ n → Wsh a b (τ / 2) n y ≤ W a b (τ / 2) n y :=
  fun _ _ _ ha hb hτ0 hτ1 _ _ hy => Wsh_le_W ha hb (by linarith) (by linarith) hy

/-- Shortest intervals inherit the stopping point. Every count passes and `A^sh(n) = 1` for
`n ≥ n_cert`.
Paper Section 5, the sentence after Eq. (13). -/
theorem shortestStoppingPoint_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w →
      ∀ n : ℕ, nCert (K (τ / 2)) a b w ≤ n →
        (∀ y : ℕ, y ≤ n → Wsh a b (τ / 2) n y ≤ w) ∧ assuranceSh a b (τ / 2) w n = 1 :=
  fun _ _ _ _ ha hb hτ0 hτ1 hw _ hn => shortest_all_pass ha hb hτ0 hτ1 hw hn

/-- The same finite calculation gives the shortest-interval sustained selection.
Paper Section 5, the sentence after Eq. (13). -/
theorem sustainedShortest_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → 0 < w →
      (∀ n : ℕ, n ≤ nCert (K (τ / 2)) a b w →
        susAssurance Set.univ (assuranceSh a b (τ / 2) w) n
          = sInf (assuranceSh a b (τ / 2) w '' Set.Icc n (nCert (K (τ / 2)) a b w))) ∧
      (∀ n : ℕ, nCert (K (τ / 2)) a b w ≤ n →
        susAssurance Set.univ (assuranceSh a b (τ / 2) w) n = 1) ∧
      ∀ q : ℝ, q ≤ 1 →
        (scanSelect ((List.range (nCert (K (τ / 2)) a b w)).map (assuranceSh a b (τ / 2) w)) q
          : ℕ∞) = nSus Set.univ (assuranceSh a b (τ / 2) w) q :=
  fun _ _ _ _ ha hb hτ0 hτ1 hw =>
    ⟨(betaBinomial_sustained_sh ha hb hτ0 hτ1 hw).1, (betaBinomial_sustained_sh ha hb hτ0 hτ1 hw).2,
      fun _ hq => betaBinomial_scan_sh ha hb hτ0 hτ1 hw hq⟩

/-! ## Section 7. Averaging criteria -/

/-! ### Section 7.1. Average length can increase

Paper Section 7.1. -/

/-- Under a `Beta(0.005, 2)` prior with 95% equal-tailed intervals, average length
increases at the first observation.
Paper Section 7.1, after Eq. (14), the equal-tailed increase at the first observation. -/
theorem alcIncrease_holds :
    alc (1 / 200) 2 (fun α β => etWidth α β (1 / 40)) 0
      < alc (1 / 200) 2 (fun α β => etWidth α β (1 / 40)) 1 :=
  alc_increase

/-! ### Section 7.2. Optimized average coverage is nondecreasing

Paper Section 7.2. -/

/-- Under a common `Beta(a, b)` design and analysis prior the optimized
average coverage is nondecreasing in `n`, for every interval length `l`.
Paper Proposition 2. -/
theorem accMonotone_holds :
    ∀ a b l : ℝ, 0 < a → 0 < b → Monotone (acc a b l) :=
  fun _ _ l ha hb => acc_monotone l ha hb

/-- Optimized average coverage is nondecreasing for any fixed family of measurable sets.
Paper Proposition 2, for a general family. -/
theorem accFamMonotone_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ 𝓘 : Set (Set ℝ), (∀ I ∈ 𝓘, MeasurableSet I) →
      Monotone (accFam a b 𝓘) :=
  fun _ _ ha hb 𝓘 h𝓘 => accFam_monotone ha hb 𝓘 h𝓘

/-! ## Appendix A. Criteria as assurance conditions

Paper Appendix A. -/

/-- The beta-binomial model meets every model hypothesis of the general results above. Every
predictive probability is positive, the predictive probabilities sum to one, and equal-tailed and
shortest beta widths are monotone and continuous in the posterior probability on `(0, 1)`.
Nonnegative masses, which `mlc_holds`, `mcc_holds` and the MWOC results ask for, follow from
positive ones. The per-row theorems below combine these facts with the general results.
Paper Appendix A, where the beta-binomial model enters the general results. -/
theorem betaBinomialAssumptions_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ,
      (∀ y ∈ Finset.range (n + 1), 0 < predictive a b n y) ∧
      ∑ y ∈ Finset.range (n + 1), predictive a b n y = 1 ∧
      (∀ y ∈ Finset.range (n + 1),
        MonotoneOn (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) (Set.Ioo 0 1) ∧
          ContinuousOn (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) (Set.Ioo 0 1)) ∧
      (∀ y ∈ Finset.range (n + 1),
        MonotoneOn (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))) (Set.Ioo 0 1) ∧
          ContinuousOn (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))))
            (Set.Ioo 0 1)) :=
  fun _ _ ha hb n => betaBinomial_assumptions ha hb n

/-- The lower quantile is attained. `L_q ≤ l` exactly when `Pr{X ≤ l} ≥ q`, for `0 < q ≤ 1`.
Paper Appendix A, the sentence after Eq. (17). -/
theorem lowerQuantile_le_iff_holds :
    ∀ {ι : Type} (s : Finset ι) (m X : ι → ℝ) (q l : ℝ),
      (∀ y ∈ s, 0 ≤ m y) → ∑ y ∈ s, m y = 1 → 0 < q → q ≤ 1 →
      (lowerQuantile s m X q ≤ l ↔ q ≤ probLE s m X l) :=
  fun _ _ _ _ _ hm hsum hq0 hq1 => lowerQuantile_le_iff hm hsum hq0 hq1

/-- MLC with the lower median is `A(n) ≥ 1/2`.
Paper Appendix A, MLC with the lower median `L_{1/2}(n)`. assurance_eq_probLE is proven by rfl in Criteria.lean -/
theorem mlc_holds :
    ∀ {ι : Type} (s : Finset ι) (m W : ι → ℝ) (w : ℝ),
      (∀ y ∈ s, 0 ≤ m y) → ∑ y ∈ s, m y = 1 →
      (lowerQuantile s m W (1 / 2) ≤ w ↔ 1 / 2 ≤ probLE s m W w) :=
  fun _ _ _ _ hm hsum => lowerQuantile_le_iff hm hsum (by norm_num) (by norm_num)

/-- With every predictive mass positive, `L_1` is the largest width.
Paper Appendix A, `L_1(n) = max_y W(y, n)`. -/
theorem lowerQuantileOne_holds :
    ∀ {ι : Type} (s : Finset ι) (m X : ι → ℝ),
      (∀ y ∈ s, 0 < m y) → ∑ y ∈ s, m y = 1 → IsGreatest (X '' ↑s) (lowerQuantile s m X 1) :=
  fun _ _ _ hm hsum => isGreatest_lowerQuantile_one hm hsum

/-- WOC is `A(n) = 1` when every outcome has positive predictive probability.
Paper Appendix A, WOC as `A(n) = 1`. -/
theorem woc_holds :
    ∀ {ι : Type} (s : Finset ι) (m W : ι → ℝ) (w : ℝ),
      (∀ y ∈ s, 0 < m y) → ∑ y ∈ s, m y = 1 → ((∀ y ∈ s, W y ≤ w) ↔ probLE s m W w = 1) :=
  fun _ _ _ w hm hsum => woc_iff hm hsum w

/-- The regularity the inverse relation needs holds for equal-tailed beta intervals. The width
is monotone and continuous in the posterior probability on `(0, 1)`.
Paper Appendix A, the regularity of equal-tailed widths before Eq. (18). -/
theorem etFamilyRegular_holds :
    ∀ α β : ℝ, 0 < α → 0 < β →
      MonotoneOn (etFamily α β) (Set.Ioo 0 1) ∧ ContinuousOn (etFamily α β) (Set.Ioo 0 1) :=
  fun _ _ hα hβ => etFamily_regular hα hβ

/-- The regularity the inverse relation needs holds for shortest beta intervals. The shortest
width is monotone and continuous in the posterior probability on `(0, 1)`.
Paper Appendix A, the regularity of shortest widths before Eq. (18). -/
theorem shortestFamilyRegular_holds :
    ∀ α β : ℝ, 0 < α → 0 < β →
      MonotoneOn (shortestWidth (betaMeasure α β)) (Set.Ioo 0 1) ∧
        ContinuousOn (shortestWidth (betaMeasure α β)) (Set.Ioo 0 1) :=
  fun _ _ hα hβ => shortestFamily_regular hα hβ

/-- The width–coverage inverse relation. For a width family that is monotone and continuous in
the posterior probability on `(0, 1)`, `W_p ≤ l` exactly when `C_l ≥ p`.
Paper Appendix A, the display after Eq. (18). -/
theorem coverage_iff_holds :
    ∀ (Wp : ℝ → ℝ) (l p : ℝ), MonotoneOn Wp (Set.Ioo 0 1) → ContinuousOn Wp (Set.Ioo 0 1) →
      p ∈ Set.Ioo 0 1 → (Wp p ≤ l ↔ p ≤ coverage Wp l) :=
  fun _ _ _ hmono hcont hp => le_coverage_iff hmono hcont hp

/-- The upper quantile is attained. `U_q ≥ l` exactly when `Pr{X ≥ l} ≥ q`, for `0 < q ≤ 1`.
Paper Appendix A, the upper median of coverage used for MCC. -/
theorem le_upperQuantile_iff_holds :
    ∀ {ι : Type} (s : Finset ι) (m X : ι → ℝ) (q l : ℝ),
      (∀ y ∈ s, 0 ≤ m y) → ∑ y ∈ s, m y = 1 → 0 < q → q ≤ 1 →
      (l ≤ upperQuantile s m X q ↔ q ≤ probGE s m X l) :=
  fun _ _ _ _ _ hm hsum hq0 hq1 => le_upperQuantile_iff hm hsum hq0 hq1

/-- MCC with the upper median of coverage is `A(n) ≥ 1/2`, for any interval family that is
monotone and continuous in the posterior probability.
Paper Appendix A, MCC as `A(n) ≥ 1/2`. Monotone and continuous regularities proven for beta posteriors for eq tail (etFamilyRegular_holds) and shortest (shortestFamilyRegular_holds) width functionals -/
theorem mcc_holds :
    ∀ {ι : Type} (s : Finset ι) (m : ι → ℝ) (Wp : ι → ℝ → ℝ) (w p : ℝ),
      (∀ y ∈ s, 0 ≤ m y) → ∑ y ∈ s, m y = 1 →
      (∀ y ∈ s, MonotoneOn (Wp y) (Set.Ioo 0 1) ∧ ContinuousOn (Wp y) (Set.Ioo 0 1)) →
      p ∈ Set.Ioo 0 1 →
      (p ≤ upperQuantile s m (fun y => coverage (Wp y) w) (1 / 2)
        ↔ 1 / 2 ≤ probLE s m (fun y => Wp y p) w) :=
  fun _ _ _ _ _ hm hsum hreg hp => mcc_iff hm hsum hreg hp

/-- Region-form MWOC implies `A(n) ≥ 1 - γ`.
Paper Appendix A, last paragraph. -/
theorem regionMWOC_holds :
    ∀ {ι : Type} (s : Finset ι) (m W : ι → ℝ) (w γ : ℝ) (R : Finset ι),
      (∀ y ∈ s, 0 ≤ m y) → RegionMWOC s m W w γ R → 1 - γ ≤ probLE s m W w :=
  fun _ _ _ _ _ _ hm h => regionMWOC_le hm h

/-! ## Appendix B. Proofs for the finite bound and average coverage

Paper Appendix B, the results after the proof of Proposition 1 and the proof of
Proposition 2. -/

/-- `A(n) ≤ A^sh(n) ≤ 1`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem shortestDominates_holds :
    ∀ a b τ w : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 →
      ∀ n : ℕ, assurance a b (τ / 2) w n ≤ assuranceSh a b (τ / 2) w n ∧
        assuranceSh a b (τ / 2) w n ≤ 1 :=
  fun _ _ _ _ ha hb hτ0 hτ1 n =>
    ⟨assurance_le_assuranceSh ha hb (by linarith) (by linarith) n, assuranceSh_le_one ha hb n⟩

/-- Every size that meets the first-crossing or sustained requirement with
equal-tailed intervals meets it with shortest intervals, so both selections are no later.
Paper Appendix B, after the proof of Proposition 1. -/
theorem shortestSelections_holds :
    ∀ a b τ w q : ℝ, 0 < a → 0 < b → 0 < τ → τ < 1 → ∀ N : Set ℕ,
      nFC N (assuranceSh a b (τ / 2) w) q ≤ nFC N (assurance a b (τ / 2) w) q ∧
        nSus N (assuranceSh a b (τ / 2) w) q ≤ nSus N (assurance a b (τ / 2) w) q :=
  fun _ _ _ _ q ha hb hτ0 hτ1 N => betaBinomial_selections_sh ha hb hτ0 hτ1 N q

/-- For `A` with values in `[0, 1]`, the two rules agree for every `q ∈ (0, 1)` exactly when `A`
is nondecreasing on `N`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem nFC_eq_nSus_iff_holds :
    ∀ (N : Set ℕ) (A : ℕ → ℝ), (∀ n, 0 ≤ A n ∧ A n ≤ 1) →
      ((∀ q : ℝ, 0 < q → q < 1 → nFC N A q = nSus N A q) ↔ MonotoneOn A N) :=
  fun _ _ h01 => nFC_eq_nSus_iff h01

/-- `A^sus` is the greatest nondecreasing minorant of `A` on `N`. It is nondecreasing on `N`,
at most `A` on `N`, and at least every nondecreasing `g ≤ A` on `N`.
Paper Appendix B, after the proof of Proposition 1. -/
theorem susGreatestMinorant_holds :
    ∀ (N : Set ℕ) (A : ℕ → ℝ), BddBelow (A '' N) →
      MonotoneOn (susAssurance N A) N ∧ (∀ n ∈ N, susAssurance N A n ≤ A n) ∧
        ∀ g : ℕ → ℝ, MonotoneOn g N → (∀ n ∈ N, g n ≤ A n) →
          ∀ n ∈ N, g n ≤ susAssurance N A n :=
  fun _ _ hA => ⟨susAssurance_monotoneOn hA, fun _ hn => susAssurance_le hA hn,
    fun _ hg hgA _ hn => le_susAssurance hg hgA hn⟩

/-- The posterior-probability martingale for beta-binomial sampling. The current posterior
probability of a set is the predictive average of its probability after the next observation.
Paper Eq. (19) for beta-binomial sampling. -/
theorem betaMixture_holds :
    ∀ α β : ℝ, 0 < α → 0 < β → ∀ I : Set ℝ, MeasurableSet I →
      (betaMeasure α β).real I
        = α / (α + β) * (betaMeasure (α + 1) β).real I
          + β / (α + β) * (betaMeasure α (β + 1)).real I :=
  fun _ _ hα hβ _ hI => betaMeasure_real_mixture hα hβ hI

/-- The general one-step result under a common prior. For any prior `μ`, any likelihood `κ` and
any family `𝓘` of measurable sets, the largest prior probability of a set in `𝓘` is at most the
predictive average of the largest posterior probability.
Paper Eq. (20), one step, for any prior and likelihood. -/
theorem posteriorSupStep_holds :
    ∀ {Ω 𝓧 : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace 𝓧]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω 𝓧) [IsMarkovKernel κ]
      (𝓘 : Set (Set Ω)), (∀ I ∈ 𝓘, MeasurableSet I) →
      ⨆ I ∈ 𝓘, μ I ≤ ∫⁻ x, ⨆ I ∈ 𝓘, posterior κ μ x I ∂(μ.bind κ) :=
  fun μ _ κ _ 𝓘 h𝓘 => sup_le_lintegral_sup_posterior μ κ 𝓘 h𝓘

/-- The general result for more data under a common prior. Data `x` from the likelihood `κ` and
coarser data `y` obtained from `x` through a Markov kernel `η`, such as the first `n` of `n + 1`
observations. For a countable family `𝓘` of measurable sets, the predictive average of the
largest posterior probability given `y` is at most that given `x`.
Paper Proposition 2 and Eqs. (19) and (20), for any prior and likelihood. -/
theorem posteriorSupRefine_holds :
    ∀ {Ω 𝓧 𝓨 : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
      [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧] [MeasurableSpace 𝓨]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω 𝓧) [IsMarkovKernel κ]
      (η : Kernel 𝓧 𝓨) [IsMarkovKernel η] (𝓘 : Set (Set Ω)), 𝓘.Countable →
      (∀ I ∈ 𝓘, MeasurableSet I) →
      ∫⁻ y, ⨆ I ∈ 𝓘, posterior (η.comp κ) μ y I ∂((μ.bind κ).bind η)
        ≤ ∫⁻ x, ⨆ I ∈ 𝓘, posterior κ μ x I ∂(μ.bind κ) :=
  fun μ _ κ _ η _ 𝓘 hc h𝓘 => lintegral_sup_posterior_comp_le μ κ η 𝓘 hc h𝓘

/-! ## Appendix C. Additional reversals and numerical checks

Paper Appendix C, Table 4. -/

/-- `Beta(2, 5)` prior, 90% equal-tailed intervals and `w* = 0.44`. Assurance is
`15/28 ≥ 1/2` at `n = 2` and `5/12 < 1/2` at `n = 3`, so MLC and MCC hold at 2 and fail at 3.
Paper Table 4, the `Beta(2, 5)` row. -/
theorem etMedianReversal_holds :
    assurance 2 5 (1 / 20) (11 / 25) 2 = 15 / 28 ∧ assurance 2 5 (1 / 20) (11 / 25) 3 = 5 / 12 :=
  Exact.et_median_values

/-- `Beta(2, 5)` prior, 90% equal-tailed intervals and `w* = 0.44`. MLC and MCC both hold at
`n = 2` and fail at `n = 3`.
Paper Table 4, the `Beta(2, 5)` row, columns `n_1, n_2`. -/
theorem etMedianCriteriaReversal_holds :
    (lowerQuantile (Finset.range 3) (predictive 2 5 2) (W 2 5 (1 / 20) 2) (1 / 2) ≤ 11 / 25 ∧
      11 / 25 < lowerQuantile (Finset.range 4) (predictive 2 5 3) (W 2 5 (1 / 20) 3) (1 / 2)) ∧
    (9 / 10 ≤ upperQuantile (Finset.range 3) (predictive 2 5 2) (etCoverage 2 5 (11 / 25) 2) (1 / 2) ∧
      upperQuantile (Finset.range 4) (predictive 2 5 3) (etCoverage 2 5 (11 / 25) 3) (1 / 2)
        < 9 / 10) := by
  have hv := Exact.et_median_values
  have hmlc2 := mlc_betaBinomial (a := 2) (b := 5) (by norm_num) (by norm_num) (1 / 20) (11 / 25) 2
  have hmlc3 := mlc_betaBinomial (a := 2) (b := 5) (by norm_num) (by norm_num) (1 / 20) (11 / 25) 3
  have hmcc2 := mcc_betaBinomial (a := 2) (b := 5) (τ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (11 / 25) 2
  have hmcc3 := mcc_betaBinomial (a := 2) (b := 5) (τ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (11 / 25) 3
  rw [show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num, show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num]
    at hmcc2 hmcc3
  rw [hv.1] at hmlc2 hmcc2
  rw [hv.2] at hmlc3 hmcc3
  refine ⟨⟨hmlc2.2 (by norm_num), lt_of_not_ge (fun h => by have := hmlc3.1 h; norm_num at this)⟩,
    ⟨hmcc2.2 (by norm_num), lt_of_not_ge (fun h => by have := hmcc3.1 h; norm_num at this)⟩⟩

/-- `Beta(1, 10)` prior, 90% equal-tailed intervals and `w* = 0.25`. Assurance is
`10/11 ≥ 0.90` at `n = 1` and `5/6 < 0.90` at `n = 2`.
Paper Table 4, the `Beta(1, 10)` row. -/
theorem etAssuranceReversal_holds :
    assurance 1 10 (1 / 20) (1 / 4) 1 = 10 / 11 ∧ assurance 1 10 (1 / 20) (1 / 4) 2 = 5 / 6 :=
  Exact.et_assurance_values

/-! ## Appendix D. Average-length results

Paper Appendix D. -/

/-- `ALC(n + 1) - ALC(n) = ∑_y m_n(y) Δ(a + y, b + n - y)`.
Paper Proposition 3 with `Δ` of Eq. (21). -/
theorem alcStep_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ (𝒲 : ℝ → ℝ → ℝ) (n : ℕ),
      alc a b 𝒲 (n + 1) - alc a b 𝒲 n
        = ∑ y ∈ Finset.range (n + 1), predictive a b n y * alcGap 𝒲 (a + y) (b + ((n - y : ℕ) : ℝ)) :=
  fun _ _ ha hb 𝒲 n => alc_step ha hb 𝒲 n

/-- `ALC(1) - ALC(0) = Δ(a, b)`.
Paper Proposition 3, last sentence. -/
theorem alcFirstStep_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ 𝒲 : ℝ → ℝ → ℝ, alc a b 𝒲 1 - alc a b 𝒲 0 = alcGap 𝒲 a b :=
  fun _ _ ha hb 𝒲 => alc_first_step ha hb 𝒲

/-- If `min(a, b) > t_𝒲` then ALC is nonincreasing on `ℕ₀`.
Paper Corollary 4 with `t_𝒲` of Eq. (22). -/
theorem alcMonotone_holds :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ 𝒲 : ℝ → ℝ → ℝ,
      alcThreshold 𝒲 < ((min a b : ℝ) : EReal) → Antitone (alc a b 𝒲) :=
  fun _ _ ha hb 𝒲 ht => alc_antitone ha hb 𝒲 ht

/-- The cutoff is sharp. For every `0 ≤ s < t_𝒲` some prior with `min(a, b) > s` has
`ALC(1) > ALC(0)`.
Paper Appendix D, the paragraph after Corollary 4. -/
theorem alcSharp_holds :
    ∀ (𝒲 : ℝ → ℝ → ℝ) (s : ℝ), 0 ≤ s → (s : EReal) < alcThreshold 𝒲 →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ s < min a b ∧ alc a b 𝒲 0 < alc a b 𝒲 1 :=
  fun 𝒲 _ hs hst => alc_sharp 𝒲 hs hst

end AssuranceBound
