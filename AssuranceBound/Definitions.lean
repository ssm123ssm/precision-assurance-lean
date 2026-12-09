import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Posterior
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.EReal.Basic

/-!
# Definitions used by the paper's formal theorems

All 41 project definitions needed to interpret `Theorems.lean` are collected here.
The detailed proofs use these same declarations. Internal proof helpers remain in the proof modules.

They follow the order of the paper. Compare them with the paper, then read the statements and
hypotheses in `Theorems.lean`.
Mathlib supplies `beta`, `betaMeasure`, `cdf`, `posterior`, measures, integrals and order operations.
For a probability measure, `cdf μ x` is the probability of `(-∞, x]`.
The tail probability is `u = τ / 2`, so `u = 1 / 20` gives 90% credibility.
Natural subtraction in `n - y` is used at counts with `y ≤ n`.
Selections take values in `ℕ∞`, whose top element represents an empty selection.

## Paper references

Each docstring here, in `Theorems.lean` and in the proof modules ends with the place in the
paper that the declaration formalizes. Numbers are those of the manuscript compiled from
`main_tas.tex` on 2026-12-04. The key gives the LaTeX label behind each number, so the
references can be updated if the manuscript is renumbered.

| Paper | LaTeX label | Content |
|---|---|---|
| Eq. (1) | `eq:intro-assurance` | `A(n) = Pr{W(Y, n) ≤ w*}` |
| Eq. (2) | `eq:predictive` | predictive probability `m_n(y)` |
| Eq. (3) | `eq:width` | equal-tailed width `W(y, n)` |
| Eq. (4) | `eq:assurance` | passing set `S(n)` and assurance `A(n)` |
| Eq. (5) | `eq:first-crossing-rule` | first-crossing rule `n^fc` |
| Eq. (6) | `eq:sustained` | sustained assurance `A^sus` and rule `n^sus` |
| Eq. (7) | `eq:symmetry` | symmetry of the width curve `W_u(α) = W_u(c - α)` |
| Eq. (8) | `eq:passing-blocks` | passing set as two blocks |
| Eq. (9) | `eq:onestep` | success probability `p_n(y)` |
| Eq. (10) | `eq:uniform-bound` | uniform width bound |
| Eq. (11) | `eq:ncert` | stopping point `n_cert` |
| Eq. (12) | `eq:finite-sustained` | finite form of `A^sus` |
| Eq. (13) | `eq:domination` | `W^sh ≤ W` |
| Eq. (14) | `eq:alc` | average length `ALC(n)` |
| Eq. (15) | `eq:acc` | average coverage `ACC(n)` |
| Eq. (16) | `eq:width-cdf` | width distribution function `F_n` |
| Eq. (17) | `eq:width-quantile` | lower width quantile `L_q(n)` |
| Eq. (18) | `eq:attainable-coverage` | coverage `C_l(y, n)` |
| Eq. (19) | `eq:acc-martingale` | posterior-probability martingale |
| Eq. (20) | `eq:acc-submartingale` | optimized coverage submartingale |
| Eq. (21) | `eq:alc-gap` | one-step gap `Δ(α, β)` |
| Eq. (22) | `eq:alc-threshold` | threshold `t_𝒲` |
| Proposition 1 | `prop:eventual` | uniform width bound and stopping point |
| Proposition 2 | `prop:acc` | monotone optimized average coverage |
| Proposition 3 | `prop:alc-gap` | one-step change in average length |
| Corollary 4 | `cor:alc` | monotone average length |
| Table 1 | `tab:criteria` | criteria as constraints on `A(n)` |
| Table 4 | `tab:crossings` | additional reversals |

Eq. (8) is used only to state the conjecture of Appendix C.2, which has no Lean counterpart.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace AssuranceBound

/-! ## Section 2. Precision assurance for the beta binomial model

Paper Section 2, Eqs. (2) to (6). -/

/-- The quantile `Q_v = inf {x | v ≤ F(x)}` of a measure on `ℝ`, with `F = cdf μ`.
Paper Section 2, `Q_v(α, β)` before Eq. (3). -/
def quantile (μ : Measure ℝ) (v : ℝ) : ℝ := sInf {x | v ≤ cdf μ x}

/-- Width `Q_{1-u} - Q_u` of the equal-tailed interval of `Beta(α, β)`.
Paper Eq. (3) with `u = τ / 2`, and `W_u(α)` of Section 4.1 with `β = c - α`. -/
def etWidth (α β u : ℝ) : ℝ :=
  quantile (betaMeasure α β) (1 - u) - quantile (betaMeasure α β) u

/-- `W(y, n)`, the equal-tailed width for the posterior `Beta(a + y, b + n - y)`.
Paper Eq. (3). -/
def W (a b u : ℝ) (n y : ℕ) : ℝ := etWidth (a + y) (b + ((n - y : ℕ) : ℝ)) u

/-- `m_n(y) = C(n, y) B(a + y, b + n - y) / B(a, b)`.
Paper Eq. (2). -/
def predictive (a b : ℝ) (n y : ℕ) : ℝ :=
  (n.choose y : ℝ) * beta (a + y) (b + ((n - y : ℕ) : ℝ)) / beta a b

/-- `A(n)`, the predictive probability of the passing set `{y ≤ n | W(y, n) ≤ w}`.
Paper Eqs. (1) and (4). -/
def assurance (a b u w : ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ (Finset.range (n + 1)).filter (fun y => W a b u n y ≤ w), predictive a b n y

/-- The passing set `S(n) = {y ≤ n | Wf n y ≤ w}` for a width function `Wf n y`.
`Wf = W a b u` gives equal-tailed intervals and `Wf = Wsh a b u` shortest ones.
Paper Eq. (4). -/
def passSetOf (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun y => Wf n y ≤ w)

/-- `A(n) = ∑_{y ∈ S(n)} m_n(y)` for a width function `Wf`.
Paper Eq. (4). -/
def assuranceOf (a b : ℝ) (Wf : ℕ → ℕ → ℝ) (w : ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ passSetOf Wf w n, predictive a b n y

/-- The smallest admissible `n` with `P n`, in `ℕ∞`, with `min ∅ = ⊤`.
Paper Section 2, the minimum in Eqs. (5) and (6). -/
def firstAdmissible (N : Set ℕ) (P : ℕ → Prop) : ℕ∞ :=
  sInf ((fun n : ℕ => (n : ℕ∞)) '' {n | n ∈ N ∧ P n})

/-- The first-crossing rule `n^fc = min {n ∈ N | A(n) ≥ q}`.
Paper Eq. (5). -/
def nFC (N : Set ℕ) (A : ℕ → ℝ) (q : ℝ) : ℕ∞ :=
  firstAdmissible N (fun n => q ≤ A n)

/-- Sustained assurance `A^sus(n) = inf {A(m) | m ∈ N, m ≥ n}`.
Paper Eq. (6), left part. -/
def susAssurance (N : Set ℕ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (A '' {m | m ∈ N ∧ n ≤ m})

/-- The sustained rule `n^sus = min {n ∈ N | A^sus(n) ≥ q}`.
Paper Eq. (6), right part. -/
def nSus (N : Set ℕ) (A : ℕ → ℝ) (q : ℝ) : ℕ∞ :=
  firstAdmissible N (fun n => q ≤ susAssurance N A n)

/-! ## Section 3. Existing precision criteria

Paper Section 3, Table 1 and Appendix A. -/

section Finite

variable {ι : Type*}

/-- `Pr{X ≤ l}` for a variable that takes the value `X y` with probability `m y`, `y ∈ s`.
With `X = W(·, n)` and `l = w*` this is `A(n)`, and as a function of `l` it is `F_n(l)`.
Paper Eq. (16). -/
def probLE (s : Finset ι) (m X : ι → ℝ) (l : ℝ) : ℝ :=
  ∑ y ∈ s.filter (fun y => X y ≤ l), m y

/-- `Pr{X ≥ l}`.
Paper Appendix A, used for the upper median of coverage. -/
def probGE (s : Finset ι) (m X : ι → ℝ) (l : ℝ) : ℝ :=
  ∑ y ∈ s.filter (fun y => l ≤ X y), m y

/-- The lower quantile `L_q = inf {l | q ≤ Pr{X ≤ l}}`. The lower median is `L_{1/2}`.
Paper Eq. (17), without the restriction `l > 0`. -/
def lowerQuantile (s : Finset ι) (m X : ι → ℝ) (q : ℝ) : ℝ :=
  sInf {l | q ≤ probLE s m X l}

/-- The upper quantile `U_q = sup {l | q ≤ Pr{X ≥ l}}`. The upper median is `U_{1/2}`.
Paper Table 1 caption and Appendix A, the upper median of coverage in MCC. -/
def upperQuantile (s : Finset ι) (m X : ι → ℝ) (q : ℝ) : ℝ :=
  sSup {l | q ≤ probGE s m X l}

/-- The coverage `C_l = sup {p ∈ (0, 1) | W_p ≤ l}` of an interval family whose interval at
posterior probability `p` has width `Wp p`.
Paper Eq. (18). -/
def coverage (Wp : ℝ → ℝ) (l : ℝ) : ℝ :=
  sSup {p | p ∈ Set.Ioo 0 1 ∧ Wp p ≤ l}

/-- Region form of MWOC for a region `R` of outcomes. `R` has predictive probability at least
`1 - γ` and every outcome in it passes.
Paper Section 3 and Table 1, MWOC region form. -/
def RegionMWOC (s : Finset ι) (m W : ι → ℝ) (w γ : ℝ) (R : Finset ι) : Prop :=
  R ⊆ s ∧ 1 - γ ≤ ∑ y ∈ R, m y ∧ ∀ y ∈ R, W y ≤ w

/-- Probability form of MWOC. Some set of outcomes with predictive probability at least
`1 - γ` passes.
Paper Section 3 and Table 1, MWOC probability form. -/
def ProbMWOC (s : Finset ι) (m W : ι → ℝ) (w γ : ℝ) : Prop :=
  ∃ R, RegionMWOC s m W w γ R

/-- The outcomes whose predictive probability is at least `t`. For the largest `t` that gives
total probability at least `1 - γ` this is the set of most probable outcomes of total probability
`1 - γ`, the region of Joseph et al. (1997, Section 2.3).
Paper Section 3. -/
def topRegion (s : Finset ι) (m : ι → ℝ) (t : ℝ) : Finset ι :=
  s.filter (fun y => t ≤ m y)

end Finite

/-- Width of the equal-tailed interval of `Beta(α, β)` at posterior probability `p`, so that
`etFamily α β (1 - τ) = etWidth α β (τ / 2)`.
Paper Appendix A, `W_p(y, n)` for equal-tailed intervals. -/
def etFamily (α β p : ℝ) : ℝ := etWidth α β ((1 - p) / (1 + 1))

/-- `C_{w*}(y, n)` for equal-tailed intervals, the coverage of `etFamily` for the posterior
`Beta(a + y, b + n - y)`.
Paper Eq. (18) and the MCC row of Table 1. -/
def etCoverage (a b w : ℝ) (n y : ℕ) : ℝ :=
  coverage (etFamily (a + y) (b + ((n - y : ℕ) : ℝ))) w

/-- The sustained selection for a criterion `P`, the first admissible `n` from which `P` holds at
every admissible size. For `P n = (q ≤ A n)` this is `n^sus`.
Paper Section 3, the sustained selection for each criterion. -/
def sustainedAdmissible (N : Set ℕ) (P : ℕ → Prop) : ℕ∞ :=
  firstAdmissible N (fun n => ∀ m ∈ N, n ≤ m → P m)

/-! ## Section 4.1. Posterior geometry and the passing set

Paper Section 4.1. -/

/-- The width curve `W_u(α) = Q_{1-u}(α, c - α) - Q_u(α, c - α)`, the equal-tailed width of
`Beta(α, c - α)` at concentration `c`. Its posterior mean is `α / c`.
Paper Section 4.1, the display before Eq. (7). -/
def widthCurve (c u α : ℝ) : ℝ := etWidth α (c - α) u

/-! ## Section 4.2. Passing boundaries and changes in assurance

Paper Section 4.2. -/

/-- `p_n(y) = (a + y) / (a + b + n)`, the predictive probability that the next observation is a
success after `y` successes in `n`.
Paper Eq. (9). -/
def succProb (a b : ℝ) (n y : ℕ) : ℝ := (a + y) / (a + b + n)

/-! ## Section 4.3. Shortest and highest posterior density intervals

Paper Section 4.3. -/

/-- Width of the shortest interval carrying probability at least `p` under `μ`,
`inf {l | ∃ t, p ≤ μ [t, t + l]}`.
Paper Section 4.3. -/
def shortestWidth (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {l | ∃ t, p ≤ μ.real (Set.Icc t (t + l))}

/-- `W^sh(y, n)`, the shortest-interval width at posterior probability `1 - 2u` for the
posterior `Beta(a + y, b + n - y)`. With `u = τ / 2` the probability is `1 - τ`.
Paper Section 4.3. -/
def Wsh (a b u : ℝ) (n y : ℕ) : ℝ :=
  shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ))) (1 - u - u)

/-- `A^sh(n)`, the assurance of Eq. (4) with `W^sh` in place of `W`.
Paper Section 4.3. -/
def assuranceSh (a b u w : ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ (Finset.range (n + 1)).filter (fun y => Wsh a b u n y ≤ w), predictive a b n y

/-- `C_{w*}(y, n)` for shortest intervals, the coverage of the shortest-width family
`p ↦ shortestWidth (Beta(a + y, b + n - y)) p`.
Paper Eq. (18) and the MCC row of Table 1, with shortest intervals. -/
def shCoverage (a b w : ℝ) (n y : ℕ) : ℝ :=
  coverage (shortestWidth (betaMeasure (a + y) (b + ((n - y : ℕ) : ℝ)))) w

/-! ## Section 5. Sustained guarantees and a finite bound

Paper Section 5 and Appendix B. -/

/-- `K_u = min {(1 - u) / u, 2 log(1 / u)}`.
Paper Proposition 1. -/
def K (u : ℝ) : ℝ := min ((1 - u) / u) (2 * Real.log (1 / u))

/-- The stopping point for a constant `Kv`. It is `0` when `w ≥ 1` and
`max {0, ⌈Kv / w ^ 2 - (a + b) - 1⌉}` otherwise.
Paper Eq. (11) with `Kv = K_u` of Proposition 1. -/
def nCert (Kv a b w : ℝ) : ℕ :=
  if 1 ≤ w then 0 else ⌈Kv / w ^ 2 - (a + b) - 1⌉.toNat

/-- Marchal and Arbel (2017, Theorem 1). A `Beta(α, β)` variable `X` is sub-Gaussian with
variance proxy `1 / (4 (α + β + 1))`, that is, `E exp(λ (X - μ)) ≤ exp(λ ^ 2 / (8 (α + β + 1)))`
for every real `λ`, with `μ = α / (α + β)`.
`marchalArbelBound_holds` in `Theorems.lean` proves it.
Paper Appendix B, cited in the proof of Proposition 1. -/
def MarchalArbelBound : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    HasSubgaussianMGF (fun x => x - α / (α + β)) (Real.toNNReal (1 / (4 * (α + β + 1))))
      (betaMeasure α β)

/-- The running minimum from the right, `suffixMin [x₀, …, x_k] = [s₀, …, s_k]` with `s_k = x_k`
and `s_i = min x_i s_{i+1}`.
Paper Section 5, step 3 after Eq. (12). -/
def suffixMin : List ℝ → List ℝ
  | [] => []
  | x :: xs => min x ((suffixMin xs).headD x) :: suffixMin xs

/-- Steps 2 and 3 of the paper's finite calculation. Step 2 appends the guaranteed value `1` and
step 3 scans backward, keeping the smallest value seen so far. So
`backwardScan [x₀, …, x_{k-1}] = [s₀, …, s_k]` with `s_k = 1` and `s_i = min x_i s_{i+1}`.
Paper Section 5, steps 2 and 3 after Eq. (12). -/
def backwardScan (vals : List ℝ) : List ℝ := suffixMin (vals ++ [1])

/-- The sample size the scan selects, the first index whose running minimum is at least `q`.
Its input is `[A(0), …, A(n_cert - 1)]`.
Paper Section 5, the selection in step 3. -/
def scanSelect (vals : List ℝ) (q : ℝ) : ℕ :=
  (backwardScan vals).findIdx (fun s => decide (q ≤ s))

/-! ## Section 7. Averaging criteria

Paper Section 7 and Appendices B and D. -/

/-- `ALC(n) = ∑_y m_n(y) 𝒲(a + y, b + n - y)` for a width function `𝒲(α, β)` of
`Beta(α, β)`.
Paper Eq. (14), and Appendix D with `W(y, n) = 𝒲(a + y, b + n - y)`. -/
def alc (a b : ℝ) (𝒲 : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (n + 1), predictive a b n y * 𝒲 (a + y) (b + ((n - y : ℕ) : ℝ))

/-- `C^opt(α, β) = sup_t Pr{θ ∈ [t, t + l]}` for `θ ~ Beta(α, β)`. For `l ≥ 0` this is the
largest probability of any interval of length at most `l`, since each such interval lies in a
closed one of length `l`.
Paper Table 1 caption and Section 7.2, `C^opt_{w*}(y, n)` with `l = w*`. -/
def optCoverage (α β l : ℝ) : ℝ :=
  ⨆ t : ℝ, (betaMeasure α β).real (Set.Icc t (t + l))

/-- `ACC(n) = ∑_y m_n(y) C^opt(a + y, b + n - y)`.
Paper Eq. (15). -/
def acc (a b l : ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (n + 1), predictive a b n y * optCoverage (a + y) (b + ((n - y : ℕ) : ℝ)) l

/-- The largest probability that `Beta(α, β)` gives a set in the family `𝓘`.
Paper Appendix B, `M_n` in the proof of Proposition 2, for a general family. -/
def famCoverage (𝓘 : Set (Set ℝ)) (α β : ℝ) : ℝ :=
  ⨆ I : 𝓘, (betaMeasure α β).real I

/-- `ACC(n)` for an arbitrary fixed family `𝓘` of sets.
Paper Appendix B, `E(M_n)` in the proof of Proposition 2. -/
def accFam (a b : ℝ) (𝓘 : Set (Set ℝ)) (n : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (n + 1), predictive a b n y * famCoverage 𝓘 (a + y) (b + ((n - y : ℕ) : ℝ))

/-- `Δ(α, β) = {α 𝒲(α + 1, β) + β 𝒲(α, β + 1)} / (α + β) - 𝒲(α, β)`.
Paper Eq. (21). -/
def alcGap (𝒲 : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  (α * 𝒲 (α + 1) β + β * 𝒲 α (β + 1)) / (α + β) - 𝒲 α β

/-- `t_𝒲 = sup {min(α, β) | α, β > 0, Δ(α, β) > 0}` in `EReal`, possibly infinite, with
`sup ∅ = 0`.
Paper Eq. (22). -/
def alcThreshold (𝒲 : ℝ → ℝ → ℝ) : EReal :=
  sSup (insert 0 ((fun p : ℝ × ℝ => ((min p.1 p.2 : ℝ) : EReal)) ''
    {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < alcGap 𝒲 p.1 p.2}))

end AssuranceBound
