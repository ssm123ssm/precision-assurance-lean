import Mathlib.Probability.Kernel.Posterior

/-!
# Optimized coverage under a common prior

For any prior and likelihood, the largest prior probability of a set in a fixed family is at most
the predictive average of the largest posterior probability. More data, in the sense of data from
which the coarser data can be obtained through a Markov kernel, can only raise that average.
Both use the posterior-probability martingale `posterior_comp_self`.

These are general forms of Proposition 2 and Eqs. (19) and (20) of the paper.
-/

open MeasureTheory ProbabilityTheory

namespace AssuranceBound

/-- One observation under a common prior.
Paper Eq. (20), one step, for any prior and likelihood. -/
theorem sup_le_lintegral_sup_posterior {Ω 𝓧 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace 𝓧] (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω 𝓧)
    [IsMarkovKernel κ] (𝓘 : Set (Set Ω)) (h𝓘 : ∀ I ∈ 𝓘, MeasurableSet I) :
    ⨆ I ∈ 𝓘, μ I ≤ ∫⁻ x, ⨆ I ∈ 𝓘, posterior κ μ x I ∂(μ.bind κ) := by
  refine iSup₂_le (fun I hI => ?_)
  calc μ I = ((μ.bind κ).bind (posterior κ μ)) I := by rw [posterior_comp_self]
    _ = ∫⁻ x, posterior κ μ x I ∂(μ.bind κ) :=
        Measure.bind_apply (h𝓘 I hI) (Kernel.aemeasurable _)
    _ ≤ ∫⁻ x, ⨆ I ∈ 𝓘, posterior κ μ x I ∂(μ.bind κ) :=
        lintegral_mono (fun x => le_iSup₂ (f := fun J (_ : J ∈ 𝓘) => posterior κ μ x J) I hI)

/-- Coarser data `y`, obtained from `x` through `η`, give a smaller predictive average of the
largest posterior probability over a countable family of measurable sets.
Paper Proposition 2, for any prior, likelihood and countable family. -/
theorem lintegral_sup_posterior_comp_le {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω 𝓧)
    [IsMarkovKernel κ] (η : Kernel 𝓧 𝓨) [IsMarkovKernel η] (𝓘 : Set (Set Ω))
    (hc : 𝓘.Countable) (h𝓘 : ∀ I ∈ 𝓘, MeasurableSet I) :
    ∫⁻ y, ⨆ I ∈ 𝓘, posterior (η.comp κ) μ y I ∂((μ.bind κ).bind η)
      ≤ ∫⁻ x, ⨆ I ∈ 𝓘, posterior κ μ x I ∂(μ.bind κ) := by
  set ν := μ.bind κ
  set F : 𝓧 → ENNReal := fun x => ⨆ I ∈ 𝓘, posterior κ μ x I
  have hF : Measurable F :=
    Measurable.biSup _ hc (fun I hI => Kernel.measurable_coe _ (h𝓘 I hI))
  have hae := posterior_comp (κ := κ) (μ := μ) (η := η)
  calc ∫⁻ y, ⨆ I ∈ 𝓘, posterior (η.comp κ) μ y I ∂(ν.bind η)
      = ∫⁻ y, ⨆ I ∈ 𝓘, ((posterior κ μ).comp (posterior η ν)) y I ∂(ν.bind η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [hy]
    _ ≤ ∫⁻ y, ∫⁻ x, F x ∂(posterior η ν y) ∂(ν.bind η) := by
        refine lintegral_mono (fun y => iSup₂_le (fun I hI => ?_))
        rw [Kernel.comp_apply' _ _ _ (h𝓘 I hI)]
        exact lintegral_mono (fun x => le_iSup₂ (f := fun J (_ : J ∈ 𝓘) => posterior κ μ x J) I hI)
    _ = ∫⁻ x, F x ∂((ν.bind η).bind (posterior η ν)) :=
        (Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable).symm
    _ = ∫⁻ x, F x ∂ν := by rw [posterior_comp_self]

end AssuranceBound
