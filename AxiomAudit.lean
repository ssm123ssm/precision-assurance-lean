import AssuranceBound.Theorems

/-!
# Axiom audit for the public theorems

Every theorem in `AssuranceBound/Theorems.lean` is listed here, in the same order.
`check.sh` checks that the list is complete and rejects any axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.
-/

-- Section 2. Precision assurance for the beta binomial model
#print axioms AssuranceBound.assurance_eq_assuranceOf_holds
#print axioms AssuranceBound.nFC_le_nSus_holds
#print axioms AssuranceBound.susAssurance_ge_iff_holds
-- Section 3. Existing precision criteria
-- The two forms of MWOC
#print axioms AssuranceBound.probMWOC_holds
#print axioms AssuranceBound.regionMWOC_imp_probMWOC_holds
#print axioms AssuranceBound.regionMWOC_counterexample_holds
-- Table 1 with equal-tailed intervals
#print axioms AssuranceBound.mlcBetaBinomial_holds
#print axioms AssuranceBound.mccBetaBinomial_holds
#print axioms AssuranceBound.wocBetaBinomial_holds
#print axioms AssuranceBound.probMWOCBetaBinomial_holds
#print axioms AssuranceBound.regionMWOCBetaBinomial_holds
-- Table 1 with shortest intervals
#print axioms AssuranceBound.mlcShortestBetaBinomial_holds
#print axioms AssuranceBound.mccShortestBetaBinomial_holds
#print axioms AssuranceBound.wocShortestBetaBinomial_holds
#print axioms AssuranceBound.probMWOCShortestBetaBinomial_holds
#print axioms AssuranceBound.regionMWOCShortestBetaBinomial_holds
-- Selections for each criterion
#print axioms AssuranceBound.mlcSelections_holds
#print axioms AssuranceBound.mccSelections_holds
#print axioms AssuranceBound.wocSelections_holds
#print axioms AssuranceBound.probMWOCSelections_holds
#print axioms AssuranceBound.regionMWOCSelections_holds
-- Section 4. Why precision assurance can fall
-- Section 4.1. Posterior geometry and the passing set
#print axioms AssuranceBound.etWidthSymm_holds
#print axioms AssuranceBound.widthCurveSymm_holds
#print axioms AssuranceBound.countsOnWidthCurve_holds
-- Section 4.2. Passing boundaries and changes in assurance
#print axioms AssuranceBound.predictiveExtension_holds
#print axioms AssuranceBound.predictiveStep_holds
#print axioms AssuranceBound.assuranceChange_holds
#print axioms AssuranceBound.lowerBlockFixed_holds
#print axioms AssuranceBound.lowerBlockExpands_holds
#print axioms AssuranceBound.upperBlockFixed_holds
#print axioms AssuranceBound.upperBlockExpands_holds
#print axioms AssuranceBound.twoBlocksFixed_holds
-- Section 4.3. Shortest and highest posterior density intervals
#print axioms AssuranceBound.assuranceSh_eq_assuranceOf_holds
#print axioms AssuranceBound.betaCdfInteger_holds
#print axioms AssuranceBound.shortestWidthSymm_holds
#print axioms AssuranceBound.shortestCountSymm_holds
#print axioms AssuranceBound.shortestPassWindow_holds
#print axioms AssuranceBound.passingWindows_holds
#print axioms AssuranceBound.maxWindowBeta22_holds
#print axioms AssuranceBound.shortestReversal_holds
#print axioms AssuranceBound.shortestWOC_holds
#print axioms AssuranceBound.shortestLevels_holds
#print axioms AssuranceBound.shortestMWOC_holds
-- Section 5. Sustained guarantees and a finite bound
-- Why a uniform width bound settles assurance
#print axioms AssuranceBound.allPassAssuranceOne_holds
#print axioms AssuranceBound.widthIncrease_holds
-- The posterior variance bound
#print axioms AssuranceBound.posteriorShapes_holds
#print axioms AssuranceBound.posteriorMoments_holds
#print axioms AssuranceBound.posteriorVarianceBound_holds
#print axioms AssuranceBound.uniformBoundsAntitone_holds
-- From tail bounds to width bounds
#print axioms AssuranceBound.etWidthOfTails_holds
#print axioms AssuranceBound.cantelli_holds
#print axioms AssuranceBound.uniformWidthBoundCantelli_holds
#print axioms AssuranceBound.marchalArbelBound_holds
#print axioms AssuranceBound.betaTailsSubgaussian_holds
#print axioms AssuranceBound.uniformWidthBoundSubgaussian_holds
-- Proposition 1 and the stopping point
#print axioms AssuranceBound.uniformWidthBound_holds
#print axioms AssuranceBound.widthLeOne_holds
#print axioms AssuranceBound.stoppingPoint_holds
#print axioms AssuranceBound.stoppingPointCantelli_holds
#print axioms AssuranceBound.nCert_le_iff_holds
#print axioms AssuranceBound.nSus_le_nCert_holds
-- The finite calculation of sustained assurance
#print axioms AssuranceBound.finiteSustained_holds
#print axioms AssuranceBound.sustainedBetaBinomial_holds
#print axioms AssuranceBound.backwardScan_holds
#print axioms AssuranceBound.backwardScanBetaBinomial_holds
-- Shortest intervals
#print axioms AssuranceBound.shortestLeEqualTailed_holds
#print axioms AssuranceBound.shortestWidthLe_holds
#print axioms AssuranceBound.shortestStoppingPoint_holds
#print axioms AssuranceBound.sustainedShortest_holds
-- Section 7. Averaging criteria
-- Section 7.1. Average length can increase
#print axioms AssuranceBound.alcIncrease_holds
-- Section 7.2. Optimized average coverage is nondecreasing
#print axioms AssuranceBound.accMonotone_holds
#print axioms AssuranceBound.accFamMonotone_holds
-- Appendix A. Criteria as assurance conditions
#print axioms AssuranceBound.betaBinomialAssumptions_holds
#print axioms AssuranceBound.lowerQuantile_le_iff_holds
#print axioms AssuranceBound.mlc_holds
#print axioms AssuranceBound.lowerQuantileOne_holds
#print axioms AssuranceBound.woc_holds
#print axioms AssuranceBound.etFamilyRegular_holds
#print axioms AssuranceBound.shortestFamilyRegular_holds
#print axioms AssuranceBound.coverage_iff_holds
#print axioms AssuranceBound.le_upperQuantile_iff_holds
#print axioms AssuranceBound.mcc_holds
#print axioms AssuranceBound.regionMWOC_holds
-- Appendix B. Proofs for the finite bound and average coverage
#print axioms AssuranceBound.shortestDominates_holds
#print axioms AssuranceBound.shortestSelections_holds
#print axioms AssuranceBound.nFC_eq_nSus_iff_holds
#print axioms AssuranceBound.susGreatestMinorant_holds
#print axioms AssuranceBound.betaMixture_holds
#print axioms AssuranceBound.posteriorSupStep_holds
#print axioms AssuranceBound.posteriorSupRefine_holds
-- Appendix C. Additional reversals and numerical checks
#print axioms AssuranceBound.etMedianReversal_holds
#print axioms AssuranceBound.etMedianCriteriaReversal_holds
#print axioms AssuranceBound.etAssuranceReversal_holds
-- Appendix D. Average-length results
#print axioms AssuranceBound.alcStep_holds
#print axioms AssuranceBound.alcFirstStep_holds
#print axioms AssuranceBound.alcMonotone_holds
#print axioms AssuranceBound.alcSharp_holds
