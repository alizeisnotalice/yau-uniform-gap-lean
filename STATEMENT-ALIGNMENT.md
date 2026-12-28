# Statement alignment

Reference: [public preprint 2612.09263v1](https://hexagonmath.org/2612.09263v1), corresponding to the manuscript's fifth drafting version, by Zimo Liu, Yibo Peng, Haotian Tang and Zhihao Zheng. Reference TeX SHA-256 `084532d8628febba193e40c429111a63ee8e8746f1ca62a0254428ebdb626a1c`; public server PDF SHA-256 `9e1b15d05659c25a5a0fb7bed1b52a97c13ae6e4f5375d3d083a46f9e38f804c`.

The six immutable `Challenge.lean` theorem declarations (file SHA-256 `efd06650349979a5540dce8bfef6b6cdc2539e257ce546648f4536e37e4a391c`) are the direct Comparator targets:

1. `YauGap.uniform_gap` — Theorem 1.1, with the quantified constant preceding the hypersurface, including least positive spectrum existence.
2. `YauGap.Frequency.selection` — Lemma 2.1, all-index statement. Derived from the unconditional gap, which excludes the approaching sequence.
3. `YauGap.Frequency.selection_tail` — the constructive common reindexed tail, with genuine normalized low-frequency selection and control.
4. `YauGap.Contacts.distance_lipschitz` — metric part of Lemma 4.4.
5. `YauGap.Contacts.admissible_contacts` — Corollary 4.5, including all minimizers and chord bounds.
6. `YauGap.Limit.no_local_blowup` — Section 6.5 local contradiction under the stated explicit sampling/trace hypotheses.

The 25 concrete declarations used in these statements, including the `LineBox` structure, are compared recursively as ordinary fixed declarations. None is a hole in the statement file. The solution retains the original quantifiers, and the unconditional main proof constructs and discharges its auxiliary hypotheses rather than assuming the final contradiction.

## Numbered proof producers

This table maps numbered statements in the manuscript to Lean proof components used in the main argument. It is not a claim that all sixteen manuscript statements were separately provided as exact Comparator targets, or that every auxiliary generalization in the manuscript has an independent exact statement equivalence proof.

| Manuscript | Lean producer(s) |
|---|---|
| Theorem 1.1 | `Solution.lean` (`uniform_gap`); `RootGapChallengeBridge`, `Limit.ActualSamplingFinal` |
| Lemma 2.1 | `Frequency.selection_tail`; `RootGapChallengeBridge` and `Solution.lean` (`selection`) |
| Lemma 2.2 | `Spectral.bessel_trace_lemma22_uniform`, `bessel_trace_lemma22_moving_tensor` |
| Lemma 2.3 | `Spectral.normal_chain_finite_bulk_zero_on_range`, `normal_chain_finite_physical_L2_zero` |
| Lemma 3.1 | `Hodge.filtered_physical_hodge_piecewise_literal`, `physical_hodge_pair_sequence_final` |
| Lemma 4.1 | `Sampling.exists_weighted_volume_cost_glued_chambers`, `Limit.physicalDensityRadius_near` |
| Lemma 4.2 | `Sampling.localResolvent_literal` with actual volume and one-sided gradient estimates |
| Lemma 4.3 | `Sampling.localAbsorption_sphere_representative` and continuous representative estimates (see below) |
| Lemma 4.4 | `Contacts.distance_lipschitz`, rotated contact weak and Caccioppoli estimates |
| Corollary 4.5 | `Contacts.admissible_contacts` |
| Lemma 5.1 | `Rotation.shortHaarKernel_comparison` and exponential uniform Green kernel estimates |
| Lemma 5.2 | `Rotation.abstract_projectorVariable_lipschitz`, actual variable projector component errors and sup-list control |
| Proposition 5.3 | `Rotation.angularIncrement_actual_angular_bound`, `Limit.actualSamplingFrame_angular` |
| Proposition 5.4 | Actual selected sampling-family first-line, trace/value and increment estimates |
| Lemma 5.5 | Both projected gradient cases, regular chamber/complete budget and distance scale estimates |
| Lemma 5.6 | Actual product-test wedge and Hodge alpha assembly |
| Section 6 | `Limit.actualSamplingFrame_sampling_actual`, `Limit.no_selected_physical_data`, `YauGap.uniform_gap` |

## Pointwise representative convention

The point value in Lemma 4.3 cannot be concluded for an arbitrary bounded measurable representative of the distributional equation. `representative_obstruction` realizes the obstruction by a singleton modification: changing a value at one point does not change the distributional integrals but can violate the pointwise conclusion. The actual harmonic extension in the main proof has the continuous representative, and `localAbsorption_sphere_representative` proves the relevant pointwise estimate for that representative. This is a clarification needed in the printed auxiliary lemma, not an assumed premise on the main theorem.

Likewise, selection is directly constructed on a common tail. The full-index approaching-sequence comparison follows by contradiction from the already-proved main gap. The proof of the gap itself does not use that vacuous full-index implication.

The scope is the fixed-dimension strict gap. Neither the complete Yau conjecture nor an absolute relative gap uniform over dimensions is represented as proved here.
