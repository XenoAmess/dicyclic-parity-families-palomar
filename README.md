# Square orbits in exponent-four families

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

Concrete quotients, the three examples and occurrence in exponent-four groups.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Foundations.lean#L637), [Dicyclic.Inversion.Projection.label_eq_iff](Foundations.lean#L1016), [Dicyclic.Inversion.Base.int_mem](Foundations.lean#L1097), [Dicyclic.Inversion.Base.join](Foundations.lean#L1186), [Dicyclic.Inversion.Base.join_le_iff](Foundations.lean#L1201)

### GroupTypes

[Dicyclic.Types.prune](Foundations.lean#L2148), [Dicyclic.Types.masks_cover](Foundations.lean#L2182), [Dicyclic.Types.positive](Foundations.lean#L2208), [Dicyclic.Types.Iso.order_eq](Foundations.lean#L2315), [Dicyclic.Types.order_strict](Foundations.lean#L2354), [Dicyclic.Types.rep_tag](Foundations.lean#L2391), [Dicyclic.Types.order_tag](Foundations.lean#L2397), [Dicyclic.Types.index_tag](Foundations.lean#L2402), [Dicyclic.Types.below_iff](Foundations.lean#L2408), [Dicyclic.Types.index_divides](Foundations.lean#L2411), [Dicyclic.Types.homogeneous](Foundations.lean#L2421)

### CyclicLimits

[Dicyclic.CyclicLimits.cons_surj](FoundationsB.lean#L4770)

### SpecialCases

[Dicyclic.SpecialCases.coords_type](Solution.lean#L8174), [Dicyclic.SpecialCases.free_type](Solution.lean#L8177), [Dicyclic.SpecialCases.free_exp](Solution.lean#L8182), [Dicyclic.SpecialCases.short_exp](Solution.lean#L8184), [Dicyclic.SpecialCases.swap_zero](Solution.lean#L8210), [Dicyclic.SpecialCases.swap_swap](Solution.lean#L8213), [Dicyclic.SpecialCases.pivot](Solution.lean#L8216), [Dicyclic.SpecialCases.quotient_add](Solution.lean#L8235), [Dicyclic.SpecialCases.quotient_surj](Solution.lean#L8247), [Dicyclic.SpecialCases.extensional](Solution.lean#L8268), [Dicyclic.SpecialCases.quotient_kernel](Solution.lean#L8281), [Dicyclic.SpecialCases.zero_sequence](Solution.lean#L8345), [Dicyclic.SpecialCases.short_sequence](Solution.lean#L8348), [Dicyclic.SpecialCases.long_sequence](Solution.lean#L8351), [Dicyclic.SpecialCases.three_rows](Solution.lean#L8357), [Dicyclic.SpecialCases.long_limit](Solution.lean#L8369), [Dicyclic.SpecialCases.rows_separate](Solution.lean#L8374), [Dicyclic.SpecialCases.same_rank](Solution.lean#L8387), [Dicyclic.SpecialCases.cyclic_rows](Solution.lean#L8399)

### MultiplicityCases

[Dicyclic.MultiplicityCases.coords_exp](Solution.lean#L8441), [Dicyclic.MultiplicityCases.extract_inj](Solution.lean#L8457), [Dicyclic.MultiplicityCases.extract_surj](Solution.lean#L8472), [Dicyclic.MultiplicityCases.extract_zero](Solution.lean#L8485), [Dicyclic.MultiplicityCases.extract_plus](Solution.lean#L8487), [Dicyclic.MultiplicityCases.short_case](Solution.lean#L8493), [Dicyclic.MultiplicityCases.merge_zero](Solution.lean#L8524), [Dicyclic.MultiplicityCases.long_case](Solution.lean#L8544), [Dicyclic.MultiplicityCases.transfer](Solution.lean#L8572), [Dicyclic.MultiplicityCases.classification](Solution.lean#L8592), [Dicyclic.MultiplicityCases.zero_type](Solution.lean#L8611), [Dicyclic.MultiplicityCases.model_family](Solution.lean#L8617), [Dicyclic.MultiplicityCases.all_three](Solution.lean#L8620), [Dicyclic.MultiplicityCases.all_parities](Solution.lean#L8623), [Dicyclic.MultiplicityCases.multiplicities](Solution.lean#L8630)
