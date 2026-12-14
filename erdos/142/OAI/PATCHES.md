# Changes to the dependency files

The files under `OAI/` are the import closure of `OAI.Combinatorics.Progressions.Results.Conclusions` (4,136 files) from openai/math, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, directory `lean/` (Apache-2.0, `OAI/LICENSE`).

openai/math builds these files on Lean v4.34.1 with Mathlib `d13f23b7`. This package builds them on Lean v4.35.0-rc2 with Mathlib `065356127b1d`, the toolchain the Palomar registry accepts, which requires every file to be a module. No statement changes. `OAI/SHA256SUMS` lists the files as shipped; `OAI/SHA256SUMS.upstream` lists them at openai/math `0a7d702`.

## Changes to every file

1. Module form (4,136 files): the file starts with `module`, each `import` becomes `public import`, and `@[expose] public section` follows the header comment. Proofs and statements are unchanged.
2. `lakefile.toml` builds `OAI` with `autoImplicit = false` (as upstream) and `backward.privateInPublic = true`: some exposed definitions and instances use `private` lemmas of the same file, which the module system accepts only with this option.

## Changes to single files

| File | Change |
|---|---|
| `OAI/Combinatorics/Progressions/Estimates/AllocatedFiniteModelPhysicalExpansion.lean` | adds `set_option synthInstance.maxHeartbeats 200000 in` before `coveredJetAmbientTorus_nsmul_output`, `rowsAmbientSite_eq`; on this toolchain the instance search there needs more than the default budget. Same proof |
| `OAI/Combinatorics/Progressions/Estimates/AllocatedZeroLayerScalarPassage.lean` | adds `import all Mathlib.Basic.Real.Basic` (for `Real.instAdd`); the proof unfolds these definitions, whose bodies a module sees only through `import all` |
| `OAI/Combinatorics/Progressions/Estimates/AmbientBooleanReconstruction.lean` | adds `set_option synthInstance.maxHeartbeats 200000 in` before `coveredJetAmbientTorus_booleanSite`; on this toolchain the instance search there needs more than the default budget. Same proof |
| `OAI/Combinatorics/Progressions/Estimates/EuclideanGraphNorm.lean` | adds `public import Mathlib.Algebra.Order.Star.Real` (for the instance `StarOrderedRing ℝ`); upstream the file reaches this module only through private imports of other modules, which a module does not see |
| `OAI/Combinatorics/Progressions/Estimates/StableSiteSectionLengths.lean` | lines 88-104: proof steps use `convert` where Lean v4.35 no longer unifies `Subtype.instDecidableEq` with `LinearOrder.toDecidableEq`. Same statement |
| `OAI/Combinatorics/Progressions/Geometry/OptionProductMetric.lean` | adds `public import Mathlib.Data.Fintype.Option` (for the instance `Fintype (Option ι)`); upstream the file reaches this module only through private imports of other modules, which a module does not see |
| `OAI/Combinatorics/Progressions/Geometry/RealFastCoefficientCoordinates.lean` | adds `set_option synthInstance.maxHeartbeats 200000 in` before `firstCoefficientHorizontal_eq_zero_iff`, `realFirstCoefficientHorizontal_eq_zero_iff`; on this toolchain the instance search there needs more than the default budget. Same proof |
| `OAI/Combinatorics/Progressions/Lattices/StableResidueKernelTotal.lean` | lines 97-127: proof steps use `convert` where Lean v4.35 no longer unifies `Subtype.instDecidableEq` with `LinearOrder.toDecidableEq`. Same statement |
| `OAI/Combinatorics/Progressions/Nilpotent/CanonicalReducedMajorTwistedNiltest.lean` | adds `import all Mathlib.Basic.Real.Basic` (for `Real.instLE`); the proof unfolds these definitions, whose bodies a module sees only through `import all` |
| `OAI/Combinatorics/Progressions/Nilpotent/NiltestScalarTransfer.lean` | lines 651, 657: `exact` becomes `convert`, closed by `rfl`; instance unification timed out on Lean v4.35. Same statement |
| `OAI/Combinatorics/Progressions/Polynomial/StableSiteLowDegree.lean` | lines 139-146: proof steps use `convert` where Lean v4.35 no longer unifies `Subtype.instDecidableEq` with `LinearOrder.toDecidableEq`. Same statement |
| `OAI/Combinatorics/Progressions/Probability/ScaledArrayLaw.lean` | adds `set_option synthInstance.maxHeartbeats 200000 in` before `mixedArray_quotient_density`; on this toolchain the instance search there needs more than the default budget. Same proof |
