module

public import Erdos174
public import OAI.Combinatorics.EuclideanRamsey.Main

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.EuclideanRamsey.classification_nonempty` is the classification of finite Euclidean Ramsey
configurations of openai/math (https://github.com/openai/math, commit `0a7d702`, family 172,
`lean/OAI/Combinatorics/EuclideanRamsey/`): a configuration of s distinct points is Ramsey if and
only if s = 1 or a congruent copy that spans its space satisfies the field criterion
`OAI.EuclideanRamsey.FieldCriterion`. The files under `OAI/` are its import closure, ported to
the Lean module system with bodies unchanged (`OAI/PATCHES.md`). `Erdos174.transfer` (`Erdos174.lean`) turns it into the formal-conjectures statement,
with the answer set `erdos_174.answer` given by the field criterion.
-/

namespace Erdos174

theorem erdos_174 (n : ℕ) :
    {A : Set (EuclideanSpace ℝ (Fin n)) | IsRamsey A} = erdos_174.answer n :=
  transfer (@OAI.EuclideanRamsey.classification_nonempty) n

end Erdos174
