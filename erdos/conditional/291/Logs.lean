module

public import PrimeReciprocals
public import OAI.NumberTheory.Transcendence.Schanuel

@[expose] public section

/-! The linear independence of the numbers 1 / log p over ℚ, from the Lean proof of Schanuel's
conjecture in openai/math (`OAI.NumberTheory.Transcendence.schanuel`). -/

namespace Erdos291

theorem log_indep :
    LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ)) :=
  wu_yan_input OAI.NumberTheory.Transcendence.schanuel

end Erdos291
