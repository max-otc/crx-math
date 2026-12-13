module

public import Gap
public import Results

@[expose] public section

namespace Erdos291
open Filter

theorem wu_yan_of_indep
    (h : LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ))) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 :=
  wu_yan_of_gap (gap_of_indep h)

theorem not_shiu_of_indep
    (h : LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ))) :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) :=
  not_shiu_of_gap (gap_of_indep h)

end Erdos291
#print axioms Erdos291.wu_yan_of_indep
#print axioms Erdos291.not_shiu_of_indep
