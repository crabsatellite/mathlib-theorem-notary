import Erdos848.ProblemCore
import NotaryPremise.Erdos848Stub

namespace Erdos848Consumer

/-- Re-package the attested universal bound via `OriginalA7`. -/
theorem erdos848_upper_card_bound (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hprop : Erdos848.NonSquarefreeProductProp A) :
    A.card ≤ (Erdos848.OriginalA7 N).card := by
  exact NotaryPremise.erdos848_all_N N A hA hprop

/-- Concrete interval consequence at `N = 25` compiled with `lean --trust=0` without downloading proofs. -/
theorem erdos848_N25_at_most_one (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 25) (hprop : Erdos848.NonSquarefreeProductProp A) :
    A.card ≤ 1 := by
  have h := NotaryPremise.erdos848_all_N 25 A hA hprop
  have h7 : ((Finset.Icc 1 25).filter fun n => n % 25 = 7).card = 1 := by decide
  omega

end Erdos848Consumer

#print axioms Erdos848Consumer.erdos848_upper_card_bound
#print axioms Erdos848Consumer.erdos848_N25_at_most_one
