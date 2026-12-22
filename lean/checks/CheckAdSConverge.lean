import math.AdSConvergeSolution

/-!
# Checks for the convergence of the formal Einstein–scalar solution

The axiom reports cover the induction hypothesis for every cutoff, the bound for `1 - A`, and the
convergence theorem, which is the statement `Theory.AdSAnalytic.ConvergentSolution`.
-/

open Theory.AdSConverge

#print axioms hyp_all
#print axioms tame_one_sub_A
#print axioms convergentSolution
