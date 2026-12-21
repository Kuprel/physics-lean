import math.GalerkinCriterion
import math.QuadraticFrozen

set_option autoImplicit false
open Theory

#print axioms Theory.Galerkin.splice
#print axioms Theory.Galerkin.Equation.splice_at
#print axioms Theory.Galerkin.CompleteLaw.interval
#print axioms Theory.Galerkin.CompleteLaw.continuous_solution
#print axioms Theory.Galerkin.exponential_solution
#print axioms Theory.Galerkin.CompleteLaw.no_exponential
#print axioms Theory.Galerkin.CompleteLaw.no_defect
#print axioms Theory.Galerkin.CompleteLaw.essential
#print axioms Theory.Galerkin.Equation.shift
#print axioms Theory.Galerkin.CompleteLaw.translate
#print axioms Theory.Galerkin.CompleteLaw.group
#print axioms Theory.Galerkin.CompleteLaw.stationary
#print axioms Theory.Galerkin.CompleteLaw.weak_pair
#print axioms Theory.Galerkin.CompleteLaw.member
#print axioms Theory.Galerkin.CompleteLaw.derivative
#print axioms Theory.Galerkin.testGraph
#print axioms Theory.Galerkin.testHamiltonian
#print axioms Theory.Galerkin.marked
#print axioms Theory.Galerkin.domain
#print axioms Theory.Galerkin.CompleteLaw.le_generator
#print axioms Theory.Galerkin.CompleteLaw.le_adjoint
#print axioms Theory.Galerkin.CompleteLaw.core
#print axioms Theory.Galerkin.CompleteLaw.operator_graph
#print axioms Theory.Galerkin.CompleteLaw.hamiltonian
#print axioms Theory.Galerkin.Equation.continuous_pair
#print axioms Theory.Galerkin.Equation.joint_pair
#print axioms Theory.Galerkin.Equation.dual_derivative
#print axioms Theory.Galerkin.Equation.spanned
#print axioms Theory.Galerkin.Equation.closed
#print axioms Theory.Galerkin.domain_dense
#print axioms Theory.Galerkin.Equation.conserved
#print axioms Theory.Galerkin.Equation.backward
#print axioms Theory.Galerkin.group_solution
#print axioms Theory.Galerkin.group_complete
#print axioms Theory.Galerkin.autonomous_iff
#print axioms Theory.QuadraticWords.Density.freeze
#print axioms Theory.QuadraticWords.Model.fixed_law
#print axioms Theory.QuadraticWords.Model.continuumField
#print axioms Theory.QuadraticWords.Model.continuumFlow
#print axioms Theory.QuadraticWords.Model.continuum_generator
#print axioms Theory.QuadraticWords.Model.continuum_essential
#print axioms Theory.QuadraticWords.Model.field_graph
#print axioms Theory.QuadraticWords.Model.field_conjugates
