import math.TestLoss

set_option autoImplicit false
open Theory

theorem countable_tests {ι : Type} [Countable ι] : Countable (MatrixTests.Test ι) :=
  inferInstance

#print axioms countable_tests

#print axioms Theory.MatrixTests.eval
#print axioms Theory.MatrixTests.constants
#print axioms Theory.MatrixTests.tests
#print axioms Theory.MatrixTests.dense
#print axioms Theory.MatrixTests.witness
#print axioms Theory.MatrixTests.bound
#print axioms Theory.MatrixTests.quality
#print axioms Theory.MatrixTests.approximate
