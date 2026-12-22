import math.LatitudeModes

/-!
# Diagonalizing the linearized scalar equations

The starting equations for the internal metric trace H and potential
coefficient B are (3.11) and (3.12) in Lee, Minwalla, Rangamani and
Seiberg, https://arxiv.org/abs/hep-th/9806074. Here μ is the eigenvalue
of the AdS box. The sphere contributes minus k(k+4).
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false

def light (k : ℝ) := k*(k-4)
def heavy (k : ℝ) := (k+4)*(k+8)

end
end Theory.KaluzaKlein
