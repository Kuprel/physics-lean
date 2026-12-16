import FromAxioms.WardSeries

/-!
# Compatible local counterterms

The local inverse-propagator correction has a kinetic and a constant
term. The local vertex is a multiple of the bare one. We characterize
exactly when they preserve the identity at a nonzero subtraction
direction. No relation between the three coefficients is assumed.
-/
namespace FromAxioms.WardTakahashi
noncomputable section
open FromAxioms.QEDScattering
open FromAxioms.Soft (slash dot gam)

def localInverse (z₂ mass : ℂ) (p : Four) : SpinMatrix :=
  z₂ • contract p gam + mass • (1 : SpinMatrix)

def localVertex (z₁ : ℂ) : Vertex := fun μ => z₁ • gam μ

theorem local_difference (z₂ mass : ℂ) (p q : Four) :
    localInverse z₂ mass (p+q) - localInverse z₂ mass p = z₂ • contract q gam := by
  rw [localInverse,localInverse,contract,contract,contract,QED.slash_add,smul_add]
  abel

theorem local_contraction (z₁ : ℂ) (q : Four) :
    contract q (localVertex z₁) = z₁ • contract q gam := by
  simp only [contract,localVertex,slash,Finset.smul_sum,smul_comm z₁]

variable {p q : Four} {n : ℕ}

def subtracted (g : Graphs n p q) (z₂ mass : ℂ) (x : Four) :=
  -g.selfEnergy x + localInverse z₂ mass x

theorem compatible (g : Graphs n p q) (z₁ z₂ mass : ℂ) (hq : contract q gam ≠ 0) :
    contract q (g.vertex + localVertex z₁) =
      subtracted g z₂ mass (p+q) - subtracted g z₂ mass p ↔ z₁ = z₂ := by
  rw [add_contract,order,local_contraction,subtracted,subtracted,
    show ∀ a b c d : SpinMatrix, -b + c - (-a + d) = (a-b) + (c-d) from by
      intros; abel,local_difference,add_right_inj]
  exact (smul_left_injective ℂ hq).eq_iff

def direction : Four := Pi.single 0 1

theorem direction_ne : contract direction gam ≠ 0 := by
  rw [contract,direction,QED.slash_single]
  intro h
  have he := congrArg (fun M : SpinMatrix => M 0 2) h
  simp [Soft.gam,Soft.g0] at he

def Z (z : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun n =>
  match n with
  | 0 => 1
  | j+1 => z j

theorem Z₁_eq_Z₂ (g : Expansion p direction) (z₁ z₂ mass : ℕ → ℂ)
    (h : ∀ j, contract direction ((g j).vertex + localVertex (z₁ j)) =
      subtracted (g j) (z₂ j) (mass j) (p+direction) -
      subtracted (g j) (z₂ j) (mass j) p) :
    Z z₁ = Z z₂ := by
  have he : z₁ = z₂ := funext fun j =>
    (compatible (g j) _ _ _ direction_ne).mp (h j)
  rw [he]


end
end FromAxioms.WardTakahashi
