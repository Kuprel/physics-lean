import math.WeinbergSeesaw

/-!
# Stationarity of the heavy mass form

Take the coefficient of the term linear in an even test parameter.
Nondegeneracy of the odd pairing follows from having at least two
independent Grassmann generators.
-/
namespace Theory.Weinberg
open ExteriorAlgebra ChargedExterior
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def IndependentPair (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  ∃ x y : V, ι ℂ x * ι ℂ y ≠ 0

private theorem radical (hV : IndependentPair V) {u : V}
    (h : ∀ v, ι ℂ u * ι ℂ v = 0) : u = 0 := by
  by_contra hu
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  obtain ⟨x,y,hxy⟩ := hV
  have e := congrArg (CliffordAlgebra.contractLeft (Q := 0) f) (h x)
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι 0 u * CliffordAlgebra.ι 0 x) =
    CliffordAlgebra.contractLeft (Q := 0) f 0 at e
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,map_zero,
    hf,one_smul,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one] at e
  have he : ι ℂ x = f x • ι ℂ u := sub_eq_zero.mp e
  exact hxy (by rw [he,smul_mul_assoc,h,smul_zero])

theorem nondegenerate (hV : IndependentPair V) (u : Spin V) :
    (∀ v, bracket u v = 0) ↔ u = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · exact radical hV (u := u 0) fun v => by simpa [bracket] using h ![0,v]
    · exact radical hV (u := u 1) fun v => by simpa [bracket] using h ![v,0]
  · rintro rfl
    simp [bracket]

theorem variation (M : ℂ) (J N s : Spin V) (t : ℂ) :
    form M J (N + t • s) = form M J N + (2*t) • bracket (M • N + J) s +
      (t^2*M) • bracket s s := by
  have e (w : Spin V) :
      bracket (N + t • s) w = bracket N w + t • bracket s w := by
    simpa only [one_smul] using linear 1 t N s w
  have h : bracket (M • N + J) s = M • bracket N s + bracket J s := by
    simpa only [one_smul] using linear M 1 N J s
  unfold form
  rw [h,e,exchange N (N + _),exchange s (N + _),exchange J (N + _),e,e,e,
    exchange s N,exchange J N,exchange s J]
  module

def Stationary (M : ℂ) (J N : Spin V) : Prop :=
  ∀ s : Spin V, ∀ t : ℂ, form M J (N + t • s) = form M J N + (t^2*M) • bracket s s

theorem equation (hV : IndependentPair V) (M : ℂ) (J N : Spin V) :
    Stationary M J N ↔ M • N + J = 0 := by
  rw [← nondegenerate hV]
  constructor
  · intro h s
    have e := h s 1
    rw [variation,mul_one,add_right_cancel_iff,add_eq_left] at e
    exact (smul_eq_zero.mp e).resolve_left (two_ne_zero' ℂ)
  · intro h s t
    rw [variation,h,smul_zero,add_zero]

theorem matching (hV : IndependentPair V) {M : ℂ} (hM : M ≠ 0)
    {I : Type*} [Fintype I] (Y : I → ℂ) (L : I → Pair V) (H : Scalar) :
    ∃! N, Stationary M (source Y L H) N ∧
      form M (source Y L H) N = -(∑ i, ∑ j, coefficient M Y i j • vertex (L i) (L j) H) := by
  obtain ⟨N,h,u⟩ := (eliminate hM (source Y L H)).1
  exact ⟨N,⟨(equation hV _ _ _).mpr h,tree hM Y L H N h⟩,
    fun w hw => u w ((equation hV _ _ _).mp hw.1)⟩

end
end Theory.Weinberg
