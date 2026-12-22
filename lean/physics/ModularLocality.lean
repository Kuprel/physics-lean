import math.ModularLocality
import physics.StripTwice

/-!
# Locality of the relative modular cocycle

Two graph resolvents yield the same weak averages as the product
of two relative unitary groups. Separating the averages proves both
membership in the algebra and independence of the common vector.

This uses the resolvent method of A. van Daele. Spectral packets let
us apply the second resolvent without introducing a modular conjugation.
-/
namespace Theory.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy (UnitaryOp)

variable {θ φ : ℝ}

theorem weak_on (h : Double M b c (scale φ) (scale θ) 1 X)
    (ha : Standard M a) (hc : Standard M c) (hu : u ∈ orbitSpace M b) (v : H) :
    sample θ (mean φ (StripIntegral.matrix (change M a b c) u v)) =
      StripIntegral.mass * (StripIntegral.mass * ⟪v,X u⟫_ℂ) := by
  let f := fun z : H × H => sample θ (mean φ (StripIntegral.matrix (change M a b c) z.1 z.2))
  let g := fun z : H × H => StripIntegral.mass * (StripIntegral.mass * ⟪z.2,X z.1⟫_ℂ)
  have a₁ : Continuous f := matrix_cont (strong M a b c) θ φ
  have a₂ : Continuous g :=
    continuous_const.mul (continuous_const.mul
      (continuous_snd.inner (X.continuous.comp continuous_fst)))
  have h₁ : (u,v) ∈ closure ({x | Nonempty (Packet M a b x)} ×ˢ
      {y | Nonempty (Packet M a c y)}) := by
    rw [closure_prod_eq]
    exact ⟨packets_on ha hu,packets ha hc v⟩
  refine closure_minimal ?_ (isClosed_eq a₁ a₂) h₁
  rintro ⟨x,y⟩ ⟨⟨p⟩,⟨r⟩⟩
  have e := two (p.band r X) θ φ
  rw [← funext (corner_eq h ha p r)] at e
  simp only [neg_zero,Packet.oper,SpectralPhases.run_zero,
    one_apply_eq_self] at e
  exact e

theorem same_column {d : H} (ha : Standard M a) (hd : Standard M d)
    (hb : Standard M b) (hc : Standard M c) (t : ℝ) :
    change M a b c t = change M d b c t := by
  refine LinearIsometryEquiv.ext fun x => ext_inner_left ℂ fun y => ?_
  refine two_separate (matrix_bound (strong M a b c) x y)
    (matrix_bound (strong M d b c) x y) ?_ t
  intro θ φ
  obtain ⟨X,h,_⟩ := twice (k:=scale φ) (l:=scale θ) b hc (scale_pos _) (scale_pos _)
    (one_mem M)
  rw [weak_on h ha hc (full_orbit hb x),weak_on h hd hc (full_orbit hb x)]

theorem local_on (ha : Standard M a) (hc : Standard M c) (t : ℝ)
    (hy : Y ∈ M.commutant) (hx : x ∈ orbitSpace M b) :
    Y (change M a b c t x) = change M a b c t (Y x) := by
  refine ext_inner_left ℂ fun y => ?_
  change ⟪y,Y (change M a b c t x)⟫_ℂ = ⟪y,change M a b c t (Y x)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left]
  refine two_separate (matrix_bound (strong M a b c) x (ContinuousLinearMap.adjoint Y y))
    (matrix_bound (strong M a b c) (Y x) y) ?_ t
  intro θ φ
  obtain ⟨X,h,_⟩ := twice (k:=scale φ) (l:=scale θ) b hc (scale_pos _) (scale_pos _)
    (one_mem M)
  have e : X (Y x) = Y (X x) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hy X h.1) x
  rw [weak_on h ha hc hx,weak_on h ha hc (orbit_invariant hy hx),
    ContinuousLinearMap.adjoint_inner_left,e]

theorem local_change (ha : Standard M a) (hb : Standard M b)
    (hc : Standard M c) (t : ℝ) : actsIn (change M a b c t) M := by
  exact acts_of_commute fun _ hy x => local_on ha hc t hy (full_orbit hb x)

end
end Theory.RelativeGraph.Resolvent
