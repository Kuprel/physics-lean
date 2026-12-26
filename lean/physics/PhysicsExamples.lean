import Mathlib.MeasureTheory.Measure.SeparableMeasure
import physics.HilbertClocks
import physics.LineUncertainty
import physics.SchrodingerUnits

/-!
# Examples for the clock, uncertainty and scattering theorems

Each theorem here exhibits an object that satisfies all hypotheses of a theorem in
the physics files at once. The harmonic oscillator supplies the clock, the Schrödinger
representation supplies the Weyl operators, Hermite functions and Gaussians supply
the states, and a smooth bump supplies the scattering potential.
-/
namespace Theory.PhysicsExamples
open MeasureTheory Filter Complex Scales CanonicalUnits
open scoped Real InnerProductSpace ContDiff Topology
noncomputable section
set_option autoImplicit false

section Clock
open Axioms HilbertClocks Oscillator SchrodingerMath

/-- Square-integrable functions on the line form a separable space. -/
instance separable : SecondCountableTopology Line.H := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- The harmonic oscillator passes both clock tests, and its states do move. -/
theorem clock_group {m w : ℝ} (hm : 0 < m) (hw : 0 < w) :
    let D : ℝ → Equiv.Perm Line.H :=
      fun t => ((evolution (width_pos reduced_planck_pos hm hw) w).U t).toEquiv
    A20 (overlapReadout D) ∧ A23 (clockReadout D) ∧ ∃ t f, move D 0 t f ≠ f := by
  intro D
  let F := evolution (width_pos reduced_planck_pos hm hw) w
  have start (f : Line.H) : (D 0).symm f = f := (D 0).symm_apply_eq.mpr (F.zero f).symm
  have same : reset D = D := by
    funext t
    ext1 f
    exact congrArg (D t) (start f)
  obtain ⟨overlaps,clock⟩ := readings_iff.mpr (same.symm ▸ of_flow F : Conditions (reset D))
  refine ⟨overlaps,clock,2*π/w,vector (width_pos reduced_planck_pos hm hw) 0,?_⟩
  have turn : Multiplier.phase (energy 1 w 0) (2*π/w) = -1 := by
    have e : 2*π/w * energy 1 w 0 = π := by
      rw [energy,Nat.cast_zero]
      field_simp
      norm_num
    rw [Multiplier.phase,e,ofReal_neg,neg_mul,exp_neg,exp_pi_mul_I,inv_neg_one]
  intro e
  change D (2*π/w) ((D 0).symm _) = _ at e
  rw [start] at e
  have a := (action (width_pos reduced_planck_pos hm hw) (energy 1 w) (2*π/w) 0).symm.trans e
  rw [turn] at a
  have one := smul_left_injective ℂ (nonzero _ 0) (a.trans (one_smul ℂ _).symm)
  norm_num at one

end Clock

section Weyl
open Theory.Weyl Theory.Weyl.Model WithLp

/-- The Schrödinger representation on a Euclidean space of any dimension satisfies the
Weyl law at the physical scale, is regular on lines and is irreducible. -/
theorem schrodinger_weyl (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :
    Nontrivial (Space X) ∧ ∃ W : X → X → Space X ≃ₗᵢ[ℂ] Space X,
      (∀ q p v, ⇑(W q p v) =ᵐ[volume] fun x =>
        exp (↑(⟪p,x - (1/2 : ℝ) • q⟫_ℝ / hbar_SI) * I) * v (x-q)) ∧
      (∀ v, W 0 0 v = v) ∧
      (∀ q p r s v, W q p (W r s v) =
        exp (↑((⟪p,r⟫_ℝ - ⟪q,s⟫_ℝ) / (2*hbar_SI)) * I) • W (q+r) (p+s) v) ∧
      (∀ q p v, Continuous (fun t : ℝ => W (t • q) (t • p) v)) ∧
      ∀ L : Submodule ℂ (Space X), IsClosed (L : Set (Space X)) →
        (∀ q p, ∀ v ∈ L, W q p v ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have hs := reduced_planck_pos.ne'
  have nd : 2*π*hbar_SI ≠ 0 := mul_ne_zero (by positivity) hs
  constructor
  · have pos := Metric.measure_ball_pos volume (0 : X) one_pos
    have fin : volume (Metric.ball (0 : X) 1) ≠ ⊤ := measure_ball_lt_top.ne
    apply nontrivial_of_ne (indicatorConstLp 2 measurableSet_ball fin (1 : ℂ)) 0
    rw [← norm_ne_zero_iff,norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,
      norm_one,one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos pos.ne' fin) _).ne'
  refine ⟨fun q p => (system X).W (point q ((2*π*hbar_SI)⁻¹ • p)),?_,?_,?_,?_,?_⟩
  · intro q p v
    filter_upwards [system_formula (point q ((2*π*hbar_SI)⁻¹ • p)) v] with x hx
    rw [hx]
    simp only [factor,point,toLp_fst,toLp_snd,real_inner_smul_left]
    congr 4
    field_simp
  · intro v
    have e : point (0 : X) ((2*π*hbar_SI)⁻¹ • 0) = 0 := by rw [smul_zero]; rfl
    dsimp only
    rw [e]
    exact (system X).zero v
  · intro q p r s v
    have e : point q ((2*π*hbar_SI)⁻¹ • p) + point r ((2*π*hbar_SI)⁻¹ • s) =
        point (q+r) ((2*π*hbar_SI)⁻¹ • (p+s)) := by
      apply ofLp_injective 2
      simp [point]
    rw [(system X).mul,e,phase,form]
    simp only [point,toLp_fst,toLp_snd,real_inner_smul_left,real_inner_smul_right]
    congr 4
    field_simp
  · intro q p v
    exact (regular v).comp (by unfold point; fun_prop)
  · intro L closed stable
    apply irreducible L closed
    intro z v hv
    have h := stable z.fst ((2*π*hbar_SI) • z.snd) v hv
    dsimp only at h
    rwa [inv_smul_smul₀ nd] at h

end Weyl

section Line
open Theory.Line Oscillator SchwartzMap

/-- Every normalized Hermite function has finite position and momentum moments. The
first is Gaussian and the second is not, so both cases of the bound occur. -/
theorem hermite_moments {a : ℝ} (ha : 0 < a) :
    (∀ n, ∃ q p, FiniteMoments hbar_SI (basis ha n) q p) ∧
    Gaussian (basis ha 0) ∧ ¬ Gaussian (basis ha 1) := by
  refine ⟨fun n => ?_,?_,?_⟩
  · have unit := (basis ha).orthonormal.1 n
    rw [basis_apply] at unit ⊢
    exact ⟨_,_,unit,CanonicalDomains.position_test _ _,CanonicalDomains.momentum_test _ _ _⟩
  · rw [basis_apply,unit_j]
    apply gaussian_smul (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero ha 0))))
    exact ⟨-(a:ℂ),0,1,by simp [ha],one_ne_zero,(hermite ha 0).coeFn_toLp two_ne_zero volume⟩
  · intro h
    have g := gaussian_smul (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero ha 1))) h
    rw [← vector_eq] at g
    obtain ⟨A,B,C,_,hC,e⟩ := g
    have same : ⇑(hermite ha 1) = packet A B C :=
      Measure.eq_of_ae_eq (((hermite ha 1).coeFn_toLp two_ne_zero volume).symm.trans e)
        (hermite ha 1).continuous (packet_smooth A B C).continuous
    have node : hermite ha 1 0 = 0 := by
      change raise a (hermite ha 0) 0 = 0
      rw [raise_eq,sub_apply,smul_apply,coord,D,derivCLM_apply]
      change _ - deriv (packet (-(a:ℂ)) 0 1) 0 = 0
      rw [packet_deriv]
      simp
    rw [same] at node
    exact mul_ne_zero hC (exp_ne_zero _) node

/-- Every quadratic exponent that decays gives a normalized Gaussian state, whatever
its mean position, mean momentum and chirp. -/
theorem gaussian_packet {A : ℂ} (hA : A.re < 0) (B : ℂ) :
    ∃ f : Line.H, ‖f‖ = 1 ∧ Gaussian f ∧ ∃ C, ⇑f =ᵐ[volume] packet A B C := by
  let u := j (schwartz A B 1 hA)
  have hu : ⇑u =ᵐ[volume] packet A B 1 := (schwartz A B 1 hA).coeFn_toLp two_ne_zero volume
  have hn := norm_ne_zero_iff.mpr (gaussian_ne ⟨A,B,1,hA,one_ne_zero,hu⟩)
  have hc : (↑‖u‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hn)
  have e : ⇑((↑‖u‖ : ℂ)⁻¹ • u) =ᵐ[volume] packet A B (↑‖u‖ : ℂ)⁻¹ := by
    filter_upwards [Lp.coeFn_smul (↑‖u‖ : ℂ)⁻¹ u,hu] with x hx hx'
    rw [hx,Pi.smul_apply,hx',packet,packet,one_mul,smul_eq_mul]
  refine ⟨(↑‖u‖ : ℂ)⁻¹ • u,?_,⟨A,B,_,hA,hc,e⟩,_,e⟩
  rw [norm_smul,norm_inv,norm_real,norm_norm,inv_mul_cancel₀ hn]

end Line

section Scattering
open SchrodingerMath Scattering

private theorem bump : ∃ V : Three → ℝ, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
    V 0 = 1 ∧ 0 < ∫ x, V x := by
  let b : ContDiffBump (0 : Three) := ⟨1,2,one_pos,one_lt_two⟩
  exact ⟨b,b.contDiff,b.hasCompactSupport,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),b.integral_pos⟩

/-- A smooth bump potential has both wave operators, for every mass and coupling. -/
theorem bump_waves : ∃ (V : Three → ℝ) (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V),
    V 0 = 1 ∧ 0 < ∫ x, V x ∧ ∀ m : ℝ, 0 < m → ∀ l : ℝ,
      let c := hbar_SI^2/(2*m)
      let F := Packets.free (X := Three) c
      let G := perturbed c (scaled hv.continuous hk l)
      ∃ Wp Wm : Fourier.Space Three →ₗᵢ[ℂ] Fourier.Space Three, ∀ x,
        Tendsto (fun t => G.U (-(t/hbar_SI)) (F.U (t/hbar_SI) x)) atTop (𝓝 (Wp x)) ∧
        Tendsto (fun t => G.U (-(t/hbar_SI)) (F.U (t/hbar_SI) x)) atBot (𝓝 (Wm x)) := by
  obtain ⟨V,hv,hk,one,pos⟩ := bump
  exact ⟨V,hv,hk,one,pos,fun _ hm l => wave_limits hm hv hk l⟩

/-- A smooth bump potential with positive integral has the Born expansion, for every mass. -/
theorem bump_scattering : ∃ V : Three → ℝ, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
    V 0 = 1 ∧ 0 < ∫ x, V x ∧ ∀ m : ℝ, 0 < m →
      ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ l : ℝ, |l| < δ → ∀ k : Three, 0 < ‖k‖ →
        let a : ℂ := ↑(l*m/(2*π*hbar_SI^2) : ℝ)
        ∃ ψ : Three → ℂ, Born.Outgoing V a k ψ ∧
          (∀ ψ', Born.Outgoing V a k ψ' → ψ' = ψ) ∧
          Born.Stationary (hbar_SI^2/(2*m)) l V k ψ ∧
          ∀ k' : Three, ‖k'‖ = ‖k‖ → ∃ f : ℂ,
            Born.Amplitude k (‖k‖⁻¹ • k') ψ f ∧
            ‖f - -a * (∫ x, exp (↑⟪k-k',x⟫_ℝ * I) * ↑(V x))‖ ≤ C * l^2 := by
  obtain ⟨V,hv,hk,one,pos⟩ := bump
  exact ⟨V,hv,hk,one,pos,fun _ hm => scattering_amplitude hm hv hk⟩

end Scattering
end
end Theory.PhysicsExamples
