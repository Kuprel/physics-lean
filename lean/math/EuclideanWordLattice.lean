import math.EuclideanWordKernel
import math.SmoothedLimitAgree

/-!
# Lattice gauge theory supplies separated tables

The normalized transfer operator of a compact lattice slice, its positive ground state and
multiplication by continuous functions with values in [0,1] form a sample. Its table is the
Euclidean lattice correlation function given by the transfer-matrix recursion. Wilson's lattice
gauge theory meets every hypothesis for any compact gauge group with a continuous unitary
representation, any finite spatial graph, any law of the spatial links and any coupling β ≥ 0.
Smooth source responses of lattice theories therefore converge whenever their tables do.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology SpatialSource
open scoped InnerProductSpace ComplexConjugate

namespace Kernel
open WilsonTransfer

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem unit_norm (u : C(X,ℝ)) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) : ‖u‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hu x]

/-- A positive eigenfunction of the transfer step. -/
structure Ground (T : Step X) where
  r : ℝ
  f : C(X,ℝ)
  pos : 0 < r
  fpos : ∀ x, 0 < f x
  eigen : ∀ x, T.act f x = r * f x

variable (T : Step X) (g : Ground T)

theorem ground_norm_pos : 0 < ‖ℓ[T] (cplx g.f)‖ := by
  have m := T.mean_pos (g := g.f * g.f) fun y => mul_pos (g.fpos y) (g.fpos y)
  have p : 0 < ‖ℓ[T] (cplx g.f)‖ ^ 2 := by
    rw [norm_real_sq]
    exact m
  exact lt_of_le_of_ne (norm_nonneg _) fun z => by
    rw [← z] at p
    simp at p

variable (symm : ∀ x y, T.K x y = T.K y x)
  (rp : ∀ u : C(X,ℝ), 0 ≤ ∫ x, u x * T.act u x ∂T.μ)
  {P : Type} (a : P → C(X,ℝ)) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)

/-- The lattice theory as a sample: the normalized transfer step, its positive ground state and
multiplication probes. -/
def sample : Sample P (Lp ℂ 2 T.μ) where
  T := ((g.r : ℂ)⁻¹) • op T
  pos := (op_pos T symm rp).smul_of_nonneg (by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr g.pos.le))
  bound := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg g.pos.le]
    calc g.r⁻¹ * ‖op T‖ ≤ g.r⁻¹ * g.r :=
          mul_le_mul_of_nonneg_left (op_norm T symm rp g.pos g.fpos g.eigen)
            (inv_nonneg.mpr g.pos.le)
      _ = 1 := inv_mul_cancel₀ g.pos.ne'
  Ω := ((‖ℓ[T] (cplx g.f)‖ : ℂ)⁻¹) • ℓ[T] (cplx g.f)
  normalized := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (ground_norm_pos T g).ne']
  fixed := by
    have e : op T (ℓ[T] (cplx g.f)) = (g.r : ℂ) • ℓ[T] (cplx g.f) := by
      rw [op_real, ← map_smul]
      congr 1
      ext x
      simp [cplx, g.eigen]
    have hr : (g.r : ℂ) ≠ 0 := by exact_mod_cast g.pos.ne'
    change (g.r : ℂ)⁻¹ • op T ((‖ℓ[T] (cplx g.f)‖ : ℂ)⁻¹ • ℓ[T] (cplx g.f)) = _
    rw [map_smul, e, smul_smul, smul_smul]
    congr 1
    rw [mul_right_comm, inv_mul_cancel₀ hr, one_mul]
  A i := mult T (a i)
  positive i := mult_pos T (a i) fun x => (ha i x).1
  contraction i := (norm_mult T (a i)).trans (unit_norm (a i) (ha i))

/-- Real continuous representatives of the states, given by the transfer-matrix recursion. -/
def lat : List (Symbol P) → C(X,ℝ)
  | [] => (‖ℓ[T] (cplx g.f)‖)⁻¹ • g.f
  | none :: w => g.r⁻¹ • T.act (lat w)
  | some i :: w => g.r⁻¹ • T.act (a i * (g.r⁻¹ • T.act (lat w)))

theorem step_vec (u : C(X,ℝ)) :
    (sample T g symm rp a ha).T (ℓ[T] (cplx u)) = ℓ[T] (cplx (g.r⁻¹ • T.act u)) := by
  change (g.r : ℂ)⁻¹ • op T (ℓ[T] (cplx u)) = _
  rw [op_real, cplx_smul, map_smul, Complex.ofReal_inv]

theorem state_eq (w : List (Symbol P)) :
    (sample T g symm rp a ha).state w = ℓ[T] (cplx (lat T g a w)) := by
  induction w with
  | nil =>
    change ((‖ℓ[T] (cplx g.f)‖ : ℂ)⁻¹) • ℓ[T] (cplx g.f) =
      ℓ[T] (cplx ((‖ℓ[T] (cplx g.f)‖)⁻¹ • g.f))
    rw [cplx_smul, map_smul, Complex.ofReal_inv]
  | cons b w ih =>
    cases b with
    | none =>
      change (sample T g symm rp a ha).T ((sample T g symm rp a ha).state w) =
        ℓ[T] (cplx (g.r⁻¹ • T.act (lat T g a w)))
      rw [ih, step_vec]
    | some i =>
      change (sample T g symm rp a ha).T (mult T (a i)
          ((sample T g symm rp a ha).T ((sample T g symm rp a ha).state w))) =
        ℓ[T] (cplx (g.r⁻¹ • T.act (a i * (g.r⁻¹ • T.act (lat T g a w)))))
      rw [ih, step_vec, mult_vec, ← cplx_mul, step_vec]

/-- The separated table is the Euclidean lattice correlation function. -/
theorem table_eq (w : List (Symbol P)) :
    (sample T g symm rp a ha).table w =
      ((∫ x, lat T g a [] x * lat T g a w x ∂T.μ : ℝ) : ℂ) := by
  change ⟪(sample T g symm rp a ha).state [], (sample T g symm rp a ha).state w⟫_ℂ = _
  rw [state_eq, state_eq, inner_real]

/-- A single insertion gives the expectation of the probe in the ground state. -/
theorem table_single (i : P) :
    (sample T g symm rp a ha).table [some i] =
      ((∫ x, a i x * (lat T g a [] x) ^ 2 ∂T.μ : ℝ) : ℂ) := by
  have hr := g.pos.ne'
  have actL (x : X) : T.act (lat T g a []) x = g.r * lat T g a [] x := by
    change T.act ((‖ℓ[T] (cplx g.f)‖)⁻¹ • g.f) x = g.r * ((‖ℓ[T] (cplx g.f)‖)⁻¹ • g.f) x
    rw [T.rescale, g.eigen, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have fix : g.r⁻¹ • T.act (lat T g a []) = lat T g a [] := by
    ext x
    rw [ContinuousMap.smul_apply, smul_eq_mul, actL, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  have e1 : ∫ x, lat T g a [] x * lat T g a [some i] x ∂T.μ =
      g.r⁻¹ * ∫ x, T.act (a i * lat T g a []) x * lat T g a [] x ∂T.μ := by
    change ∫ x, lat T g a [] x *
      (g.r⁻¹ • T.act (a i * (g.r⁻¹ • T.act (lat T g a [])))) x ∂T.μ = _
    rw [fix, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [table_eq, e1, act_symm T symm (a i * lat T g a []) (lat T g a []), ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [actL, ContinuousMap.mul_apply]
  linear_combination (a i x * lat T g a [] x ^ 2) * inv_mul_cancel₀ hr

theorem admissible : Admissible (sample T g symm rp a ha).table :=
  (sample T g symm rp a ha).admissible

theorem regular [TopologicalSpace P] (hc : Continuous a) :
    Regular (sample T g symm rp a ha).table :=
  (sample T g symm rp a ha).regular (mult_cont T hc)

/-- The cyclic system reconstructed from the lattice table. -/
def system [TopologicalSpace P] (hc : Continuous a) : System P where
  E := (admissible T g symm rp a ha).H
  M := (admissible T g symm rp a ha).sample
  cyclic := (admissible T g symm rp a ha).cyclic
  cont := (admissible T g symm rp a ha).regular_iff.mp (regular T g symm rp a ha hc)

theorem system_table [TopologicalSpace P] (hc : Continuous a) :
    (system T g symm rp a ha hc).M.table = (sample T g symm rp a ha).table :=
  (admissible T g symm rp a ha).reproduce

end

/-- A regulated theory given by a symmetric, reflection-positive transfer kernel on a compact
slice, with a positive ground state and a continuous family of probes valued in [0,1]. -/
structure Data (P : Type) [TopologicalSpace P] where
  X : Type
  [top : TopologicalSpace X]
  [cpt : CompactSpace X]
  [t2 : T2Space X]
  [scd : SecondCountableTopology X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  T : Step X
  g : Ground T
  symm : ∀ x y, T.K x y = T.K y x
  rp : ∀ u : C(X,ℝ), 0 ≤ ∫ x, u x * T.act u x ∂T.μ
  a : P → C(X,ℝ)
  unit : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1
  cont : Continuous a

attribute [instance] Data.top Data.cpt Data.t2 Data.scd Data.meas Data.borel

namespace Data
variable {P : Type} [TopologicalSpace P] (D : Data P)

def table : Table P := (sample D.T D.g D.symm D.rp D.a D.unit).table

def toSystem : System P := system D.T D.g D.symm D.rp D.a D.unit D.cont

theorem toSystem_table : D.toSystem.M.table = D.table :=
  system_table D.T D.g D.symm D.rp D.a D.unit D.cont

theorem table_admissible : Admissible D.table := admissible D.T D.g D.symm D.rp D.a D.unit

end Data

section Limits
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]
  [BorelSpace P] [IsLocallyFiniteMeasure (volume : Measure P)]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- **Continuum limits of lattice theories.** If every entry of the lattice tables converges as
the regulator is removed, the response to every smooth compactly supported source converges. -/
theorem lattice_converge [l.NeBot] (D : ι → Data P) {s : Table P}
    (h : ∀ v, Tendsto (fun k => (D k).table v) l (𝓝 (s v))) (J : Source P) :
    ∃ z : ℂ, Tendsto (fun k => Sample.sources (D k).toSystem.cyclic J) l (𝓝 z) :=
  sources_converge (fun k => (D k).toSystem)
    (fun v => by simpa only [Data.toSystem_table] using h v) J

/-- **A lattice theory and another regulated theory.** If their separated tables approach each
other, so do their responses to every smooth compactly supported source. -/
theorem lattice_agree (D : ι → Data P) (Q : ι → System P)
    (h : ∀ v, Tendsto (fun k => (D k).table v - (Q k).M.table v) l (𝓝 0)) (J : Source P) :
    Tendsto (fun k => Sample.sources (D k).toSystem.cyclic J - Sample.sources (Q k).cyclic J)
      l (𝓝 0) :=
  sources_agree (fun k => (D k).toSystem) Q
    (fun v => by simpa only [Data.toSystem_table] using h v) J

end Limits

section Wilson
variable {G N E V : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (s t : E → V) (R : Colour G N) [Fintype E] [Fintype V] [Nonempty N]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure (V → G)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  (μ : Measure (E → G)) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0 ≤ β)

omit [ν.IsMulLeftInvariant] in
theorem wilson_ground : Nonempty (Ground (R.slice s t ν μ hb)) := by
  obtain ⟨r, h, hr, -, b, he⟩ := (R.slice s t ν μ hb).perron 1
  exact ⟨⟨r, h, hr, fun x => (R.slice s t ν μ hb).pos.trans_le (b x).1, he⟩⟩

/-- **Wilson's lattice gauge theory.** The normalized transfer operator, its positive ground
state and any continuous family of probes valued in [0,1] form a regulated theory. -/
def wilson {P : Type} [TopologicalSpace P] (a : P → C(E → G,ℝ))
    (unit : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (cont : Continuous a) : Data P where
  X := E → G
  T := R.slice s t ν μ hb
  g := Classical.choice (wilson_ground s t R ν μ hb)
  symm := R.transfer_symmetric s t ν β
  rp := R.form_nonneg s t ν μ hb
  a := a
  unit := unit
  cont := cont

/-- The Wilson table is admissible and equals the transfer-matrix correlation function. -/
theorem wilson_table {P : Type} [TopologicalSpace P] (a : P → C(E → G,ℝ))
    (unit : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (cont : Continuous a) :
    Admissible (wilson s t R ν μ hb a unit cont).table ∧
      ∀ w, (wilson s t R ν μ hb a unit cont).table w =
        ((∫ x, lat (R.slice s t ν μ hb) (Classical.choice (wilson_ground s t R ν μ hb)) a [] x *
          lat (R.slice s t ν μ hb) (Classical.choice (wilson_ground s t R ν μ hb)) a w x ∂μ : ℝ) :
            ℂ) :=
  ⟨Data.table_admissible _, fun w => table_eq _ _ _ _ _ _ w⟩

end Wilson

end Kernel
end
end Theory.EuclideanWord
