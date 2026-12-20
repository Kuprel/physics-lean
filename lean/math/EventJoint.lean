import math.EventHessian

/-!
# Intrinsic metric from a jointly smooth table

Symmetry, a zero diagonal and joint second differentiability at the
diagonal give all signed directional limits. Polarization is exactly
minus one half the mixed derivative. This also explains why a regular
metric prevents all landmarks from missing a nonzero direction.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} {D : Table E} {p : E} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Balanced (D : Table E) : Prop where
  symm : ∀ a b, D a b = D b a
  zero : ∀ a, D a a = 0

theorem balanced (P : Table E) : Balanced (contrast P) :=
  ⟨contrast_symm P,contrast_self P⟩

def Joint (D : Table E) (p : E) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c b : X → E) (x : X), c x = p → b x = p → Plot D c x → Plot D b x →
      ContDiffAt ℝ 2 (fun t => D (c t) (b t)) x

namespace Patch
variable (C : Patch D p V)

def kernel (x : V × V) := D (C.write x.1) (C.write x.2)

def origin : V × V := (C.read p,C.read p)

theorem joint_iff : Joint D p ↔ ContDiffAt ℝ 2 C.kernel C.origin := by
  constructor
  · intro h
    exact h (C.write ∘ Prod.fst) (C.write ∘ Prod.snd) C.origin C.base C.base
      (Plot.comp (f := Prod.fst) (y := C.origin) C.plot contDiffAt_fst)
      (Plot.comp (f := Prod.snd) (y := C.origin) C.plot contDiffAt_snd)
  · intro h X _ _ c b x ec eb sc sb
    obtain ⟨tc,hc⟩ := (C.test ec).mp sc
    obtain ⟨tb,hb⟩ := (C.test eb).mp sb
    have m : ContDiffAt ℝ 2 C.kernel ((C.read ∘ c) x,(C.read ∘ b) x) := by
      rw [Function.comp_apply,Function.comp_apply,ec,eb]
      exact h
    apply (m.comp (f := fun t => ((C.read ∘ c) t,(C.read ∘ b) t)) x ((hc.prodMk hb).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)))).congr_of_eventuallyEq
    filter_upwards [tc.eventually C.left,tb.eventually C.left] with t l r
    exact congrArg₂ D l.symm r.symm

def second (v w : V) := Hessian C.kernel C.origin (v,0) (w,0)

theorem second_symm (a : Joint D p) (v w : V) : C.second v w = C.second w v :=
  (((C.joint_iff.mp a).isSymmSndFDerivAt (by simp)).eq _ _)

theorem diagonal_zero (b : Balanced D) (x : V) (d : DifferentiableAt ℝ C.kernel (x,x)) :
    fderiv ℝ C.kernel (x,x) = 0 :=
  stationary_diagonal (fun _ _ => b.symm _ _) (fun _ => b.zero _) d

theorem hessian_gives (b : Balanced D) (a : Joint D p) :
    C.Gives (fun v => C.second v v / 2) := by
  intro c
  let u := fun t => ((C.read ∘ c.run) t,C.read p)
  have path := (C.path_rate c).prodMk (hasDerivAt_const 0 (C.read p))
  have vel : deriv u 0 = (C.vector c,0) := path.deriv
  have at0 : u 0 = C.origin := by simp [u,c.through,origin]
  have s : ContDiffAt ℝ 2 C.kernel (u 0) := at0.symm ▸ C.joint_iff.mp a
  have d : ContDiffAt ℝ 2 u 0 :=
    ((C.smooth _ _ c.through c.plot).prodMk contDiffAt_const).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have z : fderiv ℝ C.kernel (u 0) = 0 := by
    rw [at0]
    exact C.diagonal_zero b _ ((C.joint_iff.mp a).differentiableAt (by norm_num))
  have y : C.kernel (u 0) = 0 := by rw [at0]; exact b.zero _
  have hl := second_limit s d y z
  rw [vel,at0] at hl
  apply hl.congr'
  have t : Tendsto c.run (𝓝[≠] 0) (near D p) := by
    simpa only [c.through] using c.plot.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [t.eventually C.left] with r hr
  change D (C.write (C.read (c.run r))) (C.write (C.read p)) / r^2 = _
  change C.write (C.read (c.run r)) = c.run r at hr
  rw [hr,C.base]

include C in
theorem regular_of_joint (b : Balanced D) (a : Joint D p) : Regular D p :=
  (C.hessian_gives b a).regular

theorem pair_eq (b : Balanced D) (a : Joint D p) (r : Regular D p) (v w : V) :
    r.pair (C.tangentEquiv v) (C.tangentEquiv w) = C.second v w / 2 := by
  have h := C.hessian_gives b a
  rw [Regular.pair,← map_add,h.square,h.square,h.square]
  have sum : C.second (v+w) (v+w) =
      C.second v v + C.second v w + (C.second w v + C.second w w) := by
    unfold second
    rw [show (v+w,(0:V)) = (v,0)+(w,0) by simp]
    simp only [map_add,add_apply]
    ring
  rw [sum,C.second_symm a w v]
  ring

theorem mixed (b : Balanced D) (a : Joint D p) (v w : V) :
    C.second v w = -Hessian C.kernel C.origin (0,v) (w,0) := by
  have s := C.joint_iff.mp a
  let diag := fun x : V => (x,x)
  have e : (fderiv ℝ C.kernel) ∘ diag =ᶠ[𝓝 (C.read p)] fun _ => 0 := by
    have t : Tendsto diag (𝓝 (C.read p)) (𝓝 C.origin) := tendsto_id.prodMk_nhds tendsto_id
    filter_upwards [t.eventually (s.eventually (by simp))] with x hx
    exact C.diagonal_zero b x (hx.differentiableAt (by norm_num))
  have h := ((s.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have f := (h.comp (f := diag) (C.read p) ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_id _))).fderiv
  rw [e.fderiv_eq,fderiv_const_apply] at f
  have z : Hessian C.kernel C.origin (v,v) (w,0) = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun f.symm v) (w,0)
  rw [show (v,v) = (v,0)+(0,v) by simp,map_add,add_apply] at z
  exact eq_neg_of_add_eq_zero_left z

end Patch
end
end Theory.EventGeometry
