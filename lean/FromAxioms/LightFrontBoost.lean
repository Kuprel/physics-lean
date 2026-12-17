import FromAxioms.LightFrontBoundary

/-!
# Boosts and conjugation on scalar light-front wave functions

In rapidity coordinates a boost translates the first argument. The
reflection conjugates the wave function and reverses transverse momentum.
The half modular period interchanges a real packet and its reflection.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

section Conjugation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem star_ae (x : Lp ℂ 2 μ) : ⇑(star x) =ᵐ[μ] fun p => conj (x p) :=
  Lp.coeFn_star x

theorem star_inner (x y : Lp ℂ 2 μ) :
    ⟪star x,star y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [star_ae x,star_ae y] with p a b
  simp only [a,b,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

theorem star_norm (x : Lp ℂ 2 μ) : ‖star x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),star_inner,← norm_eq_sqrt_re_inner]

theorem star_diff (x y : Lp ℂ 2 μ) :
    star (x-y) = star x - star y := by
  apply Lp.ext
  filter_upwards [star_ae x,star_ae y,star_ae (x-y),Lp.coeFn_sub x y,
    Lp.coeFn_sub (star x) (star y)] with p a b c d e
  simp only [c,d,e,a,b,Pi.sub_apply,map_sub]

theorem star_cont : Continuous (star : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
  refine Isometry.continuous (isometry_iff_dist_eq.mpr ?_)
  intro x y
  rw [dist_eq_norm,← star_diff,star_norm,dist_eq_norm]

end Conjugation

def shift (t : ℝ) : Parameters → Parameters := Prod.map (fun s => -π*t/2+s) id

def reverse : Parameters → Parameters := Prod.map id Neg.neg

theorem shift_preserve (t : ℝ) : MeasurePreserving (shift t) volume volume :=
  (measurePreserving_add_left (volume : Measure ℝ) (-π*t/2)).prod
    (MeasurePreserving.id (volume : Measure Plane))

theorem reverse_preserve : MeasurePreserving reverse volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure Plane))

def U (t : ℝ) : One →ₗᵢ[ℂ] One :=
  Lp.compMeasurePreservingₗᵢ ℂ (shift t) (shift_preserve t)

def mirror : One →ₗᵢ[ℂ] One :=
  Lp.compMeasurePreservingₗᵢ ℂ reverse reverse_preserve

def J (x : One) : One := star (mirror x)

theorem U_ae (t : ℝ) (x : One) :
    ⇑(U t x) =ᵐ[volume] fun p => x (shift t p) :=
  Lp.coeFn_compMeasurePreserving x (shift_preserve t)

theorem mirror_ae (x : One) :
    ⇑(mirror x) =ᵐ[volume] fun p => x (reverse p) :=
  Lp.coeFn_compMeasurePreserving x reverse_preserve

theorem J_ae (x : One) : ⇑(J x) =ᵐ[volume] fun p => conj (x (reverse p)) := by
  filter_upwards [star_ae (mirror x),mirror_ae x] with p h k
  exact h.trans (congrArg _ k)

theorem U_add (s t : ℝ) (x : One) : U (s+t) x = U s (U t x) := by
  apply Lp.ext
  filter_upwards [U_ae (s+t) x,U_ae s (U t x),(shift_preserve s).quasiMeasurePreserving.ae (U_ae t x)]
    with p a b c
  rw [a,b,c]
  simp only [shift,Prod.map,id_eq]
  congr 2
  ring

@[simp] theorem U_zero (x : One) : U 0 x = x := by
  apply Lp.ext
  filter_upwards [U_ae 0 x] with p a
  simp [a,shift,Prod.map]

theorem U_move (s : ℝ) (x y : One) :
    ⟪U (-s) x,y⟫_ℂ = ⟪x,U s y⟫_ℂ := by
  rw [← (U s).inner_map_map (U (-s) x) y,← U_add,add_neg_cancel,U_zero]

theorem J_diff (x y : One) : J (x-y) = J x - J y := by
  rw [J,J,J,map_sub,star_diff]

theorem J_cont : Continuous J := star_cont.comp mirror.continuous

@[simp] theorem J_square (x : One) : J (J x) = x := by
  apply Lp.ext
  filter_upwards [J_ae (J x),reverse_preserve.quasiMeasurePreserving.ae (J_ae x)] with p a b
  rw [a,b,starRingEnd_self_apply]
  simp [reverse,Prod.map]

theorem J_inner (x y : One) : ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [J,J,star_inner,LinearIsometry.inner_map_map]

theorem J_U (t : ℝ) (x : One) : J (U t x) = U t (J x) := by
  apply Lp.ext
  filter_upwards [J_ae (U t x),reverse_preserve.quasiMeasurePreserving.ae (U_ae t x),U_ae t (J x),
    (shift_preserve t).quasiMeasurePreserving.ae (J_ae x)] with p a b c d
  rw [a,b,c,d]
  rfl

theorem U_ket_ae (t m : ℝ) (f : Test) :
    ⇑(U t (ket m f)) =ᵐ[volume] fun p => packet f (point m p) (edge t) := by
  filter_upwards [U_ae t (ket m f),(shift_preserve t).quasiMeasurePreserving.ae (ket_ae m f)] with p h k
  rw [h,k,amplitude,real_packet]
  exact congrArg (fun q => packet f q 0) (congrFun (LightFrontShell.transport m (-π*t)) p).symm

theorem U_ket (t m : ℝ) (f : Test) :
    U t (ket m f) = ket m (WedgeBoost.act (-π*t) f) := by
  apply Lp.ext
  filter_upwards [U_ket_ae t m f,ket_ae m (WedgeBoost.act (-π*t) f)] with p a b
  rw [a,b,amplitude,WedgeBoost.transport,real_packet]

def condition (d : One) := ∀ x : One,
  Boundary (fun t => ⟪x,U t d⟫_ℂ) (fun t => ⟪x,U t (J d)⟫_ℂ)

theorem condition_ket (m : ℝ) (f : Test) : condition (ket m f) := by
  intro x
  have h : Continuous (fun p : Parameters × ℂ => (point m p.1,p.2)) :=
    ((LightFrontShell.continuous m).comp continuous_fst).prodMk continuous_snd
  have e := (packet_cont f).comp h
  refine weak (b:=‖ket m f‖) (c:=‖J (ket m f)‖) (fun _ => by simp) (fun _ => by simp)
    (fun p z => packet f (point m p) z)
    e
    (fun p => (WedgeTest.regular f (shell_cone m p)).hol.differentiableOn)
    (size f) (fun p _ hz => estimate f (shell_cone m p) hz)
    (fun t => U_ket_ae t m f) ?_ x
  intro t
  rw [← J_U]
  filter_upwards [J_ae (U t (ket m f)),reverse_preserve.quasiMeasurePreserving.ae (U_ket_ae t m f)] with p a b
  rw [a,b,turn]
  exact congrArg (fun q => conj (packet f q (edge t))) (congrFun (LightFrontShell.flip m) p).symm

end
end FromAxioms.LightFront
