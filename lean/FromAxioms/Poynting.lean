import FromAxioms.RetardedMaxwell

/-!
# Electromagnetic energy on a finite spatial region

Use physical time, electric permittivity ε and magnetic permeability μ.
The two curl equations suffice for the local balance law.
-/
namespace FromAxioms.Poynting
noncomputable section
open MaxwellPotential Retarded MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Field := Fin 3 → Event → ℝ
def axis (i : Fin 3) : Event := (0,Pi.single i 1)
def rot (E : Field) (i : Fin 3) (x : Event) :=
  dir (axis (i+1)) (E (i+2)) x - dir (axis (i+2)) (E (i+1)) x
def energy (ε μ : ℝ) (E B : Field) (x : Event) :=
  ∑ i, (ε/2 * (E i x)^2 + μ⁻¹/2 * (B i x)^2)
def work (J E : Field) (x : Event) := ∑ i, J i x * E i x
def flow (μ : ℝ) (E B : Field) (i : Fin 3) (x : Event) :=
  μ⁻¹ * (E (i+1) x * B (i+2) x - E (i+2) x * B (i+1) x)

structure Equations (ε μ : ℝ) (E B J : Field) : Prop where
  e : ∀ i, ContDiff ℝ ∞ (E i)
  b : ∀ i, ContDiff ℝ ∞ (B i)
  j : ∀ i, Continuous (J i)
  faraday : ∀ x i, dir T (B i) x = -rot E i x
  ampere : ∀ x i, ε * dir T (E i) x = μ⁻¹ * rot B i x - J i x

variable {ε μ : ℝ} {E B J : Field}

theorem energy_smooth (h : Equations ε μ E B J) : ContDiff ℝ ∞ (energy ε μ E B) := by
  unfold energy
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul ((h.e i).pow 2)).add (contDiff_const.mul ((h.b i).pow 2))

theorem flow_smooth (h : Equations ε μ E B J) (i : Fin 3) :
    ContDiff ℝ ∞ (flow μ E B i) :=
  contDiff_const.mul (((h.e _).mul (h.b _)).sub ((h.e _).mul (h.b _)))

theorem flow_deriv (h : Equations ε μ E B J) (x : Event) (i : Fin 3) :
    dir (axis i) (flow μ E B i) x =
    μ⁻¹ * ((dir (axis i) (E (i+1)) x * B (i+2) x + E (i+1) x * dir (axis i) (B (i+2)) x) -
      (dir (axis i) (E (i+2)) x * B (i+1) x + E (i+2) x * dir (axis i) (B (i+1)) x)) := by
  have he i := ((h.e i).differentiable (by simp) x).hasFDerivAt
  have hb i := ((h.b i).differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (flow μ E B i) _ x :=
    (((he (i+1)).mul (hb (i+2))).sub ((he (i+2)).mul (hb (i+1)))).const_mul _
  simp only [dir,hd.fderiv,smul_apply,smul_eq_mul,sub_apply,add_apply]
  ring


theorem energy_deriv (h : Equations ε μ E B J) (x : Event) :
    dir T (energy ε μ E B) x =
      ∑ i, ((μ⁻¹ * rot B i x - J i x) * E i x - μ⁻¹ * rot E i x * B i x) := by
  have he i := ((h.e i).differentiable (by simp) x).hasFDerivAt
  have hb i := ((h.b i).differentiable (by simp) x).hasFDerivAt
  let U := fun i y => ε/2 * (E i y)^2 + μ⁻¹/2 * (B i y)^2
  have hu (i) : HasFDerivAt (U i) _ x :=
    (((he i).pow 2).const_mul (ε/2)).add (((hb i).pow 2).const_mul (μ⁻¹/2))
  have hd := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hu i)
  rw [show (∑ i, U i) = energy ε μ E B from by ext y; simp [energy,U]] at hd
  rw [dir,hd.fderiv,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h.ampere x i,← neg_eq_iff_eq_neg.mpr (h.faraday x i)]
  simp only [dir,smul_apply,add_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem local_balance (h : Equations ε μ E B J) (x : Event) :
    dir T (energy ε μ E B) x = -work J E x - ∑ i, dir (axis i) (flow μ E B i) x := by
  rw [energy_deriv h]
  simp only [flow_deriv h,rot,work,Fin.sum_univ_three]
  norm_num [show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1 = 0 from rfl,show (1:Fin 3)+2 = 0 from rfl,
    show (2:Fin 3)+2 = 1 from rfl]
  ring


abbrev Spatial := Fin 3 → Space → ℝ

def spatialDiv (S : Spatial) (y : Space) :=
  ∑ i, fderiv ℝ (S i) y (Pi.single i 1)

/-- The geometric input for an arbitrary volume. The boundary functional
integrates outward normal flux and is independent of the fields. -/
structure Region where
  V : Set Space
  compact : IsCompact V
  outward : Spatial → ℝ
  gauss : ∀ S, (∀ i, ContDiff ℝ ∞ (S i)) → (∫ y in V, spatialDiv S y) = outward S

def faces (l u : Space) (S : Spatial) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (l ∘ i.succAbove) (u ∘ i.succAbove), S i (i.insertNth (u i) y)) -
     ∫ y in Icc (l ∘ i.succAbove) (u ∘ i.succAbove), S i (i.insertNth (l i) y))

/-- For every rectangular box, the geometric identity follows from
the divergence theorem, with the six face integrals explicit. -/
def box (l u : Space) (hle : l ≤ u) : Region where
  V := Icc l u
  compact := isCompact_Icc
  outward := faces l u
  gauss S hs := by
    have hc : Continuous (spatialDiv S) := continuous_finsetSum _ fun i _ =>
      ((hs i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_divergence_of_hasFDerivAt_off_countable' l u hle S (fun i => fderiv ℝ (S i))
      ∅ countable_empty (fun i => (hs i).continuous.continuousOn)
      (fun x _ i => ((hs i).differentiable (by simp) x).hasFDerivAt)
      (hc.continuousOn.integrableOn_compact isCompact_Icc)

def atTime (S : Field) (t : ℝ) : Spatial := fun i y => S i (t,y)

theorem space_deriv {S : Field} (hs : ∀ i, ContDiff ℝ ∞ (S i)) (t : ℝ) (y : Space) :
    spatialDiv (atTime S t) y = ∑ i, dir (axis i) (S i) (t,y) := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : HasFDerivAt (fun z : Space => (t,z)) (ContinuousLinearMap.inr ℝ ℝ Space) y :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt (atTime S t i) _ y :=
    ((hs i).differentiable (by simp) (t,y)).hasFDerivAt.comp y hi
  rw [hd.fderiv]
  rfl

theorem rate {u : Event → ℝ} (hu : ContDiff ℝ ∞ u) (V : Region) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in V.V, u (s,y)) (∫ y in V.V, dir T u (t,y)) t := by
  have hd := (under_integral (μ := volume) (H := u) isOpen_univ V.compact
    (fun _ _ _ _ => hu.contDiffAt) (mem_univ t)).hasDerivAt
  have hi : IntegrableOn (fun y => dx u (t,y)) V.V volume :=
    slice_int (H := dx u) V.compact (fun _ _ => dx_smooth hu.contDiffAt)
  rw [ContinuousLinearMap.integral_apply hi] at hd
  exact hd

theorem poynting (h : Equations ε μ E B J) (V : Region) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in V.V, energy ε μ E B (s,y))
      (-(∫ y in V.V, work J E (t,y)) - V.outward (atTime (flow μ E B) t)) t := by
  have hw : Continuous (fun y : Space => work J E (t,y)) :=
    (continuous_finsetSum _ (fun i _ => (h.j i).mul (h.e i).continuous)).comp
      (continuous_const.prodMk continuous_id)
  have hs (i) : ContDiff ℝ ∞ (atTime (flow μ E B) t i) :=
    (flow_smooth h i).comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (spatialDiv (atTime (flow μ E B) t)) := continuous_finsetSum _ fun i _ =>
    ((hs i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd := rate (energy_smooth h) V t
  simp_rw [local_balance h,← space_deriv (flow_smooth h) t] at hd
  rw [integral_sub (f := fun y => -work J E (t,y)) (hw.neg.continuousOn.integrableOn_compact V.compact)
    (hc.continuousOn.integrableOn_compact V.compact),integral_neg,V.gauss _ hs] at hd
  exact hd


end
end FromAxioms.Poynting
