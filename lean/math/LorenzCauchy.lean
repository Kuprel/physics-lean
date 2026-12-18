import math.GaussData
import math.GaugeChoice
import math.MaxwellClosure

/-!
# All smooth Maxwell potentials for given electric and magnetic data

Every smooth conserved current on Minkowski space has a global Lorenz
potential. With compatible initial fields fixed, the complete ambiguity
of the potential consists of gradients of free scalar waves.
-/

namespace Theory.Electrodynamics
noncomputable section
open MaxwellPotential Retarded Poynting Kirchhoff
open scoped ContDiff

def readings (A : Covector) : State := (electric (strength A), magnetic (strength A))

def exterior (A : Covector) : Two Event := fun x =>
  fderiv ℝ A x - (fderiv ℝ A x).flip

def lift (s : ℝ) (a : Event) (F : State) : Covector :=
  Retarded.project s (radial (form F.1 F.2) a)

def LorenzData (s : ℝ) (e b : Spatial) (J A : Covector) : Prop :=
  ContDiff ℝ ∞ A ∧ Lorenz A ∧ Retarded.Maxwell A J ∧
  atTime (readings A).1 s = e ∧ atTime (readings A).2 s = b

variable {A B J : Covector} {e b : Spatial} {s : ℝ} {F : State}

theorem regular_current (h : ContDiff ℝ ∞ J) : Regular (current J) :=
  fun i => (smooth_component h (axis i)).neg

theorem regular_charge (h : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (charge J) :=
  smooth_component h T

theorem readings_form (ha : ContDiff ℝ ∞ A) :
    entries (form (readings A).1 (readings A).2) = strength A := by
  have h : entries (exterior A) = strength A :=
    funext fun u => funext fun v => funext fun x => (strength_eq_curl ha x u v).symm
  have hs (x u v) : exterior A x u v = -exterior A x v u := by
    change curl A x u v = -curl A x v u
    rw [curl,curl,neg_sub]
  unfold readings
  simp only [← h,form_entries hs]

theorem readings_eq (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    readings B = readings A ↔ strength B = strength A := by
  constructor
  · intro eq
    rw [← readings_form hb,eq,readings_form ha]
  · intro eq
    rw [readings,readings,eq]

theorem lift_spec (s : ℝ) (a : Event) (h : MaxwellLaws F.1 F.2 (current J) (charge J)) :
    ContDiff ℝ ∞ (lift s a F) ∧ Lorenz (lift s a F) ∧
      Retarded.Maxwell (lift s a F) J ∧ readings (lift s a F) = F := by
  have hr := radial_strength h a
  refine ⟨project_smooth s hr.1,project_lorenz s hr.1,?_,?_⟩
  · rw [lift,Retarded.Maxwell,project_strength s hr.1]
    exact radial_maxwell h a
  · rw [lift,readings,project_strength s hr.1,hr.2,electric_form,magnetic_form]

theorem lorenz_iff (hj : ContDiff ℝ ∞ J) :
    (∃ A, ContDiff ℝ ∞ A ∧ Lorenz A ∧ Retarded.Maxwell A J) ↔ divergence J = 0 := by
  constructor
  · rintro ⟨A,ha,_,h⟩
    exact (potential_laws ha h).conserved
  · intro h
    rw [split_divergence] at h
    obtain ⟨E,B,hl⟩ := (solvable_iff (regular_current hj) (regular_charge hj)).mpr h
    obtain ⟨ha,la,ma,_⟩ := lift_spec (F := (E,B)) 0 0 hl
    exact ⟨_,ha,la,ma⟩

theorem LorenzData.fields (hj : ContDiff ℝ ∞ J) (ha : LorenzData s e b J A) :
    InitialValue s e b (current J) (charge J) (readings A) :=
  ⟨all_four (potential_laws ha.1 ha.2.2.1) hj,ha.2.2.2⟩

theorem LorenzData.classify (hj : ContDiff ℝ ∞ J) (ha : LorenzData s e b J A) (B : Covector) :
    LorenzData s e b J B ↔
      ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ wave χ = 0 ∧ B-A = fderiv ℝ χ := by
  constructor
  · intro hb
    exact (residual_iff ha.1 hb.1 ha.2.1 hb.2.1).mp ((readings_eq ha.1 hb.1).mp
      (evolution_unique (regular_current hj) (hb.fields hj) (ha.fields hj)))
  · rintro ⟨χ,hχ,hw,he⟩
    have hB : ContDiff ℝ ∞ B := by
      rw [sub_eq_iff_eq_add.mp he]
      exact (gradient_smooth hχ).add ha.1
    have hf := (gauge_iff ha.1 hB).mpr ⟨χ,hχ,he⟩
    refine ⟨hB,?_,?_,?_⟩
    · rw [← gradient_div,← he,Retarded.div_sub ha.1 hB,show divergence A = 0 from ha.2.1,
        sub_zero] at hw
      exact hw
    · rw [Retarded.Maxwell,hf]
      exact ha.2.2.1
    · rw [(readings_eq ha.1 hB).mpr hf]
      exact ha.2.2.2

theorem lorenz_cauchy (s : ℝ) (he : SmoothData e) (hb : SmoothData b) (hj : ContDiff ℝ ∞ J) :
    Compatible s e b (current J) (charge J) ↔
      ∃ A, LorenzData s e b J A ∧ ∀ B, LorenzData s e b J B ↔
        ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ wave χ = 0 ∧ B-A = fderiv ℝ χ := by
  constructor
  · intro h
    have hf := evolution he hb (regular_current hj) (regular_charge hj) h
    obtain ⟨ha,la,ma,r⟩ := lift_spec s 0 hf.1
    have hd : LorenzData s e b J (lift s 0 (evolve s e b (current J) (charge J))) :=
      ⟨ha,la,ma,by rw [r]; exact hf.2⟩
    exact ⟨_,hd,hd.classify hj⟩
  · rintro ⟨A,ha,_⟩
    exact necessary (regular_current hj) (regular_charge hj) (ha.fields hj)

end
end Theory.Electrodynamics
