import FromAxioms.BondiLimit
import FromAxioms.AdSStress

/-!
# The induced metric and second fundamental form for a bulk solution

At fixed boundary (t,x) compute the geometry from the bulk metric and
its Levi-Civita connection. Use the field equations to remove radial
derivatives and replace time derivatives by space derivatives as needed.
-/

namespace FromAxioms.AdSCutoff
noncomputable section
open Curvature AdSBoundary AdSGravity BondiCutoff
open BTZ (radius reciprocal)
open Filter Topology

def ev (t x q : ℝ) : Field →ₐ[ℝ] ℝ where
  toFun a := value a ![t,q,x]
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def z (q : ℝ) := Real.exp (-q)

theorem radius_eq (t x q : ℝ) : ev t x q radius = (z q)⁻¹ := by
  change Real.exp (1*q) = _
  rw [one_mul,z,Real.exp_neg,inv_inv]

theorem reciprocal_eq (t x q : ℝ) : ev t x q reciprocal = z q := by
  change Real.exp (-1*q) = _
  rw [neg_one_mul,z]

theorem approach : Tendsto z atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
    Eventually.of_forall fun _ => Real.exp_pos _⟩

theorem constant {a : Field} (ha : D 1 a = 0) (t x q : ℝ) :
    ev t x q a = ev t x 0 a := radial_constant ha t x q 0

theorem constant_deriv {a : Field} (ha : D 1 a = 0) (i : Fin 3) :
    D 1 (D i a) = 0 := by
  rw [smoothD_commuting 3 1 i a,ha,map_zero]

variable {L : ℝ} (s : Solutions L) (t x q : ℝ)

def P := ev t x 0 s.val.1
def Q := ev t x 0 s.val.2
def U := ev t x 0 (D 0 s.val.1)
def V := ev t x 0 (D 2 s.val.1)

def metric := bulk radius s.val.1 s.val.2 L
def inverse := bulkInv radius reciprocal s.val.1 s.val.2 L
def Γ := leviCivita D (metric s) (inverse s)

def conormal := normal (P s t x) (Q s t x) L (z q)

def firstForm := restrictForm ((metric s).map (ev t x q))

def secondForm := second (conormal s t x q) (fun a => (Γ s a).map (ev t x q))

theorem first_eq (hl : L ≠ 0) :
    firstForm s t x q = h (P s t x) (Q s t x) L (z q) := by
  obtain ⟨hp,hq,_⟩ := (field_equations hl _ _).mp s.property
  funext i
  fin_cases i <;>
    simp [map_ofNat,firstForm,metric,restrictForm,h,bulk,AdSGravity.metric,BTZ.metric,
      map_smul,radius_eq,constant hp,constant hq,P,Q]

theorem inverse_eq (hl : L ≠ 0) :
    ev t x q (inverse s 1 1) =
    bulkInv (z q)⁻¹ (z q) (P s t x) (Q s t x) L 1 1 := by
  obtain ⟨hp,hq,_⟩ := (field_equations hl _ _).mp s.property
  simp [map_ofNat,inverse,bulkInv,AdSGravity.inverse,BTZ.inverse,BTZ.lapseSq,radius_eq,
    reciprocal_eq,constant hp,constant hq,P,Q]

theorem second_eq (hl : L ≠ 0) :
    secondForm s t x q = K (P s t x) (Q s t x) (U s t x) (V s t x) L (z q) := by
  obtain ⟨hp,hq,h₀,h₂⟩ := (field_equations hl _ _).mp s.property
  have e : Γ s = connection radius reciprocal s.val.1 s.val.2 D :=
    bulk_connection _ _ _ _ _ _ chart hl
  funext i
  fin_cases i <;>
    simp [map_ofNat,secondForm,conormal,e,K,second,connection,symbols,hp,hq,h₂,← h₀,
      radius_eq,reciprocal_eq,constant hp,constant hq,
      constant (constant_deriv hp 0),constant (constant_deriv hp 2),P,Q,U,V]

theorem large (hl : 0 < L) :
    ∀ᶠ y in atTop, CutoffForm.det (firstForm s t x y) < 0 ∧ 0 < conormal s t x y ∧
      (conormal s t x y)^2 * ev t x y (inverse s 1 1) = 1 := by
  filter_upwards [approach.eventually (BondiLimit.outside (P s t x) (Q s t x))] with y hy
  have hz : 0 < z y := Real.exp_pos _
  rw [first_eq _ _ _ _ hl.ne',inverse_eq _ _ _ _ hl.ne']
  exact ⟨timelike _ _ _ _ hl hy hz.ne',unit _ _ _ _ hl hy hz.ne'⟩

end
end FromAxioms.AdSCutoff
