import math.PalatiniVariation

/-!
# What metric geometry alone fixes in Einstein's equation

A patch consists of commuting derivations and a symmetric invertible
matrix. This includes smooth metrics of any signature. All connection
coefficients are computed from the metric. The source below is an
arbitrary tensor, with no interpretation as physical matter.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- Algebraic coordinate data. There is no connection, curvature,
source, coupling or field equation among the fields. -/
structure Patch (n : ℕ) (A : Type*) [CommRing A] [Algebra ℝ A] where
  δ : Fin n → Derivation ℝ A A
  commute : Commuting δ
  g : Mat n A
  inv : Mat n A
  symm : gᵀ = g
  right : g * inv = 1

namespace Patch
variable (P : Patch n A)

def connection := leviCivita P.δ P.g P.inv
def Ric := ricci P.δ P.connection
def R := scalar P.δ P.connection P.inv
def G := einstein P.δ P.connection P.g P.inv
def div (T : Mat n A) := divergence P.δ P.connection P.inv T
def field (Λ : A) := P.G + Λ • P.g

theorem torsion : TorsionFree P.connection :=
  leviCivita_torsion_free _ _ _ P.symm

theorem compatible : Compatible P.δ P.connection P.g :=
  leviCivita_compatible _ _ _ P.symm P.right

theorem only_connection (Γ : Conn n A) :
    TorsionFree Γ ∧ Compatible P.δ Γ P.g ↔ Γ = P.connection := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ And.intro P.torsion P.compatible⟩
  exact (exists_unique_connection _ _ _ P.symm P.right).unique h ⟨P.torsion,P.compatible⟩

theorem ric_symmetric : P.Ricᵀ = P.Ric := by
  ext i j
  exact ricci_symm _ _ _ _ P.commute P.torsion P.symm P.right P.compatible j i

theorem symmetric (Λ : A) : (P.field Λ)ᵀ = P.field Λ := by
  rw [field,transpose_add,transpose_smul,P.symm,G,
    einstein_symm _ _ _ _ P.commute P.torsion P.symm P.right P.compatible]

/-- A varying multiple of the metric contributes exactly its gradient.
No field or conservation equation is assumed. -/
theorem divergence_field (Λ : A) (d : Fin n) : P.div (P.field Λ) d = P.δ d Λ := by
  rw [div,field,G,divergence_add,connection,einstein_tensor_of_metric_conserved P.δ P.g P.inv
    P.commute P.symm P.right,zero_add]
  exact divergence_smul_metric _ _ _ _ P.symm P.right P.compatible Λ d

theorem conserved (Λ : ℝ) : P.div (P.G + Λ • P.g) = 0 := by
  funext d
  rw [← IsScalarTower.algebraMap_smul A Λ P.g]
  exact (P.divergence_field _ d).trans (Derivation.map_algebraMap _ _)

/-- Within the Ricci plus scalar times metric family, conservation
itself supplies the Einstein correction, with one constant of integration. -/
theorem classification (a : ℝ) (T : Mat n A) :
    (P.div T = 0 ∧ ∃ f : A, T = a • P.Ric + f • P.g) ↔
      ∃ b : A, (∀ i, P.δ i b = 0) ∧ T = a • P.G + b • P.g := by
  constructor
  · rintro ⟨hd,f,rfl⟩
    have h := (conserved_iff P.δ P.connection P.g P.inv P.commute P.torsion
      P.symm P.right P.compatible a f).mp (fun i => congrFun hd i)
    refine ⟨_,h,?_⟩
    rw [G,einstein,Ric,smul_sub,← smul_assoc,smul_smul,add_smul]
    rw [show a * (1 / 2 : ℝ) = a / 2 by ring]
    abel
  · rintro ⟨b,hb,rfl⟩
    constructor
    · funext d
      rw [div,divergence_add,divergence_smul_real,G,einstein_tensor_conserved _ _ _ _
        P.commute P.torsion P.symm P.right P.compatible,smul_zero,
        divergence_smul_metric _ _ _ _ P.symm P.right P.compatible,hb,add_zero]
      rfl
    · refine ⟨b - (a / 2) • P.R,?_⟩
      rw [G,einstein,Ric,R,smul_sub,← smul_assoc,smul_smul,sub_smul]
      rw [show a * (1 / 2 : ℝ) = a / 2 by ring]
      abel

/-- The equation is a relation between mathematical inputs. -/
def Equation (Λ κ : ℝ) (T : Mat n A) : Prop := P.G + Λ • P.g = κ • T

/-- The source is determined once a metric and two numbers are fixed.
In particular, conservation alone cannot select these numbers. -/
def source (Λ κ : ℝ) : Mat n A := κ⁻¹ • (P.G + Λ • P.g)

theorem equation_iff (Λ κ : ℝ) (hk : κ ≠ 0) (T : Mat n A) :
    P.Equation Λ κ T ↔ T = P.source Λ κ := by
  unfold Equation source
  constructor
  · intro e
    rw [e,inv_smul_smul₀ hk]
  · intro e
    rw [e,smul_inv_smul₀ hk]

theorem source_law (Λ κ : ℝ) (hk : κ ≠ 0) :
    ∃! T, P.Equation Λ κ T ∧ Tᵀ = T ∧ P.div T = 0 := by
  have hs : (P.G + Λ • P.g)ᵀ = P.G + Λ • P.g := by
    rw [← IsScalarTower.algebraMap_smul A Λ P.g]
    exact P.symmetric _
  refine ⟨P.source Λ κ,⟨(P.equation_iff Λ κ hk _).mpr rfl,?_,?_⟩,
    fun _ h => (P.equation_iff Λ κ hk _).mp h.1⟩
  · rw [source,transpose_smul,hs]
  · funext d
    rw [source,div,divergence_smul_real]
    change κ⁻¹ • P.div (P.G + Λ • P.g) d = 0
    rw [P.conserved,Pi.zero_apply,smul_zero]

theorem source_conserved {Λ κ : ℝ} {T : Mat n A} (hk : κ ≠ 0)
    (e : P.Equation Λ κ T) : Tᵀ = T ∧ P.div T = 0 := by
  obtain ⟨U,⟨hu,rest⟩,_⟩ := P.source_law Λ κ hk
  rwa [(P.equation_iff Λ κ hk T).mp e,← (P.equation_iff Λ κ hk U).mp hu]

/-- A proposed variable coefficient is constant exactly when the right
side is conserved, provided the coupling is nonzero. -/
theorem constant_iff {b : A} {κ : ℝ} {T : Mat n A} (hk : κ ≠ 0)
    (e : P.field b = κ • T) :
    (∀ d, P.δ d b = 0) ↔ P.div T = 0 := by
  have rate (d : Fin n) : P.δ d b = κ • P.div T d := by
    rw [← P.divergence_field,e,div,divergence_smul_real]
    rfl
  simp only [rate,smul_eq_zero,hk,false_or,funext_iff,Pi.zero_apply]

end Patch

def smooth (g gi : Mat n (SmoothFn n)) (hg : gᵀ = g) (hi : g * gi = 1) : Patch n (SmoothFn n) :=
  ⟨smoothD n,smoothD_commuting n,g,gi,hg,hi⟩

/-- On the whole smooth coordinate space the coefficient is a genuine
real number. This equivalence is independent of a choice of source. -/
theorem smooth_cosmological_term (g gi : Mat n (SmoothFn n))
    (hg : gᵀ = g) (hi : g * gi = 1) (b : SmoothFn n) :
    let P := smooth g gi hg hi
    P.div (P.field b) = 0 ↔ ∃ r : ℝ, b = algebraMap ℝ (SmoothFn n) r := by
  dsimp only
  simp only [funext_iff,Patch.divergence_field,Pi.zero_apply]
  exact ⟨smooth_constant b,by rintro ⟨r,rfl⟩ i; exact Derivation.map_algebraMap _ _⟩

end
end Theory.EinsteinGeometry
