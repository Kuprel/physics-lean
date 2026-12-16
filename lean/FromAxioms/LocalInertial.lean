import FromAxioms.MaxwellCovariance

/-!
# What a freely falling frame measures at one event

Extend an orthonormal frame by an affine formula in coordinates. The
extension is parallel at the event. Only the value and first derivatives
are used. There is no claim of a parallel frame throughout a curved patch.
-/
namespace FromAxioms.LocalInertial
noncomputable section
open Matrix CoordinateChange Maxwell Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (δ : Fin 4 → Derivation ℝ A A) (p : A →ₐ[ℝ] ℝ) (x : Fin 4 → A)
  (Γ : Fin 4 → Mat 4 A) (E : Mat 4 ℝ) (F : Mat 4 A)

def constMat (M : Mat 4 ℝ) : Mat 4 A := M.map (algebraMap ℝ A)

def affine (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ) : Mat 4 A :=
  constMat M + ∑ i, (x i - algebraMap ℝ A (p (x i))) • constMat (N i)

theorem value (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ) :
    p.mapMatrix (affine p x M N) = M := by
  ext a b
  simp [affine,constMat,AlgHom.mapMatrix_apply,Matrix.sum_apply]

def Coordinates := ∀ i j, δ i (x j) = if i = j then 1 else 0

theorem slope (hx : Coordinates δ x) (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ) (i : Fin 4) :
    p.mapMatrix (dMat (δ i) (affine p x M N)) = N i := by
  ext a b
  simp [affine,constMat,AlgHom.mapMatrix_apply,Matrix.sum_apply,Derivation.leibniz,
    hx i]

def frame := affine p x E (fun i => -(p.mapMatrix (Γ i) * E))

def components (e : Mat 4 A) := eᵀ * F * e

theorem reading :
    p.mapMatrix (components F (frame p x Γ E)) = Eᵀ * p.mapMatrix F * E := by
  simp only [components,frame,map_mul,AlgHom.mapMatrix_apply,transpose_map]
  exact congrArg (fun Z => Zᵀ * p.mapMatrix F * Z) (value p x E _)

theorem parallel (hx : Coordinates δ x) (i : Fin 4) :
    p.mapMatrix (dMat (δ i) (components F (frame p x Γ E))) =
      Eᵀ * p.mapMatrix (nablaLow δ Γ i F) * E := by
  have ht (M : Mat 4 A) : p.mapMatrix Mᵀ = (p.mapMatrix M)ᵀ := rfl
  simp only [components,frame,dMat_mul,dMat_transpose,map_add,map_mul,ht,
    slope δ p x hx,value,nablaLow,map_sub,transpose_neg,transpose_mul]
  noncomm_ring

def jet (e : Mat 4 A) (a : Fin 4) : Mat 4 ℝ :=
  ∑ i, E i a • p.mapMatrix (dMat (δ i) (components F e))

theorem inertial (hx : Coordinates δ x) {g : Mat 4 A} (hc : Compatible δ Γ g)
    (he : Eᵀ * p.mapMatrix g * E = flat) :
    p.mapMatrix (components g (frame p x Γ E)) = flat ∧
    jet δ p E g (frame p x Γ E) = 0 := by
  refine ⟨(reading ..).trans he,?_⟩
  funext a
  simp [jet,parallel δ p x Γ E _ hx,nablaLow_metric δ Γ g hc]

/-- The orthonormality condition fixes the inverse metric and ensures that
the frame readings determine a covector. -/
theorem dual {g q : Mat 4 A} (hi : g*q = 1)
    (he : Eᵀ * p.mapMatrix g * E = flat) :
    p.mapMatrix q = E * flat * Eᵀ ∧ ∃ L, E * L = 1 := by
  let L := flat * (Eᵀ * p.mapMatrix g)
  have hl : L * E = 1 := by rw [show L = _ from rfl,Matrix.mul_assoc,he,flat_mul_flat]
  have hr : E * L = 1 := mul_eq_one_comm.mp hl
  have hq : p.mapMatrix g * p.mapMatrix q = 1 := by rw [← map_mul,hi,map_one]
  refine ⟨?_,L,hr⟩
  calc
    _ = E * L * p.mapMatrix q := by rw [hr,Matrix.one_mul]
    _ = _ := by simp only [L,Matrix.mul_assoc,hq,Matrix.mul_one]

def source (N : Fin 4 → Mat 4 ℝ) (b : Fin 4) := ∑ a, Forces.sgn a * N a a b

def read (j : Fin 4 → A) (d : Fin 4) := ∑ b, E b d * p (j b)

theorem rotateSum (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ i, ∑ b, f a i b = ∑ i, ∑ b, ∑ a, f a i b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem weights (b i : Fin 4) :
    (E * (flat : Mat 4 ℝ) * Eᵀ) b i =
    ∑ a, E b a * Forces.sgn a * E i a := by
  simp [Matrix.mul_apply,flat_apply,Forces.eta]

theorem measured (hx : Coordinates δ x) {g q : Mat 4 A} (hi : g*q = 1)
    (he : Eᵀ * p.mapMatrix g * E = flat) :
    source (jet δ p E F (frame p x Γ E)) = read p E (current δ Γ q F) := by
  let N (i : Fin 4) := p.mapMatrix (nablaLow δ Γ i F)
  funext d
  calc
    _ = ∑ a, ∑ i, ∑ b, E b a * Forces.sgn a * E i a * (N i * E) b d := by
      simp only [source,jet,parallel δ p x Γ E _ hx,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,Finset.mul_sum,Matrix.mul_assoc]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [transpose_apply]; unfold N; ring
    _ = ∑ i, ∑ b, p (q b i) * (N i * E) b d := by
      rw [rotateSum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      change _ = p.mapMatrix q b i * _
      rw [(dual p E hi he).1,weights,Finset.sum_mul]
    _ = _ := by
      simp only [N,Matrix.mul_apply,read,current,divergence,map_sum,map_mul,Finset.mul_sum,
        AlgHom.mapMatrix_apply,Matrix.map_apply]
      rw [rotateSum,Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem determines {g q : Mat 4 A} (hi : g*q = 1) (he : Eᵀ * p.mapMatrix g * E = flat)
    {j k : Fin 4 → A} (h : read p E j = read p E k) : p ∘ j = p ∘ k := by
  obtain ⟨L,hl⟩ := (dual p E hi he).2
  change Eᵀ *ᵥ (p ∘ j) = Eᵀ *ᵥ (p ∘ k) at h
  have hh := congrArg (Lᵀ *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec,← transpose_mul,hl,transpose_one,one_mulVec] using hh

theorem skew (e : Mat 4 A) (hf : Fᵀ = -F) :
    (p.mapMatrix (components F e))ᵀ = -p.mapMatrix (components F e) ∧
    ∀ i, (jet δ p E F e i)ᵀ = -jet δ p E F e i := by
  have h : (components F e)ᵀ = -components F e := by
    simp [components,transpose_mul,hf,Matrix.mul_assoc]
  have ht (M : Mat 4 A) : (p.mapMatrix M)ᵀ = p.mapMatrix Mᵀ := rfl
  simp only [ht,h,map_neg,jet,transpose_sum,transpose_smul,← dMat_transpose,dMat_neg,
    smul_neg,Finset.sum_neg_distrib,and_self,forall_const]

/-- A universal response to the values and first derivatives of the metric
and field, in that order. In particular there is no second metric derivative,
independent curvature argument, extra background or dependence on history. -/
abbrev Law := Mat 4 ℝ → (Fin 4 → Mat 4 ℝ) → Mat 4 ℝ → (Fin 4 → Mat 4 ℝ) → Fin 4 → ℝ

def localValue (g : Mat 4 A) (R : Law) :=
  let e := frame p x Γ E
  R (p.mapMatrix (components g e)) (jet δ p E g e)
    (p.mapMatrix (components F e)) (jet δ p E F e)

/-- Flat calibration on affine two-forms only. These trials test the
differential operator before imposing equations of motion. -/
def Calibrated (R : Law) : Prop :=
  ∀ M N, Mᵀ = -M → (∀ i, (N i)ᵀ = -N i) →
    R flat 0 (p.mapMatrix (affine p x M N))
      (fun i => p.mapMatrix (dMat (δ i) (affine p x M N))) = source N

/-- Local inertial laws determine the curved source equation. The locality
and universality input is the use of the same first-order law `R` here and
in the flat calibrations. -/
theorem extension (hx : Coordinates δ x) {g q : Mat 4 A} (hi : g*q = 1)
    (hc : Compatible δ Γ g) (he : Eᵀ * p.mapMatrix g * E = flat)
    (hf : Fᵀ = -F) (R : Law) (trials : Calibrated δ p x R) (j : Fin 4 → A) :
    localValue δ p x Γ E F g R = read p E j ↔ p ∘ current δ Γ q F = p ∘ j := by
  obtain ⟨hm,hd⟩ := inertial δ p x Γ E hx hc he
  obtain ⟨hf',hn⟩ := skew δ p E F (frame p x Γ E) hf
  have h := trials _ _ hf' hn
  simp only [value,slope δ p x hx] at h
  simp only [localValue,hm,hd,h,measured δ p x Γ E F hx hi he]
  refine ⟨determines p E hi he,fun e => ?_⟩
  funext d
  exact Finset.sum_congr rfl fun i _ => congrArg (E i d * ·) (congrFun e i)

end
end FromAxioms.LocalInertial
