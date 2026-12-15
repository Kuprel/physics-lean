import FromAxioms.Horizon

/-!
# Algebraic shape, not Lovelock's theorem

This file does not discharge the `einstein` box. `CurvatureLaw` assumes affinity
in the curvature, and that four-dimensional step is not scheduled. `IsotropicAtEta`
assumes the form `a Ric + b R g + λ g` at `eta` on every curvature array, which is
stronger than equivariance on algebraic curvatures. Transport carries that form to
every Lorentzian metric. It does not classify linear equivariant maps.

Proved here:

* a Lorentz-invariant constant tensor is a real multiple of `eta`
* `a Ric + b R g + λ g` is a `CurvatureLaw`
* a `CurvatureLaw` that already has that form at `eta` has it at every
  Lorentzian metric

`PointwiseLaw` and `IdenticallyConserved` are not hypotheses of this file.
-/

namespace Scratch.Einstein.Isotropic

open Finset

abbrev Ten := Fin 4 → Fin 4 → ℝ

abbrev Curv := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def matMul (A B : Ten) : Ten :=
  let Am : Mat := A
  let Bm : Mat := B
  Am * Bm

def matOne : Ten :=
  let I : Mat := 1
  I

def matTrans (A : Ten) : Ten :=
  let Am : Mat := A
  Matrix.transpose Am

noncomputable def matInv (A : Ten) : Ten :=
  @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv A

theorem matMul_apply (A B : Ten) (i j : Fin 4) :
    matMul A B i j = ∑ k, A i k * B k j := by
  let Am : Mat := A
  let Bm : Mat := B
  change (Am * Bm) i j = ∑ k, Am i k * Bm k j
  exact Matrix.mul_apply (M := Am) (N := Bm)

theorem matOne_apply (i j : Fin 4) :
    matOne i j = if i = j then 1 else 0 := by
  let I : Mat := 1
  change I i j = if i = j then 1 else 0
  exact Matrix.one_apply

theorem matTrans_apply (A : Ten) (i j : Fin 4) : matTrans A i j = A j i := by
  let Am : Mat := A
  change Matrix.transpose Am i j = Am j i
  exact Matrix.transpose_apply Am i j

theorem matMul_assoc (A B C : Ten) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  let Am : Mat := A
  let Bm : Mat := B
  let Cm : Mat := C
  change (Am * Bm) * Cm = Am * (Bm * Cm)
  exact Matrix.mul_assoc Am Bm Cm

theorem matMul_one_left (A : Ten) : matMul matOne A = A := by
  let I : Mat := 1
  let Am : Mat := A
  change I * Am = Am
  exact Matrix.one_mul Am

theorem matMul_one_right (A : Ten) : matMul A matOne = A := by
  let Am : Mat := A
  let I : Mat := 1
  change Am * I = Am
  exact Matrix.mul_one Am

theorem matTrans_one : matTrans matOne = matOne := by
  let I : Mat := 1
  change Matrix.transpose I = I
  exact Matrix.transpose_one

theorem matTrans_trans (A : Ten) : matTrans (matTrans A) = A := by
  let Am : Mat := A
  change Matrix.transpose (Matrix.transpose Am) = Am
  exact Matrix.transpose_transpose Am

theorem matTrans_mul (A B : Ten) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  let Am : Mat := A
  let Bm : Mat := B
  change Matrix.transpose (Am * Bm) =
    Matrix.transpose Bm * Matrix.transpose Am
  exact Matrix.transpose_mul Am Bm

theorem matMul_eq_one_comm (A B : Ten) :
    matMul A B = matOne ↔ matMul B A = matOne := by
  let Am : Mat := A
  let Bm : Mat := B
  change Am * Bm = 1 ↔ Bm * Am = 1
  exact mul_eq_one_comm (a := Am) (b := Bm)

theorem matMul_add_right (A B C : Ten) :
    matMul A (B + C) = matMul A B + matMul A C := by
  let Am : Mat := A
  let Bm : Mat := B
  let Cm : Mat := C
  change Am * (Bm + Cm) = Am * Bm + Am * Cm
  exact Matrix.mul_add Am Bm Cm

theorem matMul_add_left (A B C : Ten) :
    matMul (A + B) C = matMul A C + matMul B C := by
  let Am : Mat := A
  let Bm : Mat := B
  let Cm : Mat := C
  change (Am + Bm) * Cm = Am * Cm + Bm * Cm
  exact Matrix.add_mul Am Bm Cm

theorem matMul_smul_right (A : Ten) (r : ℝ) (B : Ten) :
    matMul A (r • B) = r • matMul A B := by
  let Am : Mat := A
  let Bm : Mat := B
  change Am * (r • Bm) = r • (Am * Bm)
  exact Matrix.mul_smul Am r Bm

theorem matMul_smul_left (r : ℝ) (A B : Ten) :
    matMul (r • A) B = r • matMul A B := by
  let Am : Mat := A
  let Bm : Mat := B
  change (r • Am) * Bm = r • (Am * Bm)
  exact Matrix.smul_mul r Am Bm

theorem matMul_zero_right (A : Ten) : matMul A 0 = 0 := by
  let Am : Mat := A
  change Am * (0 : Mat) = 0
  exact Matrix.mul_zero Am

theorem matMul_zero_left (A : Ten) : matMul 0 A = 0 := by
  let Am : Mat := A
  change (0 : Mat) * Am = 0
  exact Matrix.zero_mul Am

theorem matMul_smul_mid (A B : Ten) (r : ℝ) (M : Ten) :
    matMul (matMul A (r • M)) B = r • matMul (matMul A M) B := by
  rw [matMul_smul_right, matMul_smul_left]

theorem matMul_sum_mid {ι : Type*} [DecidableEq ι] (A B : Ten) (s : Finset ι)
    (M : ι → Ten) :
    matMul (matMul A (∑ i ∈ s, M i)) B =
      ∑ i ∈ s, matMul (matMul A (M i)) B := by
  induction s using Finset.induction with
  | empty =>
      rw [sum_empty, sum_empty, matMul_zero_right, matMul_zero_left]
  | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, matMul_add_right, matMul_add_left, ih]

def etaT : Ten := FromAxioms.Horizon.eta

theorem eta_off {i j : Fin 4} (hij : i ≠ j) : etaT i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [etaT, FromAxioms.Horizon.eta] at hij ⊢

theorem eta_diag (i : Fin 4) :
    etaT i i = if i = 0 then -1 else 1 := by
  fin_cases i <;> simp [etaT, FromAxioms.Horizon.eta]

def diagSigns (e : Fin 4 → ℝ) : Ten :=
  fun i j => if i = j then e i else 0

theorem diag_conj_entry (e : Fin 4 → ℝ) (C : Ten) (i j : Fin 4) :
    matMul (matMul (matTrans (diagSigns e)) C) (diagSigns e) i j =
      e i * C i j * e j := by
  rw [matMul_apply]
  have houter :
      ∑ p, matMul (matTrans (diagSigns e)) C i p * diagSigns e p j =
        matMul (matTrans (diagSigns e)) C i j * diagSigns e j j := by
    apply sum_eq_single_of_mem j (mem_univ j)
    intro p _ hp
    simp [diagSigns, hp]
  rw [houter, matMul_apply]
  have hinner :
      ∑ k, matTrans (diagSigns e) i k * C k j =
        matTrans (diagSigns e) i i * C i j := by
    apply sum_eq_single_of_mem i (mem_univ i)
    intro k _ hk
    simp [matTrans_apply, diagSigns, hk]
  rw [hinner]
  simp [matTrans_apply, diagSigns]

theorem diagSigns_preserves (e : Fin 4 → ℝ) (he : ∀ k, e k ^ 2 = 1) :
    matMul (matMul (matTrans (diagSigns e)) etaT) (diagSigns e) = etaT := by
  ext i j
  rw [diag_conj_entry]
  by_cases hij : i = j
  · subst hij
    have hmul : e i * etaT i i * e i = etaT i i * (e i * e i) := by ring
    rw [hmul, ← sq, he i, mul_one]
  · rw [eta_off hij, mul_zero, zero_mul]

theorem conj_diagonal (B C : Ten) (hC : ∀ i j, i ≠ j → C i j = 0)
    (i j : Fin 4) :
    matMul (matMul (matTrans B) C) B i j =
      ∑ k, B k i * C k k * B k j := by
  simp_rw [matMul_apply, matTrans_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  apply sum_eq_single_of_mem k (mem_univ k)
  intro p _ hpk
  rw [hC k p (Ne.symm hpk)]
  simp

def eTime : Fin 4 → ℝ := fun i => if i = 0 then -1 else 1

theorem eTime_sq (k : Fin 4) : eTime k ^ 2 = 1 := by
  fin_cases k <;> simp [eTime]

def eAxis (a : Fin 4) : Fin 4 → ℝ := fun i => if i = a then -1 else 1

theorem eAxis_sq (a k : Fin 4) : eAxis a k ^ 2 = 1 := by
  by_cases h : k = a <;> simp [eAxis, h]

theorem eTime_prod_time (j : Fin 4) (hj : j ≠ 0) : eTime 0 * eTime j = -1 := by
  simp [eTime, hj]

theorem eAxis_prod (i j : Fin 4) (hne : i ≠ j) :
    eAxis i i * eAxis i j = -1 := by
  unfold eAxis
  rw [if_pos rfl, if_neg (Ne.symm hne)]
  norm_num

def swap12 : Ten := fun i j =>
  if i = 0 ∧ j = 0 then 1
  else if i = 3 ∧ j = 3 then 1
  else if i = 1 ∧ j = 2 then 1
  else if i = 2 ∧ j = 1 then 1
  else 0

def swap13 : Ten := fun i j =>
  if i = 0 ∧ j = 0 then 1
  else if i = 2 ∧ j = 2 then 1
  else if i = 1 ∧ j = 3 then 1
  else if i = 3 ∧ j = 1 then 1
  else 0

noncomputable def boost01 : Ten := fun i j =>
  if i = 0 ∧ j = 0 then (5 : ℝ) / 4
  else if i = 1 ∧ j = 1 then (5 : ℝ) / 4
  else if i = 0 ∧ j = 1 then (3 : ℝ) / 4
  else if i = 1 ∧ j = 0 then (3 : ℝ) / 4
  else if i = j then 1
  else 0

theorem swap12_preserves :
    matMul (matMul (matTrans swap12) etaT) swap12 = etaT := by
  ext i j
  rw [conj_diagonal swap12 etaT (fun p q hpq => eta_off hpq)]
  fin_cases i <;> fin_cases j <;>
    simp [swap12, etaT, FromAxioms.Horizon.eta]

theorem swap13_preserves :
    matMul (matMul (matTrans swap13) etaT) swap13 = etaT := by
  ext i j
  rw [conj_diagonal swap13 etaT (fun p q hpq => eta_off hpq)]
  fin_cases i <;> fin_cases j <;>
    simp [swap13, etaT, FromAxioms.Horizon.eta]

theorem boost01_preserves :
    matMul (matMul (matTrans boost01) etaT) boost01 = etaT := by
  ext i j
  rw [conj_diagonal boost01 etaT (fun p q hpq => eta_off hpq)]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, boost01, etaT, FromAxioms.Horizon.eta] <;> norm_num

theorem sign_kills (C : Ten)
    (h : ∀ Λ, matMul (matMul (matTrans Λ) etaT) Λ = etaT →
      matMul (matMul (matTrans Λ) C) Λ = C)
    (e : Fin 4 → ℝ) (he : ∀ k, e k ^ 2 = 1) (i j : Fin 4)
    (hij : e i * e j = -1) : C i j = 0 := by
  have hC := h (diagSigns e) (diagSigns_preserves e he)
  have hentry := congr_fun (congr_fun hC i) j
  rw [diag_conj_entry] at hentry
  have hneg : e i * C i j * e j = -C i j := by
    calc
      e i * C i j * e j = C i j * (e i * e j) := by ring
      _ = C i j * (-1) := by rw [hij]
      _ = -C i j := by ring
  rw [hneg] at hentry
  linarith

theorem off_diagonal_zero (C : Ten)
    (h : ∀ Λ, matMul (matMul (matTrans Λ) etaT) Λ = etaT →
      matMul (matMul (matTrans Λ) C) Λ = C) :
    ∀ i j, i ≠ j → C i j = 0 := by
  intro i j hne
  by_cases hi : i = 0
  · subst hi
    exact sign_kills C h eTime eTime_sq 0 j (eTime_prod_time j (Ne.symm hne))
  · by_cases hj : j = 0
    · have hprod : eTime i * eTime j = -1 := by
        rw [mul_comm, hj, eTime_prod_time i hi]
      exact sign_kills C h eTime eTime_sq i j hprod
    · exact sign_kills C h (eAxis i) (eAxis_sq i) i j (eAxis_prod i j hne)

theorem invariant_hypothesis_satisfiable :
    ∃ C : Ten,
      (∀ Λ, matMul (matMul (matTrans Λ) etaT) Λ = etaT →
        matMul (matMul (matTrans Λ) C) Λ = C) ∧
        ∃ c : ℝ, C = c • etaT := by
  refine ⟨etaT, ?_, 1, ?_⟩
  · intro Λ hΛ
    exact hΛ
  · simp

/-- A constant tensor fixed by every Lorentz matrix is a multiple of `eta`. -/
theorem invariant_constant_is_multiple (C : Ten)
    (h : ∀ Λ, matMul (matMul (matTrans Λ) etaT) Λ = etaT →
      matMul (matMul (matTrans Λ) C) Λ = C) :
    ∃ c : ℝ, C = c • etaT := by
  have hoff := off_diagonal_zero C h
  have h22 : C 2 2 = C 1 1 := by
    have hS := h swap12 swap12_preserves
    have hentry := congr_fun (congr_fun hS 1) 1
    rw [conj_diagonal _ _ hoff, Fin.sum_univ_four] at hentry
    simp [swap12] at hentry
    exact hentry
  have h33 : C 3 3 = C 1 1 := by
    have hS := h swap13 swap13_preserves
    have hentry := congr_fun (congr_fun hS 1) 1
    rw [conj_diagonal _ _ hoff, Fin.sum_univ_four] at hentry
    simp [swap13] at hentry
    exact hentry
  have h00 : C 0 0 = -C 1 1 := by
    have hS := h boost01 boost01_preserves
    have h01 := congr_fun (congr_fun hS 0) 1
    rw [conj_diagonal _ _ hoff, Fin.sum_univ_four] at h01
    rw [hoff 0 1 (by decide)] at h01
    simp [boost01] at h01
    linarith
  refine ⟨C 1 1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> dsimp <;> simp [eta_diag, h00, h22, h33]
  · have hz : etaT i j = 0 := eta_off hij
    simp [hoff i j hij, hz, Pi.smul_apply, smul_eq_mul]

def IsLorentzian (g0 : Ten) : Prop :=
  ∃ P Pinv, matMul P Pinv = matOne ∧
    g0 = matMul (matMul (matTrans P) etaT) P

theorem eta_isLorentzian : IsLorentzian etaT := by
  refine ⟨matOne, matOne, ?_, ?_⟩
  · rw [matMul_one_left]
  · rw [matTrans_one, matMul_one_left, matMul_one_right]

def IsAlgCurv (g0 : Ten) (R : Curv) : Prop :=
  (∀ c d, R c d = -R d c) ∧
    (∀ c d a b, matMul g0 (R c d) a b = -matMul g0 (R c d) b a) ∧
      (∀ a b c d, R c d a b + R d b a c + R b c a d = 0)

theorem zero_isAlgCurv (g0 : Ten) : IsAlgCurv g0 0 := by
  refine ⟨fun c d => by simp, fun c d a b => by simp [matMul_zero_right],
    fun a b c d => by simp⟩

def pullCurv (P Pinv : Ten) (R : Curv) : Curv :=
  fun c d => ∑ c', ∑ d', (P c' c * P d' d) •
    matMul (matMul Pinv (R c' d')) P

def ricciOf (R : Curv) : Ten := fun b d => ∑ a, R a d a b

def scalarOf (ginv : Ten) (R : Curv) : ℝ :=
  ∑ b, ∑ d, ginv b d * ricciOf R b d

abbrev congM (P M : Ten) : Ten := matMul (matMul (matTrans P) M) P

theorem cong_add (P A B : Ten) : congM P (A + B) = congM P A + congM P B := by
  unfold congM
  rw [matMul_add_right, matMul_add_left]

theorem cong_smul (P : Ten) (r : ℝ) (A : Ten) :
    congM P (r • A) = r • congM P A := by
  unfold congM
  rw [matMul_smul_right, matMul_smul_left]

theorem mul3_apply (A M B : Ten) (i j : Fin 4) :
    matMul (matMul A M) B i j = ∑ p, ∑ q, A i p * M p q * B q j := by
  simp_rw [matMul_apply, sum_mul]
  rw [sum_comm]

structure CurvatureLaw (F : Ten → Curv → Ten) : Prop where
  affine : ∀ g0, IsLorentzian g0 →
    ∃ C : Ten, ∃ L : Curv →ₗ[ℝ] Ten,
      ∀ R, IsAlgCurv g0 R → F g0 R = C + L R
  covariant : ∀ P Pinv g0 R,
    matMul P Pinv = matOne → IsLorentzian g0 →
      F (matMul (matMul (matTrans P) g0) P) (pullCurv P Pinv R) =
        matMul (matMul (matTrans P) (F g0 R)) P

def IsotropicAtEta (F : Ten → Curv → Ten) : Prop :=
  ∃ a b lam : ℝ, ∀ R,
    F etaT R =
      a • ricciOf R + (b * scalarOf (matInv etaT) R + lam) • etaT

theorem reorder_cd {γ : Type*} [AddCommMonoid γ]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → γ) :
    ∑ c', ∑ d', ∑ c'', ∑ d'', f c' d' c'' d'' =
      ∑ c'', ∑ d'', ∑ c', ∑ d', f c' d' c'' d'' := by
  have h1 :
      ∑ c', ∑ d', ∑ c'', ∑ d'', f c' d' c'' d'' =
        ∑ c', ∑ c'', ∑ d', ∑ d'', f c' d' c'' d'' := by
    refine sum_congr rfl fun c' _ => ?_
    rw [sum_comm]
  rw [h1]
  have h2 :
      ∑ c', ∑ c'', ∑ d', ∑ d'', f c' d' c'' d'' =
        ∑ c'', ∑ c', ∑ d', ∑ d'', f c' d' c'' d'' :=
    sum_comm
  rw [h2]
  have h3 :
      ∑ c'', ∑ c', ∑ d', ∑ d'', f c' d' c'' d'' =
        ∑ c'', ∑ c', ∑ d'', ∑ d', f c' d' c'' d'' := by
    refine sum_congr rfl fun c'' _ => ?_
    refine sum_congr rfl fun c' _ => ?_
    rw [sum_comm]
  rw [h3]
  have h4 :
      ∑ c'', ∑ c', ∑ d'', ∑ d', f c' d' c'' d'' =
        ∑ c'', ∑ d'', ∑ c', ∑ d', f c' d' c'' d'' := by
    refine sum_congr rfl fun c'' _ => ?_
    rw [sum_comm]
  exact h4

theorem factor_two (α β : Fin 4 → Fin 4 → ℝ) (M : Fin 4 → Fin 4 → Ten) :
    ∑ c', ∑ d', ∑ c'', ∑ d'', (α c' c'' * β d' d'') • M c'' d'' =
      ∑ c'', ∑ d'',
        ((∑ c', α c' c'') * ∑ d', β d' d'') • M c'' d'' := by
  ext p q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [reorder_cd fun c' d' c'' d'' => (α c' c'' * β d' d'') * M c'' d'' p q]
  refine sum_congr rfl fun c'' _ => ?_
  refine sum_congr rfl fun d'' _ => ?_
  calc
    ∑ c', ∑ d', (α c' c'' * β d' d'') * M c'' d'' p q
        = ∑ c', ∑ d', α c' c'' * (β d' d'' * M c'' d'' p q) := by
          simp_rw [mul_assoc]
    _ = ∑ c', α c' c'' * ∑ d', β d' d'' * M c'' d'' p q := by
          simp_rw [← Finset.mul_sum]
    _ = ∑ c', α c' c'' * ((∑ d', β d' d'') * M c'' d'' p q) := by
          simp_rw [← Finset.sum_mul]
    _ = ∑ c', (α c' c'' * ∑ d', β d' d'') * M c'' d'' p q := by
          simp_rw [mul_assoc]
    _ = (∑ c', α c' c'' * ∑ d', β d' d'') * M c'' d'' p q := by
          rw [← Finset.sum_mul]
    _ = ((∑ c', α c' c'') * ∑ d', β d' d'') * M c'' d'' p q := by
          rw [← Finset.sum_mul]

theorem kron_entry (P Pinv : Ten) (h : matMul Pinv P = matOne) (c c'' : Fin 4) :
    ∑ c', P c' c * Pinv c'' c' = if c'' = c then (1 : ℝ) else 0 := by
  have hentry : matMul Pinv P c'' c = matOne c'' c := by rw [h]
  simpa [matMul_apply, matOne_apply, mul_comm] using hentry

theorem contract_two (P Pinv : Ten) (h : matMul Pinv P = matOne)
    (M : Fin 4 → Fin 4 → Ten) (c d : Fin 4) :
    ∑ c', ∑ d', ∑ c'', ∑ d'',
        ((P c' c * Pinv c'' c') * (P d' d * Pinv d'' d')) • M c'' d'' =
      M c d := by
  rw [factor_two
    (fun c' c'' => P c' c * Pinv c'' c')
    (fun d' d'' => P d' d * Pinv d'' d') M]
  simp_rw [kron_entry P Pinv h]
  rw [sum_eq_single c]
  · rw [sum_eq_single d]
    · simp
    · intro d'' _ hne
      simp [hne]
    · intro hd
      exact absurd (mem_univ d) hd
  · intro c'' _ hne
    simp [hne]
  · intro hc
    exact absurd (mem_univ c) hc

theorem conj_inv (P Pinv M : Ten) (_h : matMul P Pinv = matOne)
    (h' : matMul Pinv P = matOne) :
    matMul (matMul Pinv (matMul (matMul P M) Pinv)) P = M := by
  calc
    matMul (matMul Pinv (matMul (matMul P M) Pinv)) P
      = matMul (matMul (matMul Pinv (matMul P M)) Pinv) P := by
          rw [← matMul_assoc]
    _ = matMul (matMul (matMul (matMul Pinv P) M) Pinv) P := by
          rw [← matMul_assoc]
    _ = matMul (matMul (matMul matOne M) Pinv) P := by rw [h']
    _ = matMul (matMul M Pinv) P := by rw [matMul_one_left]
    _ = matMul M (matMul Pinv P) := by rw [matMul_assoc]
    _ = matMul M matOne := by rw [h']
    _ = M := matMul_one_right M

theorem pull_inv (P Pinv : Ten) (h : matMul P Pinv = matOne) (R : Curv) :
    pullCurv P Pinv (pullCurv Pinv P R) = R := by
  have h' : matMul Pinv P = matOne := (matMul_eq_one_comm P Pinv).mp h
  funext c d
  simp only [pullCurv]
  simp_rw [matMul_sum_mid, matMul_smul_mid]
  have hconj :
      ∀ M, matMul (matMul Pinv (matMul (matMul P M) Pinv)) P = M :=
    fun M => conj_inv P Pinv M h h'
  simp_rw [hconj]
  simp_rw [smul_sum, smul_smul]
  have hcoe : ∀ c' d' c'' d'',
      P c' c * P d' d * (Pinv c'' c' * Pinv d'' d') =
        (P c' c * Pinv c'' c') * (P d' d * Pinv d'' d') := by
    intro _ _ _ _
    ring
  simp_rw [hcoe]
  exact contract_two P Pinv h' (fun c'' d'' => R c'' d'') c d

def pairing (M S : Ten) : ℝ := ∑ b, ∑ d, M b d * S b d

theorem sum6_rotate (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', f a b c d e f' =
      ∑ c, ∑ d, ∑ e, ∑ f', ∑ a, ∑ b, f a b c d e f' := by
  have step :
      ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', g a b c d e f' =
          ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', ∑ a, g a b c d e f' := by
    intro g
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
  rw [step f]
  exact step fun b c d e f' a => f a b c d e f'

theorem pairing_cong (P Pinv M S : Ten) (h : matMul P Pinv = matOne) :
    pairing (matMul (matMul Pinv M) (matTrans Pinv)) (congM P S) =
      pairing M S := by
  unfold pairing
  have hA : ∀ b d,
      matMul (matMul Pinv M) (matTrans Pinv) b d =
        ∑ p, ∑ q, Pinv b p * M p q * Pinv d q := by
    intro b d
    simp_rw [mul3_apply, matTrans_apply]
  have hB : ∀ b d, congM P S b d = ∑ r, ∑ s, P r b * S r s * P s d := by
    intro b d
    simp [congM, mul3_apply, matTrans_apply]
  have hexp :
      (∑ b, ∑ d,
          (∑ p, ∑ q, Pinv b p * M p q * Pinv d q) *
            (∑ r, ∑ s, P r b * S r s * P s d)) =
        ∑ p, ∑ q, ∑ r, ∑ s, ∑ b, ∑ d,
          (Pinv b p * M p q * Pinv d q) * (P r b * S r s * P s d) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact sum6_rotate fun b d p q r s =>
      (Pinv b p * M p q * Pinv d q) * (P r b * S r s * P s d)
  simp_rw [hA, hB]
  rw [hexp]
  have hcoe : ∀ b d p q r s,
      (Pinv b p * M p q * Pinv d q) * (P r b * S r s * P s d) =
        (P r b * Pinv b p) * (P s d * Pinv d q) * (M p q * S r s) := by
    intro _ _ _ _ _ _
    ring
  simp_rw [hcoe]
  have hfac : ∀ p q r s,
      ∑ b, ∑ d,
          (P r b * Pinv b p) * (P s d * Pinv d q) * (M p q * S r s) =
        (∑ b, P r b * Pinv b p) * (∑ d, P s d * Pinv d q) *
          (M p q * S r s) := by
    intro p q r s
    calc
      ∑ b, ∑ d,
            (P r b * Pinv b p) * (P s d * Pinv d q) * (M p q * S r s)
          = ∑ b, ∑ d,
              (P r b * Pinv b p) *
                ((P s d * Pinv d q) * (M p q * S r s)) := by
            simp_rw [mul_assoc]
      _ = ∑ b, (P r b * Pinv b p) *
            ∑ d, (P s d * Pinv d q) * (M p q * S r s) := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ b, (P r b * Pinv b p) *
            ((∑ d, P s d * Pinv d q) * (M p q * S r s)) := by
            simp_rw [← Finset.sum_mul]
      _ = (∑ b, P r b * Pinv b p) *
            ((∑ d, P s d * Pinv d q) * (M p q * S r s)) := by
            rw [← Finset.sum_mul]
      _ = (∑ b, P r b * Pinv b p) * (∑ d, P s d * Pinv d q) *
            (M p q * S r s) := by
            rw [mul_assoc]
  have hdelta : ∀ r p, ∑ b, P r b * Pinv b p =
      if r = p then (1 : ℝ) else 0 := by
    intro r p
    simpa [matMul_apply, matOne_apply] using congr_fun (congr_fun h r) p
  simp_rw [hfac, hdelta]
  have hcollapse :
      ∑ p, ∑ q, ∑ r, ∑ s,
          (if r = p then (1 : ℝ) else 0) * (if s = q then 1 else 0) *
            (M p q * S r s) =
        ∑ p, ∑ q, M p q * S p q := by
    refine sum_congr rfl fun p _ => ?_
    refine sum_congr rfl fun q _ => ?_
    apply Eq.trans
    · apply sum_eq_single_of_mem p (mem_univ p)
      intro r _ hr
      rw [if_neg hr]
      simp
    · apply Eq.trans
      · apply sum_eq_single_of_mem q (mem_univ q)
        intro s _ hs
        rw [if_neg hs]
        simp
      · simp [one_mul]
  rw [hcollapse]

theorem scalar_pairing (ginv : Ten) (R : Curv) :
    scalarOf ginv R = pairing ginv (ricciOf R) := by
  simp [scalarOf, pairing]

theorem cong_ricci_entry (P : Ten) (R : Curv) (b d : Fin 4) :
    congM P (ricciOf R) b d =
      ∑ j, ∑ k, ∑ c', P j b * R c' k c' j * P k d := by
  unfold congM ricciOf
  rw [mul3_apply]
  simp_rw [matTrans_apply, mul_sum, sum_mul]

theorem pull_entry (P Pinv : Ten) (R : Curv) (c d a b : Fin 4) :
    pullCurv P Pinv R c d a b =
      ∑ c', ∑ d', (P c' c * P d' d) *
        (∑ i, ∑ k, Pinv a i * R c' d' i k * P k b) := by
  simp only [pullCurv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul3_apply]

theorem reorder5 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ c', ∑ d', ∑ i, ∑ k, f a c' d' i k =
      ∑ c', ∑ d', ∑ i, ∑ k, ∑ a, f a c' d' i k := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem cycle3 (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ c', ∑ d', ∑ k, f c' d' k = ∑ k, ∑ d', ∑ c', f c' d' k := by
  have h1 : ∑ c', ∑ d', ∑ k, f c' d' k = ∑ c', ∑ k, ∑ d', f c' d' k := by
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
  rw [h1, sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem kron_right (P Pinv : Ten) (h : matMul P Pinv = matOne) (c' i : Fin 4) :
    ∑ a, P c' a * Pinv a i = if c' = i then (1 : ℝ) else 0 := by
  simpa [matMul_apply, matOne_apply] using congr_fun (congr_fun h c') i

theorem ricci_pull (P Pinv : Ten) (h : matMul P Pinv = matOne) (R : Curv) :
    ricciOf (pullCurv P Pinv R) = congM P (ricciOf R) := by
  ext b d
  rw [cong_ricci_entry]
  simp only [ricciOf]
  have hcoe : ∀ a c' d' i k,
      (P c' a * P d' d) * (Pinv a i * R c' d' i k * P k b) =
        (P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b) := by
    intro _ _ _ _ _
    ring
  have h1 : (∑ a, pullCurv P Pinv R a d a b) =
      ∑ a, ∑ c', ∑ d', ∑ i, ∑ k,
        (P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b) := by
    simp_rw [pull_entry, mul_sum, hcoe]
  rw [h1, reorder5 fun a c' d' i k =>
    (P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b)]
  have hsumA :
      ∑ c', ∑ d', ∑ i, ∑ k, ∑ a,
          (P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b) =
        ∑ c', ∑ d', ∑ i, ∑ k,
          (∑ a, P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b) := by
    simp_rw [← Finset.sum_mul]
  rw [hsumA]
  have hkron :
      ∑ c', ∑ d', ∑ i, ∑ k,
          (∑ a, P c' a * Pinv a i) * (P d' d * R c' d' i k * P k b) =
        ∑ c', ∑ d', ∑ i, ∑ k,
          (if c' = i then (1 : ℝ) else 0) *
            (P d' d * R c' d' i k * P k b) := by
    simp_rw [kron_right P Pinv h]
  rw [hkron]
  have hcol : ∑ c', ∑ d', ∑ i, ∑ k,
      (if c' = i then (1 : ℝ) else 0) *
        (P d' d * R c' d' i k * P k b) =
      ∑ c', ∑ d', ∑ k, P d' d * R c' d' c' k * P k b := by
    refine sum_congr rfl fun c' _ => ?_
    refine sum_congr rfl fun d' _ => ?_
    rw [sum_eq_single c']
    · simp [one_mul]
    · intro i _ hne
      simp [Ne.symm hne, zero_mul]
    · intro hi
      exact absurd (mem_univ c') hi
  rw [hcol]
  have hterm : ∀ c' d' k,
      P d' d * R c' d' c' k * P k b = P k b * R c' d' c' k * P d' d := by
    intro _ _ _
    ring
  have hren :
      ∑ c', ∑ d', ∑ k, P d' d * R c' d' c' k * P k b =
        ∑ c', ∑ d', ∑ k, P k b * R c' d' c' k * P d' d := by
    simp_rw [hterm]
  rw [hren]
  exact cycle3 fun c' d' k => P k b * R c' d' c' k * P d' d

theorem scalar_pull (P Pinv ginv : Ten) (h : matMul P Pinv = matOne) (R : Curv) :
    scalarOf (matMul (matMul Pinv ginv) (matTrans Pinv)) (pullCurv P Pinv R) =
      scalarOf ginv R := by
  rw [scalar_pairing, scalar_pairing, ricci_pull P Pinv h]
  exact pairing_cong P Pinv ginv (ricciOf R) h

theorem matInv_conj (P Pinv A : Ten) (h : matMul P Pinv = matOne) :
    matInv (congM P A) = matMul (matMul Pinv (matInv A)) (matTrans Pinv) := by
  let Pm : Mat := P
  let Qm : Mat := Pinv
  let Am : Mat := A
  have hmul : Pm * Qm = 1 := by
    change matMul P Pinv = matOne at h
    exact h
  have hmain : (Pm.transpose * Am * Pm)⁻¹ = Qm * Am⁻¹ * Qm.transpose := by
    calc
      (Pm.transpose * Am * Pm)⁻¹ = Pm⁻¹ * (Pm.transpose * Am)⁻¹ := by
        rw [Matrix.mul_inv_rev]
      _ = Pm⁻¹ * (Am⁻¹ * (Pm.transpose)⁻¹) := by rw [Matrix.mul_inv_rev]
      _ = Qm * (Am⁻¹ * (Pm.transpose)⁻¹) := by rw [Matrix.inv_eq_right_inv hmul]
      _ = Qm * (Am⁻¹ * (Pm⁻¹).transpose) := by rw [← Matrix.transpose_nonsing_inv]
      _ = Qm * (Am⁻¹ * Qm.transpose) := by rw [Matrix.inv_eq_right_inv hmul]
      _ = Qm * Am⁻¹ * Qm.transpose := by rw [← Matrix.mul_assoc]
  have hGm : congM P A = (Pm.transpose * Am * Pm : Mat) := by
    unfold congM
    rfl
  have hL : matInv (congM P A) = (Pm.transpose * Am * Pm)⁻¹ := by
    unfold matInv
    rw [hGm]
  have hA : matInv A = (Am⁻¹ : Mat) := by
    unfold matInv
    rfl
  have hR : matMul (matMul Pinv (Am⁻¹ : Mat)) (matTrans Pinv) =
      (Qm * Am⁻¹ * Qm.transpose : Mat) := by
    rfl
  rw [hL, hA, hR]
  exact hmain

def ricciLin : Curv →ₗ[ℝ] Ten where
  toFun := ricciOf
  map_add' R S := by
    ext b d
    simp [ricciOf, sum_add_distrib]
  map_smul' c R := by
    ext b d
    simp only [ricciOf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]

def scalarLin (ginv : Ten) : Curv →ₗ[ℝ] ℝ where
  toFun := scalarOf ginv
  map_add' R S := by
    simp [scalarOf, ricciOf, Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' c R := by
    simp only [scalarOf, ricciOf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← Finset.mul_sum]
    simp_rw [mul_left_comm (ginv _ _) c]
    simp_rw [← Finset.mul_sum]

noncomputable def isotropicLin (a b : ℝ) (g0 : Ten) : Curv →ₗ[ℝ] Ten :=
  a • ricciLin + (b • scalarLin (matInv g0)).smulRight g0

theorem isotropicLin_apply (a b : ℝ) (g0 : Ten) (R : Curv) :
    isotropicLin a b g0 R =
      a • ricciOf R + (b * scalarOf (matInv g0) R) • g0 := by
  unfold isotropicLin
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
  have hric : ricciLin R = ricciOf R := rfl
  have hsc : scalarLin (matInv g0) R = scalarOf (matInv g0) R := rfl
  rw [hric, LinearMap.smul_apply, hsc, smul_eq_mul]

noncomputable def isotropic (a b lam : ℝ) (g0 : Ten) (R : Curv) : Ten :=
  isotropicLin a b g0 R + lam • g0

theorem isotropic_apply (a b lam : ℝ) (g0 : Ten) (R : Curv) :
    isotropic a b lam g0 R =
      a • ricciOf R + (b * scalarOf (matInv g0) R + lam) • g0 := by
  rw [isotropic, isotropicLin_apply, add_assoc, ← add_smul]

theorem isotropic_covariant (a b lam : ℝ) (P Pinv g0 : Ten) (R : Curv)
    (hP : matMul P Pinv = matOne) :
    isotropic a b lam (congM P g0) (pullCurv P Pinv R) =
      congM P (isotropic a b lam g0 R) := by
  rw [isotropic_apply, isotropic_apply, ricci_pull P Pinv hP]
  have hsc : scalarOf (matInv (congM P g0)) (pullCurv P Pinv R) =
      scalarOf (matInv g0) R := by
    rw [matInv_conj P Pinv g0 hP]
    exact scalar_pull P Pinv (matInv g0) hP R
  rw [hsc]
  symm
  rw [cong_add, cong_smul, cong_smul]

theorem isotropic_is_curvatureLaw (a b lam : ℝ) :
    CurvatureLaw (isotropic a b lam) where
  affine := by
    intro g0 _
    refine ⟨lam • g0, isotropicLin a b g0, ?_⟩
    intro R _
    rw [isotropic_apply, isotropicLin_apply]
    have hs : (b * scalarOf (matInv g0) R + lam) • g0 =
        (b * scalarOf (matInv g0) R) • g0 + lam • g0 := by
      rw [add_smul]
    rw [hs]
    abel
  covariant := by
    intro P Pinv g0 R hP _
    exact isotropic_covariant a b lam P Pinv g0 R hP

theorem isotropic_at_eta (a b lam : ℝ) : IsotropicAtEta (isotropic a b lam) :=
  ⟨a, b, lam, fun R => isotropic_apply a b lam etaT R⟩

theorem curvatureLaw_satisfiable : ∃ F : Ten → Curv → Ten, CurvatureLaw F :=
  ⟨isotropic 0 0 0, isotropic_is_curvatureLaw 0 0 0⟩

theorem isotropicAtEta_satisfiable : ∃ F : Ten → Curv → Ten, IsotropicAtEta F :=
  ⟨isotropic 0 0 0, isotropic_at_eta 0 0 0⟩

theorem transport_from_eta (F : Ten → Curv → Ten) (hF : CurvatureLaw F)
    (hiso : IsotropicAtEta F) :
    ∃ a b lam : ℝ, ∀ g0 R, IsLorentzian g0 →
      F g0 R =
        a • ricciOf R + (b * scalarOf (matInv g0) R + lam) • g0 := by
  obtain ⟨a, b, lam, hη⟩ := hiso
  refine ⟨a, b, lam, ?_⟩
  intro g0 R hg
  rcases hg with ⟨P, Pinv, hP, hg0⟩
  set S := pullCurv Pinv P R
  have hpull : pullCurv P Pinv S = R := pull_inv P Pinv hP R
  have hcov := hF.covariant P Pinv etaT S hP eta_isLorentzian
  rw [hpull, ← hg0] at hcov
  rw [hcov, hη S]
  have hsc : scalarOf (matInv etaT) S = scalarOf (matInv g0) R := by
    have hinv := matInv_conj P Pinv etaT hP
    have hcong : congM P etaT = g0 := by simpa [congM] using hg0.symm
    rw [hcong] at hinv
    have hscal := scalar_pull P Pinv (matInv etaT) hP S
    rw [hpull, ← hinv] at hscal
    exact hscal.symm
  have hwrap :
      matMul (matMul (matTrans P)
          (a • ricciOf S + (b * scalarOf (matInv etaT) S + lam) • etaT)) P =
        congM P
          (a • ricciOf S + (b * scalarOf (matInv etaT) S + lam) • etaT) := by
    simp [congM]
  rw [hwrap, cong_add, cong_smul, cong_smul, ← ricci_pull P Pinv hP S, hpull,
    hsc]
  simp [congM, hg0]
