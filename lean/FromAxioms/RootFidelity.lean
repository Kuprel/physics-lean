import FromAxioms.CausalCircuit
import FromAxioms.TraceDistance
import FromAxioms.Entanglement

/-!
# Root fidelity, optimal purifications and distinguishability

We use the unsquared fidelity and half the trace norm. Rectangular matrices
store conjugated purification amplitudes with the environment indexing rows.
Padding allows the two states to have arbitrary ranks.
-/
namespace FromAxioms.RootFidelity
open Matrix Universal Composite QuantumChannels TraceDistance CausalCircuit
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {n m E J : Type} [Fintype n] [Fintype m] [Fintype E] [Fintype J]
  [DecidableEq n] [DecidableEq m] [DecidableEq E]
  {ρ σ : Matrix n n ℂ}

def root (ρ : Matrix n n ℂ) := CFC.sqrt ρ

theorem pos (ρ : Matrix n n ℂ) : (root ρ).PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
theorem adj (ρ : Matrix n n ℂ) : (root ρ)ᴴ = root ρ := (pos ρ).isHermitian
theorem square (hp : ρ.PosSemidef) : root ρ * root ρ = ρ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
theorem factor (hp : ρ.PosSemidef) : (root ρ)ᴴ * root ρ = ρ := by rw [adj,square hp]

def F (ρ σ : Matrix n n ℂ) := (root (root ρ * σ * root ρ)).trace.re

theorem polar (ρ : Matrix n n ℂ) (hq : σ.PosSemidef) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * root (root ρ * σ * root ρ) = root σ * root ρ := by
  apply QuantumCode.gram
  rw [factor (show (root ρ * σ * root ρ).PosSemidef from
    by simpa only [adj] using hq.conjTranspose_mul_mul_same (root ρ)),
    conjTranspose_mul, Matrix.mul_assoc (root ρ)ᴴ, ← Matrix.mul_assoc (root σ)ᴴ, factor hq, adj,
    Matrix.mul_assoc]

def pairMass (P Q : Matrix E n ℂ) := ∑ x : n × E, ‖P x.2 x.1‖ * ‖Q x.2 x.1‖

omit [DecidableEq E] [DecidableEq n] in
theorem length (P : Matrix E n ℂ) :
    ∑ x : n × E, ‖P x.2 x.1‖ ^ 2 = (Pᴴ * P).trace.re := by
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

omit [DecidableEq E] [DecidableEq n] in
theorem schwarz (P Q : Matrix E n ℂ) :
    pairMass P Q ^ 2 ≤ (Pᴴ * P).trace.re * (Qᴴ * Q).trace.re := by
  rw [← length, ← length]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun x : n × E => ‖P x.2 x.1‖)
    (fun x => ‖Q x.2 x.1‖)

omit [DecidableEq E] [DecidableEq n] in
theorem trace_bound (P Q : Matrix E n ℂ) :
    ‖(Pᴴ * Q).trace‖ ^ 2 ≤ (Pᴴ * P).trace.re * (Qᴴ * Q).trace.re := by
  apply le_trans _ (schwarz P Q)
  apply pow_le_pow_left₀ (norm_nonneg _)
  have e : (Pᴴ * Q).trace = ∑ x : n × E, star (P x.2 x.1) * Q x.2 x.1 := by
    simp [trace,mul_apply,Fintype.sum_prod_type]
  rw [e]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,norm_star,pairMass])

omit [DecidableEq E] in
/-- Overlap against the positive part of a polar decomposition. -/
theorem weighted {V W : Matrix E n ℂ} (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    {R : Matrix n n ℂ} (hr : R.PosSemidef) : ‖(Vᴴ * W * R).trace‖ ≤ R.trace.re := by
  have e : ((V * root R)ᴴ * (W * root R)).trace = (Vᴴ * W * R).trace := by
    rw [conjTranspose_mul, adj, Matrix.mul_assoc, trace_mul_comm (root R)]
    simp only [Matrix.mul_assoc, square hr]
  have h := trace_bound (V * root R) (W * root R)
  rw [e, iso_gram hv, iso_gram hw, factor hr] at h
  exact le_of_sq_le_sq (by rwa [sq (R.trace.re)]) (Complex.nonneg_iff.mp hr.trace_nonneg).1

theorem pad {P : Matrix E n ℂ} (hp : ρ.PosSemidef) (hP : Pᴴ * P = ρ) :
    ∃ V : Matrix (E ⊕ n) n ℂ, Vᴴ * V = 1 ∧
      inc (Sum.inl : E → E ⊕ n) * P = V * root ρ := by
  let L := inc (Sum.inl : E → E ⊕ n)
  let R := inc (Sum.inr : n → E ⊕ n)
  have hl : Lᴴ * L = 1 := inc_iso Sum.inl_injective
  have hr : Rᴴ * R = 1 := inc_iso Sum.inr_injective
  have h : (R * root ρ)ᴴ * (R * root ρ) = (L * P)ᴴ * (L * P) := by
    rw [iso_gram hr, iso_gram hl, factor hp, hP]
  obtain ⟨U,hu,e⟩ := QuantumCode.gram h
  exact ⟨U*R,(iso_gram hu R).trans hr, by rw [Matrix.mul_assoc,e]⟩

theorem overlap_le (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    {P Q : Matrix E n ℂ} (hP : Pᴴ * P = ρ) (hQ : Qᴴ * Q = σ) :
    ‖(Pᴴ * Q).trace‖ ≤ F ρ σ := by
  obtain ⟨V,hv,hp'⟩ := pad hp hP
  obtain ⟨W,hw,hq'⟩ := pad hq hQ
  obtain ⟨U,hu,e⟩ := polar ρ hq
  let L := inc (Sum.inl : E → E ⊕ n)
  have hl : Lᴴ * L = 1 := inc_iso Sum.inl_injective
  have ew : (W * U)ᴴ * (W * U) = 1 := (iso_gram hw _).trans hu
  have eq : (Pᴴ * Q).trace = (Vᴴ * (W*U) * root (root ρ * σ * root ρ)).trace := by
    calc
      _ = ((L * P)ᴴ * (L * Q)).trace := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]
      _ = _ := by
        unfold L
        rw [hp',hq',conjTranspose_mul,adj,← Matrix.mul_assoc,trace_mul_cycle]
        rw [Matrix.mul_assoc Vᴴ (W * U), Matrix.mul_assoc W U, e]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
  rw [eq]
  exact weighted hv ew (pos _)

theorem optimal (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    ∃ P Q : Matrix n n ℂ, Pᴴ * P = ρ ∧ Qᴴ * Q = σ ∧ (Pᴴ * Q).trace = (F ρ σ : ℂ) := by
  obtain ⟨U,hu,e⟩ := polar ρ hq
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hu
  refine ⟨root ρ,Uᴴ * root σ,factor hp,(iso_gram hu' _).trans (factor hq),?_⟩
  rw [adj, trace_mul_comm, Matrix.mul_assoc,← e,← Matrix.mul_assoc,hu,Matrix.one_mul]
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (pos _).trace_nonneg).2.symm

def coeff (ψ : n × E → ℂ) : Matrix E n ℂ := of fun i j => star (ψ (j,i))

omit [DecidableEq E] [DecidableEq n] [Fintype n] in
theorem coeff_gram (ψ : n × E → ℂ) :
    (coeff ψ)ᴴ * coeff ψ = ptraceB (ketbra ψ ψ) := by
  ext i j
  simp [coeff, mul_apply, ptraceB_apply, ketbra_apply]

omit [DecidableEq E] [DecidableEq n] in
theorem coeff_trace (ψ φ : n × E → ℂ) :
    ((coeff ψ)ᴴ * coeff φ).trace = star φ ⬝ᵥ ψ := by
  simp [trace,coeff,mul_apply,dotProduct,Fintype.sum_prod_type,mul_comm]

theorem uhlmann (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) :
    (∀ ψ φ : n × E → ℂ, ptraceB (ketbra ψ ψ) = ρ → ptraceB (ketbra φ φ) = σ →
      ‖star φ ⬝ᵥ ψ‖ ≤ F ρ σ) ∧
    ∃ ψ φ : n × n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧
      ptraceB (ketbra ψ ψ) = ρ ∧ ptraceB (ketbra φ φ) = σ ∧ ‖star φ ⬝ᵥ ψ‖ = F ρ σ := by
  constructor
  · intro ψ φ h k
    rw [← coeff_trace]
    exact overlap_le hp hq ((coeff_gram ψ).trans h) ((coeff_gram φ).trans k)
  · obtain ⟨P,Q,hP,hQ,e⟩ := optimal hp hq
    let v := fun (X : Matrix n n ℂ) (x : n × n) => star (X x.2 x.1)
    have inv (X : Matrix n n ℂ) : coeff (v X) = X := by ext i j; simp [coeff,v]
    refine ⟨v P,v Q,?_,?_,?_,?_,?_⟩
    · rw [← coeff_trace,inv,hP,ha]
    · rw [← coeff_trace,inv,hQ,hb]
    · rw [← coeff_gram,inv,hP]
    · rw [← coeff_gram,inv,hQ]
    · rw [← coeff_trace,inv,inv,e]
      exact Complex.norm_of_nonneg (Complex.nonneg_iff.mp (pos _).trace_nonneg).1

def through (K : J → Matrix m n ℂ) (P : Matrix E n ℂ) : Matrix (J × E) m ℂ :=
  of fun i j => (P * (K i.1)ᴴ) i.2 j

omit [Fintype m] [DecidableEq E] [DecidableEq n] [DecidableEq m] in
theorem through_gram (K : J → Matrix m n ℂ) (P Q : Matrix E n ℂ) :
    (through K P)ᴴ * through K Q = evolve K (Pᴴ * Q) := by
  calc
    _ = ∑ i, (P * (K i)ᴴ)ᴴ * (Q * (K i)ᴴ) := by
      ext i j
      simp only [through,mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,conjTranspose_apply,
        of_apply]
    _ = _ := by simp only [evolve,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

variable {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
theorem channel_pos (h : IsChannel Φ) (hp : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨K,_,eq⟩ := h.kraus
  rw [eq]
  exact evolve_pos K hp

theorem data_processing (h : IsChannel Φ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    F ρ σ ≤ F (Φ ρ) (Φ σ) ∧
    distance (channel_pos h hp) (channel_pos h hq) ≤ distance hp hq := by
  constructor
  · obtain ⟨P,Q,hP,hQ,e⟩ := optimal hp hq
    obtain ⟨K,_,eq⟩ := h.kraus
    have hz := overlap_le (channel_pos h hp) (channel_pos h hq)
      (P := through K P) (Q := through K Q)
      (by rw [through_gram,hP,eq]) (by rw [through_gram,hQ,eq])
    rw [through_gram,← eq,h.tp,e] at hz
    exact le_trans (Complex.re_le_norm (F ρ σ : ℂ)) hz
  · obtain ⟨P,N,hP,hN,e,tr,_⟩ := jordan hp hq ha hb
    obtain ⟨U,eq⟩ := attained (channel_pos h hp) (channel_pos h hq)
      ((h.tp ρ).trans ha) ((h.tp σ).trans hb)
    rw [← eq]
    refine (variation_le_trace (channel_pos h hP) (channel_pos h hN)
      (by rw [← map_sub,e,map_sub]) U).trans_eq ?_
    rw [h.tp,tr, Complex.ofReal_re]

open ClassicalContinuity

theorem l1 (ha : ρ.trace = 1)
    (hb : σ.trace = 1) (U : unitaryGroup n ℂ) :
    ∑ i, |readIn U ρ i - readIn U σ i| = 2 * variation (readIn U ρ) (readIn U σ) := by
  have e := variation_swap (p := readIn U ρ) (q := readIn U σ)
    (by rw [read_sum,ha,Complex.one_re]) (by rw [read_sum,hb,Complex.one_re])
  rw [two_mul]
  conv_rhs => lhs; rw [← e]
  unfold variation
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_eq_max_neg]; grind

private theorem pointwise (x y : ℂ) :
    |(star x * x).re - (star y * y).re| ≤ ‖x + y‖ * ‖x - y‖ := by
  have e : (star x * x).re - (star y * y).re = (star (x+y) * (x-y)).re := by
    simp [Complex.mul_re]
    ring
  rw [e,← norm_star (x+y),← norm_mul]
  exact Complex.abs_re_le_norm _

theorem upper (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) : distance hp hq ≤ Real.sqrt (1 - F ρ σ ^ 2) := by
  obtain ⟨U,hu⟩ := attained hp hq ha hb
  obtain ⟨P,Q,hP,hQ,e⟩ := optimal hp hq
  let X := P * U.val
  let Y := Q * U.val
  have he (Z W : Matrix n n ℂ) : ((Z * U.val)ᴴ * (W * U.val)).trace = (Zᴴ * W).trace := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle, ← Matrix.mul_assoc,
      show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mul]
  have tx : (Xᴴ*X).trace = 1 := (he P P).trans ((congrArg Matrix.trace hP).trans ha)
  have ty : (Yᴴ*Y).trace = 1 := (he Q Q).trans ((congrArg Matrix.trace hQ).trans hb)
  have xy : (Xᴴ*Y).trace = (F ρ σ : ℂ) := (he P Q).trans e
  have yx : (Yᴴ*X).trace = (F ρ σ : ℂ) := by
    have e' := trace_conjTranspose (Xᴴ*Y)
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,xy,
      Complex.star_def,Complex.conj_ofReal] using e'
  have b : 2 * distance hp hq ≤ pairMass (X+Y) (X-Y) := by
    rw [← hu, ← l1 ha hb, pairMass, Fintype.sum_prod_type]
    have diag (Z : Matrix n n ℂ) (i : n) :
        readIn U (Zᴴ * Z) i = ∑ j, (star ((Z*U.val) j i) * (Z*U.val) j i).re := by
      have eq : star U.val * (Zᴴ * Z) * U.val = (Z*U.val)ᴴ * (Z*U.val) := by
        simp only [conjTranspose_mul,Matrix.mul_assoc]
        rfl
      rw [readIn,eq,mul_apply,Complex.re_sum]
      rfl
    rw [← hP,← hQ]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [diag,diag,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => pointwise (X j i) (Y j i))
  have z := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (distance_mem hp hq ha hb).1) b 2).trans
    (schwarz (X+Y) (X-Y))
  simp only [conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,tx,ty,xy,yx,Complex.add_re,Complex.sub_re,Complex.one_re,
    Complex.ofReal_re] at z
  exact Real.le_sqrt_of_sq_le (by nlinarith only [z])

/-- In the eigenbasis of A − B the diagonal of A² − B² is the product
of the difference and sum of the respective diagonal entries. -/
private theorem diagonal_bound {A B : Matrix n n ℂ} (ha : A.PosSemidef)
    (hb : B.PosSemidef) (i : n) :
    let U := (ha.isHermitian.sub hb.isHermitian).eigenvectorUnitary
    readIn U ((A-B)*(A-B)) i ≤ |readIn U (A*A) i - readIn U (B*B) i| := by
  let h := ha.isHermitian.sub hb.isHermitian
  let U := h.eigenvectorUnitary
  let f := fun Z : Matrix n n ℂ => star U.val * Z * U.val
  have prod (X Y : Matrix n n ℂ) : f (X*Y) = f X * f Y := by
    unfold f
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (star U.val * X) U.val,
      ← Matrix.mul_assoc U.val (star U.val), show U.val * star U.val = 1 from
        Unitary.coe_mul_star_self U, Matrix.one_mul]
  have hd : f (A-B) = diagonal (fun j => (h.eigenvalues j : ℂ)) := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] at e
    exact e
  have e : h.eigenvalues i = readIn U A i - readIn U B i := by
    rw [← read_sub]
    exact (congrFun (read_eigen h) i).symm
  have e' : readIn U (A*A) i - readIn U (B*B) i =
      h.eigenvalues i * (readIn U A i + readIn U B i) := by
    rw [← read_sub,show A*A-B*B = A*(A-B)+(A-B)*B by
      rw [Matrix.mul_sub,Matrix.sub_mul]; abel]
    change (f _ i i).re = _
    rw [show f (A*(A-B)+(A-B)*B) = f (A*(A-B)) + f ((A-B)*B) from
      by simp [f,Matrix.mul_add,Matrix.add_mul],prod,prod,hd]
    simp only [Matrix.add_apply,mul_diagonal,diagonal_mul,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    change readIn U A i * h.eigenvalues i + h.eigenvalues i * readIn U B i = _
    ring
  change (f ((A-B)*(A-B)) i i).re ≤ |readIn U (A*A) i - readIn U (B*B) i|
  rw [prod,hd,mul_diagonal,diagonal_apply_eq, e',e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [abs_mul,abs_of_nonneg (add_nonneg (read_nonneg ha U i) (read_nonneg hb U i)),
    ← sq, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
    ⟨by linarith [read_nonneg hb U i], by linarith [read_nonneg ha U i]⟩) (abs_nonneg _)

theorem lower (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (ha : ρ.trace = 1)
    (hb : σ.trace = 1) : 1 - F ρ σ ≤ distance hp hq := by
  let A := root ρ
  let B := root σ
  let U := ((pos ρ).isHermitian.sub (pos σ).isHermitian).eigenvectorUnitary
  have h : ∑ i, readIn U ((A-B)*(A-B)) i ≤ ∑ i, |readIn U ρ i - readIn U σ i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [square hp,square hq] using diagonal_bound (pos ρ) (pos σ) i
  rw [read_sum, l1 ha hb] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (variation_le hp hq ha hb U) zero_le_two)
  have hf := overlap_le hp hq (factor hp) (factor hq)
  rw [adj] at hf
  have he' : (A*B).trace.re ≤ F ρ σ := (Complex.re_le_norm _).trans hf
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    show A*A = ρ from square hp, show B*B = σ from square hq, ha, hb, trace_mul_comm B A,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.one_re] at he
  linarith

end
end FromAxioms.RootFidelity
