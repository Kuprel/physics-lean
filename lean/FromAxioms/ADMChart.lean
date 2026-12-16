import FromAxioms.ADMFlux

/-!
# Coordinate independence of ADM energy and momentum

The two charts describe the same end. J = ∂x/∂y approaches the identity
in the chosen asymptotic frame. Its adjugate transforms vector densities.
Stokes on the finite region between the y sphere of radius r and the x
sphere of radius 4r compares the two exhaustions. The radii need only be
comparable sufficiently far out.

The leading change in the energy integrand is a divergence of a skew
matrix. This is the closed-surface cancellation in B. Michel, Geometric
invariance of mass-like asymptotic invariants, arXiv:1012.3775.
-/
namespace FromAxioms.ADM
noncomputable section
open Matrix Curvature Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

variable {M : EndData A} {D : Diff A} {g G K : Mat A}


structure Transition {M : EndData A} (X Y : Chart M) where
  J : Mat A
  frame : Order M 1 (J-1)
  second : ∀ i, Order M 2 (dMat (Y.D i) J)
  mixed : ∀ i j k, Y.D i (J k j) = Y.D j (J k i)
  chain : ∀ i f, Y.D i f = ∑ a, J a i * X.D a f
  annulus : ∀ᶠ r in atTop, ∃ L ∈ X.shell (r/2),
    ∀ V, X.flux (4*r) V - Y.flux r (J.adjugate.mulVec V) = L (flatDiv X.D V)

variable {X Y : Chart M}

theorem Order.cofactor {J : Mat A} (h : Order M 1 (J-1)) : Order M 1 (J.adjugate-1) := by
  have prod (i j k l : I) :
      Decay M 1 (J i j * J k l - (1 : Mat A) i j * (1 : Mat A) k l) := by
    rw [show ∀ a b c d : A, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
    exact ((h i j).mul (h.bounded k l)).add ((Order.identity i j).mul (h k l))
  intro i j
  have s : Decay M 0 ((-1 : A) ^ (j.val + i.val)) := by
    refine ⟨1,zero_le_one,?_⟩
    intro x; simp [abs_pow]
  rw [Matrix.sub_apply, ← Matrix.adjugate_one (n := I) (α := A)]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.adjugate_fin_succ_eq_det_submatrix,
    ← mul_sub, Matrix.det_fin_two, Matrix.det_fin_two, sub_sub_sub_comm]
  exact s.mul ((prod _ _ _ _).sub (prod _ _ _ _))

theorem Transition.transport (T : Transition X Y) {u : Vec A} {l : ℝ}
    (hu : ∀ i, Decay M 2 (u i)) (ht : Tails X (flatDiv X.D u)) (hl : HasFlux X u l) :
    HasFlux Y u l := by
  have hd (i : I) : Decay M 3 ((T.J.adjugate.mulVec u - u) i) := by
    rw [← show (T.J.adjugate-1).mulVec u = T.J.adjugate.mulVec u - u by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec]]
    exact Decay.sum fun j => (T.frame.cofactor i j).mul (hu j)
  have small : Tendsto
      (fun r => X.flux (4*r) u - Y.flux r (T.J.adjugate.mulVec u)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have hdv : Tendsto (fun r : ℝ => r/2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    filter_upwards [T.annulus, hdv.eventually (ht ε he)] with r hr hs
    obtain ⟨L,hL,h⟩ := hr
    simpa only [Real.dist_eq,sub_zero,h u] using hs L hL
  have hx : Tendsto (fun r => X.flux (4*r) u) atTop (𝓝 l) :=
    Tendsto.comp hl (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4))
  have h := (hx.sub small).sub (vanishing_flux Y _ hd)
  simpa only [HasFlux, map_sub, sub_sub_cancel, sub_zero] using h

theorem Order.weaker {p q : ℕ} {U : Mat A} (h : Order M p U) (he : q ≤ p) :
    Order M q U := fun i j => (h i j).weaken he

theorem Order.near {U V : Mat A} (h : Order M 1 (U-1)) (k : Order M 1 (V-1)) :
    Order M 1 (U*V-1) := by
  rw [show U*V-1 = (U-1)*V+(V-1) by rw [sub_mul,Matrix.one_mul]; abel]
  exact (h.mul k.bounded).add k

theorem Transition.pull (T : Transition X Y) {U : Mat A} (h : Order M 2 U) :
    Order M 3 (T.Jᵀ * U * T.J - U) := by
  have ht : Order M 1 (T.Jᵀ-1) := by simpa using T.frame.transpose
  rw [show T.Jᵀ*U*T.J-U = (T.Jᵀ-1)*U*T.J+U*(T.J-1) by
    rw [sub_mul, sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one]; abel]
  exact ((ht.mul h).mul T.frame.bounded).add (h.mul T.frame)

theorem Transition.partial (T : Transition X Y) (F : Flat M X.D g G K) (i : I) :
    Order M 3 (dMat (Y.D i) g - dMat (X.D i) g) := by
  intro j k
  have h : X.D i (g j k) = ∑ a, (1 : Mat A) a i * X.D a (g j k) := by
    simp [Matrix.one_apply, ite_mul]
  rw [Matrix.sub_apply, dMat_apply, dMat_apply, T.chain, h, ← Finset.sum_sub_distrib]
  refine Decay.sum fun a => ?_
  rw [← sub_mul]
  exact (T.frame a i).mul (F.dg a j k)

theorem Transition.expand (T : Transition X Y) (F : Flat M X.D g G K) (i : I) :
    Order M 3 (dMat (Y.D i) (T.Jᵀ*g*T.J) - dMat (X.D i) g -
      ((dMat (Y.D i) T.J)ᵀ + dMat (Y.D i) T.J)) := by
  let B := dMat (Y.D i) T.J
  let H := dMat (Y.D i) g
  have dy : Order M 2 H := by
    have h := ((T.partial F i).weaker (q := 2) (by decide)).add (F.dg i)
    simpa [H] using h
  have ht : Order M 1 (T.Jᵀ-1) := by simpa using T.frame.transpose
  have he : dMat (Y.D i) (T.Jᵀ*g*T.J) - dMat (X.D i) g - (Bᵀ+B) =
      Bᵀ*(g*T.J-1) + (T.Jᵀ*g-1)*B + (T.Jᵀ*H*T.J-H) + (H-dMat (X.D i) g) := by
    rw [dMat_mul, dMat_mul, Matrix.add_mul, mul_sub, sub_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc Bᵀ]
    change Bᵀ*g*T.J+T.Jᵀ*H*T.J+T.Jᵀ*g*B- _ - _ = _
    abel
  rw [he]
  exact ((((T.second i).transpose.mul (F.metric.near T.frame)).add
    ((ht.near F.metric).mul (T.second i))).add (T.pull dy)).add (T.partial F i)

theorem Transition.gauge_error (T : Transition X Y) (F : Flat M X.D g G K) (i : I) :
    Decay M 3 ((energyField Y.D (T.Jᵀ*g*T.J) - energyField X.D g -
      curlDiv Y.D (T.J - T.Jᵀ)) i) := by
  simp only [energyField, curlDiv, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Decay.sum fun j => ?_
  have h := (T.expand F j i j).sub (T.expand F i j j)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, dMat_apply] at h
  simp only [Matrix.sub_apply, Matrix.transpose_apply, map_sub]
  convert h using 1
  rw [T.mixed j i j]
  ring

omit [Algebra ℝ A] in
theorem trace_eq (hs : Gᵀ = G) : traceK G K = (G*K).trace := by
  unfold traceK
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [show G j i = G i j from congrFun (congrFun hs i) j]

omit [Algebra ℝ A] in
theorem inverse_symmetric (hs : gᵀ = g) (hi : g * G = 1) : Gᵀ = G := by
  have e := congrArg Matrix.transpose hi
  rw [transpose_mul,hs,transpose_one] at e
  exact left_inv_eq_right_inv e hi

omit [Algebra ℝ A] in
theorem pi_transform (J H : Mat A) (hs : gᵀ = g) (hi : g*G = 1)
    (h' : Jᵀ*g*J*H = 1) (K : Mat A) :
    piTensor (Jᵀ*g*J) H (Jᵀ*K*J) = Jᵀ * piTensor g G K * J := by
  have hh : Hᵀ = H := inverse_symmetric (by simp [transpose_mul, hs, Matrix.mul_assoc]) h'
  have inv : J*H*Jᵀ = G := by
    rw [Matrix.mul_assoc Jᵀ g J, Matrix.mul_assoc] at h'
    have e := mul_eq_one_comm.mp h'
    symm
    apply left_inv_eq_right_inv (mul_eq_one_comm.mp hi)
    simpa only [Matrix.mul_assoc] using e
  have ht : traceK H (Jᵀ*K*J) = traceK G K := by
    rw [trace_eq hh, trace_eq (inverse_symmetric hs hi), ← Matrix.mul_assoc H, ← Matrix.mul_assoc H,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc J, inv]
  rw [piTensor, piTensor, ht, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem Transition.energy (T : Transition X Y) (F : Flat M X.D g G K)
    (h : Tails X (hamiltonian X.D g G K)) {l : ℝ} (hl : HasFlux X (energyField X.D g) l) :
    HasFlux Y (energyField Y.D (T.Jᵀ*g*T.J)) l := by
  have ht := h.sub (F.hamiltonian_error.tails X)
  rw [sub_sub_cancel] at ht
  have hu (i : I) : Decay M 2 (energyField X.D g i) :=
    Decay.sum fun j => (F.dg j i j).sub (F.dg i j j)
  have ha := T.transport hu ht hl
  have hb := vanishing_flux Y _ (T.gauge_error F)
  have hc := (show Tendsto _ _ _ from ha).add hb
  rw [add_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  rw [map_sub, map_sub, Y.closed r hr _ (by simp [transpose_sub]), sub_zero, add_sub_cancel]

/-- Both charges in the same asymptotic frame, with no limit in the
definition of admissibility. -/
theorem Transition.invariance (T : Transition X Y) (F : Flat M X.D g G K)
    (h : Tails X (hamiltonian X.D g G K)) (k : ∀ b, Tails X (momentum X.D g G K b))
    (H : Mat A) (hi : T.Jᵀ*g*T.J*H = 1) {E : ℝ} {P : Vec ℝ} (a : Charges X g G K E P) :
    Charges Y (T.Jᵀ*g*T.J) H (T.Jᵀ*K*T.J) E P := by
  refine ⟨T.energy F h a.1,fun b => ?_⟩
  have ht := (k b).sub ((F.momentum_error b).tails X)
  rw [sub_sub_cancel] at ht
  have hu := T.transport (fun i => F.pi_bound i b) ht (a.2 b)
  have hv := vanishing_flux Y
    (fun i => (T.Jᵀ*piTensor g G K*T.J - piTensor g G K) i b)
    (fun i => T.pull F.pi_bound i b)
  rw [pi_transform _ _ F.symm F.inv hi]
  have he := (show Tendsto _ _ _ from hu).add hv
  rw [add_zero] at he
  apply he.congr
  intro r
  rw [← map_add]
  congr 1
  funext i
  simp

/-- An isotropic Schwarzschild end on a time-symmetric slice.
u is the reciprocal Euclidean radius. -/
def conformal (m : ℝ) (u : A) := 1 + (m/2) • u
def schwarzschild (m : ℝ) (u : A) : Mat A := (conformal m u)^4 • (1 : Mat A)

theorem conformal_field (D : Diff A) (f : A) (i : I) :
    energyField D (f • (1 : Mat A)) i = -(2 * D i f) := by
  have hh (j : I) : D j ((f • (1 : Mat A)) i j) = if i = j then D j f else 0 := by
    by_cases e : i = j <;> simp [e]
  rw [energyField, Finset.sum_sub_distrib]
  simp only [hh, show ∀ j, (f • (1 : Mat A)) j j = f by intro j; simp]
  simp [I]
  ring

theorem iso_field (X : Chart M) (m : ℝ) (u : A)
    (hu : ∀ i, X.D i u = -(u^2 * X.normal i)) (i : I) :
    energyField X.D (schwarzschild m u) i =
      (4*m) • ((conformal m u)^3 * u^2 * X.normal i) := by
  rw [schwarzschild, conformal_field, pow_succ _ 3, pow_succ _ 2, pow_two]
  simp only [Derivation.leibniz, smul_eq_mul, conformal, map_add, Derivation.map_smul,
    Derivation.map_one_eq_zero, zero_add, hu]
  simp only [Algebra.smul_def, map_mul, map_ofNat]
  have h : algebraMap ℝ A (m/2) + algebraMap ℝ A (m/2) = algebraMap ℝ A m := by
    rw [← map_add]; congr 1; ring
  rw [← h]
  ring

def mass (E : ℝ) (P : Vec ℝ) := Real.sqrt (E^2 - ∑ i, (P i)^2)

theorem schwarzschild_charges (X : Chart M) (m : ℝ) (u : A)
    (hu : ∀ i, X.D i u = -(u^2 * X.normal i))
    (hr : ∀ r ≥ 1, ∀ x ∈ X.sphere r, M.ev x u = 1/r) (H : Mat A) :
    Charges X (schwarzschild m u) H 0 m 0 := by
  constructor
  · have ht : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (ht.const_mul (m/2))).pow 3
    have hp := h.const_mul (16 * Real.pi * m)
    rw [mul_zero, add_zero, one_pow, mul_one] at hp
    apply hp.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r h1
    have hz : 0 < r := by linarith
    rw [X.radial r h1 _ (4*m*(1 + (m/2)*(1/r))^3*(1/r)^2)]
    · field_simp; ring
    intro x hx i
    rw [iso_field X m u hu]
    simp only [conformal, map_smul, map_mul, map_pow, map_add, map_one, hr r h1 x hx, smul_eq_mul]
    ring
  · intro b
    have hz : piTensor (schwarzschild m u) H 0 = 0 := by simp [piTensor,traceK]
    rw [hz, show (fun i : I => (0 : Mat A) i b) = (0 : Vec A) from rfl]
    simp [HasFlux]

theorem schwarzschild_mass (X : Chart M) (m : ℝ) (hm : 0 ≤ m) (u : A)
    (hu : ∀ i, X.D i u = -(u^2 * X.normal i))
    (hr : ∀ r ≥ 1, ∀ x ∈ X.sphere r, M.ev x u = 1/r)
    (H : Mat A) {E : ℝ} {P : Vec ℝ} (h : Charges X (schwarzschild m u) H 0 E P) :
    mass E P = m := by
  obtain ⟨rfl,rfl⟩ := h.unique (schwarzschild_charges X m u hu hr H)
  simp [mass,Real.sqrt_sq hm]

end
end FromAxioms.ADM
