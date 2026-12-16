import FromAxioms.Curvature

/-!
# The subsidiary equations of the wave-coordinate reduction

The harmonic defect Z is the contracted Christoffel symbol with its
index lowered. Write E for G + Λg minus the scaled source. The reduced
equation sets 2E equal to twice the trace-reversed symmetrized covariant
derivative of Z. We derive its homogeneous wave equation from Bianchi.
In particular the right hand side below acts on values and first
derivatives only. No vanishing of the gauge is assumed in the bulk.
-/

namespace FromAxioms.WaveReduction
noncomputable section
open Matrix Curvature

abbrev Mat (m : ℕ) (A : Type*) := Matrix (Fin m) (Fin m) A
abbrev Conn (m : ℕ) (A : Type*) := Fin m → Mat m A
abbrev Vec (m : ℕ) (A : Type*) := Fin m → A

variable {m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
  (D : Fin m → Derivation ℝ A A) (Γ : Conn m A) (g G : Mat m A)

def gauge : Vec m A := fun b =>
  ∑ r, g b r * ∑ i, ∑ j, G i j * Γ i r j

def gradient (z : Vec m A) : Mat m A := fun a b => D a (z b)
def tr (Y : Mat m A) := ∑ a, ∑ e, G a e * Y e a

/-- Terms with no derivative of Z in the trace-reversed expression. -/
def lower (a b r : Fin m) :=
  g a b * (∑ i, ∑ j, G i j * Γ j r i) - Γ a r b - Γ b r a

def reducedTerm (z : Vec m A) (Y : Mat m A) : Mat m A := fun a b =>
  Y a b + Y b a - g a b * tr G Y + ∑ r, lower Γ g G a b r * z r

def residual (Λ : A) (source : Mat m A) := einstein D Γ g G + Λ • g - source

def Reduced (Λ : A) (source : Mat m A) :=
  let E := residual D Γ g G Λ source
  let Z := gauge Γ g G
  E + E = reducedTerm Γ g G Z (gradient D Z)

def wave (f : A) := ∑ a, ∑ e, D e (G a e * D a f)

/-- Connection corrections to the coordinate derivatives of a low tensor. -/
def correction (Y : Mat m A) (e a b : Fin m) :=
  ((Γ e)ᵀ * Y) a b + (Y * Γ e) a b

def firstOrder (z : Vec m A) (Y : Mat m A) (b : Fin m) :=
  ∑ a, ∑ e, (D e (G a e) * Y a b + D b (G a e) * Y e a +
    G a e * (D e (g a b) * tr G Y +
      correction Γ (reducedTerm Γ g G z Y) e a b -
      ∑ r, (D e (lower Γ g G a b r) * z r + lower Γ g G a b r * Y e r)))

omit [Algebra ℝ A] in
theorem contract (hg : gᵀ = g) (hi : g * G = 1) (f : Vec m A) (b : Fin m) :
    (∑ a, ∑ e, G a e * (g a b * f e)) = f b := by
  rw [Finset.sum_comm]
  have he (e : Fin m) : (∑ a, G a e * (g a b * f e)) = (g * G) b e * f e := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [show g a b = g b a from congrFun (congrFun hg b) a]
    ring
  simp [he, hi, Matrix.one_apply]

theorem trace_rule (z : Vec m A) (b : Fin m) :
    D b (tr G (gradient D z)) =
    ∑ a, ∑ e, (D b (G a e) * D e (z a) + G a e * D b (D e (z a))) := by
  simp [tr, gradient, map_sum, Derivation.leibniz, mul_comm, add_comm]

theorem reduced_derivative (z : Vec m A) (a b e : Fin m) :
    nablaLow D Γ e (reducedTerm Γ g G z (gradient D z)) a b =
      D e (D a (z b)) + D e (D b (z a)) - g a b * D e (tr G (gradient D z)) -
      D e (g a b) * tr G (gradient D z) +
      (∑ r, (D e (lower Γ g G a b r) * z r + lower Γ g G a b r * D e (z r))) -
      correction Γ (reducedTerm Γ g G z (gradient D z)) e a b := by
  simp only [nablaLow, correction, Matrix.sub_apply, dMat_apply, reducedTerm,
    gradient, map_add, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, mul_comm]
  ring

theorem subsidiary (hc : Commuting D) (hg : gᵀ = g) (hi : g * G = 1)
    (z : Vec m A) (b : Fin m) :
    divergence D Γ G (reducedTerm Γ g G z (gradient D z)) b =
      wave D G (z b) - firstOrder D Γ g G z (gradient D z) b := by
  have he := contract g G hg hi (fun e => D e (tr G (gradient D z))) b
  rw [trace_rule D G z b] at he
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr he.symm)
  simp only [divergence, wave, firstOrder, reduced_derivative, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_sub_distrib, gradient]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
    rw [hc e b]
    ring

/-- The nonlinear background enters the coefficients. No linearization
of the Einstein equations is made here. -/
theorem wave_equation (hc : Commuting D) (hg : gᵀ = g) (hi : g * G = 1)
    (ht : TorsionFree Γ) (hm : Compatible D Γ g) (Λ : A) (hΛ : ∀ e, D e Λ = 0)
    (S : Mat m A) (hs : ∀ b, divergence D Γ G S b = 0)
    (hr : Reduced D Γ g G Λ S) (b : Fin m) :
    wave D G (gauge Γ g G b) =
    firstOrder D Γ g G (gauge Γ g G) (gradient D (gauge Γ g G)) b := by
  apply sub_eq_zero.mp
  rw [← subsidiary D Γ g G hc hg hi, ← show residual D Γ g G Λ S + residual D Γ g G Λ S =
    reducedTerm Γ g G (gauge Γ g G) (gradient D (gauge Γ g G)) from hr]
  rw [divergence_add, residual, divergence_sub, hs,
    einstein_tensor_with_cosmological_constant_conserved D Γ g G hc ht hg hi hm Λ hΛ]
  simp

/-- Zero defect recovers the unreduced Einstein equation. -/
theorem full_equation (Λ : A) (S : Mat m A) (hr : Reduced D Γ g G Λ S)
    (hz : gauge Γ g G = 0) : einstein D Γ g G + Λ • g = S := by
  let E := residual D Γ g G Λ S
  have he : E + E = reducedTerm Γ g G (gauge Γ g G) (gradient D (gauge Γ g G)) := hr
  have hy : gradient D (gauge Γ g G) = 0 := by ext; simp [gradient, hz]
  rw [hy, hz, show reducedTerm Γ g G 0 0 = 0 by ext; simp [reducedTerm, tr]] at he
  have hh := congrArg ((1/2 : ℝ) • ·) he
  rw [smul_add, ← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul, smul_zero] at hh
  exact sub_eq_zero.mp hh
end
end FromAxioms.WaveReduction

/-!
# Initial data for the harmonic defect

The future conormal to the initial slice is proportional to dt. Thus
the geometric constraint is the contraction Gᵃ⁰ Eₐᵦ = 0 (summed on a).
The calculation does not require zero shift in wave coordinates.
-/
namespace FromAxioms.WaveReduction
noncomputable section
open Matrix Curvature

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
  (D : Fin (n+1) → Derivation ℝ A A) (Γ : Conn (n+1) A) (g G : Mat (n+1) A)

def normalRow (E : Mat (n+1) A) (b : Fin (n+1)) := ∑ a, G a 0 * E a b

variable {S : Type*} [CommRing S] [Algebra ℝ S] (ρ : A →ₐ[ℝ] S)

omit [Algebra ℝ A] in
theorem normal_trace (hg : gᵀ = g) (hi : g * G = 1) (b : Fin (n+1)) (t : A) :
    (∑ a, G a 0 * (g a b * t)) = if b = 0 then t else 0 := by
  have e : ∑ a, G a 0 * (g a b * t) = (g * G) b 0 * t := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [show g a b = g b a from congrFun (congrFun hg b) a]
    ring
  simp [e, hi, Matrix.one_apply, ite_mul]

theorem normal_data (hg : gᵀ = g) (hi : g * G = 1) (z : Vec (n+1) A) (Y : Mat (n+1) A)
    (hz : ∀ b, ρ (z b) = 0) (hy : ∀ i : Fin n, ∀ b, ρ (Y i.succ b) = 0)
    (b : Fin (n+1)) :
    ρ (normalRow G (reducedTerm Γ g G z Y) b) = ρ (G 0 0) * ρ (Y 0 b) := by
  simp only [normalRow, reducedTerm, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, normal_trace g G hg hi, map_add, map_sub]
  have hf : ρ (∑ a, G a 0 * Y a b) = ρ (G 0 0) * ρ (Y 0 b) := by
    simp [Fin.sum_univ_succ, hy]
  have hr : ρ (∑ a, G a 0 * (∑ r, lower Γ g G a b r * z r)) = 0 := by
    simp [hz]
  have htr : ρ (tr G Y) = ρ (∑ a, G a 0 * Y 0 a) := by
    simp [tr, Fin.sum_univ_succ, hy]
  rw [hf, hr, add_zero]
  cases b using Fin.cases
  · rw [if_pos rfl, htr, add_sub_cancel_right]
  · simp [hy]

theorem initial_velocity (hg : gᵀ = g) (hi : g * G = 1) (Λ : A) (source : Mat (n+1) A)
    (hr : Reduced D Γ g G Λ source) (hn : IsUnit (ρ (G 0 0)))
    (ht : ∀ f, ρ f = 0 → ∀ i : Fin n, ρ (D i.succ f) = 0)
    (hz : ∀ b, ρ (gauge Γ g G b) = 0)
    (he : ∀ b, ρ (normalRow G (residual D Γ g G Λ source) b) = 0) (b : Fin (n+1)) :
    ρ (D 0 (gauge Γ g G b)) = 0 := by
  let z := gauge Γ g G
  let E := residual D Γ g G Λ source
  have eq : E + E = reducedTerm Γ g G z (gradient D z) := hr
  have h0 := normal_data Γ g G ρ hg hi z (gradient D z) hz
    (fun i j => ht _ (hz j) i) b
  have hadd : normalRow G (E + E) b = normalRow G E b + normalRow G E b := by
    simp [normalRow, mul_add, Finset.sum_add_distrib]
  rw [← eq, hadd, map_add, show ρ (normalRow G E b) = 0 from he b, add_zero] at h0
  exact hn.mul_left_cancel (h0.symm.trans (mul_zero _).symm)

end
end FromAxioms.WaveReduction

/-!
# The energy current for a system of wave equations

Use the coordinate divergence form with contravariant coefficients G.
For each component the time component of the current is
f² − G⁰⁰(∂₀f)² + Gⁱʲ∂ᵢf ∂ⱼf with spatial i,j. All mixed coefficients
are allowed. Differentiation cancels the second derivatives apart from
the wave operator itself.
-/
namespace FromAxioms.WaveReduction
noncomputable section
open Matrix Curvature

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
  (D : Fin (n+1) → Derivation ℝ A A) (Γ : Conn (n+1) A) (g G : Mat (n+1) A)

def quadratic (v : Vec (n+1) A) := ∑ i, ∑ j, G i j * v i * v j
def timeRate (v : Vec (n+1) A) := ∑ i, ∑ j, D 0 (G i j) * v i * v j

def current (u : A) (v : Vec (n+1) A) (a : Fin (n+1)) :=
  (if a = 0 then u^2 + quadratic G v else 0) -
  ∑ i, 2 * (G i a * v i) * v 0

def grad (u : A) : Vec (n+1) A := fun a => D a u

theorem quadratic_rate (hs : Gᵀ = G) (f : A) :
    D 0 (quadratic G (grad D f)) = timeRate D G (grad D f) +
    ∑ i, ∑ j, 2 * (G i j * D i f) * D 0 (D j f) := by
  let X := fun i j => G i j * D i f * D 0 (D j f)
  have sym (i j) : G j i = G i j := congrFun (congrFun hs i) j
  have each (i j) : D 0 (G i j * D i f * D j f) =
      D 0 (G i j) * D i f * D j f + X i j + X j i := by
    simp only [X, sym j i, Derivation.leibniz, smul_eq_mul]
    ring
  simp only [quadratic, grad, map_sum, each, Finset.sum_add_distrib, timeRate]
  rw [Finset.sum_comm (f := fun i j => X j i), add_assoc]
  congr 1
  simp only [X, ← Finset.sum_add_distrib, two_mul, add_mul]

theorem current_div (hs : Gᵀ = G) (hc : Commuting D) (f : A) :
    (∑ a, D a (current G f (grad D f) a)) =
    2 * f * D 0 f + timeRate D G (grad D f) - 2 * wave D G f * D 0 f := by
  have ht (w : A) : (∑ a : Fin (n+1), D a (if a = 0 then w else 0)) = D 0 w := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have each (i j : Fin (n+1)) :
      D j (2 * (G i j * D i f) * D 0 f) =
      2 * (G i j * D i f) * D 0 (D j f) + 2 * D j (G i j * D i f) * D 0 f := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc j 0, two_mul, map_add]
    ring
  have sq : D 0 (f^2) = 2 * f * D 0 f := by
    rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
  simp only [current, map_sub, Finset.sum_sub_distrib, ht, map_add, sq,
    quadratic_rate D G hs, map_sum, grad, each, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => 2 * (G i j * D i f) * D 0 (D j f)),
    Finset.sum_comm (f := fun j i => 2 * D j (G i j * D i f) * D 0 f)]
  simp only [wave, Finset.sum_mul, Finset.mul_sum]
  ring

def total (z : Vec (n+1) A) (Y : Mat (n+1) A) (a : Fin (n+1)) :=
  ∑ b, current G (z b) (fun i => Y i b) a

def size (z : Vec (n+1) A) (Y : Mat (n+1) A) :=
  ∑ b, ((z b)^2 + ∑ i, (Y i b)^2)

def change (Y : Mat (n+1) A) :=
  ∑ b, timeRate D G (fun i => Y i b)

def forcing (z : Vec (n+1) A) (Y : Mat (n+1) A) :=
  ∑ b, (2 * z b * Y 0 b - 2 * firstOrder D Γ g G z Y b * Y 0 b)

theorem total_div (hs : Gᵀ = G) (hc : Commuting D) (z : Vec (n+1) A)
    (hw : ∀ b, wave D G (z b) = firstOrder D Γ g G z (gradient D z) b) :
    (∑ a, D a (total G z (gradient D z) a)) =
      change D G (gradient D z) + forcing D Γ g G z (gradient D z) := by
  simp only [total, map_sum]
  rw [Finset.sum_comm, change, forcing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have h := current_div D G hs hc (z b)
  rw [hw] at h
  rw [show (fun i => gradient D z i b) = grad D (z b) from rfl, h]
  change _ = _ + (2 * z b * D 0 (z b) - 2 * _ * D 0 (z b))
  ring

/-- Slice integrals on a smooth slab with no spatial boundary flux
(for instance periodic spatial coordinates). Vanishing of the integral
of a square on every slice separates smooth fields. -/
structure Slices where
  finish : ℝ
  nonneg : 0 ≤ finish
  integral : ℝ → A →ₗ[ℝ] ℝ
  time : ∀ t ∈ Set.Icc 0 finish, ∀ u,
    HasDerivAt (fun s => integral s u) (integral t (D 0 u)) t
  spatial : ∀ t ∈ Set.Icc 0 finish, ∀ (i : Fin n) u, integral t (D i.succ u) = 0
  positive : ∀ t ∈ Set.Icc 0 finish, ∀ u, 0 ≤ integral t (u^2)
  faithful : ∀ u, (∀ t ∈ Set.Icc 0 finish, integral t (u^2) = 0) → u = 0

variable {D}
variable (I : Slices D)

/-- Uniform spacelikeness and L² bounds on coefficients. These inequalities
are for arbitrary independent test values and gradients, without an
equation of motion or any restriction on their initial data. -/
structure Bounds (c : ℝ) : Prop where
  coercive : ∀ t ∈ Set.Icc 0 I.finish, ∀ z Y,
    I.integral t (size z Y) ≤ c * I.integral t (total G z Y 0)
  metric : ∀ t ∈ Set.Icc 0 I.finish, ∀ z Y,
    I.integral t (change D G Y) ≤ c * I.integral t (size z Y)
  lowerOrder : ∀ t ∈ Set.Icc 0 I.finish, ∀ z Y,
    I.integral t (∑ b, (firstOrder D Γ g G z Y b)^2) ≤ c * I.integral t (size z Y)
  positive : 0 < c

theorem Slices.component (z : Vec (n+1) A) (Y : Mat (n+1) A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 I.finish) (b : Fin (n+1)) :
    I.integral t ((z b)^2) ≤ I.integral t (size z Y) := by
  simp only [size, map_sum, map_add]
  have h (j : Fin (n+1)) : 0 ≤ ∑ i, I.integral t ((Y i j)^2) :=
    Finset.sum_nonneg (fun i _ => I.positive t ht _)
  exact le_trans (le_add_of_nonneg_right (h b))
    (Finset.single_le_sum (f := fun j => I.integral t ((z j)^2) +
      ∑ i, I.integral t ((Y i j)^2)) (fun j _ => add_nonneg (I.positive t ht _) (h j))
      (Finset.mem_univ b))

theorem Slices.young {t : ℝ} (ht : t ∈ Set.Icc 0 I.finish) (x y f : A) :
    I.integral t (2*x*y - 2*f*y) ≤
      2 * (I.integral t (x^2) + I.integral t (y^2)) + I.integral t (f^2) := by
  have hx := I.positive t ht (x-y)
  have hf := I.positive t ht (f+y)
  rw [sub_sq, map_add, map_sub] at hx
  rw [add_sq, map_add, map_add] at hf
  rw [map_sub]
  linarith only [hx,hf,I.positive t ht x]

theorem force_bound (z : Vec (n+1) A) (Y : Mat (n+1) A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 I.finish) :
    I.integral t (forcing D Γ g G z Y) ≤ 2 * I.integral t (size z Y) +
      I.integral t (∑ b, (firstOrder D Γ g G z Y b)^2) := by
  rw [forcing, size, map_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  rw [map_add, map_sum]
  have h0 : I.integral t ((Y 0 b)^2) ≤ ∑ i, I.integral t ((Y i b)^2) :=
    Finset.single_le_sum (f := fun i => I.integral t ((Y i b)^2))
      (fun i _ => I.positive t ht _) (Finset.mem_univ 0)
  exact (I.young ht (z b) (Y 0 b) (firstOrder D Γ g G z Y b)).trans (by gcongr)

theorem energy_rate (hs : Gᵀ = G) (hc : Commuting D) (z : Vec (n+1) A)
    (hw : ∀ b, wave D G (z b) = firstOrder D Γ g G z (gradient D z) b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 I.finish) :
    HasDerivAt (fun s => I.integral s (total G z (gradient D z) 0))
      (I.integral t (change D G (gradient D z)) +
      I.integral t (forcing D Γ g G z (gradient D z))) t := by
  have h := congrArg (I.integral t) (total_div D Γ g G hs hc z hw)
  rw [Fin.sum_univ_succ, map_add, map_add, map_sum] at h
  simp only [I.spatial t ht, Finset.sum_const_zero, add_zero] at h
  rw [← h]
  exact I.time t ht _

theorem estimate {c : ℝ} (bounds : Bounds Γ g G I c)
    (z : Vec (n+1) A) (Y : Mat (n+1) A) {t : ℝ} (ht : t ∈ Set.Icc 0 I.finish) :
    I.integral t (change D G Y) + I.integral t (forcing D Γ g G z Y) ≤
      ((2 + 2*c)*c) * I.integral t (total G z Y 0) := by
  have hb := mul_le_mul_of_nonneg_left (bounds.coercive t ht z Y)
    (show 0 ≤ 2 + 2*c by linarith only [bounds.positive])
  linarith only [hb, bounds.metric t ht z Y, bounds.lowerOrder t ht z Y,
    force_bound Γ g G I z Y ht]

/-- The integrating factor proof, including both endpoints. -/
theorem gronwall {E F : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (h0 : E 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (F t) t)
    (hb : ∀ t ∈ Set.Icc 0 T, F t ≤ c * E t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    E t ≤ 0 := by
  let f := fun x => Real.exp (-c*x) * E x
  have der (x : ℝ) (hx : x ∈ Set.Icc 0 T) :
      HasDerivAt f (Real.exp (-c*x) * (F x - c * E x)) x := by
    have he := (((hasDerivAt_id' x).const_mul (-c)).exp.mul (hd x hx))
    rw [show Real.exp (-c*x) * (F x - c * E x) =
      Real.exp (-c*x) * (-c * 1) * E x + Real.exp (-c*x) * F x by ring]
    exact he
  have mono : AntitoneOn f (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(der x (interior_subset hx)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hb x (interior_subset hx)))
  have h := mono (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  have e : Real.exp (-c*t) * E t ≤ 0 := by simpa [f,h0] using h
  exact nonpos_of_mul_nonpos_right e (Real.exp_pos _)

theorem wave_unique {c : ℝ} (bounds : Bounds Γ g G I c)
    (hs : Gᵀ = G) (hc : Commuting D) (z : Vec (n+1) A)
    (hw : ∀ b, wave D G (z b) = firstOrder D Γ g G z (gradient D z) b)
    (h0 : I.integral 0 (total G z (gradient D z) 0) = 0) : z = 0 := by
  funext b
  apply I.faithful
  intro t ht
  have he := gronwall I.nonneg h0 (fun t ht => energy_rate Γ g G I hs hc z hw ht)
    (fun t ht => estimate Γ g G I bounds z (gradient D z) ht) ht
  exact le_antisymm ((I.component z (gradient D z) ht b).trans
    ((bounds.coercive t ht z _).trans (mul_nonpos_of_nonneg_of_nonpos bounds.positive.le he)))
    (I.positive t ht _ )

/-- Propagation on a regular slab. The only gauge data imposed are the
initial coordinate condition and the geometric normal constraints. -/
theorem propagation {S : Type*} [CommRing S] [Algebra ℝ S]
    (ρ : A →ₐ[ℝ] S) (htan : ∀ f, ρ f = 0 → ∀ i : Fin n, ρ (D i.succ f) = 0)
    (hzero : ∀ f, ρ f = 0 → I.integral 0 f = 0)
    {c : ℝ} (bounds : Bounds Γ g G I c) (hn : IsUnit (ρ (G 0 0)))
    (hc : Commuting D) (hg : gᵀ = g) (hi : g * G = 1)
    (ht : TorsionFree Γ) (hm : Compatible D Γ g)
    (Λ : A) (hΛ : ∀ a, D a Λ = 0) (source : Mat (n+1) A)
    (hs : ∀ b, divergence D Γ G source b = 0)
    (hr : Reduced D Γ g G Λ source)
    (hz : ∀ b, ρ (gauge Γ g G b) = 0)
    (he : ∀ b, ρ (normalRow G (residual D Γ g G Λ source) b) = 0) :
    gauge Γ g G = 0 ∧ einstein D Γ g G + Λ • g = source ∧
    ∀ b, normalRow G (residual D Γ g G Λ source) b = 0 := by
  have hg' : Gᵀ = G := by
    have e := congrArg Matrix.transpose hi
    rw [transpose_mul, hg, transpose_one] at e
    exact left_inv_eq_right_inv e hi
  have hdata (a b : Fin (n+1)) : ρ (D a (gauge Γ g G b)) = 0 := by
    cases a using Fin.cases
    · exact initial_velocity D Γ g G ρ hg hi Λ source hr hn htan hz he b
    · exact htan _ (hz b) _
  have hw := wave_equation D Γ g G hc hg hi ht hm Λ hΛ source hs hr
  have hZ : gauge Γ g G = 0 := by
    apply wave_unique Γ g G I bounds hg' hc _ hw
    apply hzero
    simp [total, current, quadratic, gradient, hz, hdata]
  have hE := full_equation D Γ g G Λ source hr hZ
  exact ⟨hZ, hE, fun b => by simp [normalRow, residual, hE]⟩

end
end FromAxioms.WaveReduction
