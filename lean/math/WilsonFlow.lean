import math.WilsonFrobenius

/-!
# One-parameter subgroups

`Flow R` is a one-parameter subgroup of the gauge group on which the representation ρ is not
trivial. Only its expansion at time zero is used: ρ(γ t) = 1 + t X + O(t²) with X ≠ 0. A finite
group has no such subgroup, and SU(n) has one for n ≥ 2.

The main estimate (`plaquette_flow`) moves the four links of a plaquette along the flow by
s a₁, …, s a₄. When the links are close to the identity, the plaquette moves like the flow for the
time s(a₁ + a₂ - a₃ - a₄). The errors in the first and in the second difference are proportional
to the distance of the links from the identity.
-/

set_option autoImplicit false

namespace Theory.WilsonFlow
open Filter Topology Theory.WilsonTransfer Theory.WilsonFrobenius
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- A one-parameter subgroup with a nonzero velocity in the representation ρ. -/
structure Flow where
  path : ℝ → G
  add : ∀ s t, path (s + t) = path s * path t
  X : Matrix N N ℂ
  ne : X ≠ 0
  bend : ℝ
  expand : ∀ t, ‖R.ρ (path t) - 1 - t • X‖ ≤ bend * t^2

namespace Flow
variable {R} (Γ : Flow R)

theorem zero : Γ.path 0 = 1 := by
  have h := Γ.add 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem neg (t : ℝ) : Γ.path (-t) = (Γ.path t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← Γ.add,neg_add_cancel,Γ.zero]

theorem bend_nonneg : 0 ≤ Γ.bend := by simpa using (norm_nonneg _).trans (Γ.expand 1)

theorem speed : 0 < ‖Γ.X‖ := norm_pos_iff.mpr Γ.ne

theorem repeated (t : ℝ) (n : ℕ) :
    ‖R.ρ (Γ.path (n * t)) - 1‖ ≤ n * ‖R.ρ (Γ.path t) - 1‖ := by
  induction n with
  | zero => simp [Γ.zero]
  | succ n ih =>
    have e : ((n+1 : ℕ) : ℝ) * t = n * t + t := by push_cast; ring
    have a := norm_mul_sub R (Γ.path (n * t)) (Γ.path t) 1 1
    rw [mul_one,map_one] at a
    rw [e,Γ.add]
    push_cast
    linarith only [a,ih]

/-- The flow has speed at most ‖X‖. -/
theorem lip (t : ℝ) : ‖R.ρ (Γ.path t) - 1‖ ≤ |t| * ‖Γ.X‖ := by
  have k : ∀ n : ℕ, ‖R.ρ (Γ.path t) - 1‖ ≤ |t| * ‖Γ.X‖ + Γ.bend * t^2 / (n+1 : ℕ) := by
    intro n
    have p : (0:ℝ) < (n+1 : ℕ) := by positivity
    have a := Γ.repeated (t / (n+1 : ℕ)) (n+1)
    rw [mul_div_cancel₀ _ p.ne'] at a
    have b := norm_add_le (R.ρ (Γ.path (t / (n+1 : ℕ))) - 1 - (t / (n+1 : ℕ)) • Γ.X)
      ((t / (n+1 : ℕ)) • Γ.X)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos p] at b
    have c := a.trans (mul_le_mul_of_nonneg_left
      (b.trans (add_le_add (Γ.expand _) le_rfl)) p.le)
    refine c.trans_eq ?_
    field_simp
    ring
  have l : Tendsto (fun n : ℕ => |t| * ‖Γ.X‖ + Γ.bend * t^2 / (n+1 : ℕ)) atTop
      (𝓝 (|t| * ‖Γ.X‖ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (Γ.bend * t^2) |>.comp
      (tendsto_add_atTop_nat 1))
  rw [add_zero] at l
  exact ge_of_tendsto l (Eventually.of_forall k)

theorem opposite (t : ℝ) : R.ρ (Γ.path t) + R.ρ (Γ.path (-t)) - (2:ℝ) • (1 : Matrix N N ℂ) =
    -((R.ρ (Γ.path t) - 1)ᴴ * (R.ρ (Γ.path t) - 1)) := by
  rw [Γ.neg,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,star_mul_self,
    R.unitary,two_smul]
  noncomm_ring

theorem second (t : ℝ) :
    ‖R.ρ (Γ.path t) + R.ρ (Γ.path (-t)) - (2:ℝ) • (1 : Matrix N N ℂ)‖ ≤ (t * ‖Γ.X‖)^2 := by
  rw [Γ.opposite,norm_neg]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.frobenius_norm_conjTranspose,← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Γ.lip t) 2).trans_eq ?_
  rw [mul_pow,sq_abs,mul_pow]

/-- The energy of the flow. -/
theorem energy (t : ℝ) :
    -(R.ρ (Γ.path t) + R.ρ (Γ.path (-t)) - (2:ℝ) • (1 : Matrix N N ℂ)).trace.re ≤
      (t * ‖Γ.X‖)^2 := by
  rw [Γ.opposite,Matrix.trace_neg,Complex.neg_re,neg_neg,← inner_def,real_inner_self_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Γ.lip t) 2).trans_eq ?_
  rw [mul_pow,sq_abs,mul_pow]

end Flow

/-! ## Families which are smooth in the flow time -/

section
variable {ι : Type}

/-- The family F has first differences of size w s and second differences of size w s², with one
constant for all members and all |s| ≤ 1. -/
def Smooth (w : ι → ℝ) (F : ι → ℝ → Matrix N N ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i s, |s| ≤ 1 → ‖F i s‖ ≤ C * w i ∧ ‖F i s - F i 0‖ ≤ C * w i * |s| ∧
    ‖F i s + F i (-s) - (2:ℝ) • F i 0‖ ≤ C * w i * s^2

variable {w w' : ι → ℝ} {F E : ι → ℝ → Matrix N N ℂ}

theorem Smooth.const (hw : ∀ i, 0 ≤ w i) {M : ι → Matrix N N ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖M i‖ ≤ C * w i) : Smooth w fun i _ => M i := by
  refine ⟨C,hC,fun i s _ => ⟨h i,?_,?_⟩⟩
  · rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg hC (hw i)) (abs_nonneg s)
  rw [← two_smul ℝ,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg hC (hw i)) (sq_nonneg s)

theorem Smooth.add (h : Smooth w F) (h' : Smooth w E) : Smooth w fun i s => F i s + E i s := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨D,hD,v⟩ := h'
  refine ⟨C + D,add_nonneg hC hD,fun i s hs => ?_⟩
  obtain ⟨a,b,c⟩ := u i s hs
  obtain ⟨a',b',c'⟩ := v i s hs
  refine ⟨(norm_add_le _ _).trans (by linarith only [a,a']),?_,?_⟩
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith only [b,b'])
  have e : F i s + E i s + (F i (-s) + E i (-s)) - (2:ℝ) • (F i 0 + E i 0) =
      (F i s + F i (-s) - (2:ℝ) • F i 0) + (E i s + E i (-s) - (2:ℝ) • E i 0) := by
    rw [smul_add]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith only [c,c'])

theorem Smooth.mul (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (h : Smooth w F)
    (h' : Smooth w' E) : Smooth (fun i => w i * w' i) fun i s => F i s * E i s := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨D,hD,v⟩ := h'
  refine ⟨4 * (C * D),by positivity,fun i s hs => ?_⟩
  have z : |(0:ℝ)| ≤ 1 := by simp
  have hs' : |-s| ≤ 1 := by rwa [abs_neg]
  obtain ⟨a,b,c⟩ := u i s hs
  obtain ⟨a',b',c'⟩ := v i s hs
  obtain ⟨a0,-,-⟩ := u i 0 z
  obtain ⟨a0',-,-⟩ := v i 0 z
  obtain ⟨-,bm,-⟩ := u i (-s) hs'
  obtain ⟨-,bm',-⟩ := v i (-s) hs'
  rw [abs_neg] at bm bm'
  have p : 0 ≤ C * w i := mul_nonneg hC (hw i)
  have p' : 0 ≤ D * w' i := mul_nonneg hD (hw' i)
  have s0 := abs_nonneg s
  have ss : |s| * |s| = s^2 := by rw [← sq,sq_abs]
  refine ⟨(norm_mul_le _ _).trans ?_,?_,?_⟩
  · have := mul_le_mul a a' (norm_nonneg _) p
    nlinarith only [this,mul_nonneg p p']
  · have e : F i s * E i s - F i 0 * E i 0 =
        (F i s - F i 0) * E i s + F i 0 * (E i s - E i 0) := by noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have k := mul_le_mul b a' (norm_nonneg _) (mul_nonneg p s0)
    have l := mul_le_mul a0 b' (norm_nonneg _) p
    nlinarith only [k,l,mul_nonneg (mul_nonneg p p') s0]
  have e : F i s * E i s + F i (-s) * E i (-s) - (2:ℝ) • (F i 0 * E i 0) =
      (F i s + F i (-s) - (2:ℝ) • F i 0) * E i 0 + F i 0 * (E i s + E i (-s) - (2:ℝ) • E i 0) +
        ((F i s - F i 0) * (E i s - E i 0) + (F i (-s) - F i 0) * (E i (-s) - E i 0)) := by
    simp only [two_smul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))).trans ?_)
  have s2 := sq_nonneg s
  have k1 := mul_le_mul c a0' (norm_nonneg _) (mul_nonneg p s2)
  have k2 := mul_le_mul a0 c' (norm_nonneg _) p
  have k3 := mul_le_mul b b' (norm_nonneg _) (mul_nonneg p s0)
  have k4 := mul_le_mul bm bm' (norm_nonneg _) (mul_nonneg p s0)
  have t : C * w i * |s| * (D * w' i * |s|) = C * w i * (D * w' i) * s^2 := by
    rw [← ss]
    ring
  rw [t] at k3 k4
  linarith only [k1,k2,k3,k4]

theorem Smooth.congr (h : Smooth w F) (e : ∀ i s, E i s = F i s) : Smooth w E := by
  obtain ⟨C,hC,u⟩ := h
  exact ⟨C,hC,fun i s hs => by simpa only [e] using u i s hs⟩

theorem Smooth.path {R : Colour G N} (Γ : Flow R) (c : ℝ) :
    Smooth (fun _ : ι => (1:ℝ)) fun _ s => R.ρ (Γ.path (s * c)) := by
  refine ⟨√(Fintype.card N) + |c| * ‖Γ.X‖ + (c * ‖Γ.X‖)^2,by positivity,fun i s hs => ?_⟩
  have a := Γ.lip (s * c)
  have b := Γ.second (s * c)
  have n0 := Real.sqrt_nonneg (Fintype.card N : ℝ)
  have c0 : 0 ≤ |c| * ‖Γ.X‖ := by positivity
  have c1 := sq_nonneg (c * ‖Γ.X‖)
  have s0 := abs_nonneg s
  have s2 := sq_nonneg s
  dsimp only
  rw [zero_mul,Γ.zero,map_one,mul_one,neg_mul]
  refine ⟨?_,a.trans ?_,b.trans ?_⟩
  · rw [norm_rho]
    linarith only [c0,c1]
  · rw [abs_mul]
    nlinarith only [mul_nonneg n0 s0,mul_nonneg c1 s0]
  have e : (s * c * ‖Γ.X‖)^2 = (c * ‖Γ.X‖)^2 * s^2 := by ring
  rw [e]
  nlinarith only [mul_nonneg n0 s2,mul_nonneg c0 s2]

end

/-! ## A plaquette whose links move along the flow -/

section
variable {R} (Γ : Flow R)

/-- The product around a plaquette after its four links have moved along the flow. -/
def bent (a : Fin 4 → ℝ) (u : Fin 4 → G) (s : ℝ) : G :=
  u 0 * Γ.path (s * a 0) * (u 1 * Γ.path (s * a 1) *
    ((u 2 * Γ.path (s * a 2))⁻¹ * (u 3 * Γ.path (s * a 3))⁻¹))

/-- The total distance of four links from the identity. -/
def strain (R : Colour G N) (u : Fin 4 → G) : ℝ :=
  ‖R.ρ (u 0) - 1‖ + ‖R.ρ (u 1) - 1‖ + ‖R.ρ (u 2) - 1‖ + ‖R.ρ (u 3) - 1‖

theorem bent_zero (a : Fin 4 → ℝ) (u : Fin 4 → G) :
    bent Γ a u 0 = u 0 * (u 1 * ((u 2)⁻¹ * (u 3)⁻¹)) := by
  simp only [bent,zero_mul,Γ.zero,mul_one]

theorem bent_smooth (a : Fin 4 → ℝ) : Smooth (strain R) fun (u : Fin 4 → G) s =>
    R.ρ (bent Γ a u s) - R.ρ (Γ.path (s * (a 0 + a 1 - a 2 - a 3))) := by
  have w0 (u : Fin 4 → G) : 0 ≤ strain R u := by unfold strain; positivity
  have one (_ : Fin 4 → G) : (0:ℝ) ≤ 1 := zero_le_one
  have n0 := Real.sqrt_nonneg (Fintype.card N : ℝ)
  have link (j : Fin 4) : Smooth (fun _ => (1:ℝ)) fun (u : Fin 4 → G) (_ : ℝ) => R.ρ (u j) :=
    Smooth.const one n0 fun u => by rw [norm_rho,mul_one]
  have back (j : Fin 4) : Smooth (fun _ => (1:ℝ)) fun (u : Fin 4 → G) (_ : ℝ) => R.ρ (u j)⁻¹ :=
    Smooth.const one n0 fun u => by rw [norm_rho,mul_one]
  have near (j : Fin 4) (u : Fin 4 → G) : ‖R.ρ (u j) - 1‖ ≤ 1 * strain R u := by
    have h0 := norm_nonneg (R.ρ (u 0) - 1)
    have h1 := norm_nonneg (R.ρ (u 1) - 1)
    have h2 := norm_nonneg (R.ρ (u 2) - 1)
    have h3 := norm_nonneg (R.ρ (u 3) - 1)
    rw [one_mul]
    unfold strain
    fin_cases j
    · change ‖R.ρ (u 0) - 1‖ ≤ _; linarith only [h1,h2,h3]
    · change ‖R.ρ (u 1) - 1‖ ≤ _; linarith only [h0,h2,h3]
    · change ‖R.ρ (u 2) - 1‖ ≤ _; linarith only [h0,h1,h3]
    · change ‖R.ρ (u 3) - 1‖ ≤ _; linarith only [h0,h1,h2]
  have small (j : Fin 4) : Smooth (strain R) fun (u : Fin 4 → G) (_ : ℝ) => R.ρ (u j) - 1 :=
    Smooth.const w0 zero_le_one (near j)
  have small' (j : Fin 4) : Smooth (strain R) fun (u : Fin 4 → G) (_ : ℝ) => R.ρ (u j)⁻¹ - 1 :=
    Smooth.const w0 zero_le_one fun u => by
      have a := norm_inv_sub R (u j) 1
      rw [inv_one,map_one] at a
      rw [a]
      exact near j u
  have E (c : ℝ) : Smooth (fun _ : Fin 4 → G => (1:ℝ)) fun _ s => R.ρ (Γ.path (s * c)) :=
    Smooth.path Γ c
  have m {F K : (Fin 4 → G) → ℝ → Matrix N N ℂ} (h : Smooth (fun _ => (1:ℝ)) F)
      (h' : Smooth (fun _ => (1:ℝ)) K) : Smooth (fun _ => (1:ℝ)) fun u s => F u s * K u s := by
    simpa only [mul_one] using Smooth.mul one one h h'
  have l {F K : (Fin 4 → G) → ℝ → Matrix N N ℂ} (h : Smooth (strain R) F)
      (h' : Smooth (fun _ => (1:ℝ)) K) : Smooth (strain R) fun u s => F u s * K u s := by
    simpa only [mul_one] using Smooth.mul w0 one h h'
  have r {F K : (Fin 4 → G) → ℝ → Matrix N N ℂ} (h : Smooth (fun _ => (1:ℝ)) F)
      (h' : Smooth (strain R) K) : Smooth (strain R) fun u s => F u s * K u s := by
    simpa only [one_mul] using Smooth.mul one w0 h h'
  -- the tail of the product after the third link
  have t3 := m (m (E (-a 3)) (back 3)) (E 0)
  have t2 := m (m (E (-a 2)) (back 2)) (m (E (-a 3)) (back 3))
  have t1 := m (E (a 1)) t2
  have t0 := m (m (E (a 0)) (link 1)) t1
  have k0 := l (small 0) t0
  have k1 := r (E (a 0)) (l (small 1) t1)
  have k2 := r (m (m (E (a 0)) (E (a 1))) (E (-a 2)))
    (l (small' 2) (m (E (-a 3)) (back 3)))
  have k3 := r (m (m (m (E (a 0)) (E (a 1))) (E (-a 2))) (E (-a 3))) (small' 3)
  refine ((k0.add k1).add (k2.add k3)).congr fun u s => ?_
  have p (c : ℝ) : (Γ.path (s * c))⁻¹ = Γ.path (s * -c) := by rw [mul_neg,Γ.neg]
  have q : R.ρ (Γ.path (s * (a 0 + a 1 - a 2 - a 3))) = R.ρ (Γ.path (s * a 0)) *
      R.ρ (Γ.path (s * a 1)) * R.ρ (Γ.path (s * -a 2)) * R.ρ (Γ.path (s * -a 3)) := by
    rw [← map_mul,← map_mul,← map_mul,← Γ.add,← Γ.add,← Γ.add]
    congr 2
    ring
  have v : R.ρ (bent Γ a u s) = R.ρ (u 0) * R.ρ (Γ.path (s * a 0)) * R.ρ (u 1) *
      R.ρ (Γ.path (s * a 1)) * R.ρ (Γ.path (s * -a 2)) * R.ρ (u 2)⁻¹ *
        R.ρ (Γ.path (s * -a 3)) * R.ρ (u 3)⁻¹ := by
    simp only [bent,mul_inv_rev,map_mul,p,mul_assoc]
  rw [q,v]
  noncomm_ring

/-- **A plaquette moves like the flow when its links are close to the identity.** The constant
depends only on the four coefficients. -/
theorem plaquette_flow (a : Fin 4 → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin 4 → G) (s : ℝ), |s| ≤ 1 →
    ‖R.ρ (bent Γ a u s) - R.ρ (bent Γ a u 0) -
        (R.ρ (Γ.path (s * (a 0 + a 1 - a 2 - a 3))) - 1)‖ ≤ C * strain R u * |s| ∧
      ‖R.ρ (bent Γ a u s) + R.ρ (bent Γ a u (-s)) - (2:ℝ) • R.ρ (bent Γ a u 0) -
        (R.ρ (Γ.path (s * (a 0 + a 1 - a 2 - a 3))) +
          R.ρ (Γ.path (-(s * (a 0 + a 1 - a 2 - a 3)))) - (2:ℝ) • (1 : Matrix N N ℂ))‖ ≤
            C * strain R u * s^2 := by
  obtain ⟨C,hC,h⟩ := bent_smooth Γ a
  refine ⟨C,hC,fun u s hs => ?_⟩
  obtain ⟨-,b,c⟩ := h u s hs
  dsimp only at b c
  rw [zero_mul,Γ.zero,map_one] at b c
  refine ⟨(congrArg _ ?_).trans_le b,(congrArg _ ?_).trans_le c⟩
  · abel
  rw [neg_mul,smul_sub]
  abel

end

end
end Theory.WilsonFlow
