import math.WilsonFollow
import math.WilsonBend

/-!
# A change near one site

Let u, v, w be three fields of unitary matrices which differ only on the links near a site p. The
statement `Bump A p u v w K r n ρ s` says that v - u and w - u are the multiples r K and -r K of one
skew matrix K up to an error ρ, and that v + w - 2u is (r K)² up to an error s. The errors are sums
over all links near p. A change of gauge which is nearly constant near p preserves this structure
(`Bump.regauge`). A field at the changed links loses a factor B/|brick A m| with each block average,
since each link is used in B of the |brick A m| members of an average (`column`).
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The links with directions in A whose first site is close to p. -/
def near (A : Finset Axis) (p : Axis → ℤ) : Finset Cell := (brick A 2).image (p + ·) ×ˢ A

theorem mem_near {A : Finset Axis} {p : Axis → ℤ} {e : Cell} :
    e ∈ near A p ↔ e.1 - p ∈ brick A 2 ∧ e.2 ∈ A := by
  rw [near,mem_product,mem_image]
  refine and_congr_left fun _ => ⟨?_,fun h => ⟨_,h,add_sub_cancel _ _⟩⟩
  rintro ⟨b,hb,h⟩
  rwa [← h,add_sub_cancel_left]

/-- Three fields which differ near the site p. -/
structure Bump (A : Finset Axis) (p : Axis → ℤ) (u v w : Cell → Uni N) (K : Matrix N N ℂ)
    (r : Cell → ℝ) (n ρ s : ℝ) : Prop where
  skew : Kᴴ = -K
  out : ∀ e, e.2 ∈ A → e ∉ near A p → v e = u e ∧ w e = u e ∧ r e = 0
  first : ∑ e ∈ near A p, ‖r e • K‖ ≤ n
  rest : ∑ e ∈ near A p, (‖(v e : Matrix N N ℂ) - (u e : Matrix N N ℂ) - r e • K‖ +
    ‖(w e : Matrix N N ℂ) - (u e : Matrix N N ℂ) + r e • K‖) ≤ ρ
  second : ∑ e ∈ near A p, ‖(v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ) -
    (r e • K) * (r e • K)‖ ≤ s

omit [Extra] in
theorem swap_ends (a b o : Uni N) (M : Matrix N N ℂ) :
    ‖(a : Matrix N N ℂ) * M * (b : Matrix N N ℂ)ᴴ - (o : Matrix N N ℂ) * M * (o : Matrix N N ℂ)ᴴ‖ ≤
      (‖(a : Matrix N N ℂ) - o‖ + ‖(b : Matrix N N ℂ) - o‖) * ‖M‖ := by
  have e : (a : Matrix N N ℂ) * M * (b : Matrix N N ℂ)ᴴ - (o : Matrix N N ℂ) * M * (o : Matrix N N ℂ)ᴴ =
      ((a : Matrix N N ℂ) - (o : Matrix N N ℂ)) * M * (b : Matrix N N ℂ)ᴴ +
        (o : Matrix N N ℂ) * (M * ((b : Matrix N N ℂ) - (o : Matrix N N ℂ))ᴴ) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul_star,norm_uni_mul,add_mul]
  refine add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq ?_)
  rw [Matrix.frobenius_norm_conjTranspose,mul_comm]

namespace Bump
variable {A : Finset Axis} {p : Axis → ℤ} {u v w : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ}
  {n ρ s : ℝ}

theorem n0 (h : Bump A p u v w K r n ρ s) : 0 ≤ n := (sum_nonneg fun _ _ => norm_nonneg _).trans h.first

theorem ρ0 (h : Bump A p u v w K r n ρ s) : 0 ≤ ρ :=
  (sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h.rest

theorem s0 (h : Bump A p u v w K r n ρ s) : 0 ≤ s := (sum_nonneg fun _ _ => norm_nonneg _).trans h.second

theorem mono (h : Bump A p u v w K r n ρ s) {n' ρ' s' : ℝ} (hn : n ≤ n') (hρ : ρ ≤ ρ') (hs : s ≤ s') :
    Bump A p u v w K r n' ρ' s' :=
  ⟨h.skew,h.out,h.first.trans hn,h.rest.trans hρ,h.second.trans hs⟩

theorem first_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) : ‖r e • K‖ ≤ n := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => ‖r e • K‖) (fun _ _ => norm_nonneg _) k).trans h.first
  · rw [(h.out e he k).2.2,zero_smul,norm_zero]
    exact h.n0

theorem rest_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) :
    ‖(v e : Matrix N N ℂ) - u e - r e • K‖ + ‖(w e : Matrix N N ℂ) - u e + r e • K‖ ≤ ρ := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => ‖(v e : Matrix N N ℂ) - u e - r e • K‖ +
      ‖(w e : Matrix N N ℂ) - u e + r e • K‖) (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        k).trans h.rest
  · obtain ⟨a,b,c⟩ := h.out e he k
    rw [a,b,c,zero_smul,sub_self,sub_zero,add_zero,norm_zero,add_zero]
    exact h.ρ0

theorem second_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) :
    ‖(v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)‖ ≤ s := by
  by_cases k : e ∈ near A p
  · exact (single_le_sum (f := fun e => ‖(v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) -
      (r e • K) * (r e • K)‖) (fun _ _ => norm_nonneg _) k).trans h.second
  · obtain ⟨a,b,c⟩ := h.out e he k
    rw [a,b,c,zero_smul,mul_zero,sub_zero,two_smul,sub_self,norm_zero]
    exact h.s0

/-- The first differences. -/
theorem up_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) :
    ‖(v e : Matrix N N ℂ) - u e‖ ≤ n + ρ := by
  have a := h.first_le he
  have b := h.rest_le he
  have c := norm_nonneg ((w e : Matrix N N ℂ) - u e + r e • K)
  have d := norm_add_le (r e • K) ((v e : Matrix N N ℂ) - u e - r e • K)
  rw [add_sub_cancel] at d
  linarith only [a,b,c,d]

theorem down_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) :
    ‖(w e : Matrix N N ℂ) - u e‖ ≤ n + ρ := by
  have a := h.first_le he
  have b := h.rest_le he
  have c := norm_nonneg ((v e : Matrix N N ℂ) - u e - r e • K)
  have d := norm_sub_le ((w e : Matrix N N ℂ) - u e + r e • K) (r e • K)
  rw [add_sub_cancel_right] at d
  linarith only [a,b,c,d]

/-- The second difference. -/
theorem bend_le (h : Bump A p u v w K r n ρ s) {e : Cell} (he : e.2 ∈ A) :
    ‖(v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ)‖ ≤ n^2 + s := by
  have a := h.first_le he
  have b := h.second_le he
  have c := norm_mul_le (r e • K) (r e • K)
  have d := norm_add_le ((r e • K) * (r e • K))
    ((v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K))
  rw [add_sub_cancel] at d
  have q := mul_le_mul a a (norm_nonneg _) h.n0
  nlinarith only [a,b,c,d,q]

/-- **A nearly constant change of gauge.** -/
theorem regauge (h : Bump A p u v w K r n ρ s) {k : (Axis → ℤ) → Uni N} {ε : ℝ}
    (hk : ∀ b ∈ brick A 3, ‖(k (p + b) : Matrix N N ℂ) - k p‖ ≤ ε) :
    Bump A p (regauge k u) (regauge k v) (regauge k w) ((k p : Matrix N N ℂ) * K * (k p : Matrix N N ℂ)ᴴ)
      r n (ρ + 4*ε*n) (s + 2*ε*n^2) := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (hk 0 zero_brick)
  have near3 {e : Cell} (he : e ∈ near A p) : ‖(k e.1 : Matrix N N ℂ) - k p‖ ≤ ε ∧
      ‖(k (e.1 + unit e.2) : Matrix N N ℂ) - k p‖ ≤ ε := by
    obtain ⟨a,b⟩ := mem_near.mp he
    rw [mem_brick] at a
    refine ⟨?_,?_⟩
    · have q := hk (e.1 - p) (mem_brick.mpr fun c => by
        have := a c
        split_ifs at this ⊢ with hc
        · push_cast at this ⊢
          omega
        · exact this)
      rwa [add_sub_cancel] at q
    · have q := hk (e.1 + unit e.2 - p) (mem_brick.mpr fun c => by
        have t := a c
        have z : (e.1 + unit e.2 - p) c = (e.1 - p) c + (unit e.2 : Axis → ℤ) c := by
          simp only [Pi.sub_apply,Pi.add_apply]
          ring
        rw [z]
        by_cases j : c = e.2
        · subst j
          rw [ite_eq_left b] at t ⊢
          simp only [unit,Pi.single_eq_same]
          push_cast at t ⊢
          omega
        · have y : (unit e.2 : Axis → ℤ) c = 0 := by simp [unit,j]
          rw [y,add_zero]
          split_ifs at t ⊢ with hc
          · push_cast at t ⊢
            omega
          · exact t)
      rwa [add_sub_cancel] at q
  let o : Matrix N N ℂ := k p
  let σ (e : Cell) (M : Matrix N N ℂ) : Matrix N N ℂ :=
    (k e.1 : Matrix N N ℂ) * M * (k (e.1 + unit e.2) : Matrix N N ℂ)ᴴ
  have val (y : Cell → Uni N) (e : Cell) :
      ((WilsonVacuum.regauge k y e : Uni N) : Matrix N N ℂ) = σ e (y e) := rfl
  have nσ (e : Cell) (M : Matrix N N ℂ) : ‖σ e M‖ = ‖M‖ := by
    simp only [σ]
    rw [norm_mul_star,norm_uni_mul]
  have dσ {e : Cell} (he : e ∈ near A p) (M : Matrix N N ℂ) : ‖σ e M - o * M * oᴴ‖ ≤ 2*ε*‖M‖ := by
    refine (swap_ends _ _ (k p) M).trans ?_
    have a := (near3 he).1
    have b := (near3 he).2
    exact mul_le_mul_of_nonneg_right (by linarith only [a,b]) (norm_nonneg _)
  have sσ (e : Cell) (M M' : Matrix N N ℂ) : σ e (M - M') = σ e M - σ e M' := by
    simp only [σ,Matrix.mul_sub,Matrix.sub_mul]
  have aσ (e : Cell) (M M' : Matrix N N ℂ) : σ e (M + M') = σ e M + σ e M' := by
    simp only [σ,Matrix.mul_add,Matrix.add_mul]
  have mσ (e : Cell) (c : ℝ) (M : Matrix N N ℂ) : σ e (c • M) = c • σ e M := by
    simp only [σ,Matrix.mul_smul,Matrix.smul_mul]
  have co (c : ℝ) : c • (o * K * oᴴ) = o * (c • K) * oᴴ := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  have pr (M M' : Matrix N N ℂ) : (o * M * oᴴ) * (o * M' * oᴴ) = o * (M * M') * oᴴ := by
    have q : oᴴ * o = 1 := star_mul_coe (k p)
    calc _ = o * M * (oᴴ * o) * M' * oᴴ := by noncomm_ring
      _ = _ := by rw [q]; noncomm_ring
  refine ⟨?_,fun e he hn => ?_,?_,?_,?_⟩
  · change (o * K * oᴴ)ᴴ = -(o * K * oᴴ)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h.skew]
    noncomm_ring
  · obtain ⟨a,b,c⟩ := h.out e he hn
    refine ⟨?_,?_,c⟩ <;> rw [regauge_apply,regauge_apply]
    · rw [a]
    · rw [b]
  · refine (sum_congr rfl fun e _ => ?_).trans_le h.first
    change ‖r e • (o * K * oᴴ)‖ = _
    rw [co]
    simp only [o]
    rw [norm_mul_star,norm_uni_mul]
  · have q : ∀ e ∈ near A p, ‖((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) -
        (WilsonVacuum.regauge k u e : Uni N) - r e • (o * K * oᴴ)‖ +
        ‖((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
        (WilsonVacuum.regauge k u e : Uni N) + r e • (o * K * oᴴ)‖ ≤
        (‖(v e : Matrix N N ℂ) - u e - r e • K‖ + ‖(w e : Matrix N N ℂ) - u e + r e • K‖) +
          4*ε*‖r e • K‖ := fun e he => by
      have t := dσ he (r e • K)
      have e1 : ((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) -
          (WilsonVacuum.regauge k u e : Uni N) - r e • (o * K * oᴴ) =
          σ e ((v e : Matrix N N ℂ) - u e - r e • K) + (σ e (r e • K) - o * (r e • K) * oᴴ) := by
        rw [val,val,sσ,sσ,co]
        abel
      have e2 : ((WilsonVacuum.regauge k w e : Uni N) : Matrix N N ℂ) -
          (WilsonVacuum.regauge k u e : Uni N) + r e • (o * K * oᴴ) =
          σ e ((w e : Matrix N N ℂ) - u e + r e • K) - (σ e (r e • K) - o * (r e • K) * oᴴ) := by
        rw [val,val,aσ,sσ,co]
        abel
      have a1 := norm_add_le (σ e ((v e : Matrix N N ℂ) - u e - r e • K))
        (σ e (r e • K) - o * (r e • K) * oᴴ)
      have a2 := norm_sub_le (σ e ((w e : Matrix N N ℂ) - u e + r e • K))
        (σ e (r e • K) - o * (r e • K) * oᴴ)
      rw [nσ] at a1 a2
      rw [e1,e2]
      linarith only [a1,a2,t]
    refine (sum_le_sum q).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add h.rest (mul_le_mul_of_nonneg_left h.first (by positivity))
  · have q : ∀ e ∈ near A p, ‖((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) +
        (WilsonVacuum.regauge k w e : Uni N) -
        (2:ℝ) • ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) -
        (r e • (o * K * oᴴ)) * (r e • (o * K * oᴴ))‖ ≤
        ‖(v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)‖ +
          2*ε*n*‖r e • K‖ := fun e he => by
      have t := dσ he ((r e • K) * (r e • K))
      have t2 := (norm_mul_le (r e • K) (r e • K)).trans
        (mul_le_mul_of_nonneg_right (h.first_le (mem_near.mp he).2) (norm_nonneg _))
      have e1 : ((WilsonVacuum.regauge k v e : Uni N) : Matrix N N ℂ) +
          (WilsonVacuum.regauge k w e : Uni N) -
          (2:ℝ) • ((WilsonVacuum.regauge k u e : Uni N) : Matrix N N ℂ) -
          (r e • (o * K * oᴴ)) * (r e • (o * K * oᴴ)) =
          σ e ((v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) - (r e • K) * (r e • K)) +
            (σ e ((r e • K) * (r e • K)) - o * ((r e • K) * (r e • K)) * oᴴ) := by
        rw [val,val,val,sσ,sσ,aσ,mσ,co,pr]
        abel
      have a1 := norm_add_le (σ e ((v e : Matrix N N ℂ) + w e - (2:ℝ) • (u e : Matrix N N ℂ) -
        (r e • K) * (r e • K))) (σ e ((r e • K) * (r e • K)) - o * ((r e • K) * (r e • K)) * oᴴ)
      rw [nσ] at a1
      rw [e1]
      have t3 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 2*ε)
      linarith only [a1,t,t3]
    refine (sum_le_sum q).trans ?_
    rw [sum_add_distrib,← mul_sum]
    have z := mul_le_mul_of_nonneg_left h.first (mul_nonneg (by positivity : 0 ≤ 2*ε) h.n0)
    refine add_le_add h.second (z.trans_eq (by ring))

end Bump

end
end Theory.WilsonBump
