import math.WilsonTripleMean
import math.WilsonKnit

/-!
# Jets of links and of paths

A triple of unitary matrices (u,v,w) which are close to 1, such that v - u and w - u are nearly r K
and -r K and v + w - 2u is nearly (r K)², is a jet whose linear part consists of these differences
(`Jet.edge`). Three equal matrices form a jet with the linear part 0 (`Jet.same`). If the triples on all
links of a region are jets, then so are the triples of transports along paths in this region
(`way_mem`).
-/

set_option autoImplicit false

namespace Theory.WilsonTriple
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonUpTo Theory.WilsonKnit
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable {D : Type*} {N : Type} [Fintype N] [DecidableEq N] {A : Scale D N}

theorem uni_change (u v : Uni N) : ((v : Matrix N N ℂ) - (u : Matrix N N ℂ)) +
    ((v : Matrix N N ℂ) - (u : Matrix N N ℂ))ᴴ =
      -(((u : Matrix N N ℂ) - 1)ᴴ * ((v : Matrix N N ℂ) - (u : Matrix N N ℂ))) -
        ((v : Matrix N N ℂ) - (u : Matrix N N ℂ))ᴴ * ((u : Matrix N N ℂ) - 1) -
          ((v : Matrix N N ℂ) - (u : Matrix N N ℂ))ᴴ * ((v : Matrix N N ℂ) - (u : Matrix N N ℂ)) := by
  have a := star_mul_coe u
  have b := star_mul_coe v
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  have e : -((((u : Matrix N N ℂ))ᴴ - 1) * ((v : Matrix N N ℂ) - (u : Matrix N N ℂ))) -
      ((v : Matrix N N ℂ)ᴴ - (u : Matrix N N ℂ)ᴴ) * ((u : Matrix N N ℂ) - 1) -
        ((v : Matrix N N ℂ)ᴴ - (u : Matrix N N ℂ)ᴴ) * ((v : Matrix N N ℂ) - (u : Matrix N N ℂ)) =
      (v : Matrix N N ℂ) - (u : Matrix N N ℂ) + ((v : Matrix N N ℂ)ᴴ - (u : Matrix N N ℂ)ᴴ) +
        ((u : Matrix N N ℂ)ᴴ * (u : Matrix N N ℂ) - (v : Matrix N N ℂ)ᴴ * (v : Matrix N N ℂ)) := by
    noncomm_ring
  rw [e,a,b,sub_self,add_zero]

/-- Three equal matrices. -/
theorem Jet.same {u : D → Uni N} (h : UpTo (fun d => (u d : Matrix N N ℂ) - 1) A.ε) :
    Jet A (fun d => (u d,u d,u d)) fun _ => 0 where
  n0 := h
  n1 := h
  n2 := h
  p1 := (UpTo.zero A.e1).congr fun d => by simp
  p2 := (UpTo.zero A.e1).congr fun d => by simp
  k := (UpTo.zero A.w).congr fun d => by simp
  l1 := (UpTo.zero A.ρ).congr fun d => by simp
  l2 := (UpTo.zero A.ρ).congr fun d => by simp
  b := (UpTo.zero A.s).congr fun d => by simp
  q := (UpTo.zero A.e2).congr fun d => by simp [two_smul]
  h1 := (UpTo.zero A.e1).congr fun d => by simp
  h2 := (UpTo.zero A.e1).congr fun d => by simp
  h3 := (UpTo.zero A.e2).congr fun d => by simp

/-- The linear part of a triple of links. -/
def lin (E : D → Uni N × Uni N × Uni N) (M : D → Matrix N N ℂ) (r : D → ℝ) (d : D) : Lin N :=
  (r d,((E d).2.1 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ),
    ((E d).2.2 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ),
    ((E d).2.1 : Matrix N N ℂ) + ((E d).2.2 : Matrix N N ℂ) - (2:ℝ) • ((E d).1 : Matrix N N ℂ) -
      (r d • M d) * (r d • M d))

theorem Jet.edge {E : D → Uni N × Uni N × Uni N} {r : D → ℝ}
    (n0 : UpTo (fun d => ((E d).1 : Matrix N N ℂ) - 1) A.ε)
    (n1 : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - 1) A.ε)
    (n2 : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - 1) A.ε)
    (k : UpTo (fun d => r d • A.K d) A.w)
    (l1 : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ) - r d • A.K d) A.ρ)
    (l2 : UpTo (fun d => ((E d).2.2 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ) + r d • A.K d) A.ρ)
    (b : UpTo (fun d => ((E d).2.1 : Matrix N N ℂ) + ((E d).2.2 : Matrix N N ℂ) -
      (2:ℝ) • ((E d).1 : Matrix N N ℂ) - (r d • A.K d) * (r d • A.K d)) A.s) :
    Jet A E (lin E A.K r) := by
  let X (d : D) : Matrix N N ℂ := ((E d).2.1 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ)
  let Y (d : D) : Matrix N N ℂ := ((E d).2.2 : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ)
  let M (d : D) : Matrix N N ℂ := r d • A.K d
  have Xw : UpTo X A.w := ((l1.trans A.ρ_w).add k).congr fun d => by simp only [X]; abel
  have Yw : UpTo Y A.w := ((l2.trans A.ρ_w).sub k).congr fun d => by simp only [Y]; abel
  have Xε : UpTo X A.ε := (n1.sub n0).congr fun d => by simp only [X]; abel
  have Yε : UpTo Y A.ε := (n2.sub n0).congr fun d => by simp only [Y]; abel
  have n0' := up_star n0
  have one {Z : D → Matrix N N ℂ} {v : D → Uni N} (e : ∀ d, Z d = (v d : Matrix N N ℂ) - ((E d).1 : Matrix N N ℂ))
      (Zw : UpTo Z A.w) (Zε : UpTo Z A.ε) : UpTo (fun d => Z d + (Z d)ᴴ) A.e1 := by
    have a := (n0'.mul Zw).neg
    have b := ((up_star Zw).mul n0).mono (g₂ := A.e1) fun d => (mul_comm _ _).le
    have c := (up_star Zε).mul Zw
    exact ((a.sub b).sub c).congr fun d => by rw [e,uni_change]
  have XY : UpTo (fun d => X d + Y d) fun d => A.w d^2 + A.s d :=
    (((k.mul k).mono (g₂ := fun d => A.w d^2 + A.s d) fun d => by
      have := A.s0 d
      nlinarith only [this]).add (b.mono fun d => le_add_of_nonneg_left (sq_nonneg _))).congr
        fun d => by
          simp only [X,Y]
          rw [two_smul]
          abel
  have hM (d : D) : (M d)ᴴ = -M d := by
    simp only [M]
    rw [Matrix.conjTranspose_smul,A.skew,star_trivial,smul_neg]
  have ρρ : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, A.w d * A.ρ d ≤ C * A.e2 d := ⟨1,zero_le_one,fun d => by
    have := A.cross d
    have := mul_nonneg (A.w0 d) (A.e1_nonneg d)
    linarith⟩
  have ερ : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, A.ε d * (A.w d^2 + A.s d) ≤ C * A.e2 d := ⟨1,zero_le_one,fun d => by
    have := A.size_ε d
    linarith [mul_comm (A.ε d) (A.w d^2 + A.s d)]⟩
  have sq {Z R : D → Matrix N N ℂ} {σ : ℝ} (hσ : σ^2 = 1) (e : ∀ d, Z d = σ • M d + R d)
      (Zw : UpTo Z A.w) (Rρ : UpTo R A.ρ) : UpTo (fun d => (Z d)ᴴ * Z d + M d * M d) A.e2 := by
    have a := ((up_star Rρ).mul Zw).mono (g₂ := fun d => A.w d * A.ρ d) fun d => (mul_comm _ _).le
    have b := (((k.smul σ).neg).mul Rρ)
    refine ((a.add b).trans ρρ).congr fun d => ?_
    have z : (Z d)ᴴ = -(σ • M d) + (R d)ᴴ := by
      rw [e,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hM,star_trivial,smul_neg]
    have t : (σ • M d) * (σ • M d) = M d * M d := by
      rw [smul_mul_smul_comm,← pow_two,hσ,one_smul]
    rw [z,add_mul]
    nth_rw 1 [e d]
    rw [neg_mul,mul_add,t]
    simp only [M,neg_mul]
    abel
  refine ⟨n0,n1,n2,?_,?_,k,l1,l2,b,?_,one (fun _ => rfl) Xw Xε,one (fun _ => rfl) Yw Yε,?_⟩
  · exact (UpTo.zero A.e1).congr fun d => by simp [lin]
  · exact (UpTo.zero A.e1).congr fun d => by simp [lin]
  · exact (UpTo.zero A.e2).congr fun d => by simp [lin]
  · have a := ((n0'.mul XY).trans ερ).neg
    have a' := ((((up_star XY).mul n0).mono (g₂ := fun d => A.ε d * (A.w d^2 + A.s d))
      fun d => (mul_comm _ _).le).trans ερ)
    have c := sq (σ := 1) (by norm_num) (Z := X) (R := fun d => X d - M d)
      (fun d => by rw [one_smul]; abel) Xw l1
    have c' := sq (σ := -1) (by norm_num) (Z := Y) (R := fun d => Y d + M d)
      (fun d => by rw [neg_smul,one_smul]; abel) Yw l2
    refine (((a.sub a').sub c).sub c').congr fun d => ?_
    have u1 := uni_change (E d).1 (E d).2.1
    have u2 := uni_change (E d).1 (E d).2.2
    have hs : ((M d) * (M d))ᴴ = M d * M d := by
      rw [Matrix.conjTranspose_mul,hM,neg_mul_neg]
    have es : (lin E A.K r d).2.2.2 = X d + Y d - M d * M d := by
      simp only [lin,X,Y,M]
      rw [two_smul]
      abel
    rw [es,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,hs]
    change X d + (X d)ᴴ = -((((E d).1 : Matrix N N ℂ) - 1)ᴴ * X d) -
      (X d)ᴴ * (((E d).1 : Matrix N N ℂ) - 1) - (X d)ᴴ * X d at u1
    change Y d + (Y d)ᴴ = -((((E d).1 : Matrix N N ℂ) - 1)ᴴ * Y d) -
      (Y d)ᴴ * (((E d).1 : Matrix N N ℂ) - 1) - (Y d)ᴴ * Y d at u2
    have e : X d + Y d - M d * M d + ((X d)ᴴ + (Y d)ᴴ - M d * M d) =
        (X d + (X d)ᴴ) + (Y d + (Y d)ᴴ) - M d * M d - M d * M d := by abel
    rw [e,u1,u2,mul_add,add_mul]
    abel

/-! ## Paths -/

/-- The triples which form a jet with some linear part. -/
def jets (A : Scale D N) : Subgroup (D → Uni N × Uni N × Uni N) where
  carrier := {E | ∃ L, Jet A E L}
  one_mem' := ⟨_,Jet.one⟩
  mul_mem' := fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.mul g⟩
  inv_mem' := fun ⟨_,h⟩ => ⟨_,h.inv⟩

/-- The triples which form a jet with the linear part 0. -/
def still (A : Scale D N) : Subgroup (D → Uni N × Uni N × Uni N) where
  carrier := {E | Jet A E fun _ => 0}
  one_mem' := Jet.one
  mul_mem' := fun h g => by
    have a := Jet.mul h g
    simp only [add_zero] at a
    exact a
  inv_mem' := fun h => by
    have a := Jet.inv h
    simp only [neg_zero] at a
    exact a

section
variable [Extra] {lo hi v b : Axis → ℤ}

/-- A transport along links from a subgroup is in this subgroup. -/
theorem way_mem {H : Type} [Group H] (S : Subgroup H) {x : Cell → H}
    (h : ∀ e, Within lo hi e → x e ∈ S) (a : lo ≤ v) (a' : v ≤ hi) (k : lo ≤ v + b)
    (k' : v + b ≤ hi) : way x v b ∈ S := by
  classical
  let x' : Cell → S := fun e => if w : Within lo hi e then ⟨x e,h e w⟩ else 1
  have e : way x v b = way (fun e => S.subtype (x' e)) v b :=
    way_same (fun f w => by simp only [x',dite_eq_left w,Subgroup.subtype_apply]) a a' k k'
  rw [e,← way_map]
  exact (way x' v b).2

end

end
end Theory.WilsonTriple
