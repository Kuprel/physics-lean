import math.OpticalCorrection

/-!
# Intensity and the conserved optical current
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
  (g q : Matrix (Fin n) (Fin n) A)

def rate (k : Fin n → A) (u : A) := pair q k (grad δ u)
def intensity (a : Fin n → A) := -pair q a a

variable {k a b : Fin n → A} {z : A}

section
omit [Algebra ℝ A]

theorem pair_add (k a b : Fin n → A) : pair q k (a+b) = pair q k a + pair q k b := by
  simp only [pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem pair_add_left (k a b : Fin n → A) : pair q (a+b) k = pair q a k + pair q b k := by
  simp only [pair,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

theorem pair_scale (k a : Fin n → A) (z : A) : pair q k (z • a) = z * pair q k a := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gauge_intensity (hs : qᵀ = q) (hk : pair q k k = 0)
    (ha : pair q k a = 0) (v : A) :
    intensity q (a + v • k) = intensity q a := by
  rw [intensity,pair_add,pair_scale,swap q hs _ k,pair_add,pair_scale,
    hk,ha,mul_zero,zero_add,mul_zero,add_zero,swap q hs _ a,pair_add,pair_scale,
    swap q hs a k,ha,mul_zero,add_zero,intensity]

end

theorem rate_add (k : Fin n → A) (x y : A) :
    rate δ q k (x+y) = rate δ q k x + rate δ q k y := by
  simp only [rate,pair,grad,map_add,mul_add,Finset.sum_add_distrib]

theorem rate_mul (k : Fin n → A) (x y : A) :
    rate δ q k (x*y) = x * rate δ q k y + y * rate δ q k x := by
  simp only [rate,pair,grad,Derivation.leibniz,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem div_scaled (k : Fin n → A) (x : A) :
    covDiv δ Γ q (x • k) = rate δ q k x + x * covDiv δ Γ q k := by
  simp only [rate,pair,grad,covDiv,scaled,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rate_sum {ι : Type*} [Fintype ι] (k : Fin n → A) (f : ι → A) :
    rate δ q k (∑ i, f i) = ∑ i, rate δ q k (f i) := by
  simp only [rate,pair,grad,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun l i => ∑ j, q i j * (k i * δ j (f l)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


omit [Algebra ℝ A] in
/-- Interchange the contraction over the propagation direction with
the contraction over polarization components. -/
theorem contract_assoc (k b : Fin n → A) (D : Fin n → Fin n → A) :
    pair q k (fun d => pair q b (D d)) =
    pair q b (fun j => pair q k (fun d => D d j)) := by
  let L (v : Fin n → A) : (Fin n → A) →ₗ[A] A := {
    toFun := pair q v
    map_add' := pair_add q v
    map_smul' := fun r a => pair_scale q v a r }
  have h (v : Fin n → A) (f : Fin n → Fin n → A) :
      (fun d => pair q v (f d)) =
      ∑ i, ∑ j, (q i j * v i) • (fun d => f d j) := by
    ext d
    simp only [pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [h b D]
  change L k _ = _
  simp only [map_sum,map_smul,smul_eq_mul]
  simp only [L,LinearMap.coe_mk,AddHom.coe_mk,pair,mul_assoc]

theorem metric_rate (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (k a : Fin n → A) :
    rate δ q k (pair q a a) = 2 * pair q a (along δ Γ q k a) := by
  have hs := inverse_symm g q hg hi
  have e : grad δ (pair q a a) =
      (2:A) • (fun d => pair q a (nablaCo δ Γ d a)) := by
    funext d
    rw [grad,derivative δ Γ g q hg hi hc,swap q hs _ a,
      Pi.smul_apply,smul_eq_mul,two_mul]
  rw [rate,e,pair_scale,contract_assoc q k a (fun d => nablaCo δ Γ d a)]
  rfl


theorem continuity (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (ha : pair q k a = 0) (law : ∀ d, transport δ Γ q k a d = z * k d) :
    covDiv δ Γ q (intensity q a • k) = 0 := by
  have e : (2:A) • along δ Γ q k a + covDiv δ Γ q k • a = z • k :=
    funext law
  have l := congrArg (pair q a) e
  rw [pair_add,pair_scale,pair_scale,pair_scale,swap q (inverse_symm g q hg hi) a k,
    ha,mul_zero] at l
  have m : rate δ q k (-pair q a a) = -rate δ q k (pair q a a) := by
    simp [rate,pair,grad,Finset.sum_neg_distrib]
  rw [intensity,div_scaled,m,metric_rate δ Γ g q hg hi hc]
  linear_combination -l

theorem along_scale (k a : Fin n → A) (x : A) (d) :
    along δ Γ q k (x • a) d = rate δ q k x * a d + x * along δ Γ q k a d := by
  simp only [along,rate,pair,grad,scaled,mul_add,Finset.sum_add_distrib,Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem along_add (k a b : Fin n → A) (d) :
    along δ Γ q k (a+b) d = along δ Γ q k a d + along δ Γ q k b d := by
  have s (j) : nablaCo δ Γ j (a+b) d = nablaCo δ Γ j a d + nablaCo δ Γ j b d := by
    simp only [nablaCo,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    abel
  simp only [along,pair,s,mul_add,Finset.sum_add_distrib]


end
end Theory.FieldOptics
