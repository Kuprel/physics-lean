import FromAxioms.Curvature

/-!
# Local potentials for diffeomorphism currents

A first-order current conserved for *every* vector field is the divergence
of a skew density linear in the undifferentiated field. Apply conservation to
xᵃ ξ and subtract xᵃ times conservation for ξ. A second application gives
skew symmetry. This also treats second-order currents once the divergence
accounting for the highest derivatives has been removed.
-/

namespace FromAxioms.NoetherPotential
noncomputable section

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
abbrev Vec (n : ℕ) (A : Type*) := Fin n → A

structure Chart (n : ℕ) (A : Type*) [CommRing A] [Algebra ℝ A] where
  d : Fin n → Derivation ℝ A A
  x : Vec n A
  coord : ∀ i j, d i (x j) = if i = j then 1 else 0
  commute : Curvature.Commuting d

variable (D : Chart n A)

def div (J : Vec n A) := ∑ i, D.d i (J i)

def boundary (Q : Fin n → Fin n → A) (a : Fin n) := div D (Q a)

theorem div_boundary {Q : Fin n → Fin n → A} (sk : ∀ a b, Q a b = -Q b a) :
    div D (boundary D Q) = 0 := by
  have h : div D (boundary D Q) = -div D (boundary D Q) := by
    unfold boundary div
    simp only [map_sum]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sk i j, map_neg, map_neg, D.commute]
  have h2 : (2 : A) * div D (boundary D Q) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h.symm
  have hu : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ A)
  exact hu.mul_right_inj.mp (h2.trans (mul_zero _).symm)

def First (F : Vec n A → A) : Prop :=
  ∀ a, ∃ C : Vec n A →ₗ[A] A, ∀ ξ, F (D.x a • ξ) = D.x a * F ξ + C ξ

namespace First

variable {D} {F H : Vec n A → A}

theorem value (D : Chart n A) (i : Fin n) : First D (fun ξ => ξ i) := by
  intro a
  exact ⟨0,fun ξ => by simp⟩

theorem partialD (D : Chart n A) (i j : Fin n) :
    First D (fun ξ => D.d j (ξ i)) := by
  intro a
  refine ⟨D.d j (D.x a) • LinearMap.proj i,fun ξ => ?_⟩
  simp [Derivation.leibniz, mul_comm, add_comm]

theorem add (f : First D F) (h : First D H) : First D (fun ξ => F ξ + H ξ) := by
  intro a
  obtain ⟨C,hC⟩ := f a
  obtain ⟨B,hB⟩ := h a
  exact ⟨C+B,fun ξ => by dsimp only; rw [hC,hB,LinearMap.add_apply]; ring⟩

theorem sub (f : First D F) (h : First D H) : First D (fun ξ => F ξ - H ξ) := by
  intro a
  obtain ⟨C,hC⟩ := f a
  obtain ⟨B,hB⟩ := h a
  exact ⟨C-B,fun ξ => by dsimp only; rw [hC,hB,LinearMap.sub_apply]; ring⟩

theorem mul (c : A) (f : First D F) : First D (fun ξ => c * F ξ) := by
  intro a
  obtain ⟨C,hC⟩ := f a
  exact ⟨c • C,fun ξ => by dsimp only; rw [hC,LinearMap.smul_apply, smul_eq_mul]; ring⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → Vec n A → A} (h : ∀ i, First D (f i)) :
    First D (fun ξ => ∑ i, f i ξ) := by
  intro a
  choose C hc using fun i => h i a
  refine ⟨∑ i, C i,fun ξ => ?_⟩
  simp only [hc, Finset.sum_add_distrib, Finset.mul_sum,LinearMap.sum_apply]

end First

variable (J : Vec n A → Vec n A)

def lower (ξ : Vec n A) (a b : Fin n) := D.x a * J ξ b - J (D.x a • ξ) b

theorem exact_current (h : ∀ ξ, div D (J ξ) = 0) (ξ : Vec n A) :
    boundary D (lower D J ξ) = J ξ := by
  funext a
  unfold boundary lower div
  simp only [map_sub, Finset.sum_sub_distrib, Derivation.leibniz, smul_eq_mul, D.coord,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_ite, mul_one, mul_zero]
  unfold div at h
  simp [h]

theorem linear_lower (hf : ∀ b, First D (fun ξ => J ξ b)) (a b : Fin n) :
    ∃ C : Vec n A →ₗ[A] A, ∀ ξ, lower D J ξ a b = C ξ := by
  obtain ⟨C,h⟩ := hf b a
  refine ⟨-C,fun ξ => ?_⟩
  dsimp only at h
  rw [lower,h,LinearMap.neg_apply]
  ring

theorem skew_lower (h : ∀ ξ, div D (J ξ) = 0) (hf : ∀ b, First D (fun ξ => J ξ b))
    (ξ : Vec n A) (a b : Fin n) : lower D J ξ a b = -lower D J ξ b a := by
  have e := congrFun (exact_current D J h (D.x b • ξ)) a
  have e' := congrFun (exact_current D J h ξ) a
  have hl (k : Fin n) : lower D J (D.x b • ξ) a k = D.x b * lower D J ξ a k := by
    obtain ⟨C,hC⟩ := linear_lower D J hf a k
    rw [hC,hC,map_smul,smul_eq_mul]
  unfold boundary div at e e'
  simp only [hl,Derivation.leibniz,smul_eq_mul,D.coord,Finset.sum_add_distrib,
    ← Finset.mul_sum,mul_ite,mul_one,mul_zero,e'] at e
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  exact eq_neg_of_add_eq_zero_left (by change lower D J ξ a b + (D.x b * J ξ a - J (D.x b • ξ) a) = 0; rw [← e]; ring)

theorem vanish_lower (hf : ∀ b, First D (fun ξ => J ξ b))
    (ev : A →ₐ[ℝ] ℝ) (ξ : Vec n A) (hz : ∀ i, ev (ξ i) = 0) (a b : Fin n) :
    ev (lower D J ξ a b) = 0 := by
  obtain ⟨C,hC⟩ := linear_lower D J hf a b
  rw [hC,← (Pi.basisFun A (Fin n)).sum_repr ξ]
  simp [map_sum, map_smul, hz]

end
end FromAxioms.NoetherPotential
