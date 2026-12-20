import math.EventConeMetric

/-!
# The two extra dimensions in the null-cone representation

The event vector is null and perpendicular to the lifted tangent space.
A second event of nonzero signed separation provides its null partner.
Projecting the tangent vectors off that partner gives a nondegenerate
orthogonal sum. It contributes one additional negative and one positive
direction, establishing a dimension bound intrinsic to the table.
-/

namespace Theory.EventGeometry.Cone
noncomputable section
open Set Module

variable {E : Type*} {D : Table E} {p : E} {n : ℕ}

theorem has_partner (b : Balanced D) (g : Metric D p) (pos : 0 < dimension D p) : ∃ a, D p a ≠ 0 := by
  by_contra! h
  obtain ⟨r,B,⟨_,nd,e⟩,_⟩ := g
  have z (x : Tangent D p) : r.square x = 0 := by
    obtain ⟨c,_,k⟩ := r.measured x
    have t (y : E) : D y p = 0 := (b.symm y p).trans (h y)
    simp_rw [t,zero_div] at k
    exact tendsto_nhds_unique k tendsto_const_nhds
  have zero (v : Tangent D p) : v = 0 := by
    apply nd.1
    intro w
    rw [e,Regular.pair,z,z,z]; norm_num
  have _ : Subsingleton (Tangent D p) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  exact (Nat.ne_of_gt pos) finrank_zero_of_subsingleton

structure Frame (D : Table E) (p : E) where
  balanced : Balanced D
  finite : FiniteRank D
  metric : Metric D p
  partner : E
  ne : D p partner ≠ 0

abbrev Extended (D : Table E) (p : E) := ℝ × ℝ × Tangent D p

namespace Frame
variable (F : Frame D p)

def k := (D p F.partner)⁻¹ • point D F.partner
def B := form F.balanced
include F in
theorem r : Regular D p := F.metric.choose
def L := lift F.balanced F.finite p

theorem symmetric (x y : profiles D) : F.B x y = F.B y x := (symm F.balanced).eq x y

theorem ee : F.B (point D p) (point D p) = 0 := null _ _

theorem kk : F.B F.k F.k = 0 := by
  simp [k,B,LinearMap.smul_apply,null]

theorem ek : F.B (point D p) F.k = -1/2 := by
  rw [B,k,map_smul,smul_eq_mul,gram]
  have d := F.ne
  field_simp

theorem ke : F.B F.k (point D p) = -1/2 := (F.symmetric _ _).trans F.ek

theorem ortho (v : Tangent D p) : F.B (F.L v) (point D p) = 0 :=
  orthogonal _ _ F.r v

def adjusted : Tangent D p →ₗ[ℝ] profiles D :=
  F.L + (2 • ((F.B F.k).comp F.L)).smulRight (point D p)

theorem adjusted_eq (v : Tangent D p) :
    F.adjusted v = F.L v + (2 * F.B F.k (F.L v)) • point D p := by
  simp [adjusted,two_mul,two_smul]

theorem ortho_e (v : Tangent D p) : F.B (F.adjusted v) (point D p) = 0 := by
  rw [F.adjusted_eq,map_add,LinearMap.add_apply,F.ortho,map_smul,LinearMap.smul_apply,F.ee]
  simp

theorem ortho_k (v : Tangent D p) : F.B (F.adjusted v) F.k = 0 := by
  rw [F.adjusted_eq,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,F.ek,
    smul_eq_mul,F.symmetric F.k]
  ring

theorem pairing (v w : Tangent D p) : F.B (F.adjusted v) (F.adjusted w) = F.r.pair v w := by
  rw [F.adjusted_eq w,map_add,map_smul,F.ortho_e,smul_zero,add_zero,F.adjusted_eq,
    map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,F.symmetric (point D p),
    F.ortho,smul_zero,add_zero]
  exact (pair_eq _ _ _ _ _).symm

def extend : Extended D p →ₗ[ℝ] profiles D where
  toFun x := x.1 • point D p + x.2.1 • F.k + F.adjusted x.2.2
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add,mul_smul]

theorem extend_eq (x : Extended D p) :
    F.extend x = x.1 • point D p + x.2.1 • F.k + F.adjusted x.2.2 := rfl

theorem inner (x y : Extended D p) :
    F.B (F.extend x) (F.extend y) =
    F.r.pair x.2.2 y.2.2 - (x.1*y.2.1 + y.1*x.2.1)/2 := by
  simp only [extend_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,F.ee,F.kk,F.ek,F.ke,F.pairing,F.ortho_e,F.ortho_k,
    F.symmetric (point D p) (F.adjusted _), F.symmetric F.k (F.adjusted _)]
  ring

theorem injective : Function.Injective F.extend := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨x,y,v⟩ h
  have he := congrArg (fun w => F.B w (point D p)) h
  have hk := congrArg (fun w => F.B w F.k) h
  simp only [extend_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    F.ortho_k,F.ortho_e,F.kk,F.ek,F.ee,F.ke,map_zero,LinearMap.zero_apply] at he hk
  have a : x = 0 := by linarith
  have c : y = 0 := by linarith
  subst x y
  have z : F.adjusted v = 0 := by simpa [extend_eq] using h
  have zero : v = 0 := by
    obtain ⟨G,⟨_,nd,eval⟩,_⟩ := F.metric.choose_spec
    apply nd.1
    intro w
    rw [eval,← F.pairing,z,map_zero]; rfl
  rw [zero]
  rfl

include F in
theorem size : finrank ℝ (Extended D p) = dimension D p + 2 := by
  let _ : FiniteDimensional ℝ (profiles D) := F.finite
  let _ := FiniteDimensional.of_injective _ (Cone.injective F.balanced F.finite F.metric)
  simp only [Extended,dimension,finrank_prod,finrank_self]
  omega

include F in
theorem bound : dimension D p + 2 ≤ rank D := by
  let _ : FiniteDimensional ℝ (profiles D) := F.finite
  rw [← F.size]
  exact LinearMap.finrank_le_finrank_of_injective F.injective

def equiv (eq : rank D = dimension D p + 2) : Extended D p ≃ₗ[ℝ] profiles D :=
  let _ : FiniteDimensional ℝ (profiles D) := F.finite
  LinearEquiv.ofInjectiveOfFinrankEq F.extend F.injective (F.size.trans eq.symm)

end Frame

theorem rank_bound (b : Balanced D) (h : FiniteRank D) (g : Metric D p)
    (pos : 0 < dimension D p) : dimension D p + 2 ≤ rank D := by
  obtain ⟨a,d⟩ := has_partner b g pos
  exact (Frame.mk b h g a d).bound

end
end Theory.EventGeometry.Cone
