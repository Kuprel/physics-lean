import math.BosonDomain

/-!
# Completing the square on the unbounded Hamiltonian domain
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : Fock ι}

def alpha (E : ι → ℝ) (f : ι → ℂ) (i : ι) : ℂ := -f i / E i
def cost (E : ι → ℝ) (f : ι → ℂ) := ∑ i, ‖f i‖^2 / E i

def term (e : ℝ) (f : ℂ) {i : ι} (v : Mode i x) :=
  (e:ℂ) • v.count + f • v.upper + conj f • v.lower

def action (E : ι → ℝ) (f : ι → ℂ) (v : Family x) :=
  ∑ i, term (E i) (f i) (v i)

variable {E : ι → ℝ} (he : ∀ i, 0 < E i) (f : ι → ℂ)

theorem shifted_term {i : ι} (v : Mode i x) (he : ∀ j, 0 < E j) :
    term (E i) (f i) (v.displace (alpha E f)) =
    W (alpha E f) ((E i:ℂ) • v.count - (↑(‖f i‖^2 / E i : ℝ):ℂ) • x) := by
  unfold term
  simp only [Mode.displace,← map_smul,← map_add]
  apply congrArg (W (alpha E f))
  have en := ofReal_ne_zero.mpr (he i).ne'
  simp only [alpha,map_div₀,map_neg,conj_ofReal,ofReal_div,ofReal_pow,← Complex.mul_conj']
  match_scalars <;> field_simp <;> ring

theorem diagonalizes (v : Family x) (he : ∀ i, 0 < E i) :
    action E f (v.displace (alpha E f)) =
    W (alpha E f) (free E ⟨x,v.mem E⟩ - (cost E f:ℂ) • x) := by
  have hf : free E ⟨x,v.mem E⟩ = ∑ i, (E i:ℂ) • (v i).count :=
    lp.ext (funext fun n => (free_coord E v n).symm)
  simp only [action,Family.displace,shifted_term f _ he,← map_sum,Finset.sum_sub_distrib,
    hf,cost,ofReal_sum,Finset.sum_smul]

theorem rotated_coord (v : Family x) (he : ∀ i, 0 < E i) (n : Counts ι) :
    W (-(alpha E f)) (action E f v) n =
      (↑(level E n - cost E f : ℝ) : ℂ) * W (-(alpha E f)) x n := by
  obtain ⟨u,rfl⟩ := (W (alpha E f)).surjective x
  let v' : Family u := mode he ((preserves he _).mp (v.mem E))
  have h : v = v'.displace (alpha E f) := funext fun i => (v i).unique _
  rw [h,diagonalizes f v' he,cancel,cancel,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,ofReal_sub,sub_mul]
  rfl

/-- The literal finite sum of number, creation and annihilation terms,
with the full free-energy domain. -/
def H (he : ∀ i, 0 < E i) (f : ι → ℂ) : Fock ι →ₗ.[ℂ] Fock ι where
  domain := (free E).domain
  toFun :=
    { toFun := fun u => action E f (mode he u.property)
      map_add' := by
        intro u v
        apply (W (-alpha E f)).injective
        apply lp.ext
        funext n
        rw [map_add,FunLike.coe_add,Pi.add_apply,rotated_coord f _ he,
          rotated_coord f _ he,rotated_coord f _ he]
        simp only [Submodule.coe_add,map_add,FunLike.coe_add,Pi.add_apply,mul_add]
      map_smul' := by
        intro c u
        apply (W (-alpha E f)).injective
        apply lp.ext
        funext n
        rw [map_smul,FunLike.coe_smul,Pi.smul_apply,rotated_coord f _ he,rotated_coord f _ he]
        simp only [Submodule.coe_smul,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_left_comm] }

theorem H_apply (v : Family x) :
    H he f ⟨x,v.mem E⟩ = action E f v := by
  have e : mode he (v.mem E) = v := funext fun i => Mode.unique _ _
  exact congrArg (action E f) e

theorem conjugation (u : (free E).domain) :
    H he f ⟨W (alpha E f) u.val,(preserves he _).mpr u.property⟩ =
    W (alpha E f) (free E u - (cost E f:ℂ) • u.val) := by
  let v : Family u.val := mode he u.property
  exact (H_apply he f (v.displace (alpha E f))).trans (diagonalizes f v he)

def shiftedLevel (E : ι → ℝ) (f : ι → ℂ) (n : Counts ι) := level E n - cost E f

theorem H_coord (u : (H he f).domain) (n : Counts ι) :
    W (-alpha E f) (H he f u) n =
      (shiftedLevel E f n : ℂ) * W (-alpha E f) u.val n :=
  rotated_coord f (mode he u.property) he n

theorem shifted_domain (h : ∀ n, W (-alpha E f) y n =
    (shiftedLevel E f n : ℂ) * W (-alpha E f) x n) (he : ∀ i, 0 < E i) :
    x ∈ (H he f).domain := by
  apply (preserves he (-alpha E f)).mp
  let z := W (-alpha E f) y + (cost E f:ℂ) • W (-alpha E f) x
  change Memℓp (fun n => (level E n:ℂ) * W (-alpha E f) x n) 2
  have e : (fun n => (level E n:ℂ) * W (-alpha E f) x n) = ⇑z := by
    funext n
    unfold z
    rw [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,
      smul_eq_mul,h,shiftedLevel,ofReal_sub,sub_mul,sub_add_cancel]
  rw [e]
  exact (lp.memℓp z)


theorem H_graph :
    (x,y) ∈ (H he f).graph ↔ ∀ n, W (-alpha E f) y n =
      (shiftedLevel E f n : ℂ) * W (-alpha E f) x n := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hx,hy⟩
    change u.val = x at hx
    change H he f u = y at hy
    rw [← hx,← hy]
    exact H_coord he f u
  intro h
  let u : (H he f).domain := ⟨x,shifted_domain f h he⟩
  refine ⟨u,rfl,(W (-alpha E f)).injective ?_⟩
  exact lp.ext (funext fun n => (H_coord he f u n).trans (h n).symm)

theorem symmetric : (H he f).IsFormalAdjoint (H he f) := by
  intro u v
  let D := W (-alpha E f)
  rw [← D.inner_map_map,← D.inner_map_map u.val,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  unfold D
  rw [H_coord,H_coord]
  simp [RCLike.inner_apply,mul_left_comm,mul_assoc]

theorem displaced_ket (n : Counts ι) (c : ℂ) :
    (W (alpha E f) (ket n c),
      W (alpha E f) (ket n ((shiftedLevel E f n:ℂ)*c))) ∈ (H he f).graph := by
  apply (H_graph he f).mpr
  intro m
  rw [cancel,cancel]
  exact (congrFun (scale_ket (shiftedLevel E f) n c) m).symm

theorem H_dense : Dense ((H he f).domain : Set (Fock ι)) := dense (level E)

theorem adjoint_coord (u : (H he f).adjoint.domain) (n : Counts ι) :
    W (-alpha E f) ((H he f).adjoint u) n =
      (shiftedLevel E f n:ℂ) * W (-alpha E f) u.val n := by
  obtain ⟨v,hv,hv'⟩ := (LinearPMap.mem_graph_iff _).mp (displaced_ket he f n 1)
  change v.val = W (alpha E f) (ket n 1) at hv
  change H he f v = W (alpha E f) (ket n ((shiftedLevel E f n:ℂ)*1)) at hv'
  have h := LinearPMap.adjoint_isFormalAdjoint (H_dense he f) u v
  rw [hv,hv',move,move] at h
  apply_fun star at h
  simpa [ket,lp.inner_single_right,RCLike.inner_apply] using h

theorem self_adjoint : IsSelfAdjoint (H he f) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((symmetric he f).le_adjoint (H_dense he f))
  refine ⟨?_,?_⟩
  · intro x hx
    exact shifted_domain f (adjoint_coord he f ⟨x,hx⟩) he
  · intro u v h
    apply (W (-alpha E f)).injective
    apply lp.ext
    funext n
    rw [adjoint_coord,H_coord,h]


end
end Theory.FiniteBosons
