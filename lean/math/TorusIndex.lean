import Mathlib
import math.Irreducible

/-!
# Counting chiral zero modes with magnetic gluing

Use Fourier coefficients in the periodic direction of a two-torus.
The other coordinate x has period one, up to the gauge transition
that shifts the Fourier label by an integer d. In Landau gauge the
chiral first-order equation is f' = A (k − d x) f, with A positive.
We impose bounded coefficients and the gauge transition. Neither
a kernel dimension nor the form of its solutions is specified.

For positive flux the allowed profiles are Gaussians with periodic
coefficients. For negative flux boundedness kills every solution.
At zero flux the two kernels agree, so their difference is zero.
-/
namespace Theory.TorusIndex
open Complex Filter Topology
noncomputable section

abbrev Modes := ℤ → ℝ → ℂ

def space (A : ℝ) (d : ℤ) : Submodule ℂ Modes where
  carrier := {f |
    (∀ k x, HasDerivAt (f k) ((↑(A * ((k : ℝ) - (d:ℝ)*x)) : ℂ) * f k x) x) ∧
    (∀ k x, f (k+d) (x+1) = f k x) ∧
    ∃ M : ℝ, ∀ k x, ‖f k x‖ ≤ M}
  zero_mem' := by
    refine ⟨fun k x => ?_,fun _ _ => rfl,0,by simp⟩
    simp
  add_mem' := by
    rintro f g ⟨df,hf,M,bf⟩ ⟨dg,hg,N,bg⟩
    refine ⟨fun k x => ?_,fun k x => by simp [hf,hg],M+N,fun k x => ?_⟩
    · simpa only [Pi.add_apply,mul_add] using (df k x).add (dg k x)
    · exact (norm_add_le _ _).trans (add_le_add (bf k x) (bg k x))
  smul_mem' := by
    rintro c f ⟨df,hf,M,bf⟩
    refine ⟨fun k x => ?_,fun k x => by simp [hf],‖c‖*M,fun k x => ?_⟩
    · simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm] using! (df k x).const_mul c
    · rw [Pi.smul_apply,Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left (bf k x) (norm_nonneg _)

variable {A : ℝ} {N : ℕ} (ha : 0 < A) (hn : 0 < N)

def gaussian (A : ℝ) (N : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  Real.exp (-(A / (2*N)) * ((k:ℝ)-N*x)^2)

theorem positive (A : ℝ) (N : ℕ) (k : ℤ) (x : ℝ) : 0 < gaussian A N k x :=
  Real.exp_pos _

theorem shift (A : ℝ) (N : ℕ) (k : ℤ) (x : ℝ) :
    gaussian A N (k+N) (x+1) = gaussian A N k x := by
  unfold gaussian
  push_cast
  ring_nf

include hn in
theorem differential (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y => (gaussian A N k y : ℂ))
      ((↑(A * ((k:ℝ)-N*x)) : ℂ) * gaussian A N k x) x := by
  have h : HasDerivAt (gaussian A N k) (A*((k:ℝ)-N*x) * gaussian A N k x) x := by
    unfold gaussian
    convert (((((hasDerivAt_id' x).const_mul (N:ℝ)).const_sub (k:ℝ)).pow 2).const_mul
      (-(A/(2*N)))).exp using 1
    simp only [Pi.pow_apply]
    have hn' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simpa using h.ofReal_comp

def residue (k : ℤ) : Fin N :=
  ⟨(k%N).toNat, by
    have := Int.emod_lt_of_pos k (show (0:ℤ) < N by omega)
    omega⟩

def expand (A : ℝ) (hn : 0 < N) : (Fin N → ℂ) →ₗ[ℂ] Modes where
  toFun := fun c k x => c (residue hn k) * gaussian A N k x
  map_add' := by intros; funext k x; simp [add_mul]
  map_smul' := by intros; funext k x; simp [mul_assoc]

theorem unique (A : ℝ) (hn : 0 < N) : Function.Injective (expand A hn) := by
  intro c b he
  funext i
  have h := congrArg (fun f : Modes => f i.val 0) he
  have ei : residue hn i.val = i := by
    apply Fin.ext
    simp [residue,Int.emod_eq_of_lt (a := (i.val:ℤ)) (b := N) (by omega) (by omega)]
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,ei] at h
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (positive _ _ _ _).ne') h

include ha hn in
theorem kernel : space A N = LinearMap.range (expand A hn) := by
  ext f
  constructor
  · rintro ⟨df,hf,_⟩
    let c : ℤ → ℂ := fun k => f k 0 / gaussian A N k 0
    have rep (k : ℤ) (x : ℝ) : f k x = c k * gaussian A N k x := by
      let r := fun y : ℝ => f k y / (gaussian A N k y : ℂ)
      have dr (y : ℝ) : HasDerivAt r 0 y := by
        have h := (df k y).div (differential (A := A) hn k y)
          (Complex.ofReal_ne_zero.mpr (positive _ _ _ _).ne')
        push_cast at h
        convert h using 1
        all_goals first | rfl | ring
      have e : r x = r 0 := is_const_of_deriv_eq_zero (fun y => (dr y).differentiableAt)
        (fun y => (dr y).deriv) _ _
      exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (positive _ _ _ _).ne')).mp e
    have per : Function.Periodic c (N:ℤ) := by
      intro k
      have h := hf k 0
      rw [rep,rep,shift] at h
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (positive _ _ _ _).ne') h
    refine ⟨fun i => c i.val,?_⟩
    funext k x
    have h := per.int_mul (k / (N:ℤ)) (k % (N:ℤ))
    rw [Int.cast_id,Int.emod_add_ediv_mul] at h
    change c (residue hn k).val * _ = _
    rw [rep k x]
    simp [residue,Int.toNat_of_nonneg (Int.emod_nonneg k (by omega : (N : ℤ) ≠ 0)),← h]
  · rintro ⟨c,rfl⟩
    obtain ⟨i,_,hc⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖)
      ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    refine ⟨fun k x => ?_,fun k x => ?_,‖c i‖,fun k x => ?_⟩
    · simpa only [expand,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_natCast,
        mul_left_comm] using! (differential (A := A) hn k x).const_mul (c (residue hn k))
    · have hr : residue hn (k+N) = residue hn k := by
        apply Fin.ext
        simp [residue,Int.add_emod_right]
      simp [expand,hr,shift]
    · have hg : gaussian A N k x ≤ 1 := by
        rw [gaussian,Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
      change ‖c (residue hn k) * (gaussian A N k x : ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (positive _ _ _ _).le]
      exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (hc _ (Finset.mem_univ _))

include ha hn in
theorem dimension : Module.finrank ℂ (space A N) = N := by
  rw [kernel ha hn,LinearMap.finrank_range_of_inj (unique A hn),Module.finrank_pi,
    Fintype.card_fin]

include ha hn in
private theorem decay (k : ℤ) :
    Tendsto (gaussian A N k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (N:ℝ)*x - k) atTop atTop := by
    simpa only [sub_eq_add_neg,id] using tendsto_atTop_add_const_right (atTop : Filter ℝ)
      (-(k:ℝ)) (tendsto_id.const_mul_atTop (by positivity : 0 < (N:ℝ)))
  have hs := (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp h
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hs.const_mul_atTop (by positivity : 0 < A/(2*N)))
  unfold gaussian
  simpa only [Function.comp_def,neg_mul,sub_sq_comm (k : ℝ)] using he

include ha hn in
theorem opposite : space A (-(N:ℤ)) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro f ⟨df,_,M,hM⟩
  rw [Submodule.mem_bot]
  funext k x
  let F (y : ℝ) := f k y * (gaussian A N (-k) y : ℂ)
  have dz (y : ℝ) : HasDerivAt F 0 y := by
    have h := (df k y).mul (differential (A := A) hn (-k) y)
    push_cast at h
    convert h using 1
    all_goals first | rfl | ring
  have eq (y : ℝ) : F y = F x :=
    is_const_of_deriv_eq_zero (fun z => (dz z).differentiableAt) (fun z => (dz z).deriv) _ _
  have h₀ : Tendsto F atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (decay ha hn (-k)).const_mul M
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    refine Eventually.of_forall fun y => ?_
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (positive _ _ _ _).le]
    exact mul_le_mul_of_nonneg_right (hM k y) (positive _ _ _ _).le
  have z : F x = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun y => (eq y).symm)) h₀
  exact (mul_eq_zero.mp z).resolve_right (Complex.ofReal_ne_zero.mpr (positive _ _ _ _).ne')

def index (A : ℝ) (d : ℤ) : ℤ :=
  (Module.finrank ℂ (space A d) : ℤ) - Module.finrank ℂ (space A (-d))

include ha in
/-- Flux can be positive, zero or negative. -/
theorem index_eq (d : ℤ) : index A d = d := by
  have h (n : ℕ) : index A n = n := by
    by_cases hn : n = 0
    · subst n; simp [index]
    · rw [index,dimension ha (Nat.pos_of_ne_zero hn),opposite ha (Nat.pos_of_ne_zero hn),
        finrank_bot]
      simp
  cases d with
  | ofNat n => exact h n
  | negSucc n =>
    change index A (-((n+1:ℕ):ℤ)) = -((n+1:ℕ):ℤ)
    exact (show index A (-((n+1:ℕ):ℤ)) = -index A (n+1:ℕ) by
      unfold index
      rw [neg_neg,neg_sub]).trans
      (congrArg Neg.neg (h (n+1)))

end
end Theory.TorusIndex
