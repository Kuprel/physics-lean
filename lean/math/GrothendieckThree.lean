import Mathlib

/-!
# Real Grothendieck constant of order three

Use all real linear functionals on rectangular correlation tables. A
functional is normalized if its value on each pair of sign vectors is
at most one. Flipping one vector gives the opposite inequality for free.
The supremum over unit vectors is finite without any use of Grothendieck's
inequality in infinite dimension.
-/
namespace Theory.GrothendieckThree
noncomputable section
open Set

abbrev Table (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Dir := {x : Fin 3 → ℝ // ∑ i, x i ^ 2 = 1}
variable {m n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else -1

def product (a : Fin m → ℝ) (b : Fin n → ℝ) : Table m n := fun i j => a i * b j

def vertex (s : (Fin m → Bool) × (Fin n → Bool)) : Table m n :=
  product (bit ∘ s.1) (bit ∘ s.2)

def Local (X : Table m n) := X ∈ convexHull ℝ (range vertex)

def Valid (F : Table m n →ₗ[ℝ] ℝ) := ∀ s, F (vertex s) ≤ 1

theorem inequality {F : Table m n →ₗ[ℝ] ℝ} (hF : Valid F) {X : Table m n}
    (h : Local X) : F X ≤ 1 :=
  by
    refine convexHull_min ?_ (convex_halfSpace_le F.isLinear 1) h
    rintro _ ⟨s,rfl⟩
    exact hF s

/-- A violated inequality exists whenever the finite table is nonlocal. -/
theorem dual (X : Table m n) : Local X ↔ ∀ F, Valid F → F X ≤ 1 := by
  refine ⟨fun h _ hf => inequality hf h,fun h => ?_⟩
  by_contra hn
  obtain ⟨f,c,sep,lt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range vertex)) ((finite_range _).isClosed_convexHull ℝ) hn
  have small (s : (Fin m → Bool) × (Fin n → Bool)) : f (vertex s) < c :=
    sep _ (subset_convexHull ℝ _ (mem_range_self _))
  have hc : 0 < c := by
    let p : (Fin m → Bool) × (Fin n → Bool) := (fun _ => true,fun _ => true)
    let q : (Fin m → Bool) × (Fin n → Bool) := (fun _ => false,fun _ => true)
    have e : vertex q = -vertex p := by ext; simp [p,q,vertex,product,bit]
    have e' := small q
    rw [e,map_neg] at e'
    linarith [small p]
  have hv : Valid (c⁻¹ • f.toLinearMap) := by
    intro s
    change c⁻¹ * f (vertex s) ≤ 1
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact (small s).le
  have hh := h _ hv
  change c⁻¹ * f X ≤ 1 at hh
  rw [inv_mul_le_iff₀ hc,mul_one] at hh
  exact lt.not_ge hh

theorem signs (u : Fin m → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    u ∈ convexHull ℝ (range fun s : Fin m → Bool => bit ∘ s) := by
  let t := fun _ : Fin m => ({-1,1} : Set ℝ)
  have h : u ∈ convexHull ℝ (univ.pi t) := by
    refine mem_convexHull_pi fun i _ => ?_
    dsimp [t]
    rw [convexHull_pair,segment_eq_Icc (by norm_num)]
    exact abs_le.mp (hu i)
  refine convexHull_mono ?_ h
  intro v hv
  refine ⟨fun i => decide (v i = 1),?_⟩
  funext i
  have he : v i = -1 ∨ v i = 1 := hv i (mem_univ i)
  rcases he with e|e <;> norm_num [bit,e]

theorem box {F : Table m n →ₗ[ℝ] ℝ} (hf : Valid F)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    F (product u v) ≤ 1 := by
  have left : IsLinearMap ℝ (fun x => F (product x v)) := by
    constructor
    · intro x y
      rw [← map_add]
      congr 1
      ext; simp [product,add_mul]
    · intro r x
      rw [← map_smul]
      congr 1
      ext; simp [product,mul_assoc]
  refine convexHull_min ?_ (convex_halfSpace_le left 1) (signs u hu)
  rintro _ ⟨s,rfl⟩
  have right : IsLinearMap ℝ (fun y => F (product (bit ∘ s) y)) := by
    constructor
    · intro x y
      rw [← map_add]
      congr 1
      ext; simp [product,mul_add]
    · intro r y
      rw [← map_smul]
      congr 1
      ext; simp [product,mul_left_comm]
  refine convexHull_min ?_ (convex_halfSpace_le right 1) (signs v hv)
  rintro _ ⟨t,rfl⟩
  exact hf (s,t)

def dots (a : Fin m → Dir) (b : Fin n → Dir) : Table m n :=
  fun i j => ∑ k, (a i).val k * (b j).val k

theorem coordinate (u : Dir) (k : Fin 3) : |u.val k| ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => u.val i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  rw [u.property] at h
  exact abs_le.mpr (by constructor <;> nlinarith)

theorem bound (a : Fin m → Dir) (b : Fin n → Dir)
    {F : Table m n →ₗ[ℝ] ℝ} (hf : Valid F) : F (dots a b) ≤ 3 := by
  let W := fun k => product (fun i => (a i).val k) (fun j => (b j).val k)
  have e : dots a b = ∑ k, W k := by ext; simp [dots,Finset.sum_apply,W,product]
  rw [e,map_sum]
  calc
    _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun k _ =>
      box hf _ _ (fun i => coordinate (a i) k) (fun j => coordinate (b j) k)
    _ = 3 := by norm_num

def scores : Set ℝ := {z | ∃ (m n : ℕ) (a : Fin m → Dir) (b : Fin n → Dir)
    (F : Table m n →ₗ[ℝ] ℝ), Valid F ∧ F (dots a b) = z}

def K : ℝ := sSup scores

theorem scores_bounded : BddAbove scores := by
  refine ⟨3,?_⟩
  rintro _ ⟨_,_,a,b,F,hf,rfl⟩
  exact bound a b hf

theorem one_score : 1 ∈ scores := by
  let u : Dir := ⟨![1,0,0],by simp [Fin.sum_univ_succ]⟩
  let F : Table 1 1 →ₗ[ℝ] ℝ := {
    toFun := fun x => x 0 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨1,1,fun _ => u,fun _ => u,F,?_,?_⟩
  · intro s
    change bit (s.1 0) * bit (s.2 0) ≤ 1
    cases s.1 0 <;> cases s.2 0 <;> norm_num [bit]
  · change ∑ i, u.val i * u.val i = 1
    simpa [sq] using u.property

theorem K_bounds : 1 ≤ K ∧ K ≤ 3 :=
  ⟨le_csSup scores_bounded one_score,csSup_le ⟨1,one_score⟩ (by
    rintro _ ⟨_,_,a,b,F,hf,rfl⟩; exact bound a b hf)⟩

def AllLocal (v : ℝ) : Prop :=
  ∀ (m n : ℕ) (a : Fin m → Dir) (b : Fin n → Dir), Local (v • dots a b)

/-- Includes the boundary, even when no finite experiment attains K. -/
theorem threshold {v : ℝ} (hv : 0 ≤ v) : AllLocal v ↔ v ≤ 1 / K := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one K_bounds.1
  rw [le_div_iff₀ hk]
  constructor
  · intro h
    rcases hv.eq_or_lt with rfl|hpos
    · simp
    rw [mul_comm,← le_div_iff₀ hpos]
    refine csSup_le ⟨1,one_score⟩ ?_
    rintro _ ⟨m,n,a,b,F,hf,rfl⟩
    rw [le_div_iff₀ hpos,mul_comm]
    simpa only [map_smul,smul_eq_mul] using inequality hf (h m n a b)
  · intro h m n a b
    apply (dual _).mpr
    intro F hf
    rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_csSup scores_bounded ⟨m,n,a,b,F,hf,rfl⟩) hv).trans h

end
end Theory.GrothendieckThree
