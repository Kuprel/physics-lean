import math.LoopSecants

/-!
# Uniform local continuity from rational measurements

Use two rational physical lengths on either side of the requested
length. For a convex sequence the corresponding secants give one
Lipschitz constant valid on every sufficiently fine grid.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set

def tickAt (d : ℕ) (a : ℝ) := ⌊a*d⌋₊

variable {X : Type*} {l : Filter X} {L d : X → ℕ} {f : X → ℕ → ℝ}
  {a b B : ℝ} {i j : X → ℕ}

structure Mesh (l : Filter X) (d L : X → ℕ) (B : ℝ) : Prop where
  finer : Tendsto d l atTop
  within : ∀ᶠ p in l, B ≤ coord (d p) (L p)

def marks (l : Filter X) (d : X → ℕ) (f : X → ℕ → ℝ) (B : ℝ) :=
  ∀ r : ℚ, (r:ℝ) ∈ Ioo 0 B → ∃ z, Tendsto (fun p => f p (tickAt (d p) r)) l (𝓝 z)

theorem Mesh.tick (h : Mesh l d L B) (z : 0 ≤ a) :
    approaches l d (fun p => tickAt (d p) a) a :=
  (tendsto_nat_floor_mul_div_atTop z).comp (tendsto_natCast_atTop_atTop.comp h.finer)

theorem Mesh.less (h : Mesh l d L B) (x : approaches l d i a)
    (y : approaches l d j b) (p : a < b) : ∀ᶠ u in l, i u < j u := by
  filter_upwards [h.finer.eventually (eventually_gt_atTop 0),Tendsto.eventually_lt x y p] with u q e
  exact (coord_less q).mp e

theorem Mesh.inside (h : Mesh l d L B) (x : approaches l d i a)
    (p : a < B) : ∀ᶠ u in l, i u < L u := by
  filter_upwards [h.finer.eventually (eventually_gt_atTop 0),h.within,
    Tendsto.eventually x (gt_mem_nhds p)] with u y b e
  exact (coord_less y).mp (lt_of_lt_of_le e b)

theorem marks.measured (v : marks l d f B) (h : Mesh l d L B) {r s : ℚ}
    (b₀ : 0 < (r:ℝ)) (b₁ : (r:ℝ) < s) (b₂ : (s:ℝ) < B) :
    ∃ z, Tendsto (fun p => chord (f p) (d p) (tickAt (d p) r) (tickAt (d p) s)) l (𝓝 z) := by
  obtain ⟨x,a⟩ := v r ⟨b₀,b₁.trans b₂⟩
  obtain ⟨y,b⟩ := v s ⟨b₀.trans b₁,b₂⟩
  exact ⟨_,(b.sub a).div (Tendsto.sub (h.tick (b₀.trans b₁).le) (h.tick b₀.le))
    (sub_pos.mpr b₁).ne'⟩

theorem marks.uniform (v : marks l d f B) (h : Mesh l d L B)
    (s : ∀ᶠ p in l, Rising (L p) (f p)) (e : a ∈ Ioo 0 B) :
    ∃ K c : ℝ, 0 < K ∧ a < c ∧ c < B ∧
      ∀ (b : ℝ), a ≤ b → b < c → ∀ i j, approaches l d i a → approaches l d j b →
        ∀ᶠ p in l, |f p (i p)-f p (j p)| ≤ |coord (d p) (i p)-coord (d p) (j p)| * K := by
  obtain ⟨r,r₁,r₂⟩ := exists_rat_btwn e.1
  obtain ⟨q,q₁,q₂⟩ := exists_rat_btwn r₁
  obtain ⟨t,t₁,t₂⟩ := exists_rat_btwn e.2
  obtain ⟨u,u₁,u₂⟩ := exists_rat_btwn t₂
  obtain ⟨x,k⟩ := v.measured h q₁ q₂ (r₂.trans e.2)
  obtain ⟨y,m⟩ := v.measured h (e.1.trans t₁) u₁ u₂
  let K := |x|+|y|+1
  have p : -K < x := by unfold K; linarith [neg_le_abs x,abs_nonneg y]
  have w : y < K := by unfold K; linarith [le_abs_self y,abs_nonneg x]
  refine ⟨K,t,by unfold K; positivity,t₁,t₂,?_⟩
  intro b g a₀ i j l₀ l₁
  have z := h.tick q₁.le
  have o := h.tick r₁.le
  have t₀ := h.tick (e.1.trans t₁).le
  have u₀ := h.tick ((e.1.trans t₁).trans u₁).le
  filter_upwards [s,h.finer.eventually (eventually_gt_atTop 0),h.less z o q₂,h.less t₀ u₀ u₁,
    h.inside u₀ u₂,k.eventually (lt_mem_nhds p),m.eventually (gt_mem_nhds w),h.less o l₀ r₂,
    h.less l₀ t₀ t₁,h.less o l₁ (r₂.trans_le g),h.less l₁ t₀ a₀]
    with n d₀ b₀ g₁ g₂ g₃ v₁ v₂ z₁ z₂ z₃ z₄
  exact inside_lipschitz d₀ b₀ g₁ g₂ g₃.le v₁.le v₂.le z₁.le z₂.le z₃.le z₄.le

end
end Theory.LoopBounds
