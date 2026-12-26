import math.WilsonWave
import math.WilsonEnvelope

/-!
# The full Laplacian preserves the Ward relations

The squared norm of the differentiated field supplies the last
coefficient of a radial comparison system.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonRadial WilsonInvariant
open scoped ContDiff

variable {t i j : Index} {F G : V → ℝ} {P : Index → V → ℝ} {x : V} {r b : ℝ}

theorem box_swap (h : Regular t F) (p : x ∈ above t) (i : Index) :
    D i (box F) x = box (D i F) x := by
  unfold box
  rw [d_sum i Finset.univ (B:=fun j => D j (D j F))
    (fun j _ => (h.d j |>.d j) _ p)]
  exact Finset.sum_congr rfl fun j _ => d2_swap h p i j

theorem box_same (a : F =ᶠ[𝓝 x] G) : box F x = box G x := by
  refine Finset.sum_congr rfl fun i _ => d_same ?_ _
  exact a.eventually_nhds.mono fun _ h => d_same h i

theorem box_add (h : Regular t F) (g : Regular t G) (p : x ∈ above t) :
    box (fun y => F y + G y) x = box F x + box G x := by
  unfold box
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have a : D i (fun y => F y + G y) =ᶠ[𝓝 x] fun y => D i F y + D i G y :=
    ((up_open t).eventually_mem p).mono fun y q => d_add i (h y q) (g y q)
  rw [d_same a,d_add _ (h.d i _ p) (g.d i _ p)]

theorem box_scaled (h : Regular t F) (p : x ∈ above t) (c : ℝ) :
    box (fun y => c * F y) x = c * box F x := by
  unfold box
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have a : D i (fun y => c * F y) =ᶠ[𝓝 x] fun y => c * D i F y :=
    ((up_open t).eventually_mem p).mono fun y q => d_const i c (h y q)
  rw [d_same a,d_const _ _ (h.d i _ p)]

theorem box_coord (h : Regular t F) (p : x ∈ above t) (j : Index) :
    box (fun y : V => y j * F y) x = x j * box F x + 2 * D j F x := by
  have e (i : Index) : D i (D i (fun y : V => y j * F y)) x =
      x j * D i (D i F) x + if i = j then 2*D i F x else 0 := by
    have a : D i (fun y : V => y j * F y) =ᶠ[𝓝 x]
        fun y => y j * D i F y + if j = i then F y else 0 :=
      ((up_open t).eventually_mem p).mono fun y q => d_coord i j (h y q)
    rw [d_same a i]
    by_cases u : i = j
    · subst i
      simp only [ite_true,d_add _ ((coord j).contDiffAt.mul (h.d j _ p)) (h _ p),
        d_coord _ _ (h.d j _ p)]
      ring
    simp only [ite_eq_right u,ite_eq_right (Ne.symm u),add_zero,d_coord _ _ (h.d i _ p)]
  simp [box,e,Finset.sum_add_distrib,Finset.mul_sum]

theorem box_sum (u : Finset Index) (h : ∀ j ∈ u, Regular t (P j)) (p : x ∈ above t) :
    box (fun y => ∑ j ∈ u, P j y) x = ∑ j ∈ u, box (P j) x := by
  unfold box
  rw [Finset.sum_comm (s:=u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : D i (fun y => ∑ j ∈ u, P j y) =ᶠ[𝓝 x] fun y => ∑ j ∈ u, D i (P j) y :=
    ((up_open t).eventually_mem p).mono fun y q => d_sum i u (fun j b => h j b y q)
  rw [d_same a]
  exact d_sum i u (B:=fun j => D i (P j)) (fun j b => (h j b).d i _ p)

theorem Balance.differentiated (h : Balance t F P) :
    Balance t (box F) (fun i => box (P i)) := by
  refine ⟨h.regular.box,fun i => (h.components i).box,?_,?_⟩
  · intro y p i b
    have u : (fun x : V => x t * D i F x) =ᶠ[𝓝 y]
        fun x => x i * D t F x + (-4) * P i x :=
      ((up_open t).eventually_mem p).mono fun _ q => h.rotate _ q i b
    have v := box_same u
    rw [box_coord (h.regular.d i) p,
      box_add (t:=t) (fun z a => (coord i).contDiffAt.mul (h.regular.d t z a))
        (fun z a => contDiffAt_const.mul (h.components i z a)) p,
      box_coord (h.regular.d t) p,box_scaled (h.components i) p,d_swap (h.regular y p) i t] at v
    rw [box_swap h.regular p,box_swap h.regular p]
    linarith only [v]
  intro y p
  have u : (fun x => (∑ i ∈ side t, D i (P i) x) + D t F x) =ᶠ[𝓝 y] fun _ => 0 :=
    ((up_open t).eventually_mem p).mono fun _ q => h.conserve _ q
  have v := box_same u
  have g : Regular t (fun x => ∑ i ∈ side t, D i (P i) x) :=
    fun _ q => ContDiffAt.sum (f:=fun i => D i (P i)) fun i _ => (h.components i).d i _ q
  rw [box_add g (h.regular.d t) p,
    box_sum (side t) (P:=fun i => D i (P i)) (fun i _ => (h.components i).d i) p,
    show box (fun _ => 0) y = 0 by unfold box D WilsonJet.dir; simp] at v
  simpa only [box_swap (h.components _) p,box_swap h.regular p] using! v


theorem Balance.ode (h : Balance t F P) (p : 0 < r) :
    HasDerivAt (fun s => -value t (D t F) s)
      (-(value t (box F) r + 7/r * (-value t (D t F) r))) r := by
  have v := h.axis_first p
  have k : value t (box F) r + 7/r * (-value t (D t F) r) = D t (D t F) (spine t r) := by
    rw [value,value,box_eq t]
    field_simp
    linarith only [v]
  rw [k]
  exact (spine_deriv (h.regular.d t) p).neg

/-- Canonical functions for the radial comparisons. Only the strict
excess over the plateau needs separate verification. -/
def system (h : Balance t F P) (a : PositiveTime t F)
    (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
    (u : ∀ r, 0 < r → b < value t F r) : Data where
  Y r := value t F r - b
  X r := -value t (D t F) r
  L := value t (box F)
  B r := -value t (D t (box F)) r
  Z := value t (box (box F))
  pos r p := sub_pos.mpr (u _ p)
  down r p := time_neg h.regular m p
  subharmonic r p := box_pos h a m p
  gram r p := centered_gram h a m l p
  dy r p := by rw [neg_neg]; exact (spine_deriv h.regular p).sub_const _
  dx r p := h.ode p
  dl r p := by rw [neg_neg]; exact spine_deriv h.regular.box p
  db r p := h.differentiated.ode p


end
end Theory.WilsonLaplace
