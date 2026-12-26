import math.CoupledReadout
import math.RelationalTime

/-!
# A clock for fully coupled motion

Each row of the two position blocks sweeps signed area at the same
constant rate. Use a diagonal entry of B as a temporary coordinate on
any interval where its derivative stays positive. No determinant of
a position block occurs. The input event type has no order or labels
other than its reports and the axes used in the experiment.
-/

namespace Theory.JacobiEvolution.Coupled
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

variable {m : ℕ} [NeZero m] {E : Type*}

theorem area (F : Tidal m) (t : ℝ) :
    A F t * (D F t)ᵀ - B F t * (C F t)ᵀ = 1 := by
  let M := fromBlocks (A F t) (B F t) (C F t) (D F t)
  let N := fromBlocks (D F t)ᵀ (-(B F t)ᵀ) (-(C F t)ᵀ) (A F t)ᵀ
  have w (x y : Data m) := wronskian F.symm (deviation F.cont 0 x)
    (deviation F.cont 0 y) 0 t
  have ac : (A F t)ᵀ * C F t = (C F t)ᵀ * A F t := by
    apply sub_eq_zero.mp
    simpa [A,C,JacobiEvolution.J,V,initial F.cont] using w (1,0) (1,0)
  have bd : (B F t)ᵀ * D F t = (D F t)ᵀ * B F t := by
    apply sub_eq_zero.mp
    simpa [B,D,JacobiEvolution.J,V,initial F.cont] using w (0,1) (0,1)
  have ad : (A F t)ᵀ * D F t - (C F t)ᵀ * B F t = 1 := by
    simpa [A,B,C,D,JacobiEvolution.J,V,initial F.cont] using w (1,0) (0,1)
  have da : (D F t)ᵀ * A F t - (B F t)ᵀ * C F t = 1 := by
    simpa [A,B,C,D,JacobiEvolution.J,V,initial F.cont] using congrArg Neg.neg (w (0,1) (1,0))
  have one : (1 : Matrix (Fin m ⊕ Fin m) _ ℝ) =
      fromBlocks (1 : Screen m) 0 0 (1 : Screen m) := fromBlocks_one.symm
  have nm : N * M = 1 := by
    unfold N M
    rw [one,fromBlocks_multiply,fromBlocks_inj]
    simp only [neg_mul]
    exact ⟨by simpa [sub_eq_add_neg] using da,by rw [bd,add_neg_cancel],
      by rw [ac,neg_add_cancel],by simpa [sub_eq_add_neg,add_comm] using ad⟩
  have mn := mul_eq_one_comm.mp nm
  unfold M N at mn
  rw [one,fromBlocks_multiply,fromBlocks_inj] at mn
  simpa [sub_eq_add_neg] using mn.1

def curve (index : E → ℝ) (value : E → Screen m) (x : ℝ) : Screen m := by
  classical
  exact if h : ∃ e, index e = x then value h.choose else 0

omit [NeZero m] in
theorem curve_eq {idx : E → ℝ} {f : E → Screen m} {x : ℝ} {v : Screen m}
    (m : x ∈ range idx) (h : ∀ e, idx e = x → f e = v) :
    curve idx f x = v := by
  have a : ∃ e, idx e = x := m
  rw [curve,dite_eq_left a]
  exact h _ a.choose_spec

variable (r : Fin m) (P : E → Report m)

def index (e : E) := (P e).B r r

def first := curve (index r P) (fun e => (P e).A)
def second := curve (index r P) (fun e => (P e).B)

/-- In the observable coordinate this matrix must be a scalar multiple
of the identity. Every diagonal entry gives the same integrand. -/
def sweep (x : ℝ) := first r P x * (deriv (second r P) x)ᵀ -
  second r P x * (deriv (first r P) x)ᵀ

def time (e : E) := ∫ x in (0:ℝ)..index r P e, sweep r P x r r

def coordinate (F : Tidal m) (t : ℝ) := B F t r r
def speed (F : Tidal m) (t : ℝ) := D F t r r

theorem rate (F : Tidal m) (t : ℝ) :
    HasDerivAt (coordinate r F) (speed r F t) t :=
  (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp
    (deviation F.cont 0 (0,1) t).velocity r r

theorem coordinate_cont (F : Tidal m) : Continuous (coordinate r F) :=
  continuous_iff_continuousAt.mpr fun t => (rate r F t).continuousAt

theorem speed_cont (F : Tidal m) : Continuous (speed r F) := by
  have c : Continuous (D F) := continuous_iff_continuousAt.mpr fun t =>
    (deviation F.cont 0 (0,1) t).law.continuousAt
  exact c.matrix_elem r r

theorem start (F : Tidal m) : coordinate r F 0 = 0 ∧ speed r F 0 = 1 := by
  simp [coordinate,speed,B,D,JacobiEvolution.J,V,initial F.cont]

/-- Used to state correctness. Neither F nor τ is an input to the clock. -/
structure Describes (F : Tidal m) (τ : E → ℝ) : Prop where
  domain : IsOpen (range τ)
  interval : Convex ℝ (range τ)
  launch : 0 ∈ range τ
  chart : ∀ t ∈ range τ, 0 < speed r F t
  data : ∀ e, P e = sample F (τ e)

namespace Describes
variable {r P} {F : Tidal m} {τ : E → ℝ} (h : Describes r P F τ)
include h

theorem index_eq (e : E) : index r P e = coordinate r F (τ e) := by
  rw [index,h.data,read_B,coordinate]

theorem ordered : StrictMonoOn (coordinate r F) (range τ) := by
  apply strictMonoOn_of_deriv_pos h.interval (coordinate_cont r F).continuousOn
  intro t ht
  rw [(rate r F t).deriv]
  exact h.chart t (interior_subset ht)

theorem before (e f : E) : index r P e < index r P f ↔ τ e < τ f := by
  rw [h.index_eq,h.index_eq]
  exact h.ordered.lt_iff_lt (mem_range_self e) (mem_range_self f)

theorem image_open : IsOpen (coordinate r F '' range τ) :=
  Relational.open_range h.domain h.interval (coordinate_cont r F).continuousOn h.ordered

theorem inverse_cont {x : ℝ} (hx : x ∈ coordinate r F '' range τ) :
    ContinuousAt (Function.invFunOn (coordinate r F) (range τ)) x := by
  let g := Function.invFunOn (coordinate r F) (range τ)
  have left : LeftInvOn g (coordinate r F) (range τ) := h.ordered.injOn.leftInvOn_invFunOn
  have mono : StrictMonoOn g (coordinate r F '' range τ) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ lt
    rw [left hu,left hv]
    exact (h.ordered.lt_iff_lt hu hv).mp lt
  have image : g '' (coordinate r F '' range τ) = range τ :=
    h.ordered.injOn.invFunOn_image (Subset.refl _)
  exact mono.continuousAt_of_image_mem_nhds (h.image_open.mem_nhds hx)
    (by rw [image]; exact h.domain.mem_nhds (Function.invFunOn_mem hx))

private theorem read_curve {value : E → Screen m} {f : ℝ → Screen m}
    (eq : ∀ e, value e = f (τ e)) {t : ℝ} (ht : t ∈ range τ) :
    curve (index r P) value (coordinate r F t) = f t := by
  refine curve_eq ?_ ?_
  · obtain ⟨e,rfl⟩ := ht
    exact ⟨e,h.index_eq e⟩
  · intro e he
    have v := h.ordered.injOn (mem_range_self e) ht ((h.index_eq e).symm.trans he)
    rw [eq,v]

theorem read_first {t : ℝ} (ht : t ∈ range τ) :
    first r P (coordinate r F t) = A F t :=
  h.read_curve (fun e => by rw [h.data,read_A]) ht

theorem read_second {t : ℝ} (ht : t ∈ range τ) :
    second r P (coordinate r F t) = B F t :=
  h.read_curve (fun e => by rw [h.data,read_B]) ht

private theorem differentiate {f g : ℝ → Screen m} {v : Screen m} {t : ℝ}
    (m : t ∈ range τ) (eq : ∀ s ∈ range τ, f (coordinate r F s) = g s)
    (dg : HasDerivAt g v t) :
    deriv f (coordinate r F t) = (speed r F t)⁻¹ • v := by
  let u := Function.invFunOn (coordinate r F) (range τ)
  have a : coordinate r F t ∈ coordinate r F '' range τ := ⟨t,m,rfl⟩
  have left : u (coordinate r F t) = t := h.ordered.injOn.leftInvOn_invFunOn m
  have dr : HasDerivAt (coordinate r F) (speed r F t) (u (coordinate r F t)) := by
    rw [left]; exact rate r F t
  have du : HasDerivAt u (speed r F t)⁻¹ (coordinate r F t) := by
    apply HasDerivAt.of_local_left_inverse (h.inverse_cont a) dr (h.chart t m).ne'
    filter_upwards [h.image_open.mem_nhds a] with x hx using Function.invFunOn_eq hx
  rw [← left] at dg
  apply ((dg.scomp _ du).congr_of_eventuallyEq ?_).deriv
  filter_upwards [h.image_open.mem_nhds a] with x hx
  rw [Function.comp_apply,← eq _ (Function.invFunOn_mem hx),Function.invFunOn_eq hx]

theorem sweep_eq {t : ℝ} (ht : t ∈ range τ) :
    sweep r P (coordinate r F t) = (speed r F t)⁻¹ • (1 : Screen m) := by
  have da : deriv (first r P) (coordinate r F t) = (speed r F t)⁻¹ • C F t :=
    h.differentiate ht (fun _ m => h.read_first m) (deviation F.cont 0 (1,0) t).velocity
  have db : deriv (second r P) (coordinate r F t) = (speed r F t)⁻¹ • D F t :=
    h.differentiate ht (fun _ m => h.read_second m) (deviation F.cont 0 (0,1) t).velocity
  rw [sweep,da,db,h.read_first ht,h.read_second ht,transpose_smul,transpose_smul,
    Matrix.mul_smul,Matrix.mul_smul,← smul_sub,area]

theorem weight_at {t : ℝ} (ht : t ∈ range τ) :
    sweep r P (coordinate r F t) r r = (speed r F t)⁻¹ := by
  simp [h.sweep_eq ht]

theorem weight_cont :
    ContinuousOn (fun x => sweep r P x r r) (coordinate r F '' range τ) := by
  let g := Function.invFunOn (coordinate r F) (range τ)
  have u : ContinuousOn (fun x => (speed r F (g x))⁻¹) (coordinate r F '' range τ) := by
    apply h.image_open.continuousOn_iff.mpr
    intro x hx
    exact ((speed_cont r F).continuousAt.comp (h.inverse_cont hx)).inv₀
      (h.chart _ (Function.invFunOn_mem hx)).ne'
  apply u.congr
  rintro _ ⟨t,ht,rfl⟩
  dsimp only
  rw [show g (coordinate r F t) = t from h.ordered.injOn.leftInvOn_invFunOn ht,h.weight_at ht]

theorem elapsed : time r P = τ := by
  let T := fun x => ∫ u in (0:ℝ)..x, sweep r P u r r
  have zero : 0 ∈ coordinate r F '' range τ := ⟨0,h.launch,(start r F).1⟩
  have ht (t : ℝ) (m : t ∈ range τ) : HasDerivAt (T ∘ coordinate r F) 1 t := by
    have img : coordinate r F t ∈ coordinate r F '' range τ := ⟨t,m,rfl⟩
    have sub := (h.interval.isPreconnected.image _ (coordinate_cont r F).continuousOn).ordConnected.uIcc_subset zero img
    have u : HasDerivAt T (sweep r P (coordinate r F t) r r) (coordinate r F t) :=
      intervalIntegral.integral_hasDerivAt_right (h.weight_cont.mono sub).intervalIntegrable
        (h.weight_cont.stronglyMeasurableAtFilter h.image_open _ img)
        (h.image_open.continuousOn_iff.mp h.weight_cont img)
    apply (u.comp t (rate r F t)).congr_deriv
    rw [h.weight_at m,inv_mul_cancel₀ (h.chart t m).ne']
  have eq : EqOn (T ∘ coordinate r F) id (range τ) := by
    apply h.domain.eqOn_of_deriv_eq h.interval.isPreconnected
      (fun t m => (ht t m).differentiableAt.differentiableWithinAt)
      differentiableOn_id _ h.launch
    · simp [T,(start r F).1]
    · intro t m
      exact (ht t m).deriv.trans (hasDerivAt_id t).deriv.symm
  funext e
  rw [time,h.index_eq]
  exact eq (mem_range_self e)

end Describes

theorem some_branch (F : Tidal m) :
    ∃ I : Set ℝ, Describes r (fun e : I => sample F e.val) F (fun e => e.val) := by
  have nh := (speed_cont r F).continuousAt.eventually (eventually_gt_nhds
    (show 0 < speed r F 0 by rw [(start r F).2]; exact one_pos))
  obtain ⟨a,b,ab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
  have eq : range (fun e : Ioo a b => e.val) = Ioo a b := by ext; simp
  exact ⟨Ioo a b,by
    constructor
    · rw [eq]; exact isOpen_Ioo
    · rw [eq]; exact convex_Ioo a b
    · rw [eq]; exact ab
    · rw [eq]; exact fun _ ht => sub ht
    · intro; rfl⟩

end
end Theory.JacobiEvolution.Coupled
