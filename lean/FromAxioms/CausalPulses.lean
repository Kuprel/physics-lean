import FromAxioms.ObserverAction

/-!
# From restrictions on controlled influences to spacelike interference

A20 and A21 are expanded over the same set of physical links. The
geometry and the identification of a controllable change of the remote
binary statistics with a link between the apparatus supports are
separate experimental inputs. The speed in A21 need not be known.
-/
namespace FromAxioms.CausalPulses
open ObserverAction
open scoped NNReal
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev Frame (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :=
  {L : Module.End ℝ (Event X) // inertial L}

theorem allowed {v : X} (hv : ‖v‖ = 1) {g a : ℝ} (hg : 0 < g)
    (eq : g^2 - a^2 = 1) : inertial (boost v g a) := by
  let u : ℝ → ℝ := fun t => Real.sqrt (1+(t*a)^2)
  have he : u 1 = g := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) hg.le).mpr
    linarith
  refine ⟨fun t => boost v (u t) (t*a),fun p => ?_,?_,?_,fun t => ?_⟩
  · simp only [boost,LinearMap.coe_mk,AddHom.coe_mk,u]
    fun_prop
  · ext p <;> simp [boost,u]
  · simp only [he,one_mul]
  · have h : (u t)^2 - (t*a)^2 = 1 := by
      unfold u
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hl := reverse hv h
    have hr := reverse hv (show (u t)^2 - (-(t*a))^2 = 1 by rw [neg_sq,h])
    rw [neg_neg] at hr
    exact ⟨⟨hl.injective,hr.surjective⟩,preserves hv h⟩

/-- A spacelike displacement admits a simultaneous frame connected
to the identity by an explicit path of interval-preserving boosts. -/
theorem simultaneous (p : Event X) (sp : interval p < 0) :
    ∃ L : Frame X, (L.val p).1 = 0 ∧ 0 < ‖(L.val p).2‖ := by
  unfold interval at sp
  have hx : 0 < ‖p.2‖ := by nlinarith [norm_nonneg p.2,sq_nonneg p.1]
  let v := ‖p.2‖⁻¹ • p.2
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      inv_mul_cancel₀ hx.ne']
  have hvp : inner ℝ v p.2 = ‖p.2‖ := by
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hx.ne']
  let d := Real.sqrt (‖p.2‖^2-p.1^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have eq : (‖p.2‖/d)^2 - (-p.1/d)^2 = 1 := by
    rw [div_pow,div_pow,neg_sq,← sub_div,show d^2 = _ from Real.sq_sqrt (by linarith :
      0 ≤ ‖p.2‖^2-p.1^2)]
    exact div_self (by linarith)
  let L : Frame X := ⟨_,allowed hv (div_pos hx hd) eq⟩
  have time : (L.val p).1 = 0 := by
    change ‖p.2‖/d * p.1 + -p.1/d * inner ℝ v p.2 = 0
    rw [hvp]
    ring
  refine ⟨L,time,?_⟩
  have h : interval (L.val p) = interval p := preserves hv eq p
  unfold interval at h
  rw [time] at h
  nlinarith [norm_nonneg (L.val p).2]

variable {Link : Type*} (src dst : Link → Event X)
def elapsed (L : Frame X) (l : Link) := (L.val (dst l - src l)).1
def distance (L : Frame X) (l : Link) : ℝ≥0 := ‖(L.val (dst l - src l)).2‖₊

variable (a20 : ∀ i l, 0 ≤ elapsed src dst i l)
  (a21 : ∃ c : ℝ, 0 < c ∧ ∀ i l,
    (distance src dst i l : ℝ) ≤ c * |elapsed src dst i l|)

include a20 a21 in
/-- The invariant cone is a consequence of the two propagation rules
and the available frames. There is no assumption that the speed bound
in A21 equals one in the chosen coordinates. -/
theorem future (l : Link) : ‖(dst l - src l).2‖ ≤ (dst l - src l).1 := by
  let idFrame : Frame X := ⟨LinearMap.id,fun _ => LinearMap.id,fun _ => continuous_const,
    rfl,rfl,fun _ => ⟨Function.bijective_id,fun _ => rfl⟩⟩
  have past : 0 ≤ (dst l - src l).1 := a20 idFrame l
  by_contra! h
  obtain ⟨L,ht,hx⟩ := simultaneous (dst l - src l) (by unfold interval; nlinarith)
  obtain ⟨c,_,hc⟩ := a21
  have e : ‖(L.val (dst l - src l)).2‖ ≤ c * |(L.val (dst l - src l)).1| := hc L l
  rw [ht,abs_zero,mul_zero] at e
  exact hx.not_ge e

open PulseStatistics LocalPairs LabInterference InteractingStatistics ModelOperations ObserverSpectrum
  TensorProduct

variable {ι F H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup W] [Module ℝ W] {O : Operations W} {n : ℕ}
  (loc : F → Set (Event X)) (φ : Field ι F H n) (K : Controls φ) (D : Port O)

def apart := ∀ f g, φ.sep f g → ∀ x ∈ loc f, ∀ y ∈ loc g, (y-x).1 < ‖(y-x).2‖

/-- Meaning of a controllable influence. The same input, local controls
and readout are compared before and after one intervention. This rule
makes no reference to separation, time order or propagation speed. -/
def registers :=
  ∀ f a g b, ∀ U ∈ K.ops f a, ∀ V ∈ K.ops g b,
    ∀ x : H ⊗[ℂ] H, x ≠ 0 → ∀ c : ℂ, c = 1 ∨ c = Complex.I →
    ∀ u ∈ O.states, ∀ w ∈ O.states,
      D.C u = output x (c • V x) →
      D.C w = output (U x) (c • V (U x)) → D.yes w ≠ D.yes u →
        ∃ l, src l ∈ loc f ∪ loc a ∧ dst l ∈ loc g ∪ loc b

include a20 a21 in
theorem undisturbed (geometry : apart loc φ) (access : registers src dst loc φ K D) :
    no_disturbance φ K D := by
  intro f a g b fg ab fb ag U hu V hv x hx c hc u h₀ w h₁ e₀ e₁
  by_contra change
  obtain ⟨l,left,right⟩ := access f a g b U hu V hv x hx c hc u h₀ w h₁ e₀ e₁ change
  apply (future src dst a20 a21 l).not_gt
  rcases left with h|h <;> rcases right with k|k
  · exact geometry _ _ fg _ h _ k
  · exact geometry _ _ fb _ h _ k
  · exact geometry _ _ ag _ h _ k
  · exact geometry _ _ ab _ h _ k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℂ F]
    (M : Multiplet ι F H E n)

include a20 a21 in
theorem general_spin_statistics (P : Controls (field M)) (T : Translations (field M))
    (geometry : apart loc (field M)) (access : registers src dst loc (field M) P D)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i))
    (i j : ι) (f g : F) (sep : M.sep f g) :
    (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
    (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f)) :=
  PulseStatistics.general_spin_statistics D M P T
    (undisturbed src dst a20 a21 loc _ P D geometry access) ha hu hd active i j f g sep

end
end FromAxioms.CausalPulses
