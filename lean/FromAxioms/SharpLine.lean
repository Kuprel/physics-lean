import FromAxioms.SharpAnalytic

/-!
# Two uniqueness sets of the ordered tube

The positive ordered Euclidean times and any one horizontal section
both determine a function holomorphic on complex lines. The proof
uses just one affine line for each point of the tube.
-/
namespace FromAxioms.SharpLine
open Filter Topology Complex Set
open SharpAnalytic (tube)
open TimeGaps (Points gaps previous positions speed)
open SectionDecay (Times)
open FiniteTube (axis)
noncomputable section
variable {k : ℕ}

def Along (W : Points k → ℂ) :=
  ∀ Z : ℂ → Points k, Differentiable ℂ Z → ∀ w, Z w ∈ tube k → DifferentiableAt ℂ (W ∘ Z) w

theorem const (c : ℂ) : Along (k := k) (fun _ => c) := fun _ _ _ _ => differentiableAt_const _

theorem same_im {x y : Points k} (p : x ∈ tube k) (e : ∀ i, (x i).im = (y i).im) :
    y ∈ tube k := by
  intro i
  have h : (gaps 0 x i).im = (gaps 0 y i).im := by
    unfold gaps previous
    split_ifs <;> simp only [sub_im,e]
  exact h.symm.trans_lt (show (gaps 0 x i).im < 0 from p i)

theorem convex : Convex ℝ (tube k) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb _ i
  have e : gaps 0 (a • x + b • y) i = a • gaps 0 x i + b • gaps 0 y i := by
    unfold gaps previous
    split_ifs <;> simp only [Pi.add_apply,Pi.smul_apply,smul_sub,smul_zero] <;> abel
  change (gaps 0 (a • x + b • y) i).im < 0
  rw [e,add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul]
  exact add_neg (mul_neg_of_pos_of_neg ha (hx i)) (mul_neg_of_pos_of_neg hb (hy i))

def line (x v : Points k) (w : ℂ) := x + w • v

theorem diff (x v : Points k) : Differentiable ℂ (line x v) := by unfold line; fun_prop

theorem domain (x v : Points k) : Convex ℝ (line x v ⁻¹' tube k) := by
  intro s hs t ht a b ha hb e
  have j : line x v (a • s + b • t) = a • line x v s + b • line x v t := by
    simp only [line,add_smul,smul_add,smul_assoc]
    rw [add_add_add_comm,← add_smul,e,one_smul]
  change line x v (a • s + b • t) ∈ tube k
  rw [j]
  exact convex (show line x v s ∈ tube k from hs) (show line x v t ∈ tube k from ht) ha hb e

variable {W V : Points k → ℂ}

theorem identity (a : Along W) (b : Along V) {x : Points k} (p : x ∈ tube k) (v : Points k)
    (h : ∀ u : ℝ, line x v u ∈ tube k → W (line x v u) = V (line x v u)) :
    ∀ w, line x v w ∈ tube k → W (line x v w) = V (line x v w) := by
  let U := line x v ⁻¹' tube k
  have o : IsOpen U := SharpAnalytic.opened.preimage (diff x v).continuous
  have u : (0 : ℂ) ∈ U := by simpa [U,line] using p
  have an : AnalyticOnNhd ℂ (W ∘ line x v) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (a _ (diff x v) w hw).differentiableWithinAt) o
  have bn : AnalyticOnNhd ℂ (V ∘ line x v) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (b _ (diff x v) w hw).differentiableWithinAt) o
  suffices EqOn (W ∘ line x v) (V ∘ line x v) U from fun _ hw => this hw
  refine an.eqOn_of_preconnected_of_mem_closure bn (domain x v).isPreconnected u ?_
  have t : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,t.eventually (o.eventually_mem u)] with r hr e
  exact ⟨h r e,ofReal_ne_zero.mpr (ne_of_gt (show 0 < r from hr))⟩

theorem vertical (a : Along W) (b : Along V)
    (h : ∀ s : Times k, axis s ∈ tube k → W (axis s) = V (axis s)) : EqOn W V (tube k) := by
  intro z hz
  let x := axis (fun i => -(z i).im)
  let v : Points k := fun i => (z i).re * I
  have p : x ∈ tube k := same_im hz fun i => by simp [x,axis]
  have t (u : ℝ) :
      line x v u = axis (fun i => -(z i).im - u*(z i).re) := by
    funext i
    simp only [line,x,v,axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ofReal_neg,
      ofReal_sub,ofReal_mul]
    ring
  have e : line x v (-I) = z := by
    funext i
    apply Complex.ext <;> simp [line,x,v,axis]
  have q (u : ℝ) (hu : line x v u ∈ tube k) : W (line x v u) = V (line x v u) := by
    rw [t] at hu ⊢
    exact h _ hu
  simpa only [e] using identity a b p v q (-I) (by rwa [e])

theorem horizontal (a : Along W) (b : Along V) {y : ℝ} (p : 0 < y)
    (h : ∀ s : Times k, W (positions s y) = V (positions s y)) : EqOn W V (tube k) := by
  intro z hz
  let x := positions (fun i => (z i).re) y
  let v : Times k := fun i => (z i).im + speed i * y
  let d : Points k := fun i => v i
  have j : x ∈ tube k := TimeGaps.below _ p
  have t (u : ℝ) :
      line x d u = positions (fun i => (z i).re + u*v i) y := by
    funext i
    simp only [line,x,d,positions,TimeGaps.line,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,ofReal_add,ofReal_mul]
    ring
  have e : line x d I = z := by
    funext i
    apply Complex.ext <;> simp [line,x,d,v,positions,TimeGaps.line]
  have q (u : ℝ) (_ : line x d u ∈ tube k) : W (line x d u) = V (line x d u) := by
    rw [t]
    exact h _
  simpa only [e] using identity a b j d q I (by rwa [e])

end
end FromAxioms.SharpLine
