import math.AdSGlobalTime

/-!
# A normalized section of the positive embedding half-space
-/
namespace Theory.PoincareAdS
noncomputable section
open Set Real Filter
open scoped Topology

abbrev Boundary (n : ℕ) := ℝ × Along n
variable {L z : ℝ} {n : ℕ}

def eta (q : Boundary n) := -q.1^2 + squares q.2

def plus (x : Ambient n) := x.1.re + x.2.1
def minus (x : Ambient n) := x.1.re - x.2.1
def parallel (x : Ambient n) : Boundary n := (x.1.im,x.2.2)

theorem quad_light (x : Ambient n) :
    quad x = -plus x * minus x + eta (parallel x) := by
  simp only [quad, spaceSq, plus, minus, eta, parallel, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem plus_smul (r : ℝ) (x : Ambient n) : plus (r • x) = r * plus x := by
  simp [plus, mul_add]

theorem parallel_smul (r : ℝ) (x : Ambient n) : parallel (r • x) = r • parallel x := by
  simp [parallel]

theorem squares_smul (r : ℝ) (x : Along n) : squares (r • x) = r^2 * squares x := by
  simp [squares, mul_pow, Finset.mul_sum]

theorem eta_smul (r : ℝ) (x : Boundary n) : eta (r • x) = r^2 * eta x := by
  simp only [eta, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, squares_smul]
  ring

theorem quad_smul (r : ℝ) (x : Ambient n) : quad (r • x) = r^2 * quad x := by
  have e : minus (r • x) = r * minus x := by simp [minus,mul_sub]
  rw [quad_light, plus_smul, e, parallel_smul, eta_smul, quad_light]
  ring

theorem light_ext {x y : Ambient n} (hp : plus x = plus y)
    (hm : minus x = minus y) (hq : parallel x = parallel y) : x = y := by
  have hv := congrArg Prod.fst hq
  have hx := congrArg Prod.snd hq
  simp only [parallel,plus,minus] at *
  exact Prod.ext (Complex.ext (by linarith) hv) (Prod.ext (by linarith) hx)

theorem positive_ext {x y : Ambient n} (h : 0 < plus x) (hp : plus x = plus y)
    (hq : parallel x = parallel y) (he : quad x = quad y) : x = y := by
  rw [quad_light,quad_light,← hp,← hq] at he
  exact light_ext hp (mul_left_cancel₀ (neg_ne_zero.mpr h.ne') (add_right_cancel he)) hq

/-- Use plus = L as the section of the rays. The same expression
is regular on the conformal boundary z = 0. -/
def sectionPoint (L z : ℝ) (q : Boundary n) : Ambient n :=
  let v := (z^2+eta q)/L
  (⟨(L+v)/2,q.1⟩,(L-v)/2,q.2)

@[simp] theorem plus_section (L z : ℝ) (q : Boundary n) :
    plus (sectionPoint L z q) = L := by simp [plus,sectionPoint]; ring

@[simp] theorem minus_section (L z : ℝ) (q : Boundary n) :
    minus (sectionPoint L z q) = (z^2+eta q)/L := by simp [minus,sectionPoint]; ring

@[simp] theorem parallel_section (L z : ℝ) (q : Boundary n) :
    parallel (sectionPoint L z q) = q := rfl

theorem quad_section (h : 0 < L) (z : ℝ) (q : Boundary n) :
    quad (sectionPoint L z q) = -z^2 := by
  rw [quad_light, plus_section, minus_section, parallel_section]
  field_simp
  ring

def embed (L z : ℝ) (q : Boundary n) := (L/z) • sectionPoint L z q

def patch (n : ℕ) (L : ℝ) : Set (Ambient n) := {x | x ∈ hyperboloid n L ∧ 0 < plus x}
def depth (L : ℝ) (x : Ambient n) := L^2 / plus x
def chart (L : ℝ) (x : Ambient n) := (L / plus x) • parallel x

theorem plus_embed (L z : ℝ) (q : Boundary n) : plus (embed L z q) = L^2/z := by
  rw [embed, plus_smul, plus_section]
  ring

theorem in_patch (h : 0 < L) (hz : 0 < z) (q : Boundary n) : embed L z q ∈ patch n L := by
  refine ⟨?_,by rw [plus_embed]; positivity⟩
  change quad (embed L z q) = -L^2
  rw [embed,quad_smul,quad_section h]
  field_simp
theorem depth_embed (h : 0 < L) (hz : 0 < z) (q : Boundary n) :
    depth L (embed L z q) = z := by
  rw [depth, plus_embed]
  field_simp

theorem chart_embed (h : 0 < L) (hz : 0 < z) (q : Boundary n) :
    chart L (embed L z q) = q := by
  rw [chart, plus_embed, embed, parallel_smul, parallel_section, smul_smul,
    show L/(L^2/z)*(L/z) = 1 by field_simp, one_smul]

theorem depth_pos (h : 0 < L) {x : Ambient n} (hx : x ∈ patch n L) :
    0 < depth L x := div_pos (sq_pos_of_pos h) hx.2

theorem reconstruct (h : 0 < L) {x : Ambient n} (hx : x ∈ patch n L) :
    embed L (depth L x) (chart L x) = x := by
  have hp := hx.2
  have he := in_patch h (depth_pos h hx) (chart L x)
  refine positive_ext he.2 ?_ ?_ (he.1.trans hx.1.symm)
  · rw [plus_embed,depth]
    field_simp
  · rw [embed, parallel_smul, parallel_section, chart, depth, smul_smul,
      show L/(L^2/plus x)*(L/plus x) = 1 by field_simp, one_smul]

@[fun_prop] theorem continuous_plus : Continuous (plus (n := n)) := by unfold plus; fun_prop
@[fun_prop] theorem continuous_parallel : Continuous (parallel (n := n)) := by unfold parallel; fun_prop
@[fun_prop] theorem continuous_eta : Continuous (eta (n := n)) := by unfold eta; fun_prop

theorem section_continuous (L : ℝ) :
    Continuous (fun p : ℝ × Boundary n => sectionPoint L p.1 p.2) := by
  unfold sectionPoint
  have hc : Continuous (fun p : ℝ × Boundary n => (p.1^2+eta p.2)/L) :=
    (by fun_prop : Continuous (fun p : ℝ × Boundary n => p.1^2+eta p.2)).div_const _
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

def patchChart (n : ℕ) (h : 0 < L) : Ioi (0:ℝ) × Boundary n ≃ₜ patch n L where
  toFun p := ⟨embed L p.1.val p.2, in_patch h p.1.2 _⟩
  invFun x := (⟨depth L x.val,depth_pos h x.2⟩, chart L x.val)
  left_inv p := Prod.ext (Subtype.ext (depth_embed h p.1.2 p.2)) (chart_embed h p.1.2 p.2)
  right_inv x := Subtype.ext (reconstruct h x.2)
  continuous_toFun := by
    have hn (p : Ioi (0:ℝ) × Boundary n) : p.1.val ≠ 0 := ne_of_gt p.1.2
    have c : Continuous (fun p : Ioi (0:ℝ) × Boundary n => sectionPoint L p.1.val p.2) :=
      (section_continuous L).comp (continuous_fst.subtype_val.prodMk continuous_snd)
    unfold embed
    exact Continuous.subtype_mk ((continuous_const.div continuous_fst.subtype_val hn).smul c) _
  continuous_invFun := by
    have hn (x : patch n L) : plus x.val ≠ 0 := x.2.2.ne'
    unfold depth chart
    fun_prop (disch := exact hn _)


end
end Theory.PoincareAdS
