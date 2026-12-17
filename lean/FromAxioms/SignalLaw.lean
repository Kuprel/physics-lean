import FromAxioms.SchwingerPatch

/-!
# Identities at a real boundary

Analytic functions with a locally controlled square root error form
an algebra. A vanishing boundary forces a fourth power to admit the
zero extension across the edge.
-/
namespace FromAxioms.SignalLaw
open Filter Topology Set Complex
noncomputable section

def point (x y : ℝ) : ℂ := (x:ℂ) - y * I

structure Law (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop where
  analytic : DifferentiableOn ℂ F HeatBoundary.lower
  continuous : Continuous f
  error : ∃ ε > (0:ℝ), ∃ C : ℝ → ℝ, Continuous C ∧ ∀ x, 0 ≤ C x ∧
    ∀ y, 0 < y → y ≤ ε → ‖F (point x y) - f x‖ ≤ C x * Real.sqrt y

namespace Law
variable {F G : ℂ → ℂ} {f g : ℝ → ℂ}

theorem sub (a : Law F f) (b : Law G g) :
    Law (fun z => F z-G z) (fun x => f x-g x) := by
  refine ⟨a.analytic.sub b.analytic,a.continuous.sub b.continuous,?_⟩
  obtain ⟨ε,hε,C,c,e⟩ := a.error
  obtain ⟨δ,hδ,D,d,m⟩ := b.error
  refine ⟨min ε δ,lt_min hε hδ,(fun x => C x+D x),c.add d,fun x => ⟨add_nonneg (e x).1 (m x).1,
    fun y hy p => ?_⟩⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((e x).2 y hy (le_min_iff.mp p).1)
    ((m x).2 y hy (le_min_iff.mp p).2))

theorem mul (a : Law F f) (b : Law G g) :
    Law (fun z => F z * G z) (fun x => f x * g x) := by
  refine ⟨a.analytic.mul b.analytic,a.continuous.mul b.continuous,?_⟩
  obtain ⟨ε,hε,C,c,e⟩ := a.error
  obtain ⟨δ,hδ,D,d,m⟩ := b.error
  refine ⟨min (min ε δ) 1,lt_min (lt_min hε hδ) one_pos,
    (fun x => C x*(‖g x‖+D x)+‖f x‖*D x),
    (c.mul (b.continuous.norm.add d)).add (a.continuous.norm.mul d),fun x =>
    ⟨add_nonneg (mul_nonneg (e x).1 (add_nonneg (norm_nonneg _) (m x).1))
      (mul_nonneg (norm_nonneg _) (m x).1),fun y hy p => ?_⟩⟩
  obtain ⟨⟨u,v⟩,w⟩ := show (y ≤ ε ∧ y ≤ δ) ∧ y ≤ 1 by simpa only [le_min_iff] using p
  have l : ‖G (point x y)‖ ≤ ‖g x‖ + D x := by
    have s : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt w
    have t := ((m x).2 y hy v).trans (mul_le_of_le_one_right (m x).1 s)
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans t)
  rw [show F (point x y)*G (point x y) - f x*g x =
    (F (point x y)-f x)*G (point x y) + f x*(G (point x y)-g x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  apply le_trans (add_le_add (mul_le_mul ((e x).2 y hy u) l (norm_nonneg _)
    (mul_nonneg (e x).1 (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left ((m x).2 y hy v) (norm_nonneg _)))
  exact le_of_eq (by ring)

theorem scale (a : Law F f) {d : ℝ} (hd : 0 < d) :
    Law (fun z => F (d*z)) (fun x => f (d*x)) := by
  have h : MapsTo (fun z : ℂ => d*z) HeatBoundary.lower HeatBoundary.lower := by
    intro z p
    change ((d:ℂ)*z).im < 0
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using
      mul_neg_of_pos_of_neg hd (show z.im < 0 from p)
  refine ⟨a.analytic.comp (by fun_prop) h,a.continuous.comp (by fun_prop),?_⟩
  obtain ⟨ε,hε,C,c,e⟩ := a.error
  refine ⟨ε/d,div_pos hε hd,fun x => C (d*x)*Real.sqrt d,by fun_prop,
    fun x => ⟨mul_nonneg (e _).1 (Real.sqrt_nonneg _),fun y hy p => ?_⟩⟩
  rw [show (d:ℂ)*point x y = point (d*x) (d*y) by simp only [point,ofReal_mul]; ring,
    mul_assoc,← Real.sqrt_mul hd.le]
  exact (e _).2 _ (mul_pos hd hy) ((le_div_iff₀' hd).mp p)

theorem zero (a : Law F f) (h : ∀ x, f x = 0) : EqOn F (fun _ => 0) HeatBoundary.lower := by
  obtain ⟨ε,hε,C,c,e⟩ := a.error
  have q : EqOn (fun z => F z ^ 4) (fun _ => 0) HeatBoundary.lower := by
    refine SchwingerPatch.vanishes (a.analytic.pow 4) (C := fun x => C x ^ 4)
      (c.pow 4) hε (fun z p b => ?_)
    have u := (e z.re).2 (-z.im) (neg_pos.mpr b)
      ((neg_le_abs _).trans ((abs_im_le_norm z).trans p.le))
    have l : point z.re (-z.im) = z := by rw [point,ofReal_neg,neg_mul,sub_neg_eq_add,re_add_im]
    rw [l,h,sub_zero] at u
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) u 4).trans_eq ?_
    rw [mul_pow,show (4:ℕ) = 2*2 from rfl,pow_mul (Real.sqrt _),Real.sq_sqrt (neg_pos.mpr b).le,neg_sq]
  intro z p
  exact eq_zero_of_pow_eq_zero (q p)

end Law
end
end FromAxioms.SignalLaw
