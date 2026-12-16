import FromAxioms.NullTube

/-!
# Uniform timelike perturbations

An ordinary smooth two-parameter variation has coordinates u,z along
the central ray. Write F,G,H for the tt,tz,zz coefficients pulled back
to the variation. Put z = u² Z(t). The squared speed of this curve is

    F(u,z,t) + 2 u² Z'(t) G(u,z,t) + u⁴ Z'(t)² H(u,z,t).

Two scalar mean value arguments and compactness suffice. No Taylor
remainder estimate or rescaled speed at u = 0 is assumed.
-/
namespace FromAxioms.NullVariation
open Set Filter Topology HorizonCuts
noncomputable section

theorem decreasing {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hd : ∀ t ∈ Icc 0 x, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioo 0 x, g t < 0) : f x < f 0 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have e := hn _ ht
  rw [he,sub_zero,div_lt_iff₀ hx,zero_mul] at e
  exact sub_neg.mp e

theorem quadratic {f g h : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hf : f 0 = 0) (hg : g 0 = 0)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t)
    (hn : ∀ a ∈ Icc (0:ℝ) 1, h (x*a)/2 + d < 0) : f x + x^2*d < 0 := by
  let w := fun t => f t + t^2*d
  let v := fun t => g t + 2*t*d
  have dw (t) : HasDerivAt w (v t) t := by
    simpa [w,v] using! (df t).add (((hasDerivAt_id' t).pow 2).mul_const d)
  have dv (t) : HasDerivAt v (h t + 2*d) t := by
    simpa [v] using! (dg t).add (((hasDerivAt_id' t).const_mul 2).mul_const d)
  have neg (t : ℝ) (ht : t ∈ Ioo 0 x) : v t < 0 := by
    have e : v t < v 0 := by
      refine decreasing ht.1 (fun s _ => dv s) ?_
      intro s hs
      have ha := hn (s/x) ⟨(div_pos hs.1 hx).le,(div_le_one hx).mpr (hs.2.trans ht.2).le⟩
      rw [mul_div_cancel₀ _ hx.ne'] at ha
      linarith
    simpa [v,hg] using e
  simpa [w,hf] using decreasing hx (fun s _ => dw s) neg

/-- Smooth scalar coefficients can be extended away from the compact
central segment by a cutoff. Only small perturbations represent curves. -/
structure Coefficients (T : Type*) [TopologicalSpace T] where
  F : ℝ → ℝ → T → ℝ
  G : ℝ → ℝ → T → ℝ
  H : ℝ → ℝ → T → ℝ
  Fu : ℝ → T → ℝ
  Fuu : ℝ → T → ℝ
  Fz : ℝ → ℝ → T → ℝ
  du : ∀ u t, HasDerivAt (fun x => F x 0 t) (Fu u t) u
  duu : ∀ u t, HasDerivAt (fun x => Fu x t) (Fuu u t) u
  dz : ∀ u z t, HasDerivAt (fun y => F u y t) (Fz u z t) z
  cuu : Continuous fun p : ℝ × T => Fuu p.1 p.2
  cz : Continuous fun p : ℝ × ℝ × T => Fz p.1 p.2.1 p.2.2
  cg : Continuous fun p : ℝ × ℝ × T => G p.1 p.2.1 p.2.2
  ch : Continuous fun p : ℝ × ℝ × T => H p.1 p.2.1 p.2.2

namespace Coefficients
variable {T : Type*} [TopologicalSpace T] (C : Coefficients T)

def drift (u z v : ℝ) (t : T) :=
  2*v*C.G u (u^2*z) t + u^2*v^2*C.H u (u^2*z) t

def speed (u z v : ℝ) (t : T) :=
  C.F u (u^2*z) t + u^2*C.drift u z v t

theorem shift (u z : ℝ) (t : T) :
    ∃ b : Icc (0:ℝ) 1, C.F u (u^2*z) t =
      C.F u 0 t + u^2*(z*C.Fz u (b.val*(u^2*z)) t) := by
  have hd (x : ℝ) : HasDerivAt (fun y => C.F u (y*(u^2*z)) t)
      ((u^2*z)*C.Fz u (x*(u^2*z)) t) x := by
    rw [mul_comm (u^2*z)]
    simpa [Function.comp_def] using! (C.dz u (x*(u^2*z)) t).comp x
      ((hasDerivAt_id' x).mul_const (u^2*z))
  obtain ⟨b,hb,e⟩ := exists_hasDerivAt_eq_slope _ _ (show (0:ℝ) < 1 by norm_num)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  refine ⟨⟨b,Ioo_subset_Icc_self hb⟩,?_⟩
  simp only [sub_zero,one_mul,zero_mul,div_one] at e
  linarith

abbrev Parameters (T : Type*) := T × Icc (0:ℝ) 1 × Icc (0:ℝ) 1

set_option maxHeartbeats 700000 in
theorem perturb [CompactSpace T] {Z U : T → ℝ} (hz : Continuous Z) (hu : Continuous U)
    (h0 : ∀ t, C.F 0 0 t = 0) (h1 : ∀ t, C.Fu 0 t = 0)
    (h2 : ∀ t, C.Fuu 0 t/2 + Z t*C.Fz 0 0 t + 2*U t*C.G 0 0 t < 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ t, C.speed u (Z t) (U t) t < 0 := by
  let w := fun p : ℝ × Parameters T =>
    C.Fuu (p.1*p.2.2.1.val) p.2.1/2 +
    Z p.2.1*C.Fz p.1 (p.2.2.2.val*(p.1^2*Z p.2.1)) p.2.1 +
    C.drift p.1 (Z p.2.1) (U p.2.1) p.2.1
  have cw : Continuous w := by
    have ca := C.cuu.comp (show Continuous (fun p : ℝ × Parameters T =>
      (p.1*p.2.2.1.val,p.2.1)) by fun_prop)
    have cb := C.cz.comp (show Continuous (fun p : ℝ × Parameters T =>
      (p.1,p.2.2.2.val*(p.1^2*Z p.2.1),p.2.1)) by fun_prop)
    have c : Continuous (fun p : ℝ × Parameters T => (p.1,p.1^2*Z p.2.1,p.2.1)) := by fun_prop
    have cg := C.cg.comp c
    have ch := C.ch.comp c
    exact ((ca.div_const 2).add ((hz.comp continuous_snd.fst).mul cb)).add
      (((continuous_const.mul (hu.comp continuous_snd.fst)).mul cg).add
        (((continuous_fst.pow 2).mul ((hu.comp continuous_snd.fst).pow 2)).mul ch))
  have hw (p) : w (0,p) < 0 := by simpa [w,drift] using h2 p.1
  filter_upwards [uniform_negative cw hw,self_mem_nhdsWithin] with u h hu' t
  obtain ⟨b,e⟩ := C.shift u (Z t) t
  unfold speed
  rw [e,add_assoc,← mul_add]
  refine quadratic (show 0 < u from hu') (h0 t) (h1 t) (fun x => C.du x t)
    (fun x => C.duu x t) ?_
  intro a ha
  rw [← add_assoc]
  exact h (t,⟨a,ha⟩,b)
end Coefficients
end
end FromAxioms.NullVariation
