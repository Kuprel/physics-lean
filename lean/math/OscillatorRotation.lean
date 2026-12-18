import math.HermiteShift

/-!
# Rotation of position and momentum on their joint domain
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

variable {s a m w : ℝ} {f q p : H}

def plus (a s : ℝ) (q p : H) := (a:ℂ) • q + (I/(s:ℂ)) • p
def minus (a s : ℝ) (q p : H) := (a:ℂ) • q - (I/(s:ℂ)) • p

theorem deriv_test (hs : 0 < s) :
    (f,p) ∈ (P s (1:ℝ)).graph ↔
      ∀ φ : S, ⟪j (D φ),f⟫_ℂ = -(I/(s:ℂ)) * ⟪j φ,p⟫_ℂ := by
  have hsi := ofReal_ne_zero.mpr hs.ne'
  have he : (-I * (s:ℂ)) * (I/s) = 1 := by
    field_simp
    simp
  have hd := derivative_graph hs.ne' (1:ℝ) f ((I/(s:ℂ)) • p)
  rw [smul_smul,he,one_smul] at hd
  rw [hd,WeakDerivative]
  apply forall_congr'
  intro φ
  rw [inner_smul_right,← neg_mul]
  rfl

theorem weak_pair (ha : 0 < a) (hs : 0 < s) :
    (f,q) ∈ (Q (1:ℝ)).graph ∧ (f,p) ∈ (P s (1:ℝ)).graph ↔
      (∀ φ : S, ⟪j (raise a φ),f⟫_ℂ = ⟪j φ,plus a s q p⟫_ℂ) ∧
      (∀ φ : S, ⟪j (lower a φ),f⟫_ℂ = ⟪j φ,minus a s q p⟫_ℂ) := by
  rw [position_weak,deriv_test hs]
  change ((∀ φ : S, ⟪j (X φ),f⟫_ℂ = ⟪j φ,q⟫_ℂ) ∧ _) ↔ _
  simp only [raise_eq,lower_eq,map_sub,map_add,map_smul,inner_sub_left,inner_add_left,
    inner_smul_left,conj_ofReal,plus,minus,inner_sub_right,inner_add_right,inner_smul_right]
  constructor
  · rintro ⟨hq,hp⟩
    constructor <;> intro φ <;> rw [hq,hp] <;> ring
  rintro ⟨hr,hl⟩
  constructor
  · intro φ
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr ha.ne')
    linear_combination (hr φ + hl φ) / 2
  · intro φ
    linear_combination (hl φ - hr φ) / 2

def orbitQ (m w t : ℝ) (q p : H) :=
  (↑(Real.cos (w*t)):ℂ) • q + (↑(Real.sin (w*t)/(m*w) : ℝ):ℂ) • p

def orbitP (m w t : ℝ) (q p : H) :=
  (↑(Real.cos (w*t)):ℂ) • p - (↑(m*w*Real.sin (w*t) : ℝ):ℂ) • q

theorem rot_eq (w t : ℝ) :
    rot w t = ↑(Real.cos (w*t)) - I * ↑(Real.sin (w*t)) := by
  rw [rot,SchrodingerMath.Multiplier.phase,mul_comm t w,ofReal_neg,exp_mul_I,
    cos_neg,sin_neg,ofReal_cos,ofReal_sin]
  ring


variable (hs : 0 < s) (hm : 0 < m) (hw : 0 < w)

theorem plus_orbit (q p : H) (t : ℝ) (hs : 0 < s) (hm : 0 < m) (hw : 0 < w) :
    plus (m*w/s) s (orbitQ m w t q p) (orbitP m w t q p) =
    rot w t • plus (m*w/s) s q p := by
  have h1 := ofReal_ne_zero.mpr hs.ne'
  have h2 := ofReal_ne_zero.mpr hm.ne'
  have h3 := ofReal_ne_zero.mpr hw.ne'
  rw [rot_eq,orbitQ,orbitP,plus,plus]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring_nf
  all_goals simp

theorem minus_orbit (q p : H) (t : ℝ) (hs : 0 < s) (hm : 0 < m) (hw : 0 < w) :
    minus (m*w/s) s (orbitQ m w t q p) (orbitP m w t q p) =
    rot w (-t) • minus (m*w/s) s q p := by
  have h1 := ofReal_ne_zero.mpr hs.ne'
  have h2 := ofReal_ne_zero.mpr hm.ne'
  have h3 := ofReal_ne_zero.mpr hw.ne'
  rw [rot_eq,mul_neg,Real.cos_neg,Real.sin_neg,orbitQ,orbitP,minus,minus]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring_nf
  all_goals simp

theorem rotation (h : FiniteMoments s f q p) (t : ℝ) :
    let U := (evolution (width_pos hs hm hw) w).U t
    FiniteMoments s (U f) (U (orbitQ m w t q p)) (U (orbitP m w t q p)) := by
  intro U
  let ha := width_pos hs hm hw
  obtain ⟨h1,h2⟩ := (weak_pair ha hs).mp ⟨h.pos,h.mom⟩
  have hr : plus (m*w/s) s (U (orbitQ m w t q p)) (U (orbitP m w t q p)) =
      rot w t • U (plus (m*w/s) s q p) := by
    rw [← map_smul,← plus_orbit q p t hs hm hw,plus,plus,map_add,map_smul,map_smul]
  have hl : minus (m*w/s) s (U (orbitQ m w t q p)) (U (orbitP m w t q p)) =
      rot w (-t) • U (minus (m*w/s) s q p) := by
    rw [← map_smul,← minus_orbit q p t hs hm hw,minus,minus,map_sub,map_smul,map_smul]
  have e := (weak_pair ha hs (f := U f) (q := U (orbitQ m w t q p))
    (p := U (orbitP m w t q p))).mpr (by
      rw [hr,hl]
      exact ⟨rotate_up ha w t h1,rotate_down ha w t h2⟩)
  exact ⟨(U.norm_map _).trans h.norm,e.1,e.2⟩


end
end Theory.Oscillator
