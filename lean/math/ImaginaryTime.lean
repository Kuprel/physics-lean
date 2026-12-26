import math.StripTransforms
import math.Stone

/-!
# The analytic generator of a unitary group

Use matrix elements to specify U(−i). Three lines and Riesz yield a
vector at the midpoint. Reflection across the midpoint shows that
⟪x,U(−i)x⟫ is the squared norm of this vector.
-/

namespace Theory.ImaginaryTime
noncomputable section
open ModularStrip Complex Stone
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Flow E)

def Imaginary (x w : E) : Prop :=
  ∀ a : E, Boundary (fun t => ⟪a,U.U t x⟫_ℂ) (fun t => ⟪a,U.U t w⟫_ℂ)

variable {U} {x w y u : E}

theorem Imaginary.sub (h : Imaginary U x w) (k : Imaginary U y u) : Imaginary U (x-y) (w-u) := by
  intro a
  obtain ⟨F,f,l,r⟩ := h a
  obtain ⟨G,g,l',r'⟩ := k a
  exact ⟨F-G,f.sub g,by simp [l,l',inner_sub_right],by simp [r,r',inner_sub_right]⟩

variable [CompleteSpace E]

theorem midpoint (F : E → ℂ → ℂ) (r : ∀ a, Regular (F a))
    (l : ∀ a t, F a (edge t) = ⟪a,U.U t x⟫_ℂ)
    (h : ∀ a t, F a (1 + edge t) = ⟪a,U.U t w⟫_ℂ) :
    ∃ b : E, ∀ a t, F a (1/2 + edge t) = ⟪a,U.U t b⟫_ℂ := by
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (F a (1/2))
      map_add' := by
        intro a b
        have e := (r (a+b)).unique (StripTransforms.add (r a) (r b))
          (fun t => by simp [l,inner_add_left]) StripTransforms.mid
        rw [e,Pi.add_apply,map_add]
      map_smul' := by
        intro c a
        have e := (r (c • a)).unique (StripTransforms.mul (r a) (conj c))
          (fun t => by simp [l,mul_comm,inner_smul_left]) StripTransforms.mid
        simp only [e, map_mul, starRingEnd_self_apply, RingHom.id_apply, smul_eq_mul] }
  have bd (a : E) : ‖L a‖ ≤ (‖x‖ + ‖w‖) * ‖a‖ := by
    change ‖conj (F a (1/2))‖ ≤ _
    rw [norm_conj]
    apply le_of_forall_pos_le_add
    intro ε hε
    refine (r a).estimate (by positivity) ?_ ?_ _ StripTransforms.mid
    · intro t
      rw [l]
      apply (norm_inner_le_norm _ _).trans
      rw [LinearIsometryEquiv.norm_map]
      nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg a)]
    intro t
    rw [h]
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg a)]
  obtain ⟨b,hb⟩ := (InnerProductSpace.toDual ℂ E).surjective (L.mkContinuous _ bd)
  have e (a : E) : F a (1/2) = ⟪a,b⟫_ℂ := by
    have ha := DFunLike.congr_fun hb a
    rw [InnerProductSpace.toDual_apply_apply] at ha
    change ⟪b,a⟫_ℂ = conj (F a (1/2)) at ha
    rw [← inner_conj_symm a b, ha, starRingEnd_self_apply]
  refine ⟨b,fun a t => ?_⟩
  have eq := (StripTransforms.shift (r a) t).unique (r (U.U (-t) a)) (fun s => by
    rw [show edge s + edge t = edge (t+s) by simp [edge,add_mul,add_comm],l,l,U.add,move])
    StripTransforms.mid
  exact eq.trans ((e _).trans (move U a b t).symm)

theorem norm_identity (H : Imaginary U x w) : ∃ b : E, ⟪x,w⟫_ℂ = ⟪b,b⟫_ℂ := by
  choose F r l h using H
  obtain ⟨b,hb⟩ := midpoint F r l h
  have e := (StripTransforms.upper (r x)).unique
    (StripTransforms.reflect (StripTransforms.lower (r b))) (fun t => by
      rw [show edge t / 2 = edge (t/2) by simp [edge]; ring,
        show conj (edge t) / 2 = edge (-(t/2)) by simp [edge]; ring, hb, l,
        inner_conj_symm, move]) (right_mem 0)
  have hx : F x 1 = ⟪x,w⟫_ℂ := by simpa [edge,U.zero] using h x 0
  have hm : F b (1/2) = ⟪b,b⟫_ℂ := by simpa [edge,U.zero] using hb b 0
  refine ⟨b,?_⟩
  norm_num [edge,show (1/2 : ℂ)+1/2=1 by ring,hx,hm,inner_conj_symm] at e
  simpa using e

theorem positive (H : Imaginary U x w) : 0 ≤ (⟪x,w⟫_ℂ).re := by
  obtain ⟨b,hb⟩ := norm_identity H
  rw [hb]
  exact inner_self_nonneg (𝕜 := ℂ) (x := b)

end
end Theory.ImaginaryTime
