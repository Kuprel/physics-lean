import FromAxioms.ProjectivePoincare
import FromAxioms.StrongUnitary

/-!
# The Poincaré lifting theorem for strongly continuous projective unitaries

The projective group is the quotient of the strong unitary group by
scalar phases. First lift to the explicit spin cover. The two sheets
differ by a single sign independent of the group element and the state.
For a universal covering group, lift its projection through the spin
cover with the identity as base point and compose. The last argument
works for every simply connected locally path-connected source group.
-/
namespace FromAxioms.SpinorFrames

open Matrix SpinFrame SpinPoincare StrongUnitary
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A projective action need not be given by a continuous choice of
operators. Continuity into the quotient is sufficient. -/
theorem spin_lift (ρ : Ordinary →* PU E) (h : Continuous ρ) :
    ∃! f : Lifted →* Unitaries E,
      (∀ x, Continuous fun g => operator (f g) x) ∧
      ∀ g, (quotient E).π (f g) = ρ (projection g) := by
  simpa only [StrongUnitary.continuous_iff] using
    ProjectivePoincare.lift (quotient E) ρ h

theorem sheet (g : Lifted) : other g = g * other 1 := by
  apply Motion.ext
  · change g.shift = g.shift + spinFrames g.linear *ᵥ 0
    rw [Matrix.mulVec_zero,add_zero]
  · change -g.linear = g.linear * (-1)
    rw [mul_neg, mul_one]

theorem full_turn : other 1 * other 1 = 1 := by
  rw [← sheet]
  exact Motion.ext rfl (neg_neg (1 : Spinor))

theorem projects_to_identity : projection (other 1) = 1 :=
  Motion.ext rfl ((project_neg 1).trans (map_one project))

/-- Even before using continuity, an honest lifted action of one
projective representation has a single full-turn sign. -/
theorem sign (ρ : Ordinary →* PU E) (f : Lifted →* Unitaries E)
    (hf : ∀ g, (quotient E).π (f g) = ρ (projection g)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ∀ g x, operator (f (other g)) x = s • operator (f g) x := by
  have h := hf (other 1)
  rw [projects_to_identity, map_one] at h
  have hp : f (other 1) ∈ phases E := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨s,_,hs⟩ := hp
  cases subsingleton_or_nontrivial E with
  | inl h => exact ⟨1, Or.inl rfl, fun _ _ => h.elim _ _⟩
  | inr h =>
    obtain ⟨x,hx⟩ := exists_ne (0 : E)
    have he : s^2 = 1 := by
      apply smul_left_injective ℂ hx
      change s^2 • x = (1 : ℂ) • x
      rw [sq, mul_smul, ← hs, ← hs, ← product, ← map_mul, full_turn, map_one,
        identity, one_smul]
    refine ⟨s, sq_eq_one_iff.mp he, ?_⟩
    intro g y
    rw [sheet, map_mul, product, hs, map_smul]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- Factor the projection of any universal cover through the spin cover.
Uniqueness of a pointed lift forces the multiplication law. -/
theorem factor (p : G →* Ordinary) (cp : Continuous p) :
    ∃! q : G →* Lifted, Continuous q ∧ ∀ a, projection (q a) = p a := by
  obtain ⟨q, ⟨hq,hp⟩, _⟩ := covering.existsUnique_continuousMap_lifts
    ⟨p,cp⟩ 1 1 ((map_one projection).trans (map_one p).symm)
  have h (a) : projection (q a) = p a := congrFun hp a
  have mul (a b : G) : q (a*b) = q a * q b := by
    have he : (fun u => q (a*u)) = (fun u => q a * q u) := by
      apply covering.eq_of_comp_eq (q.continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul q.continuous) _ 1
      · change q (a * 1) = q a * q 1
        rw [hq, mul_one, mul_one]
      · funext u
        change projection (q (a*u)) = projection (q a * q u)
        rw [h, map_mul, map_mul, h, h]
    exact congrFun he b
  let Q : G →* Lifted := { toFun := q, map_one' := hq, map_mul' := mul }
  refine ⟨Q, ⟨q.continuous,h⟩, ?_⟩
  rintro r ⟨cr,hr⟩
  have he : (⇑r : G → Lifted) = q :=
    covering.eq_of_comp_eq cr q.continuous (funext fun a => (hr a).trans (h a).symm)
      1 ((map_one r).trans hq.symm)
  exact MonoidHom.ext fun a => congrFun he a

/-- In particular, given the projection p of the universal covering group,
the pulled back action has a strongly continuous unitary representative. -/
theorem universal (ρ : Ordinary →* PU E) (h : Continuous ρ)
    (p : G →* Ordinary) (cp : Continuous p) :
    ∃ f : G →* Unitaries E,
      (∀ x, Continuous fun g => operator (f g) x) ∧
      ∀ g, (quotient E).π (f g) = ρ (p g) := by
  obtain ⟨q,⟨cq,hq⟩,_⟩ := factor p cp
  obtain ⟨f,⟨cf,hf⟩,_⟩ := spin_lift ρ h
  exact ⟨f.comp q, fun x => (cf x).comp cq, fun g => (hf (q g)).trans (congrArg ρ (hq g))⟩

end
end FromAxioms.SpinorFrames
