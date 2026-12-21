import math.QuadraticReadout
import math.QuadraticCyclic

/-!
# Reconstructing the preparation sector from rotations

No identification of one-particle spaces, finite colour parameters,
or prepared vectors is assumed. Two field phases distinguish the
creation part. From the vacuum the latter determines all words.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary SingletMinor
open scoped InnerProductSpace ComplexConjugate

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  {m : Model t x f} {n : Model u x' g} {T : K ≃ₗᵢ[ℂ] E}
  (e : Dictionary m.observe n.observe (f vac) (g vac) T)

include e in
theorem read_creation (p : Prep I) (v : T (f p) = g p) (z : Fin 2 → I) :
    T (create z f p) = create z g p := by
  apply sub_eq_zero.mp
  apply ext_inner_right ℂ
  intro y
  rw [inner_zero_left]
  apply separate (v := T (annihilate t x z f p) - annihilate u x' z g p)
  intro a
  have d := ((T.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    (x := (m.rotation (single z a)).U 0 (f p))).comp_hasDerivAt 0 (m.differentiate z a p)
  change HasDerivAt (fun r => T (m.observe (single z a,r) (f p)))
    (T (-Complex.I • (a • create z f p + conj a • annihilate t x z f p))) 0 at d
  simp only [e.2,v,map_smul,map_add] at d
  have c := d.unique (n.differentiate z a p)
  rw [smul_sub,smul_sub,sub_add_sub_comm,smul_sub,c,sub_self,inner_zero_left]

include e in
theorem read_preparations (p : Prep I) : T (f p) = g p := by
  obtain ⟨k,p⟩ := p
  induction k with
  | zero =>
    have a : p = vac.2 := funext fun i => i.1.elim0
    rw [a]
    exact e.1
  | succ k ih =>
    rw [← build (f := f) p,← build (f := g) p]
    exact read_creation e _ (ih (p ∘ up)) _

include e in
theorem read_words : EqualWords f g := by
  intro p q
  rw [← T.inner_map_map,read_preparations e,read_preparations e]

include e in
theorem read_packets (i j : I) : ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ :=
  packet_gram m.realizes n.realizes (read_words e).low i j

include e in
theorem read_parameter {i : I} (b : x i ≠ 0) : t = u :=
  parameter m.realizes n.realizes (read_words e).low b

end
end Theory.QuadraticWords
