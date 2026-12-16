import FromAxioms.WeakResponse

/-!
# A family for testing the weak-field approximation

These examples use arbitrary trace and shear coefficients and a scalar
form factor. Their construction is independent of the classification
proof. Only the examples start with a specified tensor form.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse

theorem outer_ext {L : Op} (he : ∀ x y, L (outer x y) = 0) (h : Field) : L h = 0 := by
  let e := fun i : Fin 4 => (Pi.single i (1 : ℝ) : Vec)
  have hs : (∑ i, ∑ j, h i j • outer (e i) (e j)) = h := by
    funext l m
    simp [Finset.sum_apply, outer, e, Pi.single_apply, mul_ite]
  rw [← hs]
  simp only [map_sum, map_smul, he, smul_zero, Finset.sum_const_zero]

theorem family_outer (a c : ℝ) (k x y : Vec) :
    family a c k (outer x y) =
      (a * kdot k k) • outer x y + (-a * kdot k x) • (outer k y + outer y k) +
      (c * kdot x y) • dyad k + (-c * kdot k k * kdot x y + a * kdot k x * kdot k y) • eta := by
  have ht : tr (outer x y) = kdot x y := by simp [tr, outer, kdot, mul_assoc]
  have hd (i : Fin 4) : contract k (outer x y) i = kdot k x * y i := by
    simp [contract, outer, kdot, Finset.sum_mul, mul_assoc]
  have hs : contract2 k (outer x y) = kdot k x * kdot k y := by
    simp only [contract2, outer, kdot, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  funext i j
  change candidate a (-a) c (-c) a k (outer x y) i j = _
  rw [candidate, hd, hd, ht, hs]
  simp only [show ksq k = kdot k k from rfl, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, dyad, outer]
  ring

theorem family_frames (a c : ℝ) : Covariant (family a c) := by
  intro L hl k h
  let D := (family a c (L *ᵥ k)).comp (push L) - (push L).comp (family a c k)
  apply sub_eq_zero.mp
  change D h = 0
  apply outer_ext _ h
  intro x y
  simp only [D, _root_.sub_apply, ContinuousLinearMap.comp_apply, push_outer, family_outer,
    map_add, map_smul, push_dyad, push_eta hl, dot_frame hl, sub_self]

theorem family_smooth (a c : ℝ) : ContDiff ℝ 4 (family a c) := by
  rw [contDiff_clm_apply_iff]
  intro h
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 4 (fun k => candidate a (-a) c (-c) a k h i j)
  unfold candidate ksq contract contract2
  fun_prop

def profile (a c : ℝ) (f : ℝ → ℝ) : Symbol := fun k => f (ksq k) • family a c k

theorem regular_profile (a c : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0) :
    Regular (profile a c f) := by
  constructor
  · have hg : ContDiffAt ℝ 4 ksq 0 := by
      change ContDiffAt ℝ 4 (fun x : Vec => ∑ i, sgn i * x i * x i) 0
      fun_prop
    have hf' : ContDiffAt ℝ 4 f (ksq 0) := by simpa [ksq] using hf
    exact (hf'.comp 0 hg).smul (family_smooth a c).contDiffAt
  · intro L hl k h
    have he : ksq (L *ᵥ k) = ksq k := dot_frame hl k k
    simp only [profile, _root_.smul_apply, he, family_frames a c L hl, map_smul]
  · intro k h hh i j
    change f (ksq k) • candidate a (-a) c (-c) a k h i j = _
    rw [Reciprocity.candidate_symm _ _ _ _ _ _ hh i j]
    rfl
  · intro k h hh j
    have he := (conserved_iff a (-a) c (-c) a).mpr ⟨rfl,rfl,rfl⟩ k h hh j
    change divergence k (f (ksq k) • candidate a (-a) c (-c) a k h) j = 0
    rw [← mul_zero (f (ksq k)), ← he]
    simp only [divergence, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

end
end FromAxioms.WeakField
