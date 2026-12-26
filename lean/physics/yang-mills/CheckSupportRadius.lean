import CheckMarker
import math.WilsonCovers

/-!
# Physical support of a term including its large-field tests

Every site consulted by a threshold test belongs to a plaquette
incident to the declared support. The radius bounds are uniform
in the side of the periodic lattice.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

theorem cover_span (M : ℕ) {o x : Site c} (u : o ∈ X) (v : x ∈ X) :
    separation o x + 1 ≤ coverNumber M X * (2*M+1) := by
  obtain ⟨D,h,r⟩ := coverNumber_realized M X
  rw [← r]
  exact WilsonCovers.span (separation_self o) separation_comm separation_triangle
    (h.1 u) (fun _ hz => halo_spec.mp hz) (h.2 _ (h.1 u) _ (h.1 v))

theorem face_coords (f : Face (Per c)) {x : Site c} (h : x ∈ touched f) (i : Axis) :
    x i = f.1 i ∨ x i = f.1 i + 1 := by
  let j := f.2.val.1
  let k := f.2.val.2
  have n : j ≠ k := ne_of_lt f.2.property
  simp only [touched,square,visits,Step.vec_pos,Step.vec_neg,List.mem_toFinset,
    List.mem_cons,List.not_mem_nil,or_false] at h
  change x = f.1 ∨ x = f.1 + step j ∨ x = f.1 + step j + step k ∨
    x = f.1 + step j + step k + -step j ∨
    x = f.1 + step j + step k + -step j + -step k at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    by_cases a : i = j <;> by_cases b : i = k <;>
    first | exact False.elim (n (a.symm.trans b)) | simp [a,b,n,n.symm,add_assoc]

theorem face_diameter (f : Face (Per c)) {x y : Site c}
    (a : x ∈ touched f) (b : y ∈ touched f) : separation x y ≤ 1 := by
  unfold separation pdist
  apply Finset.sup_le
  intro i _
  have z : (1 : Per c).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le ..)
  change ((x i - y i).valMinAbs).natAbs ≤ 1
  rcases face_coords f a i with hx|hx <;> rcases face_coords f b i with hy|hy <;>
    simp [hx,hy,ZMod.natAbs_valMinAbs_neg,z]

theorem inspect_radius {o : Site c} {L : ℕ} (a : ∀ x ∈ X, separation o x ≤ L) :
    ∀ y ∈ inspected X, separation o y ≤ L+1 := by
  intro y h
  rw [inspected,Finset.mem_union] at h
  rcases h with h|h
  · exact (a y h).trans (Nat.le_add_right _ _)
  obtain ⟨f,_,u⟩ := Finset.mem_biUnion.mp h
  split at u
  next => simp at u
  next g =>
    obtain ⟨x,hx,b⟩ := Finset.not_disjoint_iff.mp g
    exact (separation_triangle o x y).trans (Nat.add_le_add (a x hx) (face_diameter f b u))

def around (o : Site c) (M n : ℕ) := {x : Site c | separation o x ≤ n*(2*M+1)}

theorem inspected_cover {o : Site c} {M n : ℕ} (a : o ∈ X)
    (h : coverNumber M X ≤ n) : (inspected X : Set (Site c)) ⊆ around o M n := by
  have w (x) (hx : x ∈ X) := (cover_span M a hx).trans
    (Nat.mul_le_mul_right (2*M+1) h)
  have z : ∀ x ∈ X, separation o x ≤ n*(2*M+1)-1 :=
    fun x b => by have := w x b; omega
  intro x e
  have q := inspect_radius z x e
  have := w o a
  change separation o x ≤ n*(2*M+1)
  omega

theorem masked_local {F : Config G c → ℂ} (t : ℝ) (h : LocalOn X F) :
    LocalOn (inspected X) (masked t X F) := by
  intro U V e
  have p := h U V (agrees_mono e (fun _ b => Finset.mem_union_left _ b))
  have z : Healthy t X U ↔ Healthy t X V := by
    rw [Healthy,Healthy,Finset.disjoint_iff_inter_eq_empty,Finset.disjoint_iff_inter_eq_empty,
      flags_agree _ _ _ _ e]
  by_cases u : Healthy t X U
  · rw [masked_eq _ _ _ _ u,masked_eq _ _ _ _ (z.mp u),p]
  · rw [masked_ne _ _ _ _ u,masked_ne _ _ _ _ (mt z.mpr u)]

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.cover_span
#print axioms WilsonPublicCheck.Blocking.face_diameter
#print axioms WilsonPublicCheck.Blocking.inspected_cover
#print axioms WilsonPublicCheck.Blocking.masked_local
