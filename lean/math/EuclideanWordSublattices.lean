import math.EuclideanWordConnected

/-!
# The sublattices in the connected free energy

Project a subgroup of ℤ² onto the first axis and intersect it with the second.
If the two resulting subgroups of ℤ have indices a and d, the original index is ad.
When ad is positive there is a unique offset 0 ≤ b < d such that the subgroup has
generators (a,b) and (0,d). Counting these offsets gives the divisor sum of row 7o.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Nat Real

/-- The first coordinates of the periods. -/
def horizontal (H : AddSubgroup (ℤ × ℤ)) := H.map (AddMonoidHom.fst ℤ ℤ)

/-- The periods with first coordinate zero, read on the second axis. -/
def vertical (H : AddSubgroup (ℤ × ℤ)) := H.comap (AddMonoidHom.inr ℤ ℤ)

/-- The index splits along the two axes, even with the convention of zero for infinity. -/
theorem index_axes (H : AddSubgroup (ℤ × ℤ)) :
    (horizontal H).index * (vertical H).index = H.index := by
  have h : (AddMonoidHom.inr ℤ ℤ).range = (AddMonoidHom.fst ℤ ℤ).ker := by
    ext ⟨x,y⟩
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    simp [eq_comm]
  have hs : Function.Surjective (AddMonoidHom.fst ℤ ℤ) := fun x => ⟨(x, 0), rfl⟩
  rw [horizontal, vertical, AddSubgroup.index_map, AddSubgroup.index_comap, h,
    AddMonoidHom.range_eq_top_of_surjective _ hs, AddSubgroup.index_top, mul_one,
    mul_comm, ← AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex_mul_index le_sup_left]

private theorem axis_mem (K : AddSubgroup ℤ) (z : ℤ) : z ∈ K ↔ (K.index : ℤ) ∣ z := by
  obtain ⟨g, rfl⟩ := K.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  rw [Int.index_zmultiples, ← Int.mem_zmultiples_iff, Int.zmultiples_natAbs]

/-- A pair of integer generators in Hermite normal form when a,d > 0 and b < d. -/
def latGen (a b d : ℕ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (a * p.1, b * p.1 + d * p.2)
  map_zero' := by simp
  map_add' := by
    intro x y
    ext <;> simp <;> ring

def lat (a b d : ℕ) : AddSubgroup (ℤ × ℤ) := (latGen a b d).range

theorem mem_lat {a b d : ℕ} {p : ℤ × ℤ} :
    p ∈ lat a b d ↔ ∃ k j : ℤ, p = (a * k, b * k + d * j) := by
  rw [lat, AddMonoidHom.mem_range]
  exact ⟨fun ⟨⟨k,j⟩,e⟩ => ⟨k,j,e.symm⟩, fun ⟨k,j,e⟩ => ⟨(k,j),e.symm⟩⟩

theorem horizontal_lat (a b d : ℕ) : (horizontal (lat a b d)).index = a := by
  have e : horizontal (lat a b d) = AddSubgroup.zmultiples (a : ℤ) := by
    ext x
    rw [horizontal, AddSubgroup.mem_map, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, j, rfl⟩ := mem_lat.mp hp
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, mem_lat.mpr ⟨k, 0, rfl⟩, rfl⟩
  rw [e, Int.index_zmultiples, Int.natAbs_natCast]

theorem vertical_lat {a : ℕ} (ha : a ≠ 0) (b d : ℕ) : (vertical (lat a b d)).index = d := by
  have e : vertical (lat a b d) = AddSubgroup.zmultiples (d : ℤ) := by
    ext y
    change (0, y) ∈ lat a b d ↔ _
    rw [mem_lat, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, j, h⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      have hk := (mul_eq_zero.mp hx.symm).resolve_left (Int.natCast_ne_zero.mpr ha)
      exact ⟨j, by simpa [hk] using hy⟩
    · rintro ⟨j, rfl⟩
      exact ⟨0, j, by simp⟩
  rw [e, Int.index_zmultiples, Int.natAbs_natCast]

theorem index_lat {a : ℕ} (ha : a ≠ 0) (b d : ℕ) : (lat a b d).index = a * d := by
  rw [← index_axes, horizontal_lat, vertical_lat ha]

/-- A lift of the first generator and the vertical generator generate the whole subgroup. -/
private theorem lat_of_lift (H : AddSubgroup (ℤ × ℤ)) {a b d : ℕ}
    (ha : (horizontal H).index = a) (hd : (vertical H).index = d)
    (hb : ((a : ℤ), (b : ℤ)) ∈ H) : lat a b d = H := by
  have vert (z : ℤ) : (0, z) ∈ H ↔ (d : ℤ) ∣ z := hd ▸ axis_mem (vertical H) z
  have lift_mem (k : ℤ) : ((a : ℤ) * k, (b : ℤ) * k) ∈ H := by
    simpa [zsmul_eq_mul, mul_comm k] using H.zsmul_mem hb k
  ext ⟨x,y⟩
  rw [mem_lat]
  constructor
  · rintro ⟨k, j, e⟩
    rw [e]
    simpa using H.add_mem (lift_mem k) ((vert _).mpr ⟨j, rfl⟩)
  · intro h
    have hx : x ∈ horizontal H := AddSubgroup.mem_map.mpr ⟨(x, y), h, rfl⟩
    rw [axis_mem, ha] at hx
    obtain ⟨k, rfl⟩ := hx
    have hy : (0, y - (b : ℤ) * k) ∈ H := by simpa using H.sub_mem h (lift_mem k)
    obtain ⟨j, hj⟩ := (vert _).mp hy
    exact ⟨k, j, Prod.ext rfl (by dsimp; omega)⟩

/-- The horizontal generator can be lifted with its second coordinate in [0,d). -/
theorem exists_lat (H : AddSubgroup (ℤ × ℤ)) (hd : 0 < (vertical H).index) :
    ∃ b : Fin (vertical H).index, lat (horizontal H).index b.val (vertical H).index = H := by
  have h : ((horizontal H).index : ℤ) ∈ horizontal H := (axis_mem _ _).mpr dvd_rfl
  obtain ⟨⟨x,y⟩, hxy, hx⟩ := AddSubgroup.mem_map.mp h
  change x = ((horizontal H).index : ℤ) at hx
  subst x
  let d : ℤ := (vertical H).index
  have hd' : 0 < d := by omega
  have hlo := Int.emod_nonneg y hd'.ne'
  have hhi := Int.emod_lt_of_pos y hd'
  have hv : (0, d * (y / d)) ∈ H := (axis_mem (vertical H) _).mpr (dvd_mul_right d _)
  refine ⟨⟨(y % d).toNat, by omega⟩, lat_of_lift H rfl rfl ?_⟩
  rw [Int.toNat_of_nonneg hlo, Int.emod_def]
  simpa using H.sub_mem hxy hv

theorem lat_offset_unique {a d : ℕ} (ha : a ≠ 0) {b c : Fin d}
    (e : lat a b.val d = lat a c.val d) : b = c := by
  have lift_mem (u : Fin d) : ((a : ℤ), (u.val : ℤ)) ∈ lat a u.val d :=
    mem_lat.mpr ⟨1, 0, by simp⟩
  have hb := lift_mem b
  rw [e] at hb
  have h : (0, (c.val : ℤ) - b.val) ∈ lat a c.val d := by
    simpa using (lat a c.val d).sub_mem (lift_mem c) hb
  have hdiv := (axis_mem (vertical (lat a c.val d)) _).mp h
  rw [vertical_lat ha] at hdiv
  have he : (b.val : ℤ) % d = (c.val : ℤ) % d := Int.modEq_of_dvd hdiv
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at he
  exact Fin.ext (by omega)

/-- One offset for each residue modulo the vertical period of a divisor pair. -/
abbrev HermiteData (n : ℕ) := Σ p : Nat.divisorsAntidiagonal n, Fin p.val.2

def hermiteMap (n : ℕ) (v : HermiteData n) :
    {H : AddSubgroup (ℤ × ℤ) // H.index = n} :=
  ⟨lat v.1.val.1 v.2.val v.1.val.2,
    (index_lat (Nat.left_ne_zero_of_mem_divisorsAntidiagonal v.1.property) _ _).trans
      (Nat.mem_divisorsAntidiagonal.mp v.1.property).1⟩

theorem hermite_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (hermiteMap n) := by
  constructor
  · rintro ⟨p,b⟩ ⟨q,c⟩ he
    have e : lat p.val.1 b.val p.val.2 = lat q.val.1 c.val q.val.2 := congrArg Subtype.val he
    have hp := Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.property
    have hq := Nat.left_ne_zero_of_mem_divisorsAntidiagonal q.property
    have h₁ := congrArg (fun H => (horizontal H).index) e
    have h₂ := congrArg (fun H => (vertical H).index) e
    simp only [horizontal_lat] at h₁
    simp only [vertical_lat hp, vertical_lat hq] at h₂
    have hpq : p = q := Subtype.ext (Prod.ext h₁ h₂)
    subst q
    rw [lat_offset_unique hp e]
  · rintro ⟨H,hH⟩
    have he := (index_axes H).trans hH
    have hp : ((horizontal H).index, (vertical H).index) ∈ Nat.divisorsAntidiagonal n :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨he, hn.ne'⟩
    obtain ⟨b,hb⟩ := exists_lat H
      (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp))
    exact ⟨⟨⟨_,hp⟩,b⟩, Subtype.ext hb⟩

/-- There are exactly σ₁(n) subgroups of index n in ℤ², for n positive. -/
theorem card_sublattices {n : ℕ} (hn : 0 < n) :
    Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = n} = ArithmeticFunction.sigma 1 n := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (hermite_bijective hn)), Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Finset.sum_coe_sort (Nat.divisorsAntidiagonal n) (fun p : ℕ × ℕ => p.2),
    Nat.sum_divisorsAntidiagonal' (fun _ d => d), ArithmeticFunction.sigma_one_apply]

/-- The connected contribution of the sublattices of index n, in one orientation. -/
def sublatticeTerm (t : ℝ) (n : ℕ+) : ℝ :=
  (Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = (n : ℕ)} : ℝ) / ((n : ℕ) : ℝ) *
    Real.exp (-(t / 2)) ^ (n : ℕ)

theorem torusZSU_sublattices {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZSU N t)) atTop (𝓝 (2 * ∑' n, sublatticeTerm t n)) := by
  simpa only [sublatticeTerm, card_sublattices (PNat.pos _)] using torusZSU_free_energy ht

theorem torusZ_sublattices {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZ N t)) atTop
      (𝓝 (Real.log (∑' m : ℤ, Winding.fluxWeight t m) + 2 * ∑' n, sublatticeTerm t n)) := by
  simpa only [sublatticeTerm, card_sublattices (PNat.pos _)] using torusZ_free_energy ht

end
end Theory.EuclideanWord.Strings
