import math.EuclideanWordCovers

/-!
# Checks for connected covers of the two-torus

Two index-six subgroups give inequivalent six-sheeted covers. The tests also count
all degree-six classes, their fibers and their symmetries, and evaluate the total
weight of that degree at t = 2.
-/
open Theory.EuclideanWord.Strings Theory.EuclideanWord.Strings.Torus
open Filter Topology
open scoped Nat Real

example : IsCoveringMap (project (lat 2 1 3)) :=
  project_cover _ (by rw [index_lat (by decide : 2 ≠ (0 : ℕ))]; decide)

example : ¬ ∃ e : Total (lat 2 1 3) ≃ₜ Total (lat 2 2 3),
    ∀ x, project (lat 2 2 3) (e x) = project (lat 2 1 3) x := by
  rintro ⟨e, he⟩
  have hp : 0 < (lat 2 2 3).index := by rw [index_lat (by decide : 2 ≠ (0 : ℕ))]; decide
  exact (by decide : (1 : Fin 3) ≠ 2)
    (lat_offset_unique (by decide : 2 ≠ (0 : ℕ)) (project_unique hp e he))

example : Nat.card (Classes 1) = 1 := by rw [card_classes one_pos]; decide
example : Nat.card (Classes 6) = 12 := by rw [card_classes (by decide : 0 < 6)]; decide
example (C : Cover 6) (b : Base) : Nat.card (C.p ⁻¹' {b}) = 6 := card_fiber (by decide) C b
example (C : Cover 6) : Nat.card {e : C.Space ≃ₜ C.Space // ∀ x, C.p (e x) = C.p x} = 6 :=
  card_deck_cover (by decide) C

example : HasSum (fun Q : Classes 6 => weight 2 ⟨6,Q⟩) (2 * Real.exp (-1) ^ 6) := by
  have h := weight_degree 2 6
  have he : ArithmeticFunction.sigma 1 6 = 12 := by decide
  norm_num [he] at h
  exact h

example : Tendsto (fun N => Real.log (torusZSU N 1)) atTop
    (𝓝 (2 * ∑' S : Worldsheet, Real.exp (-(1 / 2)) ^ (S.1 : ℕ) / (deckCount S.2 : ℝ))) :=
  torusZSU_covers one_pos

#print axioms plane_cover
#print axioms sheet_cover
#print axioms project_degree
#print axioms project_cover
#print axioms card_deck
#print axioms lifts_translate
#print axioms lift_surjective
#print axioms lift_eq_iff
#print axioms lift_quotient
#print axioms project_unique
#print axioms model_exists
#print axioms model_bijective
#print axioms card_fiber
#print axioms card_deck_cover
#print axioms card_classes
#print axioms deckCount_eq
#print axioms weight_degree
#print axioms weight_hasSum
#print axioms torusZSU_covers
#print axioms torusZ_covers
