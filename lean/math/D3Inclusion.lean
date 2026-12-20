import math.D3Ground

/-!
# Enlarging the list of admitted charges

The same occupation pattern is an orthonormal vector in every
sector that admits all of its charges. This gives an isometric
inclusion intertwining rotations.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open OccupationEmbedding DiagonalEnergy
open scoped Classical

theorem embed_flow {I K : Type} (e : I ↪ K) {p : I → ℕ} {q : K → ℕ}
    (d : ∀ i, p i = q (e i)) (t : ℝ) (x : Space I) :
    embed e ((BosonLevels.flow p).U t x) = (BosonLevels.flow q).U t (embed e x) := by
  apply lp.ext
  funext k
  change fill e _ k = QuantumField.phase (t * -(q k:ℝ)) * fill e x k
  by_cases h : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [hit,hit,← d i]
    rfl
  rw [miss _ _ h,miss _ _ h,mul_zero]

variable {N : ℕ} {P Q : Slot N → Prop} (h : ∀ j, P j → Q j)

def admit (h : ∀ j, P j → Q j) : Index P ↪ Index Q where
  toFun a := ⟨a.1,a.2.val,fun j w => h j (a.2.property j w)⟩
  inj' a b e := index_ext a b (fun j => congrArg (fun c : Index Q => c.2.val j) e)

def inclusion (h : ∀ j, P j → Q j) : States P →ₗᵢ[ℂ] States Q := embed (admit h)

theorem inclusion_time (t : ℝ) (x : States P) :
    inclusion h ((evolution P).U t x) = (evolution Q).U t (inclusion h x) :=
  embed_flow (admit h) (p := indexDegree) (q := indexDegree) (fun _ => rfl) t x

theorem inclusion_empty : inclusion h (vacuum P) = vacuum Q :=
  on_basis (admit h) (zeroIndex P)

theorem inclusion_single (j : Slot N) (d : P j) :
    inclusion h (single j d) = single j (h j d) :=
  on_basis (admit h) (oneIndex j d)

theorem one_hit (j : Slot N) (d : Q j) :
    single j d ∈ Set.range (inclusion h) ↔ P j := by
  refine ⟨fun hx => ?_,fun a => ⟨_,inclusion_single h j a⟩⟩
  have v : single j d (oneIndex j d) = 1 := by
    rw [← BosonLevels.read_basis]
    exact inner_self_eq_one_of_norm_eq_one (BosonLevels.orthonormal.1 _)
  obtain ⟨a,e⟩ := (OccupationEmbedding.range (admit h) _).mp hx _ (v ▸ one_ne_zero)
  apply a.2.property j
  change 0 < (admit h a).2.val j
  rw [e]
  exact (Pattern.occupied (fun _ : Fin 1 => j) j).mpr ⟨0,rfl⟩

end
end Theory.Giant
