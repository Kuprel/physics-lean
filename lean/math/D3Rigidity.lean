import math.D3Mismatch
import math.D3Inclusion
import math.TowerSeparation

/-!
# Which charge selections could give the traceless theory?

Consider all restrictions given by an arbitrary set of allowed
one-brane charges, with the full symmetric Hilbert sum. A vacuum
and time preserving isometry exists precisely for subsets of the
scalar-compatible charges. Surjectivity forces equality. No probe
dictionary is assumed in either necessity statement.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real MatrixOscillator EnergyMultiplicities Module
open scoped Classical
variable {N : ℕ} [NeZero N] {P : Slot N → Prop}

def intoMatrix (h : ∀ j, P j → scalarPartner j) : States P →ₗᵢ[ℂ] MatrixSpace N :=
  (toMatrix N).toLinearIsometry.comp (inclusion h)

theorem into_time (h : ∀ j, P j → scalarPartner j) (t : ℝ) (x : States P) :
    intoMatrix h ((evolution P).U t x) = (matrixFlow N).U t (intoMatrix h x) := by
  change toMatrix N (inclusion h _) = (matrixFlow N).U t (toMatrix N (inclusion h x))
  rw [inclusion_time]
  exact on_time _ _

theorem embedding_iff (P : Slot N → Prop) :
    (∃ U : States P →ₗᵢ[ℂ] MatrixSpace N, U (vacuum P) = empty N ∧
      ∀ t x, U ((evolution P).U t x) = (matrixFlow N).U t (U x)) ↔
    ∀ j, P j → scalarPartner j := by
  refine ⟨fun ⟨U,a,b⟩ => necessary U a b,fun h => ⟨intoMatrix h,?_,into_time h⟩⟩
  change toMatrix N (inclusion h (vacuum P)) = _
  rw [inclusion_empty]
  exact on_vacuum N

def intoLevel (h : ∀ j, P j → scalarPartner j) (p : ℕ) :
    level (evolution P) p →ₗ[ℂ] level (matrixFlow N) p :=
  (intoMatrix h).toLinearMap.restrict (by
    intro x hx t
    change (matrixFlow N).U t (intoMatrix h x) = _ • intoMatrix h x
    rw [← into_time,hx t,map_smul])

theorem level_inj (h : ∀ j, P j → scalarPartner j) (p : ℕ) :
    Function.Injective (intoLevel h p) :=
  fun _ _ e => Subtype.ext ((intoMatrix h).injective (congrArg (fun y : level (matrixFlow N) p => y.val) e))

theorem drops_level (h : ∀ j, P j → scalarPartner j)
    (j : Slot N) (d : scalarPartner j) (absent : ¬ P j) :
    finrank ℂ (level (evolution P) j.val) < finrank ℂ (level (matrixFlow N) j.val) := by
  let : FiniteDimensional ℂ (level (evolution P) j.val) :=
    FiniteDimensional.of_injective _ (level_inj h j.val)
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective (level_inj h j.val)) ?_
  intro eq
  have y : toMatrix N (single j d) ∈ level (matrixFlow N) j.val := by
    intro t
    rw [← on_time]
    change toMatrix N ((evolution scalarPartner).U t _) = _
    rw [single_level j d t,map_smul]
  obtain ⟨x,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp
    (level_inj h j.val) ⟨_,y⟩
  exact absent ((one_hit h j d).mp ⟨x.val,(toMatrix N).injective
    (congrArg (fun w : level (matrixFlow N) j.val => w.val) e)⟩)

theorem missing_error (h : ∀ j, P j → scalarPartner j)
    (j : Slot N) (d : scalarPartner j) (absent : ¬ P j)
    (V : MatrixSpace N →ₗᵢ[ℂ] States P) :
    ∃ x ∈ level (matrixFlow N) j.val, ‖x‖ = 1 ∧ ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖V ((matrixFlow N).U t x) - (evolution P).U t (V x)‖ ^ 2 = 2 := by
  let : FiniteDimensional ℂ (level (evolution P) j.val) :=
    FiniteDimensional.of_injective _ (level_inj h j.val)
  exact intertwining_error (G := evolution P) V (full_turn BosonLevels.total (BosonLevels.on_basis indexDegree))
    j.val (drops_level h j d absent)

theorem classification (P : Slot N → Prop) :
    (∃ U : States P ≃ₗᵢ[ℂ] MatrixSpace N, U (vacuum P) = empty N ∧
      ∀ t x, U ((evolution P).U t x) = (matrixFlow N).U t (U x)) ↔
    P = scalarPartner := by
  constructor
  · rintro ⟨U,start,time⟩
    have h := necessary U.toLinearIsometry start time
    funext j
    refine propext ⟨h j,fun d => by_contra fun absent => ?_⟩
    have e := same_dimension U time j.val
    exact (drops_level h j d absent).ne e
  rintro rfl
  exact ⟨toMatrix N,on_vacuum N,on_time⟩

end
end Theory.Giant
