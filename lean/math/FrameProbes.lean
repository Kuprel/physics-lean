import math.FrameFlow
import math.MeasurableClock

/-!
# Finite tomography of laws and real actions

One fixed list of n² unit vectors supplies a basis of pure inputs and a
separating set of questions. The same list works on both sides. For a
real action, Borel measurability of the resulting n⁴ scalar functions
forces continuity of all probabilities.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateEffects Universal Submodule
open scoped ComplexOrder
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

abbrev Probe (n : ℕ) := {v : Fin n → ℂ // star v ⬝ᵥ v = 1}

def outcome (v : Probe n) : Outcome (Fin n) :=
  ⟨v.val,(ketbra_mem v.property).1,complement_pure v.property⟩

def ray (v : Probe n) : ListSpace (Fin n) := table _ (panel (outcome v))

theorem ray_extreme (v : Probe n) : ray v ∈ (laws (Fin n)).extremePoints ℝ :=
  (pure _).mpr ⟨v.val,v.property,rfl⟩

def point (v : Probe n) := includeLaw n (ray v)

theorem view_point (v : Probe n) : view n (point v) = ray v :=
  view_include (ray_extreme v).1

theorem point_span (n : ℕ) : span ℝ (Set.range (@point n)) = ⊤ := by
  apply top_unique
  rw [← laws_span n]
  apply span_le.mpr
  intro x hx
  obtain ⟨hX,eq⟩ := chart_on hx
  obtain ⟨v,p,hv,e⟩ := spectral hX.1.isHermitian
  have xx : x = includeLaw n (table _ (chart n x)) := by rw [eq,include_view]
  rw [xx,e,map_sum,map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul,map_smul]
  exact smul_mem _ _ (subset_span (Set.mem_range_self (⟨v i,by simpa using hv i i⟩ : Probe n)))

/-- The index size is the computed dimension of the span. -/
structure Probes (n : ℕ) where
  vectors : Fin (n^2) → Probe n
  basis : Module.Basis (Fin (n^2)) ℝ (Space n)
  at_point : ∀ i, basis i = point (vectors i)

theorem probes_exist (n : ℕ) : Nonempty (Probes n) := by
  let a := Module.Basis.ofSpan (point_span n).ge
  have d : Module.finrank ℝ (Space n) = n^2 := system_count n
  let b := a.reindex ((a.indexEquiv (Module.finBasis ℝ (Space n))).trans (finCongr d))
  have mem (i) : b i ∈ Set.range (@point n) := by
    unfold b
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset (point_span n).ge (Set.mem_range_self _)
  choose v hv using mem
  exact ⟨v,b,fun i => (hv i).symm⟩

def probes (n : ℕ) : Probes n := Classical.choice (probes_exist n)

theorem chart_image (x : Space n) : table _ (chart n x) = view n x := by
  have he : (table (Fin n)).comp (chart n) = view n :=
    LinearMap.ext_on (laws_span n) fun _ hx => (chart_on hx).2
  exact DFunLike.congr_fun he x

theorem view_table {Y : M} (hy : Y.IsHermitian) :
    view n (includeLaw n (table _ Y)) = table _ Y := by
  have mem : table _ Y ∈ span ℝ (laws (Fin n)) := by
    rw [span_laws]; exact ⟨⟨Y,hy⟩,rfl⟩
  let y : Space n := ⟨⟨_,mem⟩,by rw [full_span]; trivial⟩
  exact congrArg (view n) (include_view y)

theorem chart_table {Y : M} (hy : Y.IsHermitian) :
    chart n (includeLaw n (table _ Y)) = Y := by
  rw [chart,LinearMap.comp_apply,view_table hy,decode_table hy]

namespace Probes
variable (b : Probes n)

def test (i : Fin (n^2)) := evaluate n (outcome (b.vectors i))

theorem basis_mem (i : Fin (n^2)) : b.basis i ∈ (family n).states := by
  change Law (view n _)
  rw [b.at_point,view_point]
  exact (ray_extreme _).1

theorem test_span : span ℝ (Set.range b.test) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ (Space n)).surjective φ
  have f : (odds (chart n x)).comp (chart n) = 0 := by
    apply b.basis.ext
    intro i
    have hz : view n x (outcome (b.vectors i)) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hφ _ (subset_span (Set.mem_range_self i))
    rw [← chart_image,table_apply] at hz
    rw [LinearMap.comp_apply,b.at_point]
    change odds (chart n x) (decode _ (view n (point (b.vectors i)))) = 0
    rw [view_point,ray,decode_table (X := panel (outcome (b.vectors i)))
      (outcome (b.vectors i)).property.1.isHermitian]
    exact hz
  have hx : x = 0 := by
    apply view_inj n
    rw [map_zero,← chart_image]
    funext v
    rw [table_apply]
    have e := DFunLike.congr_fun f (includeLaw n (table _ (panel v)))
    rw [LinearMap.comp_apply,chart_table (Y := panel v) v.property.1.isHermitian] at e
    exact e
  rw [hx,map_zero]

theorem ext {x y : Space n} (h : ∀ i, b.test i x = b.test i y) : x = y := by
  apply (Module.evalEquiv ℝ (Space n)).injective
  apply LinearMap.ext_on b.test_span
  rintro _ ⟨i,rfl⟩
  exact h i

theorem separate {p q : ListSpace (Fin n)} (hp : Law p) (hq : Law q)
    (h : ∀ i, p (outcome (b.vectors i)) = q (outcome (b.vectors i))) : p = q := by
  have e : includeLaw n p = includeLaw n q := by
    apply b.ext
    intro i
    change view n (includeLaw n p) _ = view n (includeLaw n q) _
    rw [view_include hp,view_include hq,h]
  exact (view_include hp).symm.trans ((congrArg (view n) e).trans (view_include hq))

theorem separate_hermitian {X Y : M} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : ∀ i, table _ X (outcome (b.vectors i)) = table _ Y (outcome (b.vectors i))) :
    X = Y := by
  have e : includeLaw n (table _ X) = includeLaw n (table _ Y) := by
    apply b.ext
    intro i
    change view n (includeLaw n _) _ = view n (includeLaw n _) _
    rw [view_table hx,view_table hy,h]
  exact (chart_table hx).symm.trans ((congrArg (chart n) e).trans (chart_table hy))

/-- Only a fixed finite set of pure inputs and unit-vector outcomes. -/
def Measured (f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)) : Prop :=
  ∀ i j, Measurable fun t => f t (ray (b.vectors i)) (outcome (b.vectors j))

theorem automatic {f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}
    (h : Motion f) (m : b.Measured f) :
    ∀ p, Law p → ∀ v, Continuous fun t => f t p v := by
  obtain ⟨g,law,act⟩ := h.linear
  have onBasis (i j) :
      Measurable fun t => b.test j (Clock.operator (family n) (g t) (b.basis i)) := by
    convert m i j using 1
    funext t
    change view n ((g t).val.val (b.basis i)) (outcome (b.vectors j)) = _
    rw [act _ _ (b.basis_mem i),b.at_point,view_point]
  have onSpan (x : Space n) (j) :
      Measurable fun t => b.test j (Clock.operator (family n) (g t) x) := by
    have hx : x ∈ span ℝ (Set.range b.basis) := by rw [b.basis.span_eq]; trivial
    induction hx using span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact onBasis i j
    | zero => simp only [map_zero]; exact measurable_const
    | add y z _ _ hy hz => simp only [map_add]; exact hy.add hz
    | smul a y _ hy => simp only [map_smul,smul_eq_mul]; exact measurable_const.mul hy
  have all (x : Space n) (e : Module.Dual ℝ (Space n)) :
      Measurable fun t => e (Clock.operator (family n) (g t) x) := by
    have he : e ∈ span ℝ (Set.range b.test) := by rw [b.test_span]; trivial
    induction he using span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact onSpan x j
    | zero => exact measurable_const
    | add y z _ _ hy hz => exact hy.add hz
    | smul a y _ hy => exact measurable_const.mul hy
  intro p hp v
  have hx : includeLaw n p ∈ (family n).states := by
    change Law (view n _); rw [view_include hp]; exact hp
  apply (Clock.continuous_readings (family n) b.basis b.basis_mem (questions_span n)
    g law (includeLaw n p) (fun e _ => all _ e) (evaluate_mem n v)).congr
  intro t
  change view n ((g t).val.val (includeLaw n p)) v = _
  rw [act _ _ hx,view_include hp]

end Probes
end
end Theory.FrameTheory
