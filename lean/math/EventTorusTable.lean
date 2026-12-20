import math.EventCircle

/-!
# A Born table whose event topology is compact

Differences of landmark comparisons extract each embedded component.
This identifies the profile topology with the compact product topology,
ruling out even an open global system of Euclidean coordinates.
-/

namespace Theory.EventGeometry.Torus
noncomputable section
open Filter Topology Set
open scoped ContDiff

def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem sign_ne (i : Fin 4) : sign i ≠ 0 := by unfold sign; split <;> norm_num

def embed (x : Events) (i : Fin 4 × Bool) : ℝ :=
  if i.2 then (x i.1).val.1 else (x i.1).val.2

def probability := Gaussian.table embed (fun x i => sign i.1 * embed x i)

theorem born : Born probability := Gaussian.born _ _
theorem valid : Valid probability := Gaussian.valid _ _

abbrev D := contrast probability

theorem eval (x y : Events) : D x y = ∑ i, sign i * chord (x i) (y i) := by
  rw [D,probability,Gaussian.difference,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [embed,chord]
  ring

def marker (i : Fin 4) (q : Circle) : Events := fun j => if j = i then q else north

theorem extract (x : Events) (i : Fin 4) (q r : Circle) :
    D x (marker i q) - D x (marker i r) =
      sign i * (chord (x i) q - chord (x i) r) := by
  rw [eval,eval,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [marker,mul_sub]
  · intro j _ ne; simp [marker,ne]
  · simp

def west : Circle := ⟨(-1,0),by norm_num [unit]⟩
def east : Circle := ⟨(0,1),by norm_num [unit]⟩
def south : Circle := ⟨(0,-1),by norm_num [unit]⟩

theorem first (x : Events) (i : Fin 4) :
    (x i).val.1 = (D x (marker i west) - D x (marker i north)) / (4 * sign i) := by
  rw [extract,eq_div_iff (mul_ne_zero (by norm_num) (sign_ne _))]
  simp only [chord,west,north]
  ring

theorem second (x : Events) (i : Fin 4) :
    (x i).val.2 = (D x (marker i south) - D x (marker i east)) / (4 * sign i) := by
  rw [extract,eq_div_iff (mul_ne_zero (by norm_num) (sign_ne _))]
  simp only [chord,south,east]
  ring

theorem plots {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → Events} {x : X} (h : Plot D c x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun t => (c t i).val.1) x ∧ ContDiffAt ℝ ∞ (fun t => (c t i).val.2) x := by
  constructor
  · simp_rw [first]
    exact ((h _).sub (h _)).div_const _
  · simp_rw [second]
    exact ((h _).sub (h _)).div_const _

theorem topology_eq : topology D = (inferInstance : TopologicalSpace Events) := by
  apply TopologicalSpace.ext_nhds
  intro p
  change near D p = 𝓝 p
  apply le_antisymm
  · apply tendsto_id'.mp
    have k := (near_iff D (x := p)).mp tendsto_id
    apply tendsto_pi_nhds.mpr
    intro i
    rw [tendsto_subtype_rng]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · simp only [id_eq,first]
      exact ((k _).sub (k _)).div_const _
    · simp only [id_eq,second]
      exact ((k _).sub (k _)).div_const _
  · apply tendsto_id'.mp
    apply (near_iff D).mpr
    intro a
    simp_rw [id_eq,eval]
    exact (show Continuous (fun x : Events => ∑ i, sign i * chord (x i) (a i)) from by
      unfold chord; fun_prop).continuousAt

theorem compact_events : @CompactSpace Events (topology D) := by
  rw [topology_eq]
  infer_instance

theorem no_global_chart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] :
    ¬ ∃ f : Events → V, ∀ p, LocalTest D p f := by
  rintro ⟨f,a⟩
  let _ := topology D
  let _ := compact_events
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun p => (a p).fills.le)
  have o : IsOpenMap f := IsOpenMap.of_nhds_le (fun p => (a p).fills.ge)
  have k := isCompact_range c
  exact k.ne_univ (IsClopen.eq_univ ⟨k.isClosed,o.isOpen_range⟩ (range_nonempty _))

end
end Theory.EventGeometry.Torus
