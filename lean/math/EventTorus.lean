import math.EventTorusCharts

/-!
# A Lorentzian Born table with no global chart

The first circle contributes one negative direction and the other
three positive directions. This compact example verifies the logical
independence of a Lorentzian atlas from a single Euclidean chart.
-/

namespace Theory.EventGeometry.Torus
noncomputable section
open Filter Topology Set Matrix
open scoped ContDiff Manifold

def Q (p x : Events) (v : Readings 4) :=
  ∑ i, sign i * (4*(v i)^2/(1+(coords p x i)^2))

theorem expansion (p : Events) :
    ∀ᶠ x in near D p, D x p = Q p x (coords p x - coords p p) := by
  filter_upwards [good_near (good p)] with x hx
  rw [eval,Q,center,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  have a := chord_rotate (p i) (coords p x i)
  rw [show rotate (p i) (coords p x i) = x i from rotate_project _ _ (hx i)] at a
  rw [a]

theorem gives (p : Events) : (chart (good p)).Gives (Q p p) := by
  refine (chart (good p)).gives_of_expansion (Q p) ?_ ?_ (expansion p)
  · intro x a v
    unfold Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,smul_eq_mul]
    ring
  · intro v
    apply tendsto_finsetSum
    intro i _
    have den := (tendsto_pi_nhds.mp (continuous (good p)) i).comp
      (tendsto_fst (g := 𝓝 v))
    have num := (tendsto_pi_nhds.mp (tendsto_id (x := 𝓝 v)) i).comp
      (tendsto_snd (f := near D p))
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (num.pow 2)).div
      (tendsto_const_nhds.add (den.pow 2)) (denom _).ne')

def frame : Wave.Point 2 ≃ₗ[ℝ] Readings 4 where
  toFun v := ![v.1/2,v.2.1/2,v.2.2 0/2,v.2.2 1/2]
  invFun v := (2*v 0,2*v 1,![2*v 2,2*v 3])
  left_inv := by
    intro v
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp; ring
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
  right_inv := by intro v; funext i; fin_cases i <;> simp
  map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro a x; funext i; fin_cases i <;> simp <;> ring

theorem diagonal (p : Events) (v : Wave.Point 2) :
    Q p p (frame v) = Wave.minkowski 2 v v := by
  simp [Q,frame,sign,Fin.sum_univ_four,Fin.sum_univ_two,Wave.minkowski_eq]
  ring

theorem lorentzian (p : Events) : Lorentzian D p 2 := by
  have a := gives p
  refine ⟨a.regular,frame.trans (chart (good p)).tangentEquiv,fun v => ?_⟩
  rw [LinearEquiv.trans_apply,a.square,diagonal]

theorem atlas : AtlasTest D 4 :=
  (atlas_iff (balanced probability) joint (fun p => (lorentzian p).metric)).mpr covered

theorem result :
    Valid probability ∧ Born probability ∧ AtlasTest D 4 ∧
    (∀ p, dimension D p = 4 ∧ Lorentzian D p 2 ∧ Metric D p) ∧
    (¬ ∃ f : Events → Readings 4, ∀ p, LocalTest D p f) :=
  ⟨valid,born,atlas,fun p => ⟨atlas.manifold.2.2 p,lorentzian p,(lorentzian p).metric⟩,
    no_global_chart⟩

end
end Theory.EventGeometry.Torus
