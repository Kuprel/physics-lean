import FromAxioms.ScalarWedge
import FromAxioms.LightFrontShell

/-!
# A common scalar state space for different transverse splittings

A chart is given on one-particle smearings. Its two contributions are
orthogonal, have the scalar mass-shell covariances, and together are
dense in a fixed real subspace D. Passing to normalized exponential
vectors constructs the product on the same space for every chart.
-/
namespace FromAxioms.ScalarPlane
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum CyclicIsometry ScalarCoherent
  LightFrontShell Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem continuous_normalized : Continuous (normalized (H:=H)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have d : Continuous (fun y => dist (normalized y) (normalized x)) := by
    simp only [dist_eq_norm,norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,
      inner_sub_right,gaussian]
    fun_prop
  simpa using d.tendsto x

abbrev States (D : Set H) := ↥(space (fun x : D => normalized x.val))
abbrev Field (m : ℝ) := ScalarWedge.States (spectrum m)
def vacuum (m : ℝ) := ScalarWedge.vacuum (spectrum m)

structure Split (m : ℝ) (D : Set H) where
  packet : Test × Test → H
  dense : closure (range packet) = D
  gram : ∀ f g, ⟪packet f,packet g⟫_ℂ =
    cov (spectrum m) f.1 g.1 + cov (spectrum m) f.2 g.2

/-- A reference splitting in the sum of two scalar one-particle spaces. -/
def pair (m : ℝ) (f : Test × Test) : WithLp 2
    (ScalarWedge.One (spectrum m) × ScalarWedge.One (spectrum m)) :=
  WithLp.toLp 2 (ScalarWedge.oneParticle (spectrum m) f.1,
    ScalarWedge.oneParticle (spectrum m) f.2)

def standard (m : ℝ) : Split m (closure (range (pair m))) where
  packet := pair m
  dense := rfl
  gram f g := by
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (ScalarWedge.inner_one _ _ _) (ScalarWedge.inner_one _ _ _)

namespace Split
variable {m : ℝ} {D : Set H} (q : Split m D)

def vector (f : Test × Test) : States D :=
  embed (fun x : D => normalized x.val) ⟨q.packet f,by
    exact q.dense.subset (subset_closure (mem_range_self f))⟩

theorem kernel (f g : Test × Test) :
    ⟪q.vector f,q.vector g⟫_ℂ =
      overlap (spectrum m) f.1 g.1 * overlap (spectrum m) f.2 g.2 := by
  change ⟪normalized (q.packet f),normalized (q.packet g)⟫_ℂ = _
  rw [gaussian,q.gram,q.gram,q.gram,overlap,overlap,← Complex.exp_add]
  congr 1
  ring

theorem total : Total q.vector := by
  intro x hx
  apply ScalarCoherent.total (fun z : D => normalized z.val) x
  have h : closure (range q.packet) ⊆ {y | ⟪normalized y,x.val⟫_ℂ = 0} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_normalized.inner continuous_const)
      continuous_const)
    rintro _ ⟨f,rfl⟩
    exact hx f
  rw [q.dense] at h
  exact fun y => h y.property

theorem zero : q.packet 0 = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  have h : cov (spectrum m) 0 0 = 0 := by
    simpa only [zero_add,left_eq_add] using sum_left (spectrum m) 0 0 0
  rw [q.gram,Prod.fst_zero,Prod.snd_zero,h,zero_add]

variable [CompleteSpace H]

def product : NullPatch.Product (Field m) (Field m) (States D) :=
  (NullPatch.of_split_kernel (vacuum m) (vacuum m) q.vector q.total q.kernel).choose

omit [CompleteSpace H] in
theorem product_pair (f g : Test) : q.product.pair (WeylVacuum.vector (vacuum m) f)
    (WeylVacuum.vector (vacuum m) g) = q.vector (f,g) :=
  (NullPatch.of_split_kernel (vacuum m) (vacuum m) q.vector q.total q.kernel).choose_spec _ _

theorem vacuum_eq : (q.product.pair (vacuum m).Ω (vacuum m).Ω).val = normalized (0:H) := by
  have h := q.product_pair 0 0
  rw [WeylVacuum.vector,(vacuum m).unit,one_apply_eq_self] at h
  rw [h]
  change normalized (q.packet 0) = _
  rw [q.zero]

end Split
end
end FromAxioms.ScalarPlane
