import FromAxioms.BoostFlux

/-!
# The infinitesimal boost at the vertex of a null pencil

The null pair singles out a boost which kills the screen and scales the
two null normals oppositely. Its linear extension in the adapted chart
satisfies the Killing equation at the vertex. Along any ray with the
given initial data, adding a field whose value and first derivative
vanish gives the same leading heat.
-/

namespace FromAxioms.LocalBoost
noncomputable section
open BoostFlux Horizon Raychaudhuri Matrix Filter Topology

theorem symmetric (x y : Vector) : mdot x y = mdot y x := by
  simp [mdot,eta,mulVec,dotProduct,Fin.sum_univ_four]
  ring

def generator (κ : ℝ) (k l : Vector) : Vector →L[ℝ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => κ • (mdot l u • k - mdot k u • l)
    map_add' := by
      intro a b
      simp only [mdot,Matrix.mulVec_add,dotProduct_add,add_smul,smul_sub,smul_add]
      abel
    map_smul' := by
      intro a u
      simp only [mdot,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_smul,
        RingHom.id_apply,smul_sub]
      rw [smul_comm κ a, smul_comm κ a] }

theorem apply (κ : ℝ) (k l u : Vector) :
    generator κ k l u = κ • (mdot l u • k - mdot k u • l) := rfl

theorem killing (κ : ℝ) (k l x y : Vector) :
    mdot (generator κ k l x) y + mdot x (generator κ k l y) = 0 := by
  rw [symmetric x,apply,apply]
  simp only [mdot,smul_dotProduct,sub_dotProduct,smul_eq_mul]
  ring

variable {k l : Vector} {e : Fin 2 → Vector} (κ : ℝ)

theorem action (h : ScreenFrame k l e) :
    generator κ k l k = (-κ) • k ∧ generator κ k l l = κ • l ∧
      ∀ a, generator κ k l (e a) = 0 := by
  simp [apply,symmetric l k,h.kk,h.kl,h.ll,h.ke,h.le]

def field (κ : ℝ) (k l p : Vector) (x : Vector) := generator κ k l (x-p)

theorem derivative (k l p : Vector) :
    HasFDerivAt (field κ k l p) (generator κ k l) p := by
  simpa [field,Function.comp_def] using
    (generator κ k l).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)

theorem along (h : ScreenFrame k l e) {x v : ℝ → Vector} (hv : v 0 = k)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (v t) t) :
    Approximation v (field κ k l (x 0) ∘ x) κ := by
  refine ⟨by simp [field],?_,?_⟩
  · have d := (derivative κ k l (x 0)).comp_hasDerivAt (0:ℝ) hd.self_of_nhds
    simpa only [hv,(action κ h).1] using d
  · filter_upwards [hd] with t ht
    exact (generator κ k l).continuous.continuousAt.comp (ht.continuousAt.sub continuousAt_const)

theorem perturb {v χ b : ℝ → Vector} (h : Approximation v χ κ)
    (hz : b 0 = 0) (hd : HasDerivAt b 0 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt b t) :
    Approximation v (χ + b) κ := by
  refine ⟨by simp [hz,h.zero],by simpa using h.first.add hd,?_⟩
  filter_upwards [h.regular,hc] with t a c
  exact a.add c

end
end FromAxioms.LocalBoost
