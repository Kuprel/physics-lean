import math.StoneVonNeumann

/-!
# Canonical pairs at an arbitrary nonzero value of Planck's constant

The input is the symmetric physical Weyl law. Regularity is needed only
on single-parameter subgroups, and irreducibility concerns closed subspaces.
-/
namespace Theory.Weyl
open MeasureTheory Complex Filter WithLp
open scoped InnerProductSpace Real Topology
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : Frame V}

private theorem regular_add (S : System F H) {a b : V → V}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ u, Continuous (fun z => S.W (a z) u))
    (k : ∀ u, Continuous (fun z => S.W (b z) u)) (v : H) :
    Continuous (fun z => S.W (a z + b z) v) := by
  have hc : Continuous (fun z => S.W (a z) (S.W (b z) v)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply ((h (S.W (b z) v)).tendsto z).congr_dist
    simp only [LinearIsometryEquiv.dist_map,dist_comm (S.W (b z) v)]
    exact tendsto_iff_dist_tendsto_zero.mp ((k v).tendsto z)
  have hs : Continuous (fun z => (phase F (a z) (b z))⁻¹) :=
    ((continuous_phase F).comp (ha.prodMk hb)).inv₀ (fun _ => exp_ne_zero _)
  have e : (fun z => S.W (a z + b z) v) =
      fun z => (phase F (a z) (b z))⁻¹ • S.W (a z) (S.W (b z) v) := by
    funext z
    rw [S.mul,phase,inv_smul_smul₀ (exp_ne_zero _)]
  rw [e]
  exact hs.smul hc

theorem System.regular_of_lines [FiniteDimensional ℝ V] (S : System F H)
    (h : ∀ a v, Continuous (fun t : ℝ => S.W (t • a) v)) : S.Regular := by
  let e := stdOrthonormalBasis ℝ V
  let c (i : Fin (Module.finrank ℝ V)) (z : V) := ⟪e i,z⟫_ℝ • e i
  have hc (i) : Continuous (c i) := by unfold c; fun_prop
  have ht (s : Finset (Fin (Module.finrank ℝ V))) (v : H) :
      Continuous (fun z => S.W (∑ i ∈ s, c i z) v) := by
    induction s using Finset.induction_on generalizing v with
    | empty => simp [S.zero,continuous_const]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact regular_add S (hc i) (continuous_finsetSum _ fun j _ => hc j)
        (fun u => (h (e i) u).comp (continuous_const.inner continuous_id)) ih v
  intro v
  have j (z : V) : ∑ i, c i z = z := by simpa only [c,e.repr_apply_apply] using e.sum_repr z
  simpa only [j] using ht Finset.univ v

namespace Model

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace H] [Nontrivial H]

/-- Stone–von Neumann with physical displacement variables. The intertwiner
is onto and the conclusion gives its action on actual L² representatives. -/
theorem physical_weyl {ℏ : ℝ} (hℏ : ℏ ≠ 0) (W : X → X → H ≃ₗᵢ[ℂ] H)
    (zero : ∀ v, W 0 0 v = v)
    (law : ∀ q p r s v, W q p (W r s v) =
      exp (↑((⟪p,r⟫_ℝ - ⟪q,s⟫_ℝ) / (2*ℏ)) * I) • W (q+r) (p+s) v)
    (reg : ∀ q p v, Continuous (fun t : ℝ => W (t • q) (t • p) v))
    (irr : ∀ L : Submodule ℂ H, IsClosed (L : Set H) →
      (∀ q p, ∀ v ∈ L, W q p v ∈ L) → L = ⊥ ∨ L = ⊤) :
    ∃ U : H ≃ₗᵢ[ℂ] Space X, ∀ q p v,
      ⇑(U (W q p v)) =ᵐ[volume] fun x =>
        exp (↑(⟪p,x - (1/2 : ℝ) • q⟫_ℝ / ℏ) * I) * U v (x-q) := by
  let d := 2*π*ℏ
  have nd : d ≠ 0 := mul_ne_zero (by positivity) hℏ
  let S : System (canonical X) H := {
    W z := W z.fst (d • z.snd)
    zero v := by simp [zero]
    mul z w v := by
      rw [law,phase,form,real_inner_smul_left,real_inner_smul_right,add_fst,add_snd,smul_add]
      congr 4
      unfold d
      field_simp }
  have hs : S.Regular := by
    apply S.regular_of_lines
    intro z v
    simpa only [S,smul_fst,smul_snd,smul_comm d] using reg z.fst (d • z.snd) v
  have hi : S.Irreducible := by
    intro L closed stable
    apply irr L closed
    intro q p v hv
    simpa only [S,point,toLp_fst,toLp_snd,smul_inv_smul₀ nd] using
      stable (point q (d⁻¹ • p)) v hv
  obtain ⟨U,hU⟩ := stone_von_neumann S hs hi
  refine ⟨U,fun q p v => ?_⟩
  have e := hU (point q (d⁻¹ • p)) v
  simp only [S,point,toLp_fst,toLp_snd,smul_inv_smul₀ nd] at e
  rw [e]
  filter_upwards [system_formula (point q (d⁻¹ • p)) (U v)] with x hx
  rw [show (toLp 2 (q,d⁻¹ • p) : Points X) = point q (d⁻¹ • p) from rfl,hx]
  simp only [factor,point,toLp_fst,toLp_snd,real_inner_smul_left]
  congr 4
  unfold d
  field_simp

end Model
end
end Theory.Weyl
