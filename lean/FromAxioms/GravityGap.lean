import FromAxioms.MassiveResponse
import FromAxioms.GappedResponse
import FromAxioms.Reciprocity

/-!
# Low-energy gravity with a finite massive sector

Work along a fixed timelike direction k, in units with c = ℏ = 1.
The light kinetic term is the linearized Einstein symbol. Each scalar
mixes with a contraction of that symbol. Taking the contraction tensor
to be the Minkowski metric gives a scalar-curvature coupling.
The smallest heavy mass sets the guaranteed range of the expansion.
-/
namespace FromAxioms.GravityGap
noncomputable section
open Forces MassiveResponse Reciprocity GappedResponse DerivativeExpansion

def test (u : Tensor) : Tensor →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => pair h u
    map_add' := by
      intro h v
      simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro a h
      simp only [pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }

theorem test_comm (u h : Tensor) : test u h = test h u := by
  change pair h u = pair u h
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def Sym (h : Tensor) := ∀ i j, h i j = h j i

def vertex (k : Vec) (u : Tensor) := test (gravity k u)
def block (k : Vec) (u : Tensor) : Tensor →L[ℝ] Tensor :=
  (vertex k u).smulRight (gravity k u)

theorem curvature (k : Vec) {h u : Tensor} (hh : Sym h) (hu : Sym u) :
    vertex k u h = pair u (gravity k h) := einstein_reciprocal k u h hu hh

variable {ι : Type*} [Fintype ι] (M g : ι → ℝ) (U : ι → Tensor) (k : Vec)

def action (E : ℝ) (h : Tensor) (y : ι → ℝ) :=
  E^2 * vertex k h h / 2 + ∑ i,
    (E^2 * g i * y i * vertex k (U i) h - ((M i)^2 - E^2) * (y i)^2 / 2)

def heavy (E : ℝ) (h : Tensor) (y : ι → ℝ) (i : ι) :=
  E^2 * g i * vertex k (U i) h - ((M i)^2 - E^2) * y i

def light (h : Tensor) (y : ι → ℝ) :=
  gravity k h + ∑ i, (g i * y i) • gravity k (U i)

theorem heavy_rate (E : ℝ) (h : Tensor) (y v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => action M g U k E h (y + t • v))
      (∑ i, heavy M g U k E h y i * v i) 0 := by
  unfold action
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  have hi : HasDerivAt (fun t : ℝ => (y + t • v) i) (v i) 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (y i))
  convert (((hi.const_mul (E^2 * g i)).mul_const (vertex k (U i) h)).sub
    (((hi.pow 2).const_mul ((M i)^2 - E^2)).div_const 2)) using 1 <;> try rfl
  simp only [heavy, zero_smul, add_zero]
  ring

def Stationary (E : ℝ) (h : Tensor) (y : ι → ℝ) :=
  ∀ v : ι → ℝ, HasDerivAt (fun t : ℝ => action M g U k E h (y + t • v)) 0 0

theorem stationary_iff (E : ℝ) (h : Tensor) (y : ι → ℝ) :
    Stationary M g U k E h y ↔ ∀ i, heavy M g U k E h y i = 0 := by
  classical
  constructor
  · intro hy i
    have ht := (heavy_rate M g U k E h y (Pi.single i 1)).unique (hy _)
    simpa [Pi.single_apply] using ht
  · intro hy v
    simpa only [hy, zero_mul, Finset.sum_const_zero] using heavy_rate M g U k E h y v


theorem light_rate (E : ℝ) {h b : Tensor} (hh : Sym h) (hb : Sym b) (y : ι → ℝ) :
    HasDerivAt (fun t : ℝ => action M g U k E (h + t • b) y)
      (E^2 * pair b (light g U k h y)) 0 := by
  have he (t : ℝ) : vertex k (h + t • b) (h + t • b) =
      vertex k h h + t * (2 * vertex k h b) + t^2 * vertex k b b := by
    have hs : vertex k b h = vertex k h b := einstein_reciprocal k b h hb hh
    rw [show vertex k (h + t • b) = vertex k h + t • vertex k b by
      ext v
      rw [vertex, test_comm, map_add, map_smul, map_add, map_smul, test_comm v (gravity k h), test_comm v (gravity k b)]
      rfl]
    simp only [add_apply, map_add, map_smul, smul_apply, smul_eq_mul, hs]
    ring
  have hq : HasDerivAt (fun t : ℝ => E^2 * vertex k (h+t • b) (h+t • b) / 2)
      (E^2 * vertex k h b) 0 := by
    simp only [he]
    convert ((((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * vertex k h b)).const_add
      (vertex k h h)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
      (vertex k b b))).const_mul (E^2)).div_const 2) using 1 <;> first | rfl | ring
  have hp : pair b (light g U k h y) =
      vertex k h b + ∑ i, (g i * y i) * vertex k (U i) b := by
    change test (light _ _ _ _ _) b = _
    rw [test_comm, light, map_add, map_sum, test_comm _ (gravity k h)]
    simp only [map_smul, smul_eq_mul, test_comm b (gravity k _)]
    rfl
  rw [hp, mul_add, Finset.mul_sum]
  unfold action
  refine hq.add (HasDerivAt.fun_sum ?_)
  intro i _
  simp only [map_add, map_smul, smul_eq_mul]
  convert (((((hasDerivAt_id' (0 : ℝ)).mul_const (vertex k (U i) b)).const_add
    (vertex k (U i) h)).const_mul (E^2 * g i * y i)).sub_const
    (((M i)^2 - E^2) * (y i)^2 / 2)) using 1
  ring

variable [Nonempty ι] {E : ℝ}

def solution (E : ℝ) (h : Tensor) (i : ι) :=
  E^2 * g i * vertex k (U i) h / ((M i)^2 - E^2)

theorem eliminate (he : E^2 < gap M) (h : Tensor) (y : ι → ℝ) :
    Stationary M g U k E h y ↔ y = solution M g U k E h := by
  rw [stationary_iff, funext_iff]
  apply forall_congr'
  intro i
  have hn := (sub_pos.mpr (he.trans_le (gap_le M i))).ne'
  rw [solution, eq_div_iff hn, heavy, sub_eq_zero, eq_comm, mul_comm (y i)]

theorem effective (he : E^2 < gap M) {h : Tensor} {y : ι → ℝ}
    (hy : Stationary M g U k E h y) :
    light g U k h y - gravity k h = response M g (fun i => block k (U i)) E h := by
  rw [(eliminate M g U k he h y).mp hy, light, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (g i * solution M g U k E h i) • gravity k (U i) =
    ((g i)^2 * E^2 / ((M i)^2 - E^2)) • (vertex k (U i) h • gravity k (U i))
  rw [solution, smul_smul]
  congr 1
  ring


/-- For every stationary heavy sector the actual metric derivative
equals the Einstein response plus a convergent series. The absolute
bound after restoring E² is fourth order, also on zero modes. -/
theorem low_energy (hm : ∀ i, 0 < M i) (he : E^2 < gap M)
    {h : Tensor} (hh : Sym h) {y : ι → ℝ} (hy : Stationary M g U k E h y) :
    let B := fun i => block k (U i)
    let A := coeff M g B
    let R := E^2 • light g U k h y
    (∀ b : Tensor, Sym b →
      HasDerivAt (fun t : ℝ => action M g U k E (h + t • b) y) (pair b R) 0) ∧
    (∀ n, ‖A n‖ ≤ budget g B) ∧
    HasSum (correction A (E^2 / gap M) h) (light g U k h y - gravity k h) ∧
    ‖R - gravity (E • k) h‖ ≤ budget g B * ‖h‖ * E^4 / (gap M - E^2) := by
  dsimp only
  refine ⟨?_, bound M g _ hm, ?_, ?_⟩
  · intro b hb
    have hev : pair b (E^2 • light g U k h y) = E^2 * pair b (light g U k h y) := by
      change test (E^2 • light g U k h y) b = E^2 * test (light g U k h y) b
      rw [test_comm, map_smul, test_comm, smul_eq_mul]
    rw [hev]
    exact light_rate M g U k E hh hb y
  · rw [effective M g U k he hy]
    exact GappedResponse.series M g _ hm he h
  · rw [gravity_scale, ← smul_sub, effective M g U k he hy,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (estimate M g _ hm he h) (sq_nonneg E)).trans_eq ?_
    ring

end
end FromAxioms.GravityGap
