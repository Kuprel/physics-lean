import math.JointFields
import math.MixedTesting

/-!
# Joint spacetime distributions for translated scalar profiles

Each field is assigned a label and a fixed Euclidean slab profile.
Its spatial displacement can be independent of every other displacement.
An arbitrary joint Schwartz function tests the spatial positions and
all relative real times. This construction keeps the profiles and the
positive slab widths fixed.
-/
namespace Theory.MovingChains
open ChainFields
open JointFields (Block)
open FieldProducts (Packet)
open PacketJoin (append delay join)
open ScalarChain (Slab assemble)
open BulkDistribution (Test)

open FiniteIdentity (Distribution)

open Filter Topology MeasureTheory
noncomputable section

variable {κ ι σ : Type} {d : ℝ}

def move (x : ℝ) (f : sources d) : sources d := by
  refine ⟨SchwartzMoves.move (0,x) f.val,fun z h => ?_⟩
  change f.val (z.1-0,z.2-x) = 0
  rw [sub_zero]
  exact f.property _ h

def shiftedFields (i : κ → σ) (f : κ → sources d) (x : σ → ℝ) (a : κ) :=
  move (x (i a)) (f a)

theorem positions (i : κ → σ) (f : κ → sources d) :
    Continuous (shiftedFields i f) := by
  refine continuous_pi fun a => Continuous.subtype_mk ?_ _
  exact (SchwartzMoves.orbit (f a).val).comp (continuous_const.prodMk (continuous_apply (i a)))

theorem slow [Fintype σ] (i : κ → σ) (f : κ → sources d) :
    MixedTesting.Slow (shiftedFields i f) := by
  refine tendsto_pi_nhds.mpr (fun a => ?_)
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun q : ℕ × (σ → ℝ) => ((1+‖q.2‖)^q.1)⁻¹ •
    SchwartzMoves.move (0,q.2 (i a)) (f a).val) (atTop.curry (cocompact _)) (𝓝 0)
  rw [(schwartz_withSeminorms ℝ BulkDistribution.Plane ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε e
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (k+1)] with m hm
  let B := SchwartzMoves.cost k n (f a).val
  have b : 0 ≤ B := SchwartzMoves.pos _ _ _
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop (B/ε))] with x hx
  have q : ‖((0:ℝ),x (i a))‖ ≤ ‖x‖ := by
    simpa [Prod.norm_def] using norm_le_pi_norm x (i a)
  have p : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [sub_zero,SchwartzMap.schwartzSeminormFamily_apply,map_smul_eq_mul,
    Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_lt_iff₀ (by positivity)).mpr
  apply lt_of_le_of_lt (SchwartzMoves.growth k n _ _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl q) k) b) ?_
  have v : B < (1+‖x‖)*ε := (div_lt_iff₀ e).mp
    (hx.trans_le (le_add_of_nonneg_left zero_le_one))
  refine (mul_lt_mul_of_pos_left v (by positivity : 0 < (1+‖x‖)^k)).trans_le ?_
  rw [← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p hm) e.le

def pack (f : κ → sources d) : List κ → Block d
  | [] => JointFields.empty d
  | i::l => JointFields.cons (f i) (pack f l)

def slabs (hd : 0 < d) (f : κ → sources d) (l : List (ι × List κ)) : List (Slab ι) :=
  l.map fun a => JointFields.slab a.1 hd (pack f a.2)

def count : List (ι × List κ) → ℕ
  | [] => 0
  | a::l => a.2.length + count l

variable (j : ι) (hd : 0 < d) (v u : List κ) (l : List (ι × List κ))

def body (f : κ → sources d) (s : ι → ℝ) :=
  assemble j (pack f v).val s (slabs hd f l)

variable [Fintype ι]

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

abbrev Params (κ ι : Type) [Fintype ι] (d : ℝ) := (κ → sources d) × FiniteEdge.Test ι

def fields (ι : Type) [Fintype ι] (d : ℝ) (v : List κ) :
    List C(Params κ ι d,sources d) :=
  v.map fun i => ⟨fun z => z.1 i,(continuous_apply i).comp continuous_fst⟩

def entries (hd : 0 < d) (l : List (ι × List κ)) :
    List (JointFields.Entry ι (Params κ ι d)) :=
  l.map fun a => ⟨a.1,d,hd,fields ι d a.2⟩

theorem inputs (z : Params κ ι d) : JointFields.packet (fields ι d v) z = pack z.1 v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    exact congrArg (JointFields.cons (z.1 a)) ih

theorem windows (z : Params κ ι d) :
    JointFields.slabs (entries hd l) z = slabs hd z.1 l := by
  simp only [JointFields.slabs,entries,List.map_map,Function.comp_def,inputs,slabs]

end
end Theory.MovingChains
