import FromAxioms.JointFields
import FromAxioms.MixedTesting

/-!
# Joint spacetime distributions for translated scalar profiles

Each field is assigned a label and a fixed Euclidean slab profile.
Its spatial displacement can be independent of every other displacement.
An arbitrary joint Schwartz function tests the spatial positions and
all relative real times. This construction keeps the profiles and the
positive slab widths fixed.
-/
namespace FromAxioms.MovingChains
open ChainFields
open JointFields (Block)
open FieldProducts (Packet obs back shifted)
open PacketJoin (append delay join)
open ScalarChain (Slab assemble)
open BulkDistribution (Test Φ)
open BulkState (state)
open FiniteIdentity (Distribution)
open ChainLaw (law data)
open SmearFourth (Weak)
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

variable {t : ℝ} (ht : Weak t)

theorem forward (f : κ → sources d) (l : List κ) (r c : ℝ) :
    shifted ht (pack (c • f) l).val r = c^l.length • shifted ht (pack f l).val r := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change shifted ht (append (single (c • f a)) (pack (c • f) l).val) r =
      c^(l.length+1) • shifted ht (append (single (f a)) (pack f l).val) r
    rw [translated,translated,ih,source,source,pow_succ']
    have j : BulkTransport.translate (r,0) (c • f a).val =
        c • BulkTransport.translate (r,0) (f a).val :=
      map_smul (SchwartzMap.compSubConstCLM ℝ (r,0)) c (f a).val
    rw [j,map_smul,smul_mul_smul_comm]

theorem backward (f : κ → sources d) (l : List κ) (c : ℝ) :
    back ht (pack (c • f) l).val = c^l.length • back ht (pack f l).val := by
  have j (a : sources d) : back ht (single a) = Φ ht (PlaneReflection.reflect a.val) := by
    change (∏ _ : Fin 1, Φ ht (PlaneReflection.reflect a.val)) = _
    simp
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change back ht (append (single (c • f a)) (pack (c • f) l).val) =
      c^(l.length+1) • back ht (append (single (f a)) (pack f l).val)
    rw [reflected,reflected,ih,j,j,pow_succ',Submodule.coe_smul_of_tower,
      map_smul,map_smul,smul_mul_smul_comm]

variable (j : ι) (hd : 0 < d) (v u : List κ) (l : List (ι × List κ))

def body (f : κ → sources d) (s : ι → ℝ) :=
  assemble j (pack f v).val s (slabs hd f l)

theorem body_scale (f : κ → sources d) (s : ι → ℝ) (c r : ℝ) :
    shifted ht (body j hd v l (c • f) s) r =
      c^(count l + v.length) • shifted ht (body j hd v l f s) r := by
  induction l generalizing r with
  | nil =>
    simp only [body,slabs,List.map_nil,assemble,later,count,zero_add]
    exact forward ht f v _ c
  | cons a l ih =>
    have expand (g : κ → sources d) : body j hd v (a::l) g s =
        delay (append (pack g a.2).val (delay (body j hd v l g s) d)) (s a.1) := rfl
    rw [expand,expand,later,later,translated,translated,later,later,ih,forward,count,
      Nat.add_assoc,smul_mul_smul_comm,← pow_add]

variable [Fintype ι]

def W (f : κ → sources d) : Distribution ι :=
  law ht j (pack f v).val (pack f u).val (slabs hd f l)

theorem scale (f : κ → sources d) (c : ℝ) :
    W ht j hd v u l (c • f) =
      ((c^(u.length + (count l + v.length)) : ℝ) : ℂ) • W ht j hd v u l f := by
  refine FiniteIdentity.unique
    (data ht j (pack (c • f) v).val (pack (c • f) u).val (slabs hd (c • f) l))
    (FiniteIdentity.scale _ (data ht j (pack f v).val (pack f u).val (slabs hd f l))) ?_
  intro s _
  change (state ht (back ht (pack (c • f) u).val * obs ht (body j hd v l (c • f) s)) : ℂ) =
    _ * (state ht (back ht (pack f u).val * obs ht (body j hd v l f s)) : ℂ)
  rw [← at_zero ht,← at_zero ht,body_scale,backward,smul_mul_smul_comm,
    ← pow_add,map_smul,smul_eq_mul,Complex.ofReal_mul]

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

theorem family [Fintype κ] :
    MixedTesting.Family (W ht j hd v u l) (u.length + (count l + v.length)) := by
  constructor
  · have c := JointFields.joint ht j (fields ι d v) (fields ι d u) (entries hd l)
      (⟨Prod.snd,continuous_snd⟩ : C(Params κ ι d,FiniteEdge.Test ι))
    simp only [inputs,windows] at c
    exact c
  · intro f c p _
    rw [scale,smul_apply]
    simp only [Complex.real_smul,smul_eq_mul]

/-- One distribution for the independent spatial positions and relative
real times. All fields may have distinct profiles or share labels. -/
theorem spacetime [Fintype κ] [Fintype σ] (i : κ → σ) (f : κ → sources d) :
    ∃ L : MixedTesting.Test σ ι →L[ℂ] ℂ, ∀ p,
      Integrable (fun x => W ht j hd v u l (shiftedFields i f x) (SchwartzSlice.slice x p)) ∧
      L p = ∫ x, W ht j hd v u l (shiftedFields i f x) (SchwartzSlice.slice x p) := by
  have h := family ht j hd v u l
  obtain ⟨L,a⟩ := MixedTesting.distribution h (positions i f) (slow i f)
  exact ⟨L,fun p => ⟨MixedTesting.finite h (positions i f) (slow i f) p,a p⟩⟩

end
end FromAxioms.MovingChains
