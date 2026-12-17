import FromAxioms.SchwingerWindows
import FromAxioms.MovingChains
import FromAxioms.SchwingerDepth

/-!
# Continuous dependence of the connected boundary on the four profiles

At fixed widths and nonnegative extra delays, each profile can vary
linearly in its full Schwartz subspace. Separate linearity passes through
the tube and its boundary. Uniform boundedness gives joint continuity.
-/
namespace FromAxioms.SchwingerParameters
open BulkDistribution (Test Φ)
open BulkState (state algebra)
open ChainFields (sources)
open SchwingerProfiles (Profile Gaps positions cumulant)
open SchwingerDefect (connected two)
open ParameterTube (Linear)
open FiniteIdentity (Distribution Represents)
open SmearFourth (Weak)
open Filter Topology
noncomputable section
variable {t : ℝ} (ht : Weak t)

theorem first {d : ℝ} (T : sources d →L[ℝ] Test) (f : Fin 4 → Test) :
    Linear (fun x => (connected ht (Function.update f 0 (T x)) : ℂ)) := by
  let A := Φ ht (f 1) * (Φ ht (f 2) * Φ ht (f 3))
  have L (i j k : Fin 4) := ParameterTube.Linear.smul (two ht (f j) (f k) : ℂ)
    (ChainFields.evaluation ht (Φ ht (f i)) T)
  have g := (((ChainFields.evaluation ht A T).sub (L 1 2 3)).sub (L 2 3 1)).sub (L 3 1 2)
  have e (v : Fin 4 → Test) : connected ht v =
      state ht (∏ i, Φ ht (v i)) - SchwingerBoxes.sumPairs (two ht) v := rfl
  obtain ⟨B,h⟩ := g
  refine ⟨B,fun x => ?_⟩
  simp only [h,e]
  have n (v : Fin 4 → Test) : (∏ i, Φ ht (v i)) =
      Φ ht (v 0) * (Φ ht (v 1) * (Φ ht (v 2) * Φ ht (v 3))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_of_isEmpty,mul_one]
    rfl
  simp (disch := decide) only [n,SchwingerBoxes.sumPairs,Function.update_self,Function.update_of_ne,
    two,A,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,smul_eq_mul]
  simp only [mul_comm _ (Φ ht (T x))]
  ring

theorem entry {d : ℝ} (T : sources d →L[ℝ] Test) (f : Fin 4 → Test) (i : Fin 4) :
    Linear (fun x => (connected ht (Function.update f i (T x)) : ℂ)) := by
  let σ := Equiv.swap 0 i
  have u (x : sources d) : Function.update (f ∘ σ) 0 (T x) =
      (Function.update f i (T x)) ∘ σ := by
    funext j
    by_cases h : j = 0
    · subst j; simp [σ]
    · have q : σ j ≠ i := by
        rw [show i = σ 0 from (Equiv.swap_apply_left 0 i).symm]
        exact σ.injective.ne h
      simp only [Function.comp_apply,Function.update_of_ne h,Function.update_of_ne q]
  have a := first ht T (f ∘ σ)
  simp_rw [u,SchwingerBoxes.permute] at a
  exact a


abbrev Probes (d : Fin 4 → ℝ) := ∀ i, sources (d i)

structure Setup where
  width : Fin 4 → ℝ
  pos : ∀ i, 0 < width i
  delay : Gaps
  nonneg : ∀ j, 0 ≤ delay j

variable (a : Setup)

def probes (f : Probes a.width) : Profile := ⟨a.width,a.pos,f⟩

def action (s : Gaps) : Fin 4 → Test →L[ℝ] Test :=
  ![PlaneReflection.reflect,SchwartzMap.compSubConstCLM ℝ (s 0,0),
    SchwartzMap.compSubConstCLM ℝ (s 0 + a.width 1 + s 1,0),
    SchwartzMap.compSubConstCLM ℝ (s 0 + a.width 1 + s 1 + a.width 2 + s 2,0)]

theorem at_position (s : Gaps) (f : Probes a.width) (i : Fin 4) :
    positions (probes a f) s i = action a s i (f i).val := by
  fin_cases i <;> rfl

def moment (f : Probes a.width) (s : Gaps) := cumulant (probes a f) ht (s + a.delay)

theorem continuation (f : Probes a.width) : SchwingerTube.Continues (moment ht a f) :=
  (SchwingerProfiles.analytic (probes a f) ht).delay a.nonneg

def law (f : Probes a.width) : Distribution (Fin 3) :=
  (continuation ht a f).canonical.exists.choose

theorem represents (f : Probes a.width) : Represents (moment ht a f) (law ht a f) :=
  (continuation ht a f).canonical.exists.choose_spec

def tube (f : Probes a.width) := (continuation ht a f).choose

theorem regular (f : Probes a.width) : SchwingerUniqueness.Regular (tube ht a f) :=
  (continuation ht a f).choose_spec.1

theorem axis (f : Probes a.width) (s : Gaps) (p : ∀ i, 0 < s i) :
    tube ht a f (FiniteTube.axis s) = moment ht a f s :=
  (continuation ht a f).choose_spec.2 s p

theorem trace (f : Probes a.width) : SchwingerUniqueness.Trace (tube ht a f) (law ht a f) := by
  obtain ⟨L,l⟩ := SchwingerUniqueness.boundary (regular ht a f)
  rw [FiniteIdentity.unique (represents ht a f) (SchwingerTube.representation
    (regular ht a f) l (axis ht a f)) (fun _ _ => rfl)]
  exact l

def layer (f : Probes a.width) (p : FiniteEdge.Test (Fin 3)) (y : unitInterval) :=
  SchwingerDepth.value (tube ht a f) (law ht a f) p y

theorem at_zero (f : Probes a.width) (p : FiniteEdge.Test (Fin 3)) :
    layer ht a f p 0 = law ht a f p := if_pos rfl
local instance (r : ℝ) : IsUniformAddGroup (sources r) :=
  IsUniformInducing.isUniformAddGroup (sources r).subtype ⟨rfl⟩

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

theorem layer_linear (f : Probes a.width) (i : Fin 4) (p : FiniteEdge.Test (Fin 3)) (y : unitInterval) :
    Linear (fun x => layer ht a (Function.update f i x) p y) := by
  have := ChainFields.baire (a.width i)
  refine SchwingerDepth.linear (fun x => regular ht a (Function.update f i x))
    (fun x => trace ht a (Function.update f i x)) (fun x => axis ht a (Function.update f i x)) ?_ p y
  intro s _
  let t := s + a.delay
  let T := (action a t i).comp (sources (a.width i)).subtypeL
  have e (x : sources (a.width i)) :
      positions (probes a (Function.update f i x)) t =
      Function.update (positions (probes a f) t) i (T x) := by
    funext j
    by_cases h : j = i
    · subst j; rw [Function.update_self,at_position,Function.update_self]; rfl
    · rw [Function.update_of_ne h,at_position,at_position,Function.update_of_ne h]
  change Linear (fun x => (connected ht (positions (probes a (Function.update f i x)) t) : ℂ))
  simp_rw [e]
  exact entry ht T _ i

theorem layer_vary {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    {y : Z → unitInterval} (k : Continuous y)
    {p : Z → FiniteEdge.Test (Fin 3)} (h : Continuous p) (S : Finset (Fin 4))
    (f : Z → Probes a.width) (c : Continuous f)
    (b : ∀ i ∉ S, ∀ z w, f z i = f w i) :
    Continuous (fun z => layer ht a (f z) (p z) (y z)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have q : f = fun _ => f z := by funext w i; exact b i (by simp) w z
    rw [q]
    exact ((SchwingerDepth.jointly (regular ht a (f z)) (trace ht a (f z))).comp
      (h.prodMk k)).continuousAt
  | @insert i S _ ih =>
    let F := fun (x : sources (a.width i)) (z : Z) => layer ht a (Function.update (f z) i x) (p z) (y z)
    have l (z : Z) : Linear (fun x => F x z) := layer_linear ht a (f z) i (p z) (y z)
    have u (x : sources (a.width i)) : Continuous (F x) := by
      refine ih (fun z => Function.update (f z) i x) (c.update i continuous_const) ?_
      intro j hj z w
      by_cases k : j = i
      · subst j; simp
      · simp only [Function.update_of_ne k]
        exact b j (by simp [k,hj]) z w
    simpa only [F,Function.update_eq_self] using
      JointFields.diagonal F l u (fun z => f z i) ((continuous_apply i).comp c)


abbrev Inputs (a : Setup) := Probes a.width × FiniteEdge.Test (Fin 3)

theorem layer_joint : Continuous (fun q : Inputs a × unitInterval =>
    layer ht a q.1.1 q.1.2 q.2) :=
  layer_vary ht a continuous_snd (continuous_snd.comp continuous_fst) Finset.univ _
    (continuous_fst.comp continuous_fst) (by simp)

theorem scale (f : Probes a.width) (c : ℝ) (p : FiniteEdge.Test (Fin 3)) (y : unitInterval) :
    layer ht a (c • f) p y = c^4 • layer ht a f p y := by
  let g : Finset (Fin 4) → Probes a.width := fun S i => if i ∈ S then c • f i else f i
  have h (S : Finset (Fin 4)) : layer ht a (g S) p y = c^S.card • layer ht a f p y := by
    induction S using Finset.induction_on with
    | empty => simp [g]
    | @insert i S q ih =>
      have e : g (insert i S) = Function.update (g S) i (c • g S i) := by
        funext j
        by_cases k : j = i
        · subst j; rw [Function.update_self]; simp [g,q]
        · rw [Function.update_of_ne k]; simp [g,k]
      obtain ⟨L,r⟩ := layer_linear ht a (g S) i p y
      have v := L.map_smul c (g S i)
      simp only [r,Function.update_eq_self] at v
      rw [e,v,ih,smul_smul,Finset.card_insert_of_notMem q,pow_succ']
  have u : g Finset.univ = c • f := by ext i; simp [g]
  simpa only [u,Finset.card_univ,Fintype.card_fin] using h Finset.univ

theorem boundary_family : MixedTesting.Family (law ht a) 4 := by
  constructor
  · simpa only [Function.comp_def,id_eq,at_zero] using
      (layer_joint ht a).comp (continuous_id.prodMk (continuous_const (y := (0:unitInterval))))
  · intro f c p _
    simpa only [at_zero] using scale ht a f c p 0

end
end FromAxioms.SchwingerParameters
