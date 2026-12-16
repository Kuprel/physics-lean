import FromAxioms.CausalDiamonds

/-!
# Product coordinates from a Cauchy time function and a timelike flow

The parameter of the complete flow need not agree with the given time
function. Every orbit reaches every time level. Strict monotonicity and
joint continuity give continuous hitting times without differentiation.
-/
namespace FromAxioms.CauchyFront
open Set Filter Topology
noncomputable section
variable {M : Type*} [TopologicalSpace M] {D : Diamonds M}

structure TimedFlow (D : Diamonds M) where
  time : M → ℝ
  cont : Continuous time
  increases : ∀ {p q}, D.I p q → time p < time q
  acts : ∀ p s t, D.line (D.line p s) t = D.line p (s+t)
  joint : Continuous fun z : M × ℝ => D.line z.1 z.2
  cauchy : ∀ p t, ∃ s, time (D.line p s) = t

namespace TimedFlow
variable (F : TimedFlow D)

abbrev Slice := {p : M // F.time p = 0}

def parameter (p : M) (t : ℝ) := Classical.choose (F.cauchy p t)
def meet (p : M) (t : ℝ) := D.line p (F.parameter p t)
theorem level (p : M) (t : ℝ) : F.time (F.meet p t) = t := Classical.choose_spec (F.cauchy p t)

theorem strict (p : M) : StrictMono (fun s => F.time (D.line p s)) :=
  fun _ _ h => F.increases (D.timelike p h)

theorem parameter_cont : Continuous fun z : M × ℝ => F.parameter z.1 z.2 := by
  have hc (s : ℝ) : Continuous (fun z : M × ℝ => F.time (D.line z.1 s)) :=
    F.cont.comp (F.joint.comp (continuous_fst.prodMk continuous_const))
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have e : F.time (D.line z.1 a) < z.2 := ((F.strict z.1) ha).trans_eq (F.level _ _)
    filter_upwards [(hc a).continuousAt.eventually_lt continuous_snd.continuousAt e] with y hy
    exact (F.strict y.1).lt_iff_lt.mp (lt_of_lt_of_eq hy (F.level _ _).symm)
  · intro b hb
    have e : z.2 < F.time (D.line z.1 b) := lt_of_eq_of_lt (F.level _ _).symm ((F.strict z.1) hb)
    filter_upwards [continuous_snd.continuousAt.eventually_lt (hc b).continuousAt e] with y hy
    exact (F.strict y.1).lt_iff_lt.mp (lt_of_eq_of_lt (F.level _ _) hy)

theorem continuous_meet : Continuous fun z : M × ℝ => F.meet z.1 z.2 :=
  F.joint.comp (continuous_fst.prodMk F.parameter_cont)

theorem twice (p : M) (t : ℝ) : F.meet (F.meet p t) (F.time p) = p := by
  have he := F.level (F.meet p t) (F.time p)
  unfold meet at he ⊢
  rw [F.acts] at he
  rw [F.acts]
  have eq := (F.strict p).injective (he.trans (congrArg F.time (D.base p).symm))
  rw [eq,D.base]

def split : M ≃ₜ Event F.Slice where
  toFun p := (⟨F.meet p 0,F.level p 0⟩,F.time p)
  invFun z := F.meet z.1.val z.2
  left_inv p := F.twice p 0
  right_inv := by
    rintro ⟨⟨p,hp⟩,t⟩
    apply Prod.ext
    · apply Subtype.ext
      change F.meet (F.meet p t) 0 = p
      rw [← hp,F.twice]
    · exact F.level _ _
  continuous_toFun := ((F.continuous_meet.comp (continuous_id.prodMk continuous_const)).subtype_mk
    (fun p => F.level p 0)).prodMk F.cont
  continuous_invFun := F.continuous_meet.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

def causality [T2Space M] : Causality F.Slice where
  J p q := D.J (F.split.symm p) (F.split.symm q)
  I p q := D.I (F.split.symm p) (F.split.symm q)
  closed := D.closed.preimage
    ((F.split.symm.continuous.comp continuous_fst).prodMk (F.split.symm.continuous.comp continuous_snd))
  openFuture p := (D.future _).preimage F.split.symm.continuous
  refl _ := D.refl _
  causal h := D.causal h
  time := by
    intro p q h
    have e : F.time (F.meet p.1.val p.2) < F.time (F.meet q.1.val q.2) := F.increases h
    rwa [F.level,F.level] at e
  vertical := by
    intro x s t h
    have e : F.time (F.meet x.val s) < F.time (F.meet x.val t) := by rwa [F.level,F.level]
    exact D.timelike _ ((F.strict _).lt_iff_lt.mp e)
  push h k := D.push h k
end TimedFlow
end
end FromAxioms.CauchyFront
