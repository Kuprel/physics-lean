import CheckEquivariance
import CheckLoss

/-!
# A reflected measurement at the native lattice sites

Resolve the public probe into real and imaginary parts and identify
the exact lattice positions and reflection used by the block kernel.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

open YangMills.PerturbativeMatching YangMills.Wilson Mirror Reflected
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : YM.Family g.core}

theorem time_reflection {l : ℕ+} :
    reversal g l = motion g.core (YM.Signed.mirror YangMills.timeAxis) 0 := by
  have a (x : YangMills.Site l) :
      YM.Lattice.affine (YM.Signed.mirror YangMills.timeAxis) 0 x = timeMirror x := by
    funext i
    by_cases b : i = YangMills.timeAxis
    · subst i
      simp [YM.Lattice.affine,YM.Signed.act,YM.Signed.mirror,timeMirror]
    simp [YM.Lattice.affine,YM.Signed.act,YM.Signed.mirror,timeMirror,b,Ne.symm b]
  apply ContinuousMap.ext
  intro U
  funext e
  obtain ⟨x,i⟩ := e
  change timeMirrorLinks U (x,i) =
    (Step.rotate (posDir i) (YM.Signed.mirror YangMills.timeAxis)).read U
      (YM.Lattice.affine (YM.Signed.mirror YangMills.timeAxis) 0 x)
  rw [a]
  by_cases b : i = YangMills.timeAxis
  · subst i
    rfl
  simp [posDir,Step.rotate,YM.Signed.mirror,Step.read,Step.used,timeMirrorLinks,b,Ne.symm b]

theorem action_weight (u : C.Makes) (N p : ℕ) :
    density (action g (C.side N p) (C.beta N p)) = weight u.wilson N p N le_rfl := by
  ext U
  rw [Mirror.weight]
  change _ = (C.path.rep N p N).eval U
  rw [(u.wilson.starts N p).2]
  change _ = Real.exp (-C.beta N p * YM.Wilson.energy (G:=g.core) U)
  apply congrArg Real.exp
  apply congrArg (fun y : ℝ => -C.beta N p * y)
  apply Finset.sum_congr rfl
  intro i _
  exact face_eq (G:=g.core) (c:=C.side N p) i U

def tick (i : ℕ) : Cover := fun j => if j = YangMills.timeAxis then i+1 else 0

variable (C) (N p i : ℕ)
theorem tick_eq : node (wilsonFamily C) (symmetric (wilsonFamily C)) N p
    (WilsonTime.along 1 + WilsonTime.along ((1:ℝ)*i)) = place C.S p N (tick i) := by
  funext j
  by_cases h : j = YangMills.timeAxis
  · subst j
    simp [node,symmetric,place,tick,WilsonTime.along,YangMills.timeAxis,wrap,wilsonFamily,add_comm]
    rw [if_neg (not_lt.mpr (by positivity)),← Nat.cast_add_one,← Nat.cast_mul,round_natCast]
    change (↑((↑((C.S.denominator N).val * (i+1)) : ℤ)) : Per (C.side N p)) =
      ↑(C.S.denominator N).val * (↑i+1)
    push_cast
    rfl
  · have h' : j ≠ 3 := h
    simp [node,symmetric,place,tick,WilsonTime.along,h,h',wrap,wilsonFamily]
    exact Int.cast_zero

variable {C} {B : Maxwell.Reference g}
  (D : WilsonData B (wilsonFamily C)) {d : ℕ} (v : C.label d)

def readingWord : Raw (wilsonFamily C) := [(WilsonTime.along 1,⟨d,v⟩)]

def rawDelta (L : ℂ →L[ℝ] ℝ) :=
  atSite N p v L (tick (i+1)) - atSite N p v L (tick i)

theorem single_entry (U : Config g.core (C.side N p)) :
    value (wilsonFamily C) (symmetric (wilsonFamily C)) N p (orbit (readingWord v) 1 i) U =
      C.O N p v (place C.S p N (tick i)) U := by
  simp only [value,orbit,shift,Reflected.move,Nat.cast_one,readingWord,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,tick_eq]
  rfl

theorem read_delta :
    let F := insertionDelta D N p 1 i (readingWord v)
    WilsonResampling.realPart F = rawDelta N p i v Complex.reCLM ∧ WilsonResampling.imagPart F = rawDelta N p i v Complex.imCLM := by
  intro F
  have e (U : Config g.core (C.side N p)) : F U =
      C.O N p v (place C.S p N (tick (i+1))) U - C.O N p v (place C.S p N (tick i)) U := by
    exact congrArg₂ (· - ·) (single_entry N p (i+1) v U) (single_entry N p i v U)
  constructor
  · exact ContinuousMap.ext (fun U => congrArg Complex.re (e U))
  · exact ContinuousMap.ext (fun U => congrArg Complex.im (e U))

def reflectMap (G : Gauge) (l : Side) :=
  motion G (c:=l) (YM.Signed.mirror YangMills.timeAxis) 0

theorem half_pair {l : ℕ+} (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β : ℝ) {q : ℕ} (a : l.val = 2*q)
    (F : C(Configuration g l,ℝ)) (e : Uses (front l q ∪ walls l q) F) :
    let μ := productLaw l ν
    let H := density (action g l β)
    let V := covariance μ H (density_pos _)
    let P := resample μ H (density_pos _) (front l q)
    V.pair (P F) (P F) = V.pair F (F.comp (reversal g l)) := by
  intro μ H V P
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have b : ∀ x : C(Configuration g l,ℝ), mean μ H (x.comp (reversal g l)) = mean μ H x :=
    tilt_invariant _ _ _ (reversal_prior ν l) (weight_reversed β)
  have k : Uses (front l q)ᶜ (F.comp (reversal g l)) :=
    fun _ _ r => e _ _ (reversed_uses a r)
  have t := reflected_variance μ H (density_pos _) (front_local a g β) (outside l q)
    (fixed_walls a) twice_links b e k
  change _ = mean μ H (F * F.comp (reversal g l)) - mean μ H F * mean μ H (F.comp (reversal g l))
  rw [b,← sq,t,add_sub_cancel_right]

variable (u : C.Makes)

def pairAt (N p : ℕ) (F : C(Config g.core (C.side N p),ℝ)) :=
  (state u.wilson N p N le_rfl).variance.pair F (F.comp (reflectMap g.core (C.side N p)))

def coreProb (g : GaugeGroup) : Measure g.image := g.core.probHaar

local instance (g : GaugeGroup) : IsProbabilityMeasure (coreProb g) :=
  g.core.probHaar_isProbability

local instance (g : GaugeGroup) : (coreProb g).IsHaarMeasure := g.core.probHaar_isHaar

theorem native_half {q : ℕ} (a : (C.side N p).val = 2*q)
    (F : C(Config g.core (C.side N p),ℝ)) (e : Uses (front (C.side N p) q ∪ walls _ q) F) :
    let μ := productLaw (C.side N p) (coreProb g)
    let H := density (action g (C.side N p) (C.beta N p))
    let V := covariance μ H (density_pos _)
    let P := resample μ H (density_pos _) (front (C.side N p) q)
    V.pair (P F) (P F) = pairAt u N p F := by
  intro μ H V P
  refine (half_pair (g:=g) (coreProb g) (C.beta N p) a F e).trans ?_
  rw [time_reflection]
  have t := action_weight u N p
  change mean μ H _ - mean μ H _ * mean μ H _ = _
  unfold H
  rw [t]
  rfl

def nativeReading :=
  pairAt u N p (rawDelta N p i v Complex.reCLM) +
    pairAt u N p (rawDelta N p i v Complex.imCLM)

theorem native_reading (t : WilsonTrajectory B (wilsonFamily C))
    (e : Visible (wilsonFamily C) (readingWord v) 1 p N)
    (b : i ≤ horizon (wilsonFamily C) 1 p) :
    measured D id 1 (readingWord v) (p,N) i = nativeReading N p i v u := by
  let q := half (wilsonFamily C) N p
  let l := C.side N p
  let A := front l q ∪ walls l q
  let F := insertionDelta D N p 1 i (readingWord v)
  have w (U V : Configuration g l) (r : EqOn U V A) : F U = F V := by
    have d := r.mono (show front l q ⊆ A from subset_union_left)
    exact congrArg₂ (· - ·) (front_visible e (i+1) (by omega) U V d)
      (front_visible e i (by omega) U V d)
  have a : l.val = 2*q := even_period t _ _
  have x : Uses A (rawDelta N p i v Complex.reCLM) := by
    rw [← (read_delta N p i D v).1]
    exact fun U V r => congrArg Complex.re (w _ _ r)
  have y : Uses A (rawDelta N p i v Complex.imCLM) := by
    rw [← (read_delta N p i D v).2]
    exact fun U V r => congrArg Complex.im (w _ _ r)
  let μ := productLaw l (coreProb g)
  let H := density (action g l (C.beta N p))
  let P := resample μ H (density_pos _) (front l q)
  let V := covariance μ H (density_pos _)
  let f := WilsonResampling.realPart F
  let k := WilsonResampling.imagPart F
  change V.pair (P f) (P f) + V.pair (P k) (P k) = _
  have df : f = rawDelta N p i v Complex.reCLM := (read_delta N p i D v).1
  have dk : k = rawDelta N p i v Complex.imCLM := (read_delta N p i D v).2
  rw [df,dk]
  exact congrArg₂ (· + ·) (native_half N p u a _ x) (native_half N p u a _ y)

theorem grade_four {K : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel K) :
    ∃ v : RawSpace (M.data.lattice.raw.width 4),
      M.data.lattice.raw.token ⟨4,v⟩ = M.data.energy := by
  obtain ⟨⟨d,x⟩,hx⟩ := M.data.lattice.raw.onto M.data.energy
  obtain ⟨_,hπ⟩ := M.data.continuum.adjoints.quotient d
  have e := hπ x
  rw [hx,Reflected.EuclideanData.energy,Reflected.EuclideanData.tensor,
    Reflected.EuclideanData.token_eq] at e
  have r : 4 = d := congrArg Sigma.fst e
  subst d
  exact ⟨x,hx⟩

theorem realize_native {H : WilsonFamily g} (e : wilsonFamily C = H)
    (D : WilsonData B H) (t : WilsonTrajectory B H)
    (n : NativeCoordinates C (e.symm ▸ D)) {z : H.Token}
    (a : ∃ x : RawSpace (D.raw.width 4), D.raw.token ⟨4,x⟩ = z) :
    ∃ v : C.label 4, ∀ (P : ℕ → ℕ) (b : ℕ × ℕ) (i : ℕ),
      Visible H [(WilsonTime.along 1,z)] 1 (P b.1) b.2 →
      i ≤ horizon H 1 (P b.1) →
      measured D P 1 [(WilsonTime.along 1,z)] b i =
        nativeReading b.2 (P b.1) i v u := by
  subst H
  obtain ⟨w,j⟩ := n
  obtain ⟨x,rfl⟩ := a
  refine ⟨(fun i => x (Fin.cast (w 4).symm i)),?_⟩
  intro P b i
  rw [show D.raw.token ⟨4,x⟩ = _ from j 4 x]
  exact native_reading b.2 (P b.1) i D _ u t

theorem matched_readout {K : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel K) :
    ∃ C : YM.Family K.val.core, wilsonFamily C = M.run.family ∧
      ∃ u : C.Makes, ∃ v : C.label 4,
      ∀ᶠ b in latticeLimit, ∀ i, i ≤ M.room b →
        M.reading b i = nativeReading b.2 (M.data.periods b.1) i v u := by
  obtain ⟨C,e,u,w⟩ := M.matching.admissible
  obtain ⟨v,b⟩ := realize_native u e M.data.lattice M.data.trajectory w (grade_four M)
  refine ⟨C,e,u,v,?_⟩
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing
    1 M.probe_future] with x h
  exact fun i a => b _ x i h a

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.action_weight
#print axioms WilsonPublicCheck.Blocking.native_reading
#print axioms WilsonPublicCheck.Blocking.grade_four
#print axioms WilsonPublicCheck.Blocking.matched_readout
