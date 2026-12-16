import FromAxioms.MovingChains

/-!
# A nonzero connected distribution with four independent positions

The first field is reflected and the three others form a packet.
Subtract all three pair contractions before testing the spatial
translations and the relative real time jointly. Compact product tests
detect a nonzero continuous time amplitude at zero displacement.
-/
namespace FromAxioms.ConnectedSpace
open Filter Topology MeasureTheory
open FiniteIdentity (Distribution)
open ChainFields (sources)
open BulkDistribution (Φ)
open BulkState (state)
open ScalarTransfer (Model)
open FieldProducts (ket Packet)
open ScalarHamiltonian (realTime)
open SmoothExcitation (source)
open SmearFourth (Weak)
open MovingChains (pack W shiftedFields)
open scoped ContDiff InnerProductSpace
noncomputable section

abbrev Index := Fin 4
abbrev Space := Index → ℝ
abbrev Time := Unit → ℝ
abbrev Test := MixedTesting.Test Index Unit
abbrev Probe := FiniteEdge.Test Unit

theorem detect {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] {F : X → ℂ} (c : Continuous F)
    (h : ∀ g : X → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • F x = 0) :
    F 0 = 0 := by
  have a := ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable h
  have k : F = fun _ => (0:ℂ) := (c.ae_eq_iff_eq volume continuous_const).mp a
  exact congrFun k 0

theorem product (p : Probe) (k : HasCompactSupport (fun y => p y))
    (g : Space → ℝ) (c : ContDiff ℝ ∞ g) (a : HasCompactSupport g) :
    ∃ q : Test, ∀ x, SchwartzSlice.slice x q = g x • p := by
  let f := fun z : Space × Time => g z.1 • p z.2
  have u : ContDiff ℝ ∞ f := (c.comp contDiff_fst).smul ((p.smooth ⊤).comp contDiff_snd)
  have b : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (a.isCompact.prod k.isCompact)
    intro z hz
    change g z.1 • p z.2 ≠ 0 at hz
    exact ⟨subset_tsupport g (left_ne_zero_of_smul hz),
      subset_tsupport (fun y => p y) (right_ne_zero_of_smul hz)⟩
  refine ⟨b.toSchwartzMap u,fun x => ?_⟩
  ext y
  rw [SchwartzSlice.apply]
  rfl

theorem faithful (F : Space → Distribution Unit)
    (c : ∀ p, Continuous (fun x => F x p))
    (h : ∀ q : Test, (∫ x, F x (SchwartzSlice.slice x q)) = 0)
    (p : Probe) (k : HasCompactSupport (fun y => p y)) : F 0 p = 0 := by
  refine detect (c p) (fun g u v => ?_)
  obtain ⟨q,b⟩ := product p k g u v
  have e := h q
  simp_rw [b,ContinuousLinearMap.map_smul_of_tower] at e
  exact e

variable {t d : ℝ} (ht : Weak t) (hd : 0 < d)

abbrev Inputs (d : ℝ) := Index → sources d

def pair (i j : Index) (f : Inputs d) : ℝ :=
  state ht (Φ ht (f i).val * Φ ht (f j).val)

theorem continuous_pair (i j : Index) : Continuous (pair ht (d := d) i j) := by
  let q := fun f : Inputs d => ![(f i).val,(f j).val]
  have a : Continuous q := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_subtype_val.comp (continuous_apply i)
    · exact continuous_subtype_val.comp (continuous_apply j)
  unfold pair
  simpa only [Function.comp_def,q,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using (BulkDistribution.joint ht 2).comp a

def piece (v : List Index) := W ht () hd v [0] []

def contraction (i j k : Index) (f : Inputs d) :=
  (pair ht i j f : ℂ) • piece ht hd [k] f

def connected (f : Inputs d) : Distribution Unit :=
  piece ht hd [1,2,3] f - contraction ht hd 2 3 1 f -
    contraction ht hd 1 3 2 f - contraction ht hd 1 2 3 f

theorem terms (i j k : Index) : MixedTesting.Family (contraction ht hd i j k) 4 := by
  have a : MixedTesting.Family (piece ht hd [k]) 2 := MovingChains.family ht () hd [k] [0] []
  constructor
  · exact (Complex.continuous_ofReal.comp ((continuous_pair ht i j).comp continuous_fst)).mul a.joint
  intro f r p h
  have b : pair ht i j (r • f) = r*r*pair ht i j f := by
    unfold pair
    simp only [Pi.smul_apply,Submodule.coe_smul,map_smul,smul_mul_smul_comm,smul_eq_mul]
  simp only [contraction,smul_apply,b,a.scale f r p h,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

theorem family : MixedTesting.Family (connected ht hd) 4 := by
  have a : MixedTesting.Family (piece ht hd [1,2,3]) 4 :=
    MovingChains.family ht () hd [1,2,3] [0] []
  constructor
  · exact ((a.joint.sub (terms ht hd 2 3 1).joint).sub
      (terms ht hd 1 3 2).joint).sub (terms ht hd 1 2 3).joint
  intro f r p h
  simp only [connected,sub_apply,a.scale f r p h,
    (terms ht hd 2 3 1).scale f r p h,(terms ht hd 1 3 2).scale f r p h,
    (terms ht hd 1 2 3).scale f r p h,smul_sub]

variable {ht} (A : Model ht)

def wave (n : ℕ) (y : Time) :=
  ⟪ket A (ConnectedBoundary.packet 1),
    (realTime A).U (y ()) (ket A (ConnectedBoundary.packet n))⟫_ℂ

theorem wave_cont (n : ℕ) : Continuous (wave A n) :=
  (innerSL ℂ (ket A (ConnectedBoundary.packet 1))).continuous.comp
    (((realTime A).strong _).comp (continuous_apply ()))

theorem at_real (n : ℕ) (p : Probe) :
    ChainLaw.law ht () (ConnectedBoundary.packet n) (ConnectedBoundary.packet 1) [] p =
      ∫ y : Time, p y * wave A n y := by
  have a := (ChainLaw.characterization ht () (ConnectedBoundary.packet n)
    (ConnectedBoundary.packet 1) [] A _).mpr rfl
  have b := (a.2.2 p).2.1
  have v : Tendsto (ChainBoundary.readout A () (ConnectedBoundary.packet n)
      (ConnectedBoundary.packet 1) [] p) atTop (𝓝 (∫ y : Time, p y * wave A n y)) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique b v

theorem equal_packet {m : Packet} {n : ℕ} (a : m.length = n)
    (b : ∀ i, m.f i = source) : m = ConnectedBoundary.packet n := by
  subst n
  cases m with
  | mk n f h =>
    have e : f = fun _ => source := funext b
    subst f
    rfl

variable {hd} (f : sources d) (hf : f.val = source)

include hf in
theorem packed (l : List Index) :
    (pack (fun _ => f) l).val = ConnectedBoundary.packet l.length := by
  induction l with
  | nil => exact equal_packet rfl (fun i => Fin.elim0 i)
  | cons i l ih =>
    change PacketJoin.append (ChainFields.single f) (pack (fun _ => f) l).val = _
    rw [ih]
    refine equal_packet (show 1+l.length = l.length+1 from Nat.add_comm _ _) ?_
    intro j
    change Fin (1+l.length) at j
    change Fin.append (fun _ : Fin 1 => f.val) (fun _ : Fin l.length => source) j = _
    induction j using Fin.addCases with
    | left k => rw [Fin.append_left,hf]
    | right k => rw [Fin.append_right]

def signal (y : Time) := ConnectedBoundary.amplitude A (y ())

theorem signal_cont : Continuous (signal A) :=
  (HeatBoundary.continuous _ _ _ _).comp (Complex.continuous_ofReal.comp (continuous_apply ()))

theorem signal_eq (y : Time) :
    signal A y = wave A 3 y - (3 * (state ht (Φ ht source * Φ ht source) : ℂ)) * wave A 1 y := by
  have scale (x z : ScalarHamiltonian.K A) (r : ℂ) :
      ⟪x,r • z⟫_ℂ = r * ⟪x,z⟫_ℂ := inner_smul_right x z r
  rw [signal,ConnectedBoundary.amplitude,ScalarBoundary.W,HeatBoundary.time,
    ConnectedBoundary.cubic,map_sub,map_smul,inner_sub_right,scale]
  push_cast
  rfl

include hf in
theorem profile_value (hd : 0 < d) (l : List Index) (p : Probe) :
    piece ht hd l (fun _ => f) p = ∫ y : Time, p y * wave A l.length y := by
  change ChainLaw.law ht () (pack (fun _ => f) l).val
    (pack (fun _ : Index => f) [0]).val [] p = _
  rw [packed f hf,packed f hf]
  exact at_real A _ p

include hf in
theorem tested (hd : 0 < d) (p : Probe) (k : HasCompactSupport (fun y => p y)) :
    connected ht hd (fun _ => f) p = ∫ y : Time, p y * signal A y := by
  have a (n : ℕ) : Integrable (fun y => p y * wave A n y) :=
    (p.continuous.mul (wave_cont A n)).integrable_of_hasCompactSupport k.mul_right
  let c : ℂ := 3 * (state ht (Φ ht source * Φ ht source) : ℂ)
  have b (y : Time) : p y * signal A y = p y * wave A 3 y - c * (p y * wave A 1 y) := by
    rw [signal_eq]
    unfold c
    ring
  simp_rw [b]
  rw [integral_sub (a 3) ((a 1).const_mul c),integral_const_mul]
  simp only [connected,contraction,sub_apply,smul_apply,smul_eq_mul,profile_value A f hf hd,
    pair,hf,List.length_cons,List.length_nil,c]
  ring

variable (ht hd)

def displaced (x : Space) : Distribution Unit :=
  connected ht hd (shiftedFields id (fun _ : Index => f) x)

theorem fixed (p : Probe) : Continuous (fun x => displaced ht hd f x p) := by
  let z : Space → Inputs d × Probe := fun x => (shiftedFields id (fun _ => f) x,p)
  have c : Continuous z := (MovingChains.positions id (fun _ : Index => f)).prodMk
    (continuous_const (y := p))
  have j := (family ht hd).joint.comp c
  simpa only [Function.comp_def,z,displaced] using j

theorem origin : displaced ht hd f 0 = connected ht hd (fun _ => f) := by
  have e : shiftedFields id (fun _ : Index => f) 0 = (fun _ => f) := by
    funext i
    apply Subtype.ext
    ext z
    exact congrArg f.val (sub_zero z)
  rw [displaced,e]

include hf in
theorem nonzero (q : ConnectedBoundary.cumulant ht source (PlaneReflection.reflect source) < 0) :
    ∃ L : Test →L[ℂ] ℂ, L ≠ 0 ∧ ∀ p : Test,
      Integrable (fun x => displaced ht hd f x (SchwartzSlice.slice x p)) ∧
      L p = ∫ x, displaced ht hd f x (SchwartzSlice.slice x p) := by
  have c := MovingChains.positions id (fun _ : Index => f)
  have s := MovingChains.slow id (fun _ : Index => f)
  obtain ⟨L,a⟩ := MixedTesting.distribution (family ht hd) c s
  refine ⟨L,?_,fun p => ⟨MixedTesting.finite (family ht hd) c s p,a p⟩⟩
  intro h
  have u : ∀ p : Test, (∫ x, displaced ht hd f x (SchwartzSlice.slice x p)) = 0 :=
    fun p => (a p).symm.trans (by rw [h]; rfl)
  let B := ScalarTransfer.build ht
  have b : signal B 0 = 0 := by
    refine detect (signal_cont B) (fun g v w => ?_)
    have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := w.comp_left rfl
    have vg : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let p : Probe := hg.toSchwartzMap vg
    have j := faithful _ (fixed ht hd f) u p hg
    rw [origin,tested B f hf hd p hg] at j
    simp only [Complex.real_smul]
    exact j
  change ConnectedBoundary.amplitude B ((0:ℝ) : ℂ) = 0 at b
  rw [Complex.ofReal_zero,ConnectedBoundary.origin,Complex.ofReal_eq_zero] at b
  exact q.ne b

open ScalarHamiltonian (H vacuum)

/-- The nonzero connected functional and the gap use the same limiting
state and the same weak positive quartic coupling. The tests are joint in
four spatial displacements and one time gap between the two packets. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
    let A := ScalarTransfer.build ht
    IsSelfAdjoint (H A) ∧ Stone.generator (realTime A) = H A ∧
    (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
    ∃ (d : ℝ) (hd : 0 < d) (f : sources d), f.val = source ∧
      ∃ L : Test →L[ℂ] ℂ, L ≠ 0 ∧ ∀ p : Test,
        Integrable (fun x => displaced ht hd f x (SchwartzSlice.slice x p)) ∧
        L p = ∫ x, displaced ht hd f x (SchwartzSlice.slice x p) := by
  obtain ⟨ε,e,a⟩ := ConnectedBoundary.strict
  obtain ⟨n,b⟩ := SmoothExcitation.slab
  let d : ℝ := n+1
  have hd : 0 < d := by unfold d; positivity
  let f : sources d := ⟨source,by
    intro z h
    by_contra q
    exact h ⟨(b z q).1,(b z q).2.trans (le_add_of_nonneg_right zero_le_one)⟩⟩
  refine ⟨ε,e,fun t ht => ?_⟩
  obtain ⟨h,q⟩ := a t ht
  let B := ScalarTransfer.build h
  exact ⟨h,HeatGenerator.self_adjoint (ScalarHamiltonian.flow B),ScalarHamiltonian.generates B,
    ScalarHamiltonian.only_vacuum B,(ScalarHamiltonian.gap B).2.2,d,hd,f,rfl,
    nonzero h hd f rfl q⟩

end
end FromAxioms.ConnectedSpace
