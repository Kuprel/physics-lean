import FromAxioms.SignalIntegration
import FromAxioms.SchwingerMultitime

/-!
# Smearing the sharp field in four ordered windows

Move the whole configuration into positive Euclidean time. Three
independent complex displacements then enlarge the imaginary gaps.
The analytic connected function can be integrated over the original
fixed time box, including its faces.
-/
namespace FromAxioms.SignalWindow
open MeasureTheory Complex
open SmearFourth (Weak)
open SectionDecay (Tests Times q)
open SchwingerWindows (Window)
open SchwingerMoving (Space)
open SchwingerProfiles (Gaps)
open SchwingerMultitime (translate displaced)
open TimeGaps (Points gaps)
open SharpAnalytic (tube)
open SignalTube (cumulant)
open HeatWords (domain)
open FiniteTube (axis)
noncomputable section
variable (b : Window) (x : Space)

def box : Set (Times 4) := Set.Icc b.start (b.start+b.width)

theorem compact : IsCompact (box b) := isCompact_Icc

def spatial : Tests 4 := fun i => translate (x i) (b.f i)

def delay {E : Type*} [Add E] [Zero E] (z : Fin 3 → E) : Fin 4 → E :=
  ![0,z 0,z 0+z 1,z 0+z 1+z 2]

def origin := 1 - b.start 0

def shift (s : Gaps) : Times 4 := fun i => origin b + delay s i

def clock (u : Times 4) (z : Points 3) : Points 4 :=
  fun i => -((u i + origin b : ℝ):ℂ)*I + delay z i

theorem start {u : Times 4} (p : u ∈ box b) :
    0 < u 0 + origin b := by unfold origin; linarith [p.1 0]

theorem ordered {u : Times 4} (p : u ∈ box b) : StrictMono u :=
  fun i j a => (p.2 i).trans_lt ((b.order _ _ a).trans_le (p.1 j))

theorem step (z : Points 3) (i : Fin 3) :
    delay z i.succ = delay z i.castSucc + z i := by
  fin_cases i
  · exact (zero_add _).symm
  · rfl
  rfl

theorem inside {z : Points 3} (a : z ∈ domain (Fin 3)) {u : Times 4} (p : u ∈ box b) :
    clock b u z ∈ tube 4 := by
  intro i
  change (gaps 0 (clock b u z) i).im < 0
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [TimeGaps.zero_gap,sub_zero]
    simp [clock,delay]
    linarith [start b p]
  rw [TimeGaps.next_gap,sub_im]
  simp only [clock,step]
  simp only [add_im,mul_im,neg_im,neg_re,ofReal_re,ofReal_im,I_im,I_re,mul_one,mul_zero,
    add_zero]
  have h : (z j).im < 0 := a j
  linarith only [ordered b p (Fin.castSucc_lt_succ (i := j)),h]

theorem vertical (u : Times 4) (s : Gaps) :
    clock b u (axis s) = axis (u+shift b s) := by
  funext i
  fin_cases i <;> simp [clock,shift,delay,axis] <;> ring

theorem analytic (u : Times 4) : Differentiable ℂ (clock b u) := by
  apply differentiable_pi.mpr
  intro i
  have c (j : Fin 3) : Differentiable ℂ (fun z : Points 3 => z j) := differentiable_apply j
  have d : Differentiable ℂ (fun z : Points 3 => delay z i) := by
    fin_cases i
    · exact differentiable_const (0:ℂ)
    · exact c 0
    · exact (c 0).add (c 1)
    exact ((c 0).add (c 1)).add (c 2)
  exact (differentiable_const (-((u i + origin b : ℝ):ℂ)*I)).add d

theorem continuous : Continuous (fun p : Points 3 × Times 4 => clock b p.2 p.1) := by
  apply continuous_pi
  intro i
  have e := (continuous_apply i).comp (continuous_snd (X := Points 3) (Y := Times 4))
  have d : Continuous (fun p : Points 3 × Times 4 => delay p.1 i) := by
    fin_cases i
    · exact continuous_const
    · exact (continuous_apply 0).comp continuous_fst
    · exact ((continuous_apply 0).comp continuous_fst).add ((continuous_apply 1).comp continuous_fst)
    exact (((continuous_apply 0).comp continuous_fst).add
      ((continuous_apply 1).comp continuous_fst)).add ((continuous_apply 2).comp continuous_fst)
  exact ((continuous_ofReal.comp (e.add continuous_const)).neg.mul continuous_const).add d

def moved (s : Gaps) := TimeShift.tests (shift b s) (spatial b x)

theorem moved_apply (s : Gaps) (i : Fin 4) (r y : ℝ) :
    moved b x s i (r,y) = b.f i (r-shift b s i,y-x i) := by
  change b.f i (r-shift b s i-0,y-0-x i) = _
  rw [sub_zero,sub_zero]

theorem displacement (s : Gaps) :
    moved b x s = fun i => BulkTransport.translate (origin b,0) (displaced b x s i) := by
  funext i
  ext w
  obtain ⟨r,y⟩ := w
  rw [moved_apply]
  have e : displaced b x s i (r-origin b,y-0) =
      b.f i (r-origin b-0-delay s i,y-0-x i-0) := by
    fin_cases i
    · change b.f 0 (r-origin b-0,y-0-x 0) = b.f 0 (r-origin b-0-0,y-0-x 0-0)
      simp only [sub_zero]
    · rfl
    · rfl
    rfl
  change _ = displaced b x s i (r-origin b,y-0)
  rw [e]
  simp only [shift,sub_add_eq_sub_sub,sub_zero]

theorem bounded (s : Gaps) (i : Fin 4) : SliceIntegral.CompactTime (moved b x s i) := by
  refine ⟨|b.start i| + b.width i + |shift b s i|,
    add_nonneg (add_nonneg (abs_nonneg _) (b.pos i).le) (abs_nonneg _),fun r h y => ?_⟩
  rw [moved_apply]
  by_contra a
  obtain ⟨l,d⟩ := b.located i (r-shift b s i,y-x i) a
  change b.start i ≤ r-shift b s i at l
  change r-shift b s i ≤ b.start i+b.width i at d
  apply h.not_ge
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (b.start i),neg_le_abs (shift b s i),b.pos i]
  linarith [le_abs_self (b.start i),le_abs_self (shift b s i)]

theorem outside {u : Times 4} (p : u ∉ box b) :
    ∃ i, ∀ y : ℝ, b.f i (u i,y) = 0 := by
  by_contra! h
  choose y q using h
  exact p ⟨fun i => (b.located i (u i,y i) (q i)).1,
    fun i => (b.located i (u i,y i) (q i)).2⟩

end
end FromAxioms.SignalWindow
