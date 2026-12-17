import FromAxioms.SignalLimit

/-!
# Wick factorization propagates through the ordered time tube

After resolving the real time in each slot, the fourth cumulant
vanishes on a horizontal real slice. Analytic uniqueness determines
its value for arbitrary ordered complex times, including Euclidean
times with unequal gaps.
-/
namespace FromAxioms.SignalTube
open Filter Topology Complex
open SignalPairs (Index pair rate fourth connected depth)
open SignalLimit (focus)
open SignalEdge (E)
open SectionDecay (Times Tests Profiles q)
open SharpAnalytic (M tube)
open TimeGaps (Points positions gaps speed)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable {t y : ℝ} {ht : Weak t} (A : Model ht)

theorem monotone {k : ℕ} {z : Points (k+1)} (h : z ∈ tube (k+1)) :
    StrictMono (fun i => -(z i).im) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  have e : (gaps 0 z i.succ).im < 0 := h i.succ
  rw [TimeGaps.next_gap,sub_im] at e
  exact neg_lt_neg (sub_neg.mp e)

theorem selected {z : Points 4} (h : z ∈ tube 4) {i j : Index} (a : i < j) :
    pair z i j ∈ tube 2 := by
  have p : (z 0).im < 0 := by
    have e : (gaps 0 z 0).im < 0 := h 0
    rwa [TimeGaps.zero_gap,sub_zero] at e
  have m := monotone h
  intro l
  change (gaps 0 (pair z i j) l).im < 0
  fin_cases l
  · change (gaps 0 (pair z i j) 0).im < 0
    rw [TimeGaps.zero_gap,sub_zero]
    exact (neg_le_neg_iff.mp (m.monotone (Fin.zero_le i))).trans_lt p
  change (gaps 0 (pair z i j) (0 : Fin 1).succ).im < 0
  rw [TimeGaps.next_gap,sub_im]
  exact sub_neg.mpr (neg_lt_neg_iff.mp (m a))

theorem projection (i j : Index) :
    Differentiable ℂ (fun z : Points 4 => pair z i j) := by
  apply differentiable_pi.mpr
  intro l
  fin_cases l
  · exact differentiable_apply i
  exact differentiable_apply j

theorem focus_pair (s : Times 4) (F : Tests 4) (r : ℝ) (i j : Index) :
    pair (focus s F r) i j = focus (pair s i j) (pair F i j) r := by
  funext l
  fin_cases l <;> rfl

theorem restrict_pair (s : Times 4) (F : Tests 4) (i j : Index) :
    q (pair s i j) (pair F i j) = pair (q s F) i j := by
  funext l
  fin_cases l <;> rfl

theorem coherent (s : Times 4) (F : Tests 4) (p : 0 < y) {i j : Index} (a : i < j) :
    M A (positions (pair s i j) (rate i j*y)) (q (pair s i j) (pair F i j)) =
    M A (pair (positions s y) i j) (pair (q s F) i j) := by
  rw [restrict_pair]
  apply TimeShift.common A (selected (TimeGaps.below s p) a)
    (TimeGaps.below _ (mul_pos (SignalPairs.positive a) p)) _
    (((speed i-rate i j/2)*y:ℝ)*I)
  intro l
  fin_cases l <;> simp [pair,positions,TimeGaps.line,speed,rate] <;> ring

theorem pair_limit (s : Times 4) (F : Tests 4) (p : 0 < y) {i j : Index} (a : i < j) :
    Tendsto (fun r => E A (pair (focus s F r) i j) (rate i j * (-(y:ℂ)*I)))
      (𝓝[>] 0) (𝓝 (M A (pair (positions s y) i j) (pair (q s F) i j))) := by
  simp_rw [focus_pair,show rate i j * (-(y:ℂ)*I) = -((rate i j*y:ℝ):ℂ)*I by
    rw [ofReal_mul]; ring,← coherent A s F p a]
  exact SignalLimit.limit A _ _ (mul_pos (SignalPairs.positive a) p)

def cumulant (g : Profiles 4) (z : Points 4) :=
  fourth (M A z g) fun i j => M A (pair z i j) (pair g i j)

theorem horizontal (a : ∀ F, connected A F = 0) (s : Times 4) (F : Tests 4) (p : 0 < y) :
    cumulant A (q s F) (positions s y) = 0 := by
  have l (i j : Index) (h : i < j) := pair_limit A s F p h
  have b : Tendsto (fun r => depth A (focus s F r) (-(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (cumulant A (q s F) (positions s y))) :=
    (((SignalLimit.limit A s F p).sub ((l 0 1 (by decide)).mul (l 2 3 (by decide)))).sub
      ((l 0 2 (by decide)).mul (l 1 3 (by decide)))).sub
      ((l 0 3 (by decide)).mul (l 1 2 (by decide)))
  exact tendsto_nhds_unique_of_eventuallyEq b tendsto_const_nhds
    (Eventually.of_forall fun r => SignalPairs.vanish A a (focus s F r) (by simpa using p))

theorem along (g : Profiles 4) : SharpLine.Along (cumulant A g) := by
  intro Z d w h
  have e (i j : Index) (a : i < j) :
      DifferentiableAt ℂ (fun u => M A (pair (Z u) i j) (pair g i j)) w :=
    (SharpAnalytic.diff A (selected h a) (pair g i j)).comp w (f := fun u => pair (Z u) i j)
      ((projection i j).comp d w)
  exact ((((SharpAnalytic.diff A h g).comp w (f := Z) (d w)).sub
    ((e 0 1 (by decide)).mul (e 2 3 (by decide)))).sub
    ((e 0 2 (by decide)).mul (e 1 3 (by decide)))).sub
    ((e 0 3 (by decide)).mul (e 1 2 (by decide)))

theorem wick (a : ∀ F, connected A F = 0) (g : Profiles 4) :
    Set.EqOn (cumulant A g) (fun _ => 0) (tube 4) := by
  refine SharpLine.horizontal (along A g) (SharpLine.const 0) one_pos fun s => ?_
  let F : Tests 4 := fun i => SliceMaps.choose (g i)
  have e : q 0 F = g := funext fun i => Subtype.ext (SliceMaps.section_choose (g i))
  have b := horizontal A a s (SharpBoost.adjusted s 0 F) one_pos
  rwa [SharpBoost.q_adjusted,e] at b

end
end FromAxioms.SignalTube
