import FromAxioms.SliceChain
import FromAxioms.VectorTube
import FromAxioms.FiniteIdentity

/-!
# Holomorphic sharp-field vectors

The Hilbert-space limit is independent of the constants used to
bound the profiles. At positive imaginary depths it agrees with the
vector of the corresponding product of Euclidean time slices.
-/
namespace FromAxioms.SliceTube
open Filter Topology SliceChain
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open SliceLift (ket)
open HeatWords (domain)
open TwoTimeLimit (height height_pos height_ge)
open FiniteTube (axis)
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] {t : ℝ} {ht : Weak t} (A : Model ht)

omit [Fintype ι] in
theorem radius (w : Word ι) : ∃ R : ℝ, Sized R w := by
  induction w with
  | nil => exact ⟨0,by simp [Sized]⟩
  | cons a w ih =>
    obtain ⟨R,b⟩ := ih
    refine ⟨max ‖SliceSections.sectionAt 0 a.2‖ R,fun i h => ?_⟩
    rcases List.mem_cons.mp h with e|m
    · subst i
      exact le_max_left _ _
    exact (show ‖SliceSections.sectionAt 0 i.2‖ ≤ R from b i m).trans (le_max_right _ _)

def euclidean (w : Word ι) (s : ι → ℝ) := ket A (assemble ht s w)

omit [Fintype ι] in
theorem on_axis (w : Word ι) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Tendsto (fun n => vector A w n (axis s)) atTop (𝓝 (euclidean A w s)) := by
  obtain ⟨R,h⟩ := radius w
  obtain ⟨C,M,d,_,_,u⟩ := rapid (ι := ι) A R w.length 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_nhds (x := C*TubeGrowth.cost M d 0)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  apply (le_div_iff₀' (height_pos n)).mpr
  simpa only [euclidean,zero_add,one_mul,pow_one] using u w rfl h 0 n s hs

theorem family (R : ℝ) (l : ℕ) : ∃ d : ℕ, ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧
    ∀ (w : Word ι), w.length = l → Sized R w →
      VectorTube.Family (vector A w) (euclidean A w) (l+1) d (4^l) C M := by
  obtain ⟨C,M,d,c,m,z⟩ := rapid (ι := ι) A R l (l+1)
  refine ⟨d,C,M,c,m,fun w h p => ⟨Nat.succ_pos _,analytic A w,continuous A w,
    ⟨one_le_pow₀ (by norm_num),fun n x => ?_⟩,c,m,fun k n s hs => ?_⟩⟩
  · simpa only [h] using SliceChain.bound A w n x
  apply (le_div_iff₀' (pow_pos (height_pos _) _)).mpr
  rw [ChainTube.power,← pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (height_ge n)
    (Nat.mul_le_mul_left _ (Nat.le_succ k))) (norm_nonneg _)).trans (z w h p k n s hs)

def V (w : Word ι) : (ι → ℂ) → K A := VectorTube.value (vector A w)

theorem holomorphic (w : Word ι) : DifferentiableOn ℂ (V A w) (domain ι) := by
  obtain ⟨R,r⟩ := radius w
  obtain ⟨_,_,_,_,_,a⟩ := family (ι := ι) A R w.length
  exact VectorTube.analytic (a w rfl r)

theorem converges (w : Word ι) {z : ι → ℂ} (hz : z ∈ domain ι) :
    Tendsto (fun n => vector A w n z) atTop (𝓝 (V A w z)) := by
  obtain ⟨R,r⟩ := radius w
  obtain ⟨_,_,_,_,_,a⟩ := family (ι := ι) A R w.length
  exact VectorTube.converges (a w rfl r) hz

omit [Fintype ι] in
theorem axis_mem {s : ι → ℝ} (hs : ∀ i, 0 < s i) : axis s ∈ domain ι := by
  intro i
  change (axis s i).im < 0
  simpa [axis] using hs i

theorem identify (w : Word ι) (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    V A w (axis s) = euclidean A w s :=
  tendsto_nhds_unique (converges A w (axis_mem hs)) (on_axis A w s fun i => (hs i).le)

theorem growth (R : ℝ) (l : ℕ) :
    ∃ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Word ι), w.length = l → Sized R w →
      VectorTube.Bound (V A w) d B := by
  obtain ⟨d,C,M,c,m,a⟩ := family (ι := ι) A R l
  let b := VectorTube.total (l+1) d (4^l) C M + 4^l
  refine ⟨d,max b 0,le_max_right _ _,fun w h p z y hy u q => ?_⟩
  exact ((VectorTube.growth (a w h p)).2 z y hy u q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W U : (ι → ℂ) → E} (a : DifferentiableOn ℂ W (domain ι))
    (b : DifferentiableOn ℂ U (domain ι))
    (e : ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = U (axis s)) :
    Set.EqOn W U (domain ι) := by
  intro z p
  apply ext_inner_left ℂ
  intro x
  exact FiniteIdentity.identity ((innerSL ℂ x).differentiable.comp_differentiableOn a)
    ((innerSL ℂ x).differentiable.comp_differentiableOn b)
    (fun s hs => congrArg (innerSL ℂ x) (e s hs)) p

theorem empty {z : ι → ℂ} (hz : z ∈ domain ι) :
    V A [] z = ScalarHamiltonian.vacuum A := by
  exact tendsto_nhds_unique (converges A [] hz) tendsto_const_nhds

end
end FromAxioms.SliceTube
