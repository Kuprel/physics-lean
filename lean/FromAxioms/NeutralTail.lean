import FromAxioms.PhysicalSources
import FromAxioms.RadialDecay
import FromAxioms.EnergyCoupling

/-!
# Static observations select a nonzero massless exchange

Use the four scalar observations A23 to A26 on one pair. The physical
model relates its acceleration to the radial field, with any constant
offset and errors falling faster than every inverse power. No massless
field, pole, far-field boundary condition or inverse-square coefficient
is an input. The source and probe need not be the same.
-/
namespace FromAxioms.NeutralTail
open Filter Topology FiniteGap RadialModes RadialDecay EnergyCoupling
open VacuumCurvature (residue kernel remainder pole range_iff)
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (h : Stable B) (F : Field B) (y : E)

def rapid (f : ℝ → ℝ) :=
  ∀ n : ℕ, Tendsto (fun r => r^n * f r) atTop (𝓝 0)

def outgoing (r : ℝ) :=
  ∑ i, weight B h F y i * shape (mass B h i) r

theorem coefficient : exchange B h y (F.U 0) = inner ℝ y (residue B (F.U 0)) := by
  have eq := ((LinearMap.ker B).mem_orthogonal' _).mp (remainder B y) _
    (LinearMap.mem_ker.mpr (kernel B (F.U 0)))
  rw [inner_sub_left,sub_eq_zero] at eq
  exact (measured _ _ _ _).trans eq.symm

theorem remainder_fast :
    rapid (fun r => outgoing B h F y r - exchange B h y (F.U 0)) := by
  intro n
  rw [coefficient,← (axes B h).sum_inner_mul_inner]
  let term (i : Mode E) (r : ℝ) := r^n * (weight B h F y i * shape (mass B h i) r -
    inner ℝ y (axes B h i) * inner ℝ (axes B h i) (residue B (F.U 0)))
  have H (i) (_ : i ∈ Finset.univ) : Tendsto (term i) atTop (𝓝 0) := by
    have eq := eigen B h i
    by_cases hm : mass B h i = 0
    · rw [hm,zero_pow (by decide : 2 ≠ 0),zero_smul] at eq
      have e := ((LinearMap.ker B).mem_orthogonal _).mp (remainder B (F.U 0))
        _ (LinearMap.mem_ker.mpr eq)
      rw [inner_sub_right,sub_eq_zero] at e
      simp [term,weight,out,hm,shape,e]
    · have e := h.symmetric (axes B h i) (residue B (F.U 0))
      rw [kernel,inner_zero_right,eq,real_inner_smul_left] at e
      have zero := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hm)
      have pos : 0 < mass B h i := (Real.sqrt_nonneg _).lt_of_ne (Ne.symm hm)
      have lim := (vanishes n pos).const_mul (weight B h F y i)
      rw [mul_zero] at lim
      exact lim.congr fun r => by simp only [term,zero,mul_zero,sub_zero]; ring
  have lim := tendsto_finsetSum Finset.univ H
  simpa only [outgoing,← Finset.sum_sub_distrib,Finset.mul_sum,term,
    Finset.sum_const_zero] using lim

variable (bare : ℝ → ℝ)

/-- The source boundary value is U(0), with U equal to radius times
potential. The force relation is needed only at large separations. -/
def observes (offset : ℝ) :=
  ∃ error : ℝ → ℝ, rapid error ∧ ∀ᶠ r in atTop,
    bare r = offset + inner ℝ y (F.U r - r • F.J r) / r^2 + error r

theorem no_growth {offset : ℝ} {err : ℝ → ℝ} (fastErr : rapid err)
    (law : ∀ᶠ r in atTop,
      bare r = offset + inner ℝ y (F.U r - r • F.J r) / r^2 + err r)
    (a24 : Tendsto bare atTop (𝓝 0)) : offset = 0 ∧
    ∀ r, ∑ i, growth B h F y i * shape (-mass B h i) r = 0 := by
  have e₀ : Tendsto err atTop (𝓝 0) := by simpa using fastErr 0
  have o₀ : Tendsto (outgoing B h F y) atTop (𝓝 (exchange B h y (F.U 0))) := by
    rw [← tendsto_sub_nhds_zero_iff]
    simpa using remainder_fast B h F y 0
  let G (r : ℝ) := ∑ i, growth B h F y i * shape (-mass B h i) r
  have lim : Tendsto (fun r => G r / r^2) atTop (𝓝 (-offset)) := by
    have H := (((a24.sub e₀).sub_const offset).sub
      (o₀.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))))
    simp only [sub_zero,zero_sub] at H
    apply H.congr'
    filter_upwards [law,eventually_ge_atTop (0:ℝ)] with r he hr
    rw [he,expansion B h F y r hr]
    unfold G outgoing
    ring
  have vanish : ∀ r, G r = 0 :=
    invisible (mass B h) (growth B h F y) (fun _ => Real.sqrt_nonneg _)
      (fun i hi => by simp [growth,incoming,hi]) lim
  have bias : offset = 0 := by
    simp only [vanish,zero_div] at lim
    exact neg_eq_zero.mp (tendsto_nhds_unique lim tendsto_const_nhds)
  exact ⟨bias,vanish⟩

include h in
theorem asymptotic {offset : ℝ} (model : observes B F y bare offset)
    (a24 : Tendsto bare atTop (𝓝 0)) :
    offset = 0 ∧ rapid (fun r => r^2 * bare r - exchange B h y (F.U 0)) := by
  obtain ⟨err,fastErr,law⟩ := model
  obtain ⟨bias,vanish⟩ := no_growth B h F y bare fastErr law a24
  refine ⟨bias,fun n => ?_⟩
  have H := (remainder_fast B h F y n).add (fastErr (n+2))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [law,eventually_gt_atTop (0:ℝ)] with r he hr
  rw [he,bias,zero_add,expansion B h F y r hr.le,show ∑ i, growth B h F y i *
    shape (-mass B h i) r = 0 from vanish r,add_zero,pow_add]
  unfold outgoing
  field_simp
  ring

section Scalar
variable (contact : ℝ)
    (a23 : ∀ r > contact, 0 ≤ bare r)
    (a25 : ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
      ∀ r > R, c ≤ r ^ n * |bare r|)

theorem limit {k : ℝ} (tail : rapid (fun r => r^2 * bare r - k)) :
    Tendsto (fun r => r^2 * bare r) atTop (𝓝 k) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simpa using tail 0

include a25 in
theorem nonzero {k : ℝ} (tail : rapid (fun r => r^2 * bare r - k)) : k ≠ 0 := by
  obtain ⟨n,_,c,hc,R,hR,lower⟩ := a25
  rintro rfl
  have H := (tail n).abs
  rw [abs_zero] at H
  apply hc.not_ge (ge_of_tendsto H ?_)
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (1:ℝ)] with r hr hr₁
  have hp := hR.trans hr
  simp only [sub_zero,abs_mul,abs_of_pos (pow_pos hp _)]
  refine (lower r hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr₁.le)

include a23 a25 in
theorem positive {k : ℝ} (tail : rapid (fun r => r^2 * bare r - k)) : 0 < k := by
  refine lt_of_le_of_ne (ge_of_tendsto (limit bare tail) ?_) (Ne.symm (nonzero bare a25 tail))
  filter_upwards [eventually_gt_atTop contact] with r hr
  exact mul_nonneg (sq_nonneg _) (a23 r hr)

variable {Screen : Type*} (screened : Screen → ℝ → ℝ) (admissible : Screen → ℝ → Prop)
    (a26 : ∃ η : ℝ, 0 < η ∧ ∀ b, ∀ r > contact, admissible b r →
      η * (bare r)^2 ≤ bare r * screened b r)

include a26 in
theorem uniform {k : ℝ} (pos : 0 < k) (lim : Tendsto (fun r => r^2 * bare r) atTop (𝓝 k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ b, admissible b r → c ≤ r^2 * screened b r := by
  obtain ⟨η,hη,h⟩ := a26
  refine ⟨η * (k/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop contact,
    lim.eventually (lt_mem_nhds (show k/2 < k by linarith))] with r hr hh
  have large : k/2 < r^2 * bare r := hh
  have hx : 0 < bare r := pos_of_mul_pos_right ((half_pos pos).trans large) (sq_nonneg _)
  intro b hb
  have survive : η * bare r ≤ screened b r := by
    apply le_of_mul_le_mul_left _ hx
    exact le_trans (by apply le_of_eq; ring) (h b r hr hb)
  calc
    _ ≤ η * (r^2 * bare r) := mul_le_mul_of_nonneg_left large.le hη.le
    _ = r^2 * (η * bare r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left survive (sq_nonneg _)

include a23 a25 a26 in
theorem static_pair {offset : ℝ} (model : observes B F y bare offset)
    (a24 : Tendsto bare atTop (𝓝 0)) :
    offset = 0 ∧ 0 < exchange B h y (F.U 0) ∧
    Tendsto (fun r => r^2 * bare r) atTop (𝓝 (exchange B h y (F.U 0))) ∧
    pole B (F.U 0) ∧ pole B y ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ b, admissible b r → c ≤ r^2 * screened b r := by
  obtain ⟨bias,tail⟩ := asymptotic B h F y bare model a24
  have hp := positive bare contact a23 a25 tail
  have hl := limit bare tail
  refine ⟨bias,hp,hl,(range_iff B h _).mpr ?_,(range_iff B h _).mpr ?_,
    uniform bare contact screened admissible a26 hp hl⟩
  · intro hz
    rw [measured,hz,inner_zero_right] at hp
    exact lt_irrefl _ hp
  · intro hz
    rw [measured,hz,inner_zero_left] at hp
    exact lt_irrefl _ hp

end Scalar

section Pair
open SourceNode
variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

theorem observed_pair {offset : ℝ} (model : observes B F y (T.bare T.pair) offset)
    (a23 : A23 T) (a24 : A24 T) (a25 : A25 T) (a26 : A26 T) :
    offset = 0 ∧ 0 < exchange B h y (F.U 0) ∧
    Tendsto (fun r => r^2 * T.bare T.pair r) atTop (𝓝 (exchange B h y (F.U 0))) ∧
    pole B (F.U 0) ∧ pole B y ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ b, T.admissible T.pair b r →
      c ≤ r^2 * T.screened T.pair b r :=
  static_pair B h F y _ (clearance T) a23 a25 _ _ a26 model a24

/-- All four static observations with nonzero radii and a nonempty
screen class. The source predicates alone do not select exponent two. -/
def cube : StaticTest Unit Unit where
  pair := ()
  sourceCharge := fun _ => 0
  probeCharge := fun _ => 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius := fun _ => 1
  probeRadius := fun _ => 1
  bare := fun _ r => (r^3)⁻¹
  screened := fun _ _ r => (r^3)⁻¹
  admissible := fun _ _ _ => True

theorem inverse_cube : A23 cube ∧ A24 cube ∧ A25 cube ∧ A26 cube ∧
    Tendsto (fun r => r^2 * cube.bare cube.pair r) atTop (𝓝 0) := by
  refine ⟨?_,?_,⟨3,by decide,1,one_pos,1,one_pos,?_⟩,⟨1,one_pos,?_⟩,?_⟩
  · intro r hr
    norm_num [clearance,cube] at hr
    have : 0 < r := by linarith
    change 0 ≤ (r^3)⁻¹
    positivity
  · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))
  · intro r hr
    have hp : 0 < r := by linarith
    change 1 ≤ r^3 * |(r^3)⁻¹|
    rw [abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity)]
  · intro b r _ _
    simp [cube,sq]
  · apply (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change r⁻¹ = r^2 * (r^3)⁻¹
    field_simp

end Pair
end
end FromAxioms.NeutralTail
