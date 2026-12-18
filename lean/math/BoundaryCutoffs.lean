import math.BoundaryReadings

/-!
# Simultaneous finite cutoffs and the sign of the central charge

A lattice calculation and a spectral sum have independent cutoffs.
Agreement as both cutoffs increase forces convergence of the spectral
sum. This excludes the zero assigned by a totalized divergent series.

For the sign argument only the real, equal-temperature cycle is needed.
At zero charge all shifted levels have to vanish. Any excited level
therefore forces strict positivity of the central charge.
-/

noncomputable section
namespace Theory.BoundaryReadings
open Filter Topology Real ModularSpectrum

variable {ι : Type*}

/-- The two finite calculations agree uniformly beyond some cutoffs.
No order of enumeration of the states is required. -/
def commonCutoff (v : ℕ → ℂ) (a : ι → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (S : Finset ι), ∀ n ≥ N, ∀ F ⊇ S,
    dist (v n) (∑ i ∈ F, a i) < ε

theorem commonCutoff_iff {v : ℕ → ℂ} {a : ι → ℂ} :
    commonCutoff v a ↔ Summable a ∧ Tendsto v atTop (𝓝 (∑' i, a i)) := by
  classical
  let sums : Finset ι → ℂ := fun F => ∑ i ∈ F, a i
  constructor
  · intro h
    have c : CauchySeq sums := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,S,close⟩ := h (ε/2) (half_pos hε)
      refine ⟨S,fun F hF E hE => ?_⟩
      have x : dist (v N) (sums F) < ε/2 := close N le_rfl F hF
      have y : dist (v N) (sums E) < ε/2 := close N le_rfl E hE
      exact (dist_triangle_right _ _ (v N)).trans_lt (by linarith [dist_comm (sums F) (v N),dist_comm (sums E) (v N)])
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete c
    have hs : HasSum a w := hw
    refine ⟨hs.summable,?_⟩
    rw [hs.tsum_eq]
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,S,close⟩ := h (ε/2) (half_pos hε)
    obtain ⟨F,hF⟩ := Metric.tendsto_atTop.mp hw (ε/2) (half_pos hε)
    refine ⟨N,fun n hn => ?_⟩
    have x : dist (v n) (sums (S ∪ F)) < ε/2 := close n hn _ Finset.subset_union_left
    exact (dist_triangle _ (sums (S ∪ F)) _).trans_lt
      ((add_lt_add x (hF _ Finset.subset_union_right)).trans_eq (add_halves ε))
  · rintro ⟨ha,hv⟩ ε hε
    have hs : Tendsto sums atTop (𝓝 (∑' i, a i)) := ha.hasSum
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv (ε/2) (half_pos hε)
    obtain ⟨S,hS⟩ := Metric.tendsto_atTop.mp hs (ε/2) (half_pos hε)
    refine ⟨N,S,fun n hn F hF => ?_⟩
    exact (dist_triangle_right _ _ (∑' i, a i)).trans_lt
      ((add_lt_add (hN n hn) (hS F hF)).trans_eq (add_halves ε))

variable {T : Data ι} {c : ℝ}

def regularization (T : Data ι) (b d : ℂ) : Prop :=
  commonCutoff (fun n => lattice n (T.W n) b d)
    (fun i => Complex.exp (-b * (T.left i) - d * (T.right i)))

theorem regularization_iff {b d : ℂ} :
    regularization T b d ↔
      (Summable fun i => Complex.exp (-b * (T.left i) - d * (T.right i))) ∧
      Tendsto (fun n => lattice n (T.W n) b d) atTop (𝓝 (trace T b d)) :=
  commonCutoff_iff

theorem real_summable {b d : ℝ} (h : regularization T b d) :
    Summable (weight T.left T.right b d) := by
  apply (regularization_iff.mp h).1.norm.congr
  intro i
  simp [weight,Complex.norm_exp,Complex.mul_re]

theorem regulated_nonzero (h : regularization T 1 1) :
    ¬ Tendsto (fun n => lattice n (T.W n) 1 1) atTop (𝓝 0) := by
  intro hz
  have hc : regularization T ((1:ℝ):ℂ) ((1:ℝ):ℂ) := by simpa using h
  have pos := (positive_iff_summable T.left T.right T.vac 1 1).mpr (real_summable hc)
  have lim := (regularization_iff.mp hc).2
  rw [real_trace] at lim
  have e := tendsto_nhds_unique lim (by simpa using hz)
  exact pos.ne' (Complex.ofReal_eq_zero.mp e)

/-- With the floor and cycle comparison, simultaneous convergence is
equivalent to the ordinary lattice limit plus one nonzero reading. -/
theorem regulation_iff {l : ℝ} (floor : ∀ i, l ≤ T.left i ∧ l ≤ T.right i)
    (rule : ∀ n, localRule (T.W n)) :
    (∀ b d : ℂ, 0 < b.re → 0 < d.re → regularization T b d) ↔
      (¬ Tendsto (fun n => lattice n (T.W n) 1 1) atTop (𝓝 0)) ∧
      (∀ b d : ℂ, 0 < b.re → 0 < d.re →
        Tendsto (fun n => lattice n (T.W n) b d) atTop (𝓝 (trace T b d))) := by
  constructor
  · intro h
    exact ⟨regulated_nonzero (h 1 1 one_pos one_pos),
      fun b d hb hd => (regularization_iff.mp (h b d hb hd)).2⟩
  · rintro ⟨detected,limit⟩
    have hot := thermal_of_cycle (cycle_of_limit rule limit)
    have nonzero : partition T.left T.right 1 1 ≠ 0 := by
      intro hz
      have eq := limit ((1:ℝ):ℂ) ((1:ℝ):ℂ) one_pos one_pos
      rw [real_trace,hz,Complex.ofReal_zero] at eq
      exact detected eq
    have finite := all_temperatures T.vac floor hot nonzero
    exact fun b d hb hd => regularization_iff.mpr ⟨summable_complex hb hd finite,limit b d hb hd⟩

/-- At two dual temperatures, nonnegative energies would make every
weight decrease. Equality of the sums forces equality at every level. -/
theorem zero_of_nonneg {p q : ι → ℝ}
    (h : ∀ i, 0 ≤ p i ∧ 0 ≤ q i)
    (finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d))
    (cycle : partition p q 1 1 = partition p q (dual 1) (dual 1)) :
    ∀ i, p i = 0 ∧ q i = 0 := by
  have ht : 1 < dual 1 := by
    rw [dual,div_one]
    nlinarith [Real.pi_gt_three]
  have hp := one_pos.trans ht
  have weak : weight p q (dual 1) (dual 1) ≤ weight p q 1 1 := by
    intro i
    simp only [weight,exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (add_nonneg (h i).1 (h i).2)]
  intro i
  have hn : p i + q i ≤ 0 := by
    by_contra! pos
    have strict : weight p q (dual 1) (dual 1) i < weight p q 1 1 i := by
      simp only [weight,exp_lt_exp]
      nlinarith [mul_pos (sub_pos.mpr ht) pos]
    exact cycle.not_gt ((finite _ _ hp hp).tsum_lt_tsum weak strict (finite _ _ one_pos one_pos))
  constructor <;> linarith [(h i).1,(h i).2]

theorem central_charge {p q : ι → ℝ} (vac : ι)
    (floor : ∀ i, -c/24 ≤ p i ∧ -c/24 ≤ q i)
    (finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d))
    (cycle : partition p q 1 1 = partition p q (dual 1) (dual 1)) :
    0 < c ∨ (c = 0 ∧ ∀ i, p i = 0 ∧ q i = 0) := by
  rcases lt_or_ge 0 c with pos|nonpos
  · exact Or.inl pos
  have h (i : ι) : 0 ≤ p i ∧ 0 ≤ q i := by
    constructor <;> linarith [(floor i).1,(floor i).2]
  have zero := zero_of_nonneg h finite cycle
  exact Or.inr ⟨by linarith [(floor vac).1,(zero vac).1],zero⟩

theorem central_charge_of_excitation {p q : ι → ℝ} (vac : ι)
    (floor : ∀ i, -c/24 ≤ p i ∧ -c/24 ≤ q i)
    (finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d))
    (cycle : partition p q 1 1 = partition p q (dual 1) (dual 1))
    (excited : ∃ i, 0 < p i + q i + c/12) : 0 < c := by
  rcases central_charge vac floor finite cycle with pos|⟨e,h⟩
  · exact pos
  obtain ⟨i,hi⟩ := excited
  linarith [(h i).1,(h i).2]

theorem geometric_charge {L G : ℝ} (hL : 0 < L) (hG : 0 < G) :
    0 < Holography.brownHenneaux L G := by
  unfold Holography.brownHenneaux
  positivity


/-- A partition function with the stated floor and vacuum has positive
central charge exactly when it has levels above the vacuum. -/
theorem charge_iff_excited {p q : ι → ℝ} (vac : ι)
    (floor : ∀ i, -c/24 ≤ p i ∧ -c/24 ≤ q i)
    (ground : p vac = -c/24 ∧ q vac = -c/24)
    (finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d))
    (cycle : ∀ b d, 0 < b → 0 < d → partition p q b d = partition p q (dual b) (dual d)) :
    0 < c ↔ ∃ i, 0 < p i + q i + c/12 := by
  refine ⟨fun hc => ?_,central_charge_of_excitation vac floor finite (cycle 1 1 one_pos one_pos)⟩
  let S : Spectrum ι c := ⟨p,q,hc,floor,vac,ground,finite,cycle⟩
  have := HorizonCalibration.infinite S
  by_contra! h
  have hsum : Summable (fun _ : ι => exp (c/12)) := by
    apply (finite 1 1 one_pos one_pos).congr
    intro i
    unfold weight
    exact congrArg exp (by linarith [(floor i).1,(floor i).2,h i])
  exact (exp_pos _).ne' ((summable_const_iff _).mp hsum)

theorem vacuum_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  constructor <;> linarith

theorem shifted_ground {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) (c : ℝ) :
    stress c x Real.exp 0 = -c/24 ∧ stress c y Real.exp 0 = -c/24 := by
  obtain ⟨rfl,rfl⟩ := vacuum_pair hx hy h
  simp [exponential,neg_div]

end Theory.BoundaryReadings
