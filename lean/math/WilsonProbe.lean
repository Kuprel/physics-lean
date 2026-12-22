import math.WilsonRough

/-!
# A slowly varying observable

`field` is a weighted sum of plaquettes at time 0 in the directions 1 and 2, in the gauge of the
comb. Its weights ψ have finite support. When the plaquettes are close to the identity, `field` is
the sum of φ(e) ρ(link e) with φ the lattice curl of ψ, up to a quadratic error. By the bound for
currents, the change of `field` from one time slice to the next has mean square at most
(d ∑ φ(e)² + C/√b)/b (`field_energy`), with b = β/N and d the real dimension of the matrices.

`hull X M` is the maximum of ⟪ρ(h) X ρ(h)*,M⟫ over the group. It does not change when M is
conjugated by the group, and it is Lipschitz with constant ‖X‖. So `probe`, the hull of a multiple
of `field`, is a gauge invariant local observable at time 0 (`probe_regauge`).
-/

set_option autoImplicit false

namespace Theory.WilsonProbe
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCurrent Theory.WilsonComb
open Theory.WilsonRough
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## The maximum over a conjugation orbit -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N) (X : Matrix N N ℂ)

/-- The conjugates of X. -/
def orbit (h : G) : Matrix N N ℂ := R.ρ h * X * (R.ρ h)ᴴ

theorem orbit_norm (h : G) : ‖orbit R X h‖ = ‖X‖ := by
  rw [orbit,WilsonFrobenius.norm_star,norm_left]

/-- The largest inner product of M with a conjugate of X. -/
def hull (M : Matrix N N ℂ) : ℝ := ⨆ h : G, ⟪orbit R X h,M⟫_ℝ

theorem hull_bdd (M : Matrix N N ℂ) : BddAbove (Set.range fun h : G => ⟪orbit R X h,M⟫_ℝ) :=
  ⟨‖X‖ * ‖M‖,by
    rintro _ ⟨h,rfl⟩
    exact (real_inner_le_norm _ _).trans_eq (by rw [orbit_norm])⟩

theorem le_hull (M : Matrix N N ℂ) (h : G) : ⟪orbit R X h,M⟫_ℝ ≤ hull R X M :=
  le_ciSup (hull_bdd R X M) h

theorem hull_le (M M' : Matrix N N ℂ) : hull R X M ≤ hull R X M' + ‖X‖ * ‖M - M'‖ := by
  refine ciSup_le fun h => ?_
  have a := le_hull R X M' h
  have b := real_inner_le_norm (orbit R X h) (M - M')
  rw [orbit_norm,inner_sub_right] at b
  linarith only [a,b]

theorem hull_lip (M M' : Matrix N N ℂ) : |hull R X M - hull R X M'| ≤ ‖X‖ * ‖M - M'‖ := by
  have a := hull_le R X M M'
  have b := hull_le R X M' M
  rw [norm_sub_rev] at b
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem hull_cont : Continuous (hull R X) :=
  (LipschitzWith.of_le_add_mul (Real.toNNReal ‖X‖) fun M M' => by
    rw [Real.coe_toNNReal _ (norm_nonneg X),dist_eq_norm]
    exact hull_le R X M M').continuous

theorem hull_conj (g : G) (M : Matrix N N ℂ) :
    hull R X (R.ρ g * M * (R.ρ g)ᴴ) = hull R X M := by
  unfold hull
  rw [← (Equiv.mulLeft g).iSup_comp (g := fun h => ⟪orbit R X h,R.ρ g * M * (R.ρ g)ᴴ⟫_ℝ)]
  refine iSup_congr fun h => ?_
  have e : orbit R X (Equiv.mulLeft g h) = R.ρ g * orbit R X h * (R.ρ g)ᴴ := by
    simp only [orbit,Equiv.coe_mulLeft,map_mul,Matrix.conjTranspose_mul,mul_assoc]
  rw [e,WilsonFrobenius.inner_mul_right,Matrix.conjTranspose_conjTranspose,mul_assoc (R.ρ g * M),
    star_mul_self,mul_one,WilsonFrobenius.inner_mul_left,← mul_assoc,star_mul_self,one_mul]

theorem orbit_cont [IsTopologicalGroup G] : Continuous (orbit R X) := by
  have := R.cont
  unfold orbit
  fun_prop

/-- The maximum is attained, so a step in that direction raises it. -/
theorem hull_step [CompactSpace G] [IsTopologicalGroup G] (M : Matrix N N ℂ) :
    ∃ h : G, ∀ Z, hull R X M + ⟪orbit R X h,Z⟫_ℝ ≤ hull R X (M + Z) := by
  have c : Continuous fun h : G => ⟪orbit R X h,M⟫_ℝ := (orbit_cont R X).inner continuous_const
  obtain ⟨h,-,m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  refine ⟨h,fun Z => ?_⟩
  have a : hull R X M ≤ ⟪orbit R X h,M⟫_ℝ := ciSup_le fun k => m (Set.mem_univ k)
  have b := le_hull R X (M + Z) h
  rw [inner_add_right] at b
  linarith only [a,b]

/-- Finitely many conjugates of X point in all directions of the orbit. -/
theorem finite_net [CompactSpace G] [IsTopologicalGroup G] (hX : X ≠ 0) :
    ∃ J : Finset G, ∀ h, ∃ g ∈ J, ‖X‖^2 / 2 ≤ ⟪orbit R X h,orbit R X g⟫_ℝ := by
  have p : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have c := orbit_cont R X
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G => {h : G | ‖X‖^2 / 2 < ⟪orbit R X h,orbit R X g⟫_ℝ})
    (fun g => isOpen_lt continuous_const (c.inner continuous_const)) fun h _ =>
      Set.mem_iUnion.mpr ⟨h,by
        change _ < ⟪orbit R X h,orbit R X h⟫_ℝ
        rw [real_inner_self_eq_norm_sq,orbit_norm]
        have := pow_pos p 2
        linarith only [this]⟩
  refine ⟨t,fun h => ?_⟩
  obtain ⟨g,hg,k⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ h))
  exact ⟨g,hg,le_of_lt k⟩

end

/-! ## The weighted sum of plaquettes -/

/-- The plane of the axes 1 and 2. -/
def plane12 : Plane := ⟨(1,2),by decide⟩

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N) (ψ : (Axis → ℤ) → ℝ) (W : Finset (Axis → ℤ))

/-- A weighted sum of plaquettes in the directions 1 and 2, in the gauge of the comb. -/
def field (x : Cell → G) : Matrix N N ℂ :=
  ∑ v ∈ W, ψ v • R.ρ ((grid unit).face (v,plane12) (fix x))

theorem field_regauge (h : (Axis → ℤ) → G) (x : Cell → G) :
    field R ψ W (regauge h x) = R.ρ (h 0) * field R ψ W x * (R.ρ (h 0))ᴴ := by
  unfold field
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [fix_regauge,face_regauge,map_mul,map_mul,R.unitary,mul_smul_comm,smul_mul_assoc]

/-- The gauge invariant observable: the hull of a multiple of the weighted sum. -/
def probe (X : Matrix N N ℂ) (κ : ℝ) (x : Cell → G) : ℝ := hull R X (κ • field R ψ W x)

theorem probe_regauge (X : Matrix N N ℂ) (κ : ℝ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    probe R ψ W X κ (regauge h x) = probe R ψ W X κ x := by
  have e : κ • (R.ρ (h 0) * field R ψ W x * (R.ρ (h 0))ᴴ) =
      R.ρ (h 0) * (κ • field R ψ W x) * (R.ρ (h 0))ᴴ := by
    rw [mul_smul_comm,smul_mul_assoc]
  rw [probe,field_regauge,e,hull_conj,probe]

/-- One step in time replaces x by the next time slice. -/
theorem probe_later (X : Matrix N N ℂ) (κ : ℝ) (x : Cell → G) :
    probe R ψ W X κ (shift (unit 0) x) = probe R ψ W X κ (far x) :=
  (probe_regauge R ψ W X κ _ _).symm

variable [IsTopologicalGroup G]

omit [Fintype N] [DecidableEq N] in
theorem fix_cont : Continuous (fix : (Cell → G) → Cell → G) := by
  refine continuous_pi fun e => ?_
  have a : Colour G (Fin 0) :=
    { ρ := 1, cont := continuous_const, unitary := fun g => Subsingleton.elim _ _ }
  exact (fix_word (R := a) e).cont

theorem field_cont : Continuous (field (G := G) R ψ W) := by
  have := R.cont
  have := fix_cont (G := G)
  refine continuous_finsetSum _ fun v _ => ?_
  have := face_cont (G := G) (v,plane12)
  fun_prop

theorem probe_cont (X : Matrix N N ℂ) (κ : ℝ) : Continuous (probe (G := G) R ψ W X κ) :=
  (hull_cont R X).comp ((field_cont R ψ W).const_smul κ)

end

/-! ## The change from one time slice to the next -/

theorem base_step {v : Axis → ℤ} (h : v 0 = 0) {j : Axis} (hj : j ≠ 0) : (v + unit j) 0 = 0 := by
  rw [Pi.add_apply,h,unit,Pi.single_eq_of_ne hj.symm,add_zero]

theorem base_edge {v : Axis → ℤ} (h : v 0 = 0) (j : Fin 4) : Base (edge (v,plane12) j) := by
  have a : (1 : Axis) ≠ 0 := by decide
  have b : (2 : Axis) ≠ 0 := by decide
  fin_cases j
  · exact ⟨h,a⟩
  · exact ⟨base_step h a,b⟩
  · exact ⟨base_step h b,a⟩
  · exact ⟨h,b⟩

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N]
  [DecidableEq N] {R : Colour G N}

variable (R) in
/-- The change of a link from one time slice to the next, in the gauge of the comb. -/
def slope (x : Cell → G) (e : Cell) : Matrix N N ℂ :=
  R.ρ (comb x e.1) * (R.ρ (far x e) - R.ρ (x e)) * (R.ρ (comb x (e.1 + unit e.2)))ᴴ

omit [IsTopologicalGroup G] in
theorem slope_eq (x : Cell → G) (e : Cell) :
    slope R x e = R.ρ (regauge (comb x) (far x) e) - R.ρ (fix x e) := by
  rw [slope,fix,regauge_apply,regauge_apply,← R.unitary,mul_sub,sub_mul,← map_mul,← map_mul,
    ← map_mul,← map_mul]

omit [IsTopologicalGroup G] in
theorem slope_norm (x : Cell → G) (e : Cell) : ‖slope R x e‖ = ‖R.ρ (far x e) - R.ρ (x e)‖ := by
  rw [slope,WilsonFrobenius.norm_star,norm_left]

omit [IsTopologicalGroup G] in
theorem flat_slope {e : Cell} (h : Base e) : Flat R 1 fun x : Cell → G => ‖slope R x e‖ :=
  (flat_far h).mono fun x => by rw [abs_norm,slope_norm]

variable (R) in
/-- The total distance of the links of a plaquette from the identity. -/
def around4 (p : (Axis → ℤ) × Plane) (y : Cell → G) : ℝ :=
  ‖R.ρ (y (edge p 0)) - 1‖ + ‖R.ρ (y (edge p 1)) - 1‖ + ‖R.ρ (y (edge p 2)) - 1‖ +
    ‖R.ρ (y (edge p 3)) - 1‖

omit [IsTopologicalGroup G] in
theorem flat_around (p : (Axis → ℤ) × Plane) :
    Flat R 1 fun x : Cell → G => around4 R p (fix x) :=
  (((flat_fix _).add (flat_fix _)).add (flat_fix _)).add (flat_fix _)

omit [IsTopologicalGroup G] in
theorem flat_next_link {e : Cell} (h : Base e) :
    Flat R 1 fun x : Cell → G => ‖R.ρ (regauge (comb x) (far x) e) - 1‖ := by
  refine ((flat_slope h).add (flat_fix (R := R) e)).mono fun x => ?_
  rw [abs_norm,slope_eq]
  have := norm_add_le (R.ρ (regauge (comb x) (far x) e) - R.ρ (fix x e)) (R.ρ (fix x e) - 1)
  rwa [sub_add_sub_cancel] at this

/-- One plaquette changes by the sum of the changes of its links, up to a quadratic error. -/
theorem flat_step {v : Axis → ℤ} (h : v 0 = 0) : Flat R 2 fun x : Cell → G =>
    ‖R.ρ ((grid unit).face (v,plane12) (fix (far x))) -
      R.ρ ((grid unit).face (v,plane12) (fix x)) - curl (slope R x) (v,plane12)‖ := by
  let p : (Axis → ℤ) × Plane := (v,plane12)
  have f1 : Flat R 2 fun x : Cell → G => 2 * (‖R.ρ (comb (far x) v) - R.ρ (comb x v)‖ *
      ‖R.ρ ((grid unit).face p (far x)) - 1‖) := ((flat_comb h).mul (flat_next p)).const_mul 2
  have n (j : Fin 4) := flat_next_link (R := R) (base_edge h j)
  have f2 : Flat R 2 fun x : Cell → G => around4 R p (regauge (comb x) (far x)) ^ 2 :=
    ((((n 0).add (n 1)).add (n 2)).add (n 3)).sq
  have f3 := (flat_around (R := R) p).sq
  refine ((f1.add f2).add f3).mono fun x => ?_
  rw [abs_norm]
  set y := regauge (comb x) (far x)
  have a : ‖R.ρ ((grid unit).face p (fix (far x))) - R.ρ ((grid unit).face p y)‖ ≤
      2 * (‖R.ρ (comb (far x) v) - R.ρ (comb x v)‖ *
        ‖R.ρ ((grid unit).face p (far x)) - 1‖) := by
    rw [face_fix,face_regauge]
    exact conj_close R _ _ _
  have b : ‖R.ρ ((grid unit).face p y) - 1 - curl (fun e => R.ρ (y e) - 1) p‖ ≤
      around4 R p y ^ 2 := face_linear R _ _ _ _
  have c : ‖R.ρ ((grid unit).face p (fix x)) - 1 - curl (fun e => R.ρ (fix x e) - 1) p‖ ≤
      around4 R p (fix x) ^ 2 := face_linear R _ _ _ _
  have e : R.ρ ((grid unit).face p (fix (far x))) - R.ρ ((grid unit).face p (fix x)) -
      curl (slope R x) p =
        (R.ρ ((grid unit).face p (fix (far x))) - R.ρ ((grid unit).face p y)) +
        (R.ρ ((grid unit).face p y) - 1 - curl (fun e => R.ρ (y e) - 1) p) -
        (R.ρ ((grid unit).face p (fix x)) - 1 - curl (fun e => R.ρ (fix x e) - 1) p) := by
    simp only [curl,slope_eq]
    abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a b)) c)

variable {ψ : (Axis → ℤ) → ℝ} {W : Finset (Axis → ℤ)}

theorem flat_field (hW : ∀ v ∈ W, v 0 = 0) : Flat R 2 fun x : Cell → G =>
    ‖field R ψ W (far x) - field R ψ W x -
      ∑ v ∈ W, ψ v • curl (slope R x) (v,plane12)‖ := by
  refine (Flat.sum W fun v hv => (flat_step (R := R) (hW v hv)).const_mul |ψ v|).mono
    fun x => ?_
  rw [abs_norm,field,field,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs]

/-! ## Frames of the comb -/

variable {φ : Cell → ℝ} {E : Finset Cell}

/-- The comb is a frame which is fixed by finitely many spatial links at time 0. -/
theorem comb_frame (hE : ∀ e ∈ E, Base e) (hφ : ∀ e, φ e ≠ 0 → e ∈ E) :
    ∃ D : Finset Cell, E ⊆ D ∧ (∀ e ∈ D, Base e) ∧ Frame φ D (comb : (Cell → G) → _) := by
  classical
  have a (v : Axis → ℤ) (h : v 0 = 0) : ∃ s : Finset Cell, (∀ e ∈ s, Base e) ∧
      ∀ x y : Cell → G, (∀ e ∈ s, x e = y e) → comb x v = comb y v :=
    (comb_base (R := (⟨1,continuous_const,fun _ => Subsingleton.elim _ _⟩ : Colour G (Fin 0)))
      h).uses
  choose! s hs k using a
  refine ⟨E ∪ E.biUnion fun e => s e.1 ∪ s (e.1 + unit e.2),Finset.subset_union_left,
    fun e he => ?_,fun v => (comb_word (R := (⟨1,continuous_const,fun _ =>
      Subsingleton.elim _ _⟩ : Colour G (Fin 0))) v).cont,comb_regauge,fun x y q e _ h0 => ?_⟩
  · rcases Finset.mem_union.mp he with h | h
    · exact hE e h
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp h
    have b := hE i hi
    rcases Finset.mem_union.mp h with h | h
    · exact hs _ b.1 e h
    exact hs _ (base_step b.1 b.2) e h
  have m := hφ e h0
  have b := hE e m
  have t (i : Cell) (hi : i ∈ s e.1 ∪ s (e.1 + unit e.2)) : x i = y i :=
    q i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,m,hi⟩))
  exact ⟨k _ b.1 x y fun i hi => t i (Finset.mem_union_left _ hi),
    k _ (base_step b.1 b.2) x y fun i hi => t i (Finset.mem_union_right _ hi)⟩

omit [IsTopologicalGroup G] in
theorem flat_drift (hE : ∀ e ∈ E, Base e) :
    Flat R 1 fun x : Cell → G => ‖drift R comb φ E x (far x) x‖ := by
  refine (Flat.sum E fun e he => (flat_slope (R := R) (hE e he)).const_mul |φ e|).mono
    fun x => ?_
  rw [abs_norm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  rfl

theorem flat_turn (hE : ∀ e ∈ E, Base e) : Flat R 2 fun x : Cell → G =>
    ‖drift R comb φ E (far x) (far x) x - drift R comb φ E x (far x) x‖ := by
  refine (Flat.sum E fun e he => ((((flat_comb (R := R) (hE e he).1).add
    (flat_comb (R := R) (base_step (hE e he).1 (hE e he).2))).mul
      (flat_far (hE e he))).const_mul |φ e|)).mono fun x => ?_
  rw [abs_norm,drift,drift,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (frame_close R _ _ _ _ _) (abs_nonneg _)

end

/-! ## The energy bound -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {ψ : (Axis → ℤ) → ℝ} {W : Finset (Axis → ℤ)}
  {φ : Cell → ℝ} {E : Finset Cell}

/-- **The change of the weighted sum in one time step.** Here φ is the curl of ψ, in the sense of
summation by parts. -/
theorem field_energy (hW : ∀ v ∈ W, v 0 = 0) (hE : ∀ e ∈ E, Base e) (hφ : ∀ e, φ e ≠ 0 → e ∈ E)
    (parts : ∀ δ : Cell → Matrix N N ℂ,
      ∑ v ∈ W, ψ v • curl δ (v,plane12) = ∑ e ∈ E, φ e • δ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), 0 < β → Limit R ν β P →
      β / Fintype.card N * ∫ x, ‖field R ψ W (far x) - field R ψ W x‖^2 ∂P ≤
        Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 + C / √(β / Fintype.card N) := by
  obtain ⟨D,ED,hD,F⟩ := comb_frame (G := G) hE hφ
  have out (e : Cell) (h : e ∉ E) : φ e = 0 := by
    by_contra k
    exact h (hφ e k)
  have cfar := far_cont (G := G)
  have cfield := field_cont (G := G) R ψ W
  let J (x : Cell → G) : Matrix N N ℂ := drift R comb φ D x (far x) x
  let J' (x : Cell → G) : Matrix N N ℂ := drift R comb φ D (far x) (far x) x
  have cJ : Continuous J := drift_cont F continuous_id cfar continuous_id
  have cJ' : Continuous J' := drift_cont F cfar cfar continuous_id
  have eJ (x : Cell → G) : ∑ v ∈ W, ψ v • curl (slope R x) (v,plane12) = J x := by
    rw [parts]
    exact Finset.sum_subset ED fun e _ h => by rw [out e h,zero_smul]
  let r (x : Cell → G) : Matrix N N ℂ := field R ψ W (far x) - field R ψ W x - J x
  have cr : Continuous r := by fun_prop
  have fr : Flat R 2 fun x => ‖r x‖ := by simpa only [eJ] using flat_field (R := R) (ψ := ψ) hW
  have fJ : Flat R 1 fun x => ‖J x‖ := flat_drift hD
  have fT : Flat R 2 fun x => ‖J' x - J x‖ := flat_turn hD
  let e (x : Cell → G) : ℝ := ‖J' x - J x‖ * ‖J x‖ + 2 * (‖J x‖ * ‖r x‖) + ‖r x‖^2
  have ce : Continuous e := by fun_prop
  have fe : Flat R 3 e := by
    have q : Flat R 3 fun x => ‖r x‖^2 := by
      refine Flat.lower ((fr.mul fr).mono fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _),sq]
    exact ((fT.mul fJ).add ((fJ.mul fr).const_mul 2)).add q
  obtain ⟨C,hC,m⟩ := fe.mean (ν := ν) (by norm_num) ce
  refine ⟨C,hC,fun β P hb h => ?_⟩
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have main := h.current hb hD F
  have err := m β P hb h
  have total : ∑ e ∈ D, φ e^2 = ∑ e ∈ E, φ e^2 :=
    (Finset.sum_subset ED fun e _ h => by rw [out e h]; ring).symm
  rw [total] at main
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  have s0 : 0 < √b := Real.sqrt_pos.mpr b0
  have ss : √b * √b = b := Real.mul_self_sqrt b0.le
  have point (x : Cell → G) :
      ‖field R ψ W (far x) - field R ψ W x‖^2 ≤ ⟪J' x,J x⟫_ℝ + |e x| := by
    have a : field R ψ W (far x) - field R ψ W x = J x + r x := by
      simp only [r]
      abel
    have k1 : ‖J x‖^2 = ⟪J' x,J x⟫_ℝ - ⟪J' x - J x,J x⟫_ℝ := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq]
      ring
    have k2 := neg_le_of_abs_le (abs_real_inner_le_norm (J' x - J x) (J x))
    have k3 := real_inner_le_norm (J x) (r x)
    have k4 := le_abs_self (e x)
    rw [a,norm_add_sq_real,k1]
    simp only [e] at k4 ⊢
    linarith only [k2,k3,k4]
  have i1 : Integrable (fun x => ⟪J' x,J x⟫_ℝ) P := cont_int (cJ'.inner cJ)
  have i2 : Integrable (fun x => |e x|) P := cont_int ce.abs
  have t := integral_mono (cont_int (P := P) (f := fun x =>
    ‖field R ψ W (far x) - field R ψ W x‖^2) (by fun_prop)) (i1.add i2) point
  have t' : ∫ x, ‖field R ψ W (far x) - field R ψ W x‖^2 ∂P ≤
      ∫ x, ⟪J' x,J x⟫_ℝ ∂P + ∫ x, |e x| ∂P := t.trans_eq (integral_add i1 i2)
  have err' : b * ∫ x, |e x| ∂P ≤ C / √b := by
    rw [le_div_iff₀ s0]
    refine le_trans (le_of_eq ?_) err
    calc b * (∫ x, |e x| ∂P) * √b = (√b * √b) * √b * ∫ x, |e x| ∂P := by
          rw [ss]
          ring
      _ = √b^3 * ∫ x, |e x| ∂P := by ring
  calc b * ∫ x, ‖field R ψ W (far x) - field R ψ W x‖^2 ∂P ≤
        b * (∫ x, ⟪J' x,J x⟫_ℝ ∂P + ∫ x, |e x| ∂P) := mul_le_mul_of_nonneg_left t' b0.le
    _ = b * ∫ x, ⟪J' x,J x⟫_ℝ ∂P + b * ∫ x, |e x| ∂P := mul_add _ _ _
    _ ≤ _ := add_le_add main err'

/-- **The change of the observable in one time step**, for the multiple k √b of the sum. -/
theorem probe_energy (hW : ∀ v ∈ W, v 0 = 0) (hE : ∀ e ∈ E, Base e) (hφ : ∀ e, φ e ≠ 0 → e ∈ E)
    (parts : ∀ δ : Cell → Matrix N N ℂ,
      ∑ v ∈ W, ψ v • curl δ (v,plane12) = ∑ e ∈ E, φ e • δ e) (X : Matrix N N ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (P : Measure (Cell → G)) (k : ℝ), 0 < β → Limit R ν β P →
      ∫ x, (probe R ψ W X (√(β / Fintype.card N) * k) (shift (unit 0) x) -
          probe R ψ W X (√(β / Fintype.card N) * k) x)^2 ∂P ≤
        (‖X‖ * k)^2 * (Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 +
          C / √(β / Fintype.card N)) := by
  obtain ⟨C,hC,h⟩ := field_energy R ν hW hE hφ parts
  refine ⟨C,hC,fun β P k hb l => ?_⟩
  have := l.prob
  have a := h β P hb l
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  have cfar := far_cont (G := G)
  have cfield := field_cont (G := G) R ψ W
  have cp := probe_cont (G := G) R ψ W X (√b * k)
  have cs := shift_cont (G := G) (unit 0)
  have point (x : Cell → G) : (probe R ψ W X (√b * k) (shift (unit 0) x) -
      probe R ψ W X (√b * k) x)^2 ≤
        (‖X‖ * k)^2 * (b * ‖field R ψ W (far x) - field R ψ W x‖^2) := by
    rw [probe_later]
    have u := hull_lip R X ((√b * k) • field R ψ W (far x)) ((√b * k) • field R ψ W x)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs] at u
    have v := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at v
    refine v.trans_eq ?_
    rw [mul_pow,mul_pow,sq_abs,mul_pow,Real.sq_sqrt b0.le]
    ring
  refine (integral_mono (cont_int (P := P) (by fun_prop)) (cont_int (P := P) (by fun_prop))
    point).trans ?_
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

end

end
end Theory.WilsonProbe
