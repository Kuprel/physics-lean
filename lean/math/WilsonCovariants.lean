import math.WilsonTwoColours

/-!
# Local fields which turn one charge into another

Let S and S' be unitary representations of a compact group G which have the same scalar at every
element of the centre. Then there are finitely many group elements g and matrices Yⱼ(g) with

  Yⱼ(h g h⁻¹) = S(h) Yⱼ(g) S'(h)*,  det Σⱼ Yⱼ(g)* Yⱼ(g) ≠ 0 for some g (`exists_covariants`).

The proof uses compactness only. A matrix unit M is almost fixed by S(h)* M S'(h) for h near the
centre. Finitely many elements u have the property that every h which commutes with all of them is
near the centre. The mean of φ(h g h⁻¹) S(h)* M S'(h) over h is covariant, and for a bump function
φ at u its value at u is close to a multiple of M.

On the lattice the elements g are plaquettes in the plane of the axes 1 and 2, joined to the site 0
by a tail along the axis 2 (`kite`). Every value of these plaquettes occurs (`kite_free`). So the
fields Yⱼ are local observables with the charge S at the site 0 and the opposite charge of S'
(`exists_cover`).
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## Compactness -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- Finitely many elements detect that an element is far from the centre. -/
theorem exists_probe {O : Set G} (o : IsOpen O) (c : ∀ z ∈ Subgroup.center G, z ∈ O) :
    ∃ (k : ℕ) (u : Fin k → G), ∀ h, (∀ i, h * u i * h⁻¹ = u i) → h ∈ O := by
  obtain ⟨F,hF⟩ := o.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun u : G => {h : G | h * u * h⁻¹ = u})
    (fun u => isClosed_eq (by fun_prop) continuous_const) <| by
    refine Set.eq_empty_iff_forall_notMem.mpr fun h ⟨n,a⟩ => n (c h ?_)
    exact Subgroup.mem_center_iff.mpr fun u =>
      (mul_inv_eq_iff_eq_mul.mp (Set.mem_iInter.mp a u)).symm
  refine ⟨F.card,fun i => F.equivFin.symm i,fun h a => by_contra fun n => ?_⟩
  refine Set.eq_empty_iff_forall_notMem.mp hF h ⟨n,Set.mem_iInter₂.mpr fun u hu => ?_⟩
  have b := a (F.equivFin ⟨u,hu⟩)
  dsimp only at b
  rwa [Equiv.symm_apply_apply] at b

/-- A bump function which sees only the elements near the centre. -/
theorem exists_bump {O : Set G} (o : IsOpen O) (c : ∀ z ∈ Subgroup.center G, z ∈ O) :
    ∃ (k : ℕ) (u : Fin k → G) (φ : C(Fin k → G,ℝ)), (∀ g, 0 ≤ φ g) ∧ φ u = 1 ∧
      ∀ h ∉ O, φ (fun i => h * u i * h⁻¹) = 0 := by
  obtain ⟨k,u,hu⟩ := exists_probe o c
  have m : Continuous fun (h : G) (i : Fin k) => h * u i * h⁻¹ := by fun_prop
  have cl := (o.isClosed_compl.isCompact.image m).isClosed
  obtain ⟨φ,z,e,b⟩ := exists_continuous_zero_one_of_isClosed cl (isClosed_singleton (x := u)) <|
    Set.disjoint_singleton_right.mpr fun ⟨h,n,a⟩ => n (hu h (congrFun a))
  exact ⟨k,u,φ,fun g => (b g).1,e rfl,fun h n => z ⟨h,n,rfl⟩⟩

end

/-! ## The means over the group -/

section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- The determinant of Σⱼ Xⱼ* Xⱼ. -/
def gauging (X : J → I → J → ℂ) : ℂ := (∑ j, (Matrix.of (X j))ᴴ * Matrix.of (X j)).det

theorem gauging_cont : Continuous (gauging (I := I) (J := J)) :=
  Continuous.matrix_det <| continuous_finsetSum _ fun j _ =>
    (Continuous.matrix_conjTranspose (continuous_apply j)).matrix_mul (continuous_apply j)

theorem gauging_smul (r : ℝ) {X : J → I → J → ℂ} (h : gauging X = 0) : gauging (r • X) = 0 := by
  have e : ∑ j, (Matrix.of ((r • X) j))ᴴ * Matrix.of ((r • X) j) =
      (r*r) • ∑ j, (Matrix.of (X j))ᴴ * Matrix.of (X j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (r • Matrix.of (X j))ᴴ * (r • Matrix.of (X j)) = _
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [gauging,e,Matrix.det_smul_of_tower]
  exact (congrArg _ h).trans (smul_zero _)

/-- The matrix units in one row. -/
def rows [DecidableEq I] (i : I) (j : J) : I → J → ℂ := Matrix.single i j 1

theorem gauging_rows [DecidableEq I] (i : I) : gauging (rows (J := J) i) = 1 := by
  have e : ∑ j, (Matrix.of (rows (J := J) i j))ᴴ * Matrix.of (rows i j) = 1 := by
    rw [← Matrix.sum_single_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Matrix.single i j (1:ℂ))ᴴ * Matrix.single i j 1 = _
    rw [Matrix.conjTranspose_single,Matrix.single_mul_single_same,star_one,one_mul]
  rw [gauging,e,Matrix.det_one]

variable [DecidableEq I] {G : Type} [Group G] [TopologicalSpace G]

/-- The map X ↦ S(h) X S'(h)* on families of matrices. -/
def frames (S : Colour G I) (S' : Colour G J) (h : G) : (J → I → J → ℂ) →L[ℝ] J → I → J → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X j => S.ρ h * Matrix.of (X j) * (S'.ρ h)ᴴ
      map_add' := fun X Y => funext fun j => by
        change _ * (Matrix.of (X j) + Matrix.of (Y j)) * _ = _
        rw [Matrix.mul_add,Matrix.add_mul]
        rfl
      map_smul' := fun c X => funext fun j => by
        change _ * (c • Matrix.of (X j)) * _ = _
        rw [Matrix.mul_smul,Matrix.smul_mul]
        rfl }

theorem frames_apply (S : Colour G I) (S' : Colour G J) (h : G) (X : J → I → J → ℂ) (j : J) :
    frames S S' h X j = S.ρ h * Matrix.of (X j) * (S'.ρ h)ᴴ := rfl

theorem frames_mul (S : Colour G I) (S' : Colour G J) (a b : G) (X : J → I → J → ℂ) :
    frames S S' (a * b) X = frames S S' a (frames S S' b X) := by
  funext j
  rw [frames_apply,frames_apply,map_mul,map_mul,Matrix.conjTranspose_mul]
  change _ = S.ρ a * (S.ρ b * Matrix.of (X j) * (S'.ρ b)ᴴ) * (S'.ρ a)ᴴ
  simp only [Matrix.mul_assoc]

theorem frames_cont [IsTopologicalGroup G] (S : Colour G I) (S' : Colour G J)
    (X : J → I → J → ℂ) : Continuous fun h => frames S S' h⁻¹ X :=
  continuous_pi fun j => ((S.cont.comp continuous_inv).matrix_mul
    (continuous_const (y := Matrix.of (X j)))).matrix_mul
      (S'.cont.comp continuous_inv).matrix_conjTranspose

/-- Elements with the same scalar in both representations change nothing. -/
theorem frames_scalar [Nonempty I] {S : Colour G I} {S' : Colour G J} {h : G} {c : ℂ}
    (e : S.ρ h = c • 1) (e' : S'.ρ h = c • 1) (X : J → I → J → ℂ) : frames S S' h X = X := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have n : c * star c = 1 := by
    have a := congrFun (congrFun (mul_star_self S h) i) i
    rw [e,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul] at a
    simpa using a
  funext j
  rw [frames_apply,e,e',Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,mul_comm,n,one_smul]
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Covariant matrices from compactness.** -/
theorem exists_covariants [Nonempty I] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (S : Colour G I) (S' : Colour G J)
    (same : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, S.ρ z = c • 1 ∧ S'.ρ z = c • 1) :
    ∃ (k : ℕ) (Y : J → (Fin k → G) → Matrix I J ℂ), (∀ j, Continuous (Y j)) ∧
      (∀ j h g, Y j (fun i => h * g i * h⁻¹) = S.ρ h * Y j g * (S'.ρ h)ᴴ) ∧
      ∃ g, (∑ j, (Y j g)ᴴ * Y j g).det ≠ 0 := by
  have : ν.IsMulRightInvariant := haar_right ν
  let M : J → I → J → ℂ := rows (Classical.arbitrary I)
  have cM : Continuous fun h => frames S S' h⁻¹ M := frames_cont S S' M
  have M0 : gauging M ≠ 0 := (gauging_rows _).trans_ne one_ne_zero
  obtain ⟨ε,ε0,near⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun gauging_cont continuous_const) M M0
  obtain ⟨k,u,φ,φ0,φ1,far⟩ := exists_bump (O := {h | ‖frames S S' h⁻¹ M - M‖ < ε/2})
    (isOpen_lt (cM.sub continuous_const).norm continuous_const) fun z hz => by
      obtain ⟨c,e,e'⟩ := same z⁻¹ (inv_mem hz)
      change ‖frames S S' z⁻¹ M - M‖ < ε/2
      rw [frames_scalar e e',sub_self,norm_zero]
      exact half_pos ε0
  have int {F : Type} [NormedAddCommGroup F] {f : G → F} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cφ (g : Fin k → G) : Continuous fun h => φ fun i => h * g i * h⁻¹ :=
    φ.continuous.comp (by fun_prop)
  have iM (g : Fin k → G) {X : G → J → I → J → ℂ} (c : Continuous X) :
      Integrable (fun h => φ (fun i => h * g i * h⁻¹) • X h) ν := int ((cφ g).smul c)
  let Y (g : Fin k → G) : J → I → J → ℂ := ∫ h, φ (fun i => h * g i * h⁻¹) • frames S S' h⁻¹ M ∂ν
  have cY : Continuous Y := by
    have a := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun (g : Fin k → G) h => φ (fun i => h * g i * h⁻¹) • frames S S' h⁻¹ M)
      ((φ.continuous.comp (by fun_prop)).smul (cM.comp continuous_snd)) isCompact_univ
    simpa only [Measure.restrict_univ] using a
  have move (h : G) (g : Fin k → G) : Y (fun i => h * g i * h⁻¹) = frames S S' h (Y g) := by
    refine Eq.trans ?_ (ContinuousLinearMap.integral_comp_comm (frames S S' h) (iM g cM))
    rw [← integral_mul_right_eq_self _ h]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [map_smul,← frames_mul,mul_inv_rev,mul_inv_cancel_left]
    congr 3
    funext i
    group
  refine ⟨k,fun j g => Matrix.of (Y g j),fun j => (continuous_apply j).comp cY,
    fun j h g => congrFun (move h g) j,u,fun zero => ?_⟩
  have zero : gauging (Y u) = 0 := zero
  let t := ∫ h, φ (fun i => h * u i * h⁻¹) ∂ν
  have t0 : 0 < t := (cφ u).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun _ => φ0 _) (by simp [φ1])
  have d : ‖Y u - t • M‖ ≤ t * (ε/2) := by
    rw [← integral_smul_const,← integral_sub (iM u cM) (iM u continuous_const),
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le (int ((cφ u).mul continuous_const))
      (Eventually.of_forall fun h => ?_)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (φ0 _)]
    by_cases o : h ∈ {h | ‖frames S S' h⁻¹ M - M‖ < ε/2}
    · exact mul_le_mul_of_nonneg_left (le_of_lt o) (φ0 _)
    rw [far h o,zero_mul,zero_mul]
  refine near (a := t⁻¹ • Y u) ?_ (gauging_smul _ zero)
  have e : t⁻¹ • Y u - M = t⁻¹ • (Y u - t • M) := by rw [smul_sub,inv_smul_smul₀ t0.ne']
  rw [mem_ball_iff_norm,e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr t0).le]
  refine (mul_le_mul_of_nonneg_left d (inv_pos.mpr t0).le).trans_lt ?_
  rw [inv_mul_cancel_left₀ t0.ne']
  exact half_lt_self ε0

end

/-! ## Plaquettes with a tail -/

section
variable [Extra] {G : Type} [Group G]

/-- The plaquette i steps along the axis 2, joined to the site 0. -/
def kite (i : ℕ) (z : Cell → G) : G :=
  path 2 0 i z * loop 1 2 (i • unit 2) 1 1 z * (path 2 0 i z)⁻¹

/-- The links of the first k kites. -/
def kites (k : ℕ) : Finset Cell :=
  (Finset.range (k+1)).biUnion fun i =>
    {((i • unit 2 : Axis → ℤ),(1:Axis)),(i • unit 2,2),(i • unit 2 + unit 1,2)}

omit [Group G] in
theorem kites_all {k : ℕ} {p : Cell → Prop} (h : ∀ i : ℕ, p (i • unit 2,1) ∧ p (i • unit 2,2) ∧
    p (i • unit 2 + unit 1,2)) : ∀ e ∈ kites k, p e := by
  intro e he
  obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp he
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl
  exacts [(h i).1,(h i).2.1,(h i).2.2]

theorem kite_square (i : ℕ) (z : Cell → G) : loop 1 2 (i • unit 2) 1 1 z =
    z (i • unit 2,1) * z (i • unit 2 + unit 1,2) * (z ((i+1) • unit 2,1))⁻¹ *
      (z (i • unit 2,2))⁻¹ := by
  simp only [loop,path_one,one_smul,succ_nsmul]

theorem kite_regauge (i : ℕ) (h : (Axis → ℤ) → G) (z : Cell → G) :
    kite i (regauge h z) = h 0 * kite i z * (h 0)⁻¹ := by
  simp only [kite,path_regauge,loop_regauge,zero_add]
  group

theorem kite_uses {k i : ℕ} (hi : i < k) {x y : Cell → G} (h : ∀ e ∈ kites k, x e = y e) :
    kite i x = kite i y := by
  have m {l : ℕ} (hl : l ≤ k) {e : Cell} (he : e ∈ ({((l • unit 2 : Axis → ℤ),(1:Axis)),
      (l • unit 2,2),(l • unit 2 + unit 1,2)} : Finset Cell)) : x e = y e :=
    h e (Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr (Nat.lt_succ_of_le hl),he⟩)
  have p : path 2 0 i x = path 2 0 i y := path_local fun l hl => by
    rw [zero_add]
    exact m (hl.trans hi).le (by simp)
  rw [kite,kite,p,kite_square,kite_square,m hi.le (e := (i • unit 2,1)) (by simp),
    m hi.le (e := (i • unit 2,2)) (by simp),m hi.le (e := (i • unit 2 + unit 1,2)) (by simp),
    m (l := i+1) hi (e := ((i+1) • unit 2,1)) (by simp)]

/-- The holonomies of the kites take all values. -/
theorem kite_free (u : ℕ → G) : ∃ z : Cell → G, ∀ i, kite i z = u i := by
  let a : ℕ → G := fun n => Nat.rec 1 (fun i b => (u i)⁻¹ * b) n
  let z : Cell → G := fun e => if e.2 = 1 then a (e.1 2).toNat else 1
  have z2 (v : Axis → ℤ) : z (v,2) = 1 := if_neg axis21
  have z1 (i : ℕ) : z (i • unit 2,1) = a i := by
    change (if (1:Axis) = 1 then a ((i • unit 2 : Axis → ℤ) 2).toNat else 1) = a i
    rw [if_pos rfl]
    simp [unit]
  have p (i : ℕ) : path 2 0 i z = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [path,ih,z2,one_mul]
  refine ⟨z,fun i => ?_⟩
  rw [kite,p,kite_square,z1,z1,z2,z2]
  change 1 * (a i * 1 * ((u i)⁻¹ * a i)⁻¹ * 1⁻¹) * 1⁻¹ = u i
  group

theorem kite_cont [TopologicalSpace G] [IsTopologicalGroup G] (i : ℕ) :
    Continuous (kite (G := G) i) :=
  ((path_cont _ _ _).mul (loop_cont _ _ _ _ _)).mul (path_cont _ _ _).inv

end

section
variable [Extra] {G I J : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Local fields in the slice 0 with the charge S at the site 0 and the opposite charge of S'.
They use the links E in a strip along the axis 2, and they are not degenerate everywhere. -/
structure Cover (S : Colour G I) (S' : Colour G J) (E : Finset Cell)
    (Y : J → (Cell → G) → Matrix I J ℂ) : Prop where
  cont : ∀ j, Continuous (Y j)
  base : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0
  strip : ∀ e ∈ E, 0 ≤ e.1 1 ∧ e.1 1 ≤ 1 ∧ (e.2 = 1 → e.1 1 = 0)
  side : ∀ e ∈ E, 0 ≤ e.1 2
  uses : ∀ j x y, (∀ e ∈ E, x e = y e) → Y j x = Y j y
  gauge : ∀ j (g : (Axis → ℤ) → G) x, Y j (regauge g x) = S.ρ (g 0) * Y j x * (S'.ρ (g 0))ᴴ
  live : ∃ x, (∑ j, (Y j x)ᴴ * Y j x).det ≠ 0

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Two charges with the same scalars on the centre are connected by local fields.** -/
theorem exists_cover [Nonempty I] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (S : Colour G I) (S' : Colour G J)
    (same : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, S.ρ z = c • 1 ∧ S'.ρ z = c • 1) :
    ∃ E Y, Cover S S' E Y := by
  obtain ⟨k,Y,cY,gY,g,live⟩ := exists_covariants ν S S' same
  have a10 := axis10
  have a20 := axis20
  have a21 := axis21
  refine ⟨kites k,fun j z => Y j fun i => kite i z,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j => (cY j).comp (continuous_pi fun i => kite_cont i)
  · exact kites_all fun i => by simp [unit,a10,a20,a10.symm,a20.symm]
  · exact kites_all fun i => by simp [unit,a21,a21.symm]
  · exact kites_all fun i => by simp [unit,a21]
  · exact fun j x y h => congrArg (Y j) (funext fun i => kite_uses i.2 h)
  · intro j h x
    simp only [kite_regauge]
    exact gY j (h 0) _
  obtain ⟨z,hz⟩ := kite_free fun i => if h : i < k then g ⟨i,h⟩ else 1
  refine ⟨z,?_⟩
  have e : (fun i : Fin k => kite i z) = g := funext fun i => by rw [hz,dif_pos i.2]
  simpa only [e] using live

end

end
end Theory.WilsonScreening
