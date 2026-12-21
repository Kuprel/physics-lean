import CheckDiffusion

/-!
# Uniform finite-box sampling of the spatial increment

At fixed separation the displaced response converges uniformly on every
compact set of physical spatial offsets. This allows the observing site
to be chosen after the period and cutoff are known.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology Real
noncomputable section
open YangMills Wilson Wilson.ObservablePhases Reflected Reflected.EuclideanData
open WilsonAxes WilsonLaplace WilsonInvariant
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {C : WilsonFamily g} {n : ℕ}

namespace SpatialSampling

def Inside (C : WilsonFamily g) (m : ℕ) (K : Set (Points n)) :=
  ∀ x ∈ K, ∀ i j, |x i j| + 1 < (C.period m).val / (2:ℝ)

theorem inside_eventually (C : WilsonFamily g) {K : Set (Points n)} (k : IsCompact K) :
    ∀ᶠ m in atTop, Inside C m K := by
  have b : Tendsto (fun m => ((C.period m).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have e : ∀ᶠ m in atTop, ∀ i j, ∀ x ∈ K, |x i j| + 1 < (C.period m).val / (2:ℝ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have a : Continuous (fun x : Points n => |x i j| + 1) := by fun_prop
    obtain ⟨r,u⟩ := k.bddAbove_image a.continuousOn
    filter_upwards [b.eventually (eventually_gt_atTop (2*r))] with m h x hx
    exact lt_of_le_of_lt (u ⟨x,hx,rfl⟩) (by linarith only [h])
  exact e.mono fun _ v x p i j => v i j x p

theorem odd_error (C : WilsonFamily g) (N : ℕ) (x : Spacetime) (j : Axis) :
    |C.mesh N * (symmetric C N x j : ℝ) - x j| ≤ C.mesh N / 2 := by
  by_cases h : x j < 0
  · have a := snapped_error C N (-x j)
    rw [Real.dist_eq] at a
    rw [symmetric,if_pos h,Int.cast_neg,mul_neg,← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
    rw [sub_neg_eq_add] at a
    exact a
  rw [symmetric,if_neg h,← Real.dist_eq]
  exact snapped_error C N _

theorem coord_error (m N : ℕ) {x : Spacetime} {j : Axis}
    (q : |x j| + 1 < (C.period m).val / (2:ℝ)) (w : C.mesh N / 2 < 1) :
    |C.place N m (node C (symmetric C) N m x) j - x j| ≤ C.mesh N / 2 := by
  let d := (C.denominator N).val
  let r := (C.period m).val
  let v := symmetric C N x j
  have a := odd_error C N x j
  have y := abs_lt.mp (a.trans_lt w)
  have b : -(r/2 : ℝ) < C.mesh N * v ∧ C.mesh N * v < (r/2 : ℝ) := by
    dsimp only [r,v]
    constructor <;> linarith only [q,y.1,y.2,neg_le_abs (x j),le_abs_self (x j)]
  have dp : (0:ℝ) < d := by exact_mod_cast (C.denominator N).pos
  change -(r/2 : ℝ) < (d : ℝ)⁻¹ * v ∧ (d : ℝ)⁻¹ * v < (r/2 : ℝ) at b
  have e : ZMod.valMinAbs ((v : ℤ) : ZMod (C.period m * C.denominator N).val) = v := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_⟩
    rw [PNat.mul_coe]
    change (v * 2 : ℤ) ∈ Ioc (-(↑(r*d) : ℤ)) (↑(r*d) : ℤ)
    constructor
    · exact_mod_cast (show -((r:ℝ)*d) < (v:ℝ)*2 by linarith only [(lt_inv_mul_iff₀ dp).mp b.1])
    · exact_mod_cast (show (v:ℝ)*2 ≤ (r:ℝ)*d by linarith only [(inv_mul_lt_iff₀ dp).mp b.2])
  change |C.mesh N * (ZMod.valMinAbs ((v : ℤ) : ZMod (C.period m * C.denominator N).val) : ℝ)
    - x j| ≤ _
  rw [e]
  exact a

def sites (C : WilsonFamily g) (N m : ℕ) (x : Points n) :=
  fun i => node C (symmetric C) N m (x i)

theorem positions {m : ℕ} {K : Set (Points n)} (k : Inside C m K) :
    Tendsto (fun z : ℕ × Points n => nodePosition C z.1 m (sites C z.1 m z.2) - z.2)
      (atTop ×ˢ 𝓟 K) (𝓝 0) := by
  let v := fun z : ℕ × Points n => nodePosition C z.1 m (sites C z.1 m z.2) - z.2
  let L := (atTop : Filter ℕ) ×ˢ 𝓟 K
  have a (i : Fin n) (j : Axis) : Tendsto (fun z => v z i j) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    apply eventually_prod_principal_iff.mpr
    have d : Tendsto (fun N => C.mesh N / 2) atTop (𝓝 0) := by
      simpa using (mesh_limit C).div_const (2:ℝ)
    filter_upwards [d.eventually (gt_mem_nhds p),d.eventually (gt_mem_nhds zero_lt_one)]
      with N y w x hx
    rw [Real.dist_eq,sub_zero]
    exact (coord_error m N (k x hx i j) w).trans_lt y
  have b (i : Fin n) : Tendsto (fun z => (v z i).ofLp) L (𝓝 (0 : Spacetime).ofLp) :=
    tendsto_pi_nhds.mpr (a i)
  have c : Tendsto (fun z => (v z).ofLp) L (𝓝 (0 : Points n).ofLp) :=
    tendsto_pi_nhds.mpr fun i =>
      ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto (0 : Spacetime).ofLp).comp (b i)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).tendsto (0 : Points n).ofLp).comp c

variable {T : Hierarchy C}

theorem uniform_points (E : EuclideanData T) (v : Fin n → C.Token)
    {K : Set (Points n)} (k : IsCompact K) (s : K ⊆ WilsonFamily.separated n)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ x ∈ K,
      dist (C.finiteMoment b.2 (E.periods b.1) v (sites C b.2 (E.periods b.1) x))
        (T.correlation none (T.project ∘ v) x) < ε := by
  apply eventually_curry_iff.mpr
  filter_upwards [E.increasing.tendsto_atTop.eventually (inside_eventually C k),
    E.continuum.pointwise _ v K k s _ (half_pos p)] with j h e
  have w : K ⊆ periodPatch C (E.periods j) n := by
    intro x a
    refine ⟨s a,fun i l => ?_⟩
    constructor <;> linarith only [h x a i l,le_abs_self (x i l),neg_le_abs (x i l)]
  obtain ⟨δ,d,f⟩ := E.fixed.fixedPeriod _ _ v K k w _ (half_pos p)
  have z := eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp (positions h) δ d)
  filter_upwards [z,f] with N u r x q
  have b := u x q
  rw [dist_zero_right,← dist_eq_norm] at b
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (r x q _ b) (e x q)).trans_eq (add_halves ε))

def twoSites (x y z : Spacetime) : Points 2 := WithLp.toLp 2 ![flip x,y+z]

theorem two_continuous (x y : Spacetime) : Continuous (twoSites x y) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Spacetime)).comp
    (f:=fun z => ![flip x,y+z])
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem two_separated {x y z : Spacetime} (p : x ∈ above timeAxis)
    (q : y+z ∈ above timeAxis) : twoSites x y z ∈ WilsonFamily.separated 2 := by
  have a : flip x ≠ y+z := by
    intro b
    have e := flip_time x
    rw [b] at e
    exact (show 0 < time (y+z) from q).not_ge (e.le.trans (neg_nonpos.mpr
      (show 0 < time x from p).le))
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [twoSites,a,a.symm] at h ⊢

end SpatialSampling

namespace MatchedModel
open SpatialSampling
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def planeSet (K : Set Spacetime) := ∀ z ∈ K, z timeAxis = 0

theorem mixed_uniform (i j : ℕ) {K : Set Spacetime} (k : IsCompact K) (e : planeSet K) :
    ∃ f : Spacetime → ℝ, Tendsto (fun u : (ℕ × ℕ) × Spacetime =>
      M.mixed u.1 i j u.2 - f u.2) (latticeLimit ×ˢ 𝓟 K) (𝓝 0) := by
  let C := M.run.family
  let D := M.data.lattice
  let v : Fin 2 → C.Token := ![D.starToken M.data.energy,M.data.energy]
  let X := twoSites (location i) (location j)
  have s : X '' K ⊆ WilsonFamily.separated 2 := by
    rintro _ ⟨z,p,rfl⟩
    exact two_separated (location_pos i) (moved_pos j (e z p))
  let f := fun z => (M.hierarchy.correlation none (M.hierarchy.project ∘ v) (X z)).re
  refine ⟨f,Metric.tendsto_nhds.mpr fun ε p => eventually_prod_principal_iff.mpr ?_⟩
  have b : ∀ᶠ b in latticeLimit, ∀ m U, Reflected.value C (symmetric C) b.2 m
      (reflected D [(location i,M.data.energy)]) U =
        star (Reflected.value C (symmetric C) b.2 m [(location i,M.data.energy)]
          (timeMirrorLinks U)) :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => value_reflected D _)
  filter_upwards [uniform_points M.data v (k.image (two_continuous _ _)) s p,b] with u a r z hz
  have y : M.mixed u i j z =
      (C.finiteMoment u.2 (M.data.periods u.1) v
        (sites C u.2 (M.data.periods u.1) (X z))).re := by
    rw [mixed,M.probe_orbit,kernelAt,WilsonPairing.reflect]
    unfold WilsonFamily.finiteMoment
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun U => ?_
    change star (Reflected.value C (symmetric C) u.2 (M.data.periods u.1)
      [(location i,M.data.energy)] (timeMirrorLinks U)) *
        Reflected.value C (symmetric C) u.2 (M.data.periods u.1) (M.atSite j z) U = _
    rw [← r]
    simp [v,X,SpatialSampling.sites,twoSites,Fin.prod_univ_two,Reflected.value,reflected,atSite,Reflected.flip]
  rw [dist_zero_right,y,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (by
    simpa only [dist_eq_norm] using a _ (mem_image_of_mem X hz))

theorem identify_limit {X Y : Type} {L : Filter X} [L.NeBot] {K : Set Y}
    (v : X → Y → ℝ) (f g : Y → ℝ)
    (h : Tendsto (fun u : X × Y => v u.1 u.2 - f u.2) (L ×ˢ 𝓟 K) (𝓝 0))
    (k : ∀ z ∈ K, Tendsto (fun b => v b z) L (𝓝 (g z))) :
    Tendsto (fun u : X × Y => v u.1 u.2 - g u.2) (L ×ˢ 𝓟 K) (𝓝 0) := by
  apply h.congr'
  apply eventually_prod_principal_iff.mpr
  filter_upwards with b z hz
  have t : Tendsto (fun a : X => (a,z)) L (L ×ˢ 𝓟 K) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => hz))
  have r : Tendsto (fun a => v a z - f z) L (𝓝 0) := h.comp t
  have w := tendsto_nhds_unique ((k z hz).sub_const (f z)) r
  rw [sub_eq_zero.mp w]

theorem mixed_uniform_limit (i j : ℕ) {K : Set Spacetime} (k : IsCompact K) (e : planeSet K) :
    Tendsto (fun u : (ℕ × ℕ) × Spacetime => M.mixed u.1 i j u.2 -
      M.data.density (location i + (location j + u.2))) (latticeLimit ×ˢ 𝓟 K) (𝓝 0) := by
  obtain ⟨f,h⟩ := M.mixed_uniform i j k e
  exact identify_limit (fun b => M.mixed b i j) f
    (fun z => M.data.density (location i + (location j + z))) h
    (fun z hz => M.mixed_limit i j (e z hz))

def continuumResponse (n : ℕ) (z : Spacetime) :=
  WilsonLaplace.increment timeAxis M.data.density (spine timeAxis (stamp n) + z)

/-- The uniform limit holds on any compact spatial region. -/
theorem response_uniform (n : ℕ) {K : Set Spacetime} (k : IsCompact K) (e : planeSet K)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ z, ∀ hz : z ∈ K,
      |M.response b n (M.offset b z (e z hz)) - M.continuumResponse n z| < ε := by
  have f (i j : ℕ) := M.mixed_uniform_limit i j k e
  have h := ((f (2*n+1) 1).sub (f (2*n+1) 0)).sub ((f (2*n) 1).sub (f (2*n) 0))
  simp only [sub_zero] at h
  have v := eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp h ε p)
  filter_upwards [v] with b w z hz
  have y := w z hz
  rw [Real.dist_eq,sub_zero] at y
  have a (i j : ℕ) : location (i+1) + (location j + z) =
      location i + (location j + z) + axis timeAxis := by rw [location_next]; abel
  have c (i : ℕ) : location i + (location 1 + z) =
      location i + (location 0 + z) + axis timeAxis := by rw [location_next 0]; abel
  rw [a,a,c,← add_assoc (location (2*n)) (location 0) z,at_stamp] at y
  rw [M.offset_formula _ _ (e z hz)]
  unfold continuumResponse WilsonLaplace.increment WilsonLaplace.forward
  convert y using 2
  ring

open WilsonInvariant.Data

theorem ratio_error {R V A L ε : ℝ} (v : 0 < V) (l : 0 < L)
    (b : |R| ≤ V) (e : |R-A| < ε*L/2) (f : |V-L| < ε*L/2) :
    |R/V-A/L| < ε := by
  have a : |R/V| ≤ 1 := by rw [abs_div,abs_of_pos v,div_le_one v]; exact b
  rw [← mul_lt_mul_iff_of_pos_right l,← abs_of_pos l,← abs_mul,abs_of_pos l]
  rw [show (R/V-A/L)*L = R/V*(L-V) + (R-A) by field_simp; ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_sub_comm L V]
  linarith only [mul_le_of_le_one_left (abs_nonneg (V-L)) a,e,f]

theorem ratio_uniform (n : ℕ) {K : Set Spacetime} (k : IsCompact K) (e : planeSet K)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ z, ∀ hz : z ∈ K,
      |M.response b n (M.offset b z (e z hz)) / M.reading b n -
        M.continuumResponse n z / M.level n| < ε := by
  have d := half_pos (mul_pos p (M.level_pos n))
  filter_upwards [M.response_uniform n k e d,
    Metric.tendsto_nhds.mp (M.reading_limit n) _ d,
    (M.reading_limit n).eventually (lt_mem_nhds (M.level_pos n)),M.response_max,
    M.room_limit.eventually (eventually_ge_atTop n)] with b h u v t q z hz
  rw [Real.dist_eq] at u
  exact ratio_error v (M.level_pos n) ((t n q).2 _) (h z hz) u

open scoped InnerProductSpace
theorem response_radial (n : ℕ) {i : Axis} (a : i ∈ side timeAxis)
    {z : Spacetime} (e : z timeAxis = 0) :
    M.continuumResponse n z = M.offAxis i n ‖z‖ := by
  have j (r : ℝ) (p : 0 < r) :
      M.data.density (spine timeAxis r + z) =
        M.data.density (Quartic.point timeAxis i r ‖z‖) := by
    have v : ‖Quartic.point timeAxis i r ‖z‖‖ > 0 :=
      Quartic.norm_pos (across_above a p _)
    apply Quartic.same M.covariant_density (norm_pos_iff.mp v)
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [Quartic.point_norm a,norm_add_sq_real,spine,real_inner_smul_left,axis_dot,e,
        norm_smul,axis_norm,Real.norm_of_nonneg p.le]
      ring
    rw [Quartic.point_time a,PiLp.add_apply,spine_self,e,add_zero]
  have k (r : ℝ) : (spine timeAxis r + z) + axis timeAxis = spine timeAxis (r+1) + z :=
    by rw [spine,spine,add_smul,one_smul,add_right_comm]
  have p := stamp_pos n
  rw [offAxis,Quartic.increment_point _ _ _ _ _ 0]
  simp only [continuumResponse,WilsonLaplace.increment,forward,k,
    show stamp n+1+1 = stamp n+2 by ring,j _ p,j (stamp n+1) (by positivity),
    j (stamp n+2) (by positivity)]
  ring

variable {D ε : ℝ}

/-- Uniform on every bounded interval of squared distance divided by time. -/
theorem uniform_scale {i : Axis} (a : i ∈ side timeAxis) (D : ℝ) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, r^2/stamp n ≤ D →
      |M.offAxis i n r / M.level n - shape (M.energyRate*(r^2/stamp n))| < ε := by
  by_contra q
  rw [eventually_atTop] at q
  push Not at q
  choose N u s v b using q
  have y : Tendsto N atTop atTop := tendsto_atTop_mono u tendsto_id
  have c (n : ℕ) : s n ^ 2 / stamp (N n) ∈ Icc 0 D :=
    ⟨div_nonneg (sq_nonneg _) (stamp_pos _).le,v n⟩
  obtain ⟨d,_,φ,k,g⟩ := isCompact_Icc.tendsto_subseq c
  have h := M.offAxis_along a (s:=fun n => s (φ n)) (y.comp k.tendsto_atTop) g
  have ct : Continuous (fun r => shape (M.energyRate*r)) := by unfold shape; fun_prop
  have l := (h.sub ((ct.tendsto d).comp g)).abs
  rw [sub_self,abs_zero] at l
  obtain ⟨n,t⟩ := (l.eventually (gt_mem_nhds p)).exists
  exact (b (φ n)).not_gt t

def spatialBall (n : ℕ) (D : ℝ) := {z : Spacetime | z timeAxis = 0 ∧ ‖z‖^2/stamp n ≤ D}

theorem ball_compact (n : ℕ) (D : ℝ) : IsCompact (spatialBall n D) := by
  have k : IsClosed (spatialBall n D) :=
    (isClosed_eq (coord timeAxis).continuous continuous_const).inter
      (isClosed_le (show Continuous (fun z : Spacetime => ‖z‖^2/stamp n) by fun_prop)
        (continuous_const (y:=D)))
  apply (isCompact_closedBall (0 : Spacetime) (sqrt (D*stamp n))).of_isClosed_subset k
  intro z h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_sqrt_of_sq_le ((div_le_iff₀ (stamp_pos n)).mp h.2)

/-- Control every spatial position in the search region simultaneously,
including the rounding of its coordinates in the original boxes. -/
theorem profile_uniform (D : ℝ) (p : 0 < ε) :
    ∀ᶠ x in lateBoxes, ∀ z, ∀ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D →
      |M.response x.2 x.1 (M.offset x.2 z e) / M.signal x -
        shape (M.energyRate*(‖z‖^2/stamp x.1))| < ε := by
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  apply eventually_curry_iff.mpr
  filter_upwards [M.uniform_scale a D (half_pos p)] with n h
  filter_upwards [M.ratio_uniform n (ball_compact n D) (fun _ b => b.1) (half_pos p)]
    with b k z e q
  have v := k z ⟨e,q⟩
  rw [M.response_radial n a e] at v
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add v (h ‖z‖ q)).trans_eq (add_halves ε))

theorem flat_ball (h : M.energyRate = 0) (D : ℝ) (p : 0 < ε) :
    ∀ᶠ x in lateBoxes, ∀ z, ∀ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D →
      (1-ε)*M.signal x < M.response x.2 x.1 (M.offset x.2 z e) := by
  filter_upwards [M.signal_pos,M.profile_uniform D p] with x v k z e q
  have a := k z e q
  rw [h,zero_mul,show shape 0 = 1 by norm_num [shape]] at a
  exact (lt_div_iff₀ v).mp (by linarith only [(abs_lt.mp a).1])

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SpatialSampling.positions
#print axioms WilsonPublicCheck.SpatialSampling.uniform_points
#print axioms WilsonPublicCheck.MatchedModel.response_uniform
#print axioms WilsonPublicCheck.MatchedModel.profile_uniform
#print axioms WilsonPublicCheck.MatchedModel.flat_ball
