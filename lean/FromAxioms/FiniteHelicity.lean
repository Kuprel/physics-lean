import FromAxioms.Helicity

/-!
# Finite polarization spaces for a massless particle

The subgroup fixing a future lightlike momentum contains two commuting
null rotations, called shifts in `Helicity`. We show directly at group
level that these shifts disappear on any finite-dimensional unitary
polarization space with continuous rotations.

For any small nonzero angle a prescribed shift is the commutator of a
rotation by that angle and another shift. The latter shift can be very
large, but its operator still preserves norms. In finite dimension the
rotation tends to the identity uniformly on unit vectors. This forces
the prescribed shift to act as the identity.

These are statements about the little group at fixed nonzero momentum.
They do not assume that the space of all wave functions has finite dimension.
-/

namespace FromAxioms.FiniteHelicity

open Helicity Filter Topology Complex
noncomputable section

/-- For any small positive turn, moving the center of the turn can
produce any prescribed displacement in the little group. -/
theorem shifted_center (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    ∃ x y : ℝ, rotation t * shift x y = shift x y * (shift a b * rotation t) := by
  let c := Real.cos t - 1
  let s := Real.sin t
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd : 0 < c^2 + s^2 := by positivity
  let x := (c*a + s*b)/(c^2 + s^2)
  let y := (c*b - s*a)/(c^2 + s^2)
  refine ⟨x,y,?_⟩
  rw [← mul_assoc, shift_mul, shift_mul_rotation, Helicity.rotation, shift, move_mul]
  simp only [zero_add, add_zero]
  have eq : Real.cos t = c + 1 := by unfold c; ring
  rw [eq]
  change move (x * (c + 1) - y*s) (x*s + y*(c + 1)) t = _
  congr 1 <;> unfold x y <;> field_simp <;> ring

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- In a finite-dimensional isometric action, continuity of turns on
each state suffices. No generator or continuity in the shifts is used. -/
theorem trivial_by_small_turns {G : Type*} [Group G] (U : G →* Module.End ℂ W)
    (rot : ℝ → G) (rot0 : rot 0 = 1) (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rot t) v) 0)
    (g : G) (center : ∀ t ∈ Set.Ioo 0 Real.pi, ∃ q, rot t * q = q * (g * rot t)) :
    U g = 1 := by
  let R := fun t => LinearMap.toContinuousLinearMap (U (rot t))
  have cont : ContinuousAt R 0 := continuousAt_clm_apply.mpr turn
  ext v
  change U g v = v
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have lim : Tendsto (fun t => 2 * ‖R t - R 0‖ * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
    have h := (((cont.sub (continuousAt_const (y := R 0))).norm.const_mul 2).mul_const ‖v‖).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,small,ht⟩ := ((lim.eventually (gt_mem_nhds pos)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT Real.pi_pos))).exists
  obtain ⟨q,eq⟩ := center t ht
  have est (w : W) : ‖U (rot t) w - w‖ ≤ ‖R t - R 0‖ * ‖w‖ := by
    have e := (R t - R 0).le_opNorm w
    change ‖U (rot t) w - U (rot 0) w‖ ≤ _ at e
    rwa [rot0, map_one, Module.End.one_apply] at e
  have first : ‖U g v - U g (U (rot t) v)‖ ≤ ‖R t - R 0‖ * ‖v‖ := by
    rw [← map_sub, unit, norm_sub_rev]
    exact est v
  have second : ‖U g (U (rot t) v) - v‖ ≤ ‖R t - R 0‖ * ‖v‖ := by
    have e := est (U q v)
    rw [← Module.End.mul_apply, ← map_mul, eq, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, ← map_sub, unit, unit] at e
    exact e
  have bound := dist_triangle (U g v) (U g (U (rot t) v)) v
  simp only [dist_eq_norm] at bound
  exact small.not_ge ((bound.trans (add_le_add first second)).trans_eq (by ring))

theorem shifts_trivial (U : littleGroup →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotation t) v) 0)
    (a b : ℝ) : U (shift a b) = 1 := by
  exact trivial_by_small_turns U Helicity.rotation rotation_zero unit turn (shift a b)
    (fun _ ht => by obtain ⟨x,y,e⟩ := shifted_center a b ht; exact ⟨_,e⟩)

/-- Restrict a representation with reflections to its proper subgroup. -/
def inclusion : littleGroup →* fullLittleGroup where
  toFun g := ⟨(g : properFrames).val, by
    apply MulAction.mem_stabilizer_iff.mpr
    exact MulAction.mem_stabilizer_iff.mp g.2⟩
  map_mul' _ _ := rfl
  map_one' := rfl

theorem shifts_trivial_with_mirror (U : fullLittleGroup →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotationM t) v) 0)
    (a b : ℝ) : U (shiftM a b) = 1 :=
  shifts_trivial (U.comp inclusion) (fun g => unit (inclusion g)) turn a b

/-- A continuous one-parameter character has a derivative. Its integral
from x to x+b equals the value at x times a fixed nonzero integral. -/
theorem smooth_character {f : ℝ → ℂ} (add : ∀ x y, f (x+y) = f x * f y)
    (one : f 0 = 1) (h : ContinuousAt f 0) : DifferentiableAt ℝ f 0 := by
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    have c : ContinuousAt f (x-x) := by rwa [sub_self]
    have e : (fun y => f x * f (y-x)) = f := by
      funext y
      rw [← add, add_sub_cancel]
    rw [← e]
    exact (c.comp (f := fun y => y - x) (continuousAt_id.sub continuousAt_const)).const_mul _
  let F := fun t => ∫ x in (0:ℝ)..t, f x
  have deriv (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  obtain ⟨b,hb⟩ : ∃ b, F b ≠ 0 := by
    by_contra! hzero
    have eq : F = fun _ => 0 := funext hzero
    have d := deriv 0
    rw [eq,one] at d
    exact one_ne_zero (d.unique (hasDerivAt_const 0 (0:ℂ)))
  have eq : f = fun x => (F (x+b) - F x)/F b := by
    funext x
    apply (eq_div_iff hb).mpr
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    unfold F
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 x) (cont.intervalIntegrable x (x+b))]
    simp_rw [← add]
    rw [intervalIntegral.integral_comp_add_left, add_zero]
  rw [eq]
  exact (((deriv (0+b)).differentiableAt.comp 0
    (differentiableAt_id.add_const b)).sub (deriv 0).differentiableAt).div_const _

/-- Only continuity at the identity is needed in the one-state case. -/
theorem continuous_character (χ : littleGroup →* ℂˣ)
    (h : ContinuousAt (fun t => (χ (rotation t) : ℂ)) 0) :
    ∃ n : ℤ, χ = helicity n := by
  refine character_eq_helicity χ (smooth_character ?_ ?_ h)
  · intro x y
    rw [← rotation_add, map_mul, Units.val_mul]
  · rw [rotation_zero, map_one, Units.val_one]

/-- A commuting family has a common eigenvector. Choose a smallest nonzero
invariant subspace. The eigenspace of any one operator inside it is again
invariant under the whole family, so it has to fill that subspace. -/
theorem common_eigenvector [Nontrivial W] {ι : Type*} (A : ι → Module.End ℂ W)
    (comm : ∀ i j, A i * A j = A j * A i) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, ∃ z : ℂ, A i v = z • v := by
  classical
  let stable := fun S : Submodule ℂ W => ∀ i, ∀ x ∈ S, A i x ∈ S
  let P := fun k : ℕ => ∃ S : Submodule ℂ W, S ≠ ⊥ ∧ stable S ∧ Module.finrank ℂ S = k
  have ex : ∃ k, P k := ⟨_,⊤,top_ne_bot,fun _ _ _ => trivial,rfl⟩
  obtain ⟨S,hS,hs,rank⟩ := Nat.find_spec ex
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  refine ⟨v,hn,fun i => ?_⟩
  let L : Module.End ℂ S := (A i).restrict (hs i)
  obtain ⟨z,hz⟩ := L.exists_eigenvalue
  obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
  let T := S ⊓ (A i).eigenspace z
  have nz : T ≠ ⊥ := by
    refine (Submodule.ne_bot_iff T).mpr ⟨w,⟨w.2,Module.End.mem_eigenspace_iff.mpr ?_⟩,?_⟩
    · exact congrArg Subtype.val hw.apply_eq_smul
    · exact fun e => hw.2 (Subtype.ext e)
  have ht : stable T := by
    intro j x hx
    refine ⟨hs j x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [← Module.End.mul_apply, comm, Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
  have eq : T = S := Submodule.eq_of_le_of_finrank_le inf_le_left
    (rank.le.trans (Nat.find_min' ex ⟨T,nz,ht,rfl⟩))
  have h : v ∈ T := eq.symm ▸ hv
  exact ⟨z, Module.End.mem_eigenspace_iff.mp h.2⟩

/-- Existence of a helicity state at fixed null momentum. No helicity
vector is assumed in the input. -/
theorem helicity_state [Nontrivial W] (U : littleGroup →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotation t) v) 0) :
    ∃ (n : ℤ) (v : W), v ≠ 0 ∧ ∀ g, U g v = (helicity n g : ℂ) • v := by
  have commute (x y : ℝ) : U (rotation x) * U (rotation y) =
      U (rotation y) * U (rotation x) := by
    rw [← map_mul, ← map_mul, rotation_add, rotation_add, add_comm]
  obtain ⟨v,hv,h⟩ := common_eigenvector (fun t => U (rotation t)) commute
  have eig (g : littleGroup) : ∃ z : ℂ, U g v = z • v := by
    obtain ⟨a,b,t,rfl⟩ := exists_move g
    rw [← shift_mul_rotation, map_mul, shifts_trivial U unit turn, one_mul]
    exact h t
  choose z hz using eig
  let χ : littleGroup →* ℂ := {
    toFun := z
    map_one' := smul_left_injective ℂ hv (by
      change z 1 • v = (1 : ℂ) • v
      rw [← hz, map_one, Module.End.one_apply, one_smul])
    map_mul' := fun g k => smul_left_injective ℂ hv (by
      change z (g*k) • v = (z g * z k) • v
      rw [← hz, map_mul, Module.End.mul_apply, hz, map_smul, hz, smul_smul, mul_comm]) }
  have hc : ContinuousAt (fun t => (χ.toHomUnits (rotation t) : ℂ)) 0 := by
    change ContinuousAt (fun t => z (rotation t)) 0
    rw [(isClosedEmbedding_smul_left (𝕜 := ℂ) hv).isInducing.continuousAt_iff]
    simpa only [Function.comp_def, ← hz] using turn v
  obtain ⟨n,he⟩ := continuous_character χ.toHomUnits hc
  refine ⟨n,v,hv,fun g => ?_⟩
  rw [← he]
  exact hz g

omit [FiniteDimensional ℂ W] in
/-- An irreducible action with an invariant line has dimension one. -/
theorem line_fills {G : Type*} [Group G] (U : G →* Module.End ℂ W)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    {v : W} (hv : v ≠ 0) (line : ∀ g, ∃ z : ℂ, U g v = z • v) :
    Module.finrank ℂ W = 1 := by
  have stable : ∀ g, ∀ x ∈ ℂ ∙ v, U g x ∈ ℂ ∙ v := by
    intro g x hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨a,e⟩ := line g
    rw [map_smul,e,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rcases irr _ stable with e | e
  · exact absurd (Submodule.span_singleton_eq_bot.mp e) hv
  · have dim := finrank_span_singleton (K := ℂ) hv
    rwa [e, finrank_top] at dim

/-- The ordinary proper little group has precisely one helicity on an
irreducible finite polarization space. The integer labels the entire action. -/
theorem proper_classification [Nontrivial W] (U : littleGroup →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotation t) v) 0)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ W = 1 ∧ ∃ n : ℤ, ∀ g v, U g v = (helicity n g : ℂ) • v := by
  obtain ⟨n,v,hv,e⟩ := helicity_state U unit turn
  have dim := line_fills U irr hv (fun g => ⟨_,e g⟩)
  refine ⟨dim,n,fun g x => ?_⟩
  have top : ℂ ∙ v = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top, dim, finrank_span_singleton hv])
  obtain ⟨a,rfl⟩ := (Submodule.span_singleton_eq_top_iff ℂ v).mp top x
  rw [map_smul, e, smul_comm]

/-- A zero-helicity state and its reflection have a nonzero even or
odd combination. That combination spans an invariant line. -/
theorem zero_helicity (U : fullLittleGroup →* Module.End ℂ W)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤)
    {v : W} (hv : v ≠ 0) (fixed : ∀ a b t, U (moveM a b t) v = v) :
    Module.finrank ℂ W = 1 ∧ (U mirrorM = 1 ∨ U mirrorM = -1) := by
  have flip (a b t : ℝ) : U (moveM a b t) (U mirrorM v) = U mirrorM v := by
    have e := mirrorM_mul_moveM a (-b) (-t)
    rw [neg_neg,neg_neg] at e
    rw [← Module.End.mul_apply, ← map_mul, ← e, map_mul, Module.End.mul_apply, fixed]
  obtain ⟨w,hw,hwf,par⟩ : ∃ w : W, w ≠ 0 ∧ (∀ a b t, U (moveM a b t) w = w) ∧
      (U mirrorM w = w ∨ U mirrorM w = -w) := by
    by_cases h : v + U mirrorM v = 0
    · exact ⟨v,hv,fixed,Or.inr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))⟩
    refine ⟨_,h,fun a b t => ?_, Or.inl ?_⟩
    · rw [map_add, fixed, flip]
    · rw [map_add, ← Module.End.mul_apply, ← map_mul, mirrorM_mul_mirrorM, map_one,
        Module.End.one_apply, add_comm]
  have line (g : fullLittleGroup) : ∃ z : ℂ, U g w = z • w := by
    obtain ⟨a,b,t,rfl|rfl⟩ := exists_moveM g
    · exact ⟨1,by rw [hwf, one_smul]⟩
    · rw [map_mul, Module.End.mul_apply]
      rcases par with eq|eq
      · exact ⟨1,by rw [eq, hwf, one_smul]⟩
      · exact ⟨-1,by rw [eq, map_neg, hwf, neg_one_smul]⟩
  have dim := line_fills U irr hw line
  have top : ℂ ∙ w = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,dim,finrank_span_singleton hw])
  refine ⟨dim,?_⟩
  rcases par with eq|eq
  · left
    ext x
    obtain ⟨a,rfl⟩ := (Submodule.span_singleton_eq_top_iff ℂ w).mp top x
    rw [map_smul,eq,Module.End.one_apply]
  · right
    ext x
    obtain ⟨a,rfl⟩ := (Submodule.span_singleton_eq_top_iff ℂ w).mp top x
    rw [map_smul,eq,smul_neg,LinearMap.neg_apply,Module.End.one_apply]

/-- With reflections included there is one parity state at helicity
zero, or a pair of opposite nonzero helicities. -/
theorem mirror_classification [Nontrivial W] (U : fullLittleGroup →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (turn : ∀ v, ContinuousAt (fun t => U (rotationM t) v) 0)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ (n : ℤ) (v : W), v ≠ 0 ∧
      (∀ t : ℝ, U (rotationM t) v = Complex.exp (-(n * t) * I) • v) ∧
      (∀ t : ℝ, U (rotationM t) (U mirrorM v) = Complex.exp (n * t * I) • U mirrorM v) ∧
      ((n = 0 ∧ Module.finrank ℂ W = 1 ∧ (U mirrorM = 1 ∨ U mirrorM = -1)) ∨
       (n ≠ 0 ∧ Module.finrank ℂ W = 2 ∧ LinearIndependent ℂ ![v,U mirrorM v])) := by
  obtain ⟨n,v,hv,e⟩ := helicity_state (U.comp inclusion) (fun g => unit (inclusion g)) turn
  have rot (t : ℝ) : U (rotationM t) v = Complex.exp (-((n : ℝ) * t) * I) • v := by
    have r := e (rotation t)
    rw [helicity_rotation] at r
    push_cast
    exact r
  refine ⟨n,v,hv,by simpa using rot,by simpa using mirror_flips_helicity U n v rot,?_⟩
  by_cases hn : n = 0
  · refine Or.inl ⟨hn,zero_helicity U irr hv ?_⟩
    intro a b t
    have r := e (move a b t)
    rw [helicity_move, hn] at r
    simp at r
    exact r
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact Or.inr ⟨hn,finrank_eq_two U (shifts_trivial_with_mirror U unit turn) irr n h v hv rot,
    two_states U n h v hv rot⟩

end
end FromAxioms.FiniteHelicity
