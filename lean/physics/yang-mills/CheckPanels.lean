import CheckCuts

/-!
# A single finite sum on the unrefined Wilson family

Use standard basis vectors for the field labels and a countable
union of translated lattice grids for positions. A normalized
positive sum of the first M tests suffices. Its separation index
can vary with the volume and the mesh. Only one suitable sequence
of volumes is needed, and the mesh limit stays inside the volume
limit.

The final implication still requires a bound for these sums on a
realizing family. The existence input has the November public type.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonHankel

open WilsonDyadic

open WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- A raw token in a single slot. -/
def slot (D : WilsonData B C) (L R : Raw C) (x : Spacetime)
    (d : ℕ) (v : RawSpace (D.raw.width d)) : Raw C :=
  L ++ (x,D.raw.token ⟨d,v⟩)::R

theorem slot_eval (D : WilsonData B C) (L R : Raw C) (x : Spacetime) (d : ℕ)
    (N m : ℕ) (t : ℝ) :
    IsLinearMap ℂ (fun v => observable D (symmetric C) N m (shift t (slot D L R x d v))) := by
  let a := node C (symmetric C) N m (x + WilsonTime.along t)
  constructor
  · intro v w
    apply ContinuousMap.ext
    intro U
    rw [add_apply]
    have h := (D.raw.linear N m d a U).map_add v w
    simp only [slot,shift_append,observable,ContinuousMap.coe_mk,value_append]
    simp only [shift,move,value,List.map_cons,List.prod_cons]
    dsimp only [a] at h
    rw [h]; ring
  · intro z v
    apply ContinuousMap.ext
    intro U
    rw [smul_apply,smul_eq_mul]
    have h := (D.raw.linear N m d a U).map_smul z v
    simp only [slot,shift_append,observable,ContinuousMap.coe_mk,value_append]
    simp only [shift,move,value,List.map_cons,List.prod_cons]
    dsimp only [a] at h
    rw [h,smul_eq_mul]; ring

theorem delta_linear (D : WilsonData B C) (L R : Raw C) (x : Spacetime) (d : ℕ)
    (N m k i : ℕ) :
    IsLinearMap ℂ (fun v => insertionDelta D N m k i (slot D L R x d v)) := by
  let A := IsLinearMap.mk' _ (slot_eval D L R x d N m ((k:ℝ)*(i+1:ℕ)))
  let B' := IsLinearMap.mk' _ (slot_eval D L R x d N m ((k:ℝ)*i))
  exact (A-B').isLinear

def BasisToken (D : WilsonData B C) (v : C.Token) : Prop :=
  ∃ (d : ℕ) (i : Fin (D.raw.width d)), D.raw.token ⟨d,Pi.single i 1⟩ = v

def Basic (D : WilsonData B C) (w : Raw C) := ∀ u ∈ w, BasisToken D u.2

theorem slot_future (D : WilsonData B C) (L R : Raw C) (x : Spacetime) (d : ℕ)
    {u : C.Token} (h : L ++ (x,u)::R ∈ Future C) (v : RawSpace (D.raw.width d)) :
    slot D L R x d v ∈ Future C := by
  simpa only [Future,mem_ofPred_eq,Good,slot,List.map_append,List.map_cons] using h

def Response (D : WilsonData B C) (T : Hierarchy C) (k : ℕ) (w : Raw C) (i : ℕ) :=
  (16:ℝ)^i * stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i) k

def Controlled (D : WilsonData B C) (T : Hierarchy C) (k : ℕ) (w : Raw C) : Prop :=
  BddAbove (range (Response D T k w))

theorem controlled_sparse {k : ℕ} {w : Raw C} (a : Controlled D T k w) :
    sparse (kernel D T) (fun t => shift t w) k := by
  obtain ⟨A,hA⟩ := a
  refine ⟨A,Eventually.frequently (Eventually.of_forall ?_)⟩
  intro i
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hA (mem_range_self i)

theorem response_bound (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} {w : Raw C} (hw : w ∈ Future C)
    (a : sparse (kernel D T) (fun t => shift t w) k) (i : ℕ) :
    Response D T k w i ≤ Response D T k w 0 := by
  have u := (path D s hw).stride_bound (reflection_form D c hp s) (Nat.cast_nonneg k) a i
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at u
  simpa only [Response,pow_zero,one_mul,Nat.cast_zero,mul_zero] using u

theorem response_controlled (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} {w : Raw C} (hw : w ∈ Future C)
    (a : sparse (kernel D T) (fun t => shift t w) k) :
    Controlled D T k w := by
  refine ⟨Response D T k w 0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact response_bound D c hp s hw a i

theorem weighted_delta (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ)
    (w : Raw C) (u : ℕ × ℕ) (i : ℕ) :
    let N := u.2
    let m := p u.1
    let l := C.period m * C.denominator N
    have := C.probability
    weighted D p k w u i = 16^i *
      wallVariance (productLaw l C.haar) (density (action g l (C.beta N m)))
        (density_pos _) (front l (half C N m)) (insertionDelta D N m k i w) := rfl

/-- Control at the physical scale is closed under linear combinations
at a single insertion. The constants are allowed to depend on the word. -/
theorem slot_control (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ) (L R : Raw C) (x : Spacetime) (d : ℕ)
    (h : ∀ v, slot D L R x d v ∈ Future C)
    (a : ∀ i, Controlled D T k (slot D L R x d (Pi.single i 1)))
    (v : RawSpace (D.raw.width d)) : Controlled D T k (slot D L R x d v) := by
  let w := slot D L R x d
  let P := fun y => Controlled D T k (w y)
  have lim (y : RawSpace (D.raw.width d)) (i : ℕ) :
      Tendsto (fun b => weighted D p k (w y) b i) latticeLimit (𝓝 (Response D T k (w y) i)) :=
    weighted_limit D c hp s k (h y) i
  have z : P 0 := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    apply le_of_tendsto (lim 0 i)
    apply Eventually.of_forall
    intro b
    have := C.probability
    let l := IsLinearMap.mk' _ (delta_linear D L R x d b.2 (p b.1) k i)
    have iz : insertionDelta D b.2 (p b.1) k i (w 0) = 0 := map_zero l
    rw [weighted_delta,iz,wall_zero,mul_zero]
  have add (u v : RawSpace (D.raw.width d)) (a : P u) (b : P v) : P (u+v) := by
    obtain ⟨A,hA⟩ := a
    obtain ⟨B',hB⟩ := b
    refine ⟨2*(A+B'),?_⟩
    rintro _ ⟨i,rfl⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (hA (mem_range_self i)) (hB (mem_range_self i))) (by norm_num : (0:ℝ) ≤ 2))
    apply le_of_tendsto_of_tendsto (lim (u+v) i)
      ((tendsto_const_nhds (x := (2:ℝ))).mul ((lim u i).add (lim v i)))
    apply Eventually.of_forall
    intro t
    have := C.probability
    let F := insertionDelta D t.2 (p t.1) k i
    have q : F (w (u+v)) = F (w u) + F (w v) :=
      (delta_linear D L R x d t.2 (p t.1) k i).map_add u v
    simp only [weighted_delta]
    unfold F at q
    rw [q,← mul_add,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (wall_sum _ _ _ _ _ _) (by positivity)
  have mul (z : ℂ) (u : RawSpace (D.raw.width d)) (a : P u) : P (z • u) := by
    obtain ⟨A,hA⟩ := a
    refine ⟨‖z‖^2*A,?_⟩
    rintro _ ⟨i,rfl⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA (mem_range_self i)) (sq_nonneg ‖z‖))
    apply le_of_tendsto_of_tendsto (lim (z • u) i)
      ((tendsto_const_nhds (x := ‖z‖^2)).mul (lim u i))
    apply Eventually.of_forall
    intro t
    have := C.probability
    let F := insertionDelta D t.2 (p t.1) k i
    have q : F (w (z • u)) = z • F (w u) :=
      (delta_linear D L R x d t.2 (p t.1) k i).map_smul z u
    simp only [weighted_delta]
    unfold F at q
    rw [q,wall_scale,mul_left_comm]
  apply Pi.single_induction P v z add
  intro i m
  have h : (Pi.single i m : RawSpace (D.raw.width d)) = m • Pi.single i 1 := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne e]
  rw [h]
  exact mul m _ (a i)

/-- Testing one vector per elementary coordinate suffices, even when
the number and grades of insertions are unbounded. -/
theorem basis_test (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ)
    (b : ∀ w ∈ Future C, Basic D w → Controlled D T k w) : SparseBound D T k := by
  have a (L R : Raw C) (hR : Basic D R) (h : L ++ R ∈ Future C) :
      Controlled D T k (L ++ R) := by
    induction L using List.reverseRecOn generalizing R with
    | nil => exact b _ h hR
    | append_singleton L z ih =>
      rcases z with ⟨x,u⟩
      obtain ⟨⟨d,v⟩,rfl⟩ := D.raw.onto u
      rw [List.append_assoc,List.singleton_append] at h ⊢
      refine slot_control D c hp s k L R x d (slot_future D L R x d h) ?_ v
      intro i
      let t : Spacetime × C.Token := (x,D.raw.token ⟨d,Pi.single i 1⟩)
      refine ih (t::R) ?_ (slot_future D L R x d h _)
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hr
      · exact ⟨d,i,rfl⟩
      · exact hR y hr
  intro w hw
  apply controlled_sparse
  simpa only [List.append_nil] using a w [] (by simp [Basic]) (by simpa using hw)

def relabel (F : Spacetime → Spacetime) (w : Raw C) : Raw C :=
  w.map fun z => (F z.1,z.2)

def atPoints (w : Raw C) (F : Spacetime → Spacetime) : Points w.length :=
  WithLp.toLp 2 fun i => F (w.get i).1

theorem relabel_good (w : Raw C) (F : Spacetime → Spacetime) :
    Good (relabel F w) ↔ atPoints w F ∈ WilsonFamily.separated _ := by
  have e : (relabel F w).map Prod.fst = List.ofFn (fun i => F (w.get i).1) := by
    unfold relabel
    conv_lhs => rw [← List.ofFn_get w]
    simp only [List.map_ofFn,Function.comp_def]
  rw [Good,e,List.nodup_ofFn]
  rfl

theorem read_relabel (T : Hierarchy C) (w : Raw C) (F : Spacetime → Spacetime) :
    ObservablePhases.read T none (relabel F w) =
      T.correlation none (fun i => T.project (w.get i).2) (atPoints w F) := by
  have e : relabel F w = List.ofFn (fun i => (F (w.get i).1,(w.get i).2)) := by
    unfold relabel
    conv_lhs => rw [← List.ofFn_get w]
    rw [List.map_ofFn]
    rfl
  rw [e]
  exact read_ofFn _ _ _

theorem atPoints_limit (w : Raw C) {f : ℕ → Spacetime → Spacetime} {F : Spacetime → Spacetime}
    (a : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 (F x))) :
    Tendsto (fun N => atPoints w (f N)) atTop (𝓝 (atPoints w F)) := by
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin w.length => Spacetime)).tendsto
    (fun i => F (w.get i).1)).comp (tendsto_pi_nhds.mpr fun i => a _)

theorem read_converges (h : T.Reconstructed) (w : Raw C)
    {f : ℕ → Spacetime → Spacetime} {F : Spacetime → Spacetime}
    (a : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 (F x))) (u : Good (relabel F w)) :
    Tendsto (fun N => ObservablePhases.read T none (relabel (f N) w)) atTop
      (𝓝 (ObservablePhases.read T none (relabel F w))) := by
  have e := (relabel_good w F).mp u
  have d := (h.smooth none (fun i : Fin w.length => T.project (w.get i).2)).continuousOn
  simp only [read_relabel]
  exact (d.continuousAt ((WilsonFamily.separated _).isOpen.mem_nhds e)).tendsto.comp
    (atPoints_limit w a)

/-- Move both copies of a word at once. On the reflected copy the
change of positions is conjugated by time reversal. -/
def movePair (t : ℝ) (f : Spacetime → Spacetime) (x : Spacetime) :=
  if 0 < time x then f x + WilsonTime.along t else flip (f (flip x))

theorem flip_cont : Continuous (flip : Spacetime → Spacetime) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro j
  by_cases a : j = timeAxis
  · simp only [ite_eq_left a]
    exact (PiLp.continuous_apply 2 _ j).neg
  · simp only [ite_eq_right a]
    exact PiLp.continuous_apply 2 _ j

theorem movePair_word (D : WilsonData B C) {w : Raw C} (a : w ∈ Future C)
    (t : ℝ) (f : Spacetime → Spacetime) :
    relabel (movePair t f) (reflected D w ++ w) =
      reflected D (relabel f w) ++ shift t (relabel f w) := by
  rw [relabel,List.map_append]
  congr 1
  · have n (x : Spacetime × C.Token) (hx : x ∈ w.reverse) : ¬ 0 < time (flip x.1) := by
      rw [flip_time]
      exact not_lt_of_ge (neg_nonpos.mpr
        (a.2 x.1 (List.mem_map_of_mem (List.mem_reverse.mp hx))).le)
    simp only [reflected,relabel,← List.map_reverse,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x hx
    change (movePair t f (flip x.1), D.starToken x.2) = (flip (f x.1),D.starToken x.2)
    simp only [movePair,ite_eq_right (n x hx),flip_twice]
  · simp only [shift,relabel,move,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x hx
    simp only [movePair,ite_eq_left (a.2 x.1 (List.mem_map_of_mem hx))]

theorem relabel_id (w : Raw C) : relabel id w = w := by
  simp [relabel]

theorem trace_limit (D : WilsonData B C) (h : T.Reconstructed)
    {w : Raw C} (a : w ∈ Future C) {f : ℕ → Spacetime → Spacetime}
    (b : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 x)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => tracePair D T (relabel (f N) w) t) atTop (𝓝 (tracePair D T w t)) := by
  have p (x : Spacetime) : Tendsto (fun N => movePair t (f N) x) atTop (𝓝 (movePair t id x)) := by
    by_cases e : 0 < time x
    · simp only [movePair,ite_eq_left e,id_eq]
      exact (b x).add tendsto_const_nhds
    · simp only [movePair,ite_eq_right e,id_eq]
      exact (flip_cont.tendsto (flip x)).comp (b (flip x))
  have u : Good (relabel (movePair t id) (reflected D w ++ w)) := by
    rw [movePair_word D a,relabel_id]
    exact disjoint_halves D a (shift_future a ht)
  have e := read_converges h _ p u
  simp only [movePair_word D a,relabel_id] at e
  exact (Complex.continuous_re.tendsto _).comp e

theorem future_relabel {w : Raw C} (a : w ∈ Future C)
    {f : ℕ → Spacetime → Spacetime} (b : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, relabel (f N) w ∈ Future C := by
  have u := atPoints_limit (F := id) w b
  have v : atPoints w id ∈ WilsonFamily.separated _ := separated_list a.1
  have e : ∀ᶠ N in atTop, ∀ z ∈ w.toFinset, 0 < time (f N z.1) := by
    apply (eventually_all_finset _).mpr
    intro z hz
    have t : Continuous time := PiLp.continuous_apply 2 _ timeAxis
    exact ((t.tendsto z.1).comp (b z.1)).eventually (lt_mem_nhds
      (a.2 z.1 (List.mem_map_of_mem (List.mem_toFinset.mp hz))))
  filter_upwards [u.eventually ((WilsonFamily.separated _).isOpen.eventually_mem v),e] with N d y
  refine ⟨(relabel_good _ _).mpr d,?_⟩
  intro x hx
  simp only [relabel,List.map_map,Function.comp_def] at hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact y z (List.mem_toFinset.mpr hz)

theorem response_trace (D : WilsonData B C) (s : Samples T p) {w : Raw C}
    (hw : w ∈ Future C) (k i : ℕ) :
    Response D T k w i = 16^i * (tracePair D T w (2*(k*i:ℝ)+2*k) -
      2*tracePair D T w (2*(k*i:ℝ)+k) + tracePair D T w (2*(k*i:ℝ))) := by
  rw [Response,(path D s hw).stride_eq (by positivity) (Nat.cast_nonneg k)]

theorem response_converges (D : WilsonData B C) (h : T.Reconstructed)
    (s : Samples T p) {w : Raw C} (a : w ∈ Future C)
    {f : ℕ → Spacetime → Spacetime} (b : ∀ x, Tendsto (fun N => f N x) atTop (𝓝 x))
    (k i : ℕ) :
    Tendsto (fun N => Response D T k (relabel (f N) w) i) atTop (𝓝 (Response D T k w i)) := by
  have j {t : ℝ} := trace_limit D h a b (t := t)
  rw [response_trace D s a]
  apply Tendsto.congr' _ (tendsto_const_nhds.mul
    (((j (t := 2*(k*i:ℝ)+2*k) (by positivity)).sub
      (tendsto_const_nhds.mul (j (t := 2*(k*i:ℝ)+k) (by positivity)))).add
      (j (t := 2*(k*i:ℝ)) (by positivity))))
  filter_upwards [future_relabel a b] with N e
  exact (response_trace D s e k i).symm

/-- A countable family using the actual physical mesh, before
periodic identification, with standard coordinate vectors as labels. -/
abbrev Letter (D : WilsonData B C) := (Axis → ℤ) × (Σ d : ℕ, Fin (D.raw.width d))
abbrev Script (D : WilsonData B C) := ℕ × List (Letter D)

def located (C : WilsonFamily g) (N : ℕ) (v : Axis → ℤ) : Spacetime :=
  WithLp.toLp 2 fun j => C.mesh N * (v j : ℝ)

def stamp (D : WilsonData B C) (N : ℕ) (z : Letter D) : Spacetime × C.Token :=
  (located C N z.1,D.raw.token ⟨z.2.1,Pi.single z.2.2 1⟩)

def trial (D : WilsonData B C) (j : ℕ) : Raw C :=
  let a : Script D := Option.getD (Encodable.decode j) (0,[])
  let v := a.2.map (stamp D a.1)
  if v ∈ Future C then v else []

theorem trial_ok (D : WilsonData B C) (j : ℕ) : trial D j ∈ Future C := by
  unfold trial
  dsimp only
  split
  · assumption
  · simp [Future,Good]

def refineSites (C : WilsonFamily g) (N : ℕ) (x : Spacetime) :=
  located C N (symmetric C N x)

theorem refine_limit (C : WilsonFamily g) (x : Spacetime) :
    Tendsto (fun N => refineSites C N x) atTop (𝓝 x) := by
  exact ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto x.ofLp).comp
    (tendsto_pi_nhds.mpr fun j => symmetric_approx C x j)

theorem trial_exists (D : WilsonData B C) (N : ℕ) {w : Raw C} (u : Basic D w)
    (v : relabel (refineSites C N) w ∈ Future C) :
    ∃ j, trial D j = relabel (refineSites C N) w := by
  have r : ∃ l : List (Letter D), l.map (stamp D N) = relabel (refineSites C N) w := by
    clear v
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons x w ih =>
      obtain ⟨d,i,e⟩ := u x List.mem_cons_self
      obtain ⟨l,h⟩ := ih (fun y hy => u y (List.mem_cons_of_mem x hy))
      exact ⟨(symmetric C N x.1,⟨d,i⟩)::l,congrArg₂ List.cons (Prod.ext rfl e) h⟩
  obtain ⟨l,h⟩ := r
  refine ⟨Encodable.encode ((N,l) : Script D),?_⟩
  simp only [trial,Encodable.encodek,Option.getD_some,h,ite_eq_left v]

theorem countable_test (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (h : T.Reconstructed) (k : ℕ) :
    SparseBound D T k ↔ ∀ j, Controlled D T k (trial D j) := by
  constructor
  · intro b j
    exact response_controlled D c hp s (trial_ok D j) (b _ (trial_ok D j))
  intro a
  apply basis_test D c hp s k
  intro w hw u
  refine ⟨Response D T k w 0,?_⟩
  rintro _ ⟨i,rfl⟩
  have r := response_converges D h s hw (refine_limit C) k
  apply le_of_tendsto_of_tendsto (r i) (r 0)
  filter_upwards [future_relabel hw (refine_limit C)] with N hN
  obtain ⟨j,e⟩ := trial_exists D N u hN
  rw [← e]
  exact response_bound D c hp s (trial_ok D j) (controlled_sparse (a j)) i

/-- All inputs here are finite-volume Wilson data. The empty word
is used for codes that do not give a positive, separated product. -/
def tests (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (b : ℕ × ℕ) (j i : ℕ) :=
  weighted D p k (trial D j) b i

def boxHorizon (C : WilsonFamily g) (p : ℕ → ℕ) (k : ℕ) (b : ℕ × ℕ) :=
  horizon C k (p b.1)

def readings (D : WilsonData B C) (T : Hierarchy C) (k : ℕ) (j i : ℕ) :=
  Response D T k (trial D j) i

theorem tests_nonneg (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (b : ℕ × ℕ) (j i : ℕ) :
    0 ≤ tests D p k b j i := by
  have := C.probability
  rw [tests,weighted_delta]
  exact mul_nonneg (by positivity)
    (add_nonneg ((covariance _ _ _).nonneg _) ((covariance _ _ _).nonneg _))

theorem tests_limits (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k j i : ℕ) :
    Tendsto (fun b => tests D p k b j i) latticeLimit (𝓝 (readings D T k j i)) :=
  weighted_limit D c hp s k (trial_ok D j) i

theorem tests_segments (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (k j : ℕ) :
    ∀ᶠ b in latticeLimit, Segment (tests D p k b j) (boxHorizon C p k b) := by
  have w := trial_ok D j
  filter_upwards [visible_eventually D c hp k w] with b t
  exact (finite_segment D c p k w b _ (front_visible t)).scale

theorem tests_antitone (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} (a : SparseBound D T k) (j : ℕ) : Antitone (readings D T k j) := by
  apply antitone_nat_of_succ_le
  intro i
  have u := orbit_good (trial_ok D j) k i
  have t := response_bound D c hp s u (a _ u) 1
  simp only [Response,pow_one,pow_zero,Nat.cast_one,Nat.cast_zero,mul_one,mul_zero,
    one_mul,orbit,stride,shift_shift,add_zero,← add_assoc] at t
  simp only [readings,Response,stride,Nat.cast_succ,mul_add,mul_one,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left t (by positivity)

/-- Sum over an increasing family of finite experiments. The physical
duration k is fixed before any volume, mesh or separation is chosen. -/
def FiniteSumTest (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) : Prop :=
  Panels latticeLimit (boxHorizon C p k) (tests D p k)

def PairTest (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) : Prop :=
  Comparisons latticeLimit (boxHorizon C p k) (tests D p k)

theorem sums_iff (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (h : T.Reconstructed) {k : ℕ} (hk : 0 < k) :
    FiniteSumTest D p k ↔ SparseBound D T k := by
  constructor
  · intro a
    apply (countable_test D c hp s h k).mpr
    intro j
    have e := Panels.antitone a (tests_nonneg D p k) (tests_limits D c hp s k)
      (tests_segments D c hp k) j
    exact ⟨readings D T k j 0,by rintro _ ⟨i,rfl⟩; exact e (Nat.zero_le i)⟩
  · intro a
    have e : PairTest D p k := comparisons_of_antitone (tests_limits D c hp s k)
      (horizon_large C hp hk) (tests_antitone D c hp s a)
    exact Comparisons.panels e (tests_segments D c hp k)

theorem pairs_iff (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (h : T.Reconstructed) {k : ℕ} (hk : 0 < k) :
    PairTest D p k ↔ FiniteSumTest D p k := by
  refine ⟨fun e => Comparisons.panels e (tests_segments D c hp k),?_⟩
  intro a
  exact comparisons_of_antitone (tests_limits D c hp s k) (horizon_large C hp hk)
    (tests_antitone D c hp s ((sums_iff D c hp s h hk).mp a))

theorem gap_from_sum (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (a : FiniteSumTest D p k) : Disjoint (operatorEnergies T) (Ioo 0 (rate k)) := by
  have s := samples r hp h
  have b := reflection_form D c hp s
  have e := (sums_iff D c hp s h.reconstruction hk).mp a
  have z : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨P⟩ := h.vacuumSectors
  exact gap_of_phase_square h.reconstruction P z
    (phase_from_grid h.reconstruction s h.phaseCorrelations b z (sparse_grid s b z e))

/-- Test the unrefined lattice family. For every finite prefix, choose
arbitrarily large periods. At each chosen period there are arbitrarily
fine meshes at which some allowable separation passes the test. -/
def BoxCondition (D : WilsonData B C) (k : ℕ) : Prop :=
  FiniteSumTest D id k

theorem boxes_explicit (D : WilsonData B C) (k : ℕ) :
    BoxCondition D k ↔ ∀ M R, ∃ m ≥ R, ∀ S, ∃ N ≥ S, ∃ i,
      M ≤ i ∧ i ≤ horizon C k m ∧
      (∑ j ∈ Finset.range M,
        share j (measured D id k (trial D j) (m,N) 0) *
          (16^i * measured D id k (trial D j) (m,N) i)) ≤ 2 := by
  simp only [BoxCondition,FiniteSumTest,Panels,latticeLimit,frequently_curry_iff,
    frequently_atTop,WilsonHankel.total,tests,weighted,pow_zero,one_mul,boxHorizon,id_eq]

theorem reindex_test (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) :
    FiniteSumTest D p k ↔ Panels (atTop.curry atTop)
      (fun b : ℕ × ℕ => horizon C k (p b.1)) (fun b => tests D id k (p b.1,b.2)) := by
  have e : tests D p k = fun b : ℕ × ℕ => tests D id k (p b.1,b.2) := by
    funext b j i
    simp only [tests,weighted,measured,varianceAt,id_eq]
  rw [FiniteSumTest,e]
  rfl

theorem volume_selection (D : WilsonData B C) (k : ℕ) :
    BoxCondition D k ↔ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ q : ℕ → ℕ, StrictMono q → FiniteSumTest D (p ∘ q) k := by
  constructor
  · intro e
    obtain ⟨p,hp,v⟩ := Panels.select (H := horizon C k) (tests_nonneg D id k) e
    exact ⟨p,hp,fun q hq => (reindex_test D (p ∘ q) k).mpr (v q hq)⟩
  rintro ⟨p,hp,a⟩
  exact Panels.unselect (H := horizon C k) (f := tests D id k) hp ((reindex_test D p k).mp (a id strictMono_id))

theorem boxes_from_refinement (D : WilsonData B C) (c : WilsonTrajectory B C)
    (hp : StrictMono p) (s : Samples T p) (h : T.Reconstructed)
    {k : ℕ} (hk : 0 < k) (a : SparseBound D T k) : BoxCondition D k :=
  Panels.unselect (H := horizon C k) (f := tests D id k) hp
    ((reindex_test D p k).mp ((sums_iff D c hp s h hk).mpr a))

/-- Starting with the actual unrefined trajectory and its realizing
data, the successful boxes select a continuum hierarchy. -/
theorem choose_hierarchy {G : {g : GaugeGroup // g.IsSimple}}
    {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) (D : WilsonData B run.family) (V : PeriodPointTable run.family)
    (f : FixedPointReturns run.family V)
    (a : ∀ (p : ℕ → ℕ) (hp : StrictMono p), let u := run.refine p hp
      ContinuumLimit D V (p ∘ u.indices) u.hierarchy)
    {k : ℕ} (hk : 0 < k) (e : BoxCondition D k) :
    ∃ M : NovemberModel G, Disjoint (operatorEnergies M.hierarchy) (Ioo 0 (rate k)) := by
  obtain ⟨p,hp,t⟩ := (volume_selection D k).mp e
  let M : NovemberModel G := ⟨B,run,r,p,hp⟩
  exact ⟨M,gap_from_sum r.1 f M.strict (a p hp) hk
    (t _ (run.refine p hp).increasing)⟩

/-- One scalar inequality on the bare family would suffice. In
particular there is no estimate on an unknown reconstructed model
in the remaining input. -/
theorem november_from_boxes (construction : NovemberExistence)
    (estimate : ∀ (g : GaugeGroup), g.IsSimple → ∀ {B : Maxwell.Reference g}
      {run : Construction g}, run.Realizes B → ∀ (D : WilsonData B run.family)
      (V : PeriodPointTable run.family), FixedPointReturns run.family V →
      (∀ (p : ℕ → ℕ) (hp : StrictMono p), let u := run.refine p hp
        ContinuumLimit D V (p ∘ u.indices) u.hierarchy) →
      ∃ k : ℕ, 0 < k ∧ BoxCondition D k) :
    NovemberTarget := by
  intro G
  obtain ⟨B,run,a⟩ := construction G.val G.property
  obtain ⟨D,V,r,h⟩ := a.2
  obtain ⟨k,hk,e⟩ := estimate _ G.property a D V r h
  obtain ⟨M,v⟩ := choose_hierarchy (G := G) a D V r h hk e
  obtain ⟨z,p,u⟩ := M.spectrum_facts
  exact ⟨M,z,p,u,rate k,rate_pos (by positivity),v⟩

theorem obstruction (D : WilsonData B C) (c : WilsonTrajectory B C)
    (r : FixedPointReturns C V) (hp : StrictMono p) (h : ContinuumLimit D V p T)
    {k : ℕ} (hk : 0 < k) (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate k))) :
    ∃ (j n : ℕ) (q A : ℝ), 1 < q ∧ 0 < A ∧ ∀ᶠ b in latticeLimit,
      ∀ M, j < M → ∀ i, n ≤ i → i ≤ horizon C k (p b.1) →
        A*q^i ≤ WilsonHankel.total (tests D p k b) M i := by
  have s := samples r hp h
  have e : ¬ ∀ j, Antitone (readings D T k j) := by
    intro a
    have y := comparisons_of_antitone (tests_limits D c hp s k) (horizon_large C hp hk) a
    exact fail (gap_from_sum c r hp h hk (Comparisons.panels y (tests_segments D c hp k)))
  obtain ⟨j,b⟩ := not_forall.mp e
  obtain ⟨q,A,n,u,v,t⟩ := total_obstruction (tests_nonneg D p k)
    (tests_limits D c hp s k) (tests_segments D c hp k) b
  exact ⟨j,n,q,A,u,v,t⟩

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.basis_test
#print axioms WilsonPublicCheck.Reflected.countable_test
#print axioms WilsonPublicCheck.Reflected.sums_iff
#print axioms WilsonPublicCheck.Reflected.pairs_iff
#print axioms WilsonPublicCheck.Reflected.volume_selection
#print axioms WilsonPublicCheck.Reflected.choose_hierarchy
#print axioms WilsonPublicCheck.Reflected.november_from_boxes
#print axioms WilsonPublicCheck.Reflected.obstruction
