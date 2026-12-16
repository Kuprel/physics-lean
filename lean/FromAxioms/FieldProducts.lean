import FromAxioms.BulkPackets

/-!
# Centered products of distinct forward scalar fields

The transfer estimate starts with powers of nonnegative smearings.
Extract the term linear in a new smearing, testing against an arbitrary
algebraic functional vanishing on the subspace. This polarization
argument only needs nonnegative perturbations of the original source.
-/
namespace FromAxioms.FieldProducts
open QuarticLattice BulkState BulkCorrelations BulkDistribution
open PositiveTime ScalarTransfer BulkPackets Filter Finset
open SmearFourth (Weak)
noncomputable section
section
variable {E : Type} [CommRing E] [Algebra ℝ E]

private theorem slope (L : E →ₗ[ℝ] ℝ) (x y : E) (n : ℕ) (w : E) :
    HasDerivAt (fun s : ℝ => L (w*(x+s • y)^n)) ((n:ℝ)*L (w*y*x^(n-1))) 0 := by
  induction n generalizing w with
  | zero => simpa using hasDerivAt_const (0:ℝ) (L w)
  | succ n ih =>
    have e (s : ℝ) : L (w*(x+s • y)^(n+1)) =
        L (w*x*(x+s • y)^n) + s*L (w*y*(x+s • y)^n) := by
      rw [pow_succ',← mul_assoc,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        map_add,map_smul,smul_eq_mul]
    simp_rw [e]
    have h := (ih (w*x)).add ((hasDerivAt_id' (0:ℝ)).mul (ih (w*y)))
    simp only [Pi.add_def,Pi.mul_def,zero_smul,add_zero,one_mul,zero_mul] at h
    convert h using 1 <;> try rfl
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one,Nat.succ_sub_one,pow_succ,
        show w*x*y*x^k = w*y*(x^k*x) by ring]
      push_cast
      ring

theorem extract (S : Submodule ℝ E) (w x y : E) (k : ℕ)
    (p : ∀ s : ℝ, 0 ≤ s → w*(x+s • y)^(k+1) ∈ S) : w*y*x^k ∈ S := by
  by_contra bad
  obtain ⟨L,q,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have z : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) ((↑(k+1:ℕ):ℝ)*L (w*y*x^k)) (Set.Ici 0) 0 := by
    have a (s : ℝ) (hs : 0 ≤ s) : 0 = L (w*(x+s • y)^(k+1)) := by
      have v : L (w*(x+s • y)^(k+1)) ∈ S.map L := ⟨_,p s hs,rfl⟩
      rw [h,Submodule.mem_bot] at v
      exact v.symm
    exact (slope L x y (k+1) w).hasDerivWithinAt.congr (fun s hs => a s hs) (a 0 le_rfl)
  have e := (z.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((hasDerivWithinAt_const (0:ℝ) (Set.Ici 0) (0:ℝ)).derivWithin (uniqueDiffWithinAt_Ici _))
  exact q ((mul_eq_zero.mp e).resolve_left (by positivity))
end

variable {t : ℝ} (ht : Weak t)

def Allowed (x : algebra ht) : Prop :=
  ∃ u : Word, x = field ht u.h

theorem combine {x y : algebra ht} (a : Allowed ht x) (b : Allowed ht y)
    {s : ℝ} (p : 0 ≤ s) : Allowed ht (x+s • y) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  let f (n : ℕ) (i : Site n) := u.f n i+s*v.f n i
  have h (n : ℕ) : Sample (u.M+s*v.M) (f n) := by
    refine ⟨fun i => add_nonneg ((u.h n).pos i) (mul_nonneg p ((v.h n).pos i)),
      fun i => ?_,?_⟩
    · rw [add_mul,mul_assoc]
      exact add_le_add ((u.h n).cell i) (mul_le_mul_of_nonneg_left ((v.h n).cell i) p)
    simp only [f,sum_add_distrib,← mul_sum]
    exact add_le_add (u.h n).total (mul_le_mul_of_nonneg_left (v.h n).total p)
  have l : Short f := by
    obtain ⟨C,a⟩ := u.support
    obtain ⟨D,b⟩ := v.support
    refine ⟨max C D,?_⟩
    filter_upwards [a,b] with n hn kn
    intro i hi
    by_cases e : u.f n i = 0
    · have k : v.f n i ≠ 0 := by intro z; exact hi (by simp [f,e,z])
      exact (kn i k).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    exact (hn i e).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  refine ⟨⟨_,_,h,l,1⟩,?_⟩
  apply Subtype.ext
  funext n z
  change PolynomialComparison.X (u.f n) z + s*PolynomialComparison.X (v.f n) z =
    PolynomialComparison.X (f n) z
  simp only [PolynomialComparison.X,f,add_mul,sum_add_distrib,mul_sum,mul_assoc]

def allWords : Submodule ℝ (algebra ht) :=
  (words ht).comap (show algebra ht →ₗ[ℝ] algebra ht from
    { toFun := center ht
      map_add' := by intros; simp only [center,map_add,add_smul]; abel
      map_smul' := by intros; simp [center,smul_sub,smul_smul] })

def Rich (u : algebra ht) : Prop :=
  ∀ x, Allowed ht x → ∀ k : ℕ, u*x^k ∈ allWords ht

theorem one : Rich ht 1 := by
  rintro _ ⟨x,rfl⟩ k
  rw [one_mul]
  exact Future.atom (ht := ht) { x with k := k }

theorem more {u y : algebra ht} (p : Rich ht u) (q : Allowed ht y) : Rich ht (u*y) :=
  fun _ h _ => extract _ _ _ _ _ (fun _ hs => p _ (combine ht h q hs) _)

theorem next {u : algebra ht} (p : Rich ht u) {f : Test} (a : Slab f) : Rich ht (u*Φ ht f) := by
  have b : Slab (-f) := by
    obtain ⟨C,h⟩ := a
    exact ⟨C,fun z e => h z (by simpa using e)⟩
  have m {g : Test} (h : Slab g) : Allowed ht (field ht (samplePart g)) :=
    ⟨⟨_,_,samplePart g,BulkPackets.short h,1⟩,rfl⟩
  intro x h k
  change u*(field ht (samplePart f)-field ht (samplePart (-f)))*x^k ∈ _
  rw [mul_sub,sub_mul]
  exact (allWords ht).sub_mem (more ht p (m a) x h k) (more ht p (m b) x h k)

variable {I : Type} {f : I → Test}

theorem products (s : Finset I) (h : ∀ i, Slab (f i)) :
    Future ht (center ht (∏ i ∈ s, Φ ht (f i))) := by
  classical
  have q : Rich ht (∏ i ∈ s, Φ ht (f i)) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact one ht
    | @insert i s hi ih => rw [prod_insert hi,mul_comm]; exact next ht ih (h i)
  have a := q _ ⟨ThinBand.word,rfl⟩ 0
  rw [pow_zero,mul_one] at a
  exact a

open BulkSymmetry ForwardShift TransferSupport
open scoped InnerProductSpace
open Topology

def move (s : ℝ) := T ht (clock s)

def Strong (x : algebra ht) := ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s < r →
  state ht ((move ht s x - x)^2) < ε

def Weakly (x : algebra ht) := ∀ G : algebra ht,
  Tendsto (fun s => state ht (move ht s x * G)) (𝓝[>] 0) (𝓝 (state ht (x*G)))

theorem test {x : algebra ht} (p : Strong ht x) (G : ℝ → algebra ht) {C : ℝ}
    (b : ∀ s, state ht ((G s)^2) ≤ C) :
    Tendsto (fun s => state ht ((move ht s x-x)*G s)) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : 0 ≤ C := (BulkState.positive ht (G 0)).trans (b 0)
  obtain ⟨r,a,h⟩ := p (ε^2/(C+1)) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)] with s u v
  rw [dist_zero_right,Real.norm_eq_abs]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [sq_abs]
  refine (BulkDistribution.cs ht _ _).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left ((b s).trans (le_add_of_nonneg_right zero_le_one))
    (BulkState.positive ht _)).trans_lt ((lt_div_iff₀ (by positivity)).mp (h s u v))

theorem strong {x : algebra ht} (p : Weakly ht x) : Strong ht x := by
  intro ε hε
  let c := state ht (x^2)
  have k := (((p x).const_mul 2).const_sub c).add_const c
  have l : Tendsto (fun s => state ht ((move ht s x-x)^2)) (𝓝[>] 0) (𝓝 0) := by
    rw [show c-2*state ht (x*x)+c = 0 by unfold c; rw [sq]; ring] at k
    refine k.congr fun s => ?_
    rw [sub_sq,two_mul (move ht s x),add_mul,map_add,map_sub,map_add,two_mul,
      move,T,← Motion.pow,Motion.state_eq]
  obtain ⟨r,a,b⟩ := Metric.tendsto_nhdsWithin_nhds.mp l ε hε
  refine ⟨r,a,fun s hs hr => ?_⟩
  have z := b (show s ∈ Set.Ioi (0:ℝ) from hs) (by simpa [Real.dist_eq,abs_of_pos hs] using hr)
  rw [dist_zero_right,Real.norm_eq_abs] at z
  exact (le_abs_self _).trans_lt z

theorem weak {x : algebra ht} (p : Strong ht x) : Weakly ht x := by
  intro G
  have a := test ht p (fun _ => G) (C := state ht (G^2)) (fun _ => le_rfl)
  simp only [sub_mul,map_sub] at a
  simpa only [zero_add,sub_add_cancel] using a.add_const (state ht (x*G))

set_option maxHeartbeats 500000 in
theorem times {x y : algebra ht} (p : Strong ht x) (q : Strong ht y) :
    Strong ht (x*y) := by
  apply strong
  intro G
  have b (s : ℝ) : state ht ((move ht s y * G)^2) ≤ state ht ((y^2)^2)+state ht ((G^2)^2) := by
    let v := move ht s y
    have h := BulkState.positive ht (v^2-G^2)
    rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at h
    rw [mul_pow]
    have a : state ht ((v^2)^2) = state ht ((y^2)^2) := by
      rw [show v = Motion.act ht (tick (clock s)) y from rfl,
        ← Motion.pow,← Motion.pow,Motion.state_eq]
    rw [← a]
    change state ht (v^2*G^2) ≤ _
    linarith only [h,BulkState.positive ht (v^2),BulkState.positive ht (G^2)]
  have r := (test ht p (fun s => move ht s y * G) b).add (weak ht q (x*G))
  rw [zero_add,show y*(x*G) = x*y*G by ring] at r
  apply r.congr
  intro s
  rw [← map_add,move,T,Motion.mul ht _ x y]
  apply congrArg (state ht)
  ring

theorem strong_prod (s : Finset I) (f : I → Test) :
    Strong ht (∏ i ∈ s, Φ ht (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    intro ε p
    refine ⟨1,zero_lt_one,fun u _ _ => ?_⟩
    simpa only [show move ht u 1 = 1 from rfl,sub_self,zero_pow (by decide : 2 ≠ 0),map_zero] using p
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact times ht (fun _ p => near ht (f i) p) ih

open BulkTransport (Agree)
open PlaneReflection (reflect)

structure Packet where
  length : ℕ
  f : Fin length → Test
  slab : ∀ i, Slab (f i)

def obs (u : Packet) := ∏ i, Φ ht (u.f i)
def back (u : Packet) := ∏ i, Φ ht (reflect (u.f i))
def shifted (u : Packet) (s : ℝ) := ∏ i, Φ ht (BulkTransport.translate (s,0) (u.f i))

theorem transport (g : Motion) (s : Finset I) (f k : I → Test)
    (h : ∀ i, Agree ht (Motion.act ht g (Φ ht (f i))) (Φ ht (k i))) :
    Agree ht (Motion.act ht g (∏ i ∈ s, Φ ht (f i))) (∏ i ∈ s, Φ ht (k i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact fun _ => rfl
  | @insert i s hi ih =>
    intro G
    rw [prod_insert hi,prod_insert hi,Motion.mul,mul_assoc,h i,mul_left_comm,
      ih,mul_left_comm,mul_assoc]

theorem reflect_obs (u : Packet) : Agree ht (Motion.act ht mirror (obs ht u)) (back ht u) :=
  transport ht mirror univ u.f _ (fun i => PlaneReflection.action ht (u.f i))

theorem shift_obs (u : Packet) {s : ℝ} (hs : 0 < s) :
    Agree ht (move ht s (obs ht u)) (shifted ht u s) :=
  transport ht (tick (clock s)) univ u.f _ (fun i => BulkPackets.moved ht hs (u.f i))

def raw (u : Packet) : words ht :=
  ⟨center ht (obs ht u),products ht univ u.slab⟩

variable {ht} (A : Model ht)
theorem regularity (u : Packet) : A.j (raw ht u) ∈ regular A := by
  change ContinuousAt (fun s => P A s (A.j (raw ht u))) 0
  apply Metric.continuousAt_iff.mpr
  intro ε e
  obtain ⟨r,hr,k⟩ := strong_prod ht univ u.f (ε^2) (pow_pos e 2)
  refine ⟨r,hr,fun {s} hs => ?_⟩
  rw [initial A le_rfl]
  rcases le_or_gt s 0 with p|p
  · rw [initial A p,dist_self]; exact e
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos p] at hs
  rw [dist_eq_norm,P,dif_pos p,transfer,A.action,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 e.le
  rw [← real_inner_self_eq_norm_sq,A.gram]
  change pairing ht (move ht s (center ht (obs ht u))-center ht (obs ht u))
    (move ht s (center ht (obs ht u))-center ht (obs ht u)) < _
  have z : move ht s (center ht (obs ht u)) - center ht (obs ht u) =
      move ht s (obs ht u) - obs ht u := by
    rw [center,map_sub,map_smul,show move ht s 1 = 1 from rfl,sub_sub_sub_cancel_right]
  rw [z]
  exact (BulkPackets.reflected_le _).trans_lt (k s p hs)

def vector (u : Packet) : regular A := ⟨A.j (raw ht u),regularity A u⟩

def ket (u : Packet) : ScalarHamiltonian.K A :=
  ComplexOrbit.pack (state ht (obs ht u)) (vector A u) 0

theorem inner (u v : Packet) {s : ℝ} (hs : 0 ≤ s) :
    ⟪vector A u,ScalarHamiltonian.motion A s (vector A v)⟫_ℝ =
    state ht (back ht u*shifted ht v s) - state ht (obs ht u)*state ht (obs ht v) := by
  change ⟪A.j (raw ht u),P A s (A.j (raw ht v))⟫_ℝ = _
  have a : ⟪A.j (raw ht u),P A s (A.j (raw ht v))⟫_ℝ =
      pairing ht (move ht s (center ht (obs ht v))) (center ht (obs ht u)) := by
    rcases hs.eq_or_lt with e|p
    · rw [← e,initial A le_rfl,A.gram,move,show clock 0 = 0 by ext; simp [clock,rounded],
        ForwardShift.zero,PositiveTime.symm]
      rfl
    rw [P,dif_pos p,transfer,A.action,A.gram]
    exact PositiveTime.symm ht _ _
  have b : Agree ht (move ht s (obs ht v)) (shifted ht v s) := by
    rcases hs.eq_or_lt with e|p
    · rw [← e,move,show clock 0 = 0 by ext; simp [clock,rounded],ForwardShift.zero]
      have k (x : Test) : BulkTransport.translate (0,0) x = x := by ext z; exact congrArg x (sub_zero z)
      simp only [shifted,k]
      exact fun _ => rfl
    exact shift_obs ht v p
  rw [a,pairing,move,T,ForwardShift.adjoint,ForwardShift.adjoint,TransferDecay.centered,
    Motion.state_eq,Motion.state_eq,mul_comm (state ht (obs ht v))]
  rw [show Motion.act ht (tick (clock s)) (obs ht v) = move ht s (obs ht v) from rfl,
    b,mul_comm,reflect_obs ht]

theorem matrix (u v : Packet) {s : ℝ} (hs : 0 ≤ s) :
    ⟪ket A u,(ScalarHamiltonian.flow A).T s (ket A v)⟫_ℂ =
      (state ht (back ht u*shifted ht v s) : ℂ) := by
  change ComplexOrbit.form (ket A u) (ComplexOrbit.pack (state ht (obs ht v))
    (ScalarHamiltonian.motion A s (vector A v)) (ScalarHamiltonian.motion A s 0)) = _
  rw [map_zero]
  simp only [ket,ComplexOrbit.form,ComplexOrbit.vac,ComplexOrbit.R,ComplexOrbit.J,
    ComplexOrbit.pack,inner_zero_left,inner_zero_right,add_zero,sub_zero,
    Complex.ofReal_zero,zero_mul,Complex.conj_ofReal]
  rw [inner A u v hs]
  push_cast
  ring

/-- Two packets may contain different numbers of insertions and
different signed Schwartz tests. The single complex variable translates
the entire second packet relative to the reflected first one. -/
theorem continuation (u v : Packet) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W HeatBoundary.lower ∧ Continuous W ∧
      (∀ s : ℝ, 0 ≤ s → W (-(s:ℂ)*Complex.I) =
        (state ht (back ht u*shifted ht v s) : ℂ)) ∧
      (∀ s : ℝ, 0 ≤ s → |state ht (back ht u*shifted ht v s) -
        state ht (obs ht u)*state ht (obs ht v)| ≤
        ‖vector A u‖ * (Real.exp (-s/16)*‖vector A v‖)) ∧
      ∀ r : ℝ, Tendsto (fun s : ℝ => W (r-s*Complex.I)) (𝓝[>] 0)
        (𝓝 ⟪ket A u,(ScalarHamiltonian.realTime A).U r (ket A v)⟫_ℂ) := by
  refine ⟨ScalarBoundary.W A (ket A u) (ket A v),ScalarBoundary.analytic A _ _,
    HeatBoundary.continuous _ _ _ _,fun s hs => ?_,fun s hs => ?_,ScalarBoundary.boundary A _ _⟩
  · rw [ScalarBoundary.W,HeatBoundary.imaginary,matrix A u v hs]
  rw [← inner A u v hs,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (TransferSupport.decay A hs (vector A v).val) (norm_nonneg _))

end
end FromAxioms.FieldProducts
