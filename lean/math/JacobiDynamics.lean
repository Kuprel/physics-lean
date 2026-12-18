import math.JacobiMoments
import math.PhaseCharge
import math.BoundaryDuality

/-!
# Inverse dynamics on a finite energy ladder

Combine a tridiagonal observable with arbitrary diagonal time evolution.
We can identify the coefficients and the energies using the ordinary
moments and two time samples of each returned amplitude. The two time
steps need only have irrational ratio. No frequency range is prescribed.
-/

namespace Theory.JacobiMoments
noncomputable section
open CyclicDictionary PhaseCharge
open scoped InnerProductSpace ComplexConjugate

variable {n k : ℕ} {a b c d E F : ℕ → ℝ} {s t : ℝ}

def evolve (E : ℕ → ℝ) (t : ℝ) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => phase (-E i.val) t * x i)

theorem evolve_apply (E : ℕ → ℝ) (t : ℝ) (x : Space n) (i : Fin (n+1)) :
    evolve E t x i = phase (-E i.val) t * x i := rfl

theorem conjugate (q t : ℝ) : conj (phase q t) = phase q (-t) := by
  simp [phase,Complex.real_smul,← Complex.exp_conj]

theorem phase_continuous (q : ℝ) : Continuous (phase q) := by unfold phase; fun_prop

theorem phase_unique {q r : ℝ} (irr : Irrational (s/t))
    (u : phase q s = phase r s) (v : phase q t = phase r t) : q = r := by
  have dense : DenseRange (fun x : times s t => x.val) := by
    rw [DenseRange,Subtype.range_coe_subtype]
    exact dense_addSubgroupClosure_pair_iff.mpr irr
  have eq : phase q = phase r := by
    refine dense.equalizer (phase_continuous q) (phase_continuous r) (funext fun x => ?_)
    rcases x with ⟨x,hx⟩
    change phase q x = phase r x
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> assumption
    | zero => simp [phase]
    | add a b _ _ ha hb => rw [phase_add,phase_add,ha,hb]
    | neg a _ ha => rw [← conjugate,← conjugate,ha]
  have e := phase_rate q
  rw [eq] at e
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (e.unique (phase_rate r)))

theorem flow (E : ℕ → ℝ) (n : ℕ) : Flow (evolve (n := n) E) where
  zero := by intro x; ext i; simp [evolve_apply,phase]
  add := by intro s t x; ext i; simp [evolve_apply,phase_add,mul_assoc]

theorem time_paired (E : ℕ → ℝ) (n : ℕ) : Paired (evolve (n := n) E) Neg.neg := by
  intro t x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply,evolve_apply,map_mul,conjugate,mul_assoc,mul_left_comm]

theorem stationary (h : E 0 = 0) (t : ℝ) (n : ℕ) :
    evolve E t (vac n) = vac n := by
  ext i
  rw [evolve_apply]
  by_cases e : i.val = 0
  · simp [e,h,phase]
  have z : vac n i = 0 := if_neg e
  rw [z,mul_zero]

def letter (a b : ℕ → ℝ) (_ : Unit) (x : Space n) := step a b x

abbrev Label := ℝ ⊕ Unit

def letters (r : ℕ) : List Label := List.replicate r (.inr ())

def excited (n : ℕ) (E a b : ℕ → ℝ) := word (act (evolve E) (letter a b)) (vac n)

def datum (n : ℕ) (E a b : ℕ → ℝ) := response (act (evolve E) (letter a b)) (vac n)

theorem powers (n : ℕ) (E a b : ℕ → ℝ) (r : ℕ) :
    excited n E a b (letters r) = orbit n a b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [letters,List.replicate_succ]
    exact congrArg (step a b) ih

theorem data_moment (n : ℕ) (E a b : ℕ → ℝ) (r : ℕ) :
    datum n E a b (letters r) = moment n a b r :=
  congrArg (inner ℂ (vac n)) (powers n E a b r)

theorem regular (E a : ℕ → ℝ) (hb : Positive b n) :
    Regular (vac n) (evolve E) (letter a b) id where
  total := by
    intro x hx
    apply total a hb
    intro m
    rw [← powers n E]
    exact hx _
  time := time_paired _ _
  observable := fun _ => paired _ _
  continuous := by
    intro x
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i => (phase_continuous _).mul continuous_const

/-- An echo places the time evolution between two identical strings. -/
def echo (n : ℕ) (E a b : ℕ → ℝ) (r : ℕ) (t : ℝ) :=
  ⟪orbit n a b r,evolve E t (orbit n a b r)⟫_ℂ

def echoWord (r : ℕ) (t : ℝ) : List Label := letters r ++ .inl t :: letters r

theorem data_echo (E a : ℕ → ℝ) (hb : Positive b n) (r : ℕ) (t : ℝ) :
    datum n E a b (echoWord r t) = echo n E a b r t := by
  have e := gram (Ω := vac n) (regular E a hb).paired (letters r) (.inl t :: letters r)
  change ⟪excited n E a b (letters r),evolve E t (excited n E a b (letters r))⟫_ℂ = _ at e
  rw [powers] at e
  simpa [datum,echoWord,letters,echo] using e.symm

theorem echo_difference (h : Prefix a b c d k) (hk : k ≤ n)
    (f : ∀ i, i < k → E i = F i) (t : ℝ) :
    echo n E a b k t - echo n F c d k t =
    ↑(weight b k ^ 2) * (phase (-E k) t - phase (-F k) t) := by
  let i : Fin (n+1) := ⟨k,by omega⟩
  have l : orbit n a b k i = ↑(weight b k) := leading a b i
  rw [echo,echo,← h.orbit_eq n,PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [evolve_apply,evolve_apply,l]
    simp only [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_pow]
    change phase (-E k) t * _ * _ - phase (-F k) t * _ * _ = _
    ring
  · intro j _ hne
    have ne : j.val ≠ k := fun e => hne (Fin.ext e)
    rcases ne.lt_or_gt with u|u
    · rw [evolve_apply,evolve_apply,f _ u,sub_self]
    simp [support n a b k j u]
  · simp


/-- Two prescribed time delays distinguish all the accessible energies.
The comparison works without a bound on their size and with degeneracies. -/
theorem energies (h : Prefix a b c d k) (hb : Positive b n) (hk : k ≤ n)
    (irr : Irrational (s/t))
    (eq : ∀ j, j ≤ k → echo n E a b j s = echo n F c d j s ∧
      echo n E a b j t = echo n F c d j t) :
    ∀ j, j ≤ k → E j = F j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have f : ∀ i, i < j → E i = F i := fun i lt => ih i lt (by omega)
    have p : Prefix a b c d j := fun i lt => h i (by omega)
    have e (r : ℝ) (hr : echo n E a b j r = echo n F c d j r) :
        phase (-E j) r = phase (-F j) r := by
      have z := (echo_difference p (hj.trans hk) f r).symm.trans (sub_eq_zero.mpr hr)
      have nn := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hb.weight_pos (hj.trans hk)).ne')
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nn)
    exact neg_injective (phase_unique irr (e _ (eq j hj).1) (e _ (eq j hj).2))

def Readings (n : ℕ) (s t : ℝ) (E a b F c d : ℕ → ℝ) : Prop :=
  (∀ j, j ≤ 2*n+1 → moment n a b j = moment n c d j) ∧
    ∀ j, j ≤ n → echo n E a b j s = echo n F c d j s ∧
      echo n E a b j t = echo n F c d j t

def Coefficients (n : ℕ) (E a b F c d : ℕ → ℝ) : Prop :=
  Prefix a b c d n ∧ a n = c n ∧ ∀ j, j ≤ n → E j = F j

theorem Coefficients.same (h : Coefficients n E a b F c d) :
    evolve (n := n) E = evolve F ∧ letter (n := n) a b = letter c d := by
  constructor
  · funext r x
    ext j
    rw [evolve_apply,evolve_apply,h.2.2 _ (by omega)]
  funext i x
  ext j
  exact h.1.same (x := x) (fun _ h => by omega) j (fun _ => h.2.1) (by omega)

theorem identify_dynamics (hb : Positive b n) (hd : Positive d n) (irr : Irrational (s/t)) :
    Readings n s t E a b F c d ↔ Coefficients n E a b F c d := by
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨p,ha⟩ := (identify_odd hb hd le_rfl).mp m
    exact ⟨p,ha,energies p hb le_rfl irr e⟩
  intro h
  have eq : datum n E a b = datum n F c d := by rw [datum,datum,h.same.1,h.same.2]
  refine ⟨(identify_odd hb hd le_rfl).mpr ⟨h.1,h.2.1⟩,?_⟩
  intro i _
  constructor <;> rw [← data_echo E a hb,← data_echo F c hd,eq]

variable {R S : Type*} {l : Filter R} [l.NeBot] {Z W : S → ℂ}
  {p : S → R → List (ℂ × List Label)}

/-- With a shared convergent source prescription, the exact dictionary
for two independent ladders needs only linearly many scalar comparisons. -/
theorem ladder_duality (hb : Positive b n) (hd : Positive d n) (irr : Irrational (s/t))
    (z : Generates l p (vac n) (evolve E) (letter a b) Z)
    (w : Generates l p (vac n) (evolve F) (letter c d) W) :
    Duality (vac n) (vac n) (evolve E) (evolve F) (letter a b) (letter c d) Z W ↔
      Readings n s t E a b F c d := by
  constructor
  · intro h
    obtain ⟨T,u⟩ := h.dictionary
    have eq : datum n E a b = datum n F c d := funext u.responses
    constructor
    · intro j _
      rw [← data_moment n E,← data_moment n F,eq]
    intro j _
    constructor <;> rw [← data_echo E a hb,← data_echo F c hd,eq]
  intro r
  obtain ⟨et,eo⟩ := ((identify_dynamics hb hd irr).mp r).same
  rw [et,eo] at z ⊢
  exact ⟨LinearIsometryEquiv.refl ℂ _,rfl,fun _ _ => rfl,fun _ _ => rfl,
    source_eq z w (fun _ => rfl)⟩

end
end Theory.JacobiMoments
