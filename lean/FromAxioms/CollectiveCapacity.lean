import FromAxioms.CollectiveBound

/-!
# Classical capacity of a finite memoryless classical-to-quantum channel

Rates are in nats per use. Messages have equal prior probabilities and
one measurement on the entire output word guesses the message. A rate
is achievable if every positive error tolerance can be met for all
sufficiently large block lengths.
-/
namespace FromAxioms.CollectiveCapacity
open Matrix Holevo ChannelWords Schumacher GreedyPacking ConditionalTypical CollectiveBound
open Real Filter Topology
open scoped ComplexOrder
noncomputable section

variable {X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
  {W : X → Matrix D D ℂ} {r : ℝ}

def achievable (W : X → Matrix D D ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, 0 < k ∧ n*r ≤ log k ∧ code (fun x : Word X n => tensor W x) k ε

def capacity (W : X → Matrix D D ℂ) := sSup {r | achievable W r}

def optimum (W : X → Matrix D D ℂ) := sSup (values W)

theorem direct {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1)
    (hr : 0 ≤ r) (gap : r < chi p W) : achievable W r := by
  classical
  let δ := (chi p W - r) / 4
  have hd : 0 < δ := by unfold δ; linarith
  refine ⟨hr,?_⟩
  intro ε he
  let v := (average_pos hp hw).isHermitian.eigenvalues
  let j := joint p (eigen hw)
  have va : Tendsto (loss v δ) atTop (𝓝 0) :=
    concentration (average_pos hp hw).eigenvalues_nonneg
      (eigen_sum (average_pos hp hw) (average_trace hs ht)) hd
  have ia : Tendsto (loss p δ) atTop (𝓝 0) := concentration hp hs hd
  have ja : Tendsto (loss j δ) atTop (𝓝 0) :=
    concentration (p := j) (fun z => mul_nonneg (hp z.1) ((hw z.1).eigenvalues_nonneg z.2))
      (joint_mass hs (fun i => eigen_sum (hw i) (ht i))) hd
  have ea : Tendsto (fun n : ℕ => 2 * exp (-((n:ℝ)*δ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).const_mul 2
  have lim : Tendsto (fun n => loss v δ n + (loss p δ n + loss j δ n) +
      2 * exp (-((n:ℝ)*δ))) atTop (𝓝 0) := by
    simpa only [zero_add] using (va.add (ia.add ja)).add ea
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  let k := ⌈exp (n*r)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (exp_pos _)
  refine ⟨k,hk,(le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _),
    coding hp hs hw ht δ n k hk ?_⟩
  change loss v δ n + (loss p δ n + loss j δ n) + 2 * exp (-((n:ℝ)*δ)) < ε at hn
  refine le_trans (add_le_add_right ?_ _) hn.le
  have bound : (k:ℝ) ≤ 2 * exp (n*r) := by
    have h := (Nat.ceil_lt_add_one (exp_pos (n*r)).le).le
    have h1 : 1 ≤ exp (n*r) := one_le_exp (by positivity)
    unfold k
    linarith
  calc
    _ ≤ 2 * exp (n*r) * exp (-(n:ℝ)*(chi p W - 3*δ)) :=
      mul_le_mul_of_nonneg_right bound (exp_pos _).le
    _ = _ := by rw [mul_assoc,← exp_add]; unfold δ; ring_nf

variable [Nonempty X]

omit [Fintype X] in
theorem zero (_hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1) :
    achievable W 0 := by
  refine ⟨le_rfl,fun ε h => Eventually.of_forall fun n =>
    ⟨1,by decide,by simp,fun _ _ => Classical.arbitrary X,fun _ => 1,
      fun _ => PosSemidef.one,by simp,?_⟩⟩
  simp [Fano.uniform,tensor_trace ht,h.le]

omit [Nonempty X] in
theorem upper (hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1) :
    optimum W ∈ upperBounds (values W) := by
  have bounded : BddAbove (values W) := by
    refine ⟨log (Fintype.card D),?_⟩
    rintro _ ⟨p,hp,hs,rfl⟩
    exact chi_le_log hp hs hw ht
  exact fun _ h => le_csSup bounded h

theorem rate_bound (hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1)
    (hr : achievable W r) : r ≤ optimum W := by
  have hb := upper hw ht
  have hn : 0 ≤ optimum W := hb zero_value
  by_contra! h
  have pos : 0 < r := hn.trans_lt h
  let ε := (r - optimum W) / (2*r)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have small : ε < 1 := by unfold ε; rw [div_lt_iff₀ (by positivity)]; linarith
  have gap : 0 < (1-ε)*r - optimum W := by
    have e : ε*r = (r-optimum W)/2 := by unfold ε; field_simp
    linarith
  obtain ⟨n,⟨k,hk,rate,ok⟩,big⟩ :=
    ((hr.2 ε he).and ((tendsto_natCast_atTop_atTop.atTop_mul_const gap).eventually
      (eventually_gt_atTop (log 2)))).exists
  have bd := (mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr small.le)).trans
    (converse hb hw ht hk ok)
  linarith

/-- The Holevo–Schumacher–Westmoreland capacity formula. -/
theorem capacity_eq (hw : ∀ x, (W x).PosSemidef) (ht : ∀ x, (W x).trace = 1) :
    capacity W = optimum W := by
  have ne : {r | achievable W r}.Nonempty := ⟨0,zero hw ht⟩
  have bound : optimum W ∈ upperBounds {r | achievable W r} :=
    fun _ h => rate_bound hw ht h
  have nz : 0 ≤ capacity W := le_csSup ⟨_,bound⟩ (show (0:ℝ) ∈ {r | achievable W r} from zero hw ht)
  refine le_antisymm (csSup_le ne (fun _ h => bound h)) ?_
  by_contra! h
  obtain ⟨r,hr,lt⟩ := exists_between h
  obtain ⟨_,⟨p,hp,hs,rfl⟩,gap⟩ :=
    exists_lt_of_lt_csSup (show (values W).Nonempty from ⟨_,zero_value⟩) lt
  exact hr.not_ge (le_csSup ⟨_,bound⟩ (direct hp hs hw ht (nz.trans hr.le) gap))

end
end FromAxioms.CollectiveCapacity
