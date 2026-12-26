import math.Holevo

/-!
# Quantum random access codes

Average error is bounded separately for each requested bit. Pair every word
with its bit flip. Replacing the pair by its average preserves the other
errors while increasing the mean entropy by at least log 2 − h(ε).
-/

noncomputable section
namespace Theory.RandomAccess
open Matrix Shannon EntropyContinuity Holevo Real Finset
open scoped ComplexOrder

variable {X N : Type} [Fintype X] [Fintype N] [DecidableEq N]
  {A B E : Matrix N N ℂ} {n m : ℕ} {ε : ℝ}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev State (A : Matrix N N ℂ) := A.PosSemidef ∧ A.trace = 1
abbrev Test (E : Matrix N N ℂ) := E.PosSemidef ∧ (1-E).PosSemidef

def mean (f : X → ℝ) := ∑ x, Fano.uniform X x * f x

theorem mean_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (Fano.uniform_nonneg x)

theorem mean_const [Nonempty X] (r : ℝ) : mean (fun _ : X => r) = r := by
  rw [mean,← sum_mul,Fano.uniform_sum Fintype.card_pos,one_mul]

theorem mean_add (f g : X → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_pair (f : X → ℝ) (e : Equiv.Perm X) :
    mean (fun x => (f x + f (e x))/2) = mean f := by
  have a : mean (fun x => f (e x)) = mean f :=
    Equiv.sum_comp e (fun x => Fano.uniform X x * f x)
  rw [mean,show (∑ x, Fano.uniform X x * ((f x + f (e x))/2)) =
    (mean f + mean (fun x => f (e x))) / 2 by
      simp only [mean,← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib]]
  rw [a]; ring

def toggle (i : Fin n) (x : Word n) (j : Fin n) := if j = i then !(x j) else x j

def flip (i : Fin n) : Equiv.Perm (Word n) :=
  Function.Involutive.toPerm (toggle i) (by
    intro x
    funext j
    by_cases h : j = i <;> simp [toggle,h])

@[simp] theorem flip_eq (i : Fin n) (x : Word n) : flip i x i = !(x i) := by
  change toggle i x i = _
  simp [toggle]

theorem flip_ne {i j : Fin n} (h : j ≠ i) (x : Word n) : flip i x j = x j := by
  change toggle i x j = _
  simp [toggle,h]

def wrong (E : Matrix N N ℂ) (b : Bool) := if b then 1-E else E
def miss (A E : Matrix N N ℂ) (b : Bool) := (A * wrong E b).trace.re
def mix (A B : Matrix N N ℂ) := (1/2 : ℝ) • A + (1/2 : ℝ) • B

theorem wrong_test (h : Test E) (b : Bool) : Test (wrong E b) := by
  cases b
  · exact h
  · simpa [Test,wrong] using And.intro h.2 h.1

theorem miss_range (h : State A) (he : Test E) (b : Bool) : miss A E b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨p,q,_⟩ := Capacity.born_probability_valid _ _ h.1 h.2
    (wrong_test he b).1 (wrong_test he b).2
  exact ⟨p,q⟩

theorem mix_state (a : State A) (b : State B) : State (mix A B) := by
  refine ⟨(a.1.smul (by norm_num : (0:ℝ) ≤ 1/2)).add
    (b.1.smul (by norm_num : (0:ℝ) ≤ 1/2)),?_⟩
  rw [mix,trace_add,trace_smul,trace_smul,a.2,b.2,Complex.real_smul]
  norm_num

theorem miss_mix (A B E : Matrix N N ℂ) (b : Bool) :
    miss (mix A B) E b = (miss A E b + miss B E b)/2 := by
  simp only [miss,mix,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

/-- Fano and Holevo on just two equally likely messages. The test may be
oriented either way, depending on the chosen member of the pair. -/
theorem binary_gain (ha : State A) (hb : State B) (he : Test E) (b : Bool) :
    log 2 + (vonNeumann 1 A + vonNeumann 1 B)/2 ≤
      vonNeumann 1 (mix A B) + binEntropy ((miss A E b + miss B E (!b))/2) := by
  let R := fun j : Bool => if j then A else B
  let T := fun j : Bool => if j then wrong E (!b) else wrong E b
  have st (i : Bool) : State (R i) := by cases i <;> first | exact ha | exact hb
  have ht (i : Bool) : (T i).PosSemidef := by
    cases i
    · exact (wrong_test he b).1
    · exact (wrong_test he (!b)).1
  have hs : ∑ j, T j = 1 := by cases b <;> simp [T,wrong,Fintype.sum_bool]
  let P := fun i => readout T (R i)
  have ho i := measurement_odds (R i) (st i).1 (st i).2 T ht hs
  have hp : ∀ i y, 0 ≤ P i y := fun i => (ho i).1
  have hq : ∀ i, ∑ y, P i y = 1 := fun i => (ho i).2
  have low := Fano.fano (X := Bool) (by decide) hp hq id
  have high := holevo (p := Fano.uniform Bool) Fano.uniform_nonneg (fun i => (st i).1) ht hs
  have h := low.trans high
  have err : Fano.error (Fano.uniform Bool) P id = (miss A E b + miss B E (!b))/2 := by
    simp only [Fano.error,Fintype.sum_bool,id_eq,
      show (univ.erase true : Finset Bool) = {false} by decide,
      show (univ.erase false : Finset Bool) = {true} by decide,sum_singleton]
    norm_num [P,T,R,Fano.uniform,readout,miss]
    ring
  change log _ - binEntropy (Fano.error _ P id) - _ ≤ _ at h
  rw [err,chi] at h
  have av : average (Fano.uniform Bool) R = mix A B := by
    simp [average,Fano.uniform,Fintype.sum_bool,mix,R]
  rw [av] at h
  norm_num [Fintype.sum_bool,Fano.uniform,R] at h
  linarith only [h]

def bitError (R : Word n → Matrix N N ℂ) (E : Matrix N N ℂ) (i : Fin n) :=
  mean fun x => miss (R x) E (x i)

def eraseBit (R : Word n → Matrix N N ℂ) (i : Fin n) (x : Word n) :=
  mix (R x) (R (flip i x))

theorem preserved (R : Word n → Matrix N N ℂ) (E : Matrix N N ℂ)
    {i j : Fin n} (h : j ≠ i) :
    bitError (eraseBit R i) E j = bitError R E j := by
  simpa only [bitError,eraseBit,miss_mix,flip_ne h] using
    mean_pair (fun x => miss (R x) E (x j)) (flip i)

def meanEntropy (R : Word n → Matrix N N ℂ) := mean fun x => vonNeumann 1 (R x)

theorem increment {R : Word n → Matrix N N ℂ} (hr : ∀ x, State (R x))
    (he : Test E) (i : Fin n) (herr : bitError R E i ≤ ε) (half : ε ≤ 1/2) :
    log 2 - binEntropy ε + meanEntropy R ≤ meanEntropy (eraseBit R i) := by
  let f (x : Word n) := miss (R x) E (x i)
  let g (x : Word n) := (f x + f (flip i x))/2
  have mg : mean g = bitError R E i := mean_pair f (flip i)
  have hg (x : Word n) : g x ∈ Set.Icc (0:ℝ) 1 := by
    have a : f x ∈ Set.Icc (0:ℝ) 1 := miss_range (hr x) he _
    have b : f (flip i x) ∈ Set.Icc (0:ℝ) 1 := miss_range (hr _) he _
    unfold g
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  have he₀ : 0 ≤ mean g := sum_nonneg fun x _ => mul_nonneg (Fano.uniform_nonneg x) (hg x).1
  have le := mg.trans_le herr
  have hε : ε ≤ 2⁻¹ := by rwa [one_div] at half
  have hb : mean (fun x => binEntropy (g x)) ≤ binEntropy ε := by
    have j := strictConcave_binEntropy.concaveOn.le_map_sum
      (fun x _ => Fano.uniform_nonneg (X := Word n) x) (Fano.uniform_sum Fintype.card_pos)
      (fun x _ => hg x)
    exact j.trans (binEntropy_strictMonoOn.monotoneOn ⟨he₀,le.trans hε⟩
      ⟨he₀.trans le,hε⟩ le)
  have pair (x : Word n) :
      log 2 + (vonNeumann 1 (R x) + vonNeumann 1 (R (flip i x)))/2 ≤
      vonNeumann 1 (eraseBit R i x) + binEntropy (g x) := by
    simpa only [g,f,flip_eq,eraseBit] using binary_gain (hr x) (hr (flip i x)) he (x i)
  have a := mean_le pair
  rw [mean_add,mean_const,mean_pair (fun x => vonNeumann 1 (R x)),mean_add] at a
  unfold meanEntropy
  linarith only [a,hb]

theorem counting (S : Finset (Fin n)) (R : Word n → Matrix N N ℂ)
    (hr : ∀ x, State (R x)) (E : Fin n → Matrix N N ℂ) (he : ∀ i, Test (E i))
    (herr : ∀ i ∈ S, bitError R (E i) i ≤ ε) (half : ε ≤ 1/2) :
    S.card * (log 2 - binEntropy ε) + meanEntropy R ≤ log (Fintype.card N) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    have a := mean_le (fun x => (entropy_range (hr x).1 (hr x).2).2)
    rw [mean_const] at a
    simpa [meanEntropy] using a
  | @insert i S hi ih =>
    have inc := increment hr (he i) i (herr i (mem_insert_self _ _)) half
    have hh : ∀ x, State (eraseBit R i x) := fun x => mix_state (hr _) (hr _)
    have p (j : Fin n) (hj : j ∈ S) : bitError (eraseBit R i) (E j) j ≤ ε := by
      rw [preserved R (E j) (show j ≠ i from fun h => hi (h ▸ hj))]
      exact herr j (mem_insert_of_mem hj)
    have a := ih (eraseBit R i) hh p
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [inc,a]

/-- A binary POVM is specified by its effect for answering true.
A decoder with more outcomes can group them by its answer. -/
theorem nayak (R : Word n → Matrix (Word m) (Word m) ℂ) (hr : ∀ x, State (R x))
    (E : Fin n → Matrix (Word m) (Word m) ℂ) (he : ∀ i, Test (E i))
    (herr : ∀ i, bitError R (E i) i ≤ ε) (half : ε ≤ 1/2) :
    n * (1 - binEntropy ε / log 2) ≤ (m : ℝ) := by
  have a := counting univ R hr E he (fun i _ => herr i) half
  have hn : 0 ≤ meanEntropy R :=
    sum_nonneg fun x _ => mul_nonneg (Fano.uniform_nonneg x) (entropy_range (hr x).1 (hr x).2).1
  have card : Fintype.card (Word m) = 2^m := by simp [Word,Fintype.card_fun]
  rw [card_univ,Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  rw [← mul_le_mul_iff_left₀ h2]
  field_simp
  linarith only [a,hn]

open Qubit

def sign (b : Bool) : ℝ := if b then 1 else -1
def twoInOne (a b : Bool) := ρ (sign a / √2) 0 (sign b / √2)

theorem square_code (a b : Bool) :
    State (twoInOne a b) ∧ Test (ρ 1 0 0) ∧ Test (ρ 0 0 1) ∧
    1 - miss (twoInOne a b) (ρ 1 0 0) a = (1+1/√2)/2 ∧
    1 - miss (twoInOne a b) (ρ 0 0 1) b = (1+1/√2)/2 := by
  have tst {x z : ℝ} (h : x^2 + 0^2 + z^2 = 1) : Test (ρ x 0 z) := by
    have hs := (ρ_posSemidef_iff x 0 z).mpr h.le
    have hc : 1 - ρ x 0 z = ρ (-x) 0 (-z) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ_eq,Matrix.one_apply] <;> ring
    refine ⟨hs,?_⟩
    rw [hc,ρ_posSemidef_iff,neg_sq,neg_sq,h]
  have s (c : Bool) : (sign c / √2)^2 = 1/2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    cases c <;> norm_num [sign]
  have inv : (√2 : ℝ)⁻¹ = √2 / 2 := by
    have h : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨⟨(ρ_posSemidef_iff _ _ _).mpr (by rw [s,s]; norm_num),ρ_trace _ _ _⟩,
    tst (by norm_num),tst (by norm_num),?_,?_⟩
  · cases a <;> simp [miss,wrong,twoInOne,Matrix.mul_sub,trace_sub,ρ_trace,born_rule,sign,div_eq_mul_inv,inv] <;> ring
  · cases b <;> simp [miss,wrong,twoInOne,Matrix.mul_sub,trace_sub,ρ_trace,born_rule,sign,div_eq_mul_inv,inv] <;> ring

end Theory.RandomAccess
