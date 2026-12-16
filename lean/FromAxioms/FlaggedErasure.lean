import FromAxioms.Stinespring

/-!
# The flagged quantum erasure channel

The receiver and the environment both have an extra orthogonal level,
`none`, which records an erasure. The unrevealed state goes to exactly
one register. We explicitly construct the channel from one marginal
to the other, including the transition at p = 1/2.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix QuantumCode QuantumChannels Stinespring Composite
open scoped ComplexOrder Kronecker
variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ}

def amplitude (p : ℝ) : ℂ := Real.sqrt p

@[simp] theorem star_amplitude (p : ℝ) : (starRingEnd ℂ) (amplitude p) = amplitude p := by
  simp [amplitude]

theorem square (hp : 0 ≤ p) : amplitude p * amplitude p = (p : ℂ) := by
  rw [← sq,amplitude,← Complex.ofReal_pow,Real.sq_sqrt hp]

/-- Each column is √(1−p)|flag,i⟩ + √p|i,flag⟩. -/
def split (n : Type*) [DecidableEq n] (p : ℝ) :
    Matrix (Option n × Option n) n ℂ :=
  Matrix.of fun a i =>
    (if a = (none,some i) then amplitude (1-p) else 0) +
    (if a = (some i,none) then amplitude p else 0)

theorem norm (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (split n p)ᴴ * split n p = 1 := by
  ext i j
  by_cases h : i = j <;>
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,conjTranspose_apply,
      split,of_apply] <;> simp [one_apply,h]
  · rw [square hp.1,square (sub_nonneg.mpr hp.2)]
    push_cast
    ring
  · simp [Ne.symm h]

def channelMap (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) :=
  operation (block (split n p))

theorem valid (hp : p ∈ Set.Icc (0:ℝ) 1) : IsChannel (channelMap n p) :=
  channel (complete (norm hp))

theorem dilation_eq (hp : p ∈ Set.Icc (0:ℝ) 1) : Dilates (channelMap n p) (split n p) :=
  ⟨norm hp,reduce _⟩

theorem output (hp : p ∈ Set.Icc (0:ℝ) 1) (X : Matrix n n ℂ) (a b : Option n) :
    channelMap n p X a b =
      match a,b with
      | some i,some j => (↑(1-p : ℝ) : ℂ) * X i j
      | none,none => (p:ℂ) * X.trace
      | _,_ => 0 := by
  rw [← (dilation_eq hp).discard]
  cases a <;> cases b <;>
    simp only [ptraceA_apply,Matrix.mul_apply,Fintype.sum_option,conjTranspose_apply,
      split,of_apply] <;> simp [apply_ite,Matrix.trace,Matrix.diag_apply]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_right_comm,square hp.1]
  · rw [mul_right_comm,square (sub_nonneg.mpr hp.2)];push_cast; rfl

theorem complement (hp : p ∈ Set.Icc (0:ℝ) 1) (X : Matrix n n ℂ) :
    ptraceB (split n p * X * (split n p)ᴴ) = channelMap n (1-p) X := by
  have hs (a b : Option n) (i : n) : split n p (a,b) i = split n (1-p) (b,a) i := by
    cases a <;> cases b <;> simp [split]
  have hq : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  rw [← (dilation_eq hq).discard]
  ext a b
  simp only [ptraceB_apply,ptraceA_apply,Matrix.mul_apply,conjTranspose_apply,hs]

/-- Keep the entire input register with probability q, otherwise
prepare a fixed flag. -/
def attenuate (z : n) (q : ℝ) (i : Option n) : Matrix n n ℂ :=
  match i with
  | none => amplitude q • 1
  | some j => amplitude (1-q) • single z j 1

theorem attenuation (z : n) (hq : p ∈ Set.Icc (0:ℝ) 1) (X : Matrix n n ℂ) :
    operation (attenuate z p) X =
      (p:ℂ) • X + ((↑(1-p : ℝ) : ℂ) * X.trace) • single z z 1 := by
  change evolve _ _ = _
  rw [evolve,Fintype.sum_option]
  have he (j : n) : single z j (1:ℂ) * X * (single z j 1)ᴴ =
      X j j • single z z (1:ℂ) := by
    ext a b
    by_cases ha : z = a <;> by_cases hb : z = b <;>
      simp [Matrix.mul_apply,single_apply,ha,hb,ite_and]
  simp only [attenuate,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,he,smul_smul,Complex.star_def,star_amplitude,square hq.1,
    ← mul_assoc,square (sub_nonneg.mpr hq.2),Matrix.trace,Matrix.diag_apply,Finset.mul_sum,Finset.sum_smul]

theorem attenuator_channel (z : n) (hq : p ∈ Set.Icc (0:ℝ) 1) :
    IsChannel (operation (attenuate z p)) := by
  refine ⟨Choi.kraus_positive _,fun X => ?_⟩
  rw [attenuation z hq,trace_add,trace_smul,trace_smul,trace_single_eq_same,
    smul_eq_mul,smul_eq_mul]
  push_cast
  ring

def Antidegradable (Φ : Choi.Map n (Option n)) : Prop :=
  ∃ (V : Matrix (Option n × Option n) n ℂ) (D : Choi.Map (Option n) (Option n)),
    Dilates Φ V ∧ IsChannel D ∧ ∀ X, D (ptraceB (V * X * Vᴴ)) = Φ X

theorem antidegradable (hp : p ∈ Set.Icc (1/2 : ℝ) 1) :
    Antidegradable (channelMap n p) := by
  have h : p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  have hp' : 0 < p := by linarith [hp.1]
  have ht : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ h.1⟩
  let q := (1-p)/p
  have hq : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 h.1,(div_le_iff₀ hp').mpr (by linarith [hp.1])⟩
  refine ⟨split n p,operation (attenuate none q),dilation_eq h,attenuator_channel _ hq,?_⟩
  intro X
  rw [complement h,attenuation _ hq,(valid ht).tp]
  have he : (q:ℂ)*p = 1-(p:ℂ) := by
    exact_mod_cast (div_mul_cancel₀ (1-p) hp'.ne')
  ext a b
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,output ht,
    output h,single_apply]
  cases a <;> cases b <;> simp
  · linear_combination -X.trace * he
  · rw [← mul_assoc,he]

end
end FromAxioms.Erasure
