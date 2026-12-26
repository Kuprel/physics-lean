import math.BellInformation
import math.SpinCHSH
import math.StateAutomorphisms

/-!
# Optimal CHSH tests on two qubits

Each two-outcome observable is a Hermitian contraction. Optimizing one
setting at a time replaces it by a spin along a unit axis or a constant
answer. Constant answers can reach the classical value even for a state
whose spin correlations vanish. They never exceed it.
-/
namespace Theory.BinaryCHSH
noncomputable section
open Matrix Real Locc BellInformation OptimalCHSH SpinCHSH StateAutomorphisms Universal
open scoped ComplexOrder Kronecker

local notation "Pair" => NoisyBell.Pair

theorem spin_binary {a : V} (ha : ‖a‖ = 1) : Binary (spin a) := by
  obtain ⟨P,h,e⟩ := sharp a ha
  rw [e]
  exact Binary.of_sharp ((h.hermitian _).sub (h.hermitian _)) (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idem, h.idem,
      h.orthogonal true false (by decide), h.orthogonal false true (by decide),
      sub_zero,zero_sub,sub_neg_eq_add]
    simpa using h.complete)

theorem constant : Binary (1 : Q) :=
  Binary.of_sharp PosSemidef.one.isHermitian (one_mul _)

theorem opposite {A : Q} (h : Binary A) : Binary (-A) :=
  ⟨by rw [← sub_eq_add_neg]; exact h.2, by rw [sub_neg_eq_add]; exact h.1⟩

/-- The difference of the two pure projectors in a qubit basis is a spin. -/
theorem axis_of_pure (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ a : V, ‖a‖ = 1 ∧ ketbra v v - (1 - ketbra v v) = spin a := by
  obtain ⟨⟨x,y,z⟩,eq,_⟩ := Qubit.hermitian_trace_one _ (ketbra_posSemidef v).isHermitian
    (ketbra_mem hv).2
  change ketbra v v = Qubit.ρ x y z at eq
  have h : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    apply (Qubit.ρ_pure_iff x y z).mp
    rw [← eq,ketbra_mul_ketbra,hv,one_smul]
  let a : V := !₂[x,y,z]
  refine ⟨a,?_,?_⟩
  · have t : ‖a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [a, Fin.sum_univ_succ,add_assoc] using h
    nlinarith [norm_nonneg a]
  · rw [eq]
    simp [spin,axis,Fin.sum_univ_succ,Qubit.ρ,a]
    module

inductive Edge : Q → Prop where
  | yes : Edge 1
  | no : Edge (-1)
  | direction (a : V) (unit : ‖a‖ = 1) : Edge (spin a)

theorem Edge.binary {X : Q} (h : Edge X) : Binary X := by
  cases h with
  | yes => exact constant
  | no => exact opposite constant
  | direction _ h => exact spin_binary h

/-- Linear optimization over the whole binary measurement set reduces
to the three kinds of extremal qubit tests. -/
theorem extremize (L : Q →ₗ[ℝ] ℝ) {X : Q} (hx : Binary X) :
    ∃ Y, Edge Y ∧ L X ≤ L Y := by
  obtain ⟨v,p,hv,e⟩ := StateAutomorphisms.spectral (binary_iff.mp hx).1
  let P (i : Fin 2) := ketbra (v i) (v i)
  have norm (i) : star (v i) ⬝ᵥ v i = 1 := by rw [hv,ite_eq_left rfl]
  have unit : P 0 + P 1 = 1 := by
    simpa only [Fin.sum_univ_two,P] using (ortho_iff_sum v).mp hv
  have prob (i : Fin 2) : |p i| ≤ 1 := by
    have h := (expectation (ketbra_posSemidef (v i)) hx).1
    rwa [trace_mul_comm, e, spectral_mul v p hv, trace_smul,ketbra_trace,norm,
      Complex.real_smul, mul_one, Complex.ofReal_re, Complex.one_re] at h
  have improve (i : Fin 2) : ∃ W : Q, (W = P i ∨ W = -P i) ∧ p i * L (P i) ≤ L W := by
    obtain ⟨lo,hi⟩ := abs_le.mp (prob i)
    rcases le_total 0 (L (P i)) with h|h
    · exact ⟨_,Or.inl rfl,mul_le_of_le_one_left h hi⟩
    refine ⟨_,Or.inr rfl,?_⟩
    rw [map_neg, ← neg_one_mul]
    exact mul_le_mul_of_nonpos_right lo h
  obtain ⟨U,u,hu⟩ := improve 0
  obtain ⟨W,w,hw⟩ := improve 1
  refine ⟨U+W,?_,?_⟩
  · rcases u with rfl|rfl <;> rcases w with rfl|rfl
    · rw [unit]
      exact .yes
    · obtain ⟨a,ha,t⟩ := axis_of_pure (v 0) (norm 0)
      rw [← sub_eq_add_neg,show P 1 = 1-P 0 from eq_sub_of_add_eq' unit]
      exact t.symm ▸ Edge.direction a ha
    · obtain ⟨a,ha,t⟩ := axis_of_pure (v 1) (norm 1)
      rw [add_comm,← sub_eq_add_neg,show P 0 = 1-P 1 from eq_sub_of_add_eq unit]
      exact t.symm ▸ Edge.direction a ha
    · rw [← neg_add,unit]
      exact .no
  · rw [e,Fin.sum_univ_two,map_add,map_smul,map_smul,map_add]
    exact add_le_add hu hw

abbrev Form := Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ

def pairing (ρ : Pair) : Form where
  toFun X := {
    toFun Y := (ρ * (X ⊗ₖ Y)).trace.re
    map_add' := by
      intro Y Z
      simp only [kronecker_add,Matrix.mul_add,trace_add,Complex.add_re]
    map_smul' := by
      intro r Y
      simp only [kronecker_smul,Matrix.mul_smul,trace_smul,Complex.smul_re,
        RingHom.id_apply,smul_eq_mul] }
  map_add' := by
    intro X Y
    ext Z
    simp only [add_kronecker,Matrix.mul_add,trace_add,Complex.add_re,
      LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply]
  map_smul' := by
    intro r X
    ext Z
    simp only [smul_kronecker,Matrix.mul_smul,trace_smul,Complex.smul_re,
      RingHom.id_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul]

def value (W : Form) (A B C D : Q) := W A C + W A D + W B C - W B D

theorem evaluate (ρ : Pair) (A B C D : Q) :
    (ρ * settings A B C D).trace.re = value (pairing ρ) A B C D := by
  simp only [settings,Matrix.mul_sub,Matrix.mul_add,trace_sub,trace_add,Complex.add_re,
    Complex.sub_re]
  rfl

theorem reduce (W : Form) {A B C D : Q}
    (a : Binary A) (b : Binary B) (c : Binary C) (d : Binary D) :
    ∃ X Y U V, Edge X ∧ Edge Y ∧ Edge U ∧ Edge V ∧ value W A B C D ≤ value W X Y U V := by
  obtain ⟨X,hx,e⟩ := extremize (W.flip C + W.flip D) a
  obtain ⟨Y,hy,f⟩ := extremize (W.flip C - W.flip D) b
  obtain ⟨U,hu,g⟩ := extremize (W X + W Y) c
  obtain ⟨V,hv,h⟩ := extremize (W X - W Y) d
  refine ⟨X,Y,U,V,hx,hy,hu,hv,?_⟩
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.flip_apply] at e f g h
  unfold value
  linarith only [e,f,g,h]

def Positive (W : Form) := ∀ X Y : Q, X.PosSemidef → Y.PosSemidef → 0 ≤ W X Y

theorem positive {ρ : Pair} (hp : ρ.PosSemidef) : Positive (pairing ρ) :=
  fun _ _ hx hy => (Capacity.trace_mul_posSemidef_nonneg _ _ hp (hx.kronecker hy)).1

theorem Positive.flip {W : Form} (h : Positive W) : Positive W.flip :=
  fun X Y hx hy => h Y X hy hx

theorem constant_bound (W : Form) (pos : Positive W) (unit : W 1 1 = 1)
    {A B C D : Q} (a : Binary A) (b : Binary B) (c : Binary C) (d : Binary D)
    (h : A = 1 ∨ A = -1 ∨ B = 1 ∨ B = -1) : value W A B C D ≤ 2 := by
  unfold value
  rcases h with rfl|rfl|rfl|rfl
  · have x := pos _ _ b.1 c.2
    have y := pos _ _ b.2 d.2
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,unit] at x y
    linarith only [x,y]
  · have x := pos _ _ b.2 c.1
    have y := pos _ _ b.1 d.1
    simp only [map_add,map_sub,map_neg,LinearMap.neg_apply,LinearMap.add_apply,
      LinearMap.sub_apply,unit] at x y ⊢
    linarith only [x,y]
  · have x := pos _ _ a.1 c.2
    have y := pos _ _ a.2 d.1
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,unit] at x y
    linarith only [x,y]
  · have x := pos _ _ a.2 c.1
    have y := pos _ _ a.1 d.2
    simp only [map_add,map_sub,map_neg,LinearMap.neg_apply,LinearMap.add_apply,
      LinearMap.sub_apply,unit] at x y ⊢
    linarith only [x,y]

theorem Edge.cases_pair {A B : Q} (ha : Edge A) (hb : Edge B) :
    (A = 1 ∨ A = -1 ∨ B = 1 ∨ B = -1) ∨
      ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ A = spin a ∧ B = spin b := by
  cases ha with
  | yes => exact Or.inl (.inl rfl)
  | no => exact Or.inl (.inr (.inl rfl))
  | direction a h =>
    cases hb with
    | yes => exact Or.inl (.inr (.inr (.inl rfl)))
    | no => exact Or.inl (.inr (.inr (.inr rfl)))
    | direction b k => exact Or.inr ⟨a,b,h,k,rfl,rfl⟩

def optimum (ρ : Pair) := max 2 (2 * radius (operator ρ))

theorem normalized {ρ : Pair} (ht : ρ.trace = 1) : pairing ρ 1 1 = 1 := by
  change (ρ * ((1:Q) ⊗ₖ (1:Q))).trace.re = 1
  rw [one_kronecker_one,Matrix.mul_one,ht,Complex.one_re]

theorem signed {ρ : Pair} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {A B C D : Q} (a : Binary A) (b : Binary B) (c : Binary C) (d : Binary D) :
    value (pairing ρ) A B C D ≤ optimum ρ := by
  obtain ⟨X,Y,U,W,hx,hy,hu,hw,le⟩ := reduce (pairing ρ) a b c d
  refine le.trans ?_
  rcases hx.cases_pair hy with h|⟨x,y,ex,ey,rfl,rfl⟩
  · exact (constant_bound _ (positive hp) (normalized ht) hx.binary hy.binary hu.binary
      hw.binary h).trans (le_max_left _ _)
  rcases hu.cases_pair hw with h|⟨u,w,eu,ew,rfl,rfl⟩
  · have bound := constant_bound _ (positive hp).flip (normalized ht) hu.binary hw.binary
      hx.binary hy.binary h
    refine le_trans ?_ (le_max_left _ _)
    unfold value at bound ⊢
    simp only [LinearMap.flip_apply] at bound
    linarith
  exact ((SpinCHSH.maximum ρ).2 ⟨x,y,u,w,ex,ey,eu,ew,rfl⟩).trans (le_max_right _ _)

theorem bound {ρ : Pair} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {A B C D : Q} (a : Binary A) (b : Binary B) (c : Binary C) (d : Binary D) :
    |(ρ * settings A B C D).trace.re| ≤ optimum ρ := by
  rw [evaluate,abs_le]
  refine ⟨?_,signed hp ht a b c d⟩
  have h := signed hp ht (opposite a) (opposite b) c d
  simp only [value,map_neg,LinearMap.neg_apply] at h ⊢
  linarith only [h]

/-- All binary observables, including biased measurements and deterministic
answers, on the original pair. No postselection or extra copies are used. -/
def scores (ρ : Pair) : Set ℝ := {s | ∃ A B C D : Q, Binary A ∧ Binary B ∧ Binary C ∧
  Binary D ∧ |(ρ * settings A B C D).trace.re| = s}

theorem maximum {ρ : Pair} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    IsGreatest (scores ρ) (optimum ρ) := by
  refine ⟨?_,?_⟩
  · unfold optimum
    rcases le_total 2 (2 * radius (operator ρ)) with h|h
    · rw [max_eq_right h]
      obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := (SpinCHSH.maximum ρ).1
      refine ⟨_,_,_,_,spin_binary ha,spin_binary hb,spin_binary hc,spin_binary hd,?_⟩
      rw [evaluate]
      change |chsh ρ a b c d| = _
      rw [e,abs_of_nonneg (by linarith only [h])]
    · rw [max_eq_left h]
      refine ⟨_,_,_,_,constant,constant,constant,constant,?_⟩
      rw [evaluate,value,normalized ht]
      norm_num
  · rintro _ ⟨A,B,C,D,a,b,c,d,rfl⟩
    exact bound hp ht a b c d

/-- A two-qubit state violates CHSH under some pair of binary settings
per site exactly when its two largest squared singular values sum above one. -/
theorem violation_iff {ρ : Pair} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∃ s ∈ scores ρ, 2 < s) ↔
      1 < (operator ρ).singularValues 0 ^ 2 + (operator ρ).singularValues 1 ^ 2 := by
  have h := maximum hp ht
  have iff : (∃ s ∈ scores ρ, 2 < s) ↔ 2 < optimum ρ :=
    ⟨by rintro ⟨s,hs,lt⟩; exact lt.trans_le (h.2 hs),fun lt => ⟨_,h.1,lt⟩⟩
  rw [iff,optimum,lt_max_iff,lt_self_iff_false,false_or,radius]
  rw [show (2:ℝ) < 2 * √((operator ρ).singularValues 0 ^ 2 +
      (operator ρ).singularValues 1 ^ 2) ↔
      1 < √((operator ρ).singularValues 0 ^ 2 + (operator ρ).singularValues 1 ^ 2)
    from (lt_mul_iff_one_lt_right (by norm_num : (0:ℝ) < 2)),
    Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1),one_pow]

theorem noisy {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    IsGreatest (scores (NoisyBell.state v)) (max 2 (2 * √2 * v)) ∧
      ((∃ s ∈ scores (NoisyBell.state v), 2 < s) ↔ 1 / √2 < v) := by
  obtain ⟨hp,ht⟩ := NoisyBell.density v hv hv'
  have h := maximum hp ht
  rw [optimum, noisy_maximum hv] at h
  refine ⟨h,?_,?_⟩
  · rintro ⟨s,hs,lt⟩
    have e := (lt_max_iff.mp (lt.trans_le (h.2 hs))).resolve_left (lt_irrefl _)
    rw [div_lt_iff₀ (by positivity)]
    linarith only [e]
  · intro lt
    rw [div_lt_iff₀ (by positivity)] at lt
    exact ⟨_,h.1,lt_max_of_lt_right (by linarith only [lt])⟩

end
end Theory.BinaryCHSH
