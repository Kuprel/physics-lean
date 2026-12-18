import math.WernerLocality

/-!
# Complete projective measurements of a qubit

Every such measurement, including one with zero projections, is a
deterministic relabelling of a spin measurement. Both signs may receive
the same label. All outcomes and trials are retained.
-/
namespace Theory.WernerLocality
noncomputable section
open Matrix NoisyBell Qubit GrothendieckThree Measurement
open scoped Kronecker
variable {m n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem projection_trace (P : Q) (h : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    P.trace = 1 := by
  have eq (i j : Fin 2) : P i 0 * P 0 j + P i 1 * P 1 j = P i j := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun X : Q => X i j) h
  rw [trace_fin_two]
  by_cases h01 : P 0 1 = 0
  · by_cases h10 : P 1 0 = 0
    · have e (i : Fin 2) : P i i = 0 ∨ P i i = 1 := by
        have m : P i i * (P i i - 1) = 0 := by
          have w := eq i i
          rw [mul_sub,mul_one,sub_eq_zero]
          fin_cases i <;> simpa [h01,h10] using w
        exact (mul_eq_zero.mp m).imp_right sub_eq_zero.mp
      rcases e 0 with ha|ha <;> rcases e 1 with hd|hd
      · exact (h0 (by ext a b; fin_cases a <;> fin_cases b <;> simp [ha,hd,h01,h10])).elim
      · simp [ha,hd]
      · simp [ha,hd]
      · exact (h1 (by ext a b; fin_cases a <;> fin_cases b <;> simp [ha,hd,h01,h10,one_apply])).elim
    · apply mul_left_cancel₀ h10
      linear_combination eq 1 0
  · apply mul_left_cancel₀ h01
    linear_combination eq 0 1

theorem spin_exists {P : Q} (hh : P.IsHermitian) (he : P * P = P) (ht : P.trace = 1) :
    ∃ u : Dir, spin u true = P := by
  obtain ⟨⟨x,y,z⟩,rfl,_⟩ := hermitian_trace_one P hh ht
  have h := (ρ_pure_iff x y z).mp he
  exact ⟨⟨![x,y,z],by simpa [Fin.sum_univ_succ,add_assoc] using h⟩,by simp [spin,bit]⟩

theorem spin_sum (u : Dir) : spin u true + spin u false = 1 := by
  simpa using (spin_projective u).complete

def group (P : Bool → Q) (f : Bool → A) (i : A) : Q :=
  ∑ r, if f r = i then P r else 0

theorem grouping {P : A → Q} (h : Projective P) :
    ∃ (u : Dir) (f : Bool → A), P = group (spin u) f := by
  obtain ⟨i,hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra! hall
    have e := h.complete
    simp [hall] at e
  by_cases hi1 : P i = 1
  · let u : Dir := ⟨![1,0,0],by simp [Fin.sum_univ_succ]⟩
    refine ⟨u,fun _ => i,?_⟩
    funext k
    by_cases hik : i = k
    · subst k
      simp [group,hi1,spin_sum]
    · have hk := h.orthogonal i k hik
      rw [hi1,Matrix.one_mul] at hk
      simp [group,hik,hk]
  have ti := projection_trace _ (h.idem i) hi hi1
  obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ P j ≠ 0 := by
    by_contra! hall
    apply hi1
    rw [← h.complete, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ => hall j)]
  have hj1 : P j ≠ 1 := fun e => hi (by simpa [e] using h.orthogonal j i hji)
  have tj := projection_trace _ (h.idem j) hj hj1
  have both : P i + P j = 1 := by
    have idem : (P i + P j) * (P i + P j) = P i + P j := by
      simp only [Matrix.add_mul,Matrix.mul_add,h.idem,h.orthogonal i j hji.symm,
        h.orthogonal j i hji,zero_add,add_zero]
    have t : (P i + P j).trace = 2 := by rw [trace_add,ti,tj]; norm_num
    have nz : P i + P j ≠ 0 := fun e => by simp [e] at t
    by_contra ne
    have e := projection_trace _ idem nz ne
    rw [t] at e
    norm_num at e
  obtain ⟨u,hu⟩ := spin_exists (h.hermitian i) (h.idem i) ti
  have hj' : spin u false = P j := add_left_cancel (show P i + spin u false = P i + P j from
    (by rw [both,← hu,spin_sum]))
  refine ⟨u,fun b => if b then i else j,?_⟩
  funext k
  by_cases hik : i = k
  · subst k
    simp [group,hu,hji]
  by_cases hjk : j = k
  · subst k
    simp [group,hik,hj']
  have zero : P k = 0 := by
    have e := congrArg (fun X : Q => X * P k) both
    simpa [Matrix.add_mul,h.orthogonal i k hik,h.orthogonal j k hjk] using e.symm
  simp [group,hik,hjk,zero]

omit [Fintype A] [Fintype B] in
theorem grouped_mixture {X : Pair} {P : Fin m → Bool → Q} {R : Fin n → Bool → Q}
    (h : Mixture (born X P R)) (f : Fin m → Bool → A) (g : Fin n → Bool → B) :
    Mixture (born X (fun x => group (P x) (f x)) (fun y => group (R y) (g y))) := by
  obtain ⟨ι,_,w,a,b,hw,ht,h⟩ := h
  refine ⟨ι,inferInstance,w,fun i x => f x (a i x),fun i y => g y (b i y),hw,ht,?_⟩
  intro x y r s
  have e : born X (fun x => group (P x) (f x)) (fun y => group (R y) (g y)) x y r s =
      ∑ u, ∑ v, if f x u = r ∧ g y v = s then born X P R x y u v else 0 := by
    simp only [born,group,Locc.sum_kronecker,Locc.kronecker_sum,Matrix.mul_sum,trace_sum,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : f x u = r <;> by_cases hv : g y v = s <;> simp only [hu,hv,if_pos,if_neg,not_false_eq_true,and_true,
      and_false,zero_kronecker,kronecker_zero,Matrix.mul_zero,trace_zero,Complex.zero_re]
  rw [e]
  have dist (T : Prop) [Decidable T] (k : ι → ℝ) :
      (if T then ∑ i, k i else 0) = ∑ i, if T then k i else 0 := by
    by_cases ht : T <;> simp [ht]
  simp_rw [h, dist]
  conv_lhs =>
    enter [2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (a i x)]
  · rw [Finset.sum_eq_single (b i y)]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

def ProjectorLocal (X : Pair) : Prop :=
  ∀ (m n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Fin m → A → Q) (R : Fin n → B → Q),
    (∀ i, Projective (P i)) → (∀ j, Projective (R j)) → Mixture (born X P R)

theorem reduce_projectors (X : Pair) : ProjectorLocal X ↔ SpinLocal X := by
  constructor
  · intro h m n a b
    exact h m n Bool Bool (spin ∘ a) (spin ∘ b) (fun i => spin_projective _)
      (fun j => spin_projective _)
  · intro h m n A B _ _ _ _ P R hp hr
    choose a f ha using fun i => grouping (hp i)
    choose b g hb using fun j => grouping (hr j)
    rw [funext ha, funext hb]
    exact grouped_mixture (h m n a b) f g

theorem projective_threshold {v : ℝ} (hv : 0 ≤ v) :
    ProjectorLocal (state v) ↔ v ≤ 1 / K :=
  (reduce_projectors _).trans (spin_threshold hv)

theorem visibility :
    sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)} = 1 / K := by
  have hk := K_bounds.1
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hr : 0 ≤ 1 / K := by positivity
  have hm : 1 / K ∈ {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)} :=
    ⟨⟨hr, (div_le_iff₀ hk').mpr (by simpa using hk)⟩,(projective_threshold hr).mpr le_rfl⟩
  have hb : ∀ v ∈ {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)}, v ≤ 1 / K :=
    fun _ hv => (projective_threshold hv.1.1).mp hv.2
  exact le_antisymm (csSup_le ⟨_,hm⟩ hb) (le_csSup ⟨_,fun _ hy => hb _ hy⟩ hm)

end
end Theory.WernerLocality
