import math.HolographicEncoding

/-!
# The exact finite cost of an entropy correction

Allow d extra levels on each side of a bipartite code. A correction s
in nats can be realized exactly iff s ≥ 0 and d ≥ exp s. Nonuniform
Schmidt coefficients fill the gaps between integer logarithms.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite Universal Shannon Entanglement TraceDistance Real Set
open scoped ComplexOrder

/-- Every intermediate entropy occurs in the specified dimension. -/
theorem realize_entropy (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] {s : ℝ}
    (lo : 0 ≤ s) (hi : s ≤ log (Fintype.card D)) :
    ∃ T : Matrix D D ℂ, T.PosSemidef ∧ T.trace = 1 ∧ vonNeumann 1 T = s := by
  obtain ⟨o⟩ := ‹Nonempty D›
  let p := fun (t : ℝ) (i : D) => (if i = o then 1-t else 0) + t * Fano.uniform D i
  have con (i : D) : Continuous (fun t => p t i) := by
    unfold p
    split <;> fun_prop
  have hc : Continuous fun t => shannon 1 (p t) := by
    unfold shannon
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_mul_log.comp (con i))
  have a : shannon 1 (p 0) = 0 := by simp [shannon,p,apply_ite]
  have b : shannon 1 (p 1) = log (Fintype.card D) := by
    simpa [p,Fano.uniform] using uniform_entropy 1 (Fintype.card_pos (α := D))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show s ∈ Icc (shannon 1 (p 0)) (shannon 1 (p 1)) by rw [a,b]; exact ⟨lo,hi⟩)
  have hn (i : D) : 0 ≤ p t i := add_nonneg
    (by split; exact sub_nonneg.mpr ht.2; exact le_rfl)
    (mul_nonneg ht.1 (Fano.uniform_nonneg i))
  have tp : ∑ i, p t i = 1 := by
    simp only [p,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Finset.mul_sum,Fano.uniform_sum Fintype.card_pos]
    ring
  refine ⟨_,real_diagonal_pos hn,?_,?_⟩
  · rw [trace_diagonal,← Complex.ofReal_sum,tp,Complex.ofReal_one]
  have h := (vonNeumann_eq_diag_iff 1 one_pos (real_diagonal_pos hn)).mpr (by simp)
  simpa only [diagonal_apply_eq,Complex.ofReal_re,he] using h

variable (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y]

def Realizes (d : ℕ) (s : ℝ) : Prop :=
  ∃ V : Matrix ((X × Fin d) × (Y × Fin d)) (X × Y) ℂ,
    Complementary V ∧ areaTerm V = s

theorem cost {d : ℕ} {s : ℝ} :
    Realizes X Y d s ↔ 0 ≤ s ∧ exp s ≤ d := by
  constructor
  · rintro ⟨V,h,rfl⟩
    have hd : 0 < d := by
      by_contra! hc
      have hz : d = 0 := Nat.eq_zero_of_le_zero hc
      subst d
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨y⟩ := ‹Nonempty Y›
      have e := congrArg (fun M => M (x,y) (x,y)) h.iso
      simp [Matrix.mul_apply] at e
    have b := h.bound
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,log_mul (by positivity) (by positivity)] at b
    exact ⟨h.size.1,(le_log_iff_exp_le (by positivity)).mp (le_of_add_le_add_left b)⟩
  rintro ⟨hs,hd⟩
  have hp := (exp_pos _).trans_le hd
  have hn : 0 < d := by exact_mod_cast hp
  let _ : Nonempty (Fin d) := ⟨⟨0,hn⟩⟩
  obtain ⟨ρ,hρ,ht,he⟩ := realize_entropy (Fin d) hs
    (by rw [Fintype.card_fin]; exact (le_log_iff_exp_le hp).mpr hd)
  obtain ⟨ψ,hψ,e⟩ := purification hρ ht
  obtain ⟨a,b⟩ := insert_code X Y ψ hψ
  exact ⟨_,a,b.trans (by rw [e,he])⟩

theorem least_dimension {s : ℝ} (hs : 0 ≤ s) :
    IsLeast {d | Realizes X Y d s} ⌈exp s⌉₊ := by
  refine ⟨(cost X Y).mpr ⟨hs,Nat.le_ceil _⟩,fun d h => ?_⟩
  exact Nat.ceil_le.mpr ((cost X Y).mp h).2

end
end Theory.HolographicCode
