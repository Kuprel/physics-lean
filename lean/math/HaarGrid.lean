import math.HaarCertificate
import math.FiniteGame

/-!
# Certified finite tests for the sign of a Haar average

Approximate the function on all products of two grid points.
The grid controls both translation errors by δ. If the table
also has error at most δ per entry, a successful search proves
strict positivity. A failed search gives an upper bound of 5δ
on the average. The search itself needs just a rational matrix
and a positive rational tolerance.
-/
namespace Theory.HaarGrid
set_option autoImplicit false
open MeasureTheory Set Filter Topology HaarCertificate

variable {n : ℕ}

def lower (δ : ℚ) (A : Fin n → Fin n → ℚ) (i j : Fin n) : ℚ := A i j - 2*δ

def test (δ : ℚ) (A : Fin n → Fin n → ℚ) : Bool :=
  FiniteGame.wins (lower δ A) (FiniteGame.budget (lower δ A) δ)

noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Covers (f : C(G,ℝ)) (u : Fin n → G) (δ : ℝ) :=
  ∀ x : G, ∃ i, (∀ y : G, |f (x*y) - f (u i*y)| ≤ δ) ∧
    ∀ y : G, |f (y*x) - f (y*u i)| ≤ δ

def Table (f : C(G,ℝ)) (u : Fin n → G) (δ : ℚ) (A : Fin n → Fin n → ℚ) :=
  ∀ i j, |(A i j:ℝ) - f (u i*u j)| ≤ δ

variable {δ : ℚ} {f : C(G,ℝ)} {u : Fin n → G} {A : Fin n → Fin n → ℚ}

omit [IsTopologicalGroup G] in
theorem table_exists (d : 0 < δ) (f : C(G,ℝ)) (u : Fin n → G) :
    ∃ A, Table f u δ A := by
  have p : 0 < (δ:ℝ) := by exact_mod_cast d
  have r (i j : Fin n) : ∃ q : ℚ, |(q:ℝ) - f (u i*u j)| ≤ δ := by
    obtain ⟨q,h,k⟩ := exists_rat_btwn
      (show f (u i*u j) - δ < f (u i*u j) + δ by linarith)
    exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  choose A h using r
  exact ⟨A,h⟩

def columns (f : C(G,ℝ)) : C(G,C(G,ℝ)) :=
  (⟨fun p : G × G => f (p.2 * p.1),
    f.continuous.comp (continuous_snd.mul continuous_fst)⟩ : C(G × G,ℝ)).curry

variable [CompactSpace G]

theorem covers_eventually {v : ℕ → G} (r : DenseRange v) (f : C(G,ℝ)) {e : ℝ} (p : 0 < e) :
    ∀ᶠ m : ℕ in atTop, Covers f (fun i : Fin m => v i.val) e := by
  let U (x : G) := {y : G | ‖HaarCertificate.translate f y - HaarCertificate.translate f x‖ < e ∧
      ‖columns f y - columns f x‖ < e}
  have o (x : G) : IsOpen (U x) := by
    have V (F : C(G,C(G,ℝ))) : IsOpen {y : G | ‖F y - F x‖ < e} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (V (HaarCertificate.translate f)).inter (V (columns f))
  have b : (univ : Set G) ⊆ ⋃ k, U (v k) := by
    intro x _
    obtain ⟨k,h,l⟩ := r.exists_mem_open (o x) ⟨x,by simp [U,p]⟩
    exact mem_iUnion.mpr ⟨k,by rw [norm_sub_rev]; exact h,by rw [norm_sub_rev]; exact l⟩
  obtain ⟨s,t⟩ := isCompact_univ.elim_finite_subcover _ (fun k => o (v k)) b
  filter_upwards [eventually_gt_atTop (s.sup id)] with m q
  intro x
  obtain ⟨k,h⟩ := mem_iUnion.mp (t (mem_univ x))
  obtain ⟨j,d,w⟩ := mem_iUnion.mp h
  refine ⟨⟨k,lt_of_le_of_lt (Finset.le_sup (f := id) j) q⟩,fun y => ?_,fun y => ?_⟩
  · have z := (ContinuousMap.norm_coe_le_norm _ y).trans d.le
    rw [Real.norm_eq_abs] at z
    exact z
  · have z := (ContinuousMap.norm_coe_le_norm _ y).trans w.le
    rw [Real.norm_eq_abs] at z
    exact z

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem sound [μ.IsMulLeftInvariant] (c : Covers f u δ) (t : Table f u δ A)
    (h : test δ A = true) : 0 < ∫ x, f x ∂μ := by
  obtain ⟨w,q⟩ := (FiniteGame.wins_iff _).mp h
  let b (i : Fin n) := ((w i).val:ℝ)
  let g (i : Fin n) (x : G) := b i * f (u i*x)
  have i (k : Fin n) : Integrable (g k) μ := by
    have v : Integrable (HaarCertificate.translate f (u k)) μ :=
      (HaarCertificate.translate f (u k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact v.const_mul _
  have p (x : G) : 0 < ∑ k, g k x := by
    obtain ⟨j,_,l⟩ := c x
    apply lt_of_lt_of_le (q j)
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold lower
    push_cast
    linarith only [(abs_le.mp (l (u k))).1,(abs_le.mp (t k j)).2]
  have v : 0 < ∫ x, ∑ k, g k x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (p x).le)
      (integrable_finsetSum _ fun k _ => i k)).mpr
    rw [show Function.support (fun x => ∑ k, g k x) = univ from
      eq_univ_of_forall (fun x => (p x).ne'),measure_univ]
    exact one_pos
  rw [integral_finsetSum _ (fun k _ => i k)] at v
  simp_rw [g,integral_const_mul,integral_mul_left_eq_self] at v
  by_contra! z
  exact (not_le.mpr v) (Finset.sum_nonpos fun _ _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) z)
theorem complete [μ.IsMulRightInvariant] {v : ℕ → G} (r : DenseRange v)
    (d : 0 < δ) (c : Covers f u δ) (t : Table f u δ A)
    (h : 5*(δ:ℝ) < ∫ x, f x ∂μ) : test δ A = true := by
  let g := f - ContinuousMap.const G (5*(δ:ℝ))
  have i : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have k : 0 < ∫ x, g x ∂μ := by
    simp only [g,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_pos.mpr h
  obtain ⟨a,z⟩ := HaarCertificate.necessary μ r k
  let w (k : Fin a.1) := ((a.2 k).1:ℝ)^2
  choose s b lft using c
  let j (k : Fin a.1) := s (v (a.2 k).2)
  let P (l : Fin n) := ∑ k, if j k = l then w k else 0
  apply FiniteGame.complete (lower δ A) d P
  · exact fun _ => Finset.sum_nonneg fun k _ => by split <;> [exact sq_nonneg _; rfl]
  intro l
  have e := z (u l)
  rw [formula] at e
  unfold P
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply lt_of_lt_of_le e
  apply Finset.sum_le_sum
  intro k _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [g,ContinuousMap.sub_apply,ContinuousMap.const_apply,lower]
  push_cast
  have o : f (v (a.2 k).2 * u l) - f (u (j k) * u l) ≤ δ :=
    (abs_le.mp (b (v (a.2 k).2) (u l))).2
  linarith only [o,(abs_le.mp (t (j k) l)).1]

theorem criterion [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] {v : ℕ → G} (r : DenseRange v)
    (f : C(G,ℝ)) :
    (0 < ∫ x, f x ∂μ) ↔
      ∃ δ : ℚ, 0 < δ ∧ ∃ n : ℕ, ∃ A : Fin n → Fin n → ℚ,
        Covers f (fun i : Fin n => v i.val) δ ∧ Table f (fun i => v i.val) δ A ∧
          test δ A = true := by
  constructor
  · intro h
    obtain ⟨δ,b,k⟩ := exists_rat_btwn (div_pos h (by norm_num : (0:ℝ) < 5))
    have d : 0 < δ := by exact_mod_cast b
    obtain ⟨n,c⟩ := (covers_eventually r f b).exists
    obtain ⟨A,t⟩ := table_exists d f (fun i : Fin n => v i.val)
    exact ⟨δ,d,n,A,c,t,complete μ r d c t (by linarith)⟩
  rintro ⟨_,_,_,_,c,t,a⟩
  exact sound μ c t a

end
end Theory.HaarGrid
