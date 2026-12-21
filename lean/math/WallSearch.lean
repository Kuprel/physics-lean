import math.WallQuadrature
import math.WallDetector
import math.WallPayoff

/-!
# Simultaneous upper and lower estimates for the full prediction optimum

A table contains three four-index arrays for the hidden-link integrals
and a two-index array for the reference observable. They use one grid.
The rational answer divided by the partition function estimates the
optimal score minus the reference mean. For a strict comparison there
is no need to calculate the partition function.
-/
namespace Theory.WallSearch
set_option autoImplicit false
open WallQuadrature HaarEstimate WilsonResampling Filter MeasureTheory

structure Data (n : ℕ) where
  weight : Array4 n
  real : Array4 n
  imag : Array4 n
  reference : Fin n → Fin n → ℚ

variable {n : ℕ}

def output (M δ : ℚ) (a : Data n) :=
  calculate M δ a.weight a.real + calculate M δ a.weight a.imag - estimate δ a.reference

def tolerance (M δ : ℚ) := (32*(M^2+2*M)+4)*δ

def accepts (M δ : ℚ) (a : Data n) := decide (tolerance M δ < output M δ a)

def rejects (M δ : ℚ) (a : Data n) := decide (output M δ a < -tolerance M δ)

noncomputable section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {M δ : ℚ} {A : Set I} {u : Fin n → I → G}
  {D g : C(I → G,ℝ)} {f : C(I → G,ℂ)} {a : Data n}

def Bounded (f : C(I → G,ℂ)) (M : ℚ) :=
  0 < M ∧ (∀ x, |(f x).re| ≤ M) ∧ ∀ x, |(f x).im| ≤ M

omit [Group G] [Fintype I] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] in
theorem bounded_exists (f : C(I → G,ℂ)) : ∃ M : ℚ, Bounded f M := by
  obtain ⟨M,h,_⟩ := exists_rat_btwn (lt_add_one ‖f‖)
  have b (x : I → G) : ‖f x‖ ≤ (M:ℝ) := (ContinuousMap.norm_coe_le_norm _ _).trans h.le
  have k := lt_of_le_of_lt (norm_nonneg _) h
  exact ⟨M,by exact_mod_cast k,fun x => (Complex.abs_re_le_norm _).trans (b x),
    fun x => (Complex.abs_im_le_norm _).trans (b x)⟩

def Valid (A : Set I) (u : Fin n → I → G) (δ : ℚ) (D : C(I → G,ℝ))
    (f : C(I → G,ℂ)) (g : C(I → G,ℝ)) (a : Data n) :=
  WallQuadrature.Valid Aᶜ u δ D (realPart f) a.weight a.real ∧
  WallQuadrature.Valid Aᶜ u δ D (imagPart f) a.weight a.imag ∧
  HaarGrid.Covers (D*g) u δ ∧ HaarGrid.Table (D*g) u δ a.reference

theorem valid_eventually {v : ℕ → I → G} (r : DenseRange v) (d : 0 < δ)
    (A : Set I) (D : C(I → G,ℝ)) (f : C(I → G,ℂ)) (g : C(I → G,ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ a : Data n, Valid A (fun i : Fin n => v i.val) δ D f g a := by
  filter_upwards [WallQuadrature.eventual r d Aᶜ D (realPart f),
    WallQuadrature.eventual r d Aᶜ D (imagPart f),
    HaarGrid.covers_eventually r (D*g) (show 0 < (δ:ℝ) by exact_mod_cast d)] with n q t h
  obtain ⟨B,C,b⟩ := q
  obtain ⟨_,J,z⟩ := t
  obtain ⟨R,k⟩ := HaarGrid.table_exists d (D*g) (fun i : Fin n => v i.val)
  exact ⟨⟨B,C,J,R⟩,b,⟨z.1,b.2.1,z.2.2⟩,h,k⟩

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ] (hd : ∀ x, 0 < D x)

def optimum (A : Set I) (f : C(I → G,ℂ)) :=
  wallVariance μ D hd Aᶜ f + ‖∫ x, f x ∂tilt μ D‖^2

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (d : 0 < δ) (b : Bounded f M)
  (h : Valid A u δ D f g a)

include d b h in
theorem accuracy :
    |(output M δ a:ℝ) - (∫ x, D x ∂μ)*(optimum μ hd A f - mean μ D g)| ≤
        (tolerance M δ:ℝ) := by
  have r := abs_le.mp (WallQuadrature.error μ d hd b.1 b.2.1 h.1)
  have j := abs_le.mp (WallQuadrature.error μ d hd b.1 b.2.2 h.2.1)
  have e := abs_le.mp (accurate μ h.2.2.1 h.2.2.2 d)
  have l : (∫ x, D x ∂μ)*mean μ D g = ∫ x, (D*g) x ∂μ :=
    mul_div_cancel₀ _ (partition_pos μ D hd).ne'
  rw [optimum,WallDetector.total,mul_sub,l,output,tolerance,abs_le]
  unfold scale at r j
  push_cast at r j e ⊢
  constructor <;> linarith only [r,j,e]

include d b h in
theorem positive (q : accepts M δ a = true) : mean μ D g < optimum μ hd A f := by
  have v := (abs_le.mp (accuracy μ hd d b h)).2
  rw [accepts,decide_eq_true_eq] at q
  have l : (tolerance M δ:ℝ) < output M δ a := by exact_mod_cast q
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith only [v,l]) (partition_pos μ D hd).le)

include d b h in
theorem negative (q : rejects M δ a = true) : optimum μ hd A f < mean μ D g := by
  have v := (abs_le.mp (accuracy μ hd d b h)).1
  rw [rejects,decide_eq_true_eq] at q
  have l : (output M δ a:ℝ) < -(tolerance M δ:ℝ) := by exact_mod_cast q
  exact sub_neg.mp (neg_of_mul_neg_right (by linarith only [v,l]) (partition_pos μ D hd).le)

end
end Theory.WallSearch
