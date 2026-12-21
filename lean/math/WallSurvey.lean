import math.WallDecision

/-!
# Testing all locations without an equality case

The input is ready as soon as its computed reference exceeds three
times the certified error. If the reference mean is positive, every
location can be made ready on the same grid. A hit proves that some
optimal score exceeds the reference. A miss proves that every optimal
score lies below twice the reference. This slack is harmless when
the requested fraction is existential.
-/
namespace Theory.WallSurvey
set_option autoImplicit false
open WallSearch HaarEstimate WilsonResampling MeasureTheory Filter

variable {Y : Type} [Fintype Y] {n : ℕ}

def ready (M δ : ℚ) (a : Data n) := decide (3*tolerance M δ < estimate δ a.reference)

def hit (M δ : ℚ) (a : Y → Data n) := decide (∃ y, accepts M δ (a y) = true)

theorem allowance {M δ : ℚ} (p : 0 < M) (d : 0 < δ) :
    4*(δ:ℝ) ≤ (tolerance M δ:ℝ) := by
  unfold tolerance
  push_cast
  have z : 0 < (M:ℝ) := by exact_mod_cast p
  have t : 0 < (δ:ℝ) := by exact_mod_cast d
  linarith only [show 0 ≤ 32*((M:ℝ)^2+2*M)*δ by positivity]

noncomputable section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {M δ : ℚ} {A : Set I} {u : Fin n → I → G}
  {D g : C(I → G,ℝ)} {f : C(I → G,ℂ)} {a : Data n}
  (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  (hd : ∀ x, 0 < D x)

include hd in
theorem reference_error (d : 0 < δ) (p : 0 < M) (h : Valid A u δ D f g a) :
    |(estimate δ a.reference:ℝ) - (∫ x, D x ∂μ)*mean μ D g| ≤ (tolerance M δ:ℝ) := by
  have l : (∫ x, D x ∂μ)*mean μ D g = ∫ x, (D*g) x ∂μ :=
    mul_div_cancel₀ _ (partition_pos μ D hd).ne'
  rw [l]
  exact (accurate μ h.2.2.1 h.2.2.2 d).trans (allowance p d)

include hd in
theorem enough (d : 0 < δ) (p : 0 < M) (h : Valid A u δ D f g a)
    (q : 4*(tolerance M δ:ℝ) < (∫ x, D x ∂μ)*mean μ D g) : ready M δ a = true := by
  have k := (abs_le.mp (reference_error μ hd d p h)).1
  rw [ready,decide_eq_true_eq]
  exact_mod_cast (show 3*(tolerance M δ:ℝ) < estimate δ a.reference by linarith)

theorem miss (d : 0 < δ) (b : Bounded f M) (h : Valid A u δ D f g a)
    (r : ready M δ a = true) (k : accepts M δ a ≠ true) :
    optimum μ hd A f < 2*mean μ D g := by
  have e := (abs_le.mp (reference_error μ hd d b.1 h)).2
  have x := mt (either μ hd d b h).1 k
  rw [ready,decide_eq_true_eq] at r
  have v : 3*(tolerance M δ:ℝ) < estimate δ a.reference := by exact_mod_cast r
  exact (mul_lt_mul_iff_right₀ (partition_pos μ D hd)).mp (by linarith only [e,x,v])

variable {S : Y → Set I} {F : Y → C(I → G,ℂ)} {v : ℕ → I → G}

def Certified (S : Y → Set I) (F : Y → C(I → G,ℂ)) (D g : C(I → G,ℝ))
    (v : ℕ → I → G) (M δ : ℚ) (a : Y → Data n) :=
  0 < M ∧ 0 < δ ∧ ∀ y, Bounded (F y) M ∧
    Valid (S y) (fun i : Fin n => v i.val) δ D (F y) g (a y) ∧ ready M δ (a y) = true

omit [Group G] [Fintype I] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem common_bound (F : Y → C(I → G,ℂ)) :
    ∃ M : ℚ, 0 < M ∧ ∀ y, Bounded (F y) M := by
  choose r b using fun y => bounded_exists (F y)
  have p : 0 < 1 + ∑ y, r y := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun y _ => (b y).1.le)
  refine ⟨_,p,fun y => ⟨p,?_,?_⟩⟩
  all_goals
    have t : r y ≤ 1+∑ i, r i :=
      (Finset.single_le_sum (f := r) (fun i _ => (b i).1.le) (Finset.mem_univ y)).trans
        (le_add_of_nonneg_left zero_le_one)
    have l : (r y:ℝ) ≤ ((1+∑ i, r i:ℚ):ℝ) := by exact_mod_cast t
  · exact fun x => ((b y).2.1 x).trans l
  exact fun x => ((b y).2.2 x).trans l

include hd in
theorem existence (r : DenseRange v) (S : Y → Set I) (F : Y → C(I → G,ℂ))
    (h : 0 < mean μ D g) :
    ∃ M δ, ∀ᶠ n : ℕ in atTop, ∃ a : Y → Data n, Certified S F D g v M δ a := by
  obtain ⟨M,p,b⟩ := common_bound F
  obtain ⟨δ,d,j⟩ := fine (half_pos (mul_pos (partition_pos μ D hd) h)) p
  refine ⟨M,δ,?_⟩
  have e : ∀ᶠ n : ℕ in atTop, ∀ y, ∃ a : Data n, Valid (S y)
      (fun i : Fin n => v i.val) δ D (F y) g a :=
    eventually_all.mpr fun y => valid_eventually r d (S y) D (F y) g
  filter_upwards [e] with n z
  choose a t using z
  exact ⟨a,p,d,fun y => ⟨b y,t y,enough μ hd d p (t y) (by linarith only [j])⟩⟩

theorem result {a : Y → Data n} (c : Certified S F D g v M δ a) :
    (hit M δ a = true → ∃ y, mean μ D g < optimum μ hd (S y) (F y)) ∧
    (hit M δ a = false → ∀ y, optimum μ hd (S y) (F y) < 2*mean μ D g) := by
  rw [hit,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨y,p⟩
    exact ⟨y,positive μ hd c.2.1 (c.2.2 y).1 (c.2.2 y).2.1 p⟩
  intro h y
  obtain ⟨b,u,k⟩ := c.2.2 y
  exact miss μ hd c.2.1 b u k (fun a => h ⟨y,a⟩)

end
end Theory.WallSurvey
