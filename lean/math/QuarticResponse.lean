import math.QuarticGibbs

/-!
# Connected insertions and a regulator-independent weak-coupling interval

A local bound on the connected response with two Wick vertices suffices.
The three products in the hypothesis correspond to the three spanning
trees on the smeared measurement and two interaction sites. Integrability
is weighted by cell volume. This permits a short-distance singularity.
No cutoff-uniform lower bound on the bare action enters the argument.
-/
namespace Theory.QuarticResponse
open GaussianVertex StableTilt QuarticGibbs ProbabilityTheory MeasureTheory Filter Topology Set
noncomputable section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] {μ : Measure E} [IsGaussian μ]
  (G : Grid μ ι) (X : StrongDual ℝ E)

def double (f : E → ℝ) (i j : ι) (t : ℝ) :=
  G.response f j t * mean μ G.action (G.vertex i) t +
    mean μ G.action f t * G.response (G.vertex i) j t -
    G.response (fun x => f x * G.vertex i x) j t

def pair (i j : ι) (t : ℝ) :=
  double G (fun x => X x^4) i j t -
    (6 * G.response (fun x => X x^2) j t * G.response (fun x => X x^2) i t +
      6 * G.moment X 2 t * double G (fun x => X x^2) i j t)

def total (t : ℝ) := ∑ i, G.w i * ∑ j, G.w j * pair G X i j t

variable {t : ℝ}

theorem second {f : E → ℝ} (hf : Observable μ f) (i : ι) (ht : 0 ≤ t) :
    HasDerivWithinAt (G.response f i)
      (∑ j, G.w j * double G f i j t) (Ici 0) t := by
  have d := ((G.derive hf ht).fun_mul (G.derive (G.vertex_obs i) ht)).fun_sub
    (G.derive (hf.mul (G.vertex_obs i)) ht)
  convert d using 1 <;> try rfl
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold double
  ring

theorem localDerivative (i : ι) (ht : 0 ≤ t) :
    HasDerivWithinAt (G.localSlope X i)
      (∑ j, G.w j * pair G X i j t) (Ici 0) t := by
  have a := (dual μ X).pow 2
  have d := (second G ((dual μ X).pow 4) i ht).fun_sub
    (((G.derive a ht).const_mul 6).fun_mul (second G a i ht))
  convert d using 1 <;> try rfl
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold pair Grid.moment
  ring

theorem curvature (ht : 0 ≤ t) :
    HasDerivWithinAt (G.slopeSum X) (total G X t) (Ici 0) t :=
  HasDerivWithinAt.fun_sum (u := Finset.univ) (A := fun i s => G.w i * G.localSlope X i s)
    (fun i _ => (localDerivative G X i ht).const_mul (G.w i))

/-- A sufficient estimate on *local* correlations. All terms are defined
by the normalized finite Gibbs integrals. The profiles can vary with
regulator and coupling. -/
def Cluster (t C R : ℝ) : Prop :=
  ∃ (ρ : ι → ℝ) (K : ι → ι → ℝ),
    (∀ i, 0 ≤ ρ i) ∧ (∑ i, G.w i * ρ i) ≤ R ∧
    (∀ i, (∑ j, G.w j * K i j) ≤ R) ∧
    ∀ i j, |pair G X i j t| ≤ C * (ρ i * ρ j + ρ i * K i j + ρ j * K j i)

omit [BorelSpace E] [IsGaussian μ] in
theorem bound {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hc : Cluster G X t C R) :
    ‖total G X t‖ ≤ 3*C*R^2 := by
  obtain ⟨ρ,K,hρ,r,k,tree⟩ := hc
  have edge (F : ι → ι → ℝ) (h : ∀ i, (∑ j, G.w j * F i j) ≤ R) :
      (∑ i, ∑ j, G.w i * G.w j * (ρ i * F i j)) ≤ R^2 := by
    calc
      _ ≤ ∑ i, G.w i * ρ i * R := by
        apply Finset.sum_le_sum
        intro i _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (mul_nonneg (G.nonneg i) (hρ i)))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => le_of_eq (by ring))
      _ ≤ R^2 := by rw [← Finset.sum_mul,sq]; exact mul_le_mul_of_nonneg_right r hR
  have rev : (∑ i, ∑ j, G.w i * G.w j * (ρ j * K j i)) ≤ R^2 := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (edge K k)
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum (fun j _ => le_of_eq (by ring))
  rw [Real.norm_eq_abs,total]
  calc
    _ ≤ ∑ i, ∑ j, G.w i * G.w j * |pair G X i j t| := by
      simp_rw [Finset.mul_sum,← mul_assoc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (mul_nonneg (G.nonneg i) (G.nonneg j))]
    _ ≤ C * ∑ i, ∑ j, (G.w i * G.w j * (ρ i * ρ j) +
        G.w i * G.w j * (ρ i * K i j) + G.w i * G.w j * (ρ j * K j i)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => ?_)
      exact (mul_le_mul_of_nonneg_left (tree i j)
        (mul_nonneg (G.nonneg i) (G.nonneg j))).trans (le_of_eq (by ring))
    _ ≤ 3*C*R^2 := by
      simp_rw [Finset.sum_add_distrib]
      have d := add_le_add (add_le_add (edge (fun _ j => ρ j) (fun _ => r)) (edge K k)) rev
      exact (mul_le_mul_of_nonneg_left d hC).trans (le_of_eq (by ring))

/-- A common strictly negative margin, suitable for passage to a limit. -/
theorem margin (h : Centered μ) {C R a : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : a ≤ G.overlap X) (ht : 0 < t) (small : 3*C*R^2*t ≤ 12*a)
    (hc : ∀ s ∈ Icc 0 t, Cluster G X s C R) :
    G.connected X t ≤ -12*a*t := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (G.connected X) (G.slopeSum X) ht
    (fun u hu => (G.derivative X hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (G.derivative X hu.1.le).hasDerivAt (Ici_mem_nhds hu.1))
  have b := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (hu : u ∈ Icc 0 t) => (curvature G X hu.1).mono Icc_subset_Ici_self)
    (fun u hu => bound G X hC hR (hc u hu)) (left_mem_Icc.mpr ht.le)
    (show s ∈ Icc 0 t from ⟨hs.1.le,hs.2.le⟩)
  rw [Real.norm_eq_abs,G.coefficient X h,Real.norm_eq_abs,sub_zero,abs_of_pos hs.1] at b
  have b' := (le_abs_self _).trans (b.trans
    (mul_le_mul_of_nonneg_left hs.2.le (by positivity)))
  rw [G.free X h,sub_zero,sub_zero] at he
  rw [← div_le_iff₀ ht,← he]
  linarith only [b',ha,small]

end
end Theory.QuarticResponse
