import math.WilsonMoves

/-!
# Moves which depend on the configuration

`Limit.move` multiplies the links of a finite set S by fixed group elements. Here the factors
may depend on the configuration, as long as they do not depend on the links of S themselves.
The state still changes only by the weight of the plaquettes around S (`Limit.skew`). The proof
averages the fixed moves over the Haar measure on S.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
noncomputable section

section
variable [Extra]
variable {G : Type} [Group G] (S : Finset Cell)

theorem fill_mul (u v : S → G) : fill S (u * v) = fill S u * fill S v := by
  funext e
  by_cases h : e ∈ S <;> simp [fill,h]

theorem fill_away (u : S → G) {e : Cell} (h : e ∉ S) : fill S u e = 1 := dif_neg h

theorem fill_here (u : S → G) (e : S) : fill S u e.1 = u e := dif_pos e.2

end

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {S : Finset Cell}
  {B : Finset ((Axis → ℤ) × Plane)}

/-- `Limit.move` for every continuous observable. -/
theorem Limit.move_all (h : Limit R ν β P) (hB : ∀ e ∈ S, around unit e ⊆ B) (u : S → G)
    (f : C(Cell → G,ℝ)) :
    ∫ x, f (x * fill S u) * Real.exp (load R β B x - load R β B (x * fill S u)) ∂P =
      ∫ x, f x ∂P := by
  have := h.prob
  have c := load_cont R β B
  have one := h.move hB u (s := ∅) (f := 1) fun _ _ _ => rfl
  simp only [ContinuousMap.one_apply,one_mul,integral_const,probReal_univ,smul_eq_mul,
    mul_one] at one
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨s,g,hg,k⟩ := uses_dense f (half_pos hε)
  have m := h.move hB u hg
  have a := integral_close P k
  have b : |∫ x, f (x * fill S u) * Real.exp (load R β B x - load R β B (x * fill S u)) ∂P -
      ∫ x, g (x * fill S u) * Real.exp (load R β B x - load R β B (x * fill S u)) ∂P| ≤ ε/2 := by
    rw [← integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (cont_int (by fun_prop))
      (cont_int (P := P) (f := fun x => ε/2 *
        Real.exp (load R β B x - load R β B (x * fill S u))) (by fun_prop)) fun x => ?_).trans_eq
          (by rw [integral_const_mul,one,mul_one]))
    dsimp only
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (k _) (Real.exp_pos _).le
  rw [m] at b
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  rw [abs_le]
  constructor <;> linarith only [a'.1,a'.2,b'.1,b'.2]

/-- **Moves with factors that depend on the other links.** -/
theorem Limit.skew (h : Limit R ν β P) (hB : ∀ e ∈ S, around unit e ⊆ B)
    {k : (Cell → G) → S → G} (hk : Continuous k) (fix : ∀ x u, k (x * fill S u) = k x)
    (f : C(Cell → G,ℝ)) :
    ∫ x, f (x * fill S (k x)) *
        Real.exp (load R β B x - load R β B (x * fill S (k x))) ∂P = ∫ x, f x ∂P := by
  have := h.prob
  have c := load_cont R β B
  have cS := fill_cont (G := G) S
  let m : Measure (S → G) := Measure.pi fun _ => ν
  have rm : m.IsMulRightInvariant := haar_right _
  let A (x : Cell → G) (v : S → G) : ℝ :=
    f (x * fill S v) * Real.exp (load R β B x - load R β B (x * fill S v))
  have cA : Continuous (Function.uncurry A) := by
    unfold Function.uncurry A
    fun_prop
  have cK : Continuous (Function.uncurry fun (x : Cell → G) (v : S → G) => A x (v * k x)) :=
    cA.comp (continuous_fst.prodMk (continuous_snd.mul (hk.comp continuous_fst)))
  have ints {F : (Cell → G) × (S → G) → ℝ} (hF : Continuous F) : Integrable F (P.prod m) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- a fixed move of the moved observable
  have each (v : S → G) : ∫ x, A x (v * k x) ∂P = ∫ x, A x (k x) ∂P := by
    have a := h.move_all hB v ⟨fun x => A x (k x),cA.comp (continuous_id.prodMk hk)⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) a
    change f (x * fill S (v * k x)) * Real.exp (load R β B x - load R β B (x * fill S (v * k x))) =
      f (x * fill S v * fill S (k (x * fill S v))) * Real.exp (load R β B (x * fill S v) -
        load R β B (x * fill S v * fill S (k (x * fill S v)))) *
          Real.exp (load R β B x - load R β B (x * fill S v))
    rw [fix,mul_assoc x,← fill_mul,mul_assoc (f _),← Real.exp_add]
    congr 2
    ring
  have plain (v : S → G) : ∫ x, A x v ∂P = ∫ x, f x ∂P := h.move_all hB v f
  have inner (x : Cell → G) : ∫ v, A x (v * k x) ∂m = ∫ v, A x v ∂m :=
    integral_mul_right_eq_self (μ := m) (A x) (k x)
  have s1 := integral_integral_swap (μ := P) (ν := m) (ints cK)
  have s2 := integral_integral_swap (μ := P) (ν := m) (ints cA)
  simp only [each,plain,inner,integral_const,probReal_univ,one_smul] at s1 s2
  exact s1.symm.trans s2

end

end
end Theory.WilsonVacuum
