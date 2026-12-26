import Mathlib
import math.Irreducible

/-!
# Low-energy spectral weight and a gap

For each vector, bound its spectral weight in (0,u] by M u². The constant
can vary with the vector. A gap is equivalent to this estimate holding
on a nonmeagre set of vectors. For a dense test domain, the exact criterion
is that the closure of a single bounded level contain an open ball.

The obstruction theorem produces a single vector with energy support in
(0,1] violating every such estimate arbitrarily near zero if there is no gap.
The projection and diagonal identities are those of the public Wilson
construction. The argument is independent of dimension and gauge group.
-/
namespace Theory.WilsonSpectrum
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The part of a joint projection-valued measure needed below.
These fields match the public EnergyMomentumMeasure identities. -/
structure Resolution (X H : Type) [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  energy : X → ℝ
  measurable : Measurable energy
  proj : Set X → H →L[ℂ] H
  mul : ∀ {s t}, MeasurableSet s → MeasurableSet t →
    (proj s).comp (proj t) = proj (s ∩ t)
  adj : ∀ {s}, MeasurableSet s → (proj s).adjoint = proj s
  diag : H → Measure X
  eval : ∀ {s}, MeasurableSet s → ∀ v : H, ((diag v).real s : ℂ) = ⟪v,proj s v⟫_ℂ

namespace Resolution
variable (P : Resolution X H)

def low (u : ℝ) := P.energy ⁻¹' Ioc 0 u
def cut (u : ℝ) := P.proj (P.low u)

/-- The vacuum at energy zero is excluded from every window. -/
def Gap := ∃ Δ : ℝ, 0 < Δ ∧ P.cut Δ = 0

theorem measurable_low (u : ℝ) : MeasurableSet (P.low u) :=
  P.measurable measurableSet_Ioc

theorem nested {u v : ℝ} (h : u ≤ v) (x : H) :
    P.cut u (P.cut v x) = P.cut u x := by
  have e : P.low u ⊆ P.low v := fun _ a => ⟨a.1,a.2.trans h⟩
  change ((P.proj (P.low u)).comp (P.proj (P.low v))) x = _
  rw [P.mul (P.measurable_low u) (P.measurable_low v),inter_eq_self_of_subset_left e]
  rfl

theorem diagonal (u : ℝ) (x : H) : (P.diag x).real (P.low u) = ‖P.cut u x‖^2 := by
  have a := P.eval (P.measurable_low u) x
  have b : (P.cut u).adjoint = P.cut u := P.adj (P.measurable_low u)
  have c := (P.cut u).adjoint_inner_left (P.cut u x) x
  rw [b,P.nested le_rfl,inner_self_eq_norm_sq_to_K] at c
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact a.trans c.symm

theorem contract (u : ℝ) (x : H) : ‖P.cut u x‖ ≤ ‖x‖ := by
  have a : ((‖P.cut u x‖^2 : ℝ) : ℂ) = ⟪x,P.cut u x⟫_ℂ := by
    rw [← P.diagonal]
    exact P.eval (P.measurable_low u) x
  have b := norm_inner_le_norm (𝕜 := ℂ) x (P.cut u x)
  rw [← a,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at b
  by_contra! e
  exact (mul_lt_mul_of_pos_right e ((norm_nonneg x).trans_lt e)).not_ge (by rwa [← sq])

def level (M : ℝ) : Set H :=
  {x | ∀ u ∈ Ioc (0:ℝ) 1, (P.diag x).real (P.low u) ≤ M * u^2}

/-- The constant may depend arbitrarily on the state. -/
def controlled : Set H := {x | ∃ M : ℝ, 0 ≤ M ∧ x ∈ P.level M}

theorem closed (M : ℝ) : IsClosed (P.level M) := by
  have e : P.level M = ⋂ u ∈ Ioc (0:ℝ) 1, {x | ‖P.cut u x‖^2 ≤ M * u^2} := by
    ext x
    simp only [level,mem_ofPred_eq,mem_iInter,P.diagonal]
  rw [e]
  exact isClosed_biInter (fun u _ => isClosed_le ((P.cut u).continuous.norm.pow 2) continuous_const)

theorem ball_gap {M : ℝ} (hm : 0 ≤ M) {x : H} {ε : ℝ} (he : 0 < ε)
    (h : Metric.ball x ε ⊆ P.level M) :
    P.cut (min 1 (ε / 8 / (M + 1))) = 0 := by
  let u := min 1 (ε / 8 / (M + 1))
  have hu : 0 < u := by unfold u; positivity
  have small (y : H) (hy : y ∈ Metric.ball x ε) : ‖P.cut u y‖ ≤ ε/8 := by
    have k := h hy u ⟨hu,min_le_left _ _⟩
    rw [P.diagonal] at k
    have e := mul_le_mul_of_nonneg_right (show M ≤ (M+1)^2 by nlinarith) (sq_nonneg u)
    have l : u * (M+1) ≤ ε/8 := (le_div_iff₀ (by positivity : 0 < M+1)).mp (min_le_right _ _)
    refine le_trans ?_ l
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_comm]
    exact k.trans e
  change P.cut u = 0
  ext z
  by_contra! a
  have p : 0 < ‖P.cut u z‖ := norm_pos_iff.mpr a
  let c := ε / 2 / ‖P.cut u z‖
  let v := (c : ℂ) • P.cut u z
  have e : ‖v‖ = ε/2 := by
    have hc : 0 < c := by unfold c; positivity
    unfold v
    rw [norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hc]
    exact div_mul_cancel₀ _ p.ne'
  have mem : x + v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,e]
    linarith
  have eq : P.cut u (x+v) - P.cut u x = v := by
    rw [map_add,add_sub_cancel_left]
    unfold v
    rw [map_smul,P.nested le_rfl]
  have b := norm_sub_le (P.cut u (x+v)) (P.cut u x)
  rw [eq,e] at b
  linarith only [b,he,small _ mem,small _ (Metric.mem_ball_self he)]

theorem meagre (h : ¬ P.Gap) : IsMeagre P.controlled := by
  have bad (m : ℕ) : IsNowhereDense (P.level m) := by
    rw [IsNowhereDense,(P.closed m).closure_eq]
    by_contra hn
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨ε,he,a⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    exact h ⟨_,by positivity,P.ball_gap (Nat.cast_nonneg m) he (a.trans interior_subset)⟩
  refine IsMeagre.mono (s := ⋃ m : ℕ, P.level m) ?_
    (isMeagre_iUnion (fun m => (bad m).isMeagre))
  rintro x ⟨M,_,b⟩
  obtain ⟨m,hm⟩ := exists_nat_gt M
  exact mem_iUnion.mpr ⟨m,fun u hu => (b u hu).trans (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _))⟩

theorem all (h : P.Gap) : P.controlled = Set.univ := by
  obtain ⟨d,hd,hd'⟩ := h
  refine Set.eq_univ_of_forall fun x => ⟨(‖x‖/d)^2,sq_nonneg _,fun u hu => ?_⟩
  rw [P.diagonal]
  rcases le_total u d with l|l
  · have e := P.nested l x
    simp only [hd',zero_apply,map_zero] at e
    rw [← e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((P.contract u x).trans
    ((div_mul_cancel₀ ‖x‖ hd.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left l (by positivity)))) 2

theorem criterion : P.Gap ↔ ¬ IsMeagre P.controlled := by
  constructor
  · intro h
    rw [P.all h]
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
  intro h
  by_contra n
  exact h (P.meagre n)

/-- A uniform constant is needed only on a set of test vectors whose
closure contains one open ball. On the other side of the equivalence
the constant can depend on each vector. -/
theorem dense_criterion {D : Set H} (hD : Dense D) :
    P.Gap ↔ ∃ M : ℝ, 0 ≤ M ∧ (interior (closure (D ∩ P.level M))).Nonempty := by
  constructor
  · rintro ⟨d,hd,hd'⟩
    let M := (1/d)^2
    have a : Metric.ball (0 : H) 1 ⊆ P.level M := by
      intro x hx u _
      rw [Metric.mem_ball,dist_zero_right] at hx
      rw [P.diagonal]
      rcases le_total u d with l|l
      · have e := P.nested l x
        simp only [hd',zero_apply,map_zero] at e
        rw [← e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
        unfold M
        positivity
      have b : ‖P.cut u x‖ ≤ 1/d * u := by
        refine ((P.contract u x).trans hx.le).trans ?_
        exact (div_mul_cancel₀ 1 hd.ne').symm.trans_le (mul_le_mul_of_nonneg_left l (by positivity))
      unfold M
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) b _
    have e : Metric.ball (0 : H) 1 ⊆ closure (D ∩ P.level M) := by
      intro x hx
      apply mem_closure_iff.mpr
      intro U o m
      obtain ⟨y,⟨hy,hb⟩,hyD⟩ :=
        hD.inter_open_nonempty _ (o.inter Metric.isOpen_ball) ⟨x,m,hx⟩
      exact ⟨y,hy,hyD,a hb⟩
    exact ⟨M,sq_nonneg _,0,interior_maximal e Metric.isOpen_ball (Metric.mem_ball_self one_pos)⟩
  rintro ⟨M,hM,x,hx⟩
  obtain ⟨ε,he,b⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  have u := closure_minimal (inter_subset_right (s := D) (t := P.level M)) (P.closed M)
  exact ⟨_,by positivity,P.ball_gap hM he (b.trans (interior_subset.trans u))⟩

/-- If there is no gap, a single state with energy support in (0,1]
violates every quadratic estimate at arbitrarily small positive energies. -/
theorem obstruction (h : ¬ P.Gap) :
    ∃ y : H, P.cut 1 y = y ∧
      ∀ M ε : ℝ, 0 < ε → ∃ u ∈ Ioc (0:ℝ) 1, u < ε ∧ M*u^2 < (P.diag y).real (P.low u) := by
  have e : P.controlled ≠ Set.univ := by
    intro a
    have k := P.meagre h
    rw [a] at k
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty k
  have ex : ∃ x, x ∉ P.controlled := by
    by_contra! a
    exact e (Set.eq_univ_of_forall a)
  obtain ⟨x,hx⟩ := ex
  refine ⟨P.cut 1 x,P.nested le_rfl x,fun M ε he => ?_⟩
  by_contra! q
  let C := max M ((‖x‖/ε)^2)
  apply hx
  refine ⟨C,le_max_of_le_right (sq_nonneg _),fun u hu => ?_⟩
  rcases lt_or_ge u ε with l|l
  · have b := q u hu l
    rw [P.diagonal,P.nested hu.2,← P.diagonal] at b
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [P.diagonal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((P.contract u x).trans
    ((div_mul_cancel₀ ‖x‖ he.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left l (by positivity)))) 2

end Resolution
end
end Theory.WilsonSpectrum
