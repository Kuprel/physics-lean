import math.WilsonString
import math.WilsonGrowth

/-!
# The string tension and the overlap of a loom

Let B have norm at most s on the functions of the slices 0 and 1. The exact one-step inequality, the
growth of the noisy transport and the decay of the string improve this bound to exp(-σr) (s + 3δ),
where δ is the defect of the loom (`Loom.improve`). If some function v has
(v,Bv) ≥ (3/4) (v,v) > 0, then no bound is smaller than 3/4. So the iteration cannot decrease the
bound to 0, and

  σ r ≤ 4 δ

(`Loom.tension_le`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonTension
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] {r : ℕ}
  (T : Loom G Λ Ω r) [IsProbabilityMeasure P]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Nonempty Λ] in
theorem unity_pair : Pair R (Frob (Λ × N)) (unity G (Λ × N)) := ⟨∅,by simp,Thru.const _⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Nonempty Λ] [Nonempty Ω] in
theorem Loom.push_pow {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ((T.push R hb)^M) (unity G (Λ × N)) ∈ Half (Frob (Λ × N)) := by
  induction M with
  | zero => exact pair_half (R := R) unity_pair
  | succ M ih =>
    rw [pow_succ']
    exact T.push_half hb ih

omit [Nonempty Λ] [Nonempty Ω] in
theorem Loom.chain (l : Limit R ν β P) (hβ : 0 < β) (hb : 0 < β / Fintype.card N) (M : ℕ) :
    2 * ∫ z, ‖ofMat (stack (T.sheet R) r M z)‖^2 ∂P.map axial ≤
      pr P (Frob (Λ × N)) (unity G (Λ × N)) (((T.push R hb)^M) (unity G (Λ × N))) +
        ∫ z, ⟪ofMat (stack (T.sheet R) r M (fold z)),ofMat (stack (T.sheet R) r M z)⟫_ℝ
          ∂P.map axial :=
  l.chain_step hβ hb T.spot_injective T.spot_flat T.block_mild T.block_lines M

omit [Nonempty Λ] [Nonempty Ω] in
/-- The one-step inequality with a bound for the powers of the noisy transport. -/
theorem Loom.step_le (l : Limit R ν β P) (hβ : 0 < β) (hb : 0 < β / Fintype.card N) {K : ℝ} {M : ℕ}
    (g : amp (pr P (Frob (Λ × N))) (((T.push R hb)^M) (unity G (Λ × N))) ≤ K) :
    2 * ∫ z, ‖ofMat (stack (T.sheet R) r M z)‖^2 ∂P.map axial ≤
      amp (pr P (Frob (Λ × N))) (unity G (Λ × N)) * K +
        ∫ z, ⟪ofMat (stack (T.sheet R) r M (fold z)),ofMat (stack (T.sheet R) r M z)⟫_ℝ
          ∂P.map axial := by
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × N)), 0 ≤ pr P (Frob (Λ × N)) x x :=
    fun x hx => l.pr_pos hx
  have half : unity G (Λ × N) ∈ Half (G := G) (Frob (Λ × N)) := pair_half (R := R) unity_pair
  have x : |pr P (Frob (Λ × N)) (unity G (Λ × N)) (((T.push R hb)^M) (unity G (Λ × N)))| ≤ _ :=
    amp_pair l.pr_symm pos half (T.push_pow hb M)
  have y : pr P (Frob (Λ × N)) (unity G (Λ × N)) (((T.push R hb)^M) (unity G (Λ × N))) ≤
      amp (pr P (Frob (Λ × N))) (unity G (Λ × N)) * K :=
    (le_abs_self _).trans (x.trans (mul_le_mul_of_nonneg_left g (amp_nonneg _)))
  exact le_trans (T.chain l hβ hb M) (add_le_add y le_rfl)

omit [Extra] in
theorem squeeze {C X t e : ℝ} (h : 2*C ≤ X + t) (d : t ≤ e*C) (C0 : 0 ≤ C) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) : t ≤ e*X := by
  have a := mul_le_of_le_one_left C0 e1
  exact d.trans (mul_le_mul_of_nonneg_left (by linarith only [h,d,a]) e0)

omit [Nonempty Λ] [Nonempty Ω] in
/-- The pairing of the slices decays like the string times the growth of the noisy transport. -/
theorem Loom.trace_le (l : Limit R ν β P) (hβ : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (hr : 1 ≤ r) (hb : 0 < β / Fintype.card N)
    {K : ℝ} {M : ℕ}
    (g : amp (pr P (Frob (Λ × N))) (((T.push R hb)^M) (unity G (Λ × N))) ≤ K) :
    ∫ z, ⟪ofMat (stack (T.sheet R) r M (fold z)),ofMat (stack (T.sheet R) r M z)⟫_ℝ
      ∂P.map axial ≤ Real.exp (-(tension R P * (M*r : ℕ))) *
        (amp (pr P (Frob (Λ × N))) (unity G (Λ × N)) * K) := by
  have σ0 := tension_nonneg l hβ.le
  exact squeeze (T.step_le l hβ hb g) (l.string_decay T hβ small hr M)
    (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg σ0 (Nat.cast_nonneg _))))

omit [Extra] in
theorem string_pow (σ : ℝ) (M r : ℕ) (a K q : ℝ) :
    Real.exp (-(σ * (M*r : ℕ))) * (a * (K * q^M)) = a * K * (Real.exp (-(σ * r)) * q)^M := by
  have e : Real.exp (-(σ * (M*r : ℕ))) = Real.exp (-(σ * r))^M := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e,mul_pow]
  ring

/-- **The noise and the string improve every bound of the transport.** -/
theorem Loom.improve (l : Limit R ν β P) (hβ : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (hr : 1 ≤ r) (hb : 0 < β / Fintype.card N)
    {s δ : ℝ} (hs : 3/4 ≤ s) (δ0 : 0 ≤ δ) (hδ : T.defect N (β / Fintype.card N) ≤ δ)
    (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N (β / Fintype.card N) h h' ω k k' ω' ≤ 1/4)
    (con : ∀ ψ : C(Cell → G,Frob (Λ × N)), Pair R (Frob (Λ × N)) ψ →
      amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤ s * amp (pr P (Frob (Λ × N))) ψ)
    (ψ : C(Cell → G,Frob (Λ × N))) (hψ : Pair R (Frob (Λ × N)) ψ) :
    amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤
      Real.exp (-(tension R P * r)) * (s + 3*δ) * amp (pr P (Frob (Λ × N))) ψ := by
  obtain ⟨K,K0,g⟩ := T.grow l hb hs δ0 hδ δ1 hc con (unity_pair (G := G) (R := R))
  have q0 : 0 ≤ s + 3*δ := by linarith only [hs,δ0]
  have b (M : ℕ) := (T.trace_le l hβ small hr hb (g M)).trans_eq (string_pow _ _ _ _ _ _)
  exact l.amp_sand hβ hr (T.sheet_cont R) (T.sheet_late R) (fun _ => rfl) (T.plain_ahead R)
    (T.plain_faces R) (mul_nonneg (amp_nonneg _) K0) (mul_nonneg (Real.exp_pos _).le q0)
    (Eventually.of_forall fun n => b (2*n)) hψ

/-- **The string tension is bounded by the overlap of the routes.** -/
theorem Loom.tension_le (l : Limit R ν β P) (hβ : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (hr : 1 ≤ r) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hδ : T.defect N (β / Fintype.card N) ≤ δ) (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N (β / Fintype.card N) h h' ω k k' ω' ≤ 1/4)
    {v : C(Cell → G,Frob (Λ × N))} (hv : Pair R (Frob (Λ × N)) v)
    (pv : 0 < pr P (Frob (Λ × N)) v v)
    (e : 3/4 * pr P (Frob (Λ × N)) v v ≤ pr P (Frob (Λ × N)) v (T.pull R v)) :
    tension R P * r ≤ 4*δ := by
  have hb : 0 < β / Fintype.card N := div_pos hβ (Nat.cast_pos.mpr Fintype.card_pos)
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × N)), 0 ≤ pr P (Frob (Λ × N)) x x :=
    fun x hx => l.pr_pos hx
  have floor (s : ℝ) (k : ∀ ψ : C(Cell → G,Frob (Λ × N)), Pair R (Frob (Λ × N)) ψ →
      amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤ s * amp (pr P (Frob (Λ × N))) ψ) : 3/4 ≤ s := by
    have a := (le_abs_self _).trans (amp_pair l.pr_symm pos (pair_half hv)
      (T.pull_half (R := R) (pair_half hv)))
    have b := mul_le_mul_of_nonneg_left (k v hv) (amp_nonneg (B := pr P (Frob (Λ × N))) v)
    have c := amp_sq pos (pair_half hv)
    refine le_of_mul_le_mul_right ?_ pv
    calc _ ≤ _ := e.trans (a.trans b)
      _ = s * amp (pr P (Frob (Λ × N))) v ^ 2 := by ring
      _ = _ := by rw [c]
  by_contra n
  have n := not_le.mp n
  let θ := Real.exp (-(tension R P * r)) * (1 + 4*δ)
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ < 1 := by
    have a : 1 + 4*δ < Real.exp (tension R P * r) :=
      lt_of_le_of_lt (by linarith only [Real.add_one_le_exp (4*δ)]) (Real.exp_lt_exp.mpr n)
    change Real.exp (-(tension R P * r)) * (1 + 4*δ) < 1
    rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
    exact a
  have claim (n : ℕ) : ∀ ψ : C(Cell → G,Frob (Λ × N)), Pair R (Frob (Λ × N)) ψ →
      amp (pr P (Frob (Λ × N))) (T.pull R ψ) ≤ θ^n * amp (pr P (Frob (Λ × N))) ψ := by
    induction n with
    | zero =>
      intro ψ h
      rw [pow_zero,one_mul]
      exact T.pull_amp l (pair_half h)
    | succ n ih =>
      intro ψ h
      have s := floor _ ih
      refine (T.improve l hβ small hr hb s δ0 hδ δ1 hc ih ψ h).trans
        (mul_le_mul_of_nonneg_right ?_ (amp_nonneg _))
      have a : θ^n + 3*δ ≤ θ^n * (1 + 4*δ) := by nlinarith only [s,δ0]
      refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq ?_
      rw [pow_succ]
      change _ = θ^n * (Real.exp (-(tension R P * r)) * (1 + 4*δ))
      ring
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 3/4 by norm_num) θ1
  exact absurd (floor _ (claim m)) (not_le.mpr hm)

end

end
end Theory.WilsonLoom
