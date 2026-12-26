import Mathlib
import math.Irreducible

/-!
# A compact family of reversible changes

A reversible change of a state set is an invertible straight-line map of that
set onto itself. The maps form a group. If the state set is closed and bounded
and has an interior, two further facts follow.

* `reversible_bounded`: one constant bounds the linear part of every such map
  and the point where it sends the origin. States have to stay states, and an
  interior ball is what measures the linear part.
* `reversible_closed`: a limit of such maps is again one. The inverses are
  bounded by the same constant, so the limit stays invertible, and a closed
  state set contains the limit of its points.
* `reversible_compact`: in finitely many dimensions the family is compact.
* `symmetry_topologicalGroup`, `symmetry_compactSpace`: with the topology of
  that embedding, the family is a compact topological group.
* `reversible_compact_of_finiteShape`, `symmetry_topologicalGroup_of_finiteShape`,
  `symmetry_compactSpace_of_finiteShape`: the same, from `FiniteShape`, which is finite state geometry.
  `finiteShape_closedBall` shows that finite state geometry can hold.

The straight-line shape is the meaning of a reversible change used here. That
the state set is closed and bounded, in finitely many dimensions, is finite state geometry, taken
as a hypothesis.
-/

namespace Theory.Symmetries

noncomputable section

open Set Metric Filter Topology Bornology ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A reversible change of the state set `S`: an invertible straight-line map
of `S` onto itself. -/
def reversible (S : Set V) : Set (V ≃ᵃ[ℝ] V) :=
  {e | e '' S = S}

theorem mem_reversible {S : Set V} {e : V ≃ᵃ[ℝ] V} :
    e ∈ reversible S ↔ e '' S = S :=
  Iff.rfl

theorem reversible_one (S : Set V) : (1 : V ≃ᵃ[ℝ] V) ∈ reversible S := by
  rw [mem_reversible, AffineEquiv.coe_one, image_id]

theorem reversible_inv {S : Set V} {e : V ≃ᵃ[ℝ] V} (he : e ∈ reversible S) :
    e⁻¹ ∈ reversible S := by
  rw [mem_reversible] at he ⊢
  rw [AffineEquiv.inv_def]
  have h := e.toEquiv.symm_image_image S
  simp only [AffineEquiv.coe_toEquiv, AffineEquiv.coe_symm_toEquiv] at h
  rw [he] at h
  exact h

theorem reversible_mul {S : Set V} {e f : V ≃ᵃ[ℝ] V}
    (he : e ∈ reversible S) (hf : f ∈ reversible S) :
    e * f ∈ reversible S := by
  rw [mem_reversible, AffineEquiv.coe_mul, image_comp]
  rw [mem_reversible] at he hf
  rw [hf, he]

/-- The reversible changes of `S` are a subgroup of the straight-line
bijections. -/
def reversibleSubgroup (S : Set V) : Subgroup (V ≃ᵃ[ℝ] V) where
  carrier := reversible S
  mul_mem' := reversible_mul
  one_mem' := reversible_one S
  inv_mem' := reversible_inv

@[simp] theorem coe_reversibleSubgroup (S : Set V) :
    (reversibleSubgroup S : Set (V ≃ᵃ[ℝ] V)) = reversible S :=
  rfl

/-- The group of reversible straight-line maps of `S`. -/
abbrev Symmetry (S : Set V) := reversibleSubgroup S

variable [FiniteDimensional ℝ V]

/-- **finite state geometry. Finiteness.** The state set is closed and bounded and has an
interior, in a space of finitely many dimensions. Compactness is that shape. -/
def FiniteShape (S : Set V) : Prop :=
  IsCompact S ∧ (interior S).Nonempty

/-- The linear part of a straight-line bijection, as a continuous linear map,
together with the point it sends the origin to. In finitely many dimensions
every linear map is continuous, so nothing is lost. -/
def chart (e : V ≃ᵃ[ℝ] V) : (V →L[ℝ] V) × V :=
  ((e.linear : V →ₗ[ℝ] V).toContinuousLinearMap, e 0)

@[simp] theorem chart_fst (e : V ≃ᵃ[ℝ] V) :
    (chart e).1 = (e.linear : V →ₗ[ℝ] V).toContinuousLinearMap :=
  rfl

@[simp] theorem chart_snd (e : V ≃ᵃ[ℝ] V) : (chart e).2 = e 0 := rfl

theorem apply_eq_chart (e : V ≃ᵃ[ℝ] V) (x : V) :
    e x = (chart e).1 x + (chart e).2 := by
  have h := e.map_vadd (0 : V) x
  simp only [vadd_eq_add, add_zero] at h
  simpa [chart, LinearMap.coe_toContinuousLinearMap'] using h

omit [FiniteDimensional ℝ V] in
theorem symm_apply_sub (e : V ≃ᵃ[ℝ] V) (x : V) :
    e.symm x = e.linear.symm (x - e 0) := by
  apply e.linear.injective
  rw [LinearEquiv.apply_symm_apply]
  have h := (e : V →ᵃ[ℝ] V).linear_apply_vsub (e.symm x) (0 : V)
  rw [AffineEquiv.coe_linear, vsub_eq_sub, sub_zero, AffineEquiv.coe_toAffineMap,
    AffineEquiv.apply_symm_apply] at h
  exact h

theorem symm_apply_chart (e : V ≃ᵃ[ℝ] V) (x : V) :
    e⁻¹ x = (chart e⁻¹).1 (x - e 0) := by
  rw [AffineEquiv.inv_def, symm_apply_sub]
  simp [chart, LinearMap.coe_toContinuousLinearMap']

theorem chart_inv_snd (e : V ≃ᵃ[ℝ] V) :
    (chart e⁻¹).2 = - (chart e⁻¹).1 (e 0) := by
  rw [show (chart e⁻¹).2 = e⁻¹ 0 from rfl, symm_apply_chart]
  simp [map_neg]

theorem chart_mul (e f : V ≃ᵃ[ℝ] V) :
    chart (e * f) =
      ((chart e).1.comp (chart f).1,
        (chart e).1 (chart f).2 + (chart e).2) := by
  apply Prod.ext
  · ext x
    simp only [chart, comp_apply, LinearMap.coe_toContinuousLinearMap']
    change (e * f).linear x = e.linear (f.linear x)
    have hlin : (e * f).linear = f.linear.trans e.linear := rfl
    rw [hlin, LinearEquiv.trans_apply]
  · simp only [chart_snd]
    rw [AffineEquiv.coe_mul]
    change e (f 0) = (chart e).1 (f 0) + e 0
    rw [apply_eq_chart e]
    simp [chart]

theorem chart_injective : Function.Injective (chart : (V ≃ᵃ[ℝ] V) → _) := by
  intro e f h
  apply AffineEquiv.ext
  intro x
  rw [apply_eq_chart e, apply_eq_chart f, h]

/-- **The family is bounded.** One positive constant bounds the operator norm
of the linear part, and the norm of the image of the origin, for every
reversible straight-line map of `S`. -/
theorem reversible_bounded {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) :
    ∃ M, 0 < M ∧ ∀ e ∈ reversible S,
      ‖(chart e).1‖ ≤ M ∧ ‖(chart e).2‖ ≤ M := by
  obtain ⟨c, hc⟩ := hInt
  rw [mem_interior_iff_mem_nhds] at hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨R, hR, hnorm⟩ := hS.isBounded.exists_pos_norm_le
  have hcS : c ∈ S := hball (mem_ball_self hr)
  have hMpos : 0 < 4 * R / r := by positivity
  refine ⟨max (4 * R / r) (R + 4 * R / r * ‖c‖),
    hMpos.trans_le (le_max_left _ _), ?_⟩
  intro e he
  rw [mem_reversible] at he
  have hinto : ∀ x ∈ S, e x ∈ S := by
    intro x hx
    have hx' : e x ∈ e '' S := mem_image_of_mem _ hx
    rwa [he] at hx'
  have hsmall : ∀ v, ‖v‖ ≤ r / 2 → ‖e.linear v‖ ≤ 2 * R := by
    intro v hv
    have hvS : v + c ∈ S := hball <| by
      rw [mem_ball, dist_eq_norm]
      have hdist : ‖v + c - c‖ = ‖v‖ := by simp
      rw [hdist]
      exact hv.trans_lt (half_lt_self hr)
    have hsum : e.linear v + e c = e (v + c) := by
      simpa [vadd_eq_add] using (e.map_vadd c v).symm
    have hlin : e.linear v = e (v + c) - e c := eq_sub_of_add_eq hsum
    calc ‖e.linear v‖ = ‖e (v + c) - e c‖ := by rw [hlin]
      _ ≤ ‖e (v + c)‖ + ‖e c‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hnorm _ (hinto _ hvS)) (hnorm _ (hinto _ hcS))
      _ = 2 * R := by ring
  have hlin : ∀ v, ‖e.linear v‖ ≤ (4 * R / r) * ‖v‖ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · set s : ℝ := r / (2 * ‖v‖)
      have hs0 : 0 < s := by positivity
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hsn : ‖s • v‖ = r / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        unfold s
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv0]
      have hsm : ‖e.linear (s • v)‖ ≤ 2 * R := hsmall _ hsn.le
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at hsm
      have hr0 : r ≠ 0 := hr.ne'
      calc ‖e.linear v‖ ≤ (2 * R) / s := (le_div_iff₀' hs0).mpr hsm
        _ = (4 * R / r) * ‖v‖ := by
            unfold s
            field_simp
            ring
  have hop : ‖(chart e).1‖ ≤ 4 * R / r := by
    apply opNorm_le_bound
    · positivity
    · intro v
      simpa [chart, LinearMap.coe_toContinuousLinearMap'] using hlin v
  have h0 : e 0 = e c - e.linear c := by
    have h := e.map_vadd c (-c)
    simp_rw [vadd_eq_add] at h
    rw [neg_add_cancel, map_neg, ← sub_eq_neg_add] at h
    exact h
  have htrans : ‖e 0‖ ≤ R + (4 * R / r) * ‖c‖ := by
    calc ‖e 0‖ = ‖e c - e.linear c‖ := by rw [h0]
      _ ≤ ‖e c‖ + ‖e.linear c‖ := norm_sub_le _ _
      _ = ‖e c‖ + ‖(chart e).1 c‖ := by
          simp [chart, LinearMap.coe_toContinuousLinearMap']
      _ ≤ R + ‖(chart e).1‖ * ‖c‖ := by
          gcongr
          · exact hnorm _ (hinto _ hcS)
          · exact (chart e).1.le_opNorm c
      _ ≤ R + (4 * R / r) * ‖c‖ := by gcongr
  exact ⟨hop.trans (le_max_left _ _), by simpa [chart] using htrans.trans (le_max_right _ _)⟩

omit [FiniteDimensional ℝ V] in
/-- If linear maps `A n` converge, and maps `B n` undo them and stay bounded,
then `B n` converges to the inverse of the limit. -/
private lemma tendsto_clm_symm {A B : ℕ → V →L[ℝ] V} {ALim BLim : V →L[ℝ] V}
    {M : ℝ} (hAB : ∀ n v, B n (A n v) = v) (_hLeft : ∀ v, BLim (ALim v) = v)
    (hRight : ∀ v, ALim (BLim v) = v) (hA : Tendsto A atTop (𝓝 ALim))
    (hBnd : ∀ n, ‖B n‖ ≤ M) : Tendsto B atTop (𝓝 BLim) := by
  have hEq : ∀ n, B n - BLim = B n * ((ALim - A n) * BLim) := by
    intro n
    ext v
    simp only [sub_apply]
    have hAv : ALim (BLim v) = v := hRight v
    have hAn : B n (A n (BLim v)) = BLim v := hAB n (BLim v)
    calc B n v - BLim v
        = B n (ALim (BLim v)) - B n (A n (BLim v)) := by rw [hAv, hAn]
      _ = B n (ALim (BLim v) - A n (BLim v)) := by rw [← map_sub]
      _ = B n ((ALim - A n) (BLim v)) := by rw [sub_apply]
  rw [tendsto_iff_dist_tendsto_zero]
  have hle : ∀ n, dist (B n) BLim ≤ M * (‖ALim - A n‖ * ‖BLim‖) := by
    intro n
    rw [dist_eq_norm, hEq n]
    calc ‖B n * ((ALim - A n) * BLim)‖
        ≤ ‖B n‖ * ‖(ALim - A n) * BLim‖ := norm_mul_le _ _
      _ ≤ ‖B n‖ * (‖ALim - A n‖ * ‖BLim‖) := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ M * (‖ALim - A n‖ * ‖BLim‖) :=
          mul_le_mul_of_nonneg_right (hBnd n)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsub := (tendsto_const_nhds (x := ALim)).sub hA
  simp only [sub_self] at hsub
  have hnorm := (continuous_norm.tendsto (0 : V →L[ℝ] V)).comp hsub
  simp only [Function.comp_def, norm_zero] at hnorm
  have hprod := hnorm.mul_const ‖BLim‖
  simp only [zero_mul] at hprod
  have hupper := (tendsto_const_nhds (x := M)).mul hprod
  simp only [mul_zero] at hupper
  exact squeeze_zero (fun _ => dist_nonneg) hle hupper

omit [FiniteDimensional ℝ V] in
/-- Applying a convergent bounded family of linear maps to a convergent
vector gives a convergent vector. -/
private lemma tendsto_clm_apply {B : ℕ → V →L[ℝ] V} {BLim : V →L[ℝ] V}
    {z : ℕ → V} {zLim : V} {M : ℝ} (hB : Tendsto B atTop (𝓝 BLim))
    (hz : Tendsto z atTop (𝓝 zLim)) (hBnd : ∀ n, ‖B n‖ ≤ M) :
    Tendsto (fun n => B n (z n)) atTop (𝓝 (BLim zLim)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hle : ∀ n, dist (B n (z n)) (BLim zLim) ≤
      M * ‖z n - zLim‖ + ‖B n - BLim‖ * ‖zLim‖ := by
    intro n
    rw [dist_eq_norm]
    have hsplit : B n (z n) - BLim zLim =
        B n (z n - zLim) + (B n - BLim) zLim := by
      rw [map_sub, sub_apply]
      abel
    calc ‖B n (z n) - BLim zLim‖
        = ‖B n (z n - zLim) + (B n - BLim) zLim‖ := by rw [hsplit]
      _ ≤ ‖B n (z n - zLim)‖ + ‖(B n - BLim) zLim‖ := norm_add_le _ _
      _ ≤ ‖B n‖ * ‖z n - zLim‖ + ‖B n - BLim‖ * ‖zLim‖ := by
          gcongr
          · exact (B n).le_opNorm _
          · exact (B n - BLim).le_opNorm _
      _ ≤ M * ‖z n - zLim‖ + ‖B n - BLim‖ * ‖zLim‖ := by
          gcongr
          exact hBnd n
  have hzsub := hz.sub (tendsto_const_nhds (x := zLim))
  simp only [sub_self] at hzsub
  have hz0 := (continuous_norm.tendsto (0 : V)).comp hzsub
  simp only [Function.comp_def, norm_zero] at hz0
  have hBdist := tendsto_iff_dist_tendsto_zero.mp hB
  simp only [dist_eq_norm] at hBdist
  have hupper :=
    ((tendsto_const_nhds (x := M)).mul hz0).add (hBdist.mul_const ‖zLim‖)
  simp only [mul_zero, zero_mul, add_zero] at hupper
  exact squeeze_zero (fun _ => dist_nonneg) hle hupper

/-- **The family is closed.** A limit of reversible straight-line maps of `S`
is the chart of another such map. -/
theorem reversible_closed {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) : IsClosed (chart '' reversible S) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have hseq : ∀ n, ∃ e, e ∈ reversible S ∧ chart e = u n := hu
  choose e heS hchart using hseq
  obtain ⟨M, -, hM⟩ := reversible_bounded hS hInt
  have hA : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hlower : ∀ n v, ‖v‖ ≤ M * ‖(u n).1 v‖ := by
    intro n v
    have hinv : (e n)⁻¹ ∈ reversible S := reversible_inv (heS n)
    have hback : (chart (e n)⁻¹).1 ((chart (e n)).1 v) = v := by
      simp [chart, AffineEquiv.inv_def, AffineEquiv.linear_symm,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.symm_apply_apply]
    have hcoe : ‖v‖ ≤ ‖(chart (e n)⁻¹).1‖ * ‖(chart (e n)).1 v‖ := by
      calc ‖v‖ = ‖(chart (e n)⁻¹).1 ((chart (e n)).1 v)‖ := by rw [hback]
        _ ≤ ‖(chart (e n)⁻¹).1‖ * ‖(chart (e n)).1 v‖ :=
          (chart (e n)⁻¹).1.le_opNorm _
    have hmul : ‖(chart (e n)⁻¹).1‖ * ‖(chart (e n)).1 v‖ ≤
        M * ‖(chart (e n)).1 v‖ :=
      mul_le_mul_of_nonneg_right (hM _ hinv).1 (norm_nonneg _)
    simpa [hchart n] using hcoe.trans hmul
  have hzero : ∀ v, p.1 v = 0 → v = 0 := by
    intro v hv
    have hle : ∀ n, ‖v‖ ≤ M * ‖(u n).1 v‖ := fun n => hlower n v
    have hAx : Tendsto (fun n => (u n).1 v) atTop (𝓝 (p.1 v)) := by
      exact (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous_left
        (e₂ := v)).tendsto p.1).comp hA
    have htend : Tendsto (fun n => M * ‖(u n).1 v‖) atTop (𝓝 0) := by
      have hnorm := (continuous_norm.tendsto (p.1 v)).comp hAx
      rw [hv, norm_zero] at hnorm
      simpa using tendsto_const_nhds.mul hnorm
    have hmem : (0 : ℝ) ∈ Ici ‖v‖ :=
      isClosed_Ici.mem_of_tendsto htend (Eventually.of_forall hle)
    exact norm_eq_zero.mp (le_antisymm (mem_Ici.mp hmem) (norm_nonneg _))
  let fLM : V →ₗ[ℝ] V := p.1
  have hinj : Function.Injective fLM := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero (a - b)
    have hab' : p.1 a = p.1 b := by simpa [fLM] using hab
    rw [map_sub, hab', sub_self]
  have hsurj : Function.Surjective fLM :=
    LinearMap.injective_iff_surjective.mp hinj
  let L : V ≃ₗ[ℝ] V := { fLM, Equiv.ofBijective fLM ⟨hinj, hsurj⟩ with }
  have hL : ∀ x, L x = p.1 x := fun _ => rfl
  let eFun : V → V := fun x => p.1 x + p.2
  let eLim : V ≃ᵃ[ℝ] V := AffineEquiv.mk' eFun L 0 (by
    intro x
    simp only [eFun, vsub_eq_sub, sub_zero, vadd_eq_add, map_zero, zero_add, hL])
  have hchartLim : chart eLim = p := by
    apply Prod.ext
    · ext x
      simp only [chart, LinearMap.coe_toContinuousLinearMap']
      exact hL x
    · change eLim 0 = p.2
      have hfun : (eLim : V → V) = eFun := rfl
      rw [hfun]
      simp [eFun, map_zero]
  have hzeroLim : eLim 0 = p.2 := by
    have h := congrArg Prod.snd hchartLim
    simpa [chart] using h
  let BLim : V →L[ℝ] V := (L.symm : V →ₗ[ℝ] V).toContinuousLinearMap
  have hRight : ∀ v, p.1 (BLim v) = v := by
    intro v
    have : p.1 (BLim v) = L (L.symm v) := by
      simp [BLim, LinearMap.coe_toContinuousLinearMap', hL]
    rw [this, LinearEquiv.apply_symm_apply]
  have hLeft : ∀ v, BLim (p.1 v) = v := by
    intro v
    simp [BLim, LinearMap.coe_toContinuousLinearMap']
    rw [← hL v]
    exact L.symm_apply_apply v
  let B : ℕ → V →L[ℝ] V := fun n => (chart (e n)⁻¹).1
  have hBnd : ∀ n, ‖B n‖ ≤ M := fun n => (hM _ (reversible_inv (heS n))).1
  have hAB : ∀ n v, B n ((u n).1 v) = v := by
    intro n v
    have hback : (chart (e n)⁻¹).1 ((chart (e n)).1 v) = v := by
      simp [chart, AffineEquiv.inv_def, AffineEquiv.linear_symm,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.symm_apply_apply]
    simpa [B, hchart n] using hback
  have hBt : Tendsto B atTop (𝓝 BLim) :=
    tendsto_clm_symm hAB hLeft hRight hA hBnd
  have hinto : eLim '' S ⊆ S := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxn : ∀ n, e n x ∈ S := by
      intro n
      have hx' : e n x ∈ (e n) '' S := mem_image_of_mem _ hx
      rwa [mem_reversible.mp (heS n)] at hx'
    have htendx : Tendsto (fun n => e n x) atTop (𝓝 (eLim x)) := by
      have hpt : ∀ n, e n x = (u n).1 x + (u n).2 := by
        intro n
        rw [apply_eq_chart, hchart n]
      simp_rw [hpt]
      have h1 : Tendsto (fun n => (u n).1 x) atTop (𝓝 (p.1 x)) :=
        (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous_left
          (e₂ := x)).tendsto p.1).comp hA
      have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto p).comp hlim
      have hxeq : eLim x = p.1 x + p.2 := by
        have hfun : (eLim : V → V) = eFun := rfl
        rw [hfun]
      rw [hxeq]
      exact h1.add h2
    exact hS.isClosed.mem_of_tendsto htendx (Eventually.of_forall hxn)
  have hfrom : S ⊆ eLim '' S := by
    intro x hx
    refine ⟨eLim.symm x, ?_, eLim.apply_symm_apply x⟩
    have hinvS : ∀ n, (e n)⁻¹ x ∈ S := by
      intro n
      have hx' : (e n).symm x ∈ (e n).symm '' S :=
        mem_image_of_mem _ hx
      have himg : (e n).symm '' S = S := by
        rw [← AffineEquiv.inv_def (e n)]
        exact mem_reversible.mp (reversible_inv (heS n))
      rw [himg] at hx'
      exact hx'
    have hsym : eLim.symm x = BLim (x - p.2) := by
      rw [symm_apply_sub, hzeroLim]
      have hlin : eLim.linear = L := rfl
      rw [hlin]
      simp [BLim, LinearMap.coe_toContinuousLinearMap']
    have harg : Tendsto (fun n => x - (u n).2) atTop (𝓝 (x - p.2)) :=
      tendsto_const_nhds.sub ((continuous_snd.tendsto p).comp hlim)
    have hBt' : Tendsto B atTop (𝓝 BLim) := hBt
    have happ : Tendsto (fun n => B n (x - (u n).2)) atTop (𝓝 (BLim (x - p.2))) :=
      tendsto_clm_apply hBt' harg hBnd
    have hpt : ∀ n, (e n)⁻¹ x = B n (x - (u n).2) := by
      intro n
      rw [symm_apply_chart]
      have h0 : (e n) 0 = (u n).2 := by
        have h := congrArg Prod.snd (hchart n)
        simp only [chart] at h
        exact h
      simp [B, h0]
    have htend : Tendsto (fun n => (e n)⁻¹ x) atTop (𝓝 (eLim.symm x)) := by
      simp_rw [hpt, hsym]
      exact happ
    exact hS.isClosed.mem_of_tendsto htend (Eventually.of_forall hinvS)
  have heLim : eLim ∈ reversible S := by
    rw [mem_reversible]
    exact Subset.antisymm hinto hfrom
  exact ⟨eLim, heLim, hchartLim⟩

/-- The embedded family is bounded, because each of the two coordinates is. -/
theorem reversible_chart_bounded {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) : IsBounded (chart '' reversible S) := by
  obtain ⟨M, -, h⟩ := reversible_bounded hS hInt
  have hsub : chart '' reversible S ⊆
      closedBall (0 : V →L[ℝ] V) M ×ˢ closedBall (0 : V) M := by
    intro z hz
    rcases hz with ⟨e, he, rfl⟩
    exact ⟨by simpa [mem_closedBall, dist_zero_right] using (h e he).1,
      by simpa [mem_closedBall, dist_zero_right] using (h e he).2⟩
  exact (isBounded_closedBall.prod isBounded_closedBall).subset hsub

/-- **The family is compact.** A closed bounded subset of a finite-dimensional
real normed space is compact, and the embedded family is both. -/
theorem reversible_compact {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) : IsCompact (chart '' reversible S) := by
  rw [isCompact_iff_isClosed_bounded]
  exact ⟨reversible_closed hS hInt, reversible_chart_bounded hS hInt⟩

/-- The topology on the symmetry group is the one pulled back from the linear
part and the image of the origin. -/
instance (S : Set V) : TopologicalSpace (Symmetry S) :=
  TopologicalSpace.induced (fun g => chart (g : V ≃ᵃ[ℝ] V)) inferInstance

theorem symmetry_chart_embedding (S : Set V) :
    IsEmbedding (fun g : Symmetry S => chart (g : V ≃ᵃ[ℝ] V)) where
  eq_induced := rfl
  injective := fun _ _ hgh => Subtype.ext (chart_injective hgh)

instance (S : Set V) : FrechetUrysohnSpace (Symmetry S) :=
  (symmetry_chart_embedding S).isInducing.frechetUrysohnSpace

/-- **Multiplication and inversion are continuous.** The product of two
straight-line maps is the composition of the linear parts and the matching
shift. Inversion undoes the linear part. Both operations are continuous in
the embedding, once the state set is closed, bounded, and has an interior, so
that one constant bounds every inverse. -/
theorem symmetry_topologicalGroup {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) : IsTopologicalGroup (Symmetry S) := by
  obtain ⟨M, -, hM⟩ := reversible_bounded hS hInt
  have hmul : ContinuousMul (Symmetry S) := by
    constructor
    rw [(symmetry_chart_embedding S).continuous_iff]
    have hφ : Continuous fun g : Symmetry S => chart (g : V ≃ᵃ[ℝ] V) :=
      (symmetry_chart_embedding S).continuous
    have hcomp :
        ((fun g : Symmetry S => chart (g : V ≃ᵃ[ℝ] V)) ∘
          fun p : Symmetry S × Symmetry S => p.1 * p.2) =
        fun p => chart ((p.1 * p.2 : Symmetry S) : V ≃ᵃ[ℝ] V) := rfl
    rw [hcomp]
    have hformula : (fun p : Symmetry S × Symmetry S =>
        chart ((p.1 * p.2 : Symmetry S) : V ≃ᵃ[ℝ] V)) =
        fun p => ((chart ↑p.1).1.comp (chart ↑p.2).1,
          (chart ↑p.1).1 (chart ↑p.2).2 + (chart ↑p.1).2) := by
      funext p
      rw [Subgroup.coe_mul, chart_mul]
    rw [hformula]
    refine Continuous.prodMk ?_ ?_
    · exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := V) (F := V)
        (G := V)).continuous.comp
        ((continuous_fst.comp (hφ.comp continuous_fst)).prodMk
          (continuous_fst.comp (hφ.comp continuous_snd)))
    · exact (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.comp
        ((continuous_fst.comp (hφ.comp continuous_fst)).prodMk
          (continuous_snd.comp (hφ.comp continuous_snd)))).add
        (continuous_snd.comp (hφ.comp continuous_fst)))
  have hinv : ContinuousInv (Symmetry S) := by
    constructor
    rw [(symmetry_chart_embedding S).continuous_iff]
    rw [continuous_iff_seqContinuous]
    intro u g hu
    have hφ0 :=
      (symmetry_chart_embedding S).isInducing.tendsto_nhds_iff.mp hu
    have hφ : Tendsto (fun n => chart (u n : V ≃ᵃ[ℝ] V)) atTop
        (𝓝 (chart (g : V ≃ᵃ[ℝ] V))) := by
      rw [Function.comp_def] at hφ0
      exact hφ0
    simp only [Function.comp_def] at ⊢
    let A : ℕ → V →L[ℝ] V := fun n => (chart ↑(u n)).1
    let B : ℕ → V →L[ℝ] V := fun n => (chart (↑(u n))⁻¹).1
    let ALim : V →L[ℝ] V := (chart ↑g).1
    let BLim : V →L[ℝ] V := (chart (↑g)⁻¹).1
    have hAB : ∀ n v, B n (A n v) = v := by
      intro n v
      simp [A, B, chart, AffineEquiv.inv_def, AffineEquiv.linear_symm,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.symm_apply_apply]
    have hLeft : ∀ v, BLim (ALim v) = v := by
      intro v
      simp [ALim, BLim, AffineEquiv.inv_def, AffineEquiv.linear_symm,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.symm_apply_apply]
    have hRight : ∀ v, ALim (BLim v) = v := by
      intro v
      simp [ALim, BLim, AffineEquiv.inv_def, AffineEquiv.linear_symm,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.apply_symm_apply]
    have hBnd : ∀ n, ‖B n‖ ≤ M := by
      intro n
      exact (hM _ (reversible_inv (u n).property)).1
    have hA : Tendsto A atTop (𝓝 ALim) := (continuous_fst.tendsto _).comp hφ
    have hB : Tendsto B atTop (𝓝 BLim) :=
      tendsto_clm_symm hAB hLeft hRight hA hBnd
    have hb :=
      (continuous_snd.tendsto (chart (g : V ≃ᵃ[ℝ] V))).comp hφ
    simp only [Function.comp_def] at hb
    have happ : Tendsto (fun n => B n ((chart ↑(u n)).2)) atTop
        (𝓝 (BLim (chart ↑g).2)) :=
      tendsto_clm_apply hB hb hBnd
    have hneg : Tendsto (fun n => - B n ((chart ↑(u n)).2)) atTop
        (𝓝 (- BLim (chart ↑g).2)) :=
      happ.neg
    have hpair : Tendsto (fun n => (B n, - B n ((chart ↑(u n)).2))) atTop
        (𝓝 (BLim, - BLim (chart ↑g).2)) := by
      simpa [nhds_prod_eq] using hB.prodMk hneg
    have hseqChart : ∀ n, chart ((u n : V ≃ᵃ[ℝ] V)⁻¹) =
        (B n, - B n ((chart (u n : V ≃ᵃ[ℝ] V)).2)) := by
      intro n
      apply Prod.ext
      · rfl
      · simpa [B, chart] using chart_inv_snd (u n : V ≃ᵃ[ℝ] V)
    have hlimChart : chart ((g : V ≃ᵃ[ℝ] V)⁻¹) =
        (BLim, - BLim ((chart (g : V ≃ᵃ[ℝ] V)).2)) := by
      apply Prod.ext
      · rfl
      · simpa [BLim, chart] using chart_inv_snd (g : V ≃ᵃ[ℝ] V)
    have hstep : (fun n => chart ((u n)⁻¹ : V ≃ᵃ[ℝ] V)) =
        fun n => (B n, - B n ((chart (u n : V ≃ᵃ[ℝ] V)).2)) := by
      funext n
      exact hseqChart n
    have hlim : chart (g⁻¹ : V ≃ᵃ[ℝ] V) =
        (BLim, - BLim ((chart (g : V ≃ᵃ[ℝ] V)).2)) :=
      hlimChart
    simp_rw [Subgroup.coe_inv]
    rw [hstep, hlim]
    exact hpair
  exact { continuous_mul := hmul.continuous_mul, continuous_inv := hinv.continuous_inv }

/-- **The reversible changes form a compact group.** The embedding into the
linear part and the image of the origin is a closed embedding onto a closed
bounded set, hence a compact set. -/
theorem symmetry_compactSpace {S : Set V} (hS : IsCompact S)
    (hInt : (interior S).Nonempty) : CompactSpace (Symmetry S) := by
  rw [← isCompact_univ_iff]
  rw [(symmetry_chart_embedding S).isCompact_iff]
  have him : (fun g : Symmetry S => chart (g : V ≃ᵃ[ℝ] V)) '' univ =
      chart '' reversible S := by
    ext z
    constructor
    · rintro ⟨g, -, rfl⟩
      exact ⟨↑g, g.property, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, trivial, rfl⟩
  rw [him]
  exact reversible_compact hS hInt

/-! ## The same results from finite state geometry as stated -/

/-- **finite state geometry gives a compact family.** The family of reversible changes is compact for every
state set with the shape finite state geometry asks for. -/
theorem reversible_compact_of_finiteShape {S : Set V} (finiteShape : FiniteShape S) :
    IsCompact (chart '' reversible S) :=
  reversible_compact finiteShape.1 finiteShape.2

/-- **finite state geometry gives a topological group.** -/
theorem symmetry_topologicalGroup_of_finiteShape {S : Set V} (finiteShape : FiniteShape S) :
    IsTopologicalGroup (Symmetry S) :=
  symmetry_topologicalGroup finiteShape.1 finiteShape.2

/-- **finite state geometry gives a compact group.** The reversible changes of a state set with the shape finite state geometry
asks for form a compact topological group. -/
theorem symmetry_compactSpace_of_finiteShape {S : Set V} (finiteShape : FiniteShape S) :
    CompactSpace (Symmetry S) :=
  symmetry_compactSpace finiteShape.1 finiteShape.2

/-- **finite state geometry can hold.** In finitely many dimensions the closed unit ball has the shape finite state geometry asks
for. -/
theorem finiteShape_closedBall : FiniteShape (closedBall (0 : V) 1) := by
  refine ⟨isCompact_closedBall _ _, 0, ?_⟩
  rw [interior_closedBall _ one_ne_zero]
  exact mem_ball_self one_pos

end

end Theory.Symmetries
