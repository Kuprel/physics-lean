import math.VacuumDictionary

/-!
# When asymptotic data determine the exact dictionary

Suppose two scalar responses interpolate analytically in the inverse
index, including at zero. Their difference cannot be smaller than
every power along the inverse integers unless it vanishes identically
on the connected interpolation domain. Analyticity at zero is essential.
-/
namespace Theory.CyclicDictionary
noncomputable section
open Filter Set Topology

def AllOrders (f g : ℕ → ℂ) :=
  ∀ k : ℕ, Tendsto (fun n : ℕ => ((n : ℝ)^k) • (f n - g n)) atTop (𝓝 0)

theorem analytic_match {D : Set ℝ} (s : IsPreconnected D) (h0 : 0 ∈ D)
    {f g : ℝ → ℂ} (a : AnalyticOnNhd ℝ f D) (b : AnalyticOnNhd ℝ g D)
    (e : AllOrders (fun n => f (n : ℝ)⁻¹) (fun n => g (n : ℝ)⁻¹)) : EqOn f g D := by
  apply a.eqOn_of_preconnected_of_eventuallyEq b s h0
  have c := (a.sub b) 0 h0
  suffices h : ∀ᶠ z in 𝓝 (0 : ℝ), (f - g) z = 0 from
    h.mono fun z hz => sub_eq_zero.mp hz
  by_contra ne
  obtain ⟨k,q,aq,nq,eq⟩ := c.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply nq
  apply tendsto_nhds_unique (aq.continuousAt.tendsto.comp t)
  apply (e k).congr'
  filter_upwards [t.eventually eq,eventually_gt_atTop 0] with n hn pn
  change (n : ℝ)^k • (f - g) (n : ℝ)⁻¹ = q (n : ℝ)⁻¹
  have pos : (n : ℝ) ≠ 0 := by positivity
  rw [hn,sub_zero,smul_smul,← mul_pow,mul_inv_cancel₀ pos,one_pow,one_smul]

variable {H K : ℕ → Type*} {Obs Src R : Type*}
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (H n)] [∀ n, CompleteSpace (K n)]
  {Ω : ∀ n, H n} {ω : ∀ n, K n}
  {U : ∀ n, ℝ → H n → H n} {V : ∀ n, ℝ → K n → K n}
  {A : ∀ n, Obs → H n → H n} {B : ∀ n, Obs → K n → K n} {adj : Obs → Obs}
  {l : Filter R} [l.NeBot] {p : ℕ → Src → R → List (ℂ × List (ℝ ⊕ Obs))}
  {Z W : ℕ → Src → ℂ}

def Interpolates (D : Set ℝ) (r : ℕ → ℂ) (f : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ f D ∧ ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ ∈ D ∧ r n = f (n : ℝ)⁻¹

theorem exact_of_interpolation {D : Set ℝ} (s : IsPreconnected D) (h0 : 0 ∈ D)
    {r t : ℕ → ℂ} {f g : ℝ → ℂ} (a : Interpolates D r f) (b : Interpolates D t g)
    (m : AllOrders r t) {N : ℕ} (hn : 0 < N) : r N = t N := by
  rw [(a.2 N hn).2,(b.2 N hn).2]
  refine analytic_match s h0 a.1 b.1 ?_ (a.2 N hn).1
  intro k
  apply (m k).congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  rw [(a.2 n h).2,(b.2 n h).2]

/-- Only the scalar data have to interpolate, with a separate domain
for each word. State-space dimensions can vary with the index. -/
theorem analytic_duality (h : ∀ n, Regular (Ω n) (U n) (A n) adj)
    (k : ∀ n, Regular (ω n) (V n) (B n) adj)
    (z : ∀ n, Generates l (p n) (Ω n) (U n) (A n) (Z n))
    (w : ∀ n, Generates l (p n) (ω n) (V n) (B n) (W n))
    (tests : ∀ q : List (ℚ ⊕ Obs),
      let f := fun n => response (act (U n) (A n)) (Ω n) (q.map rational)
      let g := fun n => response (act (V n) (B n)) (ω n) (q.map rational)
      AllOrders f g ∧ ∃ (D : Set ℝ) (F G : ℝ → ℂ),
        IsPreconnected D ∧ 0 ∈ D ∧ Interpolates D f F ∧ Interpolates D g G)
    (N : ℕ) (hn : 0 < N) :
    Duality (Ω N) (ω N) (U N) (V N) (A N) (B N) (Z N) (W N) := by
  apply (duality_iff (h N) (k N) (z N) (w N)).mpr
  intro q
  obtain ⟨m,D,F,G,s,h0,a,b⟩ := tests q
  exact exact_of_interpolation s h0 a b m hn

end
end Theory.CyclicDictionary
