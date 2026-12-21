import checks.CheckGapSampling
import checks.CheckMassTransfer

/-!
# Decay transferred from massive adjoint probes

For the selected vacuum it suffices to identify differences of readings
for arbitrarily narrow probes at arbitrarily late integer separations.
No bound uniform in the probe width and no phase average are required.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Real ChargeDecay MassLaplace Stress
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem delay_interval (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a C δ : ℝ} (d : 0 < δ)
    (h : ∀ᶠ t in atTop,
      |SmearedTail.average ν M.energyPair t - a| ≤ C * exp (-δ*t)) :
    a = M.plateau ∧ Disjoint M.spectrum (Ioo 0 (δ/2)) := by
  obtain ⟨e,q⟩ := M.rate_of_smearing ν d h
  exact ⟨e,(Motion.gap_iff M).mpr (by linarith only [q,energy_threshold M])⟩

def step (f : ℝ → ℝ) (n : ℕ) := f (n+1:ℝ) - f (↑(n+1:ℕ)+1:ℝ)

def difference (f : ℝ → ℂ) (n : ℕ) := step (fun t => (f t).re) n

theorem limit_step {F : ℕ → ℝ → ℂ} {δ C t₀ x : ℝ} {n : ℕ}
    (d : 0 < δ) (u : t₀ ≤ (n+1:ℝ))
    (a : ∀ᶠ j in atTop, decays (F j) δ C t₀)
    (b : Tendsto (fun j => difference (F j) n) atTop (𝓝 x)) :
    exp (δ*(n+1:ℝ)) * x ≤ 2*C := by
  refine le_of_tendsto (b.const_mul _) ?_
  filter_upwards [a] with j h
  have v : (n+1:ℝ) ≤ (↑(n+1:ℕ)+1:ℝ) := by rw [Nat.cast_succ]; linarith
  have k (t : ℝ) (e : (n+1:ℝ) ≤ t) : |(F j t).re| ≤ C * exp (-δ*(n+1:ℝ)) := by
    have c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h _ u))
      (exp_pos (-δ*(n+1:ℝ)))
    exact (Complex.abs_re_le_norm _).trans ((h t (u.trans e)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr d.le))) c))
  rw [mul_comm,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,← neg_mul,difference,step]
  linarith only [(abs_le.mp (k _ le_rfl)).2,(abs_le.mp (k _ v)).1]

variable {Pure B Test Pair : ℕ → Type*}
  {mass : ∀ N, B N → ℝ}
  {pureRead : ∀ N, Pure N → Test N → ℂ} {heavyRead : ∀ N, B N → Test N → ℂ}
  {corr : ∀ N, B N → Pair N → ℝ → ℂ}

/-- The link is only used at separated probes and may ignore a
disconnected term that depends on the probe and the matter mass. -/
def selectedLink (N : ℕ) (model : Pure N → MatchedModel G)
    (pureRead : ∀ N, Pure N → Test N → ℂ) (heavyRead : ∀ N, B N → Test N → ℂ)
    (corr : ∀ N, B N → Pair N → ℝ → ℂ) :=
  ∀ p b, Tendsto (mass N ∘ b) atTop atTop →
    (∀ w, Tendsto (fun j : ℕ => heavyRead N (b j) w) atTop (𝓝 (pureRead N p w))) →
    ∃ P : Phases (model p).hierarchy, ∃ᶠ i in atTop, ∃ w : Pair N, ∃ᶠ n in atTop,
      Tendsto (fun j => difference (corr N (b j) w) n) atTop
        (𝓝 (step (sample (energy P) P i) n))

theorem heavy_interval
    (h : UnsolvedTargets.massiveAdjointDecoupling mass pureRead heavyRead corr)
    (N : ℕ) (u : 2 ≤ N) (model : Pure N → MatchedModel G)
    (s : selectedLink (mass := mass) N model pureRead heavyRead corr) :
    ∃ p : Pure N, ∃ b : ℕ → B N, Tendsto (mass N ∘ b) atTop atTop ∧
      (∀ w, Tendsto (fun j => heavyRead N (b j) w) atTop (𝓝 (pureRead N p w))) ∧
      ∃ δ : ℝ, 0 < δ ∧ Disjoint (model p).spectrum (Ioo 0 (δ/2)) ∧
        ∀ w, ∃ C t₀, 0 < C ∧ 0 < t₀ ∧
          ∀ᶠ j in atTop, decays (corr N (b j) w) δ C t₀ := by
  obtain ⟨p,b,q,l,δ,d,h'⟩ := h N u
  obtain ⟨P,v⟩ := s p b q l
  refine ⟨p,b,q,l,δ,d,sample_gap (model p).properties.1 P ?_,h'⟩
  apply v.mono
  rintro i ⟨w,a⟩
  obtain ⟨C,t₀,_,_,k⟩ := h' w
  refine ⟨2*C,?_⟩
  have e : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply (a.and_eventually (e.eventually (eventually_ge_atTop t₀))).mono
  rintro n ⟨g,z⟩
  exact limit_step d z (F:=fun j => corr N (b j) w) k g

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.delay_interval
#print axioms WilsonPublicCheck.Charge.step
#print axioms WilsonPublicCheck.Charge.difference
#print axioms WilsonPublicCheck.Charge.limit_step
#print axioms WilsonPublicCheck.Charge.selectedLink
#print axioms WilsonPublicCheck.Charge.heavy_interval
