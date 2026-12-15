import FromAxioms.HigherSpin
import FromAxioms.Gauge
import FromAxioms.Forces

/-!
# Charge closure from consecutive soft limits

Scatter one matter line off a neutral target. Resolve carrier b of energy u,
then send the energy of a second carrier a to zero at fixed u. The three
possible charged legs are the outgoing line, the incoming line, and b.
We allow arbitrary transitions in both the matter and the carrier spaces.
The last charge acts on the outgoing carrier index with entries −f a b c.

The dynamical inputs are single-pole factorization in this order, frame
independence of the amplitude and a common nonzero single-emission kinematic
coefficient. No coincident soft limit or independence of the matrices
is required to obtain closure.
-/
namespace FromAxioms.DoubleSoft

open HigherSpin Filter Topology
noncomputable section

variable {N K : Type*} [Fintype N] [Fintype K]

abbrev Mat (K : Type*) := Matrix K K ℂ
abbrev Momentum := Fin 4 → ℂ

def legs (T : N → Mat K) (f : N → N → N → ℂ) (M : N → Mat K)
    (a b : N) (i j : K) : Fin 3 → ℂ :=
  ![(T a * M b) i j, -(M b * T a) i j, -((∑ c, f a b c • M c) i j)]

/-- At fixed first energy the second pole is a sum of three radiation
patterns. D is the full two-emission amplitude in the shifted frame. -/
def SecondPole (T : N → Mat K) (f : N → N → N → ℂ) (M : N → Mat K)
    (p : Fin 3 → Momentum) (u : ℝ) (D : N → N → ℝ → ℝ → ℝ → Mat K) : Prop :=
  (∀ k, mink (p k) qUp ≠ 0) ∧
  ∀ a b i j, (∀ r s, Tendsto (fun t : ℝ => (t : ℂ) * u * D a b r s t i j) (𝓝[>] 0)
    (𝓝 (soft 1 (legs T f M a b i j)
      (fun k => Gauge.act (Gauge.shiftFrame r s) (p k)) qUp pol))) ∧
    ∀ r s, ∀ᶠ t in 𝓝[>] (0 : ℝ), D a b r s t i j = D a b 0 0 t i j

theorem resolved {T : N → Mat K} {f : N → N → N → ℂ} {M : N → Mat K}
    {p : Fin 3 → Momentum} {u : ℝ} {D : N → N → ℝ → ℝ → ℝ → Mat K}
    (h : SecondPole T f M p u D) (a b : N) :
    T a * M b - M b * T a = ∑ c, f a b c • M c := by
  classical
  ext i j
  obtain ⟨lim, frames⟩ := h.2 a b i j
  have hi : Invariant 1 (legs T f M a b i j) p qUp pol := by
    apply (Gauge.soft_frame_invariance_at_iff _ _ _).mp
    intro r s
    have he := tendsto_nhds_unique_of_eventuallyEq (lim r s) (lim 0 0)
      (show (fun t : ℝ => (t : ℂ) * u * D a b r s t i j) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => (t : ℂ) * u * D a b 0 0 t i j) from by
          filter_upwards [frames r s] with t ht; rw [ht])
    simpa only [Gauge.shiftFrame_zero, Gauge.act_one] using he
  have hc := (spin_one_charge_conservation _ _ _ _ h.1).mp hi
  simp only [legs, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
  rw [Matrix.sub_apply]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hc)

/-- Now send u to zero. M u is u times the first emission amplitude.
The scalar k includes the hard scattering amplitude. -/
theorem closure (T : N → Mat K) (f : N → N → N → ℂ)
    (M : ℝ → N → Mat K) (p : ℝ → Fin 3 → Momentum)
    (D : ℝ → N → N → ℝ → ℝ → ℝ → Mat K)
    (k : ℂ) (hk : k ≠ 0)
    (first : ∀ b, Tendsto (fun u => M u b) (𝓝[>] (0 : ℝ)) (𝓝 (k • T b)))
    (second : ∀ᶠ u in 𝓝[>] (0 : ℝ), SecondPole T f (M u) (p u) u (D u))
    (a b : N) : T a * T b - T b * T a = ∑ c, f a b c • T c := by
  have left := (tendsto_const_nhds (x := T a) |>.mul (first b)).sub
    ((first b).mul (tendsto_const_nhds (x := T a)))
  have right : Tendsto (fun u => ∑ c, f a b c • M u c) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ c, f a b c • k • T c)) :=
    tendsto_finsetSum _ fun c _ => tendsto_const_nhds.smul (first c)
  have he := tendsto_nhds_unique_of_eventuallyEq left right
    (second.mono fun u hu => resolved hu a b)
  apply smul_right_injective (Mat K) hk
  dsimp only
  rw [smul_sub, Finset.smul_sum]
  rw [mul_smul_comm, smul_mul_assoc] at he
  exact he.trans (Finset.sum_congr rfl fun c _ => smul_comm _ _ _)

/-- For independent carrier matrices this supplies the missing input to
the antisymmetry and Jacobi theorem. -/
theorem lie_algebra (T : N → Mat K) (f : N → N → N → ℂ)
    (M : ℝ → N → Mat K) (p : ℝ → Fin 3 → Momentum)
    (D : ℝ → N → N → ℝ → ℝ → ℝ → Mat K)
    (k : ℂ) (hk : k ≠ 0)
    (first : ∀ b, Tendsto (fun u => M u b) (𝓝[>] (0 : ℝ)) (𝓝 (k • T b)))
    (second : ∀ᶠ u in 𝓝[>] (0 : ℝ), SecondPole T f (M u) (p u) u (D u))
    (hli : LinearIndependent ℂ T) :
    (∀ a b c, f a b c = -f b a c) ∧
    ∀ a b c e, ∑ d, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
  classical
  exact Forces.charges_form_lie_algebra T f hli (closure T f M p D k hk first second)

end
end FromAxioms.DoubleSoft
