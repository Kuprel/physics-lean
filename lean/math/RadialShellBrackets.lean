import math.RadialShellComparison
import math.RadialShellParticle

/-!
# Best single-mass comparisons from radial data

Monotonicity of local mass brackets all future readings between the
shell of the local mass now and the shell of the limiting rate.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

open WilsonInvariant
variable {A : Data}

theorem particle_rate (h : 0 ≤ m) : (particle m h).rate = m :=
  tendsto_nhds_unique (particle m h).rate_limit (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t p using (particle_mass p h).symm))

theorem lower_mass (q : 0 ≤ m) (r : m ≤ A.rate) (p : 0 < t) :
    (particle m q).localMass t ≤ A.localMass t := by
  rw [particle_mass p q]
  exact r.trans (A.rate_le p)

theorem upper_mass (q : 0 ≤ m) (r : A.localMass s ≤ m) (p : 0 < s) (a : s ≤ t) :
    A.localMass t ≤ (particle m q).localMass t := by
  rw [particle_mass (p.trans_le a) q]
  exact (A.mass_anti p (p.trans_le a) a).trans r

theorem slope_bounds (d : Tendsto A.Y atTop (𝓝 0)) (p : 0 < t) :
    force A.rate t / kernel 2 t A.rate ≤ A.X t/A.Y t ∧
      A.X t/A.Y t ≤ force (A.localMass t) t/kernel 2 t (A.localMass t) :=
  ⟨compare_slopes (B:=particle A.rate A.rate_nonneg) p d
    (fun _ z => lower_mass A.rate_nonneg le_rfl (p.trans_le z)),
   compare_slopes (A:=particle (A.localMass t) (A.mass_nonneg _)) p
    (kernel_limit 2 (A.mass_nonneg _)) (fun _ z => upper_mass (A.mass_nonneg _) le_rfl p z)⟩

theorem upper_reading (d : Tendsto A.Y atTop (𝓝 0)) (q : 0 ≤ m) (r : m ≤ A.rate)
    (p : 0 < s) (b : s ≤ t) :
    A.Y t/kernel 2 t m ≤ A.Y s/kernel 2 s m :=
  compare_values (B:=particle m q) p d (fun _ z => lower_mass q r (p.trans_le z))
    (mem_Ici.mpr le_rfl) b b

theorem lower_reading (q : 0 ≤ m) (r : A.localMass s ≤ m) (p : 0 < s) (b : s ≤ t) :
    kernel 2 t m/A.Y t ≤ kernel 2 s m/A.Y s :=
  compare_values (A:=particle m q) p (kernel_limit 2 q) (fun _ z => upper_mass q r p z)
    (mem_Ici.mpr le_rfl) b b

theorem ratio_bounds (d : Tendsto A.Y atTop (𝓝 0)) (p : 0 < s) (b : s ≤ t) :
    kernel 2 t (A.localMass s)/kernel 2 s (A.localMass s) ≤ A.Y t/A.Y s ∧
      A.Y t/A.Y s ≤ kernel 2 t A.rate/kernel 2 s A.rate := by
  have h := p.trans_le b
  have q := A.mass_nonneg s
  have v := A.rate_nonneg
  have l := lower_reading (A:=A) q le_rfl p b
  have u := upper_reading d v le_rfl p b
  rw [div_le_div_iff₀ (A.pos _ h) (A.pos _ p)] at l
  rw [div_le_div_iff₀ (kernel_pos _ h v) (kernel_pos _ p v)] at u
  rw [div_le_div_iff₀ (kernel_pos _ p q) (A.pos _ p),
    div_le_div_iff₀ (A.pos _ p) (kernel_pos _ p v)]
  exact ⟨l.trans_eq (mul_comm _ _),u.trans_eq (mul_comm _ _)⟩

end
end Theory.RadialShell
