import CheckWilson

/-!
# Sampling a fixed physical configuration

All coordinates are rounded at the actual mesh. The periodic choice of
representative eventually agrees with this rounding in every fixed open
period box. A period large enough for a fixed finite configuration always exists.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The real coordinate of a nearest mesh point before periodic reduction. -/
def snapped (C : WilsonFamily g) (N : ℕ) (x : ℝ) :=
  C.mesh N * (round (((C.denominator N).val : ℝ) * x) : ℝ)

theorem mesh_limit (C : WilsonFamily g) : Tendsto C.mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

theorem snapped_error (C : WilsonFamily g) (N : ℕ) (x : ℝ) :
    dist (snapped C N x) x ≤ C.mesh N / 2 := by
  let d := ((C.denominator N).val : ℝ)
  have l : 0 < d := by unfold d; exact_mod_cast (C.denominator N).pos
  rw [dist_comm,Real.dist_eq]
  change |x - d⁻¹ * (round (d*x) : ℝ)| ≤ d⁻¹ / 2
  rw [show x - d⁻¹ * (round (d*x) : ℝ) = d⁻¹ * (d*x - (round (d*x) : ℝ)) by
    rw [mul_sub,inv_mul_cancel_left₀ l.ne'],abs_mul,abs_of_pos (inv_pos.mpr l)]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (abs_sub_round (d*x)) (inv_pos.mpr l).le

theorem snapped_limit (C : WilsonFamily g) (x : ℝ) :
    Tendsto (fun N => snapped C N x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have a : Tendsto (fun N => C.mesh N / 2) atTop (𝓝 0) := by
    simpa using (mesh_limit C).div_const (2:ℝ)
  filter_upwards [a.eventually (gt_mem_nhds ep)] with N h
  exact (snapped_error C N x).trans_lt h

/-- Each of the four coordinates is rounded and then taken modulo
the number of lattice sites in that direction. -/
def nearestSite (C : WilsonFamily g) (N p : ℕ) (x : Spacetime) :
    Site (C.period p * C.denominator N) :=
  fun i => (round (((C.denominator N).val : ℝ) * x i) : ℤ)

theorem nearest_coordinate (C : WilsonFamily g) (p : ℕ) (x : Spacetime) (i : Axis)
    (h : x i ∈ Ioo (-((C.period p).val / (2:ℝ))) ((C.period p).val / (2:ℝ))) :
    Tendsto (fun N => C.place N p (nearestSite C N p x) i) atTop (𝓝 (x i)) := by
  apply (snapped_limit C (x i)).congr'
  filter_upwards [(snapped_limit C (x i)).eventually (isOpen_Ioo.mem_nhds h)] with N hn
  let d := (C.denominator N).val
  let m := (C.period p).val
  let k : ℤ := round ((d : ℝ)*x i)
  have dp : (0:ℝ) < d := by exact_mod_cast (C.denominator N).pos
  change -(m/2 : ℝ) < (d : ℝ)⁻¹ * k ∧ (d : ℝ)⁻¹ * k < (m/2 : ℝ) at hn
  have l := (lt_inv_mul_iff₀ dp).mp hn.1
  have u := (inv_mul_lt_iff₀ dp).mp hn.2
  have e : ZMod.valMinAbs (nearestSite C N p x i) = k := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_⟩
    rw [PNat.mul_coe]
    change (k * 2 : ℤ) ∈ Ioc (-(↑(m*d) : ℤ)) (↑(m*d) : ℤ)
    constructor
    · exact_mod_cast (show -((m:ℝ)*d) < (k:ℝ)*2 by linarith)
    · exact_mod_cast (show (k:ℝ)*2 ≤ (m:ℝ)*d by linarith)
  change _ = C.mesh N * (ZMod.valMinAbs (nearestSite C N p x i) : ℝ)
  rw [e]
  rfl

def orderNodes (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (x : Points n) :
    Fin n → Site (C.period p * C.denominator N) := fun i => nearestSite C N p (x i)

def positions (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (x : Points n) : Points n :=
  WithLp.toLp 2 (fun i : Fin n => C.place N p (orderNodes C N p x i))

def interiorPeriod (C : WilsonFamily g) (p : ℕ) {n : ℕ} (x : Points n) : Prop :=
  ∀ i a, x i a ∈ Ioo (-((C.period p).val / (2:ℝ))) ((C.period p).val / (2:ℝ))

theorem positions_limit (C : WilsonFamily g) (p : ℕ) {n : ℕ} (x : Points n)
    (h : interiorPeriod C p x) :
    Tendsto (fun N => positions C N p x) atTop (𝓝 x) := by
  have a (i : Fin n) :
      Tendsto (fun N => (C.place N p (nearestSite C N p (x i))).ofLp)
        atTop (𝓝 (x i).ofLp) :=
    tendsto_pi_nhds.mpr fun j => nearest_coordinate C p (x i) j (h i j)
  have b : Tendsto (fun N => (positions C N p x).ofLp) atTop (𝓝 x.ofLp) :=
    tendsto_pi_nhds.mpr fun i =>
      ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto (x i).ofLp).comp (a i)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).tendsto x.ofLp).comp b

theorem eventually_interior (C : WilsonFamily g) {n : ℕ} (x : Points n) :
    ∀ᶠ p in atTop, interiorPeriod C p x := by
  have b : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  unfold interiorPeriod
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [b.eventually (eventually_gt_atTop (2*|x i j|))] with p hp
  constructor <;> linarith [neg_le_abs (x i j),le_abs_self (x i j)]

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.nearest_coordinate
#print axioms WilsonPublicCheck.positions_limit
#print axioms WilsonPublicCheck.eventually_interior
