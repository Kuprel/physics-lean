import math.PacketLines
import math.CommonTest

/-!
# A test shape exciting every retained charge

Each uncut transition matrix element is nonzero at every interior
point. A smooth mixture can pair nontrivially with countably many
such functions on any open patch at once.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open BosonLevels SpatialSource MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

abbrev Location := ℝ × Address

def channel (j : ℕ) := SpatialSource.line time probe ground (basis (oneIndex j))

theorem device_line (m : Depth) (x : Occupation) (p : Location) :
    SpatialSource.line time (device m) ground (basis x) p =
      conj (QuantumField.phase (-p.1 * total x)) * device m p.2 ground x := by
  have e : time.U p.1 (basis x) = QuantumField.phase (-p.1 * total x) • basis x :=
    on_basis total x p.1
  rw [SpatialSource.line,e,inner_smul_left,read_basis]

theorem line_at (m : Depth) (j : ℕ) (p : Location) :
    SpatialSource.line time (device m) ground (basis (oneIndex j)) p =
      if (j:Depth) < m then channel j p else 0 := by
  have h : (j:Depth) < ⊤ := WithTop.coe_lt_top j
  change _ = if _ then SpatialSource.line time (device ⊤) ground (basis (oneIndex j)) p else _
  rw [device_line,device_line,device_at,device_at,ite_eq_left h,mul_ite,mul_zero]

theorem position_ne (q : Address) : position q ≠ 0 := by
  rw [position_explicit]
  have h := (slice_range q.1).1
  have i := (slice_range q.2.1).1
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 i).ne') (Complex.exp_ne_zero _))

theorem channel_ne (j : ℕ) (p : Location) : channel j p ≠ 0 := by
  have h : (j:Depth) < ⊤ := WithTop.coe_lt_top j
  change SpatialSource.line time (device ⊤) ground (basis (oneIndex j)) p ≠ 0
  rw [device_line,device_at,ite_eq_left h,component]
  exact mul_ne_zero ((map_ne_zero _).mpr (QuantumField.phase_ne_zero _))
     (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by unfold scale; positivity))
      (pow_ne_zero _ (position_ne _)))

def Broad (g : Location → ℝ) := ∀ j, (∫ p, g p • channel j p) ≠ 0

theorem all_charges {S : Set Location} (hs : IsOpen S) (hne : S.Nonempty) :
    ∃ g : Location → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ S ∧ Broad g := by
  obtain ⟨p,hp⟩ := hne
  have ha (j : ℕ) : Continuous (channel j) :=
    line_cont time probe_cont ground (basis (oneIndex j))
  have hb (j : ℕ) : ¬ channel j =ᶠ[𝓝 p] (fun _ => 0) :=
    fun e => channel_ne j p e.self_of_nhds
  obtain ⟨g,hg,hk,hsub,h⟩ := SmoothMixture.common_test ha
    (fun _ => continuous_const) hb (hs.mem_nhds hp)
  exact ⟨g,hg,hk,hsub,fun j => by simpa using h j⟩

end
end Theory.KaluzaKlein
