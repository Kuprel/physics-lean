import math.WilsonAreaLaw
import math.WilsonVacuum
import math.SpecialHaar

/-!
# Confinement and a mass gap for SU(n) lattice Yang–Mills theory at strong coupling

The area law passes from tori to the infinite-volume state on ℤ⁴, where it holds
for rectangles of every size. For SU(n) with n ≥ 2 in its defining representation
the centre contains exp(2πi/n), so both the area law and the gap of the transfer
operator hold for 0 ≤ β ≤ 1/1152 with no further assumption.

These are statements about the lattice theory at fixed spacing. They are not the
continuum theory, which needs β → ∞.
-/

set_option autoImplicit false

namespace Theory.WilsonStrongCoupling
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Loops on ℤ⁴ -/

section
variable {G : Type} [Group G]

/-- The product of n successive links in direction a, starting at y. -/
def path (a : Axis) (y : Axis → ℤ) : ℕ → (Cell → G) → G
  | 0, _ => 1
  | n+1, x => path a y n x * x (y + n • unit a,a)

/-- The holonomy around a rectangle with T links in direction a and r links in direction j. -/
def loop (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Cell → G) : G :=
  path a y T x * path j (y + T • unit a) r x * (path a (y + r • unit j) T x)⁻¹ * (path j y r x)⁻¹

theorem wrap_steps (L : ℕ) (y : Axis → ℤ) (a : Axis) (n : ℕ) :
    wrapSite L (y + n • unit a) = wrapSite L y + n • side L a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,succ_nsmul,← add_assoc,wrap_add,ih,add_assoc]

theorem path_unroll (L : ℕ) (a : Axis) (y : Axis → ℤ) (n : ℕ) (x : Link L → G) :
    path a y n (unroll L x) = WilsonAreaLaw.path a (wrapSite L y) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,WilsonAreaLaw.path,ih,← wrap_steps]
    rfl

theorem loop_unroll (L : ℕ) (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Link L → G) :
    loop a j y r T (unroll L x) = WilsonAreaLaw.loop a j (wrapSite L y) r T x := by
  simp only [loop,WilsonAreaLaw.loop,path_unroll,wrap_steps]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem path_cont (a : Axis) (y : Axis → ℤ) (n : ℕ) : Continuous (path (G := G) a y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

theorem loop_cont (a j : Axis) (y : Axis → ℤ) (r T : ℕ) :
    Continuous (loop (G := G) a j y r T) :=
  (((path_cont _ _ _).mul (path_cont _ _ _)).mul (path_cont _ _ _).inv).mul (path_cont _ _ _).inv

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}

/-- **Area law in infinite volume.** It holds for every rectangle in every coordinate plane. -/
theorem area_law (hb : 0 ≤ β) (hs : β ≤ 1/1152) {z : G} (hz : ∀ g, z*g = g*z)
    (hu : IsUnit (1 - R.ρ z)) {a j : Axis} (h : j ≠ a) (y : Axis → ℤ) (r T : ℕ) :
    |∫ x, R.trace (loop a j y r T x) ∂state R ν β| ≤
      8 * (Fintype.card N : ℝ)^3 * (32 * (Fintype.card N : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  have t := state_tendsto R ν hb hs ⟨fun x => R.trace (loop a j y r T x),
    R.cont_trace.comp (loop_cont a j y r T)⟩
  refine le_of_tendsto t.abs ?_
  filter_upwards [eventually_ge_atTop (2*r + T)] with n hn
  simp only [ContinuousMap.coe_mk,loop_unroll]
  exact WilsonAreaLaw.area_law R ν hb hs hz hu h _ r T (by omega) (by omega)

end

/-! ## SU(n) -/

section
open Theory.SpecialColour Matrix

/-- The defining representation of SU(n). -/
def defining (n : ℕ) : Colour (SU n) (Fin n) where
  ρ := standard n
  cont := continuous_subtype_val
  unitary _ := rfl

/-- The central element exp(2πi/n). -/
def centre (n : ℕ) [NeZero n] : SU n :=
  ⟨Complex.exp (2*Real.pi*Complex.I/n) • 1,by
    have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    have s : ‖Complex.exp (2*Real.pi*Complex.I/n)‖ = 1 := u.norm'_eq_one (NeZero.ne n)
    refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
    · rw [star_smul,star_one,smul_mul_smul_comm,one_mul,Complex.star_def,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,s]
      simp
    rw [det_smul,det_one,mul_one,Fintype.card_fin,u.pow_eq_one]⟩

variable {n : ℕ} [NeZero n]

theorem centre_comm (g : SU n) : centre n * g = g * centre n :=
  Subtype.ext (by simp [centre])

theorem centre_unit (h : 2 ≤ n) : IsUnit (1 - (defining n).ρ (centre n)) := by
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have k : (1 - Complex.exp (2*Real.pi*Complex.I/n)) ≠ 0 := sub_ne_zero.mpr (u.ne_one h).symm
  have e : 1 - (defining n).ρ (centre n) = (1 - Complex.exp (2*Real.pi*Complex.I/n)) • 1 := by
    rw [sub_smul,one_smul]
    rfl
  rw [e,← Algebra.algebraMap_eq_smul_one]
  exact (IsUnit.mk0 _ k).map _

variable {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
include hb hs

/-- **Confinement for SU(n), n ≥ 2, at strong coupling on ℤ⁴.** -/
theorem special_area_law (h : 2 ≤ n) {a j : Axis} (hj : j ≠ a) (y : Axis → ℤ) (r T : ℕ) :
    |∫ x, (defining n).trace (loop a j y r T x) ∂state (defining n) (haar n) β| ≤
      8 * (n : ℝ)^3 * (32 * (n : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  simpa only [Fintype.card_fin] using
    area_law (defining n) (haar n) hb hs centre_comm (centre_unit h) hj y r T

/-- **Mass gap for SU(n), n ≥ 2, at strong coupling on ℤ⁴.** -/
theorem special_mass_gap (h : 2 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : WilsonVacuum.Half (SU n) →ₗ[ℂ] H) (T : H →L[ℂ] H),
      DenseRange vec ∧
      (∀ F E, ⟪vec F,vec E⟫_ℂ =
        ∫ x, conj (F.1 (WilsonVacuum.reflect x)) * E.1 x ∂state (defining n) (haar n) β) ∧
      (∀ F, T (vec F) = vec (WilsonVacuum.later F)) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧ ‖vec WilsonVacuum.one‖ = 1 ∧
      T (vec WilsonVacuum.one) = vec WilsonVacuum.one ∧
      (∀ ψ, ⟪vec WilsonVacuum.one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖) ∧
      spectrum ℂ T ⊆ {1} ∪ Metric.closedBall 0 (1/2) ∧
      ∃ ψ, ψ ≠ 0 ∧ ⟪vec WilsonVacuum.one,ψ⟫_ℂ = 0 := by
  have t : Nontrivial (SU n) := ⟨centre n,1,fun e => by
    have u := centre_unit h
    rw [e,map_one,sub_self] at u
    exact not_isUnit_zero u⟩
  obtain ⟨H,_,_,_,vec,T,a,b,c,d,e,f,g,i,k,l⟩ := WilsonVacuum.mass_gap (defining n) (haar n) hb hs
  exact ⟨H,_,_,_,vec,T,a,b,c,d,e,f,g,i,k,l t⟩

end
end
end Theory.WilsonStrongCoupling
