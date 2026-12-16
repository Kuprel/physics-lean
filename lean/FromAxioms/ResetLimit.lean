import FromAxioms.ResetFamily

/-!
# A single positive normalized expectation

Compactness of a closed bounded real interval gives limits of
positive squares along one fixed ultrafilter. Polarization gives
the expectation of every element of the algebra.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

namespace Family

def refining := Ultrafilter.of (atTop : Filter Index)

theorem large {p : Index → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ i in (refining : Filter Index), p i :=
  h.filter_mono (Ultrafilter.of_le _)

def eval (x : bounded) (i : Index) := (model i).ω (x.val i)

theorem square_limit (x : bounded) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (eval (star x * x)) (refining : Filter Index) (𝓝 (a:ℂ)) := by
  obtain ⟨C,_,hc⟩ := (show controlled x.val from x.property.1)
  let f := fun i => sq (model i) (x.val i)
  have hb : ∀ᶠ i in (refining : Filter Index), f i ∈ Icc 0 C := by
    filter_upwards [large hc] with i hi
    refine ⟨sq_pos _ _,?_⟩
    have h1 : sq (model i) 1 = 1 := by simp [sq,(model i).unit]
    simpa only [h1,mul_one] using hi 1
  have he : (↑(Ultrafilter.map f refining) : Filter ℝ) ≤ 𝓟 (Icc 0 C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hb
  obtain ⟨a,ha,ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ he
  rw [Ultrafilter.coe_map] at ht
  refine ⟨a,ha.1,(Complex.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto f (refining : Filter Index) (𝓝 a) from ht)).congr' ?_⟩
  apply Eventually.of_forall
  intro i
  obtain ⟨t,_,he⟩ := (model i).pos (x.val i)
  change ((sq (model i) (x.val i) : ℝ) : ℂ) = (model i).ω (star (x.val i) * x.val i)
  rw [sq,he,Complex.ofReal_re]

theorem polarization (M : Rep) (x : M.A) :
    let q := fun y => M.ω (star y * y)
    (q (1+x) - q (1-x) - Complex.I *
      (q (1 + Complex.I • x) - q (1 - Complex.I • x))) / 4 = M.ω x := by
  have aux (y : M.A) :
      M.ω (star (1+y) * (1+y)) - M.ω (star (1-y) * (1-y)) =
        2 * (M.ω y + M.ω (star y)) := by
    simp only [star_add,star_sub,star_one,add_mul,mul_add,sub_mul,mul_sub,
      one_mul,mul_one,map_add,map_sub]
    ring
  dsimp only
  rw [aux,aux,star_smul,Complex.star_def,Complex.conj_I,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul]
  linear_combination -(M.ω x - M.ω (star x))/2 * Complex.I_sq

def value (x : bounded) := limUnder (refining : Filter Index) (eval x)

theorem converges (x : bounded) :
    Tendsto (eval x) (refining : Filter Index) (𝓝 (value x)) := by
  obtain ⟨_,_,hp⟩ := square_limit (1+x)
  obtain ⟨_,_,hm⟩ := square_limit (1-x)
  obtain ⟨_,_,hi⟩ := square_limit (1 + Complex.I • x)
  obtain ⟨_,_,hj⟩ := square_limit (1 - Complex.I • x)
  have h := ((hp.sub hm).sub ((hi.sub hj).const_mul Complex.I)).div_const 4
  have he := h.congr' (f₂ := eval x) (Eventually.of_forall fun i =>
    polarization (model i) (x.val i))
  rw [value,he.limUnder_eq]
  exact he

theorem exact_value {x : bounded} {a : ℂ} (h : ∀ᶠ i in atTop, eval x i = a) :
    value x = a := tendsto_nhds_unique (converges x)
      (tendsto_const_nhds.congr' ((large h).mono fun _ hi => hi.symm))

def expectation : bounded →ₗ[ℂ] ℂ where
  toFun := value
  map_add' x y := tendsto_nhds_unique (converges _) (((converges x).add (converges y)).congr'
    (Eventually.of_forall fun i => (map_add (model i).ω (x.val i) (y.val i)).symm))
  map_smul' z x := tendsto_nhds_unique (converges _) (((converges x).const_smul z).congr'
    (Eventually.of_forall fun i => (map_smul (model i).ω z (x.val i)).symm))

end Family


end
end FromAxioms.LocalReset
