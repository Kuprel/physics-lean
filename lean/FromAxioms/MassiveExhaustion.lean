import FromAxioms.SpinMoments
import FromAxioms.UnitarySchur

/-!
# Exhaustion of the massive internal states

Start with any strongly continuous irreducible unitary action at rest.
Integrating one column at the first nonzero tensor degree gives a
bounded map into the symmetric tensors. Left invariance intertwines
rotations. Schur's lemma normalizes the map and spin irreducibility
makes it onto.
-/

namespace FromAxioms.MassiveExhaustion
open MeasureTheory SpinFrame SpinLittle SpinPower Matrix CompactMoments
open SpinMoments LittleCyclic
noncomputable section

variable {m : ℝ} {hm : 0 < m} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥(Massive hm) H} (strong : ∀ x, Continuous fun g => V g x) (v : H)

def coeff (x : H) : C(↥(Massive hm),ℂ) :=
  ⟨fun g => inner ℂ v (V g⁻¹ x),continuous_const.inner ((strong x).comp continuous_inv)⟩

theorem continuous_coeff : Continuous (coeff strong v) := by
  have c := continuous_prod_of_continuous_lipschitzWith
    (fun z : H × ↥(Massive hm) => V z.2⁻¹ z.1) 1
    (fun x => (strong x).comp continuous_inv) (fun g => (V g⁻¹).isometry.lipschitz)
  let f : C(H × ↥(Massive hm),ℂ) :=
    ⟨fun z => inner ℂ v (V z.2⁻¹ z.1),continuous_const.inner c⟩
  exact f.curry.continuous

variable {n : ℕ}

def column (a b : Bits n) : H →L[ℂ] ℂ where
  toFun x := moment hm a b (coeff strong v x)
  map_add' x y := by
    change moment hm a b _ = _ + _
    unfold moment
    simp only [coeff,ContinuousMap.coe_mk,map_add,inner_add_right,mul_add]
    exact integral_add (SpinMoments.integrable hm a b (coeff strong v x))
      (SpinMoments.integrable hm a b (coeff strong v y))
  map_smul' c x := by
    change moment hm a b _ = c * _
    unfold moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by simp [coeff,mul_left_comm]
  cont := (integrate (μ hm)).continuous.comp
    (continuous_const.mul (continuous_coeff strong v) (f := fun _ => monomial hm ⟨n,a,b⟩))

theorem left (a b : Bits n) (B : Massive hm) (x : H) :
    column strong v a b (V B x) =
      ∑ t, power n (rot hm B) a t * column strong v t b x := by
  change moment hm a b (coeff strong v (V B x)) =
    ∑ t, power n (rot hm B) a t * moment hm t b (coeff strong v x)
  unfold moment
  rw [← integral_mul_left_eq_self _ B]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (SpinMoments.integrable hm i b (coeff strong v x)).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  have u : coeff strong v (V B x) (B * g) = coeff strong v x g := by
    change inner ℂ v ((V (B*g)⁻¹ * V B) x) = _
    rw [← map_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    rfl
  have r : rot hm (B*g) = rot hm B * rot hm g := rfl
  dsimp only
  rw [u,r,power_mul,Matrix.mul_apply,Finset.sum_mul]
  simp_rw [mul_assoc]

def firstMap (b : Bits n)
    (low : ∀ r < n, ∀ a b : Bits r, ∀ x : H, column strong v a b x = 0) : H →L[ℂ] space n where
  toFun x := ⟨WithLp.toLp 2 (fun a => column strong v a b x),
    fun a u h => symmetric_moment hm (coeff strong v x) (fun r lt i j => low r lt i j x) a u b h⟩
  map_add' x y := Subtype.ext (by ext i; exact map_add (column strong v i b) x y)
  map_smul' c x := Subtype.ext (by ext i; exact map_smul (column strong v i b) c x)
  cont := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a => (column strong v a b).continuous)).subtype_mk _

include strong in
theorem first_degree (w : H) (nw : w ≠ 0) :
    ∃ (r : ℕ) (a b : Bits r) (x : H), column strong w a b x ≠ 0 ∧
      ∀ j < r, ∀ u t : Bits j, ∀ y : H, column strong w u t y = 0 := by
  classical
  let P (r : ℕ) := ∃ (a b : Bits r) (x : H), column strong w a b x ≠ 0
  have first : ∃ r, P r := by
    have nz : coeff strong w w 1 ≠ 0 := by
      change inner ℂ w (V 1⁻¹ w) ≠ 0
      rw [inv_one,map_one]
      exact fun h => nw (inner_self_eq_zero.mp h)
    obtain ⟨r,a,b,e⟩ := SpinMoments.detect hm _ nz
    exact ⟨r,a,b,w,e⟩
  let r := Nat.find first
  obtain ⟨a,b,x,hx⟩ := Nat.find_spec first
  have low (j : ℕ) (lt : j < r) (u t : Bits j) (y : H) : column strong w u t y = 0 :=
    Classical.byContradiction fun e => Nat.find_min first lt ⟨u,t,y,e⟩
  exact ⟨r,a,b,x,hx,low⟩

include strong in
theorem inter (w : H) (nw : w ≠ 0) :
    ∃ (r : ℕ) (F : H →L[ℂ] space r), (∃ x, F x ≠ 0) ∧
      ∀ g y, F (V g y) = spin hm r g (F y) := by
  obtain ⟨r,a,b,x,hx,low⟩ := first_degree strong w nw
  let F := firstMap strong w b low
  have ne : F x ≠ 0 := fun e => hx (congrArg (fun z : space r => z.1 a) e)
  have law (g : Massive hm) (y : H) : F (V g y) = spin hm r g (F y) := by
    apply Subtype.ext
    ext i
    exact left strong w i b g y
  exact ⟨r,F,⟨x,ne⟩,law⟩

theorem simple_onto {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CompleteSpace H] [Nontrivial H] (cyc : Cyclic V)
    (D : ↥(Massive hm) →* Module.End ℂ K) (unit : ∀ g x, ‖D g x‖ = ‖x‖)
    (irr : ∀ S : Submodule ℂ K, (∀ g, ∀ y ∈ S, D g y ∈ S) → S = ⊥ ∨ S = ⊤)
    (F : H →L[ℂ] K) (ne : ∃ x, F x ≠ 0) (law : ∀ g x, F (V g x) = D g (F x)) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ g x, T (V g x) = D g (T x) := by
  obtain ⟨T,e⟩ := UnitarySchur.normalize cyc D unit F ne law
  have full : LinearMap.range T.toLinearMap = ⊤ := by
    have inv (g : Massive hm) (y : K) (hy : y ∈ LinearMap.range T.toLinearMap) :
        D g y ∈ LinearMap.range T.toLinearMap := by
      obtain ⟨z,rfl⟩ := hy
      exact ⟨V g z,e g z⟩
    apply (irr _ inv).resolve_left
    intro bot
    obtain ⟨w,nw⟩ := exists_ne (0 : H)
    have z : T w ∈ LinearMap.range T.toLinearMap := ⟨w,rfl⟩
    rw [bot,Submodule.mem_bot] at z
    exact nw (T.injective (z.trans (map_zero T).symm))
  exact ⟨LinearIsometryEquiv.ofSurjective T (LinearMap.range_eq_top.mp full),e⟩

theorem onto_spin [CompleteSpace H] [Nontrivial H] (cyc : Cyclic V)
    (r : ℕ) (F : H →L[ℂ] space r) (ne : ∃ x, F x ≠ 0)
    (law : ∀ g x, F (V g x) = spin hm r g (F x)) :
    ∃ T : H ≃ₗᵢ[ℂ] space r, ∀ g x, T (V g x) = spin hm r g (T x) :=
  by
    refine simple_onto (V := V) (K := ↥(space r)) cyc (spin hm r) ?_ ?_ F ne law
    · intro g y
      exact SpinPower.norm_spin hm r g y
    · intro S hS
      exact SpinWeights.irreducible hm S hS

include strong in
theorem classify [CompleteSpace H] [Nontrivial H] (cyc : Cyclic V) :
    ∃ (n : ℕ) (T : H ≃ₗᵢ[ℂ] space n), ∀ g x, T (V g x) = spin hm n g (T x) := by
  obtain ⟨w,nw⟩ := exists_ne (0 : H)
  obtain ⟨r,F,ne,law⟩ := MassiveExhaustion.inter (V := V) strong w nw
  exact ⟨r,onto_spin (V := V) cyc r F ne law⟩

end
end FromAxioms.MassiveExhaustion
