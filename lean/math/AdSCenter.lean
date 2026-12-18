import math.AdSUniversal

/-!
# The infinite cyclic centre of the explicit covering group
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

open Universal (projection)
open Complex (I)

def turn (t : ℝ) : Universal := (((t:ℂ) * I,0) : ℂ × ℝ)

theorem turn_zero : turn 0 = 1 := by
  change (((0:ℝ):ℂ)*I,(0:ℝ)) = (0:Plane)
  simp

theorem turn_injective : Function.Injective turn := by
  intro t u e
  have h : (t:ℂ)*I = (u:ℂ)*I := congrArg (fun x : Universal => (show Plane from x).1) e
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)

theorem turn_continuous : Continuous turn := by
  change Continuous (fun t : ℝ => ((t:ℂ)*I,(0:ℝ)))
  fun_prop

theorem turn_matrix (t : ℝ) : (projection (turn t)).val =
    !![Real.cos t,-Real.sin t; Real.sin t,Real.cos t] := by
  change columns (Complex.exp ((t:ℂ)*I)) 0 = _
  have h : Complex.normSq (Complex.exp ((t:ℂ)*I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow]
  simp [columns,h,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem turn_product (t u : ℝ) :
    projection (turn (t+u)) = projection (turn t) * projection (turn u) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul,turn_matrix,turn_matrix,turn_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add,Real.sin_add] <;> ring

theorem turn_add (t u : ℝ) : turn (t+u) = turn t * turn u := by
  have h : (fun x => turn (t+x)) = (fun x => turn t * turn x) := by
    apply Universal.unique _ _ (turn_continuous.comp (continuous_const.add continuous_id))
      (continuous_const.mul turn_continuous) 0
    · simp [turn_zero]
    · intro x
      exact (turn_product _ _).trans (map_mul projection _ _).symm
  exact congrFun h u

theorem half_turn : projection (turn Real.pi) = -1 := by
  apply Subtype.ext
  rw [turn_matrix,Matrix.SpecialLinearGroup.coe_neg,Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def winding (n : ℤ) : Universal := turn (n * Real.pi)

theorem winding_central (n : ℤ) : winding n ∈ Subgroup.center Universal := by
  have e : winding n = turn Real.pi ^ n := by
    induction n using Int.induction_on with
    | zero => simp [winding,turn_zero]
    | succ i h =>
      rw [winding,Int.cast_add,Int.cast_natCast,Int.cast_one,add_mul,one_mul,turn_add,
        ← Int.cast_natCast,← winding,h,_root_.zpow_add,_root_.zpow_one]
    | pred i h =>
      rw [winding,Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_add_neg,turn_add,
        ← winding,h,_root_.zpow_sub,_root_.zpow_one]
      have e : turn (-Real.pi) = (turn Real.pi)⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← turn_add,add_neg_cancel,turn_zero]
      rw [e]
  rw [e]
  apply Subgroup.zpow_mem
  rw [center_iff projection Universal.covering Universal.surjective,half_turn]
  exact Or.inr rfl

theorem lift_of_turn (x : Universal) (t : ℝ) (h : projection x = projection (turn t)) :
    ∃ k : ℤ, x = turn (t + (k:ℝ)*(2*Real.pi)) := by
  have eq : unwrap (turn t) = unwrap x := productChart.symm.injective h.symm
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((fibers _ _).mp eq)
  refine ⟨k,?_⟩
  have sub (a b c : Plane) (q : c = a + -b) : a = c + b := by
    rw [q,add_assoc,neg_add_cancel,add_zero]
  have e := sub x (turn t) (k • period) hk
  exact e.trans (by
    apply Prod.ext
    · change k • ((2:ℂ)*Real.pi*I) + t*I = ((t + (k:ℝ)*(2*Real.pi):ℝ):ℂ)*I
      rw [zsmul_eq_mul]
      push_cast
      ring
    · change k • (0:ℝ) + 0 = 0
      simp)

theorem central_iff (x : Universal) :
    x ∈ Subgroup.center Universal ↔ ∃ n : ℤ, x = winding n := by
  constructor
  · rw [center_iff projection Universal.covering Universal.surjective]
    rintro (h|h)
    · obtain ⟨k,rfl⟩ := lift_of_turn x 0 (by rw [turn_zero,map_one,h])
      refine ⟨2*k,?_⟩
      unfold winding
      congr 1
      push_cast
      ring
    · obtain ⟨k,rfl⟩ := lift_of_turn x Real.pi (by rw [half_turn,h])
      refine ⟨2*k+1,?_⟩
      unfold winding
      congr 1
      push_cast
      ring
  · rintro ⟨n,rfl⟩
    exact winding_central n

theorem winding_unique : Function.Injective winding := by
  intro n m e
  have h : (n:ℝ) * Real.pi = m * Real.pi := turn_injective e
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h

def centerIso : Multiplicative ℤ ≃* Subgroup.center Universal :=
  let f : Multiplicative ℤ →* Subgroup.center Universal :=
    { toFun := fun n => ⟨winding n.toAdd,winding_central _⟩
      map_one' := Subtype.ext (by change winding 0 = 1; simp [winding,turn_zero])
      map_mul' := by
        intro n m
        apply Subtype.ext
        change winding (n.toAdd + m.toAdd) = winding n.toAdd * winding m.toAdd
        rw [winding,winding,winding,Int.cast_add,add_mul,turn_add] }
  MulEquiv.ofBijective f ⟨fun {_ _} h => Multiplicative.toAdd.injective
    (winding_unique (congrArg Subtype.val h)),by
      rintro ⟨x,hx⟩
      obtain ⟨n,rfl⟩ := (central_iff _).mp hx
      exact ⟨Multiplicative.ofAdd n,rfl⟩⟩

theorem kernel_upstairs (g h : Universal) :
    (g,h) ∈ (action Universal).ker ↔ ∃! n : ℤ, g = winding n ∧ h = winding n := by
  rw [kernel,central_iff]
  constructor
  · rintro ⟨rfl,k,rfl⟩
    exact ⟨k,⟨rfl,rfl⟩,fun _ e => winding_unique e.1.symm⟩
  · rintro ⟨k,⟨rfl,rfl⟩,_⟩
    exact ⟨rfl,k,rfl⟩


end
end Theory.AdSGlobal
