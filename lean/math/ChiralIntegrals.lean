import math.WaveCurrent

/-!
# Integrating the Klein–Gordon current

Average the cyclic angle in turns. The saturated modes are constant
on both three-spheres. Their volumes and the circumference of the
remaining circle will enter the action coefficient separately.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real

def sample (x y : ℝ) : Point := ((x,0,1/2,0,0),(y,0,1/2,0,0))

theorem sample_inside {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    Inside (sample x y) := ⟨hx,⟨by norm_num [sample],by norm_num [sample]⟩,
      hy,⟨by norm_num [sample],by norm_num [sample]⟩⟩

def azimuth (f g : Field) (p : Point) :=
  ∫ u in Ioo (0:ℝ) 1, flux f g (move 0 (2*π*u) p)

def overlap (f g : Field) :=
  ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, azimuth f g (sample x y)

theorem in_turns (m : ℤ) (u : ℝ) : turn m (2*π*u) = PhotonMoments.harmonic m u := by
  unfold turn AdSNormal.phase PhotonMoments.harmonic
  push_cast
  congr 1
  ring

theorem angle_integral (i j : ℕ) (p : Point) :
    azimuth (scalar (primary i)) (scalar (primary j)) p =
      if j = i then flux (scalar (primary i)) (scalar (primary j)) p else 0 := by
  rw [azimuth]
  simp_rw [delta_turn,in_turns]
  rw [integral_mul_const,PhotonMoments.angular,primary_charge,primary_charge]
  simp only [sub_eq_zero,Int.natCast_inj,Nat.add_right_cancel_iff]
  split <;> simp

theorem orthogonal_waves {i j : ℕ} (h : i ≠ j) :
    overlap (scalar (primary i)) (scalar (primary j)) = 0 := by
  simp [overlap,angle_integral,h.symm]

theorem moment (j : ℕ) :
    (∫ x in Ioo (0:ℝ) 1, x^j*(1-x)) = 1/(((j:ℝ)+1)*(j+2)) := by
  have e : (fun x : ℝ => x^j*(1-x)) = fun x => x^j-x^(j+1) := by
    ext x
    rw [pow_succ,mul_sub,mul_one]
  rw [e,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),integral_pow,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem intensity (j : ℕ) :
    overlap (scalar (primary j)) (scalar (primary j)) =
      (1 / (2*((j:ℂ)+1)*(j+3)*(j+4))) := by
  have f : overlap (scalar (primary j)) (scalar (primary j)) =
      ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1,
        Complex.ofReal (((j:ℝ)+2)/2 * (x^j*(1-x)) * (y^(j+2)*(1-y))) := by
    unfold overlap
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [angle_integral,ite_eq_left rfl]
    exact diagonal_flux _ (sample_inside hx hy)
  rw [f]
  simp_rw [integral_complex_ofReal,integral_const_mul,moment (j+2)]
  rw [integral_mul_const,integral_const_mul,moment]
  push_cast
  have h (r : ℕ) (hr : 0 < r) : (j:ℂ) + r ≠ 0 := by
    exact_mod_cast (Nat.add_pos_right j hr).ne'
  have a : (j:ℂ)+1 ≠ 0 := by simpa using h 1 (by decide)
  have b : (j:ℂ)+2 ≠ 0 := by simpa using h 2 (by decide)
  have c : (j:ℂ)+3 ≠ 0 := by simpa using h 3 (by decide)
  have d : (j:ℂ)+4 ≠ 0 := by simpa using h 4 (by decide)
  rw [show (j:ℂ)+2+1 = j+3 by ring,show (j:ℂ)+2+2 = j+4 by ring]
  field_simp

end
end Theory.KaluzaKlein
