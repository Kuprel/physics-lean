import math.D3LightScaling

/-!
# A finite polynomial for the weight of a q-step transition

At spacing t=1/N and squared displacement z=(N-k)/N, each
successive step samples z+j t for j=1,...,q.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Filter Topology

def ladder : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | q+1, z, t => ladder q z t * (z + ((q:ℝ)+1)*t)

def radiusSq (N k : ℕ) := 1-(k:ℝ)/N

def scaled (N k q : ℕ) := ladder q (radiusSq N k) (N:ℝ)⁻¹

def triangle (q : ℕ) := (q:ℝ)*(q+1)/2

variable {N k : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem ladder_zero (q : ℕ) (z : ℝ) : ladder q z 0 = z^q := by
  induction q <;> simp_all [ladder,pow_succ]

theorem ladder_cont (q : ℕ) : Continuous (fun u : ℝ × ℝ => ladder q u.1 u.2) := by
  induction q with
  | zero => exact continuous_const
  | succ r ih => exact ih.mul (continuous_fst.add (continuous_const.mul continuous_snd))

theorem scaled_eq (hn : 0 < N) (hk : k ≤ N) (q : ℕ) :
    scaled N k q = ((N-k+1).ascFactorial q:ℝ)/(N:ℝ)^q := by
  induction q with
  | zero => simp [scaled,ladder]
  | succ q ih =>
    unfold scaled at *
    rw [ladder,ih,Nat.ascFactorial_succ,Nat.cast_mul,pow_succ]
    have e : ((N-k+1+q:ℕ):ℝ) = (N:ℝ)-k+1+q := by
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hk,Nat.cast_one]
    rw [e,radiusSq]
    field_simp
    ring

theorem spacing_limit : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem scaled_limit (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => scaled N (K N) q) atTop (𝓝 ((1-a)^q)) := by
  rw [← ladder_zero]
  exact ((ladder_cont q).tendsto _).comp ((e.const_sub 1).prodMk_nhds spacing_limit)

theorem scaled_rate (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)*(scaled N (K N) q - radiusSq N (K N)^q))
      atTop (𝓝 (triangle q * (1-a)^(q-1))) := by
  induction q with
  | zero => simp [scaled,ladder,triangle]
  | succ q ih =>
    have v := (ih.mul (e.const_sub 1)).add
      ((scaled_limit e q).mul_const ((q:ℝ)+1))
    have b : triangle q * (1-a)^(q-1)*(1-a) + (1-a)^q*((q:ℝ)+1) =
        triangle (q+1)*(1-a)^q := by
      cases q with
      | zero => norm_num [triangle]
      | succ r =>
        simp only [Nat.succ_sub_one,triangle,Nat.cast_succ,pow_succ]
        ring
    rw [Nat.succ_sub_one,← b]
    apply v.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    unfold scaled radiusSq
    rw [ladder,pow_succ]
    field_simp
    ring

end
end Theory.Giant.Sea.FiniteRank
