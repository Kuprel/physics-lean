import FromAxioms.RegionLimit
import FromAxioms.BulkTransport

/-!
# Discrete integration by parts and plane waves on the growing torus

The momentum is arbitrary. Only points near the periodic seam can
notice that it need not be a lattice frequency.
-/
namespace FromAxioms.GreenWaves
open Filter Topology Finset Real QuarticLattice MassiveGreen
open BulkDistribution (Plane point coord)
open WindowGeometry (radius radial)
noncomputable section
variable {n : ℕ} {m : ℝ}

def dx (n : ℕ) : Site n := (1,0)
def dy (n : ℕ) : Site n := (0,1)

def line (f : Site n → ℝ) (e i : Site n) := 2*f i - f (i+e) - f (i-e)
def lap (f : Site n → ℝ) (i : Site n) := line f (dx n) i + line f (dy n) i

theorem byParts (f g : Site n → ℝ) (e : Site n) :
    ∑ i, (f (i+e) - f i) * (g (i+e) - g i) = ∑ i, line f e i * g i := by
  let h := fun i => (f i - f (i-e)) * g i
  have a : ∑ i, h (i+e) = ∑ i, h i := Equiv.sum_comp (Equiv.addRight e) h
  have b (i : Site n) : (f (i+e) - f i)*(g (i+e) - g i) =
      h (i+e) + (f i - f (i+e))*g i := by
    simp only [h,add_sub_cancel_right]
    ring
  simp_rw [b]
  rw [sum_add_distrib,a,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold h line
  ring

theorem energy (f g : Site n → ℝ) :
    ∑ e, diff f e * diff g e = ∑ i, lap f i * g i := by
  have h (i : Site n) (F : Site n → ℝ) :
      diff F (i,0) = F (i+dx n) - F i ∧ diff F (i,1) = F (i+dy n) - F i := by
    rcases i with ⟨a,b⟩
    simp [diff,nextSite,neighbor,dx,dy,Prod.mk_add_mk]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two,(h _ _).1,(h _ _).2]
  rw [sum_add_distrib,byParts,byParts,← sum_add_distrib]
  simp only [lap,add_mul]

theorem identity (hm : 0 < m) (j : Site n) (f : Site n → ℝ) :
    (m * spacing n)^2 * (∑ i, f i * green m j i) +
      (∑ i, lap f i * green m j i) = f j := by
  rw [← energy]
  exact weak hm j f

theorem origin (n : ℕ) : point (0 : Site n) = 0 := by
  simp [point,coord]

open scoped Fin.CommRing in
theorem unit (hn : 4 ≤ n) : coord (1 : Axis n) = spacing n := by
  have a : 2 * |((1:ℤ):ℝ)*spacing n| < (n:ℝ)+1 := by
    rw [Int.cast_one,one_mul,abs_of_pos (spacing_pos _)]
    have e : spacing n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    linarith only [e,show (4:ℝ) ≤ n by exact_mod_cast hn]
  have h := BulkTransport.interior 1 a
  rw [Int.cast_one] at h
  rw [BulkTransport.location,h,Int.cast_one,one_mul]

theorem axes (hn : 4 ≤ n) :
    point (dx n) = (spacing n,0) ∧ point (dy n) = (0,spacing n) := by
  have z : coord (0 : Axis n) = 0 := by simp [coord]
  simp only [dx,dy,point,unit hn,z,and_self]

theorem inner (i : Site n) : ‖point i‖ ≤ radius i := by
  rw [radial,point,Prod.norm_def,norm_eq_abs,norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem safe (hn : 4 ≤ n) {i e : Site n} (h : radius i ≤ (n:ℝ)/4)
    (p : ‖point e‖ ≤ 1) :
    point (i+e) = point i + point e ∧ point (i-e) = point i - point e := by
  have h' := (inner i).trans h
  have q : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨BulkTransport.local_add i e (by linarith only [norm_add_le (point i) (point e),q,h',p]),
    BulkTransport.local_sub i e (by linarith only [norm_sub_le (point i) (point e),q,h',p])⟩

end
end FromAxioms.GreenWaves

namespace FromAxioms.GreenWaves
open Filter Topology Finset Real QuarticLattice MassiveGreen
open BulkDistribution (Plane point coord)
open WindowGeometry (radius radial)
noncomputable section
variable {n : ℕ} {m : ℝ}

def Wave (F : ℝ → ℝ) := (∀ x, |F x| ≤ 1) ∧
  ∀ x y, F (x+y) + F (x-y) = 2*F x*cos y

theorem cosine : Wave cos := by
  refine ⟨abs_cos_le_one,fun x y => ?_⟩
  rw [cos_add,cos_sub]
  ring

theorem sine : Wave sin := by
  refine ⟨abs_sin_le_one,fun x y => ?_⟩
  rw [sin_add,sin_sub]
  ring

def angle (p x : Plane) := x.1*p.1 + x.2*p.2

def wave (F : ℝ → ℝ) (p : Plane) (i : Site n) := F (angle p (point i))

def mult (h x : ℝ) := 2 - 2*cos (h*x)

def symbol (h : ℝ) (p : Plane) := mult h p.1 + mult h p.2

theorem direction {F : ℝ → ℝ} (a : Wave F) (p : Plane) (i e : Site n)
    (h : point (i+e) = point i + point e ∧ point (i-e) = point i - point e) :
    line (wave F p) e i = (2-2*cos (angle p (point e))) * wave F p i := by
  have u : angle p (point (i+e)) = angle p (point i) + angle p (point e) := by
    rw [h.1]; simp only [angle,Prod.fst_add,Prod.snd_add]; ring
  have v : angle p (point (i-e)) = angle p (point i) - angle p (point e) := by
    rw [h.2]; simp only [angle,Prod.fst_sub,Prod.snd_sub]; ring
  unfold line wave
  rw [u,v]
  linarith only [a.2 (angle p (point i)) (angle p (point e))]

theorem exactSymbol (hn : 4 ≤ n) {F : ℝ → ℝ} (a : Wave F) (p : Plane)
    (i : Site n) (h : radius i ≤ (n:ℝ)/4) :
    lap (wave F p) i = symbol (spacing n) p * wave F p i := by
  have r : spacing n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have x : ‖point (dx n)‖ ≤ 1 := by
    rw [(axes hn).1,Prod.norm_def,norm_zero,norm_eq_abs,abs_of_pos (spacing_pos n)]
    exact max_le r zero_le_one
  have y : ‖point (dy n)‖ ≤ 1 := by
    rw [(axes hn).2,Prod.norm_def,norm_zero,norm_eq_abs,abs_of_pos (spacing_pos n)]
    exact max_le zero_le_one r
  rw [lap,direction a p i _ (safe hn h x),direction a p i _ (safe hn h y),
    (axes hn).1,(axes hn).2]
  simp only [angle,zero_mul,zero_add,add_zero,symbol,mult,add_mul]

theorem lineBound {f : Site n → ℝ} (a : ∀ i, |f i| ≤ 1) (e i : Site n) :
    |line f e i| ≤ 4 := by
  unfold line
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) (a _)) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [a i,a (i+e)]

theorem multBound (h x : ℝ) : |mult h x| ≤ 4 := by
  unfold mult
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [abs_cos_le_one (h*x)]

theorem seam (hm : 1 ≤ m) (hn : 4 ≤ n) {F : ℝ → ℝ} (a : Wave F)
    (p : Plane) (i : Site n) :
    |(lap (wave F p) i - symbol (spacing n) p * wave F p i) * green m 0 i| ≤
      16 * (110656 * exp (-(n:ℝ)/32)) := by
  by_cases h : radius i ≤ (n:ℝ)/4
  · rw [exactSymbol hn a p i h,sub_self,zero_mul,abs_zero]
    positivity
  have b : (4:ℝ) ≤ n := by exact_mod_cast hn
  have r := lt_of_not_ge h
  have g : green m 0 i ≤ 110656*exp (-(n:ℝ)/32) :=
    (ScaledGreen.exponential hm (TorusDecay.lip 0) 0 i (TorusDecay.self _)
      (show 1 ≤ radius i by linarith only [b,r])).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (show -radius i / 8 ≤ -(n:ℝ)/32 by linarith only [r])) (by norm_num))
  rw [abs_mul,abs_of_nonneg (nonneg (zero_lt_one.trans_le hm) 0 i)]
  refine mul_le_mul ?_ g (nonneg (zero_lt_one.trans_le hm) _ _) (by norm_num)
  have u : ∀ j : Site n, |wave F p j| ≤ 1 := fun j => a.1 _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,lap,symbol]
  refine (add_le_add (abs_add_le _ _) (mul_le_mul (abs_add_le _ _) (u i)
    (abs_nonneg _) (by positivity))).trans ?_
  linarith only [lineBound u (dx n) i,lineBound u (dy n) i,
    multBound (spacing n) p.1,multBound (spacing n) p.2]

end
end FromAxioms.GreenWaves

/-!
# The free propagator at every real momentum

The seam error is exponentially small even after summing over the
entire torus. The multiplier has a continuous extension to zero mesh
given by the rotationally invariant continuum symbol.
-/
namespace FromAxioms.GreenWaves
open Filter Topology Finset Real QuarticLattice MassiveGreen
open BulkDistribution (Plane point coord)
open WindowGeometry (radius radial)
noncomputable section
variable {n : ℕ} {m : ℝ}

def frequency (h x : ℝ) := (x*sinc (h*x/2))^2

theorem mult_eq (h x : ℝ) : mult h x = h^2 * frequency h x := by
  let y := h*x/2
  have a : y*sinc y = sin y := by
    rw [sinc_apply]
    split
    next p => simp [p]
    next p => field_simp
  have e : cos (h*x) = 1 - 2*sin y^2 := by
    rw [show h*x = 2*y by unfold y; ring,cos_two_mul]
    linarith only [sin_sq y]
  rw [mult,e,← a]
  unfold y frequency
  ring

def symbolAt (m h : ℝ) (p : Plane) := m^2 + (frequency h p.1 + frequency h p.2)

theorem positive (hm : 0 < m) (h : ℝ) (p : Plane) : 0 < symbolAt m h p := by
  unfold symbolAt frequency
  positivity

theorem cont (m : ℝ) (p : Plane) : Continuous (fun h => symbolAt m h p) := by
  unfold symbolAt frequency
  fun_prop (disch := exact continuous_sinc)

def lengthSq (p : Plane) := p.1^2 + p.2^2

theorem originSymbol (m : ℝ) (p : Plane) : symbolAt m 0 p = m^2 + lengthSq p := by
  simp [symbolAt,frequency,lengthSq]

theorem mesh : Tendsto spacing atTop (𝓝 0) := by
  unfold spacing
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def transform (m : ℝ) (F : ℝ → ℝ) (p : Plane) (n : ℕ) :=
  spacing n ^ 2 * ∑ i : Site n, wave F p i * green m 0 i

theorem equation (hm : 0 < m) (F : ℝ → ℝ) (p : Plane) (n : ℕ) :
    F 0 - symbolAt m (spacing n) p * transform m F p n =
      ∑ i : Site n, (lap (wave F p) i - symbol (spacing n) p * wave F p i) * green m 0 i := by
  have a := identity hm (0 : Site n) (wave F p)
  rw [show wave F p (0 : Site n) = F 0 by simp [wave,origin,angle]] at a
  rw [← a]
  simp only [sub_mul,sum_sub_distrib,mul_assoc (symbol _ _) (wave _ _ _),← mul_sum]
  simp only [symbolAt,transform,symbol,mult_eq]
  ring

def budget (n : ℕ) := ((n:ℝ)+1)^4 * (16 * (110656 * exp (-(n:ℝ)/32)))

theorem error (hm : 1 ≤ m) {F : ℝ → ℝ} (a : Wave F) (p : Plane) (hn : 4 ≤ n) :
    |F 0 - symbolAt m (spacing n) p * transform m F p n| ≤ budget n := by
  rw [equation (zero_lt_one.trans_le hm)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => seam hm hn a p i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Site,Axis,Fintype.card_prod,Fintype.card_fin,budget,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  ring

theorem vanish : Tendsto budget atTop (𝓝 0) := by
  have a : DecaySeries.Poly (fun n => ((n:ℝ)+1)^4 * (16*110656)) :=
    (((DecaySeries.Poly.var.add (.const _)).pow _).mul (.const _))
  have b (k : ℕ) : Summable (fun j : ℕ => exp (-(j:ℝ)/32) * (j:ℝ)^k) := by
    have p : ‖exp (-(1:ℝ)/32)‖ < 1 := by rw [norm_eq_abs,abs_exp,exp_lt_one_iff]; norm_num
    refine (summable_pow_mul_geometric_of_norm_lt_one k p).congr fun j => ?_
    rw [← exp_nat_mul,mul_comm,show j*(-(1:ℝ)/32) = -(j:ℝ)/32 by ring]
  unfold budget
  simpa only [pow_zero,mul_one,mul_assoc] using (a.weighted _ b 0).tendsto_atTop_zero

theorem limit (hm : 1 ≤ m) {F : ℝ → ℝ} (a : Wave F) (p : Plane) :
    Tendsto (transform m F p) atTop (𝓝 (F 0 / (m^2 + lengthSq p))) := by
  have hp := zero_lt_one.trans_le hm
  have r : Tendsto (fun n => symbolAt m (spacing n) p * transform m F p n)
      atTop (𝓝 (F 0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ vanish
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [dist_comm,Real.dist_eq]
    exact error hm a p hn
  have b := ((cont m p).tendsto 0).comp mesh
  rw [← originSymbol]
  exact (r.div b (positive hp 0 p).ne').congr (fun n =>
    mul_div_cancel_left₀ _ (positive hp (spacing n) p).ne')

end
end FromAxioms.GreenWaves
