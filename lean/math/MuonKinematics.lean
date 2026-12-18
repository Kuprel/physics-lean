import math.MuonSpinSum

/-!
# Three massless momenta in the rest frame

Let r be the electron-antineutrino energy, s the electron energy,
and c their relative cosine. Spatial momentum conservation fixes
the remaining energy. At total final energy u, the spin sum is
independent of s and of the orientation of the event.
-/
namespace Theory.MuonDecay
open Set
noncomputable section

def recoil (r s c : ℝ) := Real.sqrt (r^2 + s^2 + 2*r*s*c)

def anti (r : ℝ) : Four := ![r,0,0,r]
def electron (s c : ℝ) : Four := ![s,s*Real.sqrt (1-c^2),0,s*c]
def muonNu (r s c : ℝ) : Four :=
  ![recoil r s c,-(s*Real.sqrt (1-c^2)),0,-(r+s*c)]

def energy (r s c : ℝ) := r + s + recoil r s c

def weight (G m r u : ℝ) := 32*G^2*m*r*(u^2-2*u*r)

variable {r s c : ℝ}

theorem recoil_bounds (hr : 0 < r) (hs : 0 < s) (hc : c ∈ Ioo (-1:ℝ) 1) :
    |r-s| < recoil r s c ∧ recoil r s c < r+s := by
  have h : (r-s)^2 < r^2 + s^2 + 2*r*s*c := by
    nlinarith [mul_pos (mul_pos hr hs) (show 0 < c+1 by linarith [hc.1])]
  have k : r^2 + s^2 + 2*r*s*c < (r+s)^2 := by
    nlinarith [mul_pos (mul_pos hr hs) (sub_pos.mpr hc.2)]
  exact ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h,
    by exact (Real.sqrt_lt ((sq_nonneg _).trans h.le) (by positivity : 0 ≤ r+s)).mpr k⟩

theorem recoil_sq (hr : 0 < r) (hs : 0 < s) (hc : c ∈ Ioo (-1:ℝ) 1) :
    recoil r s c ^ 2 = r^2 + s^2 + 2*r*s*c := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (r-s),mul_pos (mul_pos hr hs) (show 0 < c+1 by linarith [hc.1])]

theorem momenta (hr : 0 < r) (hs : 0 < s) (hc : c ∈ Ioo (-1:ℝ) 1) :
    shell (electron s c) ∧ shell (anti r) ∧ shell (muonNu r s c) ∧
      electron s c + anti r + muonNu r s c = rest (energy r s c) := by
  have h₁ : 0 ≤ 1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc.2) (sub_pos.mpr hc.1)]
  have h₂ := Real.sq_sqrt h₁
  refine ⟨⟨hs.le,?_⟩,⟨hr.le,?_⟩,⟨Real.sqrt_nonneg _,?_⟩,?_⟩
  · simp [minkowski,electron]
    linear_combination -(s^2) * h₂
  · simp [minkowski,anti]
  · simp [minkowski,muonNu]
    linear_combination recoil_sq hr hs hc - s^2 * h₂
  · funext i
    fin_cases i <;> simp [electron,anti,muonNu,rest,energy] <;> ring

theorem invariant (G : ℝ) {m u : ℝ} (hm : 0 ≤ m) {e b n : Four}
    (he : shell e) (hb : shell b) (hn : shell n) (h : e + b + n = rest u) :
    squared G m e b n = weight G m (b 0) u := by
  have hb' : b = rest u - e - n := by
    rw [← h]
    abel
  have hd : pair e n = (u^2 - 2*u*b 0)/2 := by
    have a := he.2
    have f := hb.2
    have g := hn.2
    rw [hb'] at f ⊢
    simp only [minkowski,Pi.sub_apply,show rest u 0 = u from rfl,show rest u 1 = 0 from rfl,
      show rest u 2 = 0 from rfl,show rest u 3 = 0 from rfl] at a f g ⊢
    linear_combination (f-a-g)/2
  rw [spin_sum G hm he hb hn,hd,minkowski,weight]
  simp [rest]
  ring

theorem angular (G : ℝ) {m : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (hs : 0 < s)
    (hc : c ∈ Ioo (-1:ℝ) 1) :
    squared G m (electron s c) (anti r) (muonNu r s c) = weight G m r (energy r s c) := by
  obtain ⟨he,hb,hn,e⟩ := momenta hr hs hc
  exact invariant G hm he hb hn e

end
end Theory.MuonDecay
