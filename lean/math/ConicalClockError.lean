import math.ConicalClockExample

/-!
# A deterministic tolerance for three clock readings

Each true probability can differ from its displayed value by one
part in a thousand of the displayed value, independently. No error
distribution is assumed. The numerical bounds below are rational.
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false

def Close (P : Data) :=
  |P.a-data.a| ≤ data.a/1000 ∧ |P.b-data.b| ≤ data.b/1000 ∧ |P.c-data.c| ≤ data.c/1000

theorem centered : Close data := by norm_num [Close,data]

theorem invert {x y : ℝ} (h : 0 < x) (e : |y-x| ≤ x/1000) :
    1000/(1001*x) ≤ y⁻¹ ∧ y⁻¹ ≤ 1000/(999*x) := by
  rw [abs_le] at e
  have z : 0 < y := by linarith
  rw [← one_div,div_le_div_iff₀ (by positivity) z,div_le_div_iff₀ z (by positivity)]
  constructor <;> linarith

theorem control {x y z : ℝ} {P : Data} (h : Close P) (a : Fits sites P x y z) :
    model x y z (47/2) < 0 ∧ 0 < model x y z (49/2) ∧
    8627/10 < model x y z 64 / 64 ∧ model x y z 64 / 64 < 870 := by
  have i := invert (by norm_num [data] : 0 < data.a) h.1
  have j := invert (by norm_num [data] : 0 < data.b) h.2.1
  have k := invert (by norm_num [data] : 0 < data.c) h.2.2
  obtain ⟨r,s,t⟩ := a
  norm_num [sites,data,model,encode] at r s t i j k ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,s,t,i.1,i.2,j.1,j.2,k.1,k.2]

theorem fourth_band {P : Data} {x y z : ℝ} (h : Close P) (a : Fits sites P x y z) :
    1148/1000000 < forecast sites P 64 ∧ forecast sites P 64 < 1158/1000000 := by
  obtain ⟨f,g⟩ := (control h a).2.2
  obtain ⟨r,s,t⟩ := coefficients a
  rw [forecast,r,s,t,← one_div]
  have p : 0 < 1+model x y z 64/64 := by linarith
  rw [div_lt_div_iff₀ (by norm_num) p,div_lt_div_iff₀ p (by norm_num)]
  constructor <;> linarith


theorem encloses {x y z c p q : ℝ} (hc : 0 < c) (o : |q| ≤ p)
    (w : ∀ r, model x y z r = c*((r^2-p^2)*(r^2-q^2)))
    (b : model x y z (47/2) < 0) (d : 0 < model x y z (49/2)) :
    47/2 < p ∧ p < 49/2 := by
  rw [w,← mul_zero c,mul_lt_mul_iff_right₀ hc] at b
  rw [w,← mul_zero c,mul_lt_mul_iff_right₀ hc] at d
  have h : q^2 ≤ p^2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg _) o 2
  have g : 0 ≤ p := (abs_nonneg _).trans o
  have a : (47/2:ℝ)^2 < p^2 := by
    by_contra! t
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr (h.trans t)))) b
  have k : (47/2:ℝ)^2 > q^2 := by
    by_contra! t
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (t.trans h)) (sub_nonpos.mpr t))) b
  have e : 0 < (49/2:ℝ)^2-p^2 :=
    pos_of_mul_pos_left d (by linarith)
  constructor <;> nlinarith

theorem enclosure {P : Data} {L t p q : ℝ} (h : Close P) (ht : 0 < t) (hL : 0 < L)
    (o : |q| ≤ p) (a : Fits sites P (t^2/L^2)
      (-(t^2*ThermalSphere.parameter L p q)) (t^2*(momentum L p q)^2)) :
    47/2 < p ∧ p < 49/2 := by
  have b := control h a
  refine encloses (by positivity : 0 < t^2/L^2) o ?_ b.1 b.2.1
  intro r
  unfold model ThermalSphere.parameter momentum
  field_simp
  ring


theorem robust {n : ℕ} {L E F t : ℝ} (hn : 0 < n) (hL : 0 < L) (he : 0 < E)
    (hf : 0 < F) (ht : 0 < t) (hr : outer n L E F < sites.a)
    (h : Close (survey sites n L E F t)) :
    47/2 < outer n L E F ∧ outer n L E F < 49/2 ∧
      1148/1000000 < signal L (massDatum n E F) (fluxDatum n L E F) t 64 ∧
      signal L (massDatum n E F) (fluxDatum n L E F) t 64 < 1158/1000000 := by
  have r := exterior hn hL he hf hr
  have v := three r t
  have k := fourth_band h v
  have d := data_eq hn hL he hf
  have w := enclosure h ht hL (separated hn hL he hf).le (by rw [d.1,d.2]; exact v)
  have q := runs hn hL he hf (by linarith [w.2] : outer n L E F < 64)
  change 1148/1000000 < forecast sites
      (record sites L (massDatum n E F) (fluxDatum n L E F) t) 64 ∧
    forecast sites (record sites L (massDatum n E F) (fluxDatum n L E F) t) 64 <
      1158/1000000 at k
  rw [fourth r t (by norm_num) q] at k
  exact ⟨w.1,w.2,k⟩

end
end Theory.ThermalSphere.Clocks
