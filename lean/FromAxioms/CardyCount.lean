import FromAxioms.CardyWindow
import FromAxioms.BTZ

/-!
# The shrinking relative window and its error

Set X(E) = π√(cE/6), m = min(X(E),X(F)), D = log Z(1,1) + log 8.
Count states independently in the two relative windows of half-width
4√(D/(2m)). The absolute entropy error is at most twice this square root
times the Cardy entropy plus log Z(1,1) + log 2.
-/

namespace FromAxioms.CardyCount
noncomputable section
open ModularSpectrum CardyWindow CardyTails Real

def root (c E : ℝ) := sqrt (scale c * E)
def smaller (c E F : ℝ) := min (root c E) (root c F)

variable {ι : Type*} {c E F : ℝ} (S : Spectrum ι c)

def D := S.cost + log 8

theorem positive : 0 < D S :=
  add_pos_of_nonneg_of_pos S.cost_nonneg (log_pos (by norm_num))

def width (E F : ℝ) := sqrt (D S / (2*smaller c E F))
def Large (E F : ℝ) := 0 < E ∧ 0 < F ∧ c/12 ≤ smaller c E F ∧ 8*D S ≤ smaller c E F
def count (E F : ℝ) := number S (width S E F) E F
def error (E F : ℝ) := 2*width S E F * BTZ.cardy c E F + (S.cost + log 2)

theorem root_eq (c E : ℝ) : root c E = π * sqrt (c*E/6) := by
  rw [root,scale,show π^2*c/6*E = π^2*(c*E/6) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]

theorem cardy_eq (c E F : ℝ) : BTZ.cardy c E F = 2 * (root c E + root c F) := by
  rw [BTZ.cardy,root_eq,root_eq]
  ring

def saddle (hc : 0 < c) (he : 0 < E) (h : c/12 ≤ root c E) : Saddle c E :=
  have ha : 0 < scale c := by unfold scale;positivity
  have hr : 0 < root c E := by unfold root;positivity
  { b := scale c / root c E
    X := root c E
    pos := div_pos ha hr
    xpos := hr
    hot := by
      rw [div_le_iff₀ hr,scale]
      nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr h)]
    center := by
      rw [div_mul_eq_mul_div,div_eq_iff hr.ne',← sq,root,Real.sq_sqrt (by positivity)]
    dual := by field_simp }

theorem widths (h : Large S E F) :
    0 < width S E F ∧ width S E F ≤ 1/4 ∧
      D S ≤ 2*(width S E F)^2 * root c E ∧ D S ≤ 2*(width S E F)^2 * root c F := by
  have hd := positive S
  have hm : 0 < smaller c E F := by linarith [h.2.2.2]
  have he : 2*(width S E F)^2 * smaller c E F = D S := by
    rw [width,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨by unfold width;positivity,?_,?_⟩
  · rw [width,Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/4),div_le_iff₀ (by positivity)]
    linarith [h.2.2.2]
  · exact ⟨he.symm.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)),
      he.symm.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))⟩

theorem cardy (h : Large S E F) :
    (window S (width S E F) E F).Finite ∧ 0 < count S E F ∧
      |log (count S E F : ℝ) - BTZ.cardy c E F| ≤ error S E F := by
  obtain ⟨ht,hu,ha,hb⟩ := widths S h
  obtain ⟨u,v⟩ := le_min_iff.mp h.2.2.1
  have e := estimate S (saddle S.positive h.1 u) (saddle S.positive h.2.1 v) ht hu ha hb
  rw [error,cardy_eq,show 2*width S E F * (2*(root c E + root c F)) =
    4 * width S E F * (root c E + root c F) by ring]
  exact e

open Filter Topology

variable {α : Type*} {l : Filter α} {p q : α → ℝ}

theorem grows (hc : 0 < c) (hp : Tendsto p l atTop) :
    Tendsto (fun n => root c (p n)) l atTop :=
  Real.tendsto_sqrt_atTop.comp
    (hp.const_mul_atTop (show 0 < scale c by unfold scale;positivity))

/-- The energies can grow at unrelated rates. No assumption is made on
a one-sided high-energy limit. -/
theorem asymptotic (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun n => width S (p n) (q n)) l (𝓝 0) ∧
    Tendsto (fun n => log (count S (p n) (q n) : ℝ) / BTZ.cardy c (p n) (q n)) l (𝓝 1) := by
  have hm : Tendsto (fun n => smaller c (p n) (q n)) l atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [(grows S.positive hp).eventually (eventually_ge_atTop r),
      (grows S.positive hq).eventually (eventually_ge_atTop r)] with n a b
    exact le_min a b
  have hl : ∀ᶠ n in l, Large S (p n) (q n) := by
    filter_upwards [hp.eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_ge_atTop (c/12)),hm.eventually (eventually_ge_atTop (8*D S))]
      with n a b d e
    exact ⟨a,b,d,e⟩
  have hc : Tendsto (fun n => BTZ.cardy c (p n) (q n)) l atTop := by
    refine tendsto_atTop_mono' l ?_ (hm.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
    filter_upwards with n
    rw [cardy_eq]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by norm_num)
  have h0 : Tendsto (fun n => width S (p n) (q n)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero,width] using
      ((hm.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).const_div_atTop (D S)).sqrt
  refine ⟨h0,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have he := (h0.const_mul 2).add (hc.const_div_atTop (S.cost + log 2))
  rw [mul_zero,zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ he
  filter_upwards [hl,hc.eventually (eventually_gt_atTop 0)] with n hn hpos
  have h := (cardy S hn).2.2
  rw [Real.norm_eq_abs,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos,
    add_mul,div_mul_cancel₀ _ hpos.ne']
  exact h

end
end FromAxioms.CardyCount
