import math.ProductHarmonics

/-!
# Positive-frequency product waves

The AdS factor uses the normalizable Jacobi modes. Both angular
three-spheres and the five-sphere carry explicit harmonics. The
operators act on functions of all ten chart coordinates.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set AdSNormal

abbrev AdSPoint := Chart ThreePoint
abbrev Point := AdSPoint × FivePoint
abbrev Field := Point → ℂ

def Inside (p : Point) := p.1.1 ∈ Ioo (0:ℝ) 1 ∧ InThree p.1.2.2 ∧ InFive p.2

def adsBox := combine anti lap3
def internal (f : Field) (p : Point) := lap5 (fun y => f (p.1,y)) p.2
def box (f : Field) (p : Point) := adsBox (fun x => f (x,p.2)) p.1 - internal f p

def globalMode (a : Three) (Δ : ℝ) (r : ℕ) : AdSPoint → ℂ :=
  product (mode 4 (deg3 a) Δ r) (AdSNormal.phase (2*r+deg3 a+Δ)) (three a)

def wave (a : Three) (b : Five) (Δ : ℝ) (r : ℕ) (p : Point) :=
  globalMode a Δ r p.1 * five b p.2

theorem scalesAdS : Scales adsBox := scales3.combine _

theorem ads_eigen (a : Three) (Δ μ : ℝ) (hm : Δ*(Δ-4) = μ)
    (hd : 0 < left 4 Δ) (r : ℕ) {p : AdSPoint} (hx : p.1 ∈ Ioo (0:ℝ) 1)
    (e : InThree p.2.2) :
    adsBox (globalMode a Δ r) p = μ * globalMode a Δ r p := by
  let w : ℝ := 2*r+deg3 a+Δ
  have g : deriv (deriv (AdSNormal.phase w)) p.2.1 = (-w^2:ℝ) * AdSNormal.phase w p.2.1 := by
    rw [phase_wave,Complex.ofReal_neg,Complex.ofReal_pow]
  rw [adsBox,globalMode,separate anti scales3 _ p g (lap_three a e),product,product,
    radial_part _ _ _ hm hd r hx,Complex.ofReal_mul]
  ring

theorem internal_wave (a : Three) (b : Five) (Δ : ℝ) (r : ℕ) {p : Point} (hp : Inside p) :
    internal (wave a b Δ r) p = eigen 2 (deg5 b) * wave a b Δ r p := by
  change lap5 (fun q => globalMode a Δ r p.1 * five b q) p.2 = _
  rw [scales5 _ _ _,lap_five _ hp.2.2,wave]
  ring

theorem box_wave (a : Three) (b : Five) (Δ μ : ℝ) (hm : Δ*(Δ-4) = μ)
    (hd : 0 < left 4 Δ) (r : ℕ) {p : Point} (hp : Inside p) :
    box (wave a b Δ r) p = (μ - (eigen 2 (deg5 b):ℂ)) * wave a b Δ r p := by
  have s : (fun x => wave a b Δ r (x,p.2)) = (fun x => five b p.2 * globalMode a Δ r x) :=
    funext fun _ => mul_comm _ _
  rw [box,s,scalesAdS _ _ _,ads_eigen _ _ _ hm hd r hp.1 hp.2.1,
    internal_wave _ _ _ _ hp,wave]
  ring

theorem scalesInternal : Scales internal := fun c f p =>
  scales5 c (fun y => f (p.1,y)) p.2

theorem scalesBox : Scales box := by
  intro c f p
  rw [box,scalesInternal _ _ _,scalesAdS c (fun x => f (x,p.2)) p.1,box,mul_sub]

end
end Theory.KaluzaKlein
