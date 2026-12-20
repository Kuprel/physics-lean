import math.BMNThreeChiral

/-!
# The four-loop chiral interaction and its two-particle reduction
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop
variable {G : Type*} [DecidableEq G]

/-- Equation (3.6) in arXiv:0806.2095. We keep the dressing parameter
β and the real similarity parameter δ = ε₃ₐ. The three antisymmetric
parameters are set to zero. Each ch is an exchange minus the identity. -/
def density (β δ : ℝ) (a b c d e : G) (F : PairState G) (x y : G) :=
  200*ch a b F x y -
  150*(ch a b (ch b c F) x y + ch b c (ch a b F) x y) +
  8*(10+δ)*ch a b (ch c d F) x y - 4*ch a b (ch d e F) x y +
  60*(ch a b (ch b c (ch c d F)) x y + ch c d (ch b c (ch a b F)) x y) +
  (8+2*β+4*δ)*(ch a b (ch c d (ch b c F)) x y + ch b c (ch a b (ch c d F)) x y) -
  4*(ch a b (ch b c (ch d e F)) x y + ch a b (ch d e (ch c d F)) x y +
    ch a b (ch c d (ch d e F)) x y + ch b c (ch a b (ch d e F)) x y) -
  (12+2*β+4*δ)*ch b c (ch a b (ch c d (ch b c F))) x y +
  (18+4*δ)*(ch a b (ch c d (ch b c (ch d e F))) x y +
    ch b c (ch a b (ch d e (ch c d F))) x y) -
  (8+2*δ)*(ch a b (ch b c (ch d e (ch c d F))) x y +
    ch a b (ch d e (ch c d (ch b c F))) x y + ch b c (ch a b (ch c d (ch d e F))) x y +
    ch c d (ch b c (ch a b (ch d e F))) x y) -
  10*(ch a b (ch b c (ch c d (ch d e F))) x y +
    ch d e (ch c d (ch b c (ch a b F))) x y)

def travel (a b c d e : G) (F : PairState G) (x y : G) :=
  -350*bond a b F x y + 210*bond a c F x y - 70*bond a d F x y + 10*bond a e F x y -
   210*bond b c F x y + 70*bond b d F x y - 10*bond b e F x y

/-- On a translated input, uₖ is the common value at separation k. -/
def collide (β δ : ℝ) (a b c d e : G) (u1 u2 u3 u4 : ℝ) (x y : G) :=
    hit a b x y * (28*u1 - 82*u2 + 56*u3 - 2*u4 + β*(-6*u1 + 8*u2 - 2*u3) + δ*(-12*u1 + 18*u2 - 8*u3 + 2*u4)) +
    hit a c x y * (-120*u1 + 146*u2 - 12*u3 - 14*u4 + β*(10*u1 - 12*u2 + 2*u3) + δ*(8*u1 - 2*u2 - 4*u3 - 2*u4)) +
    hit a d x y * (68*u1 - 24*u2 - 44*u3 + β*(-4*u1 + 4*u2) + δ*(-4*u1 - 8*u2 + 12*u3)) +
    hit a e x y * (24*u1 - 40*u2 + 16*u4 + δ*(8*u1 - 8*u2)) +
    hit b c x y * (92*u1 - 66*u2 - 40*u3 + 14*u4 + β*(-4*u1 + 4*u2) + δ*(4*u1 - 14*u2 + 8*u3 + 2*u4)) +
    hit b d x y * (-124*u1 + 148*u2 - 12*u3 - 12*u4 + β*(10*u1 - 12*u2 + 2*u3) + δ*(12*u1 - 4*u2 - 4*u3 - 4*u4)) +
    hit b e x y * (4*u1 - 4*u3 + δ*(-4*u1 + 4*u3)) +
    hit c d x y * (56*u1 - 122*u2 + 52*u3 + 14*u4 + β*(-6*u1 + 8*u2 - 2*u3) + δ*(-8*u1 + 10*u2 - 4*u3 + 2*u4)) +
    hit c e x y * (-28*u1 + 42*u2 - 14*u4 + δ*(-4*u1 + 6*u2 - 2*u4)) +
    hit d e x y * (-2*u2 + 4*u3 - 2*u4 + δ*(2*u2 - 4*u3 + 2*u4))

omit [DecidableEq G] in
structure Five (a b c d e : G) (F : PairState G) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e
  de : d ≠ e
  same : Identical F
  one : F b c = F a b
  two : F b d = F a c
  three : F b e = F a d
  next : F c d = F a b
  near : F c e = F a c
  last : F d e = F a b

def Reduced (β δ : ℝ) (a b c d e : G) (F : PairState G) (x y : G) :=
  density β δ a b c d e F x y = travel a b c d e F x y +
    collide β δ a b c d e (F a b) (F a c) (F a d) (F a e) x y

end
end Theory.PlaneWave.FourLoop
