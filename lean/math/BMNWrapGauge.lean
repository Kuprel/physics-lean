import math.BMNThreeChiral

/-!
# Length four with range-five terms removed and wrapping diagrams added
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop
variable {G : Type*} [DecidableEq G]

/-- The local part of (3.9) of arXiv:0806.2095. The sum over starting sites
is performed separately. The three antisymmetric parameters enter as η. -/
def subtracted (β δ η : ℝ) (a b c d : G) (F : PairState G) (x y : G) :=
  200*ch a b F x y -
  150*(ch a b (ch b c F) x y + ch b c (ch a b F) x y) +
  8*(10+δ)*ch a b (ch c d F) x y +
  60*(ch a b (ch b c (ch c d F)) x y + ch c d (ch b c (ch a b F)) x y) +
  (8+2*β+4*δ+η)*ch a b (ch c d (ch b c F)) x y +
  (8+2*β+4*δ-η)*ch b c (ch a b (ch c d F)) x y -
  (12+2*β+4*δ)*ch b c (ch a b (ch c d (ch b c F))) x y

/-- Equation (4.12) of the same paper, with z and w left as variables.
The fourth bond runs back from d to a. -/
def around (z w : ℝ) (a b c d : G) (F : PairState G) (x y : G) :=
  -8*(2*z*ch a b F x y -
    (3*z-5*w)*(ch a b (ch b c F) x y + ch b c (ch a b F) x y) -
    (1+3*z-5*w)*ch a b (ch c d F) x y +
    (3*z-5*w)*(ch a b (ch b c (ch c d F)) x y + ch c d (ch b c (ch a b F)) x y) +
    7/6*ch a b (ch c d (ch b c F)) x y + 11/6*ch b c (ch a b (ch c d F)) x y -
    (1-z)/2*ch b c (ch d a (ch a b (ch c d F))) x y +
    (5/4-z)*(ch a b (ch d a (ch c d (ch b c F))) x y +
      ch d a (ch a b (ch b c (ch c d F))) x y) -
    (1/2-z)*ch d a (ch a b (ch c d (ch b c F))) x y)

def density (β δ η z w r : ℝ) (a b c d : G) (F : PairState G) (x y : G) :=
  subtracted β δ η a b c d F x y + r*around z w a b c d F x y

def rotations (β δ η z w r : ℝ) (a b c d : G) (F : PairState G) (x y : G) :=
  density β δ η z w r a b c d F x y + density β δ η z w r b c d a F x y +
  density β δ η z w r c d a b F x y + density β δ η z w r d a b c F x y

def coefficient (β δ z w r : ℝ) :=
  516+8*δ+12*β - r*(68+144*z-240*w)

omit [DecidableEq G] in
structure Square (a b c d : G) (F : PairState G) (u v : ℝ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  same : Identical F
  first : F a b = u
  next : F b c = u
  last : F c d = u
  back : F a d = u
  diag : F a c = v
  other : F b d = v

end
end Theory.PlaneWave.Wrapping
