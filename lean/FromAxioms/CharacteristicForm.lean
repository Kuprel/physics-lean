import FromAxioms.PalatiniVariation
import FromAxioms.Maxwell

/-!
# Variation of a quadratic characteristic form

Index zero denotes a variation parameter. Indices one through four
are the coordinates on the spacetime patch. The matrices always act
on the four-dimensional tangent space. Closedness in the five directions
gives an explicit spatial divergence for the change of the density.
-/
namespace FromAxioms.CharacteristicForm
noncomputable section
open Matrix FirstOrderAction Curvature
abbrev I := Fin 5
abbrev Block (A : Type*) := Mat 4 A
variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (D : I → Derivation ℝ A A) (G : I → Block A)

def field (i j : I) : Block A :=
  dMat (D i) (G j) - dMat (D j) (G i) + G i * G j - G j * G i

def cov (i : I) (M : Block A) :=
  dMat (D i) M + G i * M - M * G i

theorem bianchi (hD : Commuting D) (i j k : I) :
    cov D G i (field D G j k) + cov D G k (field D G i j) =
      cov D G j (field D G i k) := by
  simp only [field,cov,dMat_add,dMat_sub,dMat_mul]
  have swap (a b : I) (M : Block A) :
      dMat (D a) (dMat (D b) M) = dMat (D b) (dMat (D a) M) := by
    ext r s
    exact hD a b _
  rw [swap i j,swap i k,swap j k]
  noncomm_ring

def spatial {B : Type*} (F : I → B) (i : Fin 4) := F i.succ

def fourForm (H : I → I → I → I → A) (a b c d : I) :=
  2 * (H a b c d - H a c b d + H a d b c)

def flux (H : I → I → I → I → A) : Fin 4 → A :=
  ![fourForm H 0 2 3 4,-fourForm H 0 1 3 4,fourForm H 0 1 2 4,-fourForm H 0 1 2 3]

def div (J : Fin 4 → A) := ∑ i, spatial D i (J i)

theorem closed (H : I → I → I → I → A) (B : I → I → I → I → I → A)
    (der : ∀ i j k l m, D i (H j k l m) = B i j k l m + B i l m j k)
    (cyc : ∀ i j k l m, B i j k l m + B k i j l m = B j i k l m) :
    D 0 (fourForm H 1 2 3 4) = div D (flux H) := by
  have two (i : I) : D i 2 = 0 := by
    rw [← map_ofNat (algebraMap ℝ A) 2,Derivation.map_algebraMap]
  simp [div,flux,Fin.sum_univ_four,fourForm,spatial,Derivation.leibniz,two,der]
  linear_combination 2 * (cyc 0 1 2 3 4 - cyc 0 1 3 2 4 + cyc 0 1 4 2 3 +
    cyc 0 2 3 1 4 - cyc 0 2 4 1 3 + cyc 0 3 4 1 2 - cyc 1 2 3 0 4 +
    cyc 1 2 4 0 3 - cyc 1 3 4 0 2 + cyc 2 3 4 0 1)

variable (P : Block A → Block A → A)

def paired (i j k l : I) := P (field D G i j) (field D G k l)

theorem transgression (hD : Commuting D)
    (add : ∀ X Y Z, P (X+Y) Z = P X Z + P Y Z)
    (der : ∀ i j k l m, D i (paired D G P j k l m) =
      P (cov D G i (field D G j k)) (field D G l m) +
      P (cov D G i (field D G l m)) (field D G j k)) :
    D 0 (fourForm (paired D G P) 1 2 3 4) = div D (flux (paired D G P)) := by
  apply closed D _ (fun i j k l m => P (cov D G i (field D G j k)) (field D G l m)) der
  intro i j k l m
  rw [← add,bianchi D G hD]

def tracePair (X Y : Block A) := (X*Y).trace

theorem trace_rule (i : I) (X Y : Block A) :
    D i (tracePair X Y) = tracePair (cov D G i X) Y + tracePair (cov D G i Y) X := by
  have h : cov D G i X * Y + X * cov D G i Y =
      dMat (D i) (X*Y) + G i * (X*Y) - (X*Y) * G i := by
    rw [cov,cov,dMat_mul]
    noncomm_ring
  rw [tracePair,tracePair,tracePair,trace_mul_comm _ X,← trace_add,h,
    trace_sub,trace_add,trace_mul_comm (G i),add_sub_cancel_right,map_trace]

def pontryagin := fourForm (paired D G tracePair) 1 2 3 4

theorem pontryagin_variation (hD : Commuting D) :
    D 0 (pontryagin D G) = div D (flux (paired D G tracePair)) := by
  refine transgression D G tracePair hD ?_ (fun i _ _ _ _ => trace_rule D G i _ _)
  intro X Y Z
  rw [tracePair,add_mul,trace_add]
  rfl

end
end FromAxioms.CharacteristicForm
