import FromAxioms.GordonCurrent

/-!
# Reduction of parity-even vector covariants

At fixed external momenta allow arbitrary scalar coefficients, Clifford
words in the two momenta, and one insertion of the test vector (by
slash or scalar contraction). This is the parity-even sector without
extra background vectors. Moving the incoming slash to the right and
the outgoing slash to the left leaves three covariants on shell.
-/
namespace FromAxioms.FormFactor
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

abbrev Current := Four → SpinMatrix

inductive Vector (p k : Four) : Current → Prop
  | gamma : Vector p k G
  | first : Vector p k (fun a => g p a • (1 : SpinMatrix))
  | second : Vector p k (fun a => g k a • (1 : SpinMatrix))
  | add {M N} : Vector p k M → Vector p k N → Vector p k (fun a => M a + N a)
  | scale (z : ℂ) {M} : Vector p k M → Vector p k (fun a => z • M a)
  | leftP {M} : Vector p k M → Vector p k (fun a => G p * M a)
  | leftK {M} : Vector p k M → Vector p k (fun a => G k * M a)

variable {m : ℝ} {p k : Four} {M N : Current}

/-- Closure under right multiplication too, so the insertion can
occur anywhere along a word. -/
theorem Vector.append (h : Vector p k M) {t : Four} (ht : t = p ∨ t = k) :
    Vector p k (fun a => M a * G t) := by
  have l {F} (hf : Vector p k F) : Vector p k (fun a => G t * F a) := by
    rcases ht with rfl|rfl
    · exact .leftP hf
    · exact .leftK hf
  induction h with
  | gamma =>
    have hb : Vector p k (fun a => g t a • (1 : SpinMatrix)) := by
      rcases ht with rfl|rfl
      · exact .first
      · exact .second
    have he (a : Four) : G a * G t = (2:ℂ) • (g t a • (1:SpinMatrix)) + (-1:ℂ) • (G t * G a) := by
      rw [smul_smul,neg_one_smul,← sub_eq_add_neg]
      exact eq_sub_of_add_eq' (clifford t a)
    simp_rw [he]
    exact .add (.scale 2 hb) (.scale (-1) (l .gamma))
  | first => simpa using l .first
  | second => simpa using l .second
  | add _ _ ih jh => simp only [add_mul]; exact .add ih jh
  | scale z _ ih => simp only [Matrix.smul_mul]; exact .scale z ih
  | leftP _ ih => simp only [mul_assoc]; exact .leftP ih
  | leftK _ ih => simp only [mul_assoc]; exact .leftK ih

def Reduced (m : ℝ) (p k : Four) (M : Current) :=
  ∃ A B C : ℂ, ∀ u v, External m p k u v → ∀ a,
    sandwich u v (M a) = A * J a u v + (B*g p a + C*g k a)*S u v

theorem Reduced.scale (z : ℂ) (h : Reduced m p k M) :
    Reduced m p k (fun a => z • M a) := by
  obtain ⟨A,B,C,h⟩ := h
  exact ⟨z*A,z*B,z*C,fun u v he a => by rw [scalar,h u v he]; ring⟩

theorem Reduced.add (h : Reduced m p k M) (t : Reduced m p k N) :
    Reduced m p k (fun a => M a + N a) := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨D,E,F,t⟩ := t
  exact ⟨A+D,B+E,C+F,fun u v he a => by
    rw [sandwich_add,h u v he,t u v he]; ring⟩

theorem Reduced.replace (h : Reduced m p k M)
    (t : ∀ u v, External m p k u v → ∀ a, sandwich u v (N a) = sandwich u v (M a)) :
    Reduced m p k N := by
  obtain ⟨A,B,C,h⟩ := h
  exact ⟨A,B,C,fun u v he a => (t u v he a).trans (h u v he a)⟩


theorem reduce (m : ℝ) (h : Vector p k M) :
    Reduced m p k M ∧ Reduced m p k (fun a => G p * M a) := by
  induction h with
  | gamma =>
    refine ⟨⟨1,0,0,fun u v _ a => by simp [J]⟩,⟨-m,2,0,?_⟩⟩
    intro u v he a
    dsimp only
    rw [shift,sandwich_sub,scalar,he.incoming,J,S]
    ring
  | first =>
    refine ⟨⟨0,1,0,fun u v _ a => by rw [scalar]; simp [S]⟩,⟨0,m,0,?_⟩⟩
    intro u v he a
    dsimp only
    rw [Matrix.mul_smul,mul_one,scalar,← one_mul (G p),he.incoming,S]
    ring
  | second =>
    refine ⟨⟨0,0,1,fun u v _ a => by rw [scalar]; simp [S]⟩,⟨0,0,m,?_⟩⟩
    intro u v he a
    dsimp only
    rw [Matrix.mul_smul,mul_one,scalar,← one_mul (G p),he.incoming,S]
    ring
  | add _ _ ih jh =>
    simp only [mul_add]
    exact ⟨ih.1.add jh.1, ih.2.add jh.2⟩
  | scale z _ ih =>
    simp only [Matrix.mul_smul]
    exact ⟨ih.1.scale z,ih.2.scale z⟩
  | leftP _ ih =>
    simp only [← mul_assoc,square,Matrix.smul_mul,one_mul]
    exact ⟨ih.2,ih.1.scale _⟩
  | leftK _ ih =>
    refine ⟨(ih.1.scale m).replace ?_,
      ((ih.1.scale (2*g p k)).add (ih.2.scale (-m))).replace ?_⟩
    · intro u v he a
      rw [he.outgoing,scalar]
    · intro u v he a
      rw [← mul_assoc,shift p k,sub_mul,Matrix.smul_mul,one_mul,mul_assoc,sandwich_sub,
        he.outgoing,sandwich_add,scalar,scalar]
      ring


end
end FromAxioms.FormFactor
