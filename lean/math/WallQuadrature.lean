import math.WallIntegral

/-!
# Finite rational calculation of a conditional second moment

Two arrays of n⁴ rational entries suffice. They sample the density
and weighted observable on products with masked links. None of the
input arrays involves a conditional expectation or an integral.
-/
namespace Theory.WallQuadrature
set_option autoImplicit false
open MeasureTheory WilsonResampling WallMesh HaarEstimate WallEnvelope
open Filter

abbrev Array4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℚ

variable {n : ℕ} (M δ : ℚ) (B C : Array4 n)

def scale := (M^2+2*M)*(4*δ)

def table (i j : Fin n) :=
  envelope M (estimate δ (B i j)) (estimate δ (C i j))

def calculate := estimate (scale M δ) (table M δ B C)

noncomputable section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {M δ : ℚ} {B C : Array4 n} {A : Set I} {u : Fin n → I → G}
  {D f : C(I → G,ℝ)}

def Samples (A : Set I) (u : Fin n → I → G) (δ : ℚ) (f : C(I → G,ℝ)) (B : Array4 n) :=
  ∀ i j, HaarGrid.Table (inner A f (u i*u j)) u δ (B i j)

theorem samples_exist (d : 0 < δ) (A : Set I) (u : Fin n → I → G) (f : C(I → G,ℝ)) :
    ∃ B, Samples A u δ f B := by
  choose B h using fun i j => HaarGrid.table_exists d (inner A f (u i*u j)) u
  exact ⟨B,h⟩

def Valid (A : Set I) (u : Fin n → I → G) (δ : ℚ)
    (D f : C(I → G,ℝ)) (B C : Array4 n) :=
  Good D (D*f) A u δ ∧ Samples A u δ D B ∧ Samples A u δ (D*f) C

theorem eventual {v : ℕ → I → G} (r : DenseRange v) (d : 0 < δ)
    (A : Set I) (D f : C(I → G,ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ B C, Valid A (fun i : Fin n => v i.val) δ D f B C := by
  filter_upwards [WallMesh.eventual r D (D*f) A (show 0 < (δ:ℝ) by exact_mod_cast d)] with n g
  obtain ⟨B,b⟩ := samples_exist d A (fun i : Fin n => v i.val) D
  obtain ⟨C,c⟩ := samples_exist d A (fun i : Fin n => v i.val) (D*f)
  exact ⟨B,C,g,b,c⟩

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] (d : 0 < δ)

include d in
theorem local_accuracy (s : Samples A u δ f B)
    (g : ∀ x, ∃ i, near f δ (mask A x) (mask A (u i))) (i j : Fin n) :
    |(estimate δ (B i j):ℝ) - prior μ A f (u i*u j)| ≤ 4*(δ:ℝ) :=
  accurate μ (WallMesh.covers g _) (s i j) d

variable (hd : ∀ x, 0 < D x) (p : 0 < M) (b : ∀ x, |f x| ≤ (M:ℝ))
  (h : Valid A u δ D f B C)
include d p b h hd

theorem grid_table :
    HaarGrid.Table (WallIntegral.component μ hd A f) u (scale M δ) (table M δ B C) := by
  intro i j
  have m := local_accuracy μ d h.2.1 (fun x => (h.1 x).imp fun _ w => w.2.2.1) i j
  have a := local_accuracy μ d h.2.2 (fun x => (h.1 x).imp fun _ w => w.2.2.2) i j
  have e : 0 < (M:ℝ) := by exact_mod_cast p
  rw [WallIntegral.point μ hd A e.le b,table,WallEnvelope.cast,scale]
  push_cast
  exact stable e.le (by positivity) m a

theorem error :
    let R := resample μ D hd A f
    |(calculate M δ B C:ℝ) - (∫ x, D x ∂μ) * mean μ D (R*R)| ≤ 4*(scale M δ:ℝ) := by
  have e : 0 < (M:ℝ) := by exact_mod_cast p
  have a : 0 < (δ:ℝ) := by exact_mod_cast d
  have k : Good D (D*f) A u (4*(δ:ℝ)) := by
    have j {g : C(I → G,ℝ)} {x y : I → G} (q : near g δ x y) :
        near g (4*(δ:ℝ)) x y := fun l r => (q l r).trans (by linarith)
    intro x
    obtain ⟨i,t,z,w,v⟩ := h.1 x
    exact ⟨i,j t,j z,j w,j v⟩
  have c : HaarGrid.Covers (WallIntegral.component μ hd A f) u (scale M δ) := by
    unfold scale
    push_cast
    exact WallIntegral.covers μ hd e.le b (by positivity) k
  dsimp only
  rw [← WallIntegral.average μ hd A f]
  exact accurate μ c (grid_table μ d hd p b h) (by unfold scale; positivity)

end
end Theory.WallQuadrature
