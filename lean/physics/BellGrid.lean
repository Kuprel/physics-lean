import math.BellGrid
import physics.GrothendieckThree

/-!
# Reducing all finite spin experiments to one rational grid

Rounding toward zero keeps each vector in the unit ball. Rounding the two
settings changes a normalized Bell score by at most 6/N, independently of
the number of settings. This independence is essential for a bound on K.
-/
namespace Theory.BellGrid
open GrothendieckThree

noncomputable section
variable {N m n : ℕ}

theorem grid_le {F : Table (size N) (size N) →ₗ[ℝ] ℝ} (hf : Valid F) :
    F (realGram N) ≤ K := by
  choose a r hr he using fun i => radial _ (in_ball N i)
  let G : Table (size N) (size N) →ₗ[ℝ] ℝ := {
    toFun := fun X => F (fun i j => (r i * r j) * X i j)
    map_add' := by intro X Y; rw [← map_add]; congr 1; ext; simp [mul_add]
    map_smul' := by intro c X; rw [← map_smul]; congr 1; ext; simp [mul_left_comm] }
  have hb (s : Fin (size N) → Bool) (i) : |r i * bit (s i)| ≤ 1 := by
    rw [abs_mul]
    cases s i <;> simpa [bit] using hr i
  have hg : Valid G := by
    intro s
    have h := box hf _ _ (hb s.1) (hb s.2)
    convert h using 1
    change F _ = _
    congr 1
    ext
    simp [vertex,product]
    ring
  refine le_csSup scores_bounded ⟨_,_,a,a,G,hg,?_⟩
  change F _ = _
  congr 1
  ext i j
  simp only [dots,realGram,gram,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum,he]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem reduce (hN : 0 < N) {C : ℝ}
    (H : ∀ F : Table (size N) (size N) →ₗ[ℝ] ℝ, Valid F → F (realGram N) ≤ C) :
    K ≤ C + 6/N := by
  refine csSup_le ⟨_,one_score⟩ ?_
  rintro _ ⟨m,n,a,b,F,hf,rfl⟩
  choose p hp using fun i => near hN (a i)
  choose q hq using fun j => near hN (b j)
  let G : Table (size N) (size N) →ₗ[ℝ] ℝ := {
    toFun := fun X => F (fun i j => X (p i) (q j))
    map_add' := fun X Y => map_add F _ _
    map_smul' := fun c X => map_smul F _ _ }
  have hg : Valid G := fun s => hf (s.1 ∘ p,s.2 ∘ q)
  let D := fun k => product (fun i => (a i).val k) (fun j => (b j).val k)
  let E := fun k => product (fun i => (point N (p i) k : ℝ)) (fun j => (point N (q j) k : ℝ))
  have hd : dots a b = ∑ k, D k := by ext; simp [D,dots,product,Finset.sum_apply]
  have he : G (realGram N) = F (∑ k, E k) := by
    change F _ = _
    congr 1
    ext
    simp [E,realGram,gram,product,Finset.sum_apply]
  have h := H G hg
  rw [he,map_sum] at h
  rw [hd,map_sum]
  calc
    _ ≤ ∑ k, (F (E k) + 2/N) := Finset.sum_le_sum fun k _ =>
      error_product hf hN _ _ _ _ (fun i => hp i k) (fun j => hq j k)
        (fun i => short N (p i) k) (fun j => coordinate (b j) k)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      exact add_le_add h (by apply le_of_eq; ring)

end
end Theory.BellGrid
