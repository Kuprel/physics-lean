import math.ScalarSector
import math.TowerDictionary

/-!
# A conditional finite-rank comparison of states

Impose the one-particle bound k ≤ n on the free scalar sector.
This is an extra restriction. No upper bound on the total energy
or on the occupation of an allowed mode is imposed.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.TraceBasis
open BosonLevels
open Finsupp (single)

def allowed (n : ℕ) (i : Label) := k i ≤ n
abbrev Capped (n : ℕ) := sector (allowed n)
def cappedTime (n : ℕ) := sectorFlow (allowed n)

def finiteModes (n : ℕ) : Mode n ↪ Label :=
  ⟨fun j => primary j.val,fun _ _ e => Fin.ext (primary_injective e)⟩

theorem cap_cover (n : ℕ) : Covers (P := allowed n) (finiteModes n) := by
  intro i
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨⟨j.val,rfl⟩,?_⟩
    change k (primary j.val) ≤ n
    rw [primary_k]
    have := j.isLt
    omega
  · rintro ⟨⟨j,rfl⟩,h⟩
    rw [allowed,primary_k] at h
    exact ⟨⟨j,by omega⟩,rfl⟩

def fromCounts (n : ℕ) : TowerSpace n ≃ₗᵢ[ℂ] Capped n := unitaryFor (finiteModes n) (cap_cover n)

theorem counted_time {n : ℕ} (t : ℝ) (x : TowerSpace n) :
    fromCounts n ((towerFlow n).U t x) = (cappedTime n).U t (fromCounts n x) :=
  sector_time (finiteModes n) (cap_cover n) size (fun i => primary_energy i.val) t x

theorem counted_empty (n : ℕ) : fromCounts n (basis 0) = vacuum (allowed n) :=
  sector_vacuum (finiteModes n) (cap_cover n)

theorem counted_one {n : ℕ} (j : Mode n) :
    (fromCounts n (basis (oneMode j))).val = basis (single (primary j.val) 1) :=
  include_particle (finiteModes n) j

def oneBulk (n : ℕ) : Option (Mode n) → Capped n
  | none => vacuum (allowed n)
  | some j => ⟨basis (single (primary j.val) 1),by
      rw [← counted_one]
      exact Subtype.property _⟩

variable {n : ℕ} [NeZero n]

def toMatrix (n : ℕ) [NeZero n] : Capped n ≃ₗᵢ[ℂ] MatrixSpace n :=
  (fromCounts n).symm.trans (fromTower n)

theorem compare_time (t : ℝ) (x : Capped n) :
    toMatrix n ((cappedTime n).U t x) = (matrixFlow n).U t (toMatrix n x) := by
  obtain ⟨v,rfl⟩ := (fromCounts n).surjective x
  rw [← counted_time,toMatrix]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,tower_time]

theorem compare_vacuum (n : ℕ) [NeZero n] : toMatrix n (vacuum (allowed n)) = empty n := by
  rw [← counted_empty,toMatrix,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,on_empty]

theorem compare_single (j : Option (Mode n)) : toMatrix n (oneBulk n j) = oneTrace n j := by
  cases j with
  | none => exact compare_vacuum n
  | some j =>
    have e : oneBulk n (some j) = fromCounts n (basis (oneMode j)) := Subtype.ext (counted_one j).symm
    rw [e,toMatrix,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,on_single]
    rfl

end
end Theory.KaluzaKlein
