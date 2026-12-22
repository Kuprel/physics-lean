import math.BulkPackets

/-!
# Centered products of distinct forward scalar fields

The transfer estimate starts with powers of nonnegative smearings.
Extract the term linear in a new smearing, testing against an arbitrary
algebraic functional vanishing on the subspace. This polarization
argument only needs nonnegative perturbations of the original source.
-/
namespace Theory.FieldProducts
open QuarticLattice BulkState BulkCorrelations BulkDistribution
open PositiveTime ScalarTransfer BulkPackets Filter Finset

noncomputable section
section
variable {E : Type} [CommRing E] [Algebra ℝ E]

private theorem slope (L : E →ₗ[ℝ] ℝ) (x y : E) (n : ℕ) (w : E) :
    HasDerivAt (fun s : ℝ => L (w*(x+s • y)^n)) ((n:ℝ)*L (w*y*x^(n-1))) 0 := by
  induction n generalizing w with
  | zero => simpa using hasDerivAt_const (0:ℝ) (L w)
  | succ n ih =>
    have e (s : ℝ) : L (w*(x+s • y)^(n+1)) =
        L (w*x*(x+s • y)^n) + s*L (w*y*(x+s • y)^n) := by
      rw [pow_succ',← mul_assoc,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        map_add,map_smul,smul_eq_mul]
    simp_rw [e]
    have h := (ih (w*x)).add ((hasDerivAt_id' (0:ℝ)).mul (ih (w*y)))
    simp only [Pi.add_def,Pi.mul_def,zero_smul,add_zero,one_mul,zero_mul] at h
    convert h using 1 <;> try rfl
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one,Nat.succ_sub_one,pow_succ,
        show w*x*y*x^k = w*y*(x^k*x) by ring]
      push_cast
      ring

theorem extract (S : Submodule ℝ E) (w x y : E) (k : ℕ)
    (p : ∀ s : ℝ, 0 ≤ s → w*(x+s • y)^(k+1) ∈ S) : w*y*x^k ∈ S := by
  by_contra bad
  obtain ⟨L,q,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have z : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) ((↑(k+1:ℕ):ℝ)*L (w*y*x^k)) (Set.Ici 0) 0 := by
    have a (s : ℝ) (hs : 0 ≤ s) : 0 = L (w*(x+s • y)^(k+1)) := by
      have v : L (w*(x+s • y)^(k+1)) ∈ S.map L := ⟨_,p s hs,rfl⟩
      rw [h,Submodule.mem_bot] at v
      exact v.symm
    exact (slope L x y (k+1) w).hasDerivWithinAt.congr (fun s hs => a s hs) (a 0 le_rfl)
  have e := (z.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((hasDerivWithinAt_const (0:ℝ) (Set.Ici 0) (0:ℝ)).derivWithin (uniqueDiffWithinAt_Ici _))
  exact q ((mul_eq_zero.mp e).resolve_left (by positivity))
end

variable {I : Type} {f : I → Test}

open BulkSymmetry ForwardShift
open scoped InnerProductSpace
open Topology

open PlaneReflection (reflect)

structure Packet where
  length : ℕ
  f : Fin length → Test
  slab : ∀ i, Slab (f i)

end
end Theory.FieldProducts
