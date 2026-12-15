import FromAxioms.AdSSymmetry
import FromAxioms.Holography

/-!
# Independent tests of the boundary theory in three bulk dimensions

Matching a single positive-mass nonrotating BTZ entropy fixes the same
central charge as the Ward identity. Nonzero charge forbids every
nontrivial finite-dimensional linear realization of the exact mode
brackets. With a vacuum, explicit descendants already form an infinite
independent family. The arguments use the brackets on the common domain
and make no assertion of a bulk to boundary equivalence.
-/
namespace FromAxioms.BoundaryTower
open AdSSymmetry AdSBoundary Holography Real
noncomputable section

def Ward (L G c : ℝ) :=
  ∀ X T : Field, Chiral 1 X → Chiral 1 T →
    (L / (8 * G)) • coadjoint D X T = ward c X ((L / (4 * G)) • T)

def Match (L G M c : ℝ) :=
  2 * π * (L * √(8*G*M)) / (4*G) = 2 * (2 * π * √(c * (M*L/2) / 6))

theorem cardy_iff {L G M : ℝ} (hl : 0 < L) (hg : 0 < G) (hm : 0 < M) (c : ℝ) :
    Match L G M c ↔ Ward L G c := by
  rw [Ward,central_charge,Match,btz_entropy_eq_cardy L G M hl hg]
  constructor
  · intro he
    have hs := mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
      (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
    have hb : 0 < brownHenneaux L G := by unfold brownHenneaux; positivity
    have hx : 0 < √(c*(M*L/2)/6) := hs ▸ Real.sqrt_pos.mpr (by positivity)
    have hh := congrArg (fun x : ℝ => x^2) hs
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (Real.sqrt_pos.mp hx).le] at hh
    exact mul_right_cancel₀ (show M*L/2 ≠ 0 by positivity)
      ((div_left_inj' (by norm_num : (6:ℝ) ≠ 0)).mp hh.symm)
  · rintro rfl
    rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def Brackets (A : ℤ → Module.End ℝ V) (c : ℝ) :=
  ∀ m n : ℤ, ∀ v, A m (A n v) - A n (A m v) =
    ((m:ℝ) - n) • A (m+n) v +
      (if m+n = 0 then (c/12 * ((m:ℝ)^3-m)) • v else 0)

theorem finite [FiniteDimensional ℝ V] [Nontrivial V] {A : ℤ → Module.End ℝ V}
    {c : ℝ} (h : Brackets A c) : c = 0 := by
  have he (m : ℤ) : A m * A (-m) - A (-m) * A m =
      (2*(m:ℝ)) • A 0 + (c/12 * ((m:ℝ)^3-m)) • (1 : Module.End ℝ V) := by
    ext x
    simpa [two_mul,sub_eq_add_neg] using h m (-m) x
  have ht (m : ℤ) : (0:ℝ) = 2 * m * LinearMap.trace ℝ V (A 0) +
      c/12 * ((m:ℝ)^3-m) * Module.finrank ℝ V := by
    simpa only [map_sub,map_add,map_smul,LinearMap.trace_one,
      LinearMap.trace_mul_comm ℝ (A m) (A (-m)),sub_self,smul_eq_mul] using
        congrArg (LinearMap.trace ℝ V) (he m)
  have hn : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne'
  apply (mul_eq_zero.mp (show c * (Module.finrank ℝ V : ℝ) = 0 from ?_)).resolve_right hn
  have h₁ := ht 1
  have h₂ := ht 2
  norm_num at h₁ h₂
  linarith

theorem tower {A : ℤ → Module.End ℝ V} {c : ℝ} (hc : 0 < c) (h : Brackets A c)
    {v : V} (hv : v ≠ 0) (vac : ∀ i, 0 ≤ i → A i v = 0) :
    LinearIndependent ℝ (fun i : ℕ => A (-(i+2 : ℤ)) v) := by
  apply Module.End.eigenvectors_linearIndependent' (A 0) (fun i : ℕ => ((i+2 : ℤ):ℝ))
    (by intro i j he; exact_mod_cast add_right_cancel (Int.cast_injective he))
  intro i
  let k : ℤ := i+2
  have hk : 1 < k := by unfold k; omega
  have h₀ : 0 ≤ k := by omega
  have h₁ : 1 < (k:ℝ) := by exact_mod_cast hk
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  constructor
  · have he := h 0 (-k) v
    rw [vac 0 le_rfl,map_zero,sub_zero,zero_add,if_neg (by omega),add_zero] at he
    simpa [k] using he
  · intro hz
    change A (-k) v = 0 at hz
    have he := h k (-k) v
    rw [hz,vac k h₀,map_zero,map_zero,sub_zero,add_neg_cancel,vac 0 le_rfl,
      smul_zero,zero_add,if_pos rfl] at he
    have hpos : 0 < (k:ℝ)^3 - k := by
      rw [show (k:ℝ)^3 - k = k*((k:ℝ)-1)*(k+1) by ring]
      have : 0 < (k:ℝ) - 1 := sub_pos.mpr h₁
      positivity
    exact (smul_ne_zero (show c/12 * ((k:ℝ)^3-k) ≠ 0 by positivity) hv) he.symm

theorem from_entropy {L G M c : ℝ} (hl : 0 < L) (hg : 0 < G) (hm : 0 < M)
    (hc : Match L G M c) {A : ℤ → Module.End ℝ V} (ha : Brackets A c)
    {v : V} (hv : v ≠ 0) (vac : ∀ i, 0 ≤ i → A i v = 0) :
    LinearIndependent ℝ (fun i : ℕ => A (-(i+2 : ℤ)) v) := by
  have he := (central_charge L G c).mp ((cardy_iff hl hg hm c).mp hc)
  exact tower (by rw [he,brownHenneaux]; positivity) ha hv vac

end
end FromAxioms.BoundaryTower
