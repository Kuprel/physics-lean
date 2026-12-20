import math.ChiralKernel
import math.ScalarTower

/-!
# A one-particle vector for each interior point

The coefficients are the normalized s waves at the point. The
closed form of their inner product follows by summing all modes in
the actual one-particle subspace of the scalar Fock space.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open DiagonalEnergy OccupationEmbedding
open scoped InnerProductSpace ComplexConjugate

theorem summable_coeff (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j => ‖component N z j‖^2) := by
  have a := (two_points N hz hz).mapL Complex.reCLM
  apply a.summable.congr
  intro j
  change (conj (component N z j) * component N z j).re = _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def coefficients (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : Space ℕ :=
  ⟨component N z,(FockSlices.square _).mpr (summable_coeff N hz)⟩

theorem coefficient_inner (N : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ⟪coefficients N hz,coefficients N hw⟫_ℂ = radialKernel N (conj z*w) := by
  apply (lp.hasSum_inner (coefficients N hz) (coefficients N hw)).unique
  apply (two_points N hz hw).congr_fun
  intro j
  rw [RCLike.inner_apply']
  rfl

def oneIndex : ℕ ↪ Occupation :=
  ⟨fun j => Finsupp.single (primary j) 1,(Finsupp.single_left_injective one_ne_zero).comp
    primary_injective⟩

def packet (N : ℕ) {p : Point} (hp : Inside p) : Fock :=
  embed oneIndex (coefficients N (inside_disk hp))

theorem packet_at (N j : ℕ) {p : Point} (hp : Inside p) :
    packet N hp (oneIndex j) = (scale N (j+2):ℂ) * scalar (primary j) p := by
  rw [packet,embed_apply,hit,profile j hp]
  rfl

theorem packet_fixed (N : ℕ) {p : Point} (hp : Inside p) : fixed (packet N hp) := by
  rw [fixed_iff_support]
  intro x hx i hi
  obtain ⟨j,rfl⟩ := (OccupationEmbedding.range oneIndex (packet N hp)).mp ⟨_,rfl⟩ x hx
  have e : i = primary j := by simpa [oneIndex] using hi
  exact ⟨j,e.symm⟩

theorem fock_kernel (N : ℕ) {p q : Point} (hp : Inside p) (hq : Inside q) :
    ⟪packet N hp,packet N hq⟫_ℂ = radialKernel N (conj (disk p)*disk q) := by
  rw [packet,packet,LinearIsometry.inner_map_map]
  exact coefficient_inner _ _ _

end
end Theory.KaluzaKlein
