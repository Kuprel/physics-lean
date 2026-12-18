import math.HyperbolicExistence

/-!
# The local energy current of a symmetric system

For the sign convention ∂ₜu = Aᵏ ∂ₖu + Bu + f the conserved current
in the constant homogeneous case has components (|u|², −uᵀAᵏu).
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {u f : Vector ι} {A : Coeff ι}

def Smooth (A : Coeff ι) := ∀ b i j, ContDiff ℝ ∞ (A.entry b i j)

def density (u : Vector ι) : Scalar := ∑ i, u i * u i

def quad (Q : ι → ι → Scalar) (u : Vector ι) : Scalar :=
  ∑ i, ∑ j, Q i j * u i * u j

def flux (A : Coeff ι) (u : Vector ι) (k : Index) := quad (A.entry (some k)) u

def remainder (A : Coeff ι) (u : Vector ι) : Scalar :=
  2 • quad (A.entry none) u - ∑ k,
    quad (fun i j => dir (axis k) (A.entry (some k) i j)) u

def loadTerm (u f : Vector ι) : Scalar := ∑ i, u i * f i

def HomogeneousAt (A : Coeff ι) (u : Vector ι) (p : Event) :=
  ∀ i, dir T (u i) p = spatial A u i p

theorem density_at (u : Vector ι) (p) : density u p = ∑ i, (u i p)^2 := by
  simp [density,Finset.sum_apply,sq]

theorem density_nonneg (u : Vector ι) (p) : 0 ≤ density u p := by
  rw [density_at]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem point_component (u : Vector ι) (p i) : (u i p)^2 ≤ density u p := by
  rw [density_at]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j p)) (Finset.mem_univ i)

theorem zero_density {p : Event} (h : density u p = 0) (i) : u i p = 0 := by
  nlinarith [point_component u p i]

theorem smooth_density (hu : ∀ i, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (density u) :=
  smooth_sum Finset.univ fun i => (hu i).mul (hu i)

theorem smooth_quad {Q : ι → ι → Scalar} (hq : ∀ i j, ContDiff ℝ ∞ (Q i j))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (quad Q u) :=
  smooth_sum Finset.univ fun i => smooth_sum Finset.univ fun j =>
    ((hq i j).mul (hu i)).mul (hu j)

theorem smooth_flux (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (k) :
    ContDiff ℝ ∞ (flux A u k) := smooth_quad (ha _) hu

theorem density_rate (hu : ∀ i, ContDiff ℝ ∞ (u i)) (p : Event) :
    dir T (density u) p = 2 * ∑ i, u i p * dir T (u i) p := by
  have hs (i) : ContDiff ℝ ∞ (u i * u i) := (hu i).mul (hu i)
  rw [density,dir_sum _ hs,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dir_product (hu i) (hu i)]
  ring

theorem flux_rate (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (k) (p : Event) :
    dir (axis k) (flux A u k) p =
    quad (fun i j => dir (axis k) (A.entry (some k) i j)) u p +
      2 * ∑ i, ∑ j, u i p * (A.entry (some k) i j p * dir (axis k) (u j) p) := by
  let Q := A.entry (some k)
  have hs (i j) : ContDiff ℝ ∞ (Q i j * u i * u j) :=
    ((ha _ i j).mul (hu i)).mul (hu j)
  have d (i j) : dir (axis k) (Q i j * u i * u j) p =
      dir (axis k) (Q i j) p * u i p * u j p +
      (u i p * (Q i j p * dir (axis k) (u j) p) +
       u j p * (Q j i p * dir (axis k) (u i) p)) := by
    rw [dir_product (f:=Q i j*u i) ((ha _ i j).mul (hu i)) (hu j),
      dir_product (ha _ i j) (hu i),Pi.mul_apply,show Q j i = Q i j from A.symm ..]
    ring
  change dir _ (quad Q u) p = _
  unfold quad
  rw [dir_sum _ (fun i => smooth_sum Finset.univ (hs i))]
  simp only [dir_sum Finset.univ (hs _),Finset.sum_apply,d,Pi.mul_apply,
    Finset.sum_add_distrib,Q,two_mul]
  congr 2
  exact Finset.sum_comm

theorem spatial_split (A : Coeff ι) (u : Vector ι) (p : Event) :
    (∑ i, u i p * spatial A u i p) =
    quad (A.entry none) u p +
      ∑ k, ∑ i, ∑ j, u i p * (A.entry (some k) i j p * dir (axis k) (u j) p) := by
  simp only [spatial,action,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm,Fintype.sum_option]
  congr 1
  simp only [quad,Finset.sum_apply,Pi.mul_apply,first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem balance (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (p : Event)
    (he : ∀ i, dir T (u i) p = spatial A u i p + f i p) :
    dir T (density u) p - (∑ k, dir (axis k) (flux A u k) p) =
      remainder A u p + 2 * loadTerm u f p := by
  rw [density_rate hu]
  simp only [he,mul_add,Finset.sum_add_distrib,spatial_split,flux_rate ha hu,
    remainder,Pi.sub_apply,two_smul,Pi.add_apply,Finset.sum_apply,loadTerm,Pi.mul_apply,
    ← Finset.mul_sum]
  ring

theorem homogeneous_balance (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i)) {p : Event}
    (he : HomogeneousAt A u p) :
    dir T (density u) p - (∑ k, dir (axis k) (flux A u k) p) = remainder A u p := by
  simpa [loadTerm] using balance (f:=0) ha hu p (fun i => by simp [he i])


end
end Theory.Hyperbolic
