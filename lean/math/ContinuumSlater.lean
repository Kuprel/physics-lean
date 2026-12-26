import math.CoulombHartreeFock

/-!
# Slater determinant insertions for continuum Coulomb energy

The one-body term replaces a column of the occupied overlap matrix.
The two-body term extracts the mixed insertion for observations at x
and y. Expanding the resulting 2 × 2 minor and integrating gives the
direct and exchange integrals used in the variational proof.
-/
namespace Theory.CoulombKernel.Orbitals
open MeasureTheory Matrix OrbitalVariation
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Orbitals H)

def singleEnergy (A : H → H → ℂ) (u : ι → H) :=
  ∑ j, ((Matrix.of fun i k => ⟪u i,u k⟫_ℂ).updateCol j (fun i => A (u i) (u j))).det

theorem single_eq (A : H → H → ℂ) {u : ι → H} (hu : Orthonormal ℂ u) :
    singleEnergy A u = ∑ j, A (u j) (u j) := by
  have hg : (Matrix.of fun i k => ⟪u i,u k⟫_ℂ) = 1 := by
    ext i j
    exact orthonormal_iff_ite.mp hu i j
  rw [singleEnergy,hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Matrix.one_apply, mul_ite] using!
    Matrix.det_updateCol_sum (1 : Matrix ι ι ℂ) j (fun i => A (u i) (u j))

def overlap (u : ι → H) (p : Two) (a b : ℂ) :=
  (1 + (Matrix.of fun i j =>
    conj (P.φ (u i) p.1) * (a * P.φ (u j) p.1) +
    conj (P.φ (u i) p.2) * (b * P.φ (u j) p.2))).det

def kernel (u : ι → H) (x y : X) :=
  ∑ i, P.φ (u i) x * conj (P.φ (u i) y)

def mixed (u : ι → H) (p : Two) :=
  P.overlap u p 1 1 - P.overlap u p 1 0 - P.overlap u p 0 1 + P.overlap u p 0 0

theorem sylvester (u : ι → H) (p : Two) (a b : ℂ) :
    P.overlap u p a b =
    (1+a*P.kernel u p.1 p.1)*(1+b*P.kernel u p.2 p.2) -
      (a*P.kernel u p.1 p.2)*(b*P.kernel u p.2 p.1) := by
  let L : Matrix ι (Fin 2) ℂ := of fun i j =>
    if j = 0 then conj (P.φ (u i) p.1) else conj (P.φ (u i) p.2)
  let R : Matrix (Fin 2) ι ℂ := of fun i j =>
    if i = 0 then a * P.φ (u j) p.1 else b * P.φ (u j) p.2
  have he : P.overlap u p a b = (1+L*R).det := by
    unfold overlap
    congr 2
    ext i j
    simp [L,R,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he,det_one_add_mul_comm,Matrix.det_fin_two]
  simp [L,R,Matrix.mul_apply,kernel,Matrix.one_apply,mul_assoc,Finset.mul_sum]

theorem pair_density (u : ι → H) (p : Two) :
    P.mixed u p = ∑ i, ∑ j, (conj (P.product (u i) (u j) p) * P.product (u i) (u j) p -
      conj (P.product (u i) (u j) p) * P.product (u j) (u i) p) := by
  have h : P.mixed u p = P.kernel u p.1 p.1 * P.kernel u p.2 p.2 -
      P.kernel u p.2 p.1 * P.kernel u p.1 p.2 := by
    simp only [mixed,sylvester]
    ring
  rw [h]
  simp only [kernel,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [product,map_mul]
  ring

def slaterEnergy (A : H → H → ℂ) (u : ι → H) :=
  singleEnergy A u + (1/2:ℂ) * ∫ p, (weight p : ℂ) * P.mixed u p ∂volume.prod volume

theorem energy_eq (A : H → H → ℂ) {u : ι → H} (hu : Orthonormal ℂ u) :
    P.slaterEnergy A u = energy A P.coulomb u := by
  rw [slaterEnergy,single_eq A hu,P.direct_exchange]
  congr 2
  let f := fun i j p => (weight p : ℂ) * (conj (P.product (u i) (u j) p) *
    P.product (u i) (u j) p) - (weight p : ℂ) *
    (conj (P.product (u i) (u j) p) * P.product (u j) (u i) p)
  have hi (i j) : Integrable (f i j) (volume.prod volume) :=
    (P.four_point _ _ _ _).sub (P.four_point _ _ _ _)
  have he (p) : (weight p : ℂ) * P.mixed u p = ∑ i, ∑ j, f i j p := by
    simp only [pair_density, Finset.mul_sum,mul_sub,f]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_sub (P.four_point _ _ _ _) (P.four_point _ _ _ _)

theorem stationary_equations {A : H → H → ℂ} (ha : Herm A)
    (ho : ∀ x y, ⟪x,y⟫_ℂ = ∫ r, conj (P.φ x r) * P.φ y r)
    {u : ι → H} (hu : Orthonormal ℂ u) (stat : Stationary (P.slaterEnergy A) u) :
    ∃ L : Matrix ι ι ℂ, L.IsHermitian ∧ ∀ (i : ι) (v : H),
      A (u i) v + (∑ j, (P.matrixElement (u i) (u j) v (u j) -
        P.matrixElement (u i) (u j) (u j) v)) =
        ∑ j, (∫ r, conj (P.φ (u j) r) * P.φ v r) * L i j := by
  apply P.hartree_fock ha ho hu
  intro i z hz hn
  have h := stat i z hz hn
  simp_rw [fun t => P.energy_eq A (rotation hu i hz hn t)] at h
  exact h
end
end Theory.CoulombKernel.Orbitals
