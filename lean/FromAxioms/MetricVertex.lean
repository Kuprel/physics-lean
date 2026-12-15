import FromAxioms.TreeResponse

/-!
# The metric volume element in the scalar–graviton vertex

In inertial coordinates the relative inverse metric is 1 + 2gt η ε.
Its determinant contributes the inverse square root to the volume.
Differentiating that determinant gives the trace term. A traceless wave
therefore couples through the two differentiated scalar factors alone.
-/
namespace FromAxioms.MetricVertex
noncomputable section
open Matrix TreeResponse PremiseLinks QEDScattering

/-- A nonidentity permutation moves at least two indices. -/
private theorem another {α : Type*} {σ : Equiv.Perm α} (h : σ ≠ 1) (i : α) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! he
  apply h
  ext j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (he _ hi))
  · exact he j hj

theorem determinant_rate {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let f (σ : Equiv.Perm α) (i : α) (t : ℝ) := (1 + t • A) (σ i) i
  have h (σ : Equiv.Perm α) (i : α) :
      HasDerivAt (f σ i) (A (σ i) i) 0 := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0 : ℝ)).mul_const (A (σ i) i)).const_add
        ((1 : Matrix α α ℝ) (σ i) i))
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm α) _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h σ i)).const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℝ)))
  simp_rw [Matrix.det_apply']
  convert hd using 1 <;> try rfl
  rw [Finset.sum_eq_single (1 : Equiv.Perm α)]
  · have hone (j : α) : f 1 j 0 = 1 := by
      change (1 + (0 : ℝ) • A) j j = 1
      simp
    simp [hone, Matrix.trace]
  · intro σ _ hσ
    have he (i : α) : ∏ j ∈ Finset.univ.erase i, f σ j 0 = 0 := by
      obtain ⟨j,hj,hm⟩ := another hσ i
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      simp [f, Matrix.one_apply, hm]
    simp [he]
  · simp

abbrev Polarization := LinearMap.BilinForm ℝ Four

def raised (ε : Polarization) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Forces.eta i i * ε (Pi.single i 1) (Pi.single j 1)

def density (g : ℝ) (ε : Polarization) (t : ℝ) :=
  (Real.sqrt (1 + t • ((2 * g) • raised ε)).det)⁻¹

theorem volume_rate (g : ℝ) (ε : Polarization) :
    HasDerivAt (density g ε) (-(g * Soft.metricTrace ε)) 0 := by
  have h := ((determinant_rate ((2 * g) • raised ε)).sqrt (by simp)).inv (by simp)
  have he : (raised ε).trace = Soft.metricTrace ε := rfl
  rw [Matrix.trace_smul, he, smul_eq_mul] at h
  convert h using 1 <;> try rfl
  simp
  ring

theorem vertex (ε : Polarization) (hs : ∀ x y, ε x y = ε y x) (ht : Soft.metricTrace ε = 0)
    (g m : ℝ) (p p' : Four) :
    HasDerivAt (inMetric Forces.minkowski ε (density g ε) g m p p')
      (gravitonVertex g ε p p') 0 := by
  exact metric_scalar _ ε hs _ (by simp [density]) (by simpa [ht] using volume_rate g ε)
    g m p p'

theorem emitted (ε : Polarization) (hs : ∀ x y, ε x y = ε y x) (ht : Soft.metricTrace ε = 0)
    (g m : ℝ) (p q : Four) (hp : Forces.minkowski p p = -m^2) (hq : Forces.minkowski q q = 0)
    (hε : ∀ v, ε q v = 0) (hoff : Forces.minkowski (p+q) (p+q) + m^2 ≠ 0)
    {x : ℝ} (hx : (Forces.minkowski (p+q) (p+q) + m^2) * x = 1) :
    deriv (inMetric Forces.minkowski ε (density g ε) g m p (p+q)) 0 * x =
      g * (ε p p / Forces.minkowski p q) := by
  rw [(vertex ε hs ht g m p (p+q)).deriv, (inverse_scalar _ _ _ hoff x).mp hx]
  refine graviton_soft_factor_from_vertex _ ?_ _ hs p q m g hp hq hε
  intro a b
  rw [Forces.minkowski_apply, Forces.minkowski_apply]
  ring

end
end FromAxioms.MetricVertex
