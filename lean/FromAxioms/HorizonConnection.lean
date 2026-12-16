import FromAxioms.TransportedCut

/-!
# Optical equations of the horizon flow

The two connecting fields are derivatives with respect to initial
coordinates on the cut. In a parallel orthonormal screen they have
the components computed from the differential of the flow. The
connection acts on smooth fields. Only its torsion, metric and
curvature identities on these fields enter the proof.
-/
namespace FromAxioms.HorizonCuts
open Matrix Raychaudhuri Set
noncomputable section

structure OpticalData (F : SmoothFlow) (E : Type*) [AddCommGroup E] where
  k : E
  X : Fin 2 → E
  D : E → E → E
  pair : E → E → ℝ
  coord : E → ℝ → Transverse
  K : ℝ → Screen
  connect : ∀ t i j, coord (X j) t i = F.J t i j
  parallel : ∀ t, 0 ≤ t → ∀ Y i, HasDerivAt (fun s => coord Y s i) (coord (D k Y) t i) t
  sub : ∀ Y Z t, coord (Y - Z) t = coord Y t - coord Z t
  zero : ∀ Y, D Y 0 = 0
  affine : D k k = 0
  transport : ∀ i, D k (X i) = D (X i) k
  torsion : ∀ i j, D (X i) (X j) = D (X j) (X i)
  /-- Differentiate the initial orthogonality along the cut. -/
  compatibility : ∀ i j, pair (D (X i) k) (X j) + pair k (D (X i) (X j)) = 0
  orthonormal : ∀ i j, pair (D k (X i)) (X j) = coord (D k (X i)) 0 j
  curvature : ∀ t, 0 ≤ t → ∀ j, coord (D (X j) (D k k) - D k (D (X j) k)) t =
    K t *ᵥ coord (X j) t
  symmetry : ∀ t, 0 ≤ t → (K t).IsSymm

namespace OpticalData
variable {F : SmoothFlow} {E : Type*} [AddCommGroup E] (G : OpticalData F E)

def V (t : ℝ) : Screen := Matrix.of fun i j => G.coord (G.D G.k (G.X j)) t i

theorem normal : (G.V 0).IsSymm := by
  ext i j
  simp only [V,transpose_apply,Matrix.of_apply,← G.orthonormal]
  rw [G.transport,G.transport]
  have h := G.compatibility i j
  rw [G.torsion i j] at h
  linarith only [h,G.compatibility j i]

theorem deviation {t : ℝ} (ht : 0 ≤ t) : Deviation F.J G.V G.K t := by
  constructor
  · rw [hasDerivAt_matrix_iff]
    intro i j
    simpa only [G.connect,V,Matrix.of_apply] using G.parallel t ht (G.X j) i
  rw [hasDerivAt_matrix_iff]
  intro i j
  have h := G.curvature t ht j
  have hz : G.coord 0 t = 0 := by simpa using G.sub 0 0 t
  rw [G.affine,G.zero,← G.transport,G.sub,hz,zero_sub] at h
  have he := congrFun h i
  simp only [Pi.neg_apply,Matrix.mulVec,dotProduct,G.connect] at he
  simp only [V,Matrix.of_apply,Matrix.neg_apply,Matrix.mul_apply,← he,neg_neg]
  exact G.parallel t ht (G.D G.k (G.X j)) i

include G in
theorem positive (s : ℝ) (hs : 0 ≤ s) : 0 < (F.J s).det := by
  have cd : Continuous (fun A : Screen => A.det) := continuous_id.matrix_det
  have hc : ContinuousOn (fun t => (F.J t).det) (Icc 0 s) := by
    intro t ht
    exact (cd.continuousAt.comp (Raychaudhuri.continuousAt_of_hasDerivAt
      (G.deviation ht.1).velocity)).continuousWithinAt
  by_contra! e
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hs hc
    (show (0:ℝ) ∈ Icc (F.J s).det (F.J 0).det from ⟨e,by simp [F.initial]⟩)
  exact F.nonsingular ht.1 hz

def generator (ric : ∀ t, 0 ≤ t → 0 ≤ (G.K t).trace) : Generator :=
  ⟨F.J,G.V,G.K,fun _ ht => G.deviation ht,G.positive,
    fun t ht => twist_free ht (fun _ hs => G.deviation hs.1)
      (fun u hs => G.symmetry u hs.1) (by simpa [F.initial] using G.normal),ric⟩

theorem compare (ric : ∀ t, 0 ≤ t → 0 ≤ (G.K t).trace)
    {a b : Transverse → ℝ} (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (ht : 0 ≤ a 0) (hab : a 0 ≤ b 0) :
    Real.sqrt (F.induced a).det ≤ Real.sqrt (F.induced b).det := by
  rw [F.area_element ha ht,F.area_element hb (ht.trans hab),
    abs_of_pos (G.positive _ ht),abs_of_pos (G.positive _ (ht.trans hab))]
  exact (G.generator ric).area ht (ht.trans hab) hab
end OpticalData
end
end FromAxioms.HorizonCuts
