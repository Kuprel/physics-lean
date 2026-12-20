import math.NullPacketScale
import math.ProbabilityWidths

/-!
# One calibrated timelike probe recovers the missing scale

For the same family of anti-de Sitter metrics, take one normal component
along a unit timelike geodesic. Its Gaussian overlap at a single fixed
frequency as a function of proper time determines the scalar curvature.
-/

namespace Theory.EinsteinGeometry.NullPacket.Radius
noncomputable section
open Matrix Curvature RayTransport RayBundle Raychaudhuri Filter Topology
open AntiDeSitter (ads adsInv smooth_inverse)
open JacobiEvolution (Tidal overlap overlap_eq)
open scoped Matrix.Norms.Operator Real

/-- The unit timelike and spacelike vectors are orthogonal. -/
def CalibratedPair (G : Mat) (u e : Pt) :=
  pair G u u = -1 ∧ pair G e e = 1 ∧ pair G e u = 0

theorem normal_curvature {G : Mat} {R : LightSheets.Tensor} {c : ℝ}
    (h : SpaceForm.Constant G R c) {u e : Pt} (a : CalibratedPair G u e) :
    tidalPair R u e e = -c := by
  rw [SpaceForm.pair_formula h,a.1,a.2.1,a.2.2]
  ring

variable {L : ℝ}

/-- One independent transverse component of the constant tidal tensor. -/
def clock (L : ℝ) : Tidal 1 :=
  ⟨fun _ => Matrix.of fun _ _ => 1/L^2,continuous_const,fun _ => rfl⟩

/-- A proper-time path with a parallel unit normal and the inferred
one-dimensional Jacobi coefficient, obtained from the chart equations. -/
theorem timelike_launch (l : L ≠ 0) (x : Pt) :
    let g := ads 3 L
    let q := adsInv 3 L
    ∃ γ : Path, pos γ 0 = x ∧ Moves g q (Rays.LC g q) γ ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        CalibratedPair (atPoint g (pos γ t)) (vel γ t) (frame γ 1 t) ∧
        tidalPair (rm g (Rays.LC g q) (pos γ t)) (vel γ t) (frame γ 1 t) (frame γ 1 t) =
          (clock L).K t 0 0 := by
  obtain ⟨δ,_,_,a,_,_⟩ := (common_launch l x).2
  let B := adapted (δ 0).2.1
  have b (i j : Fin 4) :
      pair (atPoint (ads 3 L) x) (B i) (B j) = Horizon.eta i j :=
    congrFun (congrFun a.orthonormal i) j
  obtain ⟨γ,init,m⟩ := local_solution (ads 3 L) (adsInv 3 L)
    (Rays.LC (ads 3 L) (adsInv 3 L)) x B
  have start : pos γ 0 = x := by rw [pos,init]; rfl
  refine ⟨γ,start,m,?_⟩
  filter_upwards [m.gram (leviCivita_compatible _ _ _ (symmetric L) (smooth_inverse 3 l))]
    with t gram
  have ct (i j : Fin 4) :
      pair (atPoint (ads 3 L) (pos γ t)) (frame γ i t) (frame γ j t) = Horizon.eta i j := by
    rw [gram,start,frame,frame,init]
    exact b i j
  have cal : CalibratedPair (atPoint (ads 3 L) (pos γ t)) (vel γ t) (frame γ 1 t) :=
    ⟨ct 0 0,ct 1 1,ct 1 0⟩
  refine ⟨cal,?_⟩
  rw [normal_curvature (curvature_form l _) cal]
  change -(-1 / L^2) = 1 / L^2
  ring

/-- A single frequency of a single proper-time history. -/
def signal (L t : ℝ) := overlap (clock L) 0 t 1

def readScalar (p : ℝ → ℝ) : ℝ :=
  12 * (deriv (deriv (fun t => -Real.log (p t) / π)) 0 / 2 - 1)

theorem scalar_from_signal (L : ℝ) : readScalar (signal L) = -12 / L^2 := by
  have width : (fun t => -Real.log (signal L t) / π) =
      fun t => ((clock L).width 0 t).trace := by
    funext t
    rw [signal,overlap_eq,Tidal.log_reading]
    simp [trace_fin_one,dotProduct,mulVec]
  have rate : deriv (fun t => ((clock L).width 0 t).trace) =
      fun t => ((clock L).cross 0 t + ((clock L).cross 0 t)ᵀ).trace :=
    funext fun u => (hasDerivAt_trace ((clock L).width_rate 0 u)).deriv
  have acc := hasDerivAt_trace ((clock L).width_acceleration 0 0)
  have e : deriv ((clock L).width 0) =
      fun t => (clock L).cross 0 t + ((clock L).cross 0 t)ᵀ :=
    funext fun u => ((clock L).width_rate 0 u).deriv
  rw [e] at acc
  rw [readScalar,width,rate,acc.deriv,((clock L).start 0).1,((clock L).start 0).2.2]
  simp [trace_fin_one,clock]
  ring

/-- Equality on any neighborhood of launch fixes the positive radius. -/
theorem radius_unique {M : ℝ} (l : 0 < L) (m : 0 < M)
    (eq : signal L =ᶠ[𝓝 (0:ℝ)] signal M) : L = M := by
  have costs : (fun t => -Real.log (signal L t) / π) =ᶠ[𝓝 (0:ℝ)]
      (fun t => -Real.log (signal M t) / π) := by
    filter_upwards [eq] with t ht
    rw [ht]
  have he : readScalar (signal L) = readScalar (signal M) := by
    rw [readScalar,readScalar,costs.deriv.deriv_eq]
  rw [scalar_from_signal,scalar_from_signal,div_eq_div_iff
    (pow_ne_zero 2 l.ne') (pow_ne_zero 2 m.ne')] at he
  nlinarith [sq_nonneg (L-M)]

theorem recovers (l : L ≠ 0) (x : Pt) :
    readScalar (signal L) =
      ev x (Curvature.scalar (smoothD 4) (Rays.LC (ads 3 L) (adsInv 3 L)) (adsInv 3 L)) :=
  (scalar_from_signal L).trans (scalar_value l x).symm

end
end Theory.EinsteinGeometry.NullPacket.Radius
