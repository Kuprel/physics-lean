import FromAxioms.Raychaudhuri
import FromAxioms.LightSheets

/-!
# Parallel transport in a smooth spacetime chart

An ordinary derivative of a vector in the chart equals its covariant
rate minus the connection term. The metric product rule below is valid
for any two such vectors along the path, with arbitrary covariant rates.
-/

namespace FromAxioms.RayTransport
noncomputable section
open Matrix Curvature Raychaudhuri Filter Topology
abbrev Pt := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Field := Matrix (Fin 4) (Fin 4) (SmoothFn 4)
abbrev Conn := Fin 4 → Field
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ
abbrev Pair := Fin 2 → Pt

def ev (p : Pt) : SmoothFn 4 →ₐ[ℝ] ℝ where
  toFun f := f.val p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def atPoint (g : Field) (p : Pt) : Mat := g.map (ev p)
def connection (Γ : Conn) (p v : Pt) : Mat := ∑ a, v a • atPoint (Γ a) p
def pair (G : Mat) (y z : Pt) := y ⬝ᵥ (G *ᵥ z)
def rm (g : Field) (Γ : Conn) (p : Pt) := LightSheets.atEvent (smoothD 4) Γ g (ev p)
def ric (Γ : Conn) (p : Pt) := atPoint (ricci (smoothD 4) Γ) p

theorem inverse {g q : Field} (hi : g * q = 1) (p : Pt) :
    atPoint g p * atPoint q p = 1 := by
  rw [atPoint, atPoint, ← Matrix.map_mul, hi, Matrix.map_one _ (map_zero _) (map_one _)]

theorem symmetric {g : Field} (hg : gᵀ = g) (p : Pt) :
    (atPoint g p)ᵀ = atPoint g p := by rw [atPoint, ← transpose_map, hg]

theorem swap {G : Mat} (hs : Gᵀ = G) (y z : Pt) : pair G y z = pair G z y := by
  rw [pair, dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  rfl

theorem along {x : ℝ → Pt} {v : Pt} {t : ℝ} (dx : HasDerivAt x v t) (f : SmoothFn 4) :
    HasDerivAt (fun r => ev (x r) f)
      (∑ a, v a * ev (x t) (smoothD 4 a f)) t := by
  have he : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := (smooth_differentiable f (x t)).hasFDerivAt.comp_hasDerivAt t dx
  conv at h => arg 2; rw [he, map_sum]
  simp only [map_smul, smul_eq_mul] at h
  exact h

theorem metric_rate {g : Field} {Γ : Conn} (hc : Compatible (smoothD 4) Γ g)
    {x : ℝ → Pt} {v : Pt} {t : ℝ} (dx : HasDerivAt x v t) :
    let A := connection Γ (x t) v
    let G := atPoint g (x t)
    HasDerivAt (fun r => atPoint g (x r)) (Aᵀ * G + G * A) t := by
  intro A G
  have h : HasDerivAt (fun r => atPoint g (x r))
      (∑ a, v a • atPoint (dMat (smoothD 4 a) g) (x t)) t := by
    refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, atPoint,
      Matrix.map_apply, dMat_apply] using along dx (g i j)
  unfold Compatible at hc
  simp only [hc, atPoint, Matrix.map_add _ (map_add _), Matrix.map_mul,
    transpose_map, smul_add, Finset.sum_add_distrib] at h
  simp only [A, G, connection, atPoint, transpose_sum, transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  exact h

theorem product {g : Field} {Γ : Conn} (hc : Compatible (smoothD 4) Γ g)
    {x y z : ℝ → Pt} {v u w : Pt} {t : ℝ} (dx : HasDerivAt x v t)
    (dy : HasDerivAt y (u - connection Γ (x t) v *ᵥ y t) t)
    (dz : HasDerivAt z (w - connection Γ (x t) v *ᵥ z t) t) :
    HasDerivAt (fun r => pair (atPoint g (x r)) (y r) (z r))
      (pair (atPoint g (x t)) u (z t) + pair (atPoint g (x t)) (y t) w) t := by
  let A := connection Γ (x t) v
  let G := atPoint g (x t)
  have dg := (hasDerivAt_matrix_iff _ _ _).mp (metric_rate hc dx)
  have dv : HasDerivAt (fun r => atPoint g (x r) *ᵥ z r)
      ((Aᵀ * G + G * A) *ᵥ z t + G *ᵥ (w - A *ᵥ z t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib] using!
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (dg i j).mul (hasDerivAt_pi.mp dz j)))
  have h : HasDerivAt (fun r => pair (atPoint g (x r)) (y r) (z r))
      ((u - A *ᵥ y t) ⬝ᵥ (G *ᵥ z t) + y t ⬝ᵥ
        ((Aᵀ * G + G * A) *ᵥ z t + G *ᵥ (w - A *ᵥ z t))) t := by
    simpa only [pair, dotProduct, Finset.sum_add_distrib] using!
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
        (hasDerivAt_pi.mp dy i).mul (hasDerivAt_pi.mp dv i)))
  convert h using 1
  rw [sub_dotProduct, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub,
      dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_mulVec (y t) Aᵀ,
      vecMul_transpose]
  change u ⬝ᵥ (G *ᵥ z t) + y t ⬝ᵥ (G *ᵥ w) = _
  abel


theorem constant {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t = f 0 := by
  obtain ⟨a, ha, hb⟩ := Metric.eventually_nhds_iff.mp h
  have d : ∀ t ∈ Metric.ball (0 : ℝ) a, HasDerivAt f 0 t := fun _ ht => hb ht
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv) ht (Metric.mem_ball_self ha)

theorem parallel {g : Field} {Γ : Conn} (hc : Compatible (smoothD 4) Γ g)
    {x v y z : ℝ → Pt}
    (dx : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (v t) t)
    (dy : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt y (0 - connection Γ (x t) (v t) *ᵥ y t) t)
    (dz : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt z (0 - connection Γ (x t) (v t) *ᵥ z t) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      pair (atPoint g (x t)) (y t) (z t) = pair (atPoint g (x 0)) (y 0) (z 0) := by
  apply constant (f := fun t => pair (atPoint g (x t)) (y t) (z t))
  filter_upwards [dx, dy, dz] with t ht hy hz
  simpa only [pair, zero_dotProduct, mulVec_zero, dotProduct_zero, add_zero] using
    product hc ht hy hz

end
end FromAxioms.RayTransport
