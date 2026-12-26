import math.NullPacketGeometry
import math.AntiDeSitter

/-!
# The curvature radius hidden from null Jacobi probes

On a four-dimensional anti-de Sitter chart, every allowed null screen
has zero projected curvature. Changing the radius preserves the entire
set of launches at the same coordinates and the same initial tangent.
The scalar curvature changes. No tracing or restriction to Gaussians
is responsible for this loss of information.
-/

namespace Theory.EinsteinGeometry.NullPacket
noncomputable section
open Matrix Curvature RayTransport RayBundle Raychaudhuri Filter Topology
open AntiDeSitter (ads adsInv smooth_inverse)
open JacobiEvolution (Tidal)

namespace SpaceForm

def Constant (G : Mat) (R : LightSheets.Tensor) (c : ℝ) :=
  ∀ i j a b, R i j a b = c * (G i a * G j b - G i b * G a j)

theorem pair_formula {G : Mat} {R : LightSheets.Tensor} {c : ℝ} (h : Constant G R c)
    (k y z : Pt) :
    tidalPair R k y z = c * (pair G y z * pair G k k - pair G z k * pair G y k) := by
  unfold Constant at h
  have first (i a : Fin 4) :
      tidalForm R k i a =
        c * (G i a * pair G k k - (G *ᵥ k) i * (G *ᵥ k) a) := by
    simp only [tidalForm,h,pair,mulVec,dotProduct,Finset.sum_mul,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have yk : pair G y k = ∑ i, y i * (G *ᵥ k) i := rfl
  have zk : pair G z k = ∑ i, z i * (G *ᵥ k) i := rfl
  have yz : pair G y z = ∑ i, y i * ∑ j, G i j * z j := rfl
  simp only [tidalPair,first,yk,zk,yz,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tidal_zero {G : Mat} {R : LightSheets.Tensor} {c : ℝ} (h : Constant G R c)
    {k : Pt} {e : Pair} (null : pair G k k = 0) (orth : ∀ i, pair G (e i) k = 0) :
    screenTidal R k e = 0 := by
  ext i j
  change tidalPair R k (e i) (e j) = 0
  rw [pair_formula h,null,orth,zero_mul,mul_zero,sub_zero,mul_zero]

variable {g q : Field} {x k : Pt} {F : Tidal 2} {c : ℝ}

theorem zero_along (hg : gᵀ = g) (hi : g * q = 1)
    (h : ∀ x, Constant (atPoint g x) (rm g (Rays.LC g q) x) c)
    {γ : Path} (a : Calibrated (atPoint g (pos γ 0)) (γ 0).2.1)
    (m : Moves g q (Rays.LC g q) γ) :
    ∀ᶠ t in 𝓝 (0:ℝ), K g (Rays.LC g q) γ t = 0 := by
  filter_upwards [m.gram (leviCivita_compatible _ _ _ hg hi)] with t gram
  have cal : Calibrated (atPoint g (pos γ t)) (γ t).2.1 :=
    fun i j => (gram i j).trans (a i j)
  apply tidal_zero (h (pos γ t)) (cal 0 0)
  intro i
  fin_cases i
  · exact cal 2 0
  · exact cal 3 0

/-- A characterization for arbitrary continuous extensions of the local data. -/
theorem launch_iff (hg : gᵀ = g) (hi : g * q = 1)
    (h : ∀ x, Constant (atPoint g x) (rm g (Rays.LC g q) x) c) :
    Launch g q x k F ↔
      (∃ B : Axes, B 0 = k ∧ Calibrated (atPoint g x) B) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), F.K t = 0 := by
  constructor
  · rintro ⟨γ, rfl, v, a, m, e⟩
    refine ⟨⟨_,v,a⟩,?_⟩
    filter_upwards [e,zero_along hg hi h a m] with t et zt using et.trans zt
  · rintro ⟨⟨B,b,a⟩,z⟩
    obtain ⟨γ,start,m⟩ := local_solution g q (Rays.LC g q) x B
    have px : pos γ 0 = x := by rw [pos,start]; rfl
    have cal : Calibrated (atPoint g x) (γ 0).2.1 := by rw [start]; exact a
    refine ⟨γ,px,by rw [vel,frame,start]; exact b,cal,m,?_⟩
    rw [← px] at cal
    filter_upwards [z,zero_along hg hi h cal m] with t zt et using zt.trans et.symm

end SpaceForm

namespace Radius
variable {L M : ℝ}

theorem symmetric (L : ℝ) : (ads 3 L)ᵀ = ads 3 L :=
  AntiDeSitter.metric_symm _ (AntiDeSitter.minkowski_symm _) _

theorem curvature_form (l : L ≠ 0) (x : Pt) :
    SpaceForm.Constant (atPoint (ads 3 L) x)
      (rm (ads 3 L) (Rays.LC (ads 3 L) (adsInv 3 L)) x) (-1 / L^2) := by
  intro i j a b
  have sy : ads 3 L b j = ads 3 L j b := congrFun (congrFun (symmetric L) j) b
  simp only [rm,LightSheets.atEvent,Matrix.mul_apply,Rays.LC,
    AntiDeSitter.smooth_ads_curvature 3 l,smul_sub,smul_ite,smul_zero,mul_sub,
    mul_ite,mul_zero,Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true,map_sub,map_mul,map_smul,smul_eq_mul,atPoint,Matrix.map_apply,sy]
  ring

theorem scalar_value (l : L ≠ 0) (x : Pt) :
    ev x (Curvature.scalar (smoothD 4) (Rays.LC (ads 3 L) (adsInv 3 L)) (adsInv 3 L)) =
      -12 / L^2 := by
  rw [AntiDeSitter.scalar_of_ricci _ _ _ _ _ (symmetric L) (smooth_inverse 3 l)
    (AntiDeSitter.smooth_ads_ricci 3 l)]
  simp
  ring

private theorem adjust {x k : Pt} (l : L ≠ 0) (m : M ≠ 0)
    (h : ∃ B : Axes, B 0 = k ∧ Calibrated (atPoint (ads 3 L) x) B) :
    ∃ B : Axes, B 0 = k ∧ Calibrated (atPoint (ads 3 M) x) B := by
  obtain ⟨B,rfl,cal⟩ := h
  let r : Fin 4 → ℝ := ![1,(L/M)^2,L/M,L/M]
  have eq : atPoint (ads 3 M) x = (M/L)^2 • atPoint (ads 3 L) x := by
    have e : ads 3 M = (M/L)^2 • ads 3 L := by
      rw [AntiDeSitter.ads,AntiDeSitter.ads,AntiDeSitter.metric,
        AntiDeSitter.metric,smul_smul,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 l)]
    rw [e]
    ext i j
    simp [atPoint]
  refine ⟨fun i => r i • B i,one_smul ℝ _,?_⟩
  intro i j
  have scale : pair (atPoint (ads 3 M) x) (r i • B i) (r j • B j) =
      r i * ((M/L)^2 * (r j * pair (atPoint (ads 3 L) x) (B i) (B j))) := by
    rw [eq,pair,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul]
    rfl
  rw [scale,cal]
  fin_cases i <;> fin_cases j <;> simp [r] <;> field_simp

/-- Even if x and k are known in the common chart, the set of allowed
Jacobi coefficients (including any extensions away from zero) is identical. -/
theorem same_launch (l : L ≠ 0) (m : M ≠ 0) (x k : Pt) (F : Tidal 2) :
    Launch (ads 3 L) (adsInv 3 L) x k F ↔ Launch (ads 3 M) (adsInv 3 M) x k F := by
  rw [SpaceForm.launch_iff (symmetric L) (smooth_inverse 3 l) (curvature_form l),
      SpaceForm.launch_iff (symmetric M) (smooth_inverse 3 m) (curvature_form m)]
  exact and_congr ⟨adjust l m,adjust m l⟩ Iff.rfl

def free : Tidal 2 := ⟨fun _ => 0,continuous_const,fun _ => isSymm_zero⟩

/-- Explicit nonzero tangent at every event, in the chart r, t, x, y. -/
def tangent (x : Pt) : Pt := ![1,(Real.exp (x 0))⁻¹,0,0]

private theorem frame_one (x : Pt) :
    ∃ B : Axes, B 0 = tangent x ∧ Calibrated (atPoint (ads 3 1) x) B := by
  let d := Real.exp (x 0)
  have hd : d ≠ 0 := (Real.exp_pos _).ne'
  let B : Axes := ![tangent x,![-1/2,d⁻¹/2,0,0],![0,0,d⁻¹,0],![0,0,0,d⁻¹]]
  have mat : atPoint (ads 3 1) x =
      !![1,0,0,0;0,-d^2,0,0;0,0,d^2,0;0,0,0,d^2] := by
    have exp : ev x (AntiDeSitter.expCoord 0 2) = d^2 := by
      change Real.exp (2 * x 0) = _
      rw [two_mul, Real.exp_add, sq]
    let w : SmoothFn 4 := AntiDeSitter.expCoord 0 2
    have raw : ads 3 1 = !![1,0,0,0;0,-w,0,0;0,0,w,0;0,0,0,w] := by
      rw [AntiDeSitter.ads,AntiDeSitter.metric,one_pow,one_smul]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atPoint,raw,w,exp]
  refine ⟨B,rfl,?_⟩
  intro i j
  rw [mat]
  have e : tangent x = ![1,d⁻¹,0,0] := rfl
  fin_cases i <;> fin_cases j <;>
    simp [B,e,pair,dotProduct,mulVec,Fin.sum_univ_four] <;> field_simp <;> ring

theorem common_launch (l : L ≠ 0) (x : Pt) :
    tangent x ≠ 0 ∧ Launch (ads 3 L) (adsInv 3 L) x (tangent x) free := by
  have n : tangent x ≠ 0 := fun e => one_ne_zero (congrFun e 0 : (1:ℝ) = 0)
  rw [SpaceForm.launch_iff (symmetric L) (smooth_inverse 3 l) (curvature_form l)]
  exact ⟨n,adjust one_ne_zero l (frame_one x), Eventually.of_forall fun _ => rfl⟩

open JacobiEvolution (Packet)
open scoped InnerProductSpace

abbrev UnitState := {ψ : Packet 2 // ‖ψ‖ = 1}
abbrev Probabilities := ℝ → ℝ → UnitState → UnitState → ℝ
abbrev Experiments := Pt → Pt → Set Probabilities

/-- All transitions between arbitrary normalized input and output states. -/
def transitions (F : Tidal 2) : Probabilities :=
  fun s t ψ φ => ‖⟪φ.val,F.propagator s t ψ.val⟫_ℂ‖ ^ 2

/-- Only the germ of the tidal matrix belongs to the local experiment.
We allow all continuous extensions on both sides of this comparison. -/
def experiments (L : ℝ) : Experiments :=
  fun x k => {p | ∃ F, Launch (ads 3 L) (adsInv 3 L) x k F ∧ transitions F = p}

theorem identical (l : L ≠ 0) (m : M ≠ 0) : experiments L = experiments M := by
  funext x k
  ext p
  simp only [experiments,Set.mem_ofPred_eq,same_launch l m x k]

theorem inhabited (l : L ≠ 0) (x : Pt) :
    transitions free ∈ experiments L x (tangent x) :=
  ⟨free,(common_launch l x).2,rfl⟩

/-- No function of the full collection of these transition tables recovers
even the scalar curvature at a single point for all positive radii. -/
theorem no_decoder (x : Pt) :
    ¬ ∃ D : Experiments → ℝ, ∀ R : ℝ, 0 < R →
      D (experiments R) =
        ev x (Curvature.scalar (smoothD 4) (Rays.LC (ads 3 R) (adsInv 3 R)) (adsInv 3 R)) := by
  rintro ⟨D,h⟩
  have a := h 1 one_pos
  have b := h 2 (by norm_num)
  rw [scalar_value one_ne_zero,identical one_ne_zero (two_ne_zero : (2:ℝ) ≠ 0)] at a
  rw [scalar_value two_ne_zero] at b
  norm_num at a b
  linarith

end Radius
end
end Theory.EinsteinGeometry.NullPacket
