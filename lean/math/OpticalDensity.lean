import math.OpticalMetricChart

/-!
# Densitized residuals in an orthogonal chart
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
namespace Chart
variable (C : Chart) {F : Two}

def raised (F : Two) := C.density • (C.q * F * C.q)

theorem tensor_raised (F : Two) :
    upper C.frame C.l (tensor F) = tensor (C.raised F) := by
  funext p
  rw [CurvedMaxwell.upper,densitize,raised,tensor_scale,C.density_at,tensor_mul,tensor_mul]
  have s : (tensor C.q p)ᵀ = tensor C.q p := by
    ext i j
    exact congrArg (fun M : Two => tensor M p i j) C.sym
  rw [← C.upper_metric,s]

theorem density_source (hf : Fᵀ = -F) (c) :
    (∑ i, smoothD 4 i (C.raised F i c)) =
      C.density * ∑ d, C.q c d * current (smoothD 4) C.conn C.q F d := by
  rw [raise_current _ _ _ _ C.torsion C.symmetric C.inv C.metric F hf,mul_add]
  simp only [raised,Matrix.smul_apply,smul_eq_mul,Derivation.leibniz,
    C.volume_rate,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem divergence_eq (hf : Fᵀ = -F) (i) :
    divergence4 (upper C.frame C.l (tensor F)) i =
      realize (C.density * ∑ d, C.q (number i) d * current (smoothD 4) C.conn C.q F d) := by
  rw [C.tensor_raised,divergence_tensor,C.density_source hf]

def Matching (S : Fn) (U : ℕ → Two) (N : ℕ) :=
  Matched (smoothD 4) C.conn C.q (grad (smoothD 4) S) U N

variable {S : Fn} {U : ℕ → Two} {N : ℕ} {ε θ : ℝ}

def packet (S : Fn) (U : ℕ → Two) (N : ℕ) (ε θ : ℝ) :=
  series (oscillation S ε θ) U N

theorem packet_skew (h : C.Matching S U N) (ε θ) :
    (packet S U N ε θ)ᵀ = -packet S U N ε θ :=
  series_skew _ _ _ h _

theorem packet_div (h : C.Matching S U N) (he : ε ≠ 0) (θ) (i) :
    divergence4 (upper C.frame C.l (tensor (packet S U N ε θ))) i =
      realize (oscillation S ε θ N) * divergence4 (upper C.frame C.l (tensor (U N))) i := by
  rw [C.divergence_eq (C.packet_skew h ε θ),C.divergence_eq (Matched.skew _ _ _ h),
    packet,← map_mul]
  apply congrArg realize
  simp_rw [current_residual _ _ _ C.sym (real_carrier S he θ) h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem packet_d (h : C.Matching S U N) (he : ε ≠ 0) (θ) (i j k) :
    CurvedMaxwell.exterior (tensor (packet S U N ε θ)) i j k =
      realize (oscillation S ε θ N) * CurvedMaxwell.exterior (tensor (U N)) i j k := by
  rw [exterior_tensor,exterior_tensor,packet,exterior_residual _ _ _ (real_carrier S he θ) h,map_mul]

end Chart

end
end Theory.WKB
