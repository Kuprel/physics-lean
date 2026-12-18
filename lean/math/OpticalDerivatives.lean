import math.OpticalEnergy
import math.HyperbolicResponse

/-!
# Uniform estimates for differentiated real wave packets
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

theorem jet_snoc (w : Word) (i) (g : Scalar) :
    jet (w ++ [i]) g = jet w (dir (axis i) g) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.cons_append,jet_cons,ih,jet_cons]

variable (S : Fn) {K : Set Space} {g : Scalar}

theorem dir_oscillation {ε : ℝ} (he : ε ≠ 0) (θ : ℝ) (m i) :
    dir (axis i) (realize (oscillation S ε θ (m+1))) =
      realize (oscillation S ε θ m) * dir (axis i) (realize S) := by
  change der4 (spaceIdx i) _ = _ * der4 (spaceIdx i) _
  rw [partial_realize,partial_realize,(real_carrier S he θ).step,map_mul]
  rfl

theorem product_step (hg : ContDiff ℝ ∞ g) {ε : ℝ} (he : ε ≠ 0) (θ : ℝ) (m i) :
    dir (axis i) (g * realize (oscillation S ε θ (m+1))) =
      dir (axis i) g * realize (oscillation S ε θ (m+1)) +
      (g * dir (axis i) (realize S)) * realize (oscillation S ε θ m) := by
  funext p
  rw [dir_product hg (regular _),dir_oscillation S he]
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

/-- A list of at most n spatial derivatives costs at most n powers of
wavelength. The constants are independent of the phase offset. -/
theorem jet_bound (hk : IsCompact K) (hg : Localized K g) (a R : ℝ)
    (w : Word) (m n : ℕ) (hw : w.length ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ (p : Event), |p.1-a| ≤ R →
      |jet w (g * realize (oscillation S ε θ (m+n))) p| ≤ C * ε^m := by
  induction w using List.reverseRecOn generalizing g n with
  | nil =>
    obtain ⟨C,hC,b⟩ := hg.bound hk a R
    refine ⟨C,hC,fun ε he hu θ p hp => ?_⟩
    rw [jet_nil,Pi.mul_apply,abs_mul]
    exact mul_le_mul (b p hp) ((factor_bound S he.le θ (m+n) (point p)).trans
      (pow_le_pow_of_le_one he.le hu (Nat.le_add_right _ _))) (abs_nonneg _) hC
  | append_singleton w i ih =>
    simp only [List.length_append,List.length_singleton] at hw
    cases n with
    | zero => omega
    | succ n =>
      have hv := smooth_dir (axis i) (regular S)
      obtain ⟨C,c,hC⟩ := ih (hg.diff hk (axis i)) (n+1) (by omega)
      obtain ⟨D,d,hD⟩ := ih (hg.mul hv) n (by omega)
      refine ⟨C+D,add_nonneg c d,fun ε he hu θ p hp => ?_⟩
      rw [jet_snoc,Nat.add_succ,product_step S hg.smooth he.ne',
        jet_add (f:=dir (axis i) g * realize (oscillation S ε θ (m+n+1)))
          (g:=g * dir (axis i) (realize S) * realize (oscillation S ε θ (m+n)))
          ((hg.diff hk _).smooth.mul (regular _)) ((hg.smooth.mul hv).mul (regular _)),
        Pi.add_apply,add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hC ε he hu θ p hp) (hD ε he hu θ p hp))

theorem carrier_cap {ι : Type} [Fintype ι] {u : Hyperbolic.Vector ι}
    {D : Set Event} (χ : Cutoff D univ) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (a R : ℝ)
    (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ t, |t-a| ≤ R →
      Cap n (fun i => χ.w * (realize (oscillation S ε θ (m+n)) * u i)) t (C * ε^m) := by
  have hχ : Localized (Prod.snd '' tsupport χ.w) χ.w :=
    ⟨χ.smooth,fun p hp => by_contra fun h => hp ⟨p,subset_tsupport _ h,rfl⟩⟩
  obtain ⟨C,c,h⟩ := common_bound (Finset.univ ×ˢ words n)
    (fun j : ι × Word => fun B => ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ (p : Event), |p.1-a| ≤ R →
      |jet j.2 (χ.w * u j.1 * realize (oscillation S ε θ (m+n))) p| ≤ B * ε^m)
    (fun j hj => (jet_bound S (χ.compact.isCompact.image continuous_snd) (hχ.mul (hu j.1))
      a R j.2 m n (mem_words.mp (Finset.mem_product.mp hj).2)).imp fun _ h => h.2)
    (fun _ _ _ _ h l ε he hu θ p hp => (h ε he hu θ p hp).trans
      (mul_le_mul_of_nonneg_right l (pow_nonneg he.le _)))
  refine ⟨C,c,fun ε he hu θ t ht i w hw x => ?_⟩
  dsimp only
  rw [mul_comm (realize _) (u i),← mul_assoc]
  exact h (i,w) (Finset.mem_product.mpr ⟨Finset.mem_univ _,mem_words.mpr hw⟩)
    ε he hu θ (t,x) ht

theorem Chart.defect_bound (C : Chart) {A : ℕ → Two} {m : ℕ}
    (h : C.Matching S A (m+3)) {D : Set Event} (χ : Cutoff D univ) (a R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ θ t, |t-a| ≤ R →
      Cap 3 (fun i => χ.w * defect C.frame C.l
        (tensor (packet S A (m+3) ε θ)) i) t (B * ε^m) := by
  obtain ⟨B,b,hb⟩ := carrier_cap S χ (defect_smooth C.frame C.l (tensor (A (m+3)))
    (fun p => (C.pos p).ne') (tensor_smooth _) (tensor_skew (Matched.skew _ _ _ h))) a R m 3
  refine ⟨B,b,fun ε he hu θ t ht => ?_⟩
  simp_rw [C.packet_defect h he.ne']
  exact hb ε he hu θ t ht


end
end Theory.WKB
