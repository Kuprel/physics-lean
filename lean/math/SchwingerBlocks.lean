import math.SchwingerFunctions

/-!
# Two groups of jointly tested insertions

Approximation by products must be uniform in the translation of the
second group. For each fixed translation the lattice mass of a shifted
integrable weight converges to the same integral. Consequently the mesh
threshold can depend on the translation while the limiting error does not.
-/
namespace Theory.SchwingerBlocks
open Filter Topology Finset MeasureTheory
open BulkDistribution (Plane Test point)

open QuarticLattice (Site spacing)

open SchwingerGrowth (Points Joint sample mesh tensor)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local)
open PowerClustering (gauss)
noncomputable section

variable {k l : ℕ} {t : ℝ}

def ρ (x : Plane) := ((1+‖x‖)^4)⁻¹
def W (x : Points k) := ∏ i, ρ (x i)

theorem pos (x : Plane) : 0 < ρ x := by unfold ρ; positivity
theorem wpos (x : Points k) : 0 < W x := prod_pos fun _ _ => pos _

theorem radial (x : Points k) : 1 ≤ (1+‖x‖)^(4*k) * W x := by
  have h (i : Fin k) : 1 ≤ (1+‖x‖)^4 * ρ (x i) := by
    rw [ρ,← div_eq_mul_inv,one_le_div (by positivity)]
    gcongr
    exact norm_le_pi_norm x i
  simpa only [W,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
    using Finset.one_le_prod₀ (s := univ) (fun i _ => h i)

theorem size (F : Joint k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |F x| ≤ C * W x := by
  have p : 0 ≤ SchwingerGrowth.seminorm F := apply_nonneg _ _
  refine ⟨2^(4*k)*SchwingerGrowth.seminorm F,by positivity,fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (4*k,0)) (k := 4*k) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) (radial x)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (wpos _).le

def pair (F : Points k → ℝ) (G : Points l → ℝ) (L : Plane → Plane) (a : Plane)
    (x : Points (k+l)) :=
  F (fun i => L (x (Fin.castAdd l i))) * G (fun j => x (Fin.natAdd k j) - a)

theorem tensor_pair (f : Fin k → Plane → ℝ) (g : Fin l → Plane → ℝ)
    (L : Plane → Plane) (a : Plane) :
    pair (tensor f) (tensor g) L a =
      tensor (Fin.append (fun i z => f i (L z)) (fun i z => g i (z-a))) := by
  funext x
  simp only [pair,tensor,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

def δ (m : ℕ) := 1 / ((m:ℝ)+1)
theorem small : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem dpos (m : ℕ) : 0 < δ m := by unfold δ; positivity

def Fits (F : Joint k) (f : ℕ → Points k → ℝ) :=
  ∀ m x, |F x - f m x| ≤ δ m * W x

theorem choose (F : Joint k) : ∃ f, Fits F f ∧ ∀ m, Sums Local (f m) := by
  choose f a b using fun m => SchwingerApprox.approximate F (4*k) (dpos m)
  refine ⟨f,fun m x => ?_,a⟩
  refine (le_mul_of_one_le_left (abs_nonneg _) (radial x)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (b _ _) (wpos _).le

section
variable {F : Joint k} {G : Joint l} {f : ℕ → Points k → ℝ} {g : ℕ → Points l → ℝ}

theorem Fits.bound (h : Fits F f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, |f m x| ≤ C * W x := by
  obtain ⟨C,p,b⟩ := size F
  refine ⟨C+1,by positivity,fun m x => ?_⟩
  have d : δ m ≤ 1 := div_le_self zero_le_one (by simp)
  rw [add_mul]
  refine le_trans ?_ (add_le_add (b x) ((h m x).trans (mul_le_mul_of_nonneg_right d (wpos x).le)))
  simpa only [sub_sub_cancel] using abs_sub (F x) (F x - f m x)

/-- A sequence of approximations controls both limits. The threshold
for the original lattice sequence may depend on the approximation. -/
theorem exchange {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {r e : ℕ → ℝ}
    (p : Tendsto e atTop (𝓝 0)) (b : ∀ m, ∀ᶠ n in atTop, dist (x n) (y m n) ≤ e m)
    (h : ∀ m, Tendsto (y m) atTop (𝓝 (r m))) :
    Tendsto x atTop (𝓝 (limUnder atTop x)) ∧
    (∀ m, dist (limUnder atTop x) (r m) ≤ e m) ∧ Tendsto r atTop (𝓝 (limUnder atTop x)) := by
  have q : ∃ l, Tendsto x atTop (𝓝 l) := by
    suffices ∃ l, ∀ _ : Unit, Tendsto x atTop (𝓝 l) from ⟨_,this.choose_spec ()⟩
    refine PatchLimit.shared () (fun _ => x) ?_
    intro _ _ ε a
    obtain ⟨m,hm⟩ := (p.eventually (gt_mem_nhds (half_pos a))).exists
    have v : ∀ᶠ n in atTop, dist (x n) (r m) < ε := by
      filter_upwards [b m,Metric.tendsto_nhds.mp (h m) _ (half_pos a)] with n i j
      exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add (i.trans_lt hm) j).trans_eq (add_halves ε))
    exact ⟨_,v,v⟩
  obtain ⟨l,a⟩ := q
  rw [a.limUnder_eq]
  have z (m) := le_of_tendsto (a.dist (h m)) (b m)
  exact ⟨a,z,Metric.tendsto_nhds.mpr fun ε hε =>
    (p.eventually (gt_mem_nhds hε)).mono fun m r => by rw [dist_comm]; exact (z m).trans_lt r⟩

end

def Reads (t : ℝ) (F : Points k → ℝ) (c : ℝ) :=
  Tendsto (fun n => sample t n F) atTop (𝓝 c)

variable {F U : Points k → ℝ} {G V : Points l → ℝ} {c d : ℝ}

theorem Reads.add (h : Reads t F c) (a : Reads t U d) :
    Reads t (fun x => F x + U x) (c+d) :=
  (Tendsto.add h a).congr fun n => (SchwingerFunctions.add n _ _).symm

theorem Reads.scale (h : Reads t F c) (r : ℝ) : Reads t (fun x => r * F x) (r*c) :=
  (Tendsto.const_mul r h).congr fun n => (SchwingerFunctions.scale n _ _).symm

theorem w_le (x : Points k) : W x ≤ SchwingerGrowth.majorant x := by
  apply prod_le_prod₀ (fun i _ => (pos _).le)
  intro i _
  have b : ‖(x i).1‖ ≤ ‖x i‖ ∧ ‖(x i).2‖ ≤ ‖x i‖ := by
    rw [Prod.norm_def]; exact ⟨le_max_left _ _,le_max_right _ _⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at b
  rw [ρ,SchwingerGrowth.w,BulkDistribution.weight,BulkDistribution.weight,← mul_inv,
    show (4:ℕ) = 2+2 by decide,pow_add]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr <;> tauto

end
end Theory.SchwingerBlocks

namespace Theory.SchwingerBlocks
open BulkDistribution (Plane)
open SchwingerGrowth (Points)
noncomputable section
variable {k l : ℕ} (F U : Points k → ℝ) (G V : Points l → ℝ) (L : Plane → Plane) (a : Plane)

theorem add_first :
    pair (fun x => F x + U x) G L a = fun x => pair F G L a x + pair U G L a x := by
  funext x; simp only [pair,add_mul]

theorem add_second :
    pair F (fun x => G x + V x) L a = fun x => pair F G L a x + pair F V L a x := by
  funext x; simp only [pair,mul_add]

theorem scale_first (r : ℝ) :
    pair (fun x => r*F x) G L a = fun x => r*pair F G L a x := by
  funext x; simp only [pair,mul_assoc]

theorem scale_second (r : ℝ) :
    pair F (fun x => r*G x) L a = fun x => r*pair F G L a x := by
  funext x; simp only [pair,mul_left_comm _ r]

end
end Theory.SchwingerBlocks
