import FromAxioms.SchwingerVectors

/-!
# Ordered Euclidean tests and forward time translations

The vector of a joint test is independent of its product approximation.
This lets addition, scalar multiplication and forward translation pass
from compact products to the entire ordered test space.
-/
namespace FromAxioms.SchwingerShift
open Filter Topology Finset
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (Fits W δ ρ dpos small wpos)
open SchwingerPositive (Future)
open SchwingerVectors (Rep Realizes K A heat vector represents)
open scoped InnerProductSpace SchwartzMap
noncomputable section
section
variable {k : ℕ} {t : ℝ} {ht : Weak t} {P Q : Joint k} {x y : K ht}

theorem refine_error {C : ℝ} {f : ℕ → Points k → ℝ} {v : ℕ → K ht}
    (b : ∀ m z, |P z - f m z| ≤ δ m * C * W z)
    (r : ∀ m, Rep ht (f m) (v m)) (h : Tendsto v atTop (𝓝 x)) : Realizes ht P x := by
  have u : Tendsto (fun m => δ m * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using small.mul_const C
  have g (i) : ∃ m, i ≤ m ∧ δ m * C ≤ δ i := by
    obtain ⟨m,a,d⟩ := ((eventually_ge_atTop i).and (u.eventually_lt_const (dpos i))).exists
    exact ⟨m,a,d.le⟩
  choose j a c using g
  refine ⟨f ∘ j,v ∘ j,fun i z => ?_,fun i => r _,h.comp (tendsto_atTop_mono a tendsto_id)⟩
  exact (b _ _).trans (mul_le_mul_of_nonneg_right (c _) (wpos _).le)

theorem plus (a : Realizes ht P x) (b : Realizes ht Q y) :
    Realizes ht (P+Q) (x+y) := by
  obtain ⟨f,v,u,r,p⟩ := a
  obtain ⟨g,w,z,q,d⟩ := b
  refine refine_error (C := 2) (f := fun i x => f i x + g i x) ?_
    (fun m => (r m).add (q m)) (p.add d)
  intro m x
  change |P x + Q x - (f m x + g m x)| ≤ _
  rw [add_sub_add_comm,mul_two,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (u _ _) (z _ _))

theorem times (a : Realizes ht P x) (c : ℝ) : Realizes ht (c • P) ((c:ℂ) • x) := by
  obtain ⟨f,v,u,r,p⟩ := a
  refine refine_error (C := |c|) (f := fun i z => c * f i z) ?_
    (fun i => (r i).scale c) (p.const_smul (c:ℂ))
  intro m z
  change |c * P z - c * f m z| ≤ _
  rw [← mul_sub,abs_mul,mul_comm (δ m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (u _ _) (abs_nonneg _)

def pull (a : Plane) (F : Points k → ℝ) (x : Points k) := F (fun i => x i - a)

def move (a : Plane) (P : Joint k) := SchwartzMoves.move (fun _ => a) P

theorem weight (a : Plane) (x : Points k) :
    W (fun i => x i - a) ≤ ((1+‖a‖)^4)^k * W x := by
  have b (z : Plane) : ρ (z-a) ≤ (1+‖a‖)^4 * ρ z := by
    rw [ρ,ρ,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
      ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [norm_le_norm_sub_add z a,mul_nonneg (norm_nonneg a) (norm_nonneg (z-a))]
  simpa only [W,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s := univ) (f := fun i => ρ (x i-a))
      (fun _ _ => (SchwingerBlocks.pos _).le) (fun i _ => b (x i))

theorem shifted {F : Points k → ℝ} (h : Rep ht F x) {s : ℝ} (p : 0 ≤ s) :
    Rep ht (pull (s,0) F) ((heat ht).T s x) := by
  induction h with
  | add _ _ a b => rw [map_add]; exact a.add b
  | scale c _ a => rw [map_smul]; exact a.scale c
  | word f b =>
    let v : FieldProducts.Packet := ⟨_,f,b⟩
    rw [PacketJoin.time (A ht) v p]
    have e (i : Fin k) (z : Plane) : (PacketJoin.delay v s).f i z = f i (z - (s,0)) := by
      change f i (z - (max 0 s,0)) = _
      rw [max_eq_right p]
    have d : pull (s,0) (tensor (fun i => f i)) =
        tensor (fun i => (PacketJoin.delay v s).f i) := by
      funext z
      exact prod_congr (rfl : (univ : Finset (Fin k)) = univ) fun i _ => (e i (z i)).symm
    rw [d]
    exact Rep.word _ (PacketJoin.delay v s).slab

theorem translated (a : Realizes ht P x) {s : ℝ} (p : 0 ≤ s) :
    Realizes ht (move (s,0) P) ((heat ht).T s x) := by
  obtain ⟨f,v,u,r,h⟩ := a
  let z : Plane := (s,0)
  refine refine_error (C := ((1+‖z‖)^4)^k) (f := fun m => pull z (f m)) ?_
    (fun m => shifted (r m) p) ((((heat ht).T s).continuous.tendsto _).comp h)
  intro m y
  rw [mul_assoc]
  exact (u m (fun i => y i - z)).trans (mul_le_mul_of_nonneg_left (weight z y) (dpos m).le)

end

open PowerClustering (gauss)
variable {k : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def ordered (x : Points k) :=
  (∀ i, 0 < (x i).1) ∧ StrictMono (fun i => (x i).1)

/-- Joint Schwartz functions vanishing outside the open ordered chamber. -/
def source (k : ℕ) : Submodule ℝ (Joint k) where
  carrier := {P | ∀ x, ¬ ordered x → P x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {P Q} a b x h := by
    change P x + Q x = 0
    rw [a x h,b x h,zero_add]
  smul_mem' c P a x h := by
    change c * P x = 0
    rw [a x h,mul_zero]

theorem future (P : source k) : Future P.val :=
  fun x e => (show ordered x from by_contra fun h => e (P.property x h)).1

def linear (k : ℕ) : source k →ₗ[ℝ] K ht where
  toFun P := vector ht hs (future P)
  map_add' P Q := (represents ht hs (future (P+Q))).unique hs
    (plus (represents ht hs (future P)) (represents ht hs (future Q)))
  map_smul' r P := by
    change vector ht hs (future (r • P)) = r • vector ht hs (future P)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r (vector ht hs (future P))]
    exact (represents ht hs (future (r • P))).unique hs (times (represents ht hs (future P)) r)

def cost (P : Joint k) := SchwartzMoves.cost (4*k) 0 P

theorem costs (P : Joint k) (z : Points k) : |P z| ≤ cost P * W z := by
  have h := SchwartzMoves.weight (4*k) 0 P z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) (SchwingerBlocks.radial z)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (wpos _).le

theorem estimate (P : source k) :
    ‖linear ht hs k P‖^2 ≤ cost P.val ^ 2 * gauss 512 (k+k) :=
  (represents ht hs (future P)).bound hs (SchwartzMoves.pos _ _ _) (costs _)

theorem continuous (k : ℕ) : Continuous (linear ht hs k) := by
  apply continuous_of_continuousAt_zero
  change Tendsto _ (𝓝 (0 : source k)) (𝓝 (linear ht hs k 0))
  rw [map_zero]
  have c : Continuous (cost (k := k)) :=
    continuous_const.mul (Seminorm.continuous_finsetSup (fun i _ =>
      (schwartz_withSeminorms ℝ (Points k) ℝ).continuous_seminorm i))
  have z : Tendsto (fun P : source k => cost P.val ^ 2 * gauss 512 (k+k)) (𝓝 0) (𝓝 0) := by
    have e : cost (0 : Joint k) = 0 := by simp [cost,SchwartzMoves.cost]
    simpa only [Submodule.coe_zero,e,zero_pow (by decide : 2 ≠ 0),zero_mul,Function.comp_apply]
      using (((c.comp continuous_subtype_val).tendsto (0 : source k)).pow 2).mul_const
        (gauss 512 (k+k))
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [z.eventually_lt_const (pow_pos p 2)] with P h
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 p.le ((estimate ht hs P).trans_lt h)

def create (k : ℕ) : source k →L[ℝ] K ht := ⟨linear ht hs k, continuous ht hs k⟩

theorem represents_create (P : source k) : Realizes ht P.val (create ht hs k P) :=
  represents ht hs (future P)

def push (a : Plane) (u : 0 ≤ a.1) (P : source k) : source k := by
  refine ⟨move a P.val,fun x e => P.property (fun i => x i - a) (fun h => e ?_)⟩
  refine ⟨fun i => ?_,fun i j p => ?_⟩
  · exact u.trans_lt (sub_pos.mp (h.1 i))
  exact (sub_lt_sub_iff_right a.1).mp (h.2 p)

theorem evolution (P : source k) {s : ℝ} (p : 0 ≤ s) :
    (heat ht).T s (create ht hs k P) = create ht hs k (push (s,0) p P) :=
  (translated (represents_create ht hs P) p).unique hs (represents_create ht hs (push (s,0) p P))

end
end FromAxioms.SchwingerShift
