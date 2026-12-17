import FromAxioms.SchwingerUniqueness
import FromAxioms.ChainLaw

/-!
# Polynomial continuation of finite correlations

Addition and multiplication are carried out inside the open tube.
Only after the subtractions do we take a distributional boundary.
This avoids any product of distributions on the real edge.
-/
namespace FromAxioms.SchwingerTube
open Filter Topology
open FiniteTube (axis Bound)
open FiniteIdentity (Distribution Moments Represents)
open SchwingerUniqueness (Regular FullSupport)
open HeatWords (domain)
open SmearFourth (Weak)
noncomputable section
variable {ι : Type} [Fintype ι]
  {W V : (ι → ℂ) → ℂ} {M N : Moments ι}

theorem increase {d e : ℕ} {B : ℝ} (b : 0 ≤ B) (g : Bound W d B) (p : d ≤ e) :
    Bound W e B := by
  intro z y a c h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a.le c p) (norm_nonneg _)).trans
    ((g z y a c h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) p) b))

theorem difference (h : Regular W) (k : Regular V) :
    Regular (fun z => W z - V z) := by
  obtain ⟨d,A,a,u⟩ := h.growth
  obtain ⟨e,B,b,v⟩ := k.growth
  refine ⟨h.analytic.sub k.analytic,d+e,A+B,add_nonneg a b,fun z y p q f => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_pos p _).le).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (increase a u (Nat.le_add_right d e) z y p q f)
    (increase b v (Nat.le_add_left e d) z y p q f)

theorem product (h : Regular W) (k : Regular V) :
    Regular (fun z => W z * V z) := by
  obtain ⟨d,A,a,u⟩ := h.growth
  obtain ⟨e,B,b,v⟩ := k.growth
  refine ⟨h.analytic.mul k.analytic,d+e,A*B,mul_nonneg a b,fun z y p q f => ?_⟩
  rw [norm_mul,pow_add,pow_add,mul_mul_mul_comm,mul_mul_mul_comm A]
  exact mul_le_mul (u z y p q f) (v z y p q f) (by positivity) (by positivity)

theorem shifted (h : Regular W) (r : ι → ℝ) (p : ∀ i, 0 ≤ r i) :
    Regular (fun z => W (z + axis r)) := by
  have e (z : ι → ℂ) (i : ι) : ((z+axis r) i).im = (z i).im - r i := by
    simp [axis,sub_eq_add_neg]
  have m : Set.MapsTo (fun z => z + axis r) (domain ι) (domain ι) := by
    intro z hz i
    change ((z + axis r) i).im < 0
    rw [e]
    exact (sub_le_self _ (p i)).trans_lt (hz i)
  obtain ⟨d,B,b,g⟩ := h.growth
  refine ⟨h.analytic.comp (f := fun z => z + axis r) (by fun_prop) m,
    d,B * (1+‖axis r‖)^d,by positivity,fun z y a c q => ?_⟩
  have u (i) : y ≤ -((z + axis r) i).im := by
    rw [e]
    exact (q i).trans (neg_le_neg (sub_le_self _ (p i)))
  apply (g _ y a c u).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [norm_add_le z (axis r),
      mul_nonneg (norm_nonneg (axis r)) (norm_nonneg z)]) _) b

def Continues (M : Moments ι) :=
  ∃ W, Regular W ∧ ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = M s

theorem Continues.sub (a : Continues M) (b : Continues N) : Continues (M-N) := by
  obtain ⟨W,h,e⟩ := a
  obtain ⟨V,k,f⟩ := b
  exact ⟨_,difference h k,fun s p => congrArg₂ (· - ·) (e s p) (f s p)⟩

theorem Continues.mul (a : Continues M) (b : Continues N) : Continues (M*N) := by
  obtain ⟨W,h,e⟩ := a
  obtain ⟨V,k,f⟩ := b
  exact ⟨_,product h k,fun s p => congrArg₂ (· * ·) (e s p) (f s p)⟩

theorem Continues.congr (a : Continues M) (e : ∀ s, (∀ i, 0 < s i) → M s = N s) :
    Continues N := by
  obtain ⟨W,h,g⟩ := a
  exact ⟨W,h,fun s p => (g s p).trans (e s p)⟩

theorem Continues.delay (a : Continues M) {r : ι → ℝ} (p : ∀ i, 0 ≤ r i) :
    Continues (fun s => M (s+r)) := by
  obtain ⟨W,h,e⟩ := a
  refine ⟨_,shifted h r p,fun s q => ?_⟩
  have u : axis s + axis r = axis (s+r) := by
    funext i
    simp only [Pi.add_apply,axis,Complex.ofReal_add]
    ring
  rw [u]
  exact e _ (fun i => add_pos_of_pos_of_nonneg (q i) (p i))

theorem chain {t : ℝ} (ht : Weak t) (j : ι) (v u : FieldProducts.Packet)
    (w : List (ScalarChain.Slab ι)) : Continues (ChainTube.moment ht j v u w) := by
  let A := ScalarTransfer.build ht
  obtain ⟨d,h⟩ := ChainTube.family A j v u w
  exact ⟨ChainTube.continuation A j v u w,⟨ChainTube.holomorphic A j v u w,
    d,FiniteTube.growth h⟩,ChainTube.euclidean A j v u w⟩

omit [Fintype ι] in
theorem axis_mem {s : ι → ℝ} (p : ∀ i, 0 < s i) : axis s ∈ domain ι :=
  fun i => PacketUniqueness.below (p i)

theorem representation {L : Distribution ι} (h : Regular W) (l : SchwingerUniqueness.Trace W L)
    (e : ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = M s) :
    Represents M L := by
  obtain ⟨d,B,b,w⟩ := h.growth
  exact ⟨W,h.analytic,e,fun p _ => SchwartzEdge.integrable
    (FiniteEdge.family h.analytic b w) p,l⟩

theorem Continues.canonical (a : Continues M) :
    ∃! L, Represents M L := by
  obtain ⟨W,h,e⟩ := a
  obtain ⟨L,l⟩ := SchwingerUniqueness.boundary h
  have r := representation h l e
  exact ⟨L,r,fun _ u => FiniteIdentity.unique u r (fun _ _ => rfl)⟩

theorem Continues.detects (a : Continues M) {L : Distribution ι} (b : Represents M L)
    {s : ι → ℝ} (p : ∀ i, 0 < s i) (w : M s ≠ 0) : FullSupport L := by
  obtain ⟨W,h,e⟩ := a
  obtain ⟨R,l⟩ := SchwingerUniqueness.boundary h
  rw [FiniteIdentity.unique b (representation h l e) (fun _ _ => rfl)]
  exact SchwingerUniqueness.full_support h l (axis_mem p) (by rw [e s p]; exact w)

theorem Continues.continuousAt (a : Continues M) {s : ι → ℝ} (p : ∀ i, 0 < s i) :
    ContinuousAt M s := by
  obtain ⟨W,h,e⟩ := a
  have c : Continuous (axis (ι := ι)) := continuous_pi fun i => by unfold axis; fun_prop
  have k := (h.analytic.differentiableAt
    (FiniteTube.open_domain.mem_nhds (axis_mem p))).continuousAt.comp (c.continuousAt (x := s))
  refine k.congr ?_
  have u : ∀ᶠ v : ι → ℝ in 𝓝 s, ∀ i, 0 < v i :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (p i))
  exact u.mono fun v hv => e v hv

theorem Continues.shift_nonzero (a : Continues M) {r : ι → ℝ} (p : ∀ i, 0 < r i)
    (h : M r ≠ 0) : ∃ s, (∀ i, 0 < s i) ∧ M (s+r) ≠ 0 := by
  have t : Tendsto (fun δ : ℝ => (fun _ : ι => δ) + r) (𝓝[>] 0) (𝓝 r) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) ((tendsto_id (x := 𝓝 (0:ℝ))).add_const (r i)))
  have q := ((a.continuousAt p).tendsto.comp t).eventually
    (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ))) |>.mem_nhds h)
  obtain ⟨δ,j,k⟩ := (q.and self_mem_nhdsWithin).exists
  exact ⟨_,fun _ => k,j⟩

end
end FromAxioms.SchwingerTube
