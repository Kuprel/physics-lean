import FromAxioms.SchwingerPositive
import FromAxioms.SchwingerCluster

/-!
# Vectors for joint positive-time tests

First realize finite sums of compact future products in the transfer
Hilbert space. The reflected norm is controlled by a weighted uniform
norm, so the same approximation that constructs the joint Schwinger
functions also converges in Hilbert norm.
-/
namespace FromAxioms.SchwingerVectors
open Filter Topology Finset
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open BulkPackets (Slab)
open PlaneReflection (θ reflect)
open FieldProducts (Packet ket)
open SchwingerGrowth (Points Joint tensor sample)
open SchwingerBlocks (Fits Reads pair W δ ceiling)
open SchwingerPositive (Future Forward norm_flip)
open SchwingerFunctions (value)
open scoped InnerProductSpace
noncomputable section
variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

abbrev A := ScalarTransfer.build ht
abbrev K := ScalarHamiltonian.K (A ht)
abbrev heat := ScalarHamiltonian.flow (A ht)

/-- An algebraic representative before passing to the norm closure. -/
inductive Rep : (Points k → ℝ) → K ht → Prop
  | word (f : Fin k → Test) (p : ∀ i, Slab (f i)) :
      Rep (tensor (fun i => f i)) (ket (A ht) ⟨k,f,p⟩)
  | add {F G x y} : Rep F x → Rep G y → Rep (fun z => F z + G z) (x+y)
  | scale (r : ℝ) {F x} : Rep F x → Rep (fun z => r * F z) ((r:ℂ) • x)

theorem realize {F : Points k → ℝ} (h : SchwingerApprox.Sums Forward F) :
    ∃ x, Rep ht F x := by
  induction h with
  | pure f h =>
    let g (i) : Test := (h i).1.2.toSchwartzMap (h i).1.1
    obtain ⟨r,b⟩ := SchwingerCluster.support g (fun i => (h i).1.2)
    have p (i) : Slab (g i) := by
      refine ⟨⌈r⌉₊,fun z q => ⟨le_of_not_gt (fun e => q ((h i).2 z e)),?_⟩⟩
      exact (le_abs_self _).trans ((b i z q).trans (Nat.le_ceil _))
    exact ⟨_,Rep.word g p⟩
  | add _ _ a b => exact ⟨_,a.choose_spec.add b.choose_spec⟩
  | scale r _ a => exact ⟨_,a.choose_spec.scale r⟩

def Matrix (F : Points k → ℝ) (G : Points l → ℝ) (x y : K ht) (s : ℝ) :=
  ∃ c : ℝ, Reads t (pair F G θ (s,0)) c ∧ ⟪x,(heat ht).T s y⟫_ℂ = (c:ℂ)

section
variable {ht} {F U : Points k → ℝ} {G V : Points l → ℝ} {x y u v : K ht} {s : ℝ}

theorem Matrix.add_left (h : Matrix ht F G x y s) (g : Matrix ht U G u y s) :
    Matrix ht (fun z => F z + U z) G (x+u) y s := by
  obtain ⟨a,p,h⟩ := h
  obtain ⟨b,q,g⟩ := g
  refine ⟨a+b,by rw [SchwingerBlocks.add_first]; exact p.add q,?_⟩
  rw [inner_add_left,h,g,Complex.ofReal_add]

theorem Matrix.add_right (h : Matrix ht F G x y s) (g : Matrix ht F V x v s) :
    Matrix ht F (fun z => G z + V z) x (y+v) s := by
  obtain ⟨a,p,h⟩ := h
  obtain ⟨b,q,g⟩ := g
  refine ⟨a+b,by rw [SchwingerBlocks.add_second]; exact p.add q,?_⟩
  rw [map_add,inner_add_right,h,g,Complex.ofReal_add]

theorem Matrix.scale_left (h : Matrix ht F G x y s) (r : ℝ) :
    Matrix ht (fun z => r * F z) G ((r:ℂ) • x) y s := by
  obtain ⟨a,p,h⟩ := h
  refine ⟨r*a,by rw [SchwingerBlocks.scale_first]; exact p.scale r,?_⟩
  refine (inner_smul_left x ((heat ht).T s y) (r:ℂ)).trans ?_
  rw [h,Complex.conj_ofReal,Complex.ofReal_mul]

theorem Matrix.scale_right (h : Matrix ht F G x y s) (r : ℝ) :
    Matrix ht F (fun z => r * G z) x ((r:ℂ) • y) s := by
  obtain ⟨a,p,h⟩ := h
  refine ⟨r*a,by rw [SchwingerBlocks.scale_second]; exact p.scale r,?_⟩
  rw [map_smul]
  refine (inner_smul_right x ((heat ht).T s y) (r:ℂ)).trans ?_
  rw [h,Complex.ofReal_mul]

include hs in
theorem matrix (h : Rep ht F x) (g : Rep ht G y) (p : 0 ≤ s) :
    Matrix ht F G x y s := by
  induction h with
  | add _ _ a b => exact a.add_left b
  | scale r _ a => exact a.scale_left r
  | word f b =>
    induction g with
    | add _ _ c d => exact c.add_right d
    | scale r _ c => exact c.scale_right r
    | word g c =>
      exact ⟨_,SchwingerBlocks.pure_pair ht hs (fun i => reflect (f i)) g (s,0),
        FieldProducts.matrix (A ht) ⟨_,f,b⟩ ⟨_,g,c⟩ p⟩

end

section
open SchwingerGrowth (majorant)
open PowerClustering (gauss)
open SchwingerBlocks (w_le wpos small dpos ρ)
variable {ht} {F G : Points k → ℝ} {x y : K ht}

theorem Rep.sub (a : Rep ht F x) (b : Rep ht G y) :
    Rep ht (fun z => F z - G z) (x-y) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_one_mul,
    sub_eq_add_neg] using a.add (b.scale (-1))

theorem square_bound {C : ℝ} (p : 0 ≤ C) (b : ∀ z, |F z| ≤ C * W z) (ht : Weak t)
    {r : ℝ} (h : Reads t (pair F F θ 0) r) : r ≤ C^2 * gauss 512 (k+k) := by
  have d (z : Points (k+k)) : |pair F F θ 0 z| ≤ C^2 * majorant z := by
    unfold pair
    rw [abs_mul]
    refine le_trans (mul_le_mul (b _) (b _) (abs_nonneg _)
      (mul_nonneg p (wpos _).le)) ?_
    rw [mul_mul_mul_comm,← sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ (w_le z)
    have e (x : Plane) : ρ (θ x) = ρ x := by rw [ρ,norm_flip,ρ]
    simp only [W,e,sub_zero,Fin.prod_univ_add,le_refl]
  exact (le_abs_self r).trans (le_of_tendsto (Tendsto.abs h)
    (Eventually.of_forall (SchwingerGrowth.domination ht (sq_nonneg _) d)))

include hs in
theorem norm_bound (a : Rep ht F x) {C : ℝ} (p : 0 ≤ C) (b : ∀ z, |F z| ≤ C * W z) :
    ‖x‖^2 ≤ C^2 * gauss 512 (k+k) := by
  obtain ⟨r,h,e⟩ := matrix hs a a (s := 0) le_rfl
  rw [(heat ht).zero] at e
  have u : ‖x‖^2 = r := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm.trans e
  rw [u]
  exact square_bound p b ht h

theorem smaller {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i := by
  unfold δ
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

include hs in
theorem cauchy {P : Joint k} {f : ℕ → Points k → ℝ} {v : ℕ → K ht}
    (a : Fits P f) (b : ∀ m, Rep ht (f m) (v m)) : CauchySeq v := by
  refine Metric.cauchySeq_iff.mpr fun ε p => ?_
  have z := ((small.add small).pow 2).mul_const (gauss 512 (k+k))
  simp only [zero_add,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
  obtain ⟨m,w⟩ := (z.eventually (gt_mem_nhds (pow_pos p 2))).exists
  refine ⟨m,fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  refine lt_of_le_of_lt (norm_bound hs ((b i).sub (b j))
    (add_nonneg (dpos m).le (dpos m).le) ?_) w
  intro x
  rw [add_mul]
  have u (l : ℕ) (h : m ≤ l) : |P x - f l x| ≤ δ m * W x :=
    (a l x).trans (mul_le_mul_of_nonneg_right (smaller h) (wpos _).le)
  simpa only [sub_sub_sub_cancel_left] using
    (abs_sub (P x - f j x) (P x - f i x)).trans (add_le_add (u j hj) (u i hi))

end

open PowerClustering (gauss)

/-- A norm limit of representatives with weighted error going to zero. -/
def Realizes (P : Joint k) (x : K ht) :=
  ∃ (f : ℕ → Points k → ℝ) (v : ℕ → K ht), Fits P f ∧
    (∀ m, Rep ht (f m) (v m)) ∧ Tendsto v atTop (𝓝 x)

variable {P : Joint k} {Q : Joint l}

include hs in
theorem exists_vector (p : Future P) : ∃ x : K ht, Realizes ht P x := by
  choose f a b using fun m => SchwingerPositive.approximate p m
  choose v g using fun m => realize ht (a m)
  obtain ⟨x,c⟩ := cauchySeq_tendsto_of_complete (cauchy hs (P := P) b g)
  exact ⟨x,f,v,b,g,c⟩

def vector (p : Future P) : K ht := (exists_vector ht hs p).choose

theorem represents (p : Future P) : Realizes ht P (vector ht hs p) :=
  (exists_vector ht hs p).choose_spec

variable {ht} {x y : K ht}

include hs in
theorem Realizes.matrix_limit (a : Realizes ht P x) (b : Realizes ht Q y) {s : ℝ} (h : 0 ≤ s) :
    Reads t (pair P Q θ (s,0)) (value t (pair P Q θ (s,0))) ∧
      ⟪x,(heat ht).T s y⟫_ℂ = (value t (pair P Q θ (s,0)) : ℂ) := by
  obtain ⟨f,v,u,r,e⟩ := a
  obtain ⟨g,w,z,q,d⟩ := b
  choose c a b using fun m => matrix hs (r m) (q m) h
  obtain ⟨p,k⟩ := SchwingerBlocks.paired ht u z norm_flip (s,0) a
  have l := e.inner (𝕜 := ℂ) (((heat ht).T s).continuous.continuousAt.tendsto.comp d)
  exact ⟨p,tendsto_nhds_unique (l.congr b) (Complex.continuous_ofReal.continuousAt.tendsto.comp k)⟩

include hs in
theorem Realizes.gram (a : Realizes ht P x) (b : Realizes ht Q y) :
    ⟪x,y⟫_ℂ = (value t (pair P Q θ 0) : ℂ) := by
  have e := (a.matrix_limit hs b (s := 0) le_rfl).2
  rwa [(heat ht).zero] at e

include hs in
theorem Realizes.unique (a : Realizes ht P x) (b : Realizes ht P y) : x = y := by
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,a.gram hs a,a.gram hs b,
    b.gram hs a,b.gram hs b,sub_self]

include hs in
theorem Realizes.bound (a : Realizes ht P x) {C : ℝ}
    (p : 0 ≤ C) (b : ∀ z, |P z| ≤ C * W z) :
    ‖x‖^2 ≤ C^2 * gauss 512 (k+k) := by
  have h := (a.matrix_limit hs a (s := 0) le_rfl).1
  have e := a.gram hs a
  have u : ‖x‖^2 = value t (pair P P θ 0) := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm.trans e
  rw [u]
  exact square_bound p b ht h

end
end FromAxioms.SchwingerVectors
