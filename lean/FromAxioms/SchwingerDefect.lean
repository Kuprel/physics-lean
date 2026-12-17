import FromAxioms.SchwingerBlocks
import FromAxioms.JointMesh

/-!
# The connected four-point function cannot be a contact term

The tree estimate and a uniform fourth-power row sum bound the
pointwise connected density, including for repeated arguments.
Consequently its continuum action on a joint compact test is
controlled by the integral of the absolute value of the test.
-/
namespace FromAxioms.SchwingerDefect
open Filter Topology Finset MeasureTheory
open QuarticLattice (Site spacing)
open BulkDistribution (Plane Test point Φ)
open BulkState (state)
open SchwingerGrowth (Points Joint tensor sample monomial mesh seminorm)
open SchwingerBlocks (W ρ M δ)
open SchwingerApprox (Sums Local)
open SmearFourth (Weak E)
open PositiveSmear (D w wp)
open TorusDecay (B bpos)
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def density (t : ℝ) (i j k l : Site n) := LatticeSkeleton.deficit 1 t (w n) wp i j k l

def price (t : ℝ) := 24*t*(64*B)

include ht in
theorem row (i : Site n) : ∑ z, w n z * D t i z ^ 4 ≤ 16*B := by
  have h := UniformClustering.trial le_rfl ht.1.le ht.2.1
    (wp (n := n)) (fun _ => le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (TreeConvolution.mass le_rfl (w := w n) (fun _ => le_rfl) i)
    (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have p : 0 ≤ D t i z := by
    rw [← BulkCorrelations.pair ht]
    exact (BulkCorrelations.model n ht).first le_rfl i z
  have q : TorusDecay.u i z ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [TorusDecay.positive i z] : -TorusDecay.dist i z / 16 ≤ 0)
  have d := UniformFourth.powers (MassiveGreen.nonneg zero_lt_one i z) (TorusDecay.one i z)
    (Real.exp_pos _).le q p (h.upper i z)
  exact (mul_le_mul_of_nonneg_left d.2 (wp z)).trans_eq (mul_left_comm _ _ _)

theorem four (x y z u : ℝ) : x*y*z*u ≤ x^4+y^4+z^4+u^4 := by
  linarith only [sq_nonneg (x*y-z*u),sq_nonneg (x^2-y^2),sq_nonneg (z^2-u^2),
    sq_nonneg (x^2),sq_nonneg (y^2),sq_nonneg (z^2),sq_nonneg (u^2)]

include ht in
theorem bound (i j k l : Site n) : 0 ≤ density t i j k l ∧ density t i j k l ≤ price t := by
  have h := LatticeSkeleton.skeleton zero_lt_one ht.1.le wp i j k l
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) ht.1.le))⟩
  have u : (∑ z, w n z * D t i z ^ 4) + (∑ z, w n z * D t j z ^ 4) +
      (∑ z, w n z * D t k z ^ 4) + (∑ z, w n z * D t l z ^ 4) ≤ 64*B := by
    linarith only [row ht i,row ht j,row ht k,row ht l]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib] at u
  apply le_trans _ u
  apply sum_le_sum
  intro z _
  change w n z * D t i z * D t z j * D t z k * D t z l ≤ _
  rw [PositiveSmear.symm t z j,PositiveSmear.symm t z k,PositiveSmear.symm t z l]
  simpa only [mul_add,mul_assoc] using mul_le_mul_of_nonneg_left
    (four (D t i z) (D t j z) (D t k z) (D t l z)) (wp z)

/-- Minus the fourth cumulant tested on all four arguments together. -/
def deficit (t : ℝ) (n : ℕ) (F : Points 4 → ℝ) :=
  ∑ j : Fin 4 → Site n, ((spacing n^2)^4 * F (point ∘ j)) *
    density t (j 0) (j 1) (j 2) (j 3)

include ht in
theorem estimate (n : ℕ) (F : Points 4 → ℝ) :
    |deficit t n F| ≤ price t * ∑ j : Fin 4 → Site n, (spacing n^2)^4 * |F (point ∘ j)| := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  obtain ⟨a,b⟩ := bound ht (j 0) (j 1) (j 2) (j 3)
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (by positivity : 0 ≤ (spacing n^2)^4),
    mul_comm (price t)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

abbrev Perm := Equiv.Perm (Fin 4)
def cycle : Perm := ⟨![0,2,3,1],![0,3,1,2],by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

def block {α : Type} (σ : Perm) :
    (Fin 4 → α) ≃ (Fin 2 → α) × (Fin 2 → α) where
  toFun j := (![j (σ 0),j (σ 1)],![j (σ 2),j (σ 3)])
  invFun p := ![p.1 0,p.1 1,p.2 0,p.2 1] ∘ σ.symm
  left_inv j := by
    funext i
    obtain ⟨l,rfl⟩ := σ.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    fin_cases l <;> rfl
  right_inv p := by
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    ext i <;> fin_cases i <;> rfl

theorem cartesian {α : Type} [Fintype α] (u v : α → ℝ) :
    (∑ i, u i) * (∑ i, v i) = ∑ z : α × α, u z.1 * v z.2 := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

theorem contraction (t : ℝ) (n : ℕ) (f : Fin 4 → Plane → ℝ) (σ : Perm) :
    (∑ j : Fin 4 → Site n, ((spacing n^2)^4 * tensor f (point ∘ j)) *
      (D t (j (σ 0)) (j (σ 1)) * D t (j (σ 2)) (j (σ 3)))) =
    sample t n (tensor ![f (σ 0),f (σ 1)]) * sample t n (tensor ![f (σ 2),f (σ 3)]) := by
  rw [SchwingerGrowth.sample,SchwingerGrowth.sample,cartesian]
  apply Fintype.sum_equiv (block σ)
  intro j
  have r (i : Fin 2 → Site n) : E t (monomial i) = D t (i 0) (i 1) := by
    have e : monomial i = fun x => x (i 0)*x (i 1) := by
      funext x
      exact Fin.prod_univ_two (fun l => x (i l))
    rw [e]
    rfl
  have e : tensor f (point ∘ j) = ∏ i, f (σ i) (point (j (σ i))) :=
    (Equiv.prod_comp σ (fun i => f i (point (j i)))).symm
  rw [e,Fin.prod_univ_four]
  simp only [r,tensor,Fin.prod_univ_two,Function.comp_apply,block,Equiv.coe_fn_mk,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

def covariance (t : ℝ) (f g : Test) (n : ℕ) := sample t n (tensor ![⇑f,⇑g])

def crossed (t : ℝ) (f : Fin 4 → Test) (σ : Perm) (n : ℕ) :=
  covariance t (f (σ 0)) (f (σ 1)) n * covariance t (f (σ 2)) (f (σ 3)) n

theorem expansion (t : ℝ) (n : ℕ) (f : Fin 4 → Test) :
    deficit t n (tensor (fun i => f i)) =
      crossed t f 1 n + crossed t f cycle n + crossed t f cycle.symm n -
        sample t n (tensor (fun i => f i)) := by
  let g := fun i => ⇑(f i)
  have r (σ : Perm) := (contraction t n g σ).symm
  have four (j : Fin 4 → Site n) :
      E t (monomial j) = LatticeSkeleton.four 1 t (w n) wp (j 0) (j 1) (j 2) (j 3) := by
    apply congrArg (E t) (a₂ := fun x => x (j 0)*x (j 1)*(x (j 2)*x (j 3)))
    funext x
    simp only [monomial,Fin.prod_univ_four,mul_assoc]
  unfold crossed covariance
  rw [r,r,r,SchwingerGrowth.sample,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [four,density,LatticeSkeleton.deficit]
  simp only [mul_sub,mul_add]
  rfl

def two (f g : Test) := state ht (Φ ht f * Φ ht g)

def pairing (f : Fin 4 → Test) (σ : Perm) :=
  two ht (f (σ 0)) (f (σ 1)) * two ht (f (σ 2)) (f (σ 3))

def connected (f : Fin 4 → Test) :=
  state ht (∏ i, Φ ht (f i)) - (pairing ht f 1 + pairing ht f cycle + pairing ht f cycle.symm)

include hs in
theorem two_limit (f g : Test) : Tendsto (covariance t f g) atTop (𝓝 (two ht f g)) := by
  have h := SchwingerBlocks.pure ht hs ![f,g]
  rw [Fin.prod_univ_two] at h
  have e : (fun i => ⇑(![f,g] i)) = ![⇑f,⇑g] := by funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

include hs in
theorem on_tensor (f : Fin 4 → Test) :
    Tendsto (fun n => deficit t n (tensor (fun i => f i))) atTop (𝓝 (-connected ht f)) := by
  have p (σ : Perm) : Tendsto (crossed t f σ) atTop (𝓝 (pairing ht f σ)) :=
    (two_limit ht hs _ _).mul (two_limit ht hs _ _)
  rw [connected,neg_sub]
  simp_rw [expansion]
  exact (((p 1).add (p cycle)).add (p cycle.symm)).sub (SchwingerBlocks.pure ht hs f)

include ht hs in
theorem simple {F : Points 4 → ℝ} (h : Sums Local F) :
    ∃ c, Tendsto (fun n => deficit t n F) atTop (𝓝 c) := by
  induction h with
  | pure f p => exact ⟨_,on_tensor ht hs (fun i => (p i).2.toSchwartzMap (p i).1)⟩
  | add _ _ a b =>
    refine ⟨_, (a.choose_spec.add b.choose_spec).congr fun n => ?_⟩
    simp only [deficit,mul_add,add_mul,sum_add_distrib]
  | scale r _ a =>
    refine ⟨_, (a.choose_spec.const_mul r).congr fun n => ?_⟩
    rw [deficit,deficit,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem mass : ∀ᶠ n in atTop,
    (∑ j : Fin 4 → Site n, (spacing n^2)^4 * W (point ∘ j)) ≤ M^4 := by
  filter_upwards [SchwingerBlocks.shifted 0] with n h
  simp only [sub_zero] at h
  have e := Fintype.prod_sum (fun _ : Fin 4 => mesh n ρ)
  simp only [mesh,prod_const,prod_mul_distrib,card_univ,Fintype.card_fin] at e
  exact e.symm.le.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => h.pos i) h.total 4)

def action (t : ℝ) (F : Points 4 → ℝ) := limUnder atTop (fun n => deficit t n F)

include ht hs in
theorem converges (F : Joint 4) :
    Tendsto (fun n => deficit t n F) atTop (𝓝 (action t F)) := by
  obtain ⟨f,u,g⟩ := SchwingerBlocks.choose F
  choose r v using fun m => simple ht hs (g m)
  have z : Tendsto (fun m => price t * (δ m * M^4)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      (SchwingerBlocks.small.mul_const (M^4)).const_mul (price t)
  refine (SchwingerBlocks.exchange z ?_ v (x := fun n => deficit t n F)).1
  intro m
  filter_upwards [mass] with n h
  have e : deficit t n F - deficit t n (f m) = deficit t n (fun x => F x - f m x) := by
    simp only [deficit,mul_sub,sub_mul,sum_sub_distrib]
  rw [Real.dist_eq,e]
  have hp : 0 ≤ price t := by
    unfold price
    exact mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (mul_nonneg (by norm_num) TorusDecay.bpos.le)
  refine (estimate ht n _).trans (mul_le_mul_of_nonneg_left ?_ hp)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (SchwingerBlocks.dpos m).le)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (δ m)]
  exact mul_le_mul_of_nonneg_left (u _ _) (by positivity)

include ht hs in
theorem continuous_bound (F G : Joint 4) (a : HasCompactSupport ⇑F) (b : HasCompactSupport ⇑G) :
    |action t F - action t G| ≤ price t * ∫ x, |F x - G x| := by
  have c := JointMesh.limit (F := fun x => |F x-G x|)
    (F.continuous.sub G.continuous).abs (a.sub b).abs
  refine le_of_tendsto_of_tendsto' ((converges ht hs F).sub (converges ht hs G)).abs
    (c.const_mul (price t)) fun n => ?_
  have e := estimate ht n (fun x => F x - G x)
  simp only [deficit,mul_sub,sub_mul,sum_sub_distrib] at e
  exact e

include ht hs in
theorem uniform (F : Joint 4) :
    |action t F| ≤ (price t * (2^16 * M^4)) * seminorm F := by
  have p : 0 ≤ seminorm F := apply_nonneg _ _
  have u (x : Points 4) : |F x| ≤ (2^16 * seminorm F) * W x := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (16,0)) (k := 16) (n := 0) le_rfl le_rfl F x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    refine (le_mul_of_one_le_left (abs_nonneg _) (SchwingerBlocks.radial x)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (SchwingerBlocks.wpos _).le
  have q : 0 ≤ price t := by
    unfold price
    exact mul_nonneg (mul_nonneg (by norm_num) ht.1.le) (mul_nonneg (by norm_num) TorusDecay.bpos.le)
  apply le_of_tendsto (converges ht hs F).abs
  filter_upwards [mass] with n h
  rw [show (price t * (2^16*M^4))*seminorm F = price t * ((2^16*seminorm F)*M^4) by ring]
  refine (estimate ht n _).trans (mul_le_mul_of_nonneg_left ?_ q)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2^16 * seminorm F))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (2^16 * seminorm F)]
  exact mul_le_mul_of_nonneg_left (u _) (by positivity)

/-- The connected distribution, with the usual sign. -/
def cumulant : Joint 4 →L[ℝ] ℝ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun F => -action t F) ?_ ?_ ?_
  · intro F G
    have e : action t (F+G : Joint 4) = action t F + action t G := by
      refine tendsto_nhds_unique (converges ht hs (F+G))
        (((converges ht hs F).add (converges ht hs G)).congr fun n => ?_)
      simp only [deficit,add_apply,mul_add,add_mul,sum_add_distrib]
    simp only [e,neg_add]
  · intro a F
    have e : action t (a • F : Joint 4) = a * action t F := by
      refine tendsto_nhds_unique (converges ht hs (a • F))
        (((converges ht hs F).const_mul a).congr fun n => ?_)
      simp only [deficit,smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [e,smul_eq_mul,mul_neg,RingHom.id_apply]
  · have p := ht.1
    have b := TorusDecay.bpos
    refine ⟨Finset.Iic (16,0),price t * (2^16 * M^4),by unfold price; positivity,fun F => ?_⟩
    rw [Real.norm_eq_abs,abs_neg]
    exact uniform ht hs F

theorem identifies (f : Fin 4 → Test) (F : Joint 4)
    (e : ∀ x, F x = ∏ i, f i (x i)) : cumulant ht hs F = connected ht f := by
  change -action t F = _
  have h := converges ht hs F
  have b : ⇑F = tensor (fun i => f i) := funext e
  rw [b] at h
  rw [b,tendsto_nhds_unique h (on_tensor ht hs f),neg_neg]

end
end FromAxioms.SchwingerDefect
