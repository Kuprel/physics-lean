import FromAxioms.ScalarTransfer

/-!
# A positive-time source that survives the reflected quotient

Average over a thin time strip of fixed physical width. Its free
variance is bounded below by the plateau energy test. Reflecting and
translating the strip changes the covariance by at most the square
root of a discrete gradient estimate times the variance.
-/
namespace FromAxioms.ThinBand
open QuarticLattice MassiveGreen PlateauProbe Finset Matrix
open ForwardShift PositiveTime BulkState
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ}

def width := rounded (1/10000)
theorem small (n : ℕ) : width n ≤ n+1 := by
  unfold width rounded
  rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) n]

def size (n : ℕ) := (width n:ℝ) * spacing n

theorem lower (n : ℕ) : 1/10000 ≤ size n := by
  unfold size width rounded spacing
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem upper (hn : 10000 ≤ n) : size n ≤ 1/1000 := by
  unfold size width rounded spacing
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have a : (10000:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [a,Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/10000 * ((n:ℝ)+1))]

abbrev Strip (n : ℕ) := Fin (width n) × Fin (n+1)

def emb (n : ℕ) : Strip n ↪ Site n :=
  (Function.Embedding.prodMap
    (show Fin (width n) ↪ Fin (n+1) from ⟨Fin.castLE (small n),
      fun _ _ h => Fin.ext (congrArg (@Fin.val (n+1)) h)⟩)
    (Function.Embedding.refl _)).trans (square n)

def f (n : ℕ) (i : Site n) := if i ∈ univ.map (emb n) then spacing n^2 else 0

theorem pos (i : Site n) : 0 ≤ f n i := by unfold f; split <;> positivity

theorem integrate (g : Site n → ℝ) :
    ∑ i, f n i * g i = spacing n ^ 2 * ∑ u : Strip n, g (emb n u) := by
  simp only [f,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,sum_map,mul_sum]

theorem mass (n : ℕ) : ∑ i, f n i = size n := by
  have h := integrate (n := n) (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at h
  rw [h]
  simp only [size,spacing,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem sample (n : ℕ) : BulkCorrelations.Sample 1 (f n) := by
  refine ⟨pos,fun i => ?_,?_⟩
  · unfold f; rw [one_mul]; split <;> first | exact le_rfl | positivity
  rw [mass,size,spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast small n

def word : Word where
  M := 1
  f := f
  h := sample
  support := by
    refine ⟨1,Filter.Eventually.of_forall fun n i h => ?_⟩
    unfold f at h
    split at h
    next u =>
      obtain ⟨x,_,rfl⟩ := mem_map.mp u
      rw [one_mul]
      exact x.1.isLt.le.trans (small n)
    contradiction
  k := 1

theorem plateau (n : ℕ) : f n ⬝ᵥ shape n = size n := by
  have e (x : Strip n) : shape n (emb n x) = 1 := by
    unfold shape
    rw [flat _ (x.1.isLt.trans_le (small n)),flat _ x.2.isLt,mul_one]
  rw [← mass]
  have h := integrate (n := n) (fun _ => 1)
  simp only [mul_one] at h
  unfold dotProduct
  rw [integrate,h]
  simp_rw [e]

def energy (x : Site n → ℝ) (j : Axis n) :=
  ∑ i : Axis n, (x (i+1,j)-x (i,j))^2

theorem energy_le (x : Site n → ℝ) :
    ∑ j, energy x j ≤ x ⬝ᵥ precision n 1 *ᵥ x := by
  rw [precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,gradient_eq,one_mul]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)
  unfold dotProduct energy
  rw [sum_comm,Fintype.sum_prod_type (fun e : Bond n => diff x e*diff x e),
    Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have k := single_le_sum (s := univ) (f := fun d : Fin 2 => diff x ((i,j),d) * diff x ((i,j),d))
    (fun _ _ => mul_self_nonneg _) (mem_univ 0)
  simpa [diff,nextSite,neighbor,sq] using k

theorem walk (x : Site n → ℝ) (i j : Axis n) (d : ℕ) (hd : d ≤ (n+1)*(n+1)) :
    (x (i+d,j)-x (i,j))^2 ≤ d*energy x j := by
  let g (k : Axis n) := x (k+1,j)-x (k,j)
  have b : ∑ k ∈ range d, (g (i+k))^2 ≤ energy x j := by
    let e : Fin d ↪ Axis n := ⟨Fin.castLE hd,fun _ _ h => Fin.ext (congrArg (@Fin.val ((n+1)*(n+1))) h)⟩
    let p := e.trans (Equiv.addLeft i).toEmbedding
    have a := sum_le_sum_of_subset_of_nonneg (f := fun z => (g z)^2)
      (subset_univ (univ.map p)) (fun _ _ _ => sq_nonneg _)
    rw [sum_map] at a
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (g (i+k))^2)]
    have v (y : Fin d) : p y = i + (y.val : Axis n) := by
      change i + Fin.castLE hd y = _
      congr 1
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (y.isLt.trans_le hd)]
      rfl
    simp_rw [v] at a
    exact a
  have q := sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1:ℝ)) (fun k => g (i+k))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at q
  have e (k : ℕ) : g (i+k) = x (i+((k+1:ℕ):Axis n),j)-x (i+k,j) := by
    simp [g,add_assoc]
  have t : (∑ k ∈ range d, g (i+k)) = x (i+d,j)-x (i,j) := by
    simp_rw [e]
    simpa using sum_range_sub (fun k : ℕ => x (i+k,j)) d
  rw [t] at q
  exact q.trans (mul_le_mul_of_nonneg_left b (by positivity))

def back (i : Site n) : Site n := TorusReflection.flip n ((tick (width+width)).p n i)

theorem each (hn : 10000 ≤ n) (x : Site n → ℝ) (a : Strip n) :
    (x (emb n a) - x (back (emb n a)))^2 ≤ 4*(width n:ℝ)*energy x (emb n a).2 := by
  let i := (emb n a).1
  let j := (emb n a).2
  let d := i.val + i.val + (width n + width n)
  have hi : i.val < width n := a.1.isLt
  have h : d ≤ 4 * width n := by unfold d; omega
  have hd := h.trans (Nat.mul_le_mul (show 4 ≤ n+1 by omega) (small n))
  have e : (i.val : Axis n) = i := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have u : -(i + ((width n + width n : ℕ) : Axis n)) + d = i := by
    simp only [d,Nat.cast_add,e]
    abel
  have b : back (emb n a) = (-(i + ((width n + width n : ℕ) : Axis n)),j) := by
    change (_,(emb n a).2 + 0) = _
    rw [add_zero]
    rfl
  rw [b]
  have p := walk x (-(i + ((width n + width n : ℕ) : Axis n))) j d hd
  rw [u] at p
  exact p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem band_energy (x : Site n → ℝ) :
    ∑ a : Strip n, energy x (emb n a).2 ≤ (width n:ℝ)*(x ⬝ᵥ precision n 1 *ᵥ x) := by
  have hd : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  let e : Fin (n+1) ↪ Axis n :=
    ⟨Fin.castLE hd,fun _ _ h => Fin.ext (congrArg (@Fin.val ((n+1)*(n+1))) h)⟩
  have z := sum_le_sum_of_subset_of_nonneg (f := energy x) (subset_univ (univ.map e))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_map] at z
  rw [Fintype.sum_prod_type]
  change ∑ _ : Fin (width n), ∑ j : Fin (n+1), energy x (e j) ≤ _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (z.trans (energy_le x)) (by positivity)

theorem grad (hn : 10000 ≤ n) (x : Site n → ℝ) :
    (∑ i, f n i*(x i-x (back i)))^2 ≤ 4*size n^3*(x ⬝ᵥ precision n 1 *ᵥ x) := by
  let g (a : Strip n) := x (emb n a) - x (back (emb n a))
  have q := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at q
  have r := sum_le_sum (s := univ) (fun a _ => each hn x a)
  rw [← mul_sum] at r
  have s := r.trans (mul_le_mul_of_nonneg_left (band_energy x) (by positivity))
  rw [integrate,mul_pow]
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left s (by positivity)))
    (sq_nonneg _)).trans_eq ?_
  unfold size spacing
  field_simp

theorem variance_bound {v : Site n → ℝ} (u : precision n 1 *ᵥ v = f n) :
    size n^2 ≤ 45 * (f n ⬝ᵥ v) := by
  let P := precision n 1
  let r := size n
  have p := QuarticLattice.positive n (show (0:ℝ)<1 by norm_num)
  have k : v ⬝ᵥ P *ᵥ shape n = f n ⬝ᵥ shape n := by
    rw [Matrix.dotProduct_mulVec,← mulVec_transpose,← Matrix.conjTranspose_eq_transpose_of_trivial,
      show Pᴴ = P from p.isHermitian,u]
  have h : 0 ≤ ((45:ℝ) • v - r • shape n) ⬝ᵥ P *ᵥ ((45:ℝ) • v - r • shape n) := by
    simpa only [star_trivial] using p.posSemidef.dotProduct_mulVec_nonneg
      ((45:ℝ) • v - r • shape n)
  change P *ᵥ v = f n at u
  rw [mulVec_sub,mulVec_smul,mulVec_smul,u,sub_dotProduct,dotProduct_sub,dotProduct_sub] at h
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,k,dotProduct_comm v (f n),
    dotProduct_comm (shape n) (f n),plateau] at h
  unfold r P at h
  have e := mul_le_mul_of_nonneg_left (PositiveSmear.energy n) (sq_nonneg (size n))
  linarith only [h,e]

def cross (G : Site n → Site n → ℝ) := ∑ i, f n i * ∑ j, f n j * G (back i) j

private theorem compare {r a b : ℝ} (h : r ≤ 1/1000) (v : r^2 ≤ 45*a)
    (q : (a-b)^2 ≤ 4*r^3*a) : r^2/90 ≤ b := by
  have ha : 0 ≤ a := by linarith only [v,sq_nonneg r]
  have hr : 4*r^3 ≤ a/4 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r),v,ha]
  have hb := le_of_sq_le_sq (q.trans ((mul_le_mul_of_nonneg_right hr ha).trans_eq
    (show a/4*a = (a/2)^2 by ring))) (by positivity)
  linarith only [hb,v]

theorem free (hn : 10000 ≤ n) : size n^2/90 ≤ cross (n := n) (green 1) := by
  let v := (precision n 1)⁻¹ *ᵥ f n
  have p := QuarticLattice.positive n (show (0:ℝ)<1 by norm_num)
  have u : precision n 1 *ᵥ v = f n := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),one_mulVec]
  have h (i : Site n) : ∑ j, f n j * green 1 (back i) j = v (back i) := by
    apply sum_congr rfl
    intro j _
    rw [GreenScales.symmetric zero_lt_one j (back i),mul_comm]
    rfl
  have a := grad hn v
  simp only [mul_sub,sum_sub_distrib,u,dotProduct_comm v (f n)] at a
  unfold cross
  simp_rw [h]
  exact compare (upper hn) (variance_bound u) a

open UniformClustering
open PositiveSmear (D w wp)
open BulkSymmetry StableTilt QuarticGibbs Filter
open SmearFourth (E Weak)
variable {t : ℝ} (ht : Weak t)

include ht in
theorem bulk (hn : 10000 ≤ n) : (1/10000:ℝ)^2/100 ≤ cross (n := n) (D t) := by
  have v (i j : Site n) : green 1 i j ≤ D t i j + t*rate := by
    have q := first (m := 1) le_rfl ht.1.le ht.2.1 (w := w n) wp (fun _ => le_rfl)
      (trial le_rfl ht.1.le ht.2.1 wp (fun _ => le_rfl)) i j
    have x : |D t i j - green 1 i j| ≤ t*rate :=
      (le_mul_of_one_le_left (abs_nonneg _) (TorusDecay.one i j)).trans q
    exact sub_le_iff_le_add'.mp ((neg_sub _ _).symm.le.trans ((neg_le_abs _).trans x))
  have a := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum
    (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (v (back i) j) (pos j))) (pos i))
  simp only [mul_add,sum_add_distrib,← sum_mul,mass] at a
  have c := free hn
  have b := mul_le_mul_of_nonneg_right ht.2.2.1 (sq_nonneg (size n))
  have d := pow_le_pow_left₀ (by norm_num) (lower n) 2
  unfold cross at c ⊢
  linarith only [a,b,c,d]

def shifted := Motion.act ht mirror (T ht (width+width) (field ht sample))

theorem readout (n : ℕ) :
    eval ht (shifted ht * field ht sample) n = cross (n := n) (D t) := by
  let g (i : Site n) (x : Space n) := ∑ j, f n j * SecondGriffiths.pair (back i) j x
  have a (i : Site n) : Observable (law n 1) (g i) :=
    Observable.sum (F := fun j x => f n j * SecondGriffiths.pair (back i) j x)
      fun j => (Observable.const _ _).mul (SecondGriffiths.obs 1 _ _)
  have b (i : Site n) : E t (g i) = ∑ j, f n j * D t (back i) j :=
    StableTilt.linear (grid n 1).stable ht.1.le (f n) (SecondGriffiths.obs 1 (back i))
  have h : (shifted ht * field ht sample).val n = fun x => ∑ i, f n i * g i x := by
    funext x
    change (∑ i, f n i * x (back i)) * (∑ j, f n j * x j) = _
    rw [sum_mul]
    simp only [g,SecondGriffiths.pair,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [eval,h]
  have k : E t (fun x => ∑ i, f n i * g i x) = ∑ i, f n i * E t (g i) :=
    StableTilt.linear (grid n 1).stable ht.1.le (f n) a
  rw [k]
  simp_rw [b]
  rfl

theorem surviving :
    (1/10000:ℝ)^2/100 ≤ pairing ht (atom ht word) (T ht (width+width) (atom ht word)) := by
  have z : atom ht word = field ht sample := by
    change center ht (field ht sample ^ 1) = _
    rw [pow_one,center,BulkState.centered,zero_smul,sub_zero]
  rw [z,pairing,mul_comm]
  change _ ≤ state ht (shifted ht * field ht sample)
  apply ge_of_tendsto (BulkState.tendsto ht _)
  filter_upwards [(eventually_ge_atTop 10000).filter_mono
    ((SchwingerLimit.refines _).trans QuarticTori.large)] with n hn
  rw [readout]
  exact bulk ht hn


open ScalarTransfer (Step words Model)
open scoped InnerProductSpace

def source : words ht := ⟨atom ht word,Future.atom word⟩

def step : Step := ⟨1/10000,width,by norm_num,represents _⟩

theorem overlap (A : Model ht) :
    (1/10000:ℝ)^2/100 ≤ ⟪A.j (source ht), A.U (step.add step) (A.j (source ht))⟫_ℝ := by
  rw [A.action,A.gram]
  exact surviving ht

theorem nonzero (A : Model ht) : A.U (step.add step) ≠ 0 ∧ Nontrivial A.H := by
  have a := overlap ht A
  constructor
  · intro h
    rw [h,_root_.zero_apply,inner_zero_right] at a
    norm_num at a
  · refine ⟨A.j (source ht),0,fun h => ?_⟩
    rw [h,inner_zero_left] at a
    norm_num at a

/-- A reflected correlation at a fixed positive time bounds the transfer
away from zero for every sufficiently weak positive interaction. -/
theorem transfer_exists :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := ScalarTransfer.build ht
      Nontrivial A.H ∧ A.U (step.add step) ≠ 0 ∧
      IsSelfAdjoint (A.U (step.add step)) ∧
      (∀ x, 0 ≤ ⟪x,A.U (step.add step) x⟫_ℝ) ∧
      ‖A.U (step.add step)‖ ≤ Real.exp (-1/80000) ∧ Real.exp (-1/80000) < 1 := by
  obtain ⟨ε,p,q⟩ := SmearFourth.interval
  refine ⟨ε,p,fun t h => ?_⟩
  let ht := q t h
  let A := ScalarTransfer.build ht
  have k := nonzero ht A
  refine ⟨ht,k.2,k.1,A.adjoint _,A.positive step,?_,Real.exp_lt_one_iff.mpr (by norm_num)⟩
  exact (A.bound _).trans_eq (by norm_num [step,Step.add])

end
end FromAxioms.ThinBand
