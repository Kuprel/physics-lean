import math.Passivity

/-!
# Free energy of boxes with bounded interactions across faces

Use energy eigenbases, keeping multiplicities. Changing the boundary need
not preserve the basis or commute with the Hamiltonian. Translation invariance
enters by repeating the same box on every tile. Finite range enters in the
bounded number of couplings per surface cell. No estimate on a partition
function is assumed.
-/
namespace Theory.SpinFreeEnergy
open Matrix Real Passivity Filter Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E G : I → ℝ}

def Z (β : ℝ) (E : I → ℝ) := ∑ i, exp (-β * E i)
def free (β : ℝ) (E : I → ℝ) := -log (Z β E) / β

omit [DecidableEq I] in
theorem pos [Nonempty I] (β : ℝ) (E : I → ℝ) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- Two Hamiltonians in their respective eigenbases. Their difference in
one common frame is a sum of s local terms with expectation bounded by M
in every basis. This includes missing bonds and periodic seam terms. -/
def Boundary (E G : I → ℝ) (s : ℕ) (M : ℝ) :=
  ∃ (U : unitaryGroup I ℂ) (B : Fin s → Matrix I I ℂ),
    diagR E = U.val * diagR G * U.valᴴ + ∑ a, B a ∧
    ∀ a (V : unitaryGroup I ℂ) i, |((V.valᴴ * B a * V.val) i i).re| ≤ M

theorem reverse {s M} (chg : Boundary E G s M) : Boundary G E s M := by
  obtain ⟨U,B,e,b⟩ := chg
  have hu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  refine ⟨star U,fun a => -(U.valᴴ * B a * U.val),?_,?_⟩
  · change diagR G = U.valᴴ * diagR E * (U.valᴴ)ᴴ + _
    rw [e,conjTranspose_conjTranspose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,
      Matrix.sum_mul,Finset.sum_neg_distrib,add_neg_cancel_right]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,hu,Matrix.one_mul,Matrix.mul_one]
  · intro a V i
    have eq := b a (U*V) i
    change |(((U.val * V.val)ᴴ * B a * (U.val * V.val)) i i).re| ≤ M at eq
    simpa only [Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,Complex.neg_re,abs_neg,
      conjTranspose_mul,Matrix.mul_assoc] using eq

omit [DecidableEq I] in
/-- Weighted supporting line to the exponential. -/
theorem jensen (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ∑ i, p i = 1) :
    exp (∑ i, p i * f i) ≤ ∑ i, p i * exp (f i) := by
  let m := ∑ i, p i * f i
  have h (i : I) : p i * f i * exp m + p i * ((1-m)*exp m) ≤ p i * exp (f i) := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (f i - m)) (exp_pos m).le
    rw [← exp_add,add_sub_cancel] at e
    linarith only [mul_le_mul_of_nonneg_left e (hp i)]
  have z := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,s] at z
  change m * exp m + _ ≤ _ at z
  change exp m ≤ _
  linarith only [z]

theorem partition_bound {s M β} (hb : 0 < β) (chg : Boundary E G s M) :
    Z β E ≤ exp (β * (s*M)) * Z β G := by
  obtain ⟨U,B,e,b⟩ := chg
  let W := fun i j => ‖U.val i j‖ ^ 2
  have col (j : I) : ∑ i, W i j = 1 := by
    have eq := congrArg (fun X : Matrix I I ℂ => X j j)
      (show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U)
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,← Complex.ofReal_sum,one_apply_eq] at eq
    unfold W
    exact_mod_cast eq
  have row (i : I) : ∑ j, W i j = 1 := by
    have eq := congrArg (fun X : Matrix I I ℂ => X i i)
      (show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U)
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj',
      ← Complex.ofReal_pow,← Complex.ofReal_sum,one_apply_eq] at eq
    unfold W
    exact_mod_cast eq
  have entry (i : I) : ((U.val * diagR G * U.valᴴ) i i).re = ∑ j, W i j * G j := by
    rw [Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagR,mul_diagonal,conjTranspose_apply,mul_right_comm,Complex.star_def,
      Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have est (i : I) : ∑ j, W i j * G j ≤ E i + s*M := by
    have be (a : Fin s) : -M ≤ (B a i i).re := by
      simpa using (abs_le.mp (b a 1 i)).1
    have z := Finset.sum_le_sum (s := Finset.univ) (fun a _ => be a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at z
    have eq := congrArg (fun X : Matrix I I ℂ => (X i i).re) e
    simp only [Matrix.add_apply,Complex.add_re,entry,Matrix.sum_apply,Complex.re_sum] at eq
    simp only [diagR,diagonal_apply_eq,Complex.ofReal_re] at eq
    linarith
  have line (i : I) : exp (-β * E i) ≤ exp (β*(s*M)) * ∑ j, W i j * exp (-β * G j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (jensen (W i) (fun j => -β*G j) (fun _ => sq_nonneg _) (row i)) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    have eq : ∑ j, W i j * (-β * G j) = -β * ∑ j, W i j * G j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (est i) hb.le]
  unfold Z
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => line i)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [← Finset.sum_mul,col,one_mul]

theorem surface [Nonempty I] {s M β} (hb : 0 < β) (chg : Boundary E G s M) :
    |free β E - free β G| ≤ s*M := by
  have half {A B : I → ℝ} (h : Boundary A B s M) : free β B - free β A ≤ s*M := by
    have e := log_le_log (pos β A) (partition_bound hb h)
    rw [log_mul (exp_pos _).ne' (pos β B).ne',log_exp] at e
    rw [free,free,← sub_div,div_le_iff₀ hb]
    linarith
  exact abs_sub_le_iff.mpr ⟨half (reverse chg),half chg⟩

omit [DecidableEq I] in
theorem copies {L : Type} [Fintype L] (m : ℕ) (e : I ≃ (Fin m → L)) (β : ℝ) (A : L → ℝ) :
    free β (fun i => ∑ j, A (e i j)) = m * free β A := by
  have eq : Z β (fun i => ∑ j, A (e i j)) = (Z β A)^m := by
    unfold Z
    rw [show ∑ i, exp (-β * ∑ j, A (e i j)) =
      ∑ x : Fin m → L, exp (-β * ∑ j, A (x j)) from
      e.sum_comp (fun x => exp (-β * ∑ j, A (x j)))]
    simp only [Finset.mul_sum,Real.exp_sum]
    rw [← Fintype.prod_sum (fun _ : Fin m => fun l => exp (-β * A l)),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [free,eq,log_pow,free]
  ring

/-- Cubes have dimension d+1. Each face has n^d cells. K absorbs the
number of faces and the bounded thickness and multiplicity of a seam.
The Hilbert space at side mn factors into m^(d+1) copies at side n. -/
structure Boxes (d K : ℕ) (M : ℝ) where
  levels : ℕ → ℕ
  openE : ∀ n, Fin (levels n + 1) → ℝ
  periodic : ∀ n, Fin (levels n + 1) → ℝ
  split : ∀ n m, 0 < n → 0 < m →
    ∃ e : Fin (levels (m*n) + 1) ≃ (Fin (m^(d+1)) → Fin (levels n + 1)),
      Boundary (openE (m*n)) (fun i => ∑ j, openE n (e i j)) (m^(d+1) * K * n^d) M
  seams : ∀ n, 0 < n → Boundary (periodic n) (openE n) (K * n^d) M

namespace Boxes
variable {d K : ℕ} {M β : ℝ} (B : Boxes d K M)

def density (β : ℝ) (n : ℕ) := free β (B.openE n) / (n:ℝ)^(d+1)
def wrapped (β : ℝ) (n : ℕ) := free β (B.periodic n) / (n:ℝ)^(d+1)

theorem tiles (hb : 0 < β) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    dist (B.density β (m*n)) (B.density β n) ≤ K*M / n := by
  obtain ⟨e,h⟩ := B.split n m hn hm
  have b := surface hb h
  rw [copies _ e] at b
  push_cast at b
  rw [Real.dist_eq,density,density,Nat.cast_mul,mul_pow]
  have en : (n:ℝ) ≠ 0 := by positivity
  have em : (m:ℝ) ≠ 0 := by positivity
  rw [show free β (B.openE n) / (n:ℝ)^(d+1) =
    ((m:ℝ)^(d+1) * free β (B.openE n)) / ((m:ℝ)^(d+1) * n^(d+1)) by field_simp,
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)^(d+1) * n^(d+1))]
  refine (div_le_div_of_nonneg_right b (by positivity)).trans_eq ?_
  rw [pow_succ (n:ℝ)]
  field_simp

theorem seam_bound (hb : 0 < β) {n : ℕ} (hn : 0 < n) :
    dist (B.wrapped β n) (B.density β n) ≤ K*M / n := by
  have b := surface hb (B.seams n hn)
  push_cast at b
  rw [Real.dist_eq,wrapped,density, ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^(d+1))]
  refine (div_le_div_of_nonneg_right b (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- Common multiples compare boxes of arbitrary side lengths without
requiring a particular divisibility chain. -/
theorem limit (hb : 0 < β) :
    ∃ L, Tendsto (B.density β) atTop (𝓝 L) ∧ Tendsto (B.wrapped β) atTop (𝓝 L) ∧
    ∀ n : ℕ, 0 < n →
      dist (B.density β n) L ≤ K*M/n ∧ dist (B.wrapped β n) L ≤ 2*(K*M/n) := by
  have far (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
      dist (B.density β n) (B.density β m) ≤ K*M/n + K*M/m := by
    refine (dist_triangle _ (B.density β (m*n)) _).trans ?_
    rw [dist_comm (B.density β n)]
    exact add_le_add (B.tiles hb hn hm) (by rw [Nat.mul_comm]; exact B.tiles hb hm hn)
  have van : Tendsto (fun n : ℕ => (K:ℝ)*M/n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have c : CauchySeq (B.density β) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨a,ha⟩ := eventually_atTop.1 (van.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨max a 1,fun n hn m hm => ?_⟩
    obtain ⟨na,np⟩ := max_le_iff.mp hn
    obtain ⟨ma,mp⟩ := max_le_iff.mp hm
    exact (far _ _ np mp).trans_lt ((add_lt_add (ha n na) (ha m ma)).trans_eq (add_halves _))
  obtain ⟨L,lim⟩ := cauchySeq_tendsto_of_complete c
  have bound (n : ℕ) (hn : 0 < n) : dist (B.density β n) L ≤ K*M/n ∧
      dist (B.wrapped β n) L ≤ 2*(K*M/n) := by
    have main : dist (B.density β n) L ≤ K*M/n + 0 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.dist lim) (tendsto_const_nhds.add van)
        (eventually_atTop.2 ⟨1,fun m hm => far n m hn hm⟩)
    rw [add_zero] at main
    rw [two_mul]
    exact ⟨main,(dist_triangle _ (B.density β n) _).trans
      (add_le_add (B.seam_bound hb hn) main)⟩
  refine ⟨L,lim,tendsto_iff_dist_tendsto_zero.mpr ?_,bound⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun n : ℕ => 2*((K:ℝ)*M/n)) (eventually_atTop.2 ⟨1,fun n h => (bound n h).2⟩)
  simpa only [mul_zero] using van.const_mul 2

end Boxes

end
end Theory.SpinFreeEnergy
