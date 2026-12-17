import FromAxioms.SchwingerFunctions

/-!
# Two groups of jointly tested insertions

Approximation by products must be uniform in the translation of the
second group. For each fixed translation the lattice mass of a shifted
integrable weight converges to the same integral. Consequently the mesh
threshold can depend on the translation while the limiting error does not.
-/
namespace FromAxioms.SchwingerBlocks
open Filter Topology Finset MeasureTheory
open BulkDistribution (Plane Test point Φ)
open BulkState (state)
open QuarticLattice (Site spacing)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint sample mesh tensor)
open SchwingerFunctions (value)
open SchwingerApprox (Sums Local)
open PowerClustering (gauss)
noncomputable section

variable {k l : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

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
    using Finset.one_le_prod (s := univ) (fun i _ => h i)

theorem size (F : Joint k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |F x| ≤ C * W x := by
  have p : 0 ≤ SchwingerGrowth.seminorm F := apply_nonneg _ _
  refine ⟨2^(4*k)*SchwingerGrowth.seminorm F,by positivity,fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (4*k,0)) (k := 4*k) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) (radial x)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (wpos _).le

def M := 2 + |∫ x, ρ x|

theorem mpos : 0 < M := by unfold M; positivity

theorem shifted (a : Plane) :
    ∀ᶠ n in atTop, BulkCorrelations.Sample M (mesh n (fun z => ρ (z-a))) := by
  have b (z : Plane) : (1+‖z‖)^4 * |ρ (z-a)| ≤ (1+‖a‖)^4 := by
    rw [abs_of_pos (pos _),ρ,← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have e := norm_add_le (z-a) a
    rw [sub_add_cancel] at e
    linarith only [e,mul_nonneg (norm_nonneg a) (norm_nonneg (z-a))]
  have c : Continuous (fun z => ρ (z-a)) := by
    unfold ρ
    fun_prop (disch := intro; positivity)
  have h := PlaneMesh.limit (F := fun _ i => ρ (point i - a)) (g := fun z => ρ (z-a))
    (by positivity : 0 ≤ (1+‖a‖)^4) (fun _ i => b (point i))
    (fun z => (c.tendsto z).comp (PlaneMesh.precise z))
  rw [integral_sub_right_eq_self ρ a] at h
  have u : (∫ x, ρ x) < M := by unfold M; linarith only [le_abs_self (∫ x, ρ x)]
  filter_upwards [h.eventually (gt_mem_nhds u)] with n hn
  refine ⟨fun i => mul_nonneg (sq_nonneg _) (pos _).le,fun i => ?_,le_of_lt hn⟩
  rw [mesh,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have d : 1 ≤ M := by unfold M; linarith only [abs_nonneg (∫ x, ρ x)]
  exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))) d

def pair (F : Points k → ℝ) (G : Points l → ℝ) (L : Plane → Plane) (a : Plane)
    (x : Points (k+l)) :=
  F (fun i => L (x (Fin.castAdd l i))) * G (fun j => x (Fin.natAdd k j) - a)

theorem tensor_pair (f : Fin k → Plane → ℝ) (g : Fin l → Plane → ℝ)
    (L : Plane → Plane) (a : Plane) :
    pair (tensor f) (tensor g) L a =
      tensor (Fin.append (fun i z => f i (L z)) (fun i z => g i (z-a))) := by
  funext x
  simp only [pair,tensor,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

def ceiling (d : ℕ) := gauss ((M+M)*((M+M)+(M+M))) d

include ht in
theorem pair_mass (k l : ℕ) {L : Plane → Plane} (e : ∀ z, ‖L z‖ = ‖z‖) (a : Plane) :
    ∀ᶠ n in atTop, sample t n (pair (W (k := k)) (W (k := l)) L a) ≤ ceiling (k+l) := by
  let f z := ρ z + ρ (z-a)
  filter_upwards [shifted 0,shifted a] with n h g
  have p : BulkCorrelations.Sample (M+M) (mesh n f) := by
    simp only [sub_zero] at h
    have r (i : Site n) : mesh n f i = mesh n ρ i + mesh n (fun z => ρ (z-a)) i := by
      simp only [mesh,f,mul_add]
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · rw [r]; exact add_nonneg (h.pos i) (g.pos i)
    · rw [r,add_mul]; exact add_le_add (h.cell i) (g.cell i)
    simp only [r,sum_add_distrib]
    exact add_le_add h.total g.total
  have u (x : Points (k+l)) :
      pair (W (k := k)) (W (k := l)) L a x ≤ tensor (fun _ => f) x := by
    rw [pair,W,W,tensor,Fin.prod_univ_add]
    refine mul_le_mul (prod_le_prod (fun i _ => (pos _).le) (fun i _ => ?_))
      (prod_le_prod (fun i _ => (pos _).le) (fun i _ => ?_))
      (prod_nonneg fun _ _ => (pos _).le) (prod_nonneg fun _ _ => add_nonneg (pos _).le (pos _).le)
    · have eq (z) : ρ (L z) = ρ z := by rw [ρ,e,ρ]
      rw [eq]; exact le_add_of_nonneg_right (pos _).le
    exact le_add_of_nonneg_left (pos _).le
  calc
    _ ≤ sample t n (tensor (fun _ : Fin (k+l) => f)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (u _) (by positivity)) (SchwingerGrowth.positive ht j)
    _ ≤ _ := by
      rw [SchwingerGrowth.factor ht]
      simp only [prod_const,card_univ,Fintype.card_fin]
      exact BulkCorrelations.powers ht p _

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

include ht in
theorem errors (u : Fits F f) (v : Fits G g) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ m (L : Plane → Plane), (∀ x, ‖L x‖ = ‖x‖) →
      ∀ a, ∀ᶠ n in atTop, dist (sample t n (pair F G L a))
        (sample t n (pair (f m) (g m) L a)) ≤ e m := by
  obtain ⟨A,p,b⟩ := size G
  obtain ⟨B,q,c⟩ := u.bound
  let C (m : ℕ) := δ m * (A+B)
  refine ⟨fun m => C m * ceiling (k+l),by
    simpa only [zero_mul] using (small.mul_const (A+B)).mul_const (ceiling (k+l)),
    fun m L e a => ?_⟩
  have d := dpos m
  have z : 0 ≤ C m := mul_nonneg d.le (add_nonneg p q)
  have h (x : Points k) (y : Points l) :
      |F x * G y - f m x * g m y| ≤ C m * (W x * W y) := by
    rw [show F x * G y - f m x * g m y =
      (F x - f m x) * G y + f m x * (G y - g m y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add
      (mul_le_mul (u m x) (b y) (abs_nonneg _) (mul_nonneg d.le (wpos _).le))
      (mul_le_mul (c m x) (v m y) (abs_nonneg _) (mul_nonneg q (wpos _).le))).trans_eq
        (by unfold C; ring)
  filter_upwards [pair_mass ht k l e a] with n hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn z)
  rw [Real.dist_eq,sample,sample,sample,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have s := SchwingerGrowth.positive ht j
  have r : 0 ≤ (QuarticLattice.spacing n ^ 2)^(k+l) := by positivity
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg s,abs_of_nonneg r,
    ← mul_assoc,mul_left_comm (C m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ _) r) s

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

include ht hs in
theorem pure (f : Fin k → Test) :
    Reads t (tensor (fun i => f i)) (state ht (∏ i, Φ ht (f i))) := by
  have h := SchwingerFunctions.products ht hs f (SchwingerFunctions.origin k)
  rw [SchwingerFunctions.at_origin] at h
  exact h

include ht hs in
theorem pure_pair (f : Fin k → Test) (g : Fin l → Test) (a : Plane) :
    Reads t (pair (tensor (fun i => f i)) (tensor (fun i => g i)) id a)
      (state ht ((∏ i, Φ ht (f i)) * ∏ j, Φ ht (BulkTransport.translate a (g j)))) := by
  have h := pure ht hs (Fin.append f (fun j => BulkTransport.translate a (g j)))
  rw [Fin.prod_univ_add] at h
  simp only [Fin.append_left,Fin.append_right] at h
  rw [tensor_pair]
  have e : (fun i => ⇑(Fin.append f (fun j => BulkTransport.translate a (g j)) i)) =
      Fin.append (fun i z => f i (id z)) (fun j z => g j (z-a)) := by
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> rfl
  rwa [e] at h

theorem w_le (x : Points k) : W x ≤ SchwingerGrowth.majorant x := by
  apply prod_le_prod (fun i _ => (pos _).le)
  intro i _
  have b : ‖(x i).1‖ ≤ ‖x i‖ ∧ ‖(x i).2‖ ≤ ‖x i‖ := by
    rw [Prod.norm_def]; exact ⟨le_max_left _ _,le_max_right _ _⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at b
  rw [ρ,SchwingerGrowth.w,BulkDistribution.weight,BulkDistribution.weight,← mul_inv,
    show (4:ℕ) = 2+2 by decide,pow_add]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr <;> tauto

include ht in
theorem passes {P : Joint k} {f : ℕ → Points k → ℝ} (h : Fits P f)
    {r : ℕ → ℝ} (a : ∀ m, Reads t (f m) (r m)) : Tendsto r atTop (𝓝 (value t P)) := by
  have e := small.mul_const (PowerClustering.gauss 512 k)
  rw [zero_mul] at e
  refine (exchange (x := fun n => sample t n P)
    (y := fun m n => sample t n (f m)) e (fun m => ?_) a).2.2
  refine Eventually.of_forall fun n => ?_
  have u := SchwingerGrowth.domination ht (F := fun x => P x - f m x)
    (dpos m).le (fun x => (h m x).trans (mul_le_mul_of_nonneg_left (w_le x) (dpos _).le)) n
  simpa only [Real.dist_eq,sample,mul_sub,sub_mul,sum_sub_distrib] using u

include ht in
theorem paired {P : Joint k} {Q : Joint l} {f : ℕ → Points k → ℝ}
    {g : ℕ → Points l → ℝ} (u : Fits P f) (v : Fits Q g)
    {L : Plane → Plane} (e : ∀ z, ‖L z‖ = ‖z‖) (a : Plane)
    {r : ℕ → ℝ} (h : ∀ m, Reads t (pair (f m) (g m) L a) (r m)) :
    Reads t (pair P Q L a) (value t (pair P Q L a)) ∧
    Tendsto r atTop (𝓝 (value t (pair P Q L a))) := by
  obtain ⟨b,p,w⟩ := errors ht u v
  have y := exchange (x := fun n => sample t n (pair P Q L a))
    (y := fun m n => sample t n (pair (f m) (g m) L a)) p (fun m => w m L e a) h
  exact ⟨y.1,y.2.2⟩

end
end FromAxioms.SchwingerBlocks

namespace FromAxioms.SchwingerBlocks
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
end FromAxioms.SchwingerBlocks
