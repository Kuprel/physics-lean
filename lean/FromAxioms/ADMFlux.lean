import FromAxioms.Curvature

/-!
# Asymptotically Euclidean ends in three dimensions

Fields are in a real algebra on the exterior. R ≥ 1 is one reference
radius, comparable to every chart radius under consideration. All
bounds concern this exterior only. Changing the inner cutoff does not
affect a surface limit at infinity.
-/
namespace FromAxioms.ADM
noncomputable section
open Matrix Curvature Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

abbrev I := Fin 3
abbrev Vec (A : Type*) := I → A
abbrev Mat (A : Type*) := Matrix I I A
abbrev Diff (A : Type*) [CommRing A] [Algebra ℝ A] := I → Derivation ℝ A A

structure EndData (A : Type*) [CommRing A] [Algebra ℝ A] where
  Points : Type
  R : Points → ℝ
  exterior : ∀ x, 1 ≤ R x
  ev : Points → A →ₐ[ℝ] ℝ

def Decay (M : EndData A) (p : ℕ) (f : A) :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |M.ev x f| * (M.R x)^p ≤ c

variable {M : EndData A} {p q : ℕ} {f g : A}

theorem Decay.zero : Decay M p 0 := ⟨0, le_rfl, by simp⟩
theorem Decay.one : Decay M 0 1 := ⟨1, zero_le_one, by simp⟩

theorem Decay.add (hf : Decay M p f) (hg : Decay M p g) : Decay M p (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,add_nonneg ha hb,fun x => ?_⟩
  rw [map_add]
  have hr := (zero_le_one.trans (M.exterior x))
  calc
    _ ≤ (|M.ev x f| + |M.ev x g|) * (M.R x)^p :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr p)
    _ ≤ _ := by rw [add_mul]; exact add_le_add (hf x) (hg x)

theorem Decay.neg (hf : Decay M p f) : Decay M p (-f) := by
  simpa [Decay] using hf

theorem Decay.sub (hf : Decay M p f) (hg : Decay M p g) : Decay M p (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Decay.mul (hf : Decay M p f) (hg : Decay M q g) : Decay M (p+q) (f*g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a*b,mul_nonneg ha hb,fun x => ?_⟩
  rw [map_mul,abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf x) (hg x) (mul_nonneg (abs_nonneg _)
    (pow_nonneg (zero_le_one.trans (M.exterior x)) _)) ha

theorem Decay.weaken (hf : Decay M p f) (h : q ≤ p) : Decay M q f := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,fun x => (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (M.exterior x) h) (abs_nonneg _)).trans (hf x)⟩

theorem Decay.scale (hf : Decay M p f) (r : ℝ) : Decay M p (r • f) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨|r| * a,mul_nonneg (abs_nonneg r) ha,fun x => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg r)

theorem Decay.sum {u : I → A} (h : ∀ i, Decay M p (u i)) :
    Decay M p (∑ i, u i) := by
  rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def Order (M : EndData A) (p : ℕ) (U : Mat A) := ∀ i j, Decay M p (U i j)
variable {U V : Mat A}
theorem Order.mul (hu : Order M p U) (hv : Order M q V) : Order M (p+q) (U*V) :=
  fun i j => by rw [Matrix.mul_apply]; exact Decay.sum fun k => (hu i k).mul (hv k j)

theorem Order.add (hu : Order M p U) (hv : Order M p V) : Order M p (U+V) :=
  fun i j => (hu i j).add (hv i j)

theorem Order.sub (hu : Order M p U) (hv : Order M p V) : Order M p (U-V) :=
  fun i j => (hu i j).sub (hv i j)

theorem Order.transpose (hu : Order M p U) : Order M p Uᵀ := fun i j => hu j i

theorem Order.identity : Order M 0 1 := by
  intro i j; rw [Matrix.one_apply]; split
  · exact Decay.one
  · exact Decay.zero

theorem Order.bounded (hu : Order M 1 (U-1)) : Order M 0 U := by
  have h : Order M 0 (U-1) := fun i j => (hu i j).weaken (by decide)
  simpa using h.add Order.identity

/-- The smallness cutoff only fixes the start of the end. Given O(1/R)
decay one may always move it outwards. No inverse falloff is assumed. -/
structure Flat (M : EndData A) (D : Diff A) (g G K : Mat A) : Prop where
  symm : gᵀ = g
  inv : g * G = 1
  small : ∀ x i j, |M.ev x ((g-1) i j)| ≤ 1/6
  metric : Order M 1 (g-1)
  dg : ∀ i, Order M 2 (dMat (D i) g)
  ddg : ∀ i j, Order M 3 (dMat (D i) (dMat (D j) g))
  second : Order M 2 K
  dk : ∀ i, Order M 3 (dMat (D i) K)

variable {D : Diff A} {G K : Mat A} (F : Flat M D U G K)

theorem Flat.inv_bound (F : Flat M D U G K) : Order M 0 G := by
  intro i j
  refine ⟨2,by norm_num, fun x => ?_⟩
  rw [pow_zero,mul_one]
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun r => |M.ev x (G r j)|) Finset.univ_nonempty
  have eb (r : I) : |M.ev x ((U-1) a r * G r j)| ≤ 1/6 * |M.ev x (G a j)| := by
    rw [map_mul, abs_mul]
    exact mul_le_mul (F.small x a r) (ha r (Finset.mem_univ _)) (abs_nonneg _) (by norm_num)
  have ee : G = 1 - (U-1)*G := by rw [sub_mul, F.inv, Matrix.one_mul, sub_sub_cancel]
  have hh : |M.ev x ((1 : Mat A) a j)| ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  have he := congrArg (fun m : Mat A => M.ev x (m a j)) ee
  rw [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Fin.sum_univ_three] at he
  have he' : |M.ev x (G a j)| ≤ 1 + 3 * (1/6 * |M.ev x (G a j)|) := by
    conv_lhs => rw [he]
    refine (abs_sub _ _).trans (add_le_add hh ?_)
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add ((abs_add_le _ _).trans (add_le_add (eb 0) (eb 1))) (eb 2)).trans
      (le_of_eq (by ring))
  exact (ha i (Finset.mem_univ i)).trans (by linarith only [he'])

theorem Flat.inv_decay (F : Flat M D U G K) : Order M 1 (G-1) := by
  have h := F.metric.mul F.inv_bound
  rw [sub_mul, F.inv, Matrix.one_mul] at h
  intro i j
  simpa using (h i j).neg

theorem Flat.dinv (F : Flat M D U G K) (i : I) : Order M 2 (dMat (D i) G) := by
  have h := congrArg (fun m : Mat A => G * dMat (D i) m) F.inv
  have hz : dMat (D i) (1 : Mat A) = 0 := by
    ext a b; simp [Matrix.one_apply,apply_ite (D i)]
  rw [dMat_mul,hz,Matrix.mul_zero,mul_add,← Matrix.mul_assoc G U,inverse_left _ _ F.inv,
    Matrix.one_mul,add_eq_zero_iff_eq_neg] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  exact fun a b => ((F.inv_bound.mul ((F.dg i).mul F.inv_bound)) a b).neg

end
end FromAxioms.ADM

/-!
# Scalar constraint and the energy flux

Contract the linearized Ricci tensor at the Euclidean metric. Each
discarded term is estimated, including the derivative of the inverse.
-/
namespace FromAxioms.ADM
noncomputable section
open Matrix Curvature Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

variable {M : EndData A} {D : Diff A} {g G K : Mat A}

def energyField (D : Diff A) (g : Mat A) : Vec A :=
  fun i => ∑ j, (D j (g i j) - D i (g j j))

def flatDiv (D : Diff A) (u : Vec A) := ∑ i, D i (u i)

def symbol (D : Diff A) (g : Mat A) (c a b : I) :=
  D c (g a b) + D b (g a c) - D a (g c b)

def linRicci (D : Diff A) (g : Mat A) : Mat A :=
  fun b d => ∑ a, (D a (leviCivita D g 1 d a b) - D d (leviCivita D g 1 a a b))

theorem flat_symbol (D : Diff A) (g : Mat A) (c a b : I) :
    leviCivita D g 1 c a b = (1/2 : ℝ) • symbol D g c a b := by
  simp [leviCivita, symbol, Matrix.one_apply, ite_mul]

theorem linear_div (D : Diff A) (g : Mat A) :
    (∑ b, linRicci D g b b) = flatDiv D (energyField D g) := by
  have each (i j : I) :
      D i (leviCivita D g 1 j i j) - D j (leviCivita D g 1 i i j) =
        D i (D j (g i j)) - (1/2 : ℝ) • D i (D i (g j j)) -
        (1/2 : ℝ) • D j (D j (g i i)) := by
    rw [flat_symbol, flat_symbol]
    simp only [symbol, map_sub, map_add, Derivation.map_smul]
    module
  simp only [linRicci, flatDiv, energyField, map_sum, map_sub, each,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Finset.sum_comm (f := fun j i => D i (D j (g i j))),
    Finset.sum_comm (f := fun j i => D i (D i (g j j)))]
  module

theorem Flat.symbol_bound (F : Flat M D g G K) (i j k : I) :
    Decay M 2 (symbol D g i j k) :=
  ((F.dg i j k).add (F.dg k j i)).sub (F.dg j i k)

theorem Flat.dsymbol (F : Flat M D g G K) (a i j k : I) :
    Decay M 3 (D a (symbol D g i j k)) := by
  rw [symbol, map_sub, map_add]
  exact ((F.ddg a i j k).add (F.ddg a k j i)).sub (F.ddg a j i k)

theorem Flat.connection (F : Flat M D g G K) (i : I) :
    Order M 2 (leviCivita D g G i) := by
  intro j k
  apply Decay.scale
  exact Decay.sum fun a => (F.inv_bound j a).mul (F.symbol_bound i a k)

theorem Flat.dconnection (F : Flat M D g G K) (a i j k : I) :
    Decay M 4 (D a (leviCivita D g G i j k) - D a (leviCivita D g 1 i j k)) := by
  have e : leviCivita D g G i j k - leviCivita D g 1 i j k =
      (1/2 : ℝ) • ∑ r, (G-1) j r * symbol D g i r k := by
    simp only [leviCivita, Matrix.sub_apply, symbol, sub_mul, Finset.sum_sub_distrib, smul_sub]
  rw [← map_sub, e, Derivation.map_smul, map_sum]
  apply Decay.scale
  refine Decay.sum fun r => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Matrix.sub_apply, map_sub]
  have hz : D a ((1 : Mat A) j r) = 0 := by rw [Matrix.one_apply]; split <;> simp
  rw [hz, sub_zero]
  exact ((F.inv_decay j r).mul (F.dsymbol a i r k)).add
    ((F.symbol_bound i r k).mul (F.dinv a j r))

theorem Flat.ricci_error (F : Flat M D g G K) : Order M 4
    (ricci D (leviCivita D g G) - linRicci D g) := by
  intro b d
  let Γ := leviCivita D g G
  rw [Matrix.sub_apply, ricci, linRicci, ← Finset.sum_sub_distrib]
  refine Decay.sum fun a => ?_
  simp only [curvature, Matrix.sub_apply, Matrix.add_apply, dMat_apply]
  rw [show ∀ x y u v p q : A, x-y+u-v-(p-q) = (x-p)-(y-q)+u-v by intros; ring]
  exact (((F.dconnection a d a b).sub (F.dconnection d a a b)).add
    ((F.connection a).mul (F.connection d) a b)).sub
      ((F.connection d).mul (F.connection a) a b)

theorem Flat.lin_bound (F : Flat M D g G K) : Order M 3 (linRicci D g) := by
  intro b d
  refine Decay.sum fun a => ?_
  rw [flat_symbol, flat_symbol, Derivation.map_smul, Derivation.map_smul]
  exact ((F.dsymbol a d a b).scale _).sub ((F.dsymbol d a a b).scale _)

theorem Flat.scalar_error (F : Flat M D g G K) :
    Decay M 4 (Curvature.scalar D (leviCivita D g G) G - flatDiv D (energyField D g)) := by
  rw [← linear_div D g]
  have he (b : I) : linRicci D g b b =
      ∑ d, (1 : Mat A) b d * linRicci D g b d := by simp [Matrix.one_apply, ite_mul]
  unfold Curvature.scalar
  rw [← Finset.sum_sub_distrib]
  refine Decay.sum fun b => ?_
  rw [he b, ← Finset.sum_sub_distrib]
  refine Decay.sum fun d => ?_
  rw [show ∀ u v x y : A, u*x-v*y = u*(x-y)+(u-v)*y by intros; ring]
  exact ((F.inv_bound b d).mul (F.ricci_error b d)).add
    ((F.inv_decay b d).mul (F.lin_bound b d))

def traceK (G K : Mat A) := ∑ i, ∑ j, G i j * K i j
def piTensor (g G K : Mat A) := K - traceK G K • g

def hamiltonian (D : Diff A) (g G K : Mat A) :=
  Curvature.scalar D (leviCivita D g G) G + (traceK G K)^2 -
    ((G*K)*(G*K)).trace

def momentum (D : Diff A) (g G K : Mat A) (b : I) :=
  divergence D (leviCivita D g G) G (piTensor g G K) b

theorem Flat.trace_bound (F : Flat M D g G K) : Decay M 2 (traceK G K) :=
  Decay.sum fun i => Decay.sum fun j => (F.inv_bound i j).mul (F.second i j)

theorem Flat.hamiltonian_error (F : Flat M D g G K) :
    Decay M 4 (hamiltonian D g G K - flatDiv D (energyField D g)) := by
  have hu := F.inv_bound.mul F.second
  have hv := hu.mul hu
  unfold hamiltonian
  rw [show ∀ a b c d : A, a+b-c-d = a-d+b-c by intros; ring, pow_two]
  exact (F.scalar_error.add (F.trace_bound.mul F.trace_bound)).sub
    (Decay.sum fun i => hv i i)

theorem Flat.pi_bound (F : Flat M D g G K) : Order M 2 (piTensor g G K) := by
  intro i j
  exact (F.second i j).sub (F.trace_bound.mul (F.metric.bounded i j))

theorem Flat.dpi (F : Flat M D g G K) (a : I) : Order M 3 (dMat (D a) (piTensor g G K)) := by
  have ht : Decay M 3 (D a (traceK G K)) := by
    simp only [traceK, map_sum]
    refine Decay.sum fun i => Decay.sum fun j => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((F.inv_bound i j).mul (F.dk a i j)).add
      (((F.second i j).mul (F.dinv a i j)).weaken (by decide))
  intro i j
  simp only [dMat_apply, piTensor, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, Derivation.leibniz]
  exact (F.dk a i j).sub (((F.trace_bound.mul (F.dg a i j)).weaken (by decide)).add
    ((F.metric.bounded i j).mul ht))

theorem Flat.momentum_error (F : Flat M D g G K) (b : I) :
    Decay M 4 (momentum D g G K b - flatDiv D (fun a => piTensor g G K a b)) := by
  let π := piTensor g G K
  let Γ := leviCivita D g G
  have he (i : I) : D i (π i b) = ∑ j, (1 : Mat A) i j * D j (π i b) := by
    simp [Matrix.one_apply, ite_mul]
  change Decay M 4 (divergence D Γ G π b - ∑ i, D i (π i b))
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine Decay.sum fun i => ?_
  rw [he, ← Finset.sum_sub_distrib]
  refine Decay.sum fun j => ?_
  simp only [nablaLow, Matrix.sub_apply, dMat_apply]
  rw [show ∀ a x y z u : A, a*(x-y-z)-u*x = (a-u)*x-a*(y+z) by intros; ring]
  exact ((F.inv_decay i j).mul (F.dpi j i b)).sub ((F.inv_bound i j).mul
    ((((F.connection j).transpose.mul F.pi_bound) i b).add ((F.pi_bound.mul (F.connection j)) i b)))

end
end FromAxioms.ADM

/-!
# Fluxes through large coordinate spheres

The geometric inputs are Stokes on finite shells, Stokes on closed
spheres and Euclidean area and volume estimates. `shell r` consists
of integration functionals on bounded regions beyond radius r.
Absolute integrability implies the uniform tail criterion `Tails`.
There is no limit of a surface integral among the hypotheses.
-/
namespace FromAxioms.ADM
noncomputable section
open Matrix Curvature Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A]

variable {M : EndData A} {D : Diff A} {g G K : Mat A}


def curlDiv (D : Diff A) (B : Mat A) : Vec A := fun i => ∑ j, D j (B i j)

structure Chart (M : EndData A) where
  D : Diff A
  commute : Commuting D
  sphere : ℝ → Set M.Points
  comparable : ∀ r ≥ 1, ∀ x ∈ sphere r, r ≤ 2 * M.R x
  normal : Vec A
  flux : ℝ → Vec A →ₗ[ℝ] ℝ
  shell : ℝ → Set (A →ₗ[ℝ] ℝ)
  stokes : ∀ r ≥ 1, ∀ s ≥ r, ∃ L ∈ shell r,
    ∀ V, flux s V - flux r V = L (flatDiv D V)
  closed : ∀ r ≥ 1, ∀ B : Mat A, Bᵀ = -B → flux r (curlDiv D B) = 0
  area : ∀ r ≥ 1, ∀ V b, 0 ≤ b → (∀ x ∈ sphere r, ∀ i, |M.ev x (V i)| ≤ b) →
    |flux r V| ≤ 12 * Real.pi * r^2 * b
  radial : ∀ r ≥ 1, ∀ V a, (∀ x ∈ sphere r, ∀ i, M.ev x (V i) = a * M.ev x (normal i)) →
    flux r V = 4 * Real.pi * r^2 * a
  volume : ∀ f c, 0 ≤ c → (∀ x, |M.ev x f| * (M.R x)^4 ≤ c) →
    ∀ r ≥ 1, ∀ L ∈ shell r, |L f| ≤ 64 * Real.pi * c / r

def Tails (X : Chart M) (f : A) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ L ∈ X.shell r, |L f| < ε

theorem Tails.sub {X : Chart M} {f k : A} (hf : Tails X f) (hk : Tails X k) :
    Tails X (f-k) := by
  intro ε he
  filter_upwards [hf _ (half_pos he), hk _ (half_pos he)] with r hr hs
  intro L hL
  rw [map_sub]
  exact (abs_sub _ _).trans_lt (by linarith only [hr L hL,hs L hL])

theorem Decay.tails {f : A} (hf : Decay M 4 f) (X : Chart M) : Tails X f := by
  obtain ⟨c,hc,he⟩ := hf
  intro ε hε
  have h : Tendsto (fun r : ℝ => 64 * Real.pi * c / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with r hr h1
  exact fun L hL => (X.volume f c hc he r h1 L hL).trans_lt hr

def HasFlux (X : Chart M) (V : Vec A) (l : ℝ) :=
  Tendsto (fun r => X.flux r V) atTop (𝓝 l)

theorem flux_exists (X : Chart M) {V : Vec A} (ht : Tails X (flatDiv X.D V)) :
    ∃ l, HasFlux X V l := by
  have hc : CauchySeq (fun r => X.flux r V) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop (1 : ℝ)).and (ht _ he)).exists
    refine ⟨r,fun s hs => ?_⟩
    obtain ⟨L,hL,heq⟩ := X.stokes r hr s hs
    rw [Real.dist_eq, heq]
    exact h L hL
  exact cauchySeq_tendsto_of_complete hc

theorem vanishing_flux (X : Chart M) (V : Vec A) (h : ∀ i, Decay M 3 (V i)) :
    HasFlux X V 0 := by
  choose c hc he using h
  let b := ∑ i, c i
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => hc i)
  apply squeeze_zero_norm' (a := fun r => 96 * Real.pi * b / r) _
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hp : 0 < r := by linarith
  rw [Real.norm_eq_abs]
  have hh : ∀ x ∈ X.sphere r, ∀ i, |M.ev x (V i)| ≤ 8*b/r^3 := by
    intro x hx i
    apply (le_div_iff₀ (by positivity : 0 < r^3)).mpr
    calc
      _ ≤ |M.ev x (V i)| * (2 * M.R x)^3 := by gcongr; exact X.comparable r hr x hx
      _ = 8 * (|M.ev x (V i)| * M.R x^3) := by ring
      _ ≤ 8 * b := by
        gcongr
        exact (he i x).trans (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ _))
  apply (X.area r hr V _ (by positivity) hh).trans
  exact le_of_eq (by field_simp; ring)

/-- ADM energy and the three spatial momentum components, in G = c = 1 units. -/
def Charges (X : Chart M) (g G K : Mat A) (E : ℝ) (P : Vec ℝ) :=
  HasFlux X (energyField X.D g) (16 * Real.pi * E) ∧
  ∀ b, HasFlux X (fun i => piTensor g G K i b) (8 * Real.pi * P b)

theorem Charges.unique {X : Chart M} {E E' : ℝ} {P P' : Vec ℝ}
    (h : Charges X g G K E P) (k : Charges X g G K E' P') :
    E = E' ∧ P = P' := by
  constructor
  · exact mul_left_cancel₀ (by positivity : 16 * Real.pi ≠ 0) (tendsto_nhds_unique h.1 k.1)
  · funext b
    exact mul_left_cancel₀ (by positivity : 8 * Real.pi ≠ 0)
      (tendsto_nhds_unique (h.2 b) (k.2 b))

theorem charges_exist (X : Chart M) (F : Flat M X.D g G K)
    (h : Tails X (hamiltonian X.D g G K))
    (k : ∀ b, Tails X (momentum X.D g G K b)) :
    ∃ E P, Charges X g G K E P := by
  have ht := h.sub (F.hamiltonian_error.tails X)
  rw [sub_sub_cancel] at ht
  obtain ⟨e,he⟩ := flux_exists X ht
  have hm (b : I) : ∃ l, HasFlux X (fun i => piTensor g G K i b) l := by
    have hb := (k b).sub ((F.momentum_error b).tails X)
    rw [sub_sub_cancel] at hb
    exact flux_exists X hb
  choose p hp using hm
  refine ⟨e / (16 * Real.pi), fun b => p b / (8 * Real.pi), ?_, fun b => ?_⟩
  · rw [mul_div_cancel₀ _ (by positivity : 16 * Real.pi ≠ 0)]
    exact he
  · rw [mul_div_cancel₀ _ (by positivity : 8 * Real.pi ≠ 0)]
    exact hp b

end
end FromAxioms.ADM
