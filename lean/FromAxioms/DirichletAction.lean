import FromAxioms.PalatiniVariation
import FromAxioms.MetricJets

/-!
# Einstein–Hilbert variation with a fixed induced metric

Work locally in a smooth boundary chart, with coordinate 0 increasing
outwards. Only the *background* is in Gaussian normal form on the
boundary. The sign ε of the unit normal may be either +1 or −1.
All the mixed and normal components of the variation are free.

`A` and `S` are the algebras of bulk and boundary fields. Restriction
commutes with tangential differentiation. The final integration step
uses Stokes for supported currents and positivity on interior cutoffs.
The integrals include the coordinate measures. The factors `s` and
`ρ s` supply the metric volume densities.
-/

namespace FromAxioms.DirichletAction
open Matrix Curvature FirstOrderAction PalatiniVariation
noncomputable section

variable {n : ℕ} {A S : Type*} [CommRing A] [Algebra ℝ A] [CommRing S] [Algebra ℝ S]

structure Patch (n : ℕ) (A S : Type*) [CommRing A] [Algebra ℝ A] [CommRing S] [Algebra ℝ S] where
  δ : Fin (n+1) → Derivation ℝ A A
  D : Fin n → Derivation ℝ S S
  ρ : A →ₐ[ℝ] S
  tangent : ∀ i f, ρ (δ i.succ f) = D i (ρ f)
  g : Mat (n+1) A
  G : Mat (n+1) A
  s : A
  comm : Commuting δ
  symm : gᵀ = g
  inv : g * G = 1
  volume : Volume δ (leviCivita δ g G) s
  ε : S
  unit : ε * ε = 1
  normal : ρ (g 0 0) = ε
  normalInv : ρ (G 0 0) = ε
  orth : ∀ i : Fin n, ρ (g 0 i.succ) = 0
  orthInv : ∀ i : Fin n, ρ (G 0 i.succ) = 0
  parallel : ∀ i : Fin n, ρ (leviCivita δ g G i.succ 0 0) = 0

namespace Patch
variable (M : Patch n A S)

def Γ := leviCivita M.δ M.g M.G
def h : Mat n S := fun i j => M.ρ (M.g i.succ j.succ)
def q : Mat n S := fun i j => M.ρ (M.G i.succ j.succ)
def C : Conn n S := fun i j k => M.ρ (M.Γ i.succ j.succ k.succ)

theorem orth_left (i : Fin n) : M.ρ (M.g i.succ 0) = 0 := by
  rw [show M.g i.succ 0 = M.g 0 i.succ from congrFun (congrFun M.symm 0) i.succ, M.orth]

theorem invsymm : M.Gᵀ = M.G := by
  have e := congrArg Matrix.transpose M.inv
  rw [transpose_mul, M.symm, transpose_one] at e
  exact left_inv_eq_right_inv e M.inv

theorem orth_left_inv (i : Fin n) : M.ρ (M.G i.succ 0) = 0 := by
  rw [show M.G i.succ 0 = M.G 0 i.succ from congrFun (congrFun M.invsymm 0) i.succ, M.orthInv]

theorem inverse_tangent (i k : Fin n) :
    ∑ j, M.q i j * M.h k j = if i = k then 1 else 0 := by
  have e := congrArg (fun X : Mat (n+1) A => M.ρ (X i.succ k.succ)) (mul_eq_one_comm.mp M.inv)
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, map_add, map_mul,
    map_sum, M.orth_left_inv, zero_mul, zero_add, Fin.succ_inj, apply_ite M.ρ, map_zero, map_one] at e
  have hs (j : Fin n) : M.g j.succ k.succ = M.g k.succ j.succ :=
    congrFun (congrFun M.symm k.succ) j.succ
  simpa only [h, q, hs] using e

/-- Direct metric variation for the inverse metric test B. -/
def H (B : Mat (n+1) A) := -(M.g * B * M.g)
def P (B : Mat (n+1) A) := MetricJets.connectionChange M.δ M.g M.G (M.H B)

theorem direct_symm {B : Mat (n+1) A} (hb : Bᵀ = B) : (M.H B)ᵀ = M.H B := by
  rw [H, transpose_neg, transpose_mul, transpose_mul, M.symm, hb, Matrix.mul_assoc]

theorem inverse_rate (B : Mat (n+1) A) : MetricJets.invChange M.G (M.H B) = B := by
  have hi := mul_eq_one_comm.mp M.inv
  simp only [MetricJets.invChange, H, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_assoc,
    M.inv, Matrix.mul_one]

open MetricJets in
theorem compatibility {B : FirstOrderAction.Mat (n+1) A} (hb : Bᵀ = B) (a : Fin (n+1)) :
    dMat (M.δ a) (M.H B) =
      (M.P B a)ᵀ * M.g + (M.Γ a)ᵀ * M.H B + (M.H B * M.Γ a + M.g * M.P B a) := by
    have hs : (field M.g (M.H B))ᵀ = field M.g (M.H B) := by
      rw [field_trans, M.symm, M.direct_symm hb]
    have e := leviCivita_compatible (jets M.δ) _ _ hs (inverse M.inv (M.H B)) a
    rw [connection] at e
    simp only [jets, bundle, derivative, field_trans, field_mul, field_add] at e
    exact (var_field _ _).symm.trans ((congrArg variation e).trans (var_field _ _))

def Fixed (B : Mat (n+1) A) := ∀ i j : Fin n, M.ρ (M.H B i.succ j.succ) = 0
def α (B : Mat (n+1) A) := M.ρ (M.H B 0 0)
def β (B : Mat (n+1) A) (i : Fin n) := M.ρ (M.H B 0 i.succ)
def symbol : Mat n S := fun i j => M.ρ (M.Γ i.succ 0 j.succ)
def U (P : Conn (n+1) A) : Mat n S := fun i j => M.ρ (P i.succ 0 j.succ)
def W (P : Conn (n+1) A) : Mat n S := fun i j =>
  ∑ k : Fin n, M.ρ (P i.succ k.succ 0) * M.h k j
def nabla (b : Fin n → S) : Mat n S := fun i j =>
  M.D i (b j) - ∑ k, b k * M.C i k j

/-- Variation of ∇ᵢg₀ⱼ = 0, including the shift of the normal. -/
theorem mixed {B : Mat (n+1) A} (hb : Bᵀ = B) (hf : M.Fixed B) :
    M.nabla (M.β B) =
    M.W (M.P B) + M.α B • M.symbol + M.ε • M.U (M.P B) := by
  ext i j
  have e := congrArg (fun X : Mat (n+1) A => M.ρ (X 0 j.succ)) (M.compatibility hb i.succ)
  have hz : M.ρ (M.Γ i.succ 0 0) = 0 := M.parallel i
  simp only [dMat_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ, M.tangent, map_add, map_sum, map_mul, M.orth, zero_mul, mul_zero,
    hf _ _, hz, Finset.sum_const_zero, zero_add, add_zero, M.normal] at e
  simp only [nabla, β, C, W, h, α, symbol, U, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  ring

theorem trace_W (P : Conn (n+1) A) :
    pair M.q (M.W P) = ∑ i : Fin n, M.ρ (P i.succ i.succ 0) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [W, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (k : Fin n) : ∑ j, M.q i j * (M.ρ (P i.succ k.succ 0) * M.h k j) =
      M.ρ (P i.succ k.succ 0) * (if i = k then 1 else 0) := by
    rw [← M.inverse_tangent, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  simp [e, mul_ite]

/-- Normal component of the *actual* current from the bulk variation. -/
theorem flux (P : Conn (n+1) A) :
    M.ρ (pair (M.s • M.G) (current P 0)) =
    M.ρ M.s * (pair M.q (M.U P) - M.ε * pair M.q (M.W P)) := by
  rw [pair_smul, map_mul, M.trace_W]
  congr 1
  have hz (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  rw [pair, Finset.sum_comm]
  have hs (i j : Fin n) : M.G i.succ j.succ = M.G j.succ i.succ :=
    congrFun (congrFun M.invsymm j.succ) i.succ
  simp only [pair, current, Matrix.of_apply, Fin.sum_univ_succ, map_add, map_sum,
    map_sub, map_mul, M.orthInv, M.orth_left_inv, M.normalInv, hz,
    if_false, if_true, sub_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, q, U, hs]
  ring

def normalRate (B : Mat (n+1) A) := (1/2 : ℝ) • M.α B

theorem twice_rate (B : Mat (n+1) A) :
    M.normalRate B + M.normalRate B = M.α B := by
  rw [normalRate, ← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]

theorem inverse_normal (B : Mat (n+1) A) : M.ρ (B 0 0) = -M.α B := by
  have e := congrArg M.ρ (congrFun (congrFun (M.inverse_rate B) 0) 0)
  simp only [MetricJets.invChange, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    map_neg, map_add, map_mul, map_sum, M.orthInv, M.orth_left_inv, M.normalInv, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero] at e
  rw [← e, α]
  linear_combination -M.ρ (M.H B 0 0) * M.unit

/-- Differentiate G⁰⁰ n₀² = ε. The conormal stays normal to the
fixed hypersurface. Its scale need not be fixed. -/
theorem unit_variation (B : Mat (n+1) A) :
    M.ρ (B 0 0) * M.ε^2 + M.ε * (2 * M.ε * M.normalRate B) = 0 := by
  rw [M.inverse_normal, ← M.twice_rate B]
  ring

def inducedRate (B : Mat (n+1) A) : Mat n S :=
  fun i j => M.ρ (M.H B i.succ j.succ)
def K := -(M.ε • M.symbol)
def changeK (B : Mat (n+1) A) :=
  -(M.normalRate B • M.symbol + M.ε • M.U (M.P B))

/-- The coefficient of the first variation of 2 ε √|h| hⁱʲKᵢⱼ,
including both the determinant and inverse metric contributions. -/
def ghy (B : Mat (n+1) A) :=
  2 * M.ε * M.ρ M.s * (
    ((1/2 : ℝ) • pair M.q (M.inducedRate B)) * pair M.q M.K +
    pair (MetricJets.invChange M.q (M.inducedRate B)) M.K +
    pair M.q (M.changeK B))

theorem ghy_fixed {B : Mat (n+1) A} (hf : M.Fixed B) :
    M.ghy B = -(2 * M.ε * M.ρ M.s *
      (M.normalRate B * pair M.q M.symbol + M.ε * pair M.q (M.U (M.P B)))) := by
  have he : M.inducedRate B = 0 := Matrix.ext fun i j => hf i j
  have hz (X : Mat n S) : pair 0 X = 0 := by simp [pair]
  have hn (X Y : Mat n S) : pair (-X) Y = -pair X Y := by
    simp [pair, neg_mul, Finset.sum_neg_distrib]
  rw [ghy, he, MetricJets.invChange, Matrix.mul_zero, Matrix.zero_mul, neg_zero,
    pair_comm M.q 0, hz, hz, smul_zero, zero_mul, zero_add, zero_add, changeK, pair_comm M.q,
    hn, add_pair, pair_smul, pair_smul, pair_comm M.symbol, pair_comm (M.U _), mul_neg]

/-- Pointwise cancellation, up to a divergence intrinsic to the boundary.
In particular neither the normal derivative of the tangential test nor
its lapse or shift is required to vanish. -/
theorem residual {B : Mat (n+1) A} (hb : Bᵀ = B) (hf : M.Fixed B) :
    M.ρ (pair (M.s • M.G) (current (M.P B) 0)) + M.ghy B =
      -M.ε * M.ρ M.s * pair M.q (M.nabla (M.β B)) := by
  rw [M.flux, M.ghy_fixed hf, M.mixed hb hf, pair_add, pair_add,
    pair_comm M.q (M.α B • M.symbol), pair_smul, pair_comm M.symbol,
    pair_comm M.q (M.ε • _), pair_smul, pair_comm (M.U _), ← M.twice_rate B]
  linear_combination -(M.ρ M.s * pair M.q (M.U (M.P B))) * M.unit

/-- Integration on a boundary patch. Stokes is needed only on test
currents supported away from the other faces of the chart. The last
property says that any nonzero smooth real field can be detected by
its square times a nonnegative interior bump. -/
structure Region where
  bulk : A →ₗ[ℝ] ℝ
  surface : S →ₗ[ℝ] ℝ
  supported : Mat (n+1) A → Prop
  compact : (Fin (n+1) → A) → Prop
  tangential : (Fin n → S) → Prop
  stokes : ∀ V, compact V →
    bulk (∑ a, M.δ a (V a)) = surface (M.ρ (V 0))
  closed : ∀ b, tangential b →
    surface (-M.ε * M.ρ M.s * pair M.q (M.nabla b)) = 0
  support_current : ∀ B, supported B →
    compact (fun a => pair (M.s • M.G) (current (M.P B) a))
  support_shift : ∀ B, supported B → tangential (M.β B)
  positive : ∀ f : A, f ≠ 0 → ∃ w : A, M.ρ w = 0 ∧
    (∀ B, supported (w • B)) ∧ 0 < bulk (M.s * w * f^2)

variable (R : M.Region) (Λ : A) (κ : ℝ) (T : Mat (n+1) A)

/-- Variation of ∫√|g|(R − 2Λ) + 2ε∫√|h|K plus the matter variation
in the normalization of `PalatiniVariation.first`. -/
def actionRate (B : Mat (n+1) A) :=
  R.bulk (first M.δ M.Γ (M.P B) M.g M.G M.s B Λ κ T) + R.surface (M.ghy B)

def errorTensor := einstein M.δ M.Γ M.g M.G + Λ • M.g - κ • T

theorem integrated {B : Mat (n+1) A} (hb : Bᵀ = B)
    (hs : R.supported B) (hf : M.Fixed B) :
    M.actionRate R Λ κ T B = R.bulk (M.s * pair B (M.errorTensor Λ κ T)) := by
  have ht : TorsionFree M.Γ := leviCivita_torsion_free _ _ _ M.symm
  have hc : Compatible M.δ M.Γ M.g := leviCivita_compatible _ _ _ M.symm M.inv
  have he := R.stokes _ (R.support_current B hs)
  rw [actionRate, bulk_boundary _ _ _ _ _ _ M.inv ht hc M.volume, map_add, boundary, he,
    add_right_comm, ← map_add, M.residual hb hf, R.closed _ (R.support_shift B hs), zero_add]
  rfl

def stationary := ∀ B : Mat (n+1) A, Bᵀ = B → R.supported B → M.Fixed B →
  M.actionRate R Λ κ T B = 0

theorem interior (w : A) (hw : M.ρ w = 0) (B : Mat (n+1) A) : M.Fixed (w • B) := by
  intro i j
  simp [H, hw]

omit [Algebra ℝ A] in
theorem test_pair (X : Mat (n+1) A) (i j : Fin (n+1)) :
    pair (Matrix.single i j 1) X = X i j := by
  simp [pair, Matrix.single_apply, ite_and, ite_mul]

/-- Dirichlet stationarity is equivalent to the bulk metric equation.
The forward implication uses interior tests, the reverse one permits
support meeting the boundary. -/
theorem equation (hT : Tᵀ = T) :
    M.stationary R Λ κ T ↔ einstein M.δ M.Γ M.g M.G + Λ • M.g = κ • T := by
  rw [← sub_eq_zero]
  change _ ↔ M.errorTensor Λ κ T = 0
  constructor
  · intro he
    let X := M.errorTensor Λ κ T
    have ht : TorsionFree M.Γ := leviCivita_torsion_free _ _ _ M.symm
    have hc : Compatible M.δ M.Γ M.g := leviCivita_compatible _ _ _ M.symm M.inv
    have sym : Xᵀ = X := by
      simp only [X, errorTensor, transpose_sub, transpose_add, transpose_smul, hT, M.symm,
        einstein_symm _ _ _ _ M.comm ht M.symm M.inv hc]
    ext i j
    change X i j = 0
    by_contra hn
    obtain ⟨w,hw,hs,hp⟩ := R.positive _ hn
    let B := X i j • (Matrix.single i j (1 : A) + Matrix.single j i 1)
    have hb : (w • B)ᵀ = w • B := by simp [B, add_comm]
    have h := he _ hb (hs B) (M.interior w hw B)
    rw [M.integrated R Λ κ T hb (hs B) (M.interior w hw B)] at h
    have hji : X j i = X i j := congrFun (congrFun sym i) j
    have eq : M.s * pair (w • B) X = M.s * w * (X i j)^2 + M.s * w * (X i j)^2 := by
      simp only [B, pair_smul, add_pair, test_pair, hji]
      ring
    change R.bulk (M.s * pair (w • B) X) = 0 at h
    rw [eq, map_add] at h
    linarith only [h,hp]
  · intro he B hb hs hf
    rw [M.integrated R Λ κ T hb hs hf, he]
    simp [pair]

end Patch
end
end FromAxioms.DirichletAction

/-!
## Checking the first variations in the dual numbers

Apply the same Einstein–Hilbert and mean curvature expressions to fields
with a square-zero first order part. The volume rate uses the logarithmic
determinant derivative. Matter is specified by its metric stress.
-/

namespace FromAxioms.DirichletAction.Patch
open Matrix Curvature FirstOrderAction PalatiniVariation TrivSqZeroExt
noncomputable section

variable {n : ℕ} {A S : Type*} [CommRing A] [Algebra ℝ A] [CommRing S] [Algebra ℝ S]

omit [Algebra ℝ A] in
theorem pair_rate (U V X Y : Mat n A) :
    (pair (MetricJets.field U V) (MetricJets.field X Y)).snd = pair V X + pair U Y := by
  simp [pair, MetricJets.field, snd_sum, MulOpposite.smul_eq_mul_unop,
    Finset.sum_add_distrib, add_comm]

theorem ricci_rate (δ : Fin n → Derivation ℝ A A) (Γ P : Conn n A) :
    ricci (MetricJets.jets δ) (MetricJets.bundle Γ P) =
    MetricJets.field (ricci δ Γ) (linear δ P + product Γ P + product P Γ) := by
  rw [FirstOrderAction.split, FirstOrderAction.split]
  ext i j <;>
    simp [linear, product, MetricJets.bundle, MetricJets.field, MetricJets.jets, Matrix.mul_apply,
      fst_sum, snd_sum, MulOpposite.smul_eq_mul_unop, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, add_comm, mul_comm]
  abel

variable (M : Patch n A S)

def volumeRate (B : Mat (n+1) A) :=
  -((1/2 : ℝ) • pair B M.g) * M.s

theorem density_rate (B : Mat (n+1) A) :
    MetricJets.pair M.s (M.volumeRate B) • MetricJets.field M.G B =
      MetricJets.field (M.s • M.G) (densityChange M.g M.G M.s B) := by
  ext i j <;> simp [MetricJets.field, densityChange, volumeRate, MulOpposite.smul_eq_mul_unop]
  simp only [Algebra.smul_def]
  ring

def hilbert (B : Mat (n+1) A) (Λ : A) :=
  let vol := MetricJets.pair M.s (M.volumeRate B)
  let g := MetricJets.field M.g (M.H B)
  let q := MetricJets.field M.G B
  let D := MetricJets.jets M.δ
  pair (vol • q) (ricci D (leviCivita D g q)) - 2 * MetricJets.pair Λ 0 * vol

theorem bulk_rate (B : Mat (n+1) A) (Λ : A) (κ : ℝ) (T : Mat (n+1) A) :
    (M.hilbert B Λ).snd - M.s * pair B (κ • T) =
      first M.δ M.Γ (M.P B) M.g M.G M.s B Λ κ T := by
  have hc := MetricJets.connection M.δ M.g M.G (M.H B)
  rw [M.inverse_rate] at hc
  unfold hilbert
  dsimp only
  rw [hc, density_rate, ricci_rate, snd_sub, pair_rate]
  rw [first, pair_sub, pair_comm B (Λ • M.g), pair_smul Λ, pair_comm M.g]
  have ht : (1/2 : ℝ) • pair B M.g + (1/2 : ℝ) • pair B M.g = pair B M.g := by
    rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
  simp [volumeRate, Γ, P, two_mul, Algebra.smul_def] at ht ⊢
  linear_combination Λ * M.s * ht

/-- With fixed induced metric the surface density and inverse induced
metric have constant jets. Kᵢⱼ = −n₀ Γ⁰ᵢⱼ along the hypersurface. -/
def york (B : Mat (n+1) A) :=
  let ν := MetricJets.pair M.ε (M.normalRate B)
  let symbols := MetricJets.field M.symbol (M.U (M.P B))
  MetricJets.pair (2 * M.ε * M.ρ M.s) 0 *
    pair (MetricJets.field M.q 0) (-(ν • symbols))

theorem boundary_rate {B : Mat (n+1) A} (hf : M.Fixed B) :
    (M.york B).snd = M.ghy B := by
  have hk : -(MetricJets.pair M.ε (M.normalRate B) •
      MetricJets.field M.symbol (M.U (M.P B))) = MetricJets.field M.K (M.changeK B) := by
    ext i j <;> simp [MetricJets.field, K, changeK, MulOpposite.smul_eq_mul_unop, add_comm]
  unfold york
  dsimp only
  rw [hk, snd_mul, pair_rate, M.ghy_fixed hf]
  simp [changeK, pair, Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    mul_add, mul_left_comm, mul_assoc]

/-- Stationarity read directly from the first order coefficients of
the two action densities, with the conventional source variation. -/
theorem stationarity_iff (R : M.Region) (Λ : A) (κ : ℝ) (T : Mat (n+1) A) (hT : Tᵀ = T) :
    (∀ B : Mat (n+1) A, Bᵀ = B → R.supported B → M.Fixed B →
      R.bulk ((M.hilbert B Λ).snd - M.s * pair B (κ • T)) + R.surface (M.york B).snd = 0) ↔
    einstein M.δ M.Γ M.g M.G + Λ • M.g = κ • T := by
  rw [← M.equation R Λ κ T hT]
  unfold stationary actionRate
  constructor <;> intro he B hb hs hf <;>
    simpa only [M.bulk_rate, M.boundary_rate hf] using he B hb hs hf

end
end FromAxioms.DirichletAction.Patch
