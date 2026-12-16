import FromAxioms.ActionCovariance

/-!
# Gauge invariant functions of the connection and its first derivatives

Work at a point with the value of the gauge transformation fixed to
the identity. Its logarithm has arbitrary gradient and symmetric Hessian
in the Lie algebra. Indices are in derivative-first order. No polynomial
or dimension bound is used in the factorization theorem.
-/
namespace FromAxioms.ConnectionJets
noncomputable section

variable {I R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module R V]

structure Raw (I R V : Type*) where
  A : I → R
  dA : I → I → R
  ψ : V
  dψ : I → V

structure Covariant (I R V : Type*) where
  F : I → I → R
  ψ : V
  Dψ : I → V

def reduce (j : Raw I R V) : Covariant I R V where
  F := fun i k => j.dA i k - j.dA k i + (j.A i * j.A k - j.A k * j.A i)
  ψ := j.ψ
  Dψ := fun i => j.dψ i + j.A i • j.ψ

/-- With gradient p and log-Hessian h the ordinary second derivative
of the group element is h + (pᵢpⱼ+pⱼpᵢ)/2. Substitution in the product
rule for g A g⁻¹ − (∂g) g⁻¹ gives the last term below. -/
def change (j : Raw I R V) (p : I → R) (h : I → I → R) : Raw I R V where
  A := fun i => j.A i - p i
  dA := fun i k => j.dA i k + (p i * j.A k - j.A k * p i) - h i k -
    (1/2:ℂ) • (p i * p k - p k * p i)
  ψ := j.ψ
  dψ := fun i => j.dψ i + p i • j.ψ

theorem invariant (j : Raw I R V) (p : I → R) (h : I → I → R)
    (hs : ∀ i k, h i k = h k i) : reduce (change j p h) = reduce j := by
  unfold reduce
  congr 1
  · funext i k
    simp only [change,hs k i,sub_mul,mul_sub]
    module
  · funext i
    simp only [change,sub_smul]
    abel

def sectionAt (x : Covariant I R V) : Raw I R V where
  A := fun _ => 0
  dA := fun i k => (1/2:ℂ) • x.F i k
  ψ := x.ψ
  dψ := x.Dψ

def symmetric (j : Raw I R V) (i k : I) := (1/2:ℂ) • (j.dA i k + j.dA k i)

theorem normal (j : Raw I R V) :
    change j j.A (symmetric j) = sectionAt (reduce j) := by
  unfold sectionAt change
  congr 1
  · funext i
    exact sub_self _
  · funext i k
    simp only [symmetric,reduce]
    module

/- Use a matrix Lie algebra in an arbitrary representation. -/
variable (L : Submodule ℂ R)

def closed := ∀ x ∈ L, ∀ y ∈ L, x*y - y*x ∈ L

def legal (j : Raw I R V) := (∀ i, j.A i ∈ L) ∧ ∀ i k, j.dA i k ∈ L

def shift (p : I → R) (h : I → I → R) :=
  (∀ i, p i ∈ L) ∧ (∀ i k, h i k ∈ L) ∧ ∀ i k, h i k = h k i

theorem legal_change (bracket : closed L) {j : Raw I R V} (hj : legal L j)
    {p : I → R} {h : I → I → R} (hh : shift L p h) : legal L (change j p h) :=
  ⟨fun i => L.sub_mem (hj.1 i) (hh.1 i), fun i k =>
    L.sub_mem (L.sub_mem (L.add_mem (hj.2 i k) (bracket _ (hh.1 i) _ (hj.1 k)))
      (hh.2.1 i k)) (L.smul_mem _ (bracket _ (hh.1 i) _ (hh.1 k)))⟩

omit [AddCommGroup V] [Module R V] in
theorem fixing {j : Raw I R V} (hj : legal L j) : shift L j.A (symmetric j) :=
  ⟨hj.1,fun i k => L.smul_mem _ (L.add_mem (hj.2 i k) (hj.2 k i)),
   fun i k => by unfold symmetric; rw [add_comm]⟩

variable {W : Type*} (f : Raw I R V → W)

def gaugeInvariant :=
  ∀ j, legal L j → ∀ p h, shift L p h → f (change j p h) = f j

/-- Invariance under local gauge changes fixing the point's frame
is equivalent to dependence on F, ψ and Dψ alone. Constant gauge
changes still constrain their internal contractions. -/
theorem factor (bracket : closed L) :
    gaugeInvariant L f ↔ ∃ g : Covariant I R V → W, ∀ j, legal L j → f j = g (reduce j) := by
  constructor
  · intro h
    refine ⟨f ∘ sectionAt,fun j hj => ?_⟩
    simpa only [Function.comp_apply,normal] using (h j hj _ _ (fixing L hj)).symm
  · rintro ⟨g,hg⟩ j hj p h hh
    rw [hg _ (legal_change L bracket hj hh),invariant j p h hh.2.2,hg _ hj]

theorem all_curvatures (x : Covariant I R V) (values : ∀ i k, x.F i k ∈ L)
    (skew : ∀ i k, x.F i k = -x.F k i) :
    legal L (sectionAt x) ∧ reduce (sectionAt x) = x := by
  refine ⟨⟨fun _ => L.zero_mem,fun i k => L.smul_mem _ (values i k)⟩,?_⟩
  cases x with
  | mk F ψ Dψ =>
    simp only [reduce,sectionAt,zero_mul,sub_zero,add_zero,zero_smul]
    congr 1
    funext i k
    have hs : F k i = -F i k := skew k i
    rw [hs]
    module

/-- Two invariant descriptions agreeing on all raw jets agree on
every admissible curvature and matter jet. -/
theorem unique {g k : Covariant I R V → W}
    (same : ∀ j, legal L j → g (reduce j) = k (reduce j))
    (x : Covariant I R V) (values : ∀ i j, x.F i j ∈ L)
    (skew : ∀ i j, x.F i j = -x.F j i) : g x = k x := by
  obtain ⟨ok,eq⟩ := all_curvatures L x values skew
  simpa only [eq] using same _ ok

end
end FromAxioms.ConnectionJets
