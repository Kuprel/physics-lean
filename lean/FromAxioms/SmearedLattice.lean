import FromAxioms.ModeLimits
import FromAxioms.FieldConvergence

/-!
# Continuum limit of a massive periodic free field

Each insertion can have its own time and square-summable Fourier test.
We use ℏ = 1 and normalized spatial Fourier modes. The finite lattice is
embedded by zero extension outside the retained momentum band. Its
polynomial vacuum matrix elements agree exactly with the embedded ones.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open DiagonalEnergy WightmanDomain

variable {J T : Type*}

theorem cut_inner (s : Finset J) (f g : Space J) (h : ∀ j ∉ s, f j = 0) :
    cov (fun j : s => f j) (fun j : s => g j) = kernel f g := by
  rw [kernel,lp.inner_eq_tsum,tsum_eq_sum (s := s) (fun j hj => by rw [h j hj,inner_zero_left])]
  unfold cov
  rw [Finset.sum_coe_sort s (fun j => conj (f j) * g j)]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply,mul_comm]

theorem cut_moment (s : Finset J) (f : T → Space J) (h : ∀ x j, j ∉ s → f x j = 0)
    (l : List T) :
    moment (fun x (j : s) => f x j) l = wick kernel (l.map f) := by
  rw [lattice_wick,wick_map]
  congr 1
  exact funext fun x => funext fun y => cut_inner s (f x) (f y) (h x)

variable {d : ℕ} {L m : ℝ}

abbrev Test (d : ℕ) := ℝ × Space (Index d)

def discrete (L : ℝ) (hm : 0 < m) (n : ℕ) (x : Test d) :=
  latticeProfile (band d n) (mesh L n) hm (momentum L) x.1 x.2

def continuum (L : ℝ) (hm : 0 < m) (x : Test d) :=
  limitProfile hm (momentum L) x.1 x.2

def modes (L : ℝ) (hm : 0 < m) (n : ℕ) (x : Test d) (j : band d n) := discrete L hm n x j

theorem zero_outside (L : ℝ) (hm : 0 < m) (n : ℕ) (x : Test d) (j : Index d)
    (hj : j ∉ band d n) : discrete L hm n x j = 0 := by
  change x.2 j * cut (band d n) _ _ _ _ j = 0
  simp [cut,hj]

theorem discrete_limit (hL : 0 < L) (hm : 0 < m) (x : Test d) :
    Tendsto (fun n => discrete L hm n x) atTop (𝓝 (continuum L hm x)) :=
  profile_limit band_exhausts (mesh_shrinks hL) hm _ _ _

variable (D : GramCompletion.Model (vacuum (Space (Index d))).core)

def correlator (l : List (Test d)) (A : Test d → Space (Index d)) :=
  ⟪(Ω D).val,((l.map A).foldr (fun f v => field D f v) (Ω D)).val⟫_ℂ

theorem finite_agreement (L : ℝ) (hm : 0 < m) (n : ℕ) (l : List (Test d)) :
    moment (modes L hm n) l = correlator D l (discrete L hm n) := by
  rw [correlator,vacuum_value]
  exact cut_moment (band d n) _ (zero_outside L hm n) l

theorem vacuum_limit (hL : 0 < L) (hm : 0 < m) (l : List (Test d)) :
    Tendsto (fun n => moment (modes L hm n) l) atTop (𝓝 (correlator D l (continuum L hm))) := by
  simp_rw [finite_agreement D,correlator,vacuum_value]
  exact correlations (a := discrete L hm) (discrete_limit hL hm) l


/-- On the common dense domain the sampled fields and their commutators
converge in Hilbert norm. All finite-lattice vacuum correlations converge,
including at unequal times. -/
theorem smeared_limit (hL : 0 < L) (hm : 0 < m) :
    let A := fun n (x : Test d) => field D (discrete L hm n x)
    let F := fun x => field D (continuum L hm x)
    Dense (domain D : Set D.F) ∧
      (∀ x v, Tendsto (fun n => (A n x v).val) atTop (𝓝 (F x v).val)) ∧
      (∀ x y v, Tendsto (fun n => ((A n x * A n y - A n y * A n x) v).val) atTop
        (𝓝 ((F x * F y - F y * F x) v).val)) ∧
      ∀ l, Tendsto (fun n => moment (modes L hm n) l) atTop (𝓝 (correlator D l (continuum L hm))) :=
  ⟨dense D,fun x => strong D (discrete_limit hL hm x),
    fun x y => commutator_limit D (discrete_limit hL hm x) (discrete_limit hL hm y),
    vacuum_limit D hL hm⟩


end
end FromAxioms.FreeField
