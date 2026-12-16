import FromAxioms.PhotonPolarization
import FromAxioms.FieldPolynomials

/-!
# Free photon field on the algebraic finite-particle domain

The one-particle space is the direct sum of the two helicity spaces.
The chiral field creates one helicity and annihilates its opposite.
At positive imaginary-time splitting it acts on every polynomial.
Locality below means the spacelike boundary of every matrix element
of their commutator, in the adapted frame of the two insertions.
-/
namespace FromAxioms.PhotonField
noncomputable section
open MaxwellPackets FieldPolynomials Filter Topology SpinStatistics SpinFrame Matrix
open scoped InnerProductSpace

abbrev One := Bool → H
abbrev State := FieldPolynomials.Poly One
abbrev Operator := Module.End ℂ State
abbrev Probe := Module.Dual ℂ State

def bra (b : Bool) (f : H) : Module.Dual ℂ One :=
  (innerₛₗ ℂ f).comp (LinearMap.proj (!b))

def create (b : Bool) (f : H) : One := Pi.single b f

def chiral (b : Bool) (f : Bool → H) : Operator :=
  field (bra b (f (!b))) (create b (f b))

theorem pairing (b c : Bool) (f g : Bool → H) :
    bra b (f (!b)) (create c (g c)) =
      if b = c then 0 else ⟪f c, g c⟫_ℂ := by
  change ⟪f (!b), create c (g c) (!b)⟫_ℂ = _
  cases b <;> cases c <;> simp [create]

theorem contraction (b c : Bool) (f g : Bool → H) :
    vacuum (chiral b f (chiral c g 1)) =
      if b = c then 0 else ⟪f c, g c⟫_ℂ := by
  rw [chiral, chiral, two_point, pairing]

theorem central (b c : Bool) (f g : Bool → H) (ψ : State) :
    chiral b f (chiral c g ψ) - chiral c g (chiral b f ψ) =
      (vacuum (chiral b f (chiral c g 1)) - vacuum (chiral c g (chiral b f 1))) • ψ := by
  unfold chiral
  rw [FieldPolynomials.commutator,two_point,two_point]

def component {ε : ℝ} (he : 0 < ε) (r : ℝ) (b : Bool) (i : Fin 3) :=
  chiral b (fun s => packet he r s i)

def coefficient (b c : Bool) (i j : Fin 3) (ε r : ℝ) : ℂ :=
  if b = c then 0 else if i = j then kernel i ε r else 0

theorem axis {ε : ℝ} (he : 0 < ε) (l r : ℝ) (b c : Bool) (i j : Fin 3) (ψ : State) :
    component he l b i (component he r c j ψ) -
      component he r c j (component he l b i ψ) =
      (coefficient b c i j ε (r-l) - coefficient c b j i ε (l-r)) • ψ := by
  unfold component
  rw [central,contraction,contraction,overlap,overlap]
  rfl

def bracket (l r : ℝ) (b c : Bool) (i j : Fin 3) (ψ : State) (ε : ℝ) : State :=
  if he : 0 < ε then
    component he l b i (component he r c j ψ) - component he r c j (component he l b i ψ)
  else 0

theorem axis_locality {l r : ℝ} (hr : l ≠ r) (b c : Bool) (i j : Fin 3)
    (ψ : State) (u : Probe) :
    Tendsto (fun ε => u (bracket l r b c i j ψ ε)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε => coefficient b c i j ε (r-l) - coefficient c b j i ε (l-r))
      (𝓝[>] 0) (𝓝 0) := by
    by_cases ha : b = c
    · subst c; simp [coefficient]
    by_cases hi : i = j
    · subst j
      have ht := (MaxwellPackets.limit i (sub_ne_zero.mpr (Ne.symm hr))).sub
        (MaxwellPackets.limit i (sub_ne_zero.mpr hr))
      have hsym : kernel i 0 (l-r) = kernel i 0 (r-l) := by
        rw [← neg_sub r l, reflection]
      simpa only [coefficient, if_neg ha, if_neg (Ne.symm ha), ↓reduceIte, hsym, sub_self] using ht
    · simp [coefficient, ha,Ne.symm ha,hi,Ne.symm hi]
  have ht := h.mul_const (u ψ)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [bracket, dif_pos (show 0 < ε from he), axis, map_smul, smul_eq_mul]


abbrev Index := Bool × Fin 3
abbrev Test := Index → ℂ

/-- A fixed contraction of field-strength indices in the chosen frame.
This includes the real electric and magnetic components and their boosts. -/
def observable {ε : ℝ} (he : 0 < ε) (r : ℝ) (a : Test) : Operator :=
  ∑ i : Index, a i • component he r i.1 i.2

def comm (l r : ℝ) (a d : Test) (ψ : State) (ε : ℝ) :=
  if he : 0 < ε then
    observable he l a (observable he r d ψ) - observable he r d (observable he l a ψ)
  else 0

theorem expand (l r : ℝ) (a d : Test) (ψ : State) (ε : ℝ) :
    comm l r a d ψ ε =
      ∑ i : Index, ∑ j : Index, (a i * d j) • bracket l r i.1 j.1 i.2 j.2 ψ ε := by
  by_cases he : 0 < ε
  · simp only [comm, bracket, dif_pos he, observable, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib]
    apply congrArg₂ (· - ·)
    · rw [Finset.sum_comm]
      simp only [mul_comm (d _) (a _)]
    · rfl
  · simp [comm, bracket, he]

theorem locality {l r : ℝ} (hr : l ≠ r) (a d : Test) (ψ : State) (u : Probe) :
    Tendsto (fun ε => u (comm l r a d ψ ε)) (𝓝[>] 0) (𝓝 0) := by
  simp only [expand, map_sum, map_smul, smul_eq_mul]
  have h (i j : Index) := (axis_locality hr i.1 j.1 i.2 j.2 ψ u).const_mul (a i * d j)
  simpa only [mul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => h i j)))

theorem spacelike_locality (y : Four) (hy : 0 < SpinStatistics.interval y) :
    ∃ A : Spinor, matrix A *ᵥ MassiveModes.axis (Real.sqrt (SpinStatistics.interval y)) = y ∧
      ∀ (a d : Test) (ψ : State) (u : Probe),
        Tendsto (fun ε => u (comm 0 (Real.sqrt (SpinStatistics.interval y)) a d ψ ε))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA⟩ := SpacelikeModes.align y hy
  exact ⟨A,hA,locality (Real.sqrt_pos.mpr hy).ne⟩

end
end FromAxioms.PhotonField
