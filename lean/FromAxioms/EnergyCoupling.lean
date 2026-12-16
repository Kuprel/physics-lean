import FromAxioms.SpinTwoDetector
import FromAxioms.VacuumCurvature

/-!
# From one long-range source to coupling to total energy

Start with unrelated sources for the different species. Normalize each
by the energy of its preparation. Use two static experiments per edge
of a connected collision graph, with each endpoint acting in turn as
the reference. Their measured low-momentum responses are the couplings
of the spin-two current model. Three frame readings per reference
suffice. One source must have a pole. No assumption of a
one-dimensional massless space or equality of source vectors is used.
-/
namespace FromAxioms.EnergyCoupling
open Filter Topology FiniteGap VacuumCurvature SpinTwoDetector
  ModelOperations TransitionMeter
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (h : Stable B)

def responseAt (x : E) (k : ℝ) : E :=
  if hk : 0 < k then (static B h hk x).exists.choose else 0

theorem solves (x : E) {k : ℝ} (hk : 0 < k) :
    B (responseAt B h x k) + k • responseAt B h x k = x := by
  rw [responseAt,dif_pos hk]
  exact (static B h hk x).exists.choose_spec

theorem static_limit (x : E) :
    Tendsto (fun k : ℝ => k • responseAt B h x k) (𝓝[>] 0) (𝓝 (residue B x)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let C := ‖x - residue B x‖ / (sector B h).d
  have lim : Tendsto (fun k : ℝ => k * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((show Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) from tendsto_id).mul_const C))
  apply squeeze_zero_norm' _ lim
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  have e := estimate B h hk' (solves B h x hk')
  have eq : k • responseAt B h x k - residue B x =
      k • (responseAt B h x k - k⁻¹ • residue B x) := by
    rw [smul_sub,smul_inv_smul₀ hk'.ne']
  rw [eq,norm_smul,Real.norm_of_nonneg hk'.le]
  exact mul_le_mul_of_nonneg_left e hk'.le

/-- The static exchange coefficient is defined by measurements
between the actual sources. -/
def exchange (x y : E) :=
  limUnder (𝓝[>] (0:ℝ)) (fun k => k * inner ℝ x (responseAt B h y k))

theorem measured (x y : E) : exchange B h x y = inner ℝ (residue B x) (residue B y) := by
  have e : Tendsto (fun k => k * inner ℝ x (responseAt B h y k)) (𝓝[>] 0)
      (𝓝 (inner ℝ x (residue B y))) := by
    simpa only [real_inner_smul_right] using
      (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (static_limit B h y)
  have ht := ((LinearMap.ker B).mem_orthogonal' _).mp (remainder B x)
    _ (LinearMap.mem_ker.mpr (kernel B y))
  rw [inner_sub_left,sub_eq_zero] at ht
  exact e.limUnder_eq.trans ht

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

/-- Only compare the tested observers in this collision. -/
def same (C : Collision) (x y : ℝ) :=
  ∀ a : ℝ, a = 1 ∨ a = -1 → RayEmission.observer (Gauge.shiftFrame a 0) →
    Tendsto (fun ω => probability C x y D a ω - probability C x y D 0 ω) (𝓝[>] 0) (𝓝 0)

theorem single (C : Collision) (x y : ℝ) : same D C x y ↔ x = y := by
  rw [← Complex.ofReal_inj,← universal C _ _ D]
  exact ⟨fun h a ha => h a ha (RayEmission.allowed _ _),fun h a ha _ => h a ha⟩

def edge (x y : E) :=
  ∃ C : Collision,
    same D C (exchange B h x x) (exchange B h x y) ∧
    same D C (exchange B h y x) (exchange B h y y)

theorem equality_of_exchange {x y : E}
    (hx : exchange B h x x = exchange B h x y)
    (hy : exchange B h y x = exchange B h y y) : residue B x = residue B y := by
  rw [measured,measured] at hx hy
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hx,hy,sub_self,sub_self,sub_self]

theorem equality {x y : E} (test : edge B h D x y) : residue B x = residue B y := by
  obtain ⟨C,hx,hy⟩ := test
  exact equality_of_exchange B h ((single D C _ _).mp hx) ((single D C _ _).mp hy)

variable (energy : ι → ℝ) (source : ι → E) (meet : ι → ι → Prop)

def normalized (i : ι) := (energy i)⁻¹ • source i

def comparisons := ∀ i j, meet i j →
  edge B h D (normalized energy source i) (normalized energy source j)

theorem connected (links : ∀ i j, Relation.EqvGen meet i j)
    (s1 : comparisons B h D energy source meet) (i j : ι) :
    residue B (normalized energy source i) = residue B (normalized energy source j) := by
  induction links i j with
  | rel i j hij => exact equality B h D (s1 i j hij)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem scale (a : ℝ) (x : E) : residue B (a • x) = a • residue B x := by
  let _ := FiniteDimensional.complete ℝ E
  exact map_smul (LinearMap.ker B).starProjection _ _

def total (s : Finset ι) (w : ι → ℝ) := ∑ i ∈ s, w i • source i

def universalEnergy :=
  ∃ r : E, r ≠ 0 ∧ B r = 0 ∧ (∀ i, residue B (source i) = energy i • r) ∧
    ∀ (s : Finset ι) (w : ι → ℝ),
      residue B (total source s w) = (∑ i ∈ s, w i * energy i) • r ∧
      (pole B (total source s w) ↔ ∑ i ∈ s, w i * energy i ≠ 0) ∧
      ∀ k : ℝ, 0 < k →
        ‖responseAt B h (total source s w) k - k⁻¹ • ((∑ i ∈ s, w i * energy i) • r)‖ ≤
          ‖total source s w - (∑ i ∈ s, w i * energy i) • r‖ / (sector B h).d

theorem from_residues (positive : ∀ i, 0 < energy i)
    (same : ∀ i j, residue B (normalized energy source i) = residue B (normalized energy source j))
    (s4 : ∃ i, pole B (source i)) : universalEnergy B h energy source := by
  obtain ⟨j,hj⟩ := s4
  let r := residue B (normalized energy source j)
  have he (i : ι) : residue B (source i) = energy i • r := by
    have e : residue B (normalized energy source i) = r :=
      same i j
    rw [← e,normalized,scale,smul_inv_smul₀ (positive i).ne']
  have hr : r ≠ 0 := by
    intro hz
    apply (range_iff B h (source j) |>.mp hj)
    rw [he,hz,smul_zero]
  refine ⟨r,hr,kernel _ _,he,fun s w => ?_⟩
  have sum : residue B (total source s w) = (∑ i ∈ s, w i * energy i) • r := by
    let _ := FiniteDimensional.complete ℝ E
    unfold total
    rw [show residue B = ⇑(LinearMap.ker B).starProjection from rfl,map_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    change residue B (w i • source i) = _
    rw [scale,he,smul_smul]
  refine ⟨sum,?_,fun k hk => ?_⟩
  · rw [range_iff B h,sum,smul_ne_zero_iff]
    simp [hr]
  · rw [← sum]
    exact estimate B h hk (solves B h _ hk)

theorem coupling (positive : ∀ i, 0 < energy i)
    (links : ∀ i j, Relation.EqvGen meet i j)
    (s1 : comparisons B h D energy source meet)
    (s4 : ∃ i, pole B (source i)) : universalEnergy B h energy source :=
  from_residues B h energy source positive (connected B h D energy source meet links s1) s4

end
end FromAxioms.EnergyCoupling
