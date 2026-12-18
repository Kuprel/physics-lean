import math.DoubletDirac

/-!
# Exactly one zero mode

The scalar singlet is parallel. The other seven matrix coordinates
are excluded by the maximum principle. The original first-order
equation makes the surviving coefficient constant. The space of
sections uses restrictions to the orbit, so choices of smooth
extension never contribute additional kernel vectors.
-/
namespace Theory.Doublet
open Matrix FrameCalculus
open scoped Matrix.Norms.L2Operator
noncomputable section

def entry (i : I₄) (j : Fin 2) : V →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j : V →ₗ[ℝ] ℂ).toContinuousLinearMap

variable {f : M → V} {g : M}

theorem ZeroMode.kill (h : ZeroMode f) (hg : g ∈ orbit) (l : V →L[ℝ] ℂ)
    {c : ℝ} (hc : 0 < c) (hl : ∀ v, l (potential v) = c • l v) : l (f g) = 0 := by
  refine vanish_complex skew h.smooth l hc ?_ hg
  intro y hy
  rw [h.square hy,hl]

theorem ZeroMode.point (h : ZeroMode f) (hg : g ∈ orbit) :
    f g = (f g 0 0) • seed := by
  have d : f g 0 0 - f g 1 1 = 0 :=
    h.kill hg (entry 0 0 - entry 1 1) (c := 4) (by norm_num) (fun v => by
      change potential v 0 0 - potential v 1 1 = (4:ℝ) • (v 0 0 - v 1 1)
      simp [potential,Complex.real_smul]
      ring)
  have a : f g 0 1 = 0 := h.kill hg (entry 0 1) (c := 4) (by norm_num) (fun v => by
    change potential v 0 1 = (4:ℝ) • v 0 1
    simp [potential,Complex.real_smul])
  have b : f g 1 0 = 0 := h.kill hg (entry 1 0) (c := 4) (by norm_num) (fun v => by
    change potential v 1 0 = (4:ℝ) • v 1 0
    simp [potential,Complex.real_smul])
  have e (i : I₄) (j : Fin 2) (hi : 2 ≤ i) : f g i j = 0 := by
    refine h.kill hg (entry i j) (c := 3) (by norm_num) (fun v => ?_)
    change potential v i j = (3:ℝ) • v i j
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [potential,Complex.real_smul]
  have e₁ := e 2 0 (by decide)
  have e₂ := e 2 1 (by decide)
  have e₃ := e 3 0 (by decide)
  have e₄ := e 3 1 (by decide)
  have hd := (sub_eq_zero.mp d).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seed,a,b,hd,e₁,e₂,e₃,e₄]

def project : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v 0 0 • seed
      map_add' := by intros; simp [add_smul]
      map_smul' := fun r v => smul_assoc r (v 0 0) seed }

theorem ZeroMode.horizontal_point (h : ZeroMode f) (hg : g ∈ orbit) (i : I₄) :
    X (horizontal i) f g = (X (horizontal i) f g 0 0) • seed := by
  have he := differentiate (h.smooth.differentiable (by norm_num)) g (horizontal i) 0
  rw [start] at he
  have h' := project.hasFDerivAt.comp_hasDerivAt 0 he
  have e : project ∘ (fun s => f (path g (horizontal i) s)) =
      (fun s => f (path g (horizontal i) s)) := funext fun s => (h.point (path_mem hg i s)).symm
  rw [e] at h'
  exact he.unique h'

theorem ZeroMode.parallel (h : ZeroMode f) (i : I₄) (g : M) (hg : g ∈ orbit) :
    X (horizontal i) f g = 0 := by
  let z : I₄ → ℂ := fun j => X (horizontal j) f g 0 0
  have hs : symbol z = 0 := by
    rw [← h.kernel _ hg]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun w : V => QEDLoop.γ j * w) (h.horizontal_point hg j).symm
  have hz : X (horizontal i) f g 0 0 = 0 := symbol_injective hs i
  exact (h.horizontal_point hg i).trans (by rw [hz,zero_smul])

theorem ZeroMode.unique (h : ZeroMode f) (hg : g ∈ orbit) : f g = f 1 0 0 • seed :=
  (constant (h.smooth.differentiable (by norm_num)) h.parallel hg).trans
    (h.point orbit.one_mem)

theorem constant_mode (z : ℂ) : ZeroMode (fun _ => z • seed) := by
  refine ⟨contDiff_const,?_,?_⟩
  · intro g hg i j h
    have he := invariant h
    rw [curvature,sub_eq_zero] at he
    simp [X,Matrix.mul_smul,Matrix.smul_mul,he]
  · intro g _
    simp [D,X]

abbrev Section := ↥orbit → V
def kernel : Submodule ℂ Section := Submodule.span ℂ ({fun _ => seed} : Set Section)

theorem in_kernel (u : Section) :
    u ∈ kernel ↔ ∃ f : M → V, ZeroMode f ∧ ∀ g : ↥orbit, u g = f g := by
  rw [kernel,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,constant_mode z,fun _ => rfl⟩
  · rintro ⟨f,h,he⟩
    exact ⟨f 1 0 0,funext fun g => ((he g).trans (h.unique g.property)).symm⟩

theorem dimension : Module.finrank ℂ kernel = 1 := by
  apply finrank_span_singleton
  intro h
  have he := congrArg (fun u : Section => u 1 0 0) h
  simp [seed] at he

end
end Theory.Doublet
