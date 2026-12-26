import math.BMNCutoffSums

/-!
# An exact scalar test for an eigenvalue near one free pair
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Matrix Modes
variable {M n : ℕ} {g z e : ℝ}

def test (M : ℕ) (g : ℝ) (n : ℕ) (e z : ℝ) :=
  (system M g n e z).scalar (light g n) (heavy g n) z (e - bulkEnergy g n)

theorem necessary (hg : 0 ≤ g) (hn : n ≤ M) (reg : Regular g n e)
    (h : Level M g z e) : test M g n e z = 0 := by
  obtain ⟨v,nz,hv⟩ := h
  let i : Gap M := ⟨n,by omega⟩
  let P := moment (light g) v
  let Q := moment (heavy g) v
  have r : v = reconstruct M g n e z (v i) P Q := reconstruct_eigen hg reg hv i rfl
  have a : (e-bulkEnergy g n)*v i = z*(light g n*P-heavy g n*Q) := by
    have t := (eigen_iff hg z e v).mp hv i
    change (bulkEnergy g n-e)*v i = z*(heavy g n*Q-light g n*P) at t
    linear_combination -t
  have d := (compatible hn g e z (v i) P Q).mp
    (by rw [← r]; exact ⟨rfl,rfl⟩)
  refine System.singular _ _ _ _ _ a d.1 d.2 ?_
  by_contra! q
  apply nz
  rw [q.1,q.2.1,q.2.2] at r
  rw [r]
  funext j
  simp [reconstruct]

theorem sufficient (hg : 0 ≤ g) (hn : n ≤ M) (reg : Regular g n e)
    (d : (system M g n e z).det ≠ 0) (h : test M g n e z = 0) :
    Level M g z e := by
  let K := system M g n e z
  let l := light g n
  let k := heavy g n
  let P := K.left l k
  let Q := K.right l k
  let v := reconstruct M g n e z K.det P Q
  have a : moment (light g) v = P ∧ moment (heavy g) v = Q :=
    (compatible hn g e z K.det P Q).mpr ⟨K.solve_left l k,K.solve_right l k⟩
  refine ⟨v,?_,(eigen_iff hg z e v).mpr ?_⟩
  · intro y
    have b := congrFun y (⟨n,by omega⟩ : Gap M)
    apply d
    simpa only [v,reconstruct,ite_true,Pi.zero_apply] using b
  intro i
  rw [a.1,a.2]
  by_cases hi : i.val = n
  · simp only [v,reconstruct,hi,ite_true]
    change (e-bulkEnergy g n)*K.det - z*(l*P-k*Q) = 0 at h
    change (bulkEnergy g n-e)*K.det = z*(k*Q-l*P)
    linear_combination -h
  simp only [v,reconstruct,ite_eq_right hi]
  exact mul_div_cancel₀ _ (reg i.val hi)

end
end Theory.PlaneWave.Cutoff
