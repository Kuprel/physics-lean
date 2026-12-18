import math.FrameGenerator

/-!
# The initial slopes determine the whole action

A fixed square array of scalar derivatives at zero determines the
traceless generator. It consequently determines every probability at
every real parameter, for every input.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateEffects SchrodingerMath KadisonWigner Universal
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {f g : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}
variable {H K : Matrix (Fin n) (Fin n) ℂ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def Probes.rate (b : Probes n) (H : M) (i j : Fin (n^2)) : ℝ :=
  table _ (velocity H (chart n (b.basis i))) (outcome (b.vectors j))

theorem Probes.rate_eq (b : Probes n) (h : H.IsHermitian) (k : K.IsHermitian)
    (eq : ∀ i j, b.rate H i j = b.rate K i j) :
    ∀ X ∈ densities (Fin n), velocity H X = velocity K X := by
  have e : (velocity H).comp (chart n) = (velocity K).comp (chart n) := by
    apply b.basis.ext
    intro i
    let A := chart n (b.basis i)
    have ha : A.IsHermitian := (chart_on (b.basis_mem i)).1.1.isHermitian
    exact b.separate_hermitian (velocity_hermitian h ha) (velocity_hermitian k ha) (eq i)
  intro X hx
  obtain ⟨x,_,rfl⟩ := chart_full hx
  exact DFunLike.congr_fun e x

def Probes.Fits (b : Probes n) (f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)) (H : M) : Prop :=
  H.IsHermitian ∧ H.trace = 0 ∧ ∀ i j,
    HasDerivAt (fun s => f s (ray (b.vectors i)) (outcome (b.vectors j))) (b.rate H i j) 0

theorem Generates.fits (h : Generates f H) (ht : H.trace = 0) (b : Probes n) : b.Fits f H := by
  refine ⟨h.hermitian,ht,fun i j => ?_⟩
  have d := h.derivative (ray_extreme (b.vectors i)).1 (outcome (b.vectors j)) 0
  rw [h.motion.zero _ (ray_extreme _).1] at d
  unfold Probes.rate
  rw [b.at_point,chart,LinearMap.comp_apply,view_point]
  exact d

theorem Probes.fits_unique (b : Probes n) (hn : 1 ≤ n)
    (h : b.Fits f H) (k : b.Fits f K) : H = K :=
  traceless_unique hn h.1 k.1 h.2.1 k.2.1
    (b.rate_eq h.1 k.1 (fun i j => (h.2.2 i j).unique (k.2.2 i j)))

/-- Fitting only the n⁴ initial slopes is equivalent to representing the entire flow. -/
theorem Probes.fit_iff (b : Probes n) (hn : 1 ≤ n) (h : Motion f) (m : b.Measured f) :
    b.Fits f H ↔ Generates f H ∧ H.trace = 0 := by
  constructor
  · intro fit
    obtain ⟨K,⟨k,tk⟩,_⟩ := (canonical_generator hn b f).mp ⟨h,m⟩
    rw [b.fits_unique hn fit (k.fits tk b)]
    exact ⟨k,tk⟩
  · exact fun ⟨a,t⟩ => a.fits t b

theorem Probes.from_slopes (b : Probes n) (hn : 1 ≤ n)
    (hf : Motion f) (mf : b.Measured f) (hg : Motion g) (mg : b.Measured g)
    (d : ∀ i j,
      deriv (fun s => f s (ray (b.vectors i)) (outcome (b.vectors j))) 0 =
      deriv (fun s => g s (ray (b.vectors i)) (outcome (b.vectors j))) 0) :
    ∀ t p, Law p → f t p = g t p := by
  obtain ⟨H,⟨h,th⟩,_⟩ := (canonical_generator hn b f).mp ⟨hf,mf⟩
  obtain ⟨K,⟨k,tk⟩,_⟩ := (canonical_generator hn b g).mp ⟨hg,mg⟩
  have same (i j) : b.rate H i j = b.rate K i j :=
    ((h.fits th b).2.2 i j).deriv.symm.trans ((d i j).trans ((k.fits tk b).2.2 i j).deriv)
  have e := traceless_unique hn h.hermitian k.hermitian th tk
    (b.rate_eq h.hermitian k.hermitian same)
  intro t p hp
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  rw [h.acts _ _ hx,k.acts _ _ hx,e]

end
end Theory.FrameTheory
