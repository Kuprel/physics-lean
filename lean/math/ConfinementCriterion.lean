import math.CutFlux
import math.EuclideanSignal
import math.UnsolvedTargets

/-!
# A sufficient condition for the two parts of U20

The flux law below is a condition on separating observations of
asymptotic particles. It would have to be derived from the gauge theory.
Quadratically growing cuts permit a constant flux at finite energy, as
`CutFlux.quadratic` demonstrates. The two overlap bounds likewise have
to be checked for the actual pion and nucleon operators.
-/

namespace UnsolvedTargets
noncomputable section
open Theory EuclideanSignal LaplacePressure Filter Topology Set

theorem qcd_of_flux_and_windows {G X Y V : Type} [NormedAddCommGroup V]
    {act : G → X → X} {pion nucleon : ℝ → ℂ} {lo hi : ℕ → ℚ}
    (read : X → Y → V) (sep : Function.Injective read)
    (law : ∀ g x y, ∃ k : ℕ → ℕ, ∃ A : (n : ℕ) → Fin (k n) → V,
      (¬ Summable (fun n => 1 / (k n : ℝ))) ∧
      Tendsto (CutFlux.flux A) atTop (𝓝 (read (act g x) y - read x y)) ∧
      Summable (CutFlux.energy A))
    {ι κ : Type*} {w E : ι → ℝ} {v F : κ → ℝ} {p q : ℝ → ℝ} {a b c d : ℕ → ℝ}
    (A : Data w E p) (B : Data v F q)
    (h : Compares pion p) (k : Compares nucleon q)
    (pa : ∀ n, 0 < a n) (pc : ∀ n, 0 < c n)
    (f : ∀ n i, 0 < w i → a n ≤ E i) (u : ∀ n, ∃ i, 0 < w i ∧ E i ≤ b n)
    (g : ∀ n j, 0 < v j → c n ≤ F j) (z : ∀ n, ∃ j, 0 < v j ∧ F j ≤ d n)
    (l : ∀ n, (lo n:ℝ) ≤ c n / b n) (r : ∀ n, d n / a n ≤ (hi n:ℝ))
    (e : ∀ n, hi n - lo n ≤ (1/2 : ℚ)^n) :
    qcd act pion nucleon lo hi := by
  obtain ⟨m,n,mp,np,hm,hn,-⟩ := ratio A B h k (pa 0) (pc 0) (f 0) (u 0) (g 0) (z 0)
  refine ⟨CutFlux.fixed act read sep law,m,n,mp,np,hm,hn,fun j => ?_⟩
  obtain ⟨m',n',-,-,hm',hn',ml,mr⟩ := ratio A B h k (pa j) (pc j) (f j) (u j) (g j) (z j)
  rw [tendsto_nhds_unique hm.2 hm'.2, tendsto_nhds_unique hn.2 hn'.2]
  exact ⟨(l j).trans ml,mr.trans (r j),e j⟩

end
end UnsolvedTargets
