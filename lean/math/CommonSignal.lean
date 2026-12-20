import math.CommonTest
import math.PatchRank

/-!
# One compact source can distinguish every finite rank

The result is existential. For each open spacetime region one real
test shape works at a dense set of real amplitudes. No uniform
resolution in rank or lower bound on signal separation is claimed.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource MeasureTheory Set Filter Topology
open scoped ContDiff

abbrev Spacetime := ℝ × Place

def profile (n : ℕ) (q : Spacetime) := mean (matrixBulk (n+1)) (empty (n+1)) q.2

theorem profile_cont (n : ℕ) : Continuous (profile n) :=
  (mean_cont _ (matrixBulk_cont _)).comp continuous_snd

theorem profile_germ {n m : ℕ} {q : Spacetime} (h : profile n =ᶠ[𝓝 q] profile m) : n = m := by
  have c : Continuous (fun p : Place => (q.1,p)) := continuous_const.prodMk continuous_id
  apply Nat.succ.inj
  apply local_rank (p := q.2)
  exact (c.tendsto q.2).eventually h

def signal (n : ℕ) (J : Current) (z : ℂ) := matrixResponse (n+1) (scale J z)

theorem signal_formula (n : ℕ) (J : Current) :
    signal n J = fun z => functional (matrixFlow (n+1)) (matrixBulk (n+1))
      (empty (n+1)) (scale J z) := funext fun _ => matrix_functional _ _

theorem signal_analytic (n : ℕ) (J : Current) : AnalyticOnNhd ℂ (signal n J) univ := by
  obtain ⟨_,_,h⟩ := covered J
  rw [signal_formula]
  exact AnalyticSelection.all_of_series (expansion _ _ (matrixBulk_cont _) h)

theorem signal_ne {g : Spacetime → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {n m : ℕ} (h : (∫ q, g q • profile n q) ≠ ∫ q, g q • profile m q) :
    signal n (realTest hg hk) ≠ signal m (realTest hg hk) := by
  intro e
  rw [signal_formula, signal_formula] at e
  obtain ⟨R,hr,off⟩ := covered (realTest hg hk)
  have q := congrFun (read_coefficients (matrixFlow (n+1)) (matrixFlow (m+1))
    (empty _) (empty _) (matrixBulk_cont _) (matrixBulk_cont _) off
      (Eventually.of_forall fun z => congrFun e z)) 1
  rw [first _ _ (matrixBulk_cont _) (fixed_empty _) hr off,
    first _ _ (matrixBulk_cont _) (fixed_empty _) hr off, ← real_smearing hg hk
      (mean_cont _ (matrixBulk_cont _)), ← real_smearing hg hk (mean_cont _ (matrixBulk_cont _))] at q
  exact h (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) q)

abbrev Ranks := {p : ℕ × ℕ // p.1 ≠ p.2}

theorem common_signal {S : Set Spacetime} (hs : IsOpen S) (hne : S.Nonempty) :
    ∃ (g : Spacetime → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S ∧
      ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ n m : ℕ,
        matrixResponse (n+1) (scale (realTest hg hk) t) =
          particleResponse (m+1) (scale (realTest hg hk) t) ↔ n = m := by
  obtain ⟨p,hp⟩ := hne
  let : Nonempty Ranks := ⟨⟨(0,1),by decide⟩⟩
  obtain ⟨g,hg,hk,hsub,h⟩ := SmoothMixture.common_test
    (fun i : Ranks => profile_cont i.val.1) (fun i : Ranks => profile_cont i.val.2)
    (fun i e => i.property (profile_germ e)) (hs.mem_nhds hp)
  let J := realTest hg hk
  refine ⟨g,hg,hk,hsub,fun a b hab => ?_⟩
  obtain ⟨t,ht,he⟩ := AnalyticSelection.common
    (fun i : Ranks => signal_analytic i.val.1 J) (fun i : Ranks => signal_analytic i.val.2 J)
    (fun i => signal_ne hg hk (h i)) hab
  refine ⟨t,ht,fun n m => ?_⟩
  rw [← bulk_response]
  exact ⟨fun eq => of_not_not fun hn => he ⟨(n,m),hn⟩ eq, by rintro rfl; rfl⟩

end
end Theory.Droplet
