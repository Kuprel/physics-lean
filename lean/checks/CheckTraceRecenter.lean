import checks.CheckTraceTranslations

/-!
# Recentering a tested analytic ray

Adding a common constant to the ordered heights, and a common real
translation to all arguments, does not affect the tested continuation.
The proof compares the full translated boundary at every real time.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open SchwartzMoves TemperedRay

variable {n : ℕ} (A : Phases T) (x : T.Character) (v : Fin n → C.Token)
  (y : Fin n → ℝ) (a : ℝ) (b : Spacetime)

theorem moved_boundary (f : Fin n → YangMills.TestFunction) (q : JointTest n)
    (e : ∀ p, q p = tensorTest f p) (t : ℝ) :
    (A.source x).surface n (fields T v)
      (SchwartzMoves.move (t • velocities (fun i => y i + a)) (SchwartzMoves.move (offset n b) q)) =
    (A.source x).surface n (fields T v) (SchwartzMoves.move (t • velocities y) q) := by
  rw [on_product A x v _ _ (product_move _ _ _ (tensor_move _ _ e b) t),
      on_product A x v _ _ (product_move _ _ _ e t),displaced,common_move]

theorem ray_recenter (u : StrictMono y) (f : Fin n → YangMills.TestFunction)
    {r : ℝ} (p : 0 < r) :
    (∫ z, ray A x v (fun i => y i + a) r (z + offset n b) * tensorTest f z) =
      ∫ z, ray A x v y r z * tensorTest f z := by
  obtain ⟨q,e,_⟩ := (A.source x).tensor n (fields T v) f
  have w := ray_law A x v (fun i => y i + a) (fun _ _ h => add_lt_add_left (u h) a)
  have d := ray_law A x v y u
  have k := HalfPlaneIdentity.unique
    ((w.tested (SchwartzMoves.move (offset n b) q)).sub (d.tested q)) fun z hz => by
      have l := (w.boundary (SchwartzMoves.move (offset n b) q) z hz).sub (d.boundary q z hz)
      rw [moved_boundary A x v y a b f q e,sub_self] at l
      exact l
  have m := sub_eq_zero.mp (k (show (⟨0,r⟩ : ℂ) ∈ HalfPlaneIdentity.above from p))
  simp only [TemperedRay.pair,zero_smul,add_zero,e] at m
  rw [← integral_add_right_eq_self _ (offset n b)] at m
  refine Eq.trans (integral_congr_ae ?_) m
  filter_upwards with z
  change _ = _ * q (z + offset n b - offset n b)
  rw [add_sub_cancel_right,e]

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.moved_boundary
#print axioms WilsonPublicCheck.Sparse.ray_recenter
