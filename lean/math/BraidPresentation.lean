import math.PlanarMotions
import math.GeometricBraids

/-!
# The Artin presentation of the planar configuration group

The positive geometric motions define a homomorphism from the Artin
presentation. Reading the order changes gives its inverse. The proof
uses subdivision in the open charts, so no general-position hypothesis
on a path or a homotopy is required.
-/

namespace Theory.BraidPresentation

open ParticleConfigurations PositiveBraids PlanarCharts PlanarMotions
open ExchangePhases GeometricBraids
open Path.Homotopic.Quotient (mk refl)
noncomputable section

variable {n : ℕ} {a b c v : Rank n} {x y z : Config n}

abbrev Loops (n : ℕ) :=
  FundamentalGroup (Unordered (n+1) Plane) (forget (row (1 : Rank n)))

theorem same_row (a : Rank n) : forget (row a) = forget (row 1) :=
  covering.map_smul (e := row (1 : Rank n)) a⁻¹

/-- Forget labels at the ends of a path between two horizontal rows. -/
def loop (p : Paths (row a) (row b)) : Loops n :=
  .fromPath ((p.map ⟨forget, covering.continuous⟩).cast (same_row a).symm (same_row b).symm)

theorem loop_trans (p : Paths (row a) (row b)) (q : Paths (row b) (row c)) :
    loop (p.trans q) = loop q * loop p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      rw [FundamentalGroup.mul_def]
      refine congrArg FundamentalGroup.fromPath ?_
      simp only [loop, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast, Path.map_trans]
      apply congrArg mk
      ext t
      simp only [Path.cast_coe, Path.trans_apply]

theorem loop_refl (a : Rank n) : loop (refl (row a)) = 1 := by
  have e := loop_trans (refl (row a)) (refl (row a))
  rw [Path.Homotopic.Quotient.trans_refl] at e
  exact (mul_left_cancel (e.symm.trans (mul_one _).symm))

def move (a b : Rank n) : Loops n := loop (mk (positive a b))

theorem move_relabel (a b s : Rank n) : move (a * s⁻¹) (b * s⁻¹) = move a b := by
  let p : Path (row (a * s⁻¹)) (row (b * s⁻¹)) :=
    (positive a b).map (continuous_const_smul s)
  have hp : Inside (b * s⁻¹) p :=
    fun t => zone_smul s (x := positive a b t) (positive_in a b t)
  unfold move
  rw [(positive_in _ _).unique hp]
  simp only [loop, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg (fun p => FundamentalGroup.fromPath (mk p)) ?_
  apply Path.ext
  funext t
  exact covering.map_smul s

theorem move_ratio (a b : Rank n) : move a b = move 1 (b * a⁻¹) := by
  simpa using (move_relabel a b a).symm

theorem move_split (h : Between a b c) : move a c = move b c * move a b := by
  obtain ⟨p,hb,hc⟩ := bridge h
  unfold move
  rw [(positive_in a b).unique hb, ← loop_trans, ← Path.Homotopic.Quotient.mk_trans,
    (positive_in a c).unique (hc.join (positive_in b c))]

theorem realize_motions :
    ∃ φ : Braid (n+1) →* Loops n, ∀ p : Rank n, φ (simple p) = move 1 p := by
  apply realize (f := move 1)
  · have e : move (1 : Rank n) 1 = move 1 1 * move 1 1 :=
      move_split (fun _ _ h _ => h)
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  · intro p i hi
    rw [move_split (between_step hi), move_ratio (step i) p, inv_step]

def draw (n : ℕ) : Braid (n+1) →* Loops n := (realize_motions (n := n)).choose

theorem draw_simple (p : Rank n) : draw n (simple p) = move 1 p :=
  (realize_motions (n := n)).choose_spec p

theorem draw_crossing (i : Fin n) : draw n (crossing i) = move 1 (step i) := by
  rw [← simple_crossing, draw_simple]

/-- Close an arbitrary labelled path using the straight paths from
the rows prescribed by its two endpoint orders. -/
def closedPath (p : Paths x y) : Loops n :=
  loop (((mk (approach x)).trans p).trans (mk (approach y)).symm)

theorem closed_trans (p : Paths x y) (q : Paths y z) :
    closedPath (p.trans q) = closedPath q * closedPath p := by
  unfold closedPath
  rw [← loop_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (mk (approach y)).symm (mk (approach y)), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem closed_piece (p : Path x y) (h : Inside v p) :
    closedPath (mk p) = (move (order y) v)⁻¹ * move (order x) v := by
  have hx : x.val ∈ zone v := by simpa using h 0
  have hy : y.val ∈ zone v := by simpa using h 1
  apply (eq_inv_mul_iff_mul_eq).mpr
  unfold closedPath move
  rw [← loop_trans, ← Path.Homotopic.Quotient.mk_symm]
  simp only [← Path.Homotopic.Quotient.mk_trans]
  exact congrArg loop ((((approach_in hx).join h).join (approach_in hy).rev).join
    (positive_in (order y) v) |>.unique (positive_in (order x) v))

theorem draw_weight (p : Paths x y) : draw n ((rule n).weight p) = closedPath p := by
  refine (rule n).induction_path (fun {_ _} q => draw n ((rule n).weight q) = closedPath q)
    ?_ ?_ p
  · intro x y p i hp
    rw [weight_piece _ (v := i) hp, map_mul, map_inv, draw_simple, draw_simple,
      closed_piece _ (v := i) hp, move_ratio (order x) i, move_ratio (order y) i]
  · intro x y z p q hp hq
    rw [(rule n).weight_trans, map_mul, hp, hq, closed_trans]

private theorem row_caps (p : Paths (row a) (row b)) (i j : Rank n)
    (u : Path (row i) (row a)) (w : Path (row j) (row b))
    (hi : i = a) (hj : j = b) (hu : Inside a u) (hw : Inside b w) :
    loop (((mk u).trans p).trans (mk w).symm) = loop p := by
  subst i j
  have eu : mk u = refl (row a) := hu.unique (q := Path.refl _) (fun _ => row_mem _ _)
  have ew : mk w = refl (row b) := hw.unique (q := Path.refl _) (fun _ => row_mem _ _)
  rw [eu, ew, Path.Homotopic.Quotient.refl_trans]
  change loop (p.trans (refl _)) = _
  rw [Path.Homotopic.Quotient.trans_refl]

theorem draw_row (p : Paths (row a) (row b)) :
    draw n ((rule n).weight p) = loop p := by
  rw [draw_weight]
  exact row_caps p _ _ (approach _) (approach _) (order_row a) (order_row b)
    (approach_in (row_mem a a)) (approach_in (row_mem b b))

theorem draw_surjective (n : ℕ) : Function.Surjective (draw n) := by
  intro γ
  obtain ⟨m,rfl⟩ := project_surjective γ
  exact ⟨(rule n).weight m.paths, draw_row (a := 1) (b := m.perm⁻¹) m.paths⟩

private theorem weight_cast {X : Type*} [TopologicalSpace X] {J G : Type*} [Group G]
    (r : CrossingTransport.Rule X J G) {x y x' y' : X}
    (p : Paths x y) (h : x' = x) (k : y' = y) :
    r.weight (p.cast h k) = r.weight p := by
  subst x' y'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Read the Artin word of a motion. The result is independent of the
representative of the homotopy class. -/
def readMotion (x : Config n) : Motion x →* Braid (n+1) :=
  MonoidHom.mk' (fun m => (rule n).weight m.paths) (by
    intro a b
    rw [mul_eq_stack]
    unfold stack
    rw [weight_cast, (rule n).weight_trans, weight_smul])

def read (n : ℕ) : Loops n →* Braid (n+1) :=
  (readMotion (row 1)).comp (planar_braids (row 1)).toMonoidHom

theorem read_project (m : Motion (row (1 : Rank n))) :
    read n (project m) = (rule n).weight m.paths := by
  change readMotion (row 1) ((planar_braids (row 1)) ((planar_braids (row 1)).symm m)) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem read_move (a : Rank n) : read n (move 1 a) = simple a := by
  let m : Motion (row (1 : Rank n)) := ⟨a⁻¹, mk (positive 1 a)⟩
  change read n (project m) = _
  rw [read_project]
  change (rule n).weight (mk (positive 1 a)) = _
  rw [weight_piece _ (positive_in 1 a)]
  simp

theorem read_draw (n : ℕ) : (read n).comp (draw n) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  change read n (draw n (crossing i)) = crossing i
  rw [draw_crossing, read_move, simple_crossing]

/-- The Artin presentation, with generators realized by positive
elementary exchanges of the points of the horizontal row. -/
def artin (n : ℕ) : Loops n ≃* Braid (n+1) :=
  (MulEquiv.ofBijective (draw n)
    ⟨Function.LeftInverse.injective (g := read n) (fun b => DFunLike.congr_fun (read_draw n) b),
      draw_surjective n⟩).symm

theorem artin_positive (i : Fin n) : artin n (move 1 (step i)) = crossing i := by
  rw [← draw_crossing]
  exact (artin n).apply_symm_apply _

end
end Theory.BraidPresentation
