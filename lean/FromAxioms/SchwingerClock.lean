import FromAxioms.SchwingerSpace

/-!
# Real time on the ordered-test reconstruction

The analytic continuations on the generated space and on the transfer
space coincide. The isometry into the transfer space intertwines the
unitary groups at every real time.
-/
namespace FromAxioms.SchwingerClock
open Filter Topology
open SmearFourth (Weak)
open SchwingerVectors (K A heat)
open SchwingerShift (source)
open SchwingerSpace (space H Ω flow insertTest)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

/-- Continuity up to real time and agreement at every positive imaginary
depth determine the boundary values. -/
theorem boundary_eq {f g : ℂ → ℂ} (a : DifferentiableOn ℂ f HeatBoundary.lower)
    (b : DifferentiableOn ℂ g HeatBoundary.lower) (c : Continuous f) (d : Continuous g)
    (h : ∀ s : ℝ, 0 < s → f (-(s:ℂ)*Complex.I) = g (-(s:ℂ)*Complex.I)) (r : ℝ) :
    f r = g r := by
  have e := PacketUniqueness.identity a b h
  have p : Tendsto (fun s : ℝ => (r:ℂ)-s*Complex.I) (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have u : Continuous (fun s : ℝ => (r:ℂ)-s*Complex.I) := by fun_prop
    simpa using (u.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique (((c.tendsto r).comp p).congr' ?_) ((d.tendsto r).comp p)
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply e
  change ((r:ℂ)-s*Complex.I).im < 0
  simpa using (show 0 < s from hs)

section Evolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def evolve (F : HeatGenerator.Flow E) := StoneConverse.evolutionOf (HeatGenerator.self_adjoint F)

theorem generates (F : HeatGenerator.Flow E) : Stone.generator (evolve F) = HeatGenerator.H F :=
  StoneConverse.generates (HeatGenerator.self_adjoint F)
end Evolution

def time := evolve (flow ht hs)

theorem generator : Stone.generator (time ht hs) = H ht hs := generates (flow ht hs)

def W := HeatBoundary.value (flow ht hs) (time ht hs)

theorem analytic (x y : space ht hs) : DifferentiableOn ℂ (W ht hs x y) HeatBoundary.lower :=
  HeatBoundary.holomorphic _ _ (generator ht hs) (SchwingerSpace.contraction ht hs) x y

theorem bounded (x y : space ht hs) {z : ℂ} (a : z ∈ HeatBoundary.lower) :
    ‖W ht hs x y z‖ ≤ ‖x‖ * ‖y‖ :=
  HeatBoundary.estimate _ _ (SchwingerSpace.contraction ht hs) x y a

theorem coefficients (x y : space ht hs) (r : ℝ) :
    ⟪x,(time ht hs).U r y⟫_ℂ =
      ⟪x.val,(ScalarHamiltonian.realTime (A ht)).U r y.val⟫_ℂ := by
  have axis (s : ℝ) (p : 0 < s) :
      W ht hs x y (-(s:ℂ)*Complex.I) =
      ScalarBoundary.W (A ht) x.val y.val (-(s:ℂ)*Complex.I) := by
    exact (HeatBoundary.imaginary (flow ht hs) (time ht hs) x y s).trans
      ((congrArg (inner ℂ x.val) (SchwingerSpace.intertwines ht hs y p.le)).trans
        (HeatBoundary.imaginary (heat ht) (ScalarHamiltonian.realTime (A ht)) x.val y.val s).symm)
  have h := boundary_eq (analytic ht hs x y) (ScalarBoundary.analytic (A ht) x.val y.val)
    (HeatBoundary.continuous _ _ _ _) (HeatBoundary.continuous _ _ _ _) axis r
  exact (HeatBoundary.time (flow ht hs) (time ht hs) x y r).symm.trans
    (h.trans (HeatBoundary.time (heat ht) (ScalarHamiltonian.realTime (A ht)) x.val y.val r))

theorem time_val (r : ℝ) (x : space ht hs) :
    ((time ht hs).U r x).val = (ScalarHamiltonian.realTime (A ht)).U r x.val := by
  have n : ‖((time ht hs).U r x).val‖ = ‖(ScalarHamiltonian.realTime (A ht)).U r x.val‖ := by
    change ‖(time ht hs).U r x‖ = _
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    rfl
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) n.le
  exact (congrArg Complex.re (coefficients ht hs ((time ht hs).U r x) x r).symm).trans
    ((inner_self_eq_norm_sq (𝕜 := ℂ) ((time ht hs).U r x)).trans
      (congrArg (fun t : ℝ => t^2) n))

theorem fixed (r : ℝ) : (time ht hs).U r (Ω ht hs) = Ω ht hs := by
  apply Subtype.ext
  rw [time_val,SchwingerSpace.identify,ScalarHamiltonian.stationary]

theorem continuation {k l : ℕ} (P : source k) (Q : source l) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f HeatBoundary.lower ∧ Continuous f ∧
      (∀ z ∈ HeatBoundary.lower, ‖f z‖ ≤ ‖insertTest ht hs k P‖ * ‖insertTest ht hs l Q‖) ∧
      (∀ s : ℝ, 0 ≤ s → f (-(s:ℂ)*Complex.I) =
        (SchwingerFunctions.value t (SchwingerBlocks.pair P.val Q.val PlaneReflection.θ (s,0)) : ℂ)) ∧
      ∀ r : ℝ, f r = ⟪insertTest ht hs k P,(time ht hs).U r (insertTest ht hs l Q)⟫_ℂ := by
  refine ⟨W ht hs _ _,analytic ht hs _ _,HeatBoundary.continuous _ _ _ _,
    fun _ h => bounded ht hs _ _ h,fun s p => ?_,HeatBoundary.time _ _ _ _⟩
  rw [W,HeatBoundary.imaginary]
  exact SchwingerSpace.matrix ht hs P Q p

end
end FromAxioms.SchwingerClock
