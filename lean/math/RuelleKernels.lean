import math.RuelleSmearing

/-!
# Scattering from spacetime kernels

The operator families and their derivatives are constructed by integration
of the local translates. Growth, propagation, differentiation and partitions
of unity are required only at the level of the scalar kernels.
-/
namespace Theory.Ruelle.Smearing
open MeasureTheory Filter Set DiagonalEnergy
open scoped Topology SchwartzMap
noncomputable section
attribute [local instance] event_haar

structure Smooth (f g : ℝ → Test) : Prop where
  derivative : ∀ t a, HasDerivAt (fun u => f u a) (g t a) t
  cont : ∀ a, Continuous fun t => g t a
  majorant : ∀ t, ∃ B : Event → ℝ, Integrable B ∧ ∃ U ∈ 𝓝 t, ∀ u ∈ U, ∀ a, ‖g u a‖ ≤ B a

variable {H M I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {W : World H} {A : Op H} {s : Set Velocity} {f g : ℝ → Test}

theorem differentiate (h : LocalTest N W A) (p : Smooth f g) (t : ℝ) :
    HasDerivAt (fun u => W.filterOp A (f u)) (W.filterOp A (g t)) t := by
  obtain ⟨B,hb,U,hu,bd⟩ := p.majorant t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => W.integrand A (f t)) (F' := fun t => W.integrand A (g t))
    hu (.of_forall fun u => (W.integrable A (f u) h.2).aestronglyMeasurable)
    (W.integrable A (f t) h.2) (W.integrable A (g t) h.2).aestronglyMeasurable
    (.of_forall fun a u k => (W.integrand_le A (g u) a).trans
      (mul_le_mul_of_nonneg_right (bd u k a) (norm_nonneg _)))
    (hb.mul_const ‖A‖) (.of_forall fun a u _ => (p.derivative u a).smul_const (W.shift a A))).2

theorem continuous_speed (h : LocalTest N W A) (p : Smooth f g) :
    Continuous (fun t => W.filterOp A (g t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨B,hb,U,hu,bd⟩ := p.majorant t
  exact continuousAt_of_dominated (F := fun t => W.integrand A (g t))
    (.of_forall fun u => (W.integrable A (g u) h.2).aestronglyMeasurable)
    (by
      filter_upwards [hu] with u k
      filter_upwards with a
      exact (W.integrand_le A (g u) a).trans (mul_le_mul_of_nonneg_right (bd u k a) (norm_nonneg _)))
    (hb.mul_const ‖A‖) (.of_forall fun a => (p.cont a).continuousAt.smul continuousAt_const)

theorem backward_speed (R : Regular N W) (h : LocalTest N W A) (p : Propagation s g) :
    Localized N.reflect s (fun t => -W.filterOp A (g (-t))) := by
  intro r hr
  obtain ⟨L,hl,e⟩ := localized R h p true r hr
  refine ⟨fun t => -L t,?_,?_⟩
  · intro t ht
    obtain ⟨V,hV,_⟩ := R.linear ((fun x => -x) '' tube s r t)
    have hL : L t ∈ (V : Set (Op H)) := by rw [hV]; exact hl t ht
    change -L t ∈ N.alg ((fun x => -x) '' tube s r t)
    rw [← hV]
    exact V.neg_mem hL
  exact e.neg.congr (.of_forall fun _ => by simp [orient,sub_eq_add_neg,add_comm])

theorem filter_add (h : LocalTest N W A) (a b : Test) :
    W.filterOp A (a+b) = W.filterOp A a + W.filterOp A b := by
  rw [World.filterOp,World.filterOp,World.filterOp,
    ← integral_add (W.integrable A a h.2) (W.integrable A b h.2)]
  exact integral_congr_ae (.of_forall fun x => add_smul (a x) (b x) _)


/-- One-particle data, compact transfer, the free compensating phase
and estimates on the two scalar kernels. A partition of unity splits a
kernel for a fixed local source. -/
structure Kernels (N : Net H) (W : World H) (m d : ℝ) (v : I → Space M) where
  vel : I → Set Velocity
  source : I → Op H
  local_source : ∀ i, LocalTest N W (source i)
  test : I → ℝ → Test
  speed : I → ℝ → Test
  differentiable : ∀ i, Smooth (test i) (speed i)
  propagate : ∀ i, Propagation (vel i) (test i)
  propagateSpeed : ∀ i, Propagation (vel i) (speed i)
  partition : ∀ i j k, Apart (vel j) (vel k) → ∃ a b, Apart (vel a) (vel j) ∧
    Apart (vel b) (vel k) ∧ source a = source i ∧ source b = source i ∧
    ∀ t, test i t = test a t + test b t
  cutoff : ∀ i, ∃ K : Set Event, IsCompact K ∧ K ⊆ window m d ∧
    ∀ p ∉ K, W.symbol (test i 0) p = 0
  phase : ∀ i t p, W.symbol (test i t) p = compensation m t p * W.symbol (test i 0) p
  J : Space M →ₗᵢ[ℂ] H
  mode : ∀ i, W.filterOp (source i) (test i 0) W.Ω = J (v i)

namespace Kernels
variable {m d : ℝ} {v : I → Space M} (K : Kernels N W m d v) (R : Regular N W)

def packets (K : Kernels N W m d v) (R : Regular N W) : Packets I H where
  net := N
  vel := K.vel
  create i t := W.filterOp (K.source i) (K.test i t)
  speed i t := W.filterOp (K.source i) (K.speed i t)
  smooth i := differentiate (K.local_source i) (K.differentiable i)
  cont i := continuous_speed (K.local_source i) (K.differentiable i)
  growth i := growth W _ (K.propagate i) false
  bound i := growth W _ (K.propagateSpeed i) false
  near i := localized R (K.local_source i) (K.propagate i) false
  nearSpeed i := localized R (K.local_source i) (K.propagateSpeed i) false
  cut i j k h := by
    obtain ⟨a,b,ha,hb,x,y,e⟩ := K.partition i j k h
    refine ⟨a,b,ha,hb,fun t => ?_⟩
    rw [e,x,y]
    exact filter_add (K.local_source i) _ _

theorem past : (K.packets R).Backward where
  growth i := growth W (K.source i) (K.propagate i) true
  bound i := growth W (K.source i) (K.propagateSpeed i) true
  near i := localized R (K.local_source i) (K.propagate i) true
  nearSpeed i := backward_speed R (K.local_source i) (K.propagateSpeed i)

def filters : Filters W (K.packets R) m d v where
  source := K.source
  test := K.test
  local_source := K.local_source
  create _ _ := rfl
  cutoff := K.cutoff
  phase := K.phase
  J := K.J
  mode := K.mode

/-- The actual product of spacetime integrals, acting on the vacuum. -/
def word : List I → ℝ → H
  | [], _ => W.Ω
  | i :: l, t => W.filterOp (K.source i) (K.test i t) (word l t)

theorem word_eq (l : List I) : K.word l = (K.packets R).state W.Ω l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext t
    rw [word,ih,Packets.state]
    rfl

def limitLaw (K : Kernels N W m d v) (F : Filter ℝ) (T : Bose M →ₗᵢ[ℂ] H) :=
  ∀ l : List I, l.Pairwise (fun i j => Apart (K.vel i) (K.vel j)) →
    Tendsto (K.word l) F (𝓝 (T (bose v l)))

theorem scattering (K : Kernels N W m d v) (S : Isolated W m d) (R : Regular N W)
    (B : Bands K.vel v) :
    ∃ incoming outgoing : Bose M →ₗᵢ[ℂ] H,
      K.limitLaw atBot incoming ∧ K.limitLaw atTop outgoing := by
  obtain ⟨incoming,outgoing,hi,ho⟩ := Ruelle.scattering S R (K.filters R) B (K.past R)
  refine ⟨incoming,outgoing,?_,?_⟩
  · intro l hl
    rw [K.word_eq R l]
    exact hi l hl
  intro l hl
  rw [K.word_eq R l]
  exact ho l hl

end Kernels
end
end Theory.Ruelle.Smearing
