import math.RuelleShell
import math.RuelleTotal

/-!
# The incoming and outgoing Haag–Ruelle isometries

Use a single family of local interpolating packets. To check estimates
on the incoming ray, reflect the coordinates labelling the localization
regions. The operators and the physical Hilbert space are unchanged.
-/
namespace Theory.Ruelle
open Filter Set DiagonalEnergy
open scoped Topology InnerProductSpace
noncomputable section

variable {I H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Net.reflect (N : Net H) : Net H where
  alg s := N.alg ((fun x => -x) '' s)
  star_mem := N.star_mem
  locality h := N.locality (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simp only [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, abs_sub_comm y.1, dist_neg_neg]
    exact h x hx y hy)

namespace Packets
variable (P : Packets I H)

structure Backward : Prop where
  growth : ∀ i, Tame (fun t => P.create i (-t))
  bound : ∀ i, Tame (fun t => P.speed i (-t))
  near : ∀ i, Localized P.net.reflect (P.vel i) (fun t => P.create i (-t))
  nearSpeed : ∀ i, Localized P.net.reflect (P.vel i) (fun t => -P.speed i (-t))

def reverse (R : P.Backward) : Packets I H where
  net := P.net.reflect
  vel := P.vel
  create i t := P.create i (-t)
  speed i t := -P.speed i (-t)
  smooth i t := by simpa [Function.comp_def] using (P.smooth i (-t)).scomp t (hasDerivAt_id' t).neg
  cont i := ((P.cont i).comp continuous_neg).neg
  growth := R.growth
  bound i := (R.bound i).neg
  near := R.near
  nearSpeed := R.nearSpeed
  cut i j k h := by
    obtain ⟨a,b,ha,hb,e⟩ := P.cut i j k h
    exact ⟨a,b,ha,hb,fun t => e (-t)⟩

theorem reverse_state (R : P.Backward) (Ω : H) (l : List I) (t : ℝ) :
    (P.reverse R).state Ω l t = P.state Ω l (-t) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [state, ih, state]; rfl

variable {Ω : H} {v : I → Space M}

theorem reverse_law (R : P.Backward) (h : P.VacuumLaw Ω v) :
    (P.reverse R).VacuumLaw Ω v where
  unit := h.unit
  fixed i t := (h.fixed i (-t)).trans (h.fixed i (-0)).symm
  kills i t := h.kills i (-t)
  pair i j t := h.pair i j (-t)

def WaveMap (Ω : H) (v : I → Space M) (F : Filter ℝ) (T : Bose M →ₗᵢ[ℂ] H) :=
  ∀ l : List I, l.Pairwise P.disjoint → Tendsto (P.state Ω l) F (𝓝 (T (bose v l)))

theorem extend (B : Bands P.vel v) (h : P.VacuumLaw Ω v) :
    ∃ T : Bose M →ₗᵢ[ℂ] H, P.WaveMap Ω v atTop T := by
  obtain ⟨T,he⟩ := CyclicIsometry.extension (fun l : Families P.vel => bose v l.val)
    (fun l => P.limit Ω l.val) B.bose_total
    (fun i j => (bose_gram v i.val j.val).trans (P.gram Ω v h i.property j.property).symm)
  refine ⟨T, fun l hl => ?_⟩
  rw [he ⟨l,hl⟩]
  exact P.scattering_limit Ω h.fixed hl

end Packets

/-- The wave maps are determined on a total set. Surjectivity of their
ranges would be the additional assertion of asymptotic completeness. -/
theorem haag_ruelle {P : Packets I H} {W : World H} {m d : ℝ} {v : I → Space M}
    (S : Isolated W m d) (R : Probes P.net W) (C : Coupling W P m d v)
    (B : Bands P.vel v) (L : P.Backward) :
    ∃ incoming outgoing : Bose M →ₗᵢ[ℂ] H, P.WaveMap W.Ω v atBot incoming ∧
      P.WaveMap W.Ω v atTop outgoing := by
  have h := C.vacuum_law S R
  obtain ⟨outgoing,ho⟩ := P.extend B h
  obtain ⟨incoming,hi⟩ := (P.reverse L).extend B (P.reverse_law L h)
  refine ⟨incoming,outgoing,?_,ho⟩
  intro l hl
  apply ((hi l hl).comp (tendsto_neg_atBot_atTop (G := ℝ))).congr'
  exact Eventually.of_forall fun t => by simp [P.reverse_state]

end
end Theory.Ruelle
