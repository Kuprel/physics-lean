import math.EuclideanWordVariation

/-!
# Compactness of the scalar reconstruction tests under arbitrary cutoffs
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open WightmanDomain Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*}

theorem form_cont (p q : Packet X) : Continuous (fun s : Table X => form s p q) := by
  induction p using WightmanDomain.induction with
  | zero => simp; exact continuous_const
  | add p r hp hr =>
    simp only [map_add,LinearMap.add_apply]
    exact hp.add hr
  | smul c p hp =>
    simp only [map_smulₛₗ,LinearMap.smul_apply]
    simp only [smul_eq_mul]
    exact continuous_const.mul hp
  | word w =>
    induction q using WightmanDomain.induction with
    | zero => simp; exact continuous_const
    | add p r hp hr =>
      simp only [map_add]
      exact hp.add hr
    | smul c p hp =>
      simp only [map_smul]
      simp only [smul_eq_mul]
      exact continuous_const.mul hp
    | word v =>
      simp only [ket,WightmanDomain.entry]
      exact continuous_const.mul (continuous_const.mul (continuous_apply _))

theorem size_cont (p : Packet X) : Continuous (fun s : Table X => size s p) :=
  (Complex.continuous_re.comp (form_cont p p)).sqrt

theorem entry_cont (a : Symbol X) (p q : Packet X) :
    Continuous (fun s : Table X => entry s a p q) := form_cont p (prepend a q)

theorem closed_variation (i j : X) (c : ℝ) :
    IsClosed {s : Table X | Variation s i j c} := by
  unfold Variation
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_le ((entry_cont _ p q).sub (entry_cont _ p q)).norm
      (continuous_const.mul ((size_cont _).mul (size_cont _)))

theorem closed_admissible : IsClosed {s : Table X | Admissible s} := by
  apply isClosed_iff_frequently.mpr
  intro s hs
  have pass {P : Table X → Prop} (closed : IsClosed {t | P t})
      (good : ∀ t, Admissible t → P t) : P s :=
    closed.mem_of_frequently_of_tendsto (hs.mono good) tendsto_id
  refine ⟨pass (isClosed_eq (continuous_apply _) continuous_const) (fun _ h => h.unit),
    fun w => pass (isClosed_eq (continuous_apply _) (continuous_apply _)) (fun _ h => h.vacuum w),
    fun p => ?_,fun a p => ?_,fun a p q => ?_⟩
  · exact ⟨pass (isClosed_le continuous_const (Complex.continuous_re.comp (form_cont p p)))
      (fun _ h => (h.positive p).1),
      pass (isClosed_eq (Complex.continuous_im.comp (form_cont p p)) continuous_const)
        (fun _ h => (h.positive p).2)⟩
  · exact pass (isClosed_le continuous_const (Complex.continuous_re.comp (entry_cont a p p)))
      (fun _ h => h.nonneg a p)
  · exact pass (isClosed_le (entry_cont a p q).norm ((size_cont _).mul (size_cont _)))
      (fun _ h => h.bound a p q)

namespace Sample
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Sample X E)

theorem letter_bound (a : Symbol X) (v : E) : ‖M.letter a v‖ ≤ ‖v‖ := by
  have t (x : E) : ‖M.T x‖ ≤ ‖x‖ :=
    (M.T.le_of_opNorm_le_of_le M.bound (le_refl _)).trans (one_mul _).le
  cases a with
  | none => exact t v
  | some i =>
    exact (t (M.A i (M.T v))).trans
      (((M.A i).le_of_opNorm_le_of_le (M.contraction i) (t v)).trans (one_mul _).le)

theorem state_bound (w : List (Symbol X)) : ‖M.state w‖ ≤ 1 := by
  induction w with
  | nil => exact M.normalized.le
  | cons i w h => exact (M.letter_bound i (M.state w)).trans h

theorem table_bound (w : List (Symbol X)) : ‖M.table w‖ ≤ 1 :=
  (norm_inner_le_norm M.Ω (M.state w)).trans (by rw [M.normalized,one_mul]; exact M.state_bound w)

end Sample

theorem compact_admissible : IsCompact {s : Table X | Admissible s} := by
  have k : IsCompact {s : Table X | ∀ w, s w ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine k.of_isClosed_subset closed_admissible fun s hs w => ?_
  change Admissible s at hs
  rw [Metric.mem_closedBall,dist_zero_right,← hs.reproduce]
  exact hs.sample.table_bound w

variable {I : Type*} {l : Filter I} [l.NeBot] {f : I → Table X} {s : Table X}

theorem limit (h : ∀ᶠ i in l, Admissible (f i)) (e : Tendsto f l (𝓝 s)) :
    Admissible s := closed_admissible.mem_of_tendsto e h

/-- The same refinement works simultaneously for all probes and all word
lengths, including uncountable alphabets. This does not give uniqueness. -/
theorem cluster (h : ∀ᶠ i in l, Admissible (f i)) :
    ∃ s : Table X, Admissible s ∧ Tendsto f (Ultrafilter.of l) (𝓝 s) := by
  apply compact_admissible.ultrafilter_le_nhds (Ultrafilter.map f (Ultrafilter.of l))
  rw [Ultrafilter.coe_map,le_principal_iff]
  exact (Ultrafilter.of_le l) h

end
end Theory.EuclideanWord
