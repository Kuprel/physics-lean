import FromAxioms.TimeCovariance
import FromAxioms.TimeLocality

/-!
# The physical Hilbert space and local field operators

The completion of the positive word form embeds isometrically into the
transfer Hilbert space. Its dense field domain is invariant under all
field insertions. Evaluation of the field on any vector of that domain
is a continuous linear map from the full Schwartz space.
-/
namespace FromAxioms.TimeRealization
open Filter Topology Function
open WightmanDomain
open ScalarHamiltonian (K vacuum realTime)
open BulkDistribution (Test)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

abbrev Space := GramCompletion.Model (TimeWords.moments A).core

variable (M : Space A)

theorem realizes :
    ∃ T : M.F →ₗᵢ[ℂ] K A, ∀ w, T (M.j w) = TimeWords.j A w := by
  refine CyclicIsometry.extension M.j (TimeWords.j A) (GramCompletion.total M) ?_
  intro u v
  rw [TimeWords.form,M.gram]
  rfl

def embed := (realizes A M).choose

theorem embed_j (u : Words Test) : embed A M (M.j u) = TimeWords.j A u :=
  (realizes A M).choose_spec u

theorem embed_word (w : List Test) :
    embed A M (M.j (ket w)) = TimeWords.word A w := by
  rw [embed_j,TimeWords.single]

theorem embed_vacuum : embed A M (Ω M).val = vacuum A :=
  (embed_word A M []).trans (TimeWords.empty A)

theorem embed_time (D : Motion M PlanePoincare) (s : ℝ) (x : M.F) :
    embed A M (D.U (PlanePoincare.clock 0 s) x) = (realTime A).U s (embed A M x) := by
  refine M.dense.induction_on x
    (isClosed_eq ((embed A M).continuous.comp (D.U _).continuous)
      (((realTime A).U s).continuous.comp (embed A M).continuous)) ?_
  intro u
  induction u using WightmanDomain.induction with
  | zero => simp
  | add x y h k => simp only [map_add,h,k]
  | smul a x h => simp only [map_smul,h]
  | word w =>
    rw [D.acts,transform_ket,embed_word,embed_word,PlanePoincare.clock,PlaneAction.boost.zero]
    simp only [PlanePoincare.translate_test]
    exact TimeShift.word A w s

theorem vacuum_norm : ‖(Ω M).val‖ = 1 := by
  rw [← (embed A M).norm_map,embed_vacuum]
  exact ComplexOrbit.unit _

theorem on_word (w : List Test) : Continuous (fun f => M.j (ket (f :: w))) := by
  apply (embed A M).isometry.isEmbedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,embed_word,TimeWords.cons]
  exact (map_continuous (TimeVectors.vector A _)).comp (TimeLocality.cons_cont continuous_id w.get)

theorem continuous_field (x : domain M) : Continuous (fun f => (field M f x).val) := by
  obtain ⟨v,rfl⟩ := onto M x
  simp only [field_vector]
  change Continuous (fun f => M.j (prepend f v))
  induction v using WightmanDomain.induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | smul a x hx => simp only [map_smul]; exact (continuous_const (y := a)).smul hx
  | word l => simp only [prepend_ket]; exact on_word A M l

def distribution (x : domain M) : Test →L[ℝ] M.F where
  toFun f := (field M f x).val
  map_add' f g := congrArg (fun B : Module.End ℂ (domain M) => (B x).val)
    (map_add (scalar M (TimeWords.multilinear A)) f g)
  map_smul' a f := congrArg (fun B : Module.End ℂ (domain M) => (B x).val)
    (map_smul (scalar M (TimeWords.multilinear A)) a f)
  cont := continuous_field A M x

theorem locality (h : 2*t ≤ UniformClustering.radius) {f g : Test}
    (p : PlaneSeparation.Separated f g) : Commute (field M f) (field M g) :=
  local_commutation M f g fun l r => TimeLocality.locality A h l r p

theorem cyclic :
    Dense (↑(Submodule.span ℂ (Set.range (fun l : List Test =>
      (l.foldr (fun f x => field M f x) (Ω M)).val))) : Set M.F) := by
  simp_rw [words]
  apply (dense M).mono
  rintro _ ⟨u,rfl⟩
  induction u using WightmanDomain.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a x h => rw [map_smul]; exact Submodule.smul_mem _ a h
  | word l => exact Submodule.subset_span ⟨l,rfl⟩

theorem covariance (D : Motion M PlanePoincare) (g : PlanePoincare) (x : domain M) :
    ∃ y : domain M, D.U g x.val = y.val ∧
      ∀ f, D.U g (field M f x).val = (field M (g • f) y).val := by
  obtain ⟨u,rfl⟩ := onto M x
  exact ⟨vector M (transform g u),D.acts g u,fun f => D.covariance g f u⟩

end
end FromAxioms.TimeRealization
