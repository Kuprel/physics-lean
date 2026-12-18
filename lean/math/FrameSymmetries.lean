import math.FrameProcesses

/-!
# Reversible maps of frame laws

A surjective affine map of the laws can include a transpose. An
extension beside one untouched copy rules out that branch. The
result classifies the maps without putting unitaries in their definition.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateExtension QuantumChannels KadisonWigner
open UnitaryActions QuantumCode
open scoped ComplexOrder

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
local notation "M" => Matrix ι ι ℂ

theorem channel_process {Φ : Choi.Map ι κ} (h : IsChannel Φ) : Process (action Φ) :=
  ⟨affine_of_channel h (action_agrees Φ),_,extension_of_channel ι h (action_agrees Φ)⟩

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem compose_channels {Φ : Choi.Map ι κ} {Ψ : Choi.Map κ α}
    (h : IsChannel Φ) (k : IsChannel Ψ) : IsChannel (Ψ.comp Φ) := by
  refine ⟨fun r _ X hx => ?_,fun X => (k.tp _).trans (h.tp X)⟩
  exact k.cp r _ (h.cp r _ hx)

theorem compose {f : ListSpace ι → ListSpace κ} {g : ListSpace κ → ListSpace α}
    (h : Process f) (k : Process g) : Process (g ∘ f) := by
  obtain ⟨Φ,⟨hp,ha⟩,_⟩ := (channel_iff f).mp h
  obtain ⟨Ψ,⟨hq,hb⟩,_⟩ := (channel_iff g).mp k
  have eq : Agrees (g ∘ f) (Ψ.comp Φ) := by
    intro X hx
    rw [Function.comp_apply,ha X hx,hb _ (channel_density hp hx),LinearMap.comp_apply]
  have hc := compose_channels hp hq
  exact ⟨affine_of_channel hc eq,_,extension_of_channel ι hc eq⟩

/-- A single Kraus operator, used to construct the converse action. -/
def conjugate (U : M) := operation (fun _ : Unit => U)

omit [DecidableEq ι] in
theorem conjugate_apply (U X : M) : conjugate U X = conjN U X := by
  change evolve (fun _ : Unit => U) X = _
  simp only [evolve,Fintype.sum_unique,conjN_apply]

theorem conjugate_channel {U : M} (hu : Uᴴ * U = 1) : IsChannel (conjugate U) :=
  QuantumCode.channel (by simp [hu])

/-- Even after a unitary change of basis, a transpose fails the
reference test in every dimension greater than one. -/
theorem no_transpose [Nontrivial ι] {Φ : Choi.Map ι ι} (hc : IsChannel Φ)
    {U : M} (hu : Uᴴ * U = 1) :
    ¬ ∀ X : M, X.IsHermitian → Φ X = U * Xᵀ * Uᴴ := by
  intro h
  have eq : (conjugate Uᴴ).comp Φ = StateExtension.trans ι := by
    apply LinearMap.ext
    intro X
    refine by_density (P := fun A => (conjugate Uᴴ).comp Φ A = StateExtension.trans ι A)
      (by simp) ?_ ?_ ?_ X
    · intro A B ha hb; rw [map_add,map_add,ha,hb]
    · intro c A ha; rw [map_smul,map_smul,ha]
    · intro A ha
      rw [LinearMap.comp_apply,conjugate_apply,h _ ha.1.isHermitian]
      exact conjN_inv hu Aᵀ
  have k := compose_channels hc (conjugate_channel (adj_unitary hu))
  rw [eq] at k
  exact transpose_fails (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial ι›)
    (idle_iff.mpr k.cp)

/-- Every channel onto the densities of the same size is a unitary
conjugation. Only surjectivity is required of its inverse relation. -/
theorem onto_channel {Φ : Choi.Map ι ι} (hc : IsChannel Φ)
    (onto : Set.SurjOn Φ (densities ι) (densities ι)) :
    ∃ U : M, Uᴴ * U = 1 ∧ ∀ X ∈ densities ι, Φ X = conjN U X := by
  have e : ⇑(Φ.restrictScalars ℝ) '' densities ι = densities ι :=
    Set.Subset.antisymm (by rintro _ ⟨X,hX,rfl⟩; exact channel_density hc hX) onto
  obtain ⟨U,hu,alternatives⟩ := eq_conj_or_conj_transpose _ e
  refine ⟨U,hu,?_⟩
  rcases alternatives with h | h
  · exact fun X hx => h _ hx.1.isHermitian
  · rcases subsingleton_or_nontrivial ι with hs|hn
    · intro X hx
      have eq : Xᵀ = X := Matrix.ext fun i j => by rw [transpose_apply,hs.elim i j]
      exact (h X hx.1.isHermitian).trans (by rw [eq]; rfl)
    · exact (no_transpose hc hu h).elim

def Reversible (f : ListSpace ι → ListSpace ι) : Prop :=
  Process f ∧ Set.SurjOn f (laws ι) (laws ι)

/-- Classification in both directions on the original probability
lists. Unitary matrices are on the right hand side only. -/
theorem reversible_iff (f : ListSpace ι → ListSpace ι) :
    Reversible f ↔ ∃ U : M, Uᴴ * U = 1 ∧
      ∀ X ∈ densities ι, f (table ι X) = table ι (conjN U X) := by
  constructor
  · rintro ⟨hf,onto⟩
    obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp hf
    have surj : Set.SurjOn Φ (densities ι) (densities ι) := by
      intro Y hy
      obtain ⟨p,hp,he⟩ := onto (table_law hy)
      obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
      exact ⟨X,hx,table_injective (channel_density hc hx).1.isHermitian
        hy.1.isHermitian ((ha X hx).symm.trans he)⟩
    obtain ⟨U,hu,e⟩ := onto_channel hc surj
    exact ⟨U,hu,fun X hx => (ha X hx).trans (congrArg _ (e X hx))⟩
  · rintro ⟨U,hu,he⟩
    have h := conjugate_channel hu
    have a : Agrees f (conjugate U) := by
      intro X hx
      rw [conjugate_apply,he X hx]
    refine ⟨⟨affine_of_channel h a,_,extension_of_channel ι h a⟩,?_⟩
    intro p hp
    obtain ⟨Y,⟨hy,rfl⟩,_⟩ := (frame_iff p).mp hp
    obtain ⟨X,hx,rfl⟩ := (conjN_onto hu).symm.subset hy
    exact ⟨_,table_law hx,he X hx⟩

theorem reversible_comp {f g : ListSpace ι → ListSpace ι}
    (h : Reversible f) (k : Reversible g) : Reversible (f ∘ g) :=
  ⟨compose k.1 h.1,h.2.comp k.2⟩

theorem reversible_id (ι : Type) [Fintype ι] [DecidableEq ι] : Reversible (id : ListSpace ι → _) :=
  (reversible_iff _).mpr ⟨1,by simp,fun X _ => by rw [conjN_one]; rfl⟩

end
end Theory.FrameTheory
