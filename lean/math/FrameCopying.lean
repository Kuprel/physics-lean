import math.FrameChannels
import math.Cloning

/-!
# Broadcasting and cloning probability lists

Broadcasting asks only for the two output marginals to match the
input. Cloning asks for their independent product. Both tasks are
defined before referring to any matrix coordinates.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms Composite QuantumChannels Universal KadisonWigner
open scoped Kronecker ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {α : Type} [Fintype α]

def Broadcasts (f : ListSpace ι → ListSpace (ι × ι)) (p : ListSpace ι) : Prop :=
  left (f p) = p ∧ right (f p) = p

theorem broadcast_coordinates {f : ListSpace ι → ListSpace (ι × ι)}
    {Φ : Choi.Map ι (ι × ι)} (hc : IsChannel Φ) (ha : Agrees f Φ)
    {p} (hp : Law p) : Broadcasts f p ↔ Broadcast.Copies Φ (decode _ p) := by
  obtain ⟨hx,eq⟩ := law_coordinates hp
  have hy := channel_density hc hx
  rw [Broadcasts,left,right,ha.decode_eq hc hp,Broadcast.Copies]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨table_injective (ptraceB_posSemidef hy.1).isHermitian
      hx.1.isHermitian (hl.trans eq.symm),
      table_injective (ptraceA_posSemidef hy.1).isHermitian
        hx.1.isHermitian (hr.trans eq.symm)⟩
  · rintro ⟨hl,hr⟩
    rw [hl,hr,eq]; exact ⟨rfl,rfl⟩

/-- Exact broadcasting of a finite family, allowing correlations. -/
theorem broadcasting (p : α → ListSpace ι) (hp : ∀ i, Law (p i)) :
    (∃ f, Process f ∧ ∀ i, Broadcasts f (p i)) ↔
      ∀ i j, Commute (decode _ (p i)) (decode _ (p j)) := by
  rw [← Broadcast.no_broadcasting (fun i => decode _ (p i))
    (fun i => (law_coordinates (hp i)).1.1)]
  constructor
  · rintro ⟨f,h,a⟩
    obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
    exact ⟨Φ,hc,fun i => (broadcast_coordinates hc ha (hp i)).mp (a i)⟩
  · rintro ⟨Φ,hc,a⟩
    exact ⟨action Φ,channel_process hc,
      fun i => (broadcast_coordinates hc (action_agrees _) (hp i)).mpr (a i)⟩

/-- One copying map for a family of pure lists exists exactly when
the different projectors are pairwise orthogonal. -/
theorem cloning (v : α → ι → ℂ) (hv : ∀ i, star (v i) ⬝ᵥ v i = 1) :
    (∃ f : ListSpace ι → ListSpace (ι × ι), Process f ∧
      ∀ i, let p := table ι (ketbra (v i) (v i))
           f p = independent p p) ↔
    ∀ i j, ketbra (v i) (v i) ≠ ketbra (v j) (v j) → star (v i) ⬝ᵥ v j = 0 := by
  rw [← Broadcast.no_cloning v hv]
  constructor
  · rintro ⟨f,h,a⟩
    obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
    refine ⟨Φ,hc,fun i => ?_⟩
    have hx := ketbra_mem (hv i)
    exact table_injective (channel_density hc hx).1.isHermitian
      (density_product hx hx).1.isHermitian
      ((ha _ hx).symm.trans ((a i).trans (independent_table hx hx)))
  · rintro ⟨Φ,hc,a⟩
    refine ⟨action Φ,channel_process hc,fun i => ?_⟩
    have hx := ketbra_mem (hv i)
    dsimp
    rw [action_agrees _ _ hx,a,independent_table hx hx]

/-- Already the zero and plus rays of a two-dimensional space
rule out a universal broadcaster. -/
theorem no_universal_broadcast :
    ¬ ∃ f : ListSpace (Fin 2) → ListSpace (Fin 2 × Fin 2),
      Process f ∧ ∀ p, Law p → Broadcasts f p := by
  rintro ⟨f,h,hf⟩
  obtain ⟨Φ,⟨hc,ha⟩,_⟩ := (channel_iff f).mp h
  have copies {X} (hx : X ∈ densities (Fin 2)) : Broadcast.Copies Φ X := by
    have ht := table_law hx
    have a := (broadcast_coordinates hc ha ht).mp (hf _ ht)
    rwa [decode_table hx.1.isHermitian] at a
  let v : Fin 2 → ℂ := ![(1+Complex.I)/2,(1+Complex.I)/2]
  have hv : star v ⬝ᵥ v = 1 := by
    simp [v,dotProduct,Fin.sum_univ_two]
    ring_nf
    rw [map_ofNat]
    norm_num
  have hx : basisP (0 : Fin 2) ∈ densities (Fin 2) := ketbra_mem (by simp)
  have hy := ketbra_mem hv
  have c := Broadcast.commute hc hx.1 hy.1 (copies hx) (copies hy)
  have bad := congrArg (fun X => X 0 1) c.eq
  simp only [basisP_eq,Matrix.mul_apply,Fin.sum_univ_two,ketbra_apply] at bad
  norm_num [v,Matrix.single_apply] at bad
  rcases bad with h0|h0 <;> have e := congrArg Complex.re h0 <;> norm_num at e

end
end Theory.FrameTheory
