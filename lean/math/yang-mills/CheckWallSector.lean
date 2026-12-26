import CheckPairScore

/-!
# The spatial half of the two time walls

Work in the coordinates in which the side reflection is time
reversal. A single predictor in these coordinates generates both
wall functions. Its permissible links form an explicit intersection.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (σ : Equiv.Perm Axis) (z : Site l)

def coordinates : Link l ≃ Link l := ((sites σ l).prodCongr σ).trans (slide z)

def restore (g : GaugeGroup) : C(Configuration g l,Configuration g l) :=
  ⟨fun U i => U ((coordinates σ z).symm i),continuous_pi fun _ => continuous_apply _⟩

theorem frame_apply (U : Configuration g l) (e : Link l) :
    frame σ g z U e = U (coordinates σ z e) := rfl

theorem restore_frame (U : Configuration g l) : restore σ z g (frame σ g z U) = U := by
  funext e
  change U (coordinates σ z ((coordinates σ z).symm e)) = U e
  rw [Equiv.apply_symm_apply]

theorem frame_restore (U : Configuration g l) : frame σ g z (restore σ z g U) = U := by
  funext e
  change U ((coordinates σ z).symm (coordinates σ z e)) = U e
  rw [Equiv.symm_apply_apply]

def Reads (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :=
  ∀ U V, EqOn U V A → f U = f V

theorem Reads.mono {A B : Set (Link l)} {f : C(Configuration g l,ℂ)}
    (u : Reads A f) (e : A ⊆ B) : Reads B f :=
  fun x y r => u x y (r.mono e)

theorem Reads.inter {A B : Set (Link l)} {f : C(Configuration g l,ℂ)}
    (u : Reads A f) (v : Reads B f) : Reads (A ∩ B) f := by
  intro x y r
  let w := fun i => if i ∈ A then x i else y i
  have a : EqOn x w A := fun _ h => (ite_eq_left h).symm
  have b : EqOn w y B := by
    intro i j
    by_cases h : i ∈ A
    · exact (show w i = x i from ite_eq_left h).trans (r ⟨h,j⟩)
    exact ite_eq_right h
  exact (u x w a).trans (v w y b)

theorem reads_frame (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    Reads A (f.comp (frame σ g z)) ↔ Reads (coordinates σ z ⁻¹' A) f := by
  constructor
  · intro u x y h
    have k : EqOn (restore σ z g x) (restore σ z g y) A := by
      intro i p
      exact h (show (coordinates σ z).symm i ∈ coordinates σ z ⁻¹' A by
        rw [mem_preimage,Equiv.apply_symm_apply]; exact p)
    simpa only [ContinuousMap.comp_apply,frame_restore] using u _ _ k
  intro u x y h
  exact u _ _ fun _ p => h p

theorem reads_reverse (A : Set (Link l)) (f : C(Configuration g l,ℂ)) :
    Reads A (f.comp (reversal g l)) ↔ Reads (bonds l ⁻¹' A) f := by
  have k (B : Set (Link l)) (x y : Configuration g l) (h : EqOn x y (bonds l ⁻¹' B)) :
      EqOn (timeMirrorLinks x) (timeMirrorLinks y) B := by
    intro i p
    have b : bonds l (bonds l i) = i := Prod.ext (twice_origin _ _) rfl
    have u : x (bonds l i) = y (bonds l i) := h (by rw [mem_preimage,b]; exact p)
    rw [mirror_link,mirror_link,u]
  constructor
  · intro u x y h
    have r := u _ _ (k A x y h)
    change f (timeMirrorLinks (timeMirrorLinks x)) = f (timeMirrorLinks (timeMirrorLinks y)) at r
    rwa [twice_links,twice_links] at r
  intro u x y h
  apply u
  intro i p
  have j : x (bonds l i) = y (bonds l i) := h p
  change timeMirrorLinks x i = timeMirrorLinks y i
  rw [mirror_link,mirror_link,j]

def sector (T : ℕ) : Set (Link l) :=
  (front l T ∪ walls l T) ∩ ((coordinates σ z ⁻¹' walls l T) ∩
    (bonds l ⁻¹' (coordinates σ z ⁻¹' walls l T)))

theorem sector_iff (f : C(Configuration g l,ℂ)) :
    Reads (sector σ z T) f ↔ InSlab T f ∧ OnWalls T (f.comp (frame σ g z)) ∧
      OnWalls T ((f.comp (reversal g l)).comp (frame σ g z)) := by
  change Reads _ _ ↔ Reads (front l T ∪ walls l T) f ∧ Reads (walls l T) _ ∧ Reads (walls l T) _
  rw [reads_frame,reads_frame,reads_reverse]
  exact ⟨fun h => ⟨h.mono inter_subset_left,h.mono (fun _ b => b.2.1),
    h.mono (fun _ b => b.2.2)⟩,fun ⟨a,b,c⟩ => a.inter (b.inter c)⟩

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.sector_iff
