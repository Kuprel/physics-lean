import checks.CheckLoopCut
import checks.CheckLoopSupport
import math.HaarSeams

/-!
# Gauge fixing and gluing the cut torus

Crossing time links at two rows are fixed to the identity without
changing any gauge-invariant integral. For the remaining variables
use two independent configurations, each restricted to one half,
with the far half reflected before gluing.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} (U V : Configuration g l)
open HaarSeams

theorem absorb (h : l.val = 2*T) (t : 2 ≤ T)
    {F : Configuration g l → ℝ} (f : ∀ Y k, F (turn k Y) = F Y) :
    ∃ a b : Configuration g l, ∀ Y,
      F (splice (cuts l T) U Y) = F (mask (cuts l T)ᶜ (a*Y*b)) := by
  let k := fun x : Site l => if edge T x then (U (x,timeAxis))⁻¹ else 1
  refine ⟨fun e => k e.1,fun e => (k (e.1+unitStep l e.2))⁻¹,?_⟩
  intro Y
  rw [← f (splice (cuts l T) U Y) k]
  apply congrArg F
  funext e
  by_cases a : e ∈ cuts l T
  · rcases e with ⟨x,i⟩
    obtain ⟨rfl,q⟩ := (show i = timeAxis ∧ edge T x from a)
    simp only [mask,Set.mem_compl_iff,not_true_eq_false,a,ite_false,turn,inside _ _ _ a]
    simp only [k,ite_eq_left q,ite_eq_right (edge_next x h t q),inv_one,mul_one,inv_mul_cancel]
  simp only [mask,Set.mem_compl_iff,ite_eq_left a,turn,HaarSeams.outside _ _ _ a,Pi.mul_apply,mul_assoc]

def paste (T : ℕ) (U V : Configuration g l) :=
  mask (cuts l T)ᶜ (splice (near l T) U (flip 1 g l V))

theorem paste_cont (g : GaugeGroup) (l : ℕ+) (T : ℕ) :
    Continuous (fun p : Configuration g l × Configuration g l => paste T p.1 p.2) :=
  (mask_continuous _).comp ((splice_cont _).comp
    (continuous_fst.prodMk ((flip 1 g l).continuous.comp continuous_snd)))

theorem paste_prior (h : l.val = 2*T) (t : 2 ≤ T)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {F : Configuration g l → ℝ} (c : Continuous F) (f : ∀ Y k, F (turn k Y) = F Y) :
    (∫ p, F (paste T p.1 p.2) ∂(productLaw l ν).prod (productLaw l ν)) =
      ∫ Y, F Y ∂productLaw l ν := by
  have : (productLaw l ν).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact (HaarSeams.fold (near l T) (productLaw l ν)
    (c.comp (mask_continuous (cuts l T)ᶜ)) (flip_prior ν l)).trans
    (HaarSeams.fix (cuts l T) _ c (fun x => absorb x h t f)).symm

theorem paste_cut {x : Site l} (e : edge T x) :
    paste T U V (x,timeAxis) = 1 := by
  have v : (x,timeAxis) ∈ cuts l T := ⟨rfl,e⟩
  simp only [paste,mask,Set.mem_compl_iff,v,not_true_eq_false,ite_false]

theorem paste_left {x : Site l} {i : Axis} (a : height x < T)
    (b : i = timeAxis → ¬edge T x) : paste T U V (x,i) = U (x,i) := by
  have v : (x,i) ∉ cuts l T := fun s => b s.1 s.2
  have k : (x,i) ∈ near l T := a
  simp only [paste,mask,Set.mem_compl_iff,ite_eq_left v,inside _ _ _ k]

theorem paste_right {x : Site l} {i : Axis} (a : T ≤ height x)
    (b : i = timeAxis → ¬edge T x) : paste T U V (x,i) = flip 1 g l V (x,i) := by
  have v : (x,i) ∉ cuts l T := fun s => b s.1 s.2
  have k : (x,i) ∉ near l T := not_lt.mpr a
  simp only [paste,mask,Set.mem_compl_iff,ite_eq_left v,HaarSeams.outside _ _ _ k]

theorem paste_flip (h : l.val = 2*T) : flip 1 g l (paste T U V) = paste T V U := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases q : i = timeAxis
  · subst i
    rw [flip_time]
    by_cases a : edge T x
    · rw [paste_cut _ _ a,paste_cut _ _ ((lower_edge x h).mpr a),inv_one]
    have b := mt (lower_edge x h).mp a
    have s := lower_end x h
    unfold edge at a
    by_cases w : height x < T
    · rw [paste_left _ _ w (fun _ => a),paste_right _ _ (by omega) (fun _ => b),
        ← flip_time,flip_twice]
    rw [paste_right _ _ (not_lt.mp w) (fun _ => a),paste_left _ _ (by omega) (fun _ => b),
      flip_time]
  rw [flip_space _ _ _ q]
  have s := lower_level x h
  by_cases w : height x < T
  · rw [paste_left _ _ w (fun l => (q l).elim),paste_right _ _ (by omega) (fun l => (q l).elim),
      ← flip_space (flip 1 g l V) x 1 q,flip_twice]
  rw [paste_right _ _ (not_lt.mp w) (fun l => (q l).elim),paste_left _ _ (by omega)
    (fun l => (q l).elim),flip_space _ _ _ q]

theorem paste_arch (h : l.val = 2*T) {i : Axis} (q : i ≠ timeAxis)
    {n : ℕ} (u : n < T) (r : ℕ) : arch (paste T U V) 0 i timeAxis r n = arch U 0 i timeAxis r n := by
  apply arch_reads q (by omega : n < l.val) le_rfl
  rintro ⟨x,j⟩ e
  by_cases v : j = timeAxis
  · subst j
    have a := (temporal_closed n x).mp e
    apply paste_left _ _ (by omega)
    intro _
    unfold edge
    omega
  exact paste_left _ _ (lt_of_le_of_lt ((spatial_closed n x v).mp e) u) (fun l => (v l).elim)

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.absorb
#print axioms WilsonPublicCheck.Creutz.paste
#print axioms WilsonPublicCheck.Creutz.paste_cont
#print axioms WilsonPublicCheck.Creutz.paste_prior
#print axioms WilsonPublicCheck.Creutz.paste_cut
#print axioms WilsonPublicCheck.Creutz.paste_left
#print axioms WilsonPublicCheck.Creutz.paste_right
#print axioms WilsonPublicCheck.Creutz.paste_flip
#print axioms WilsonPublicCheck.Creutz.paste_arch
