import math.HyperbolicCancellation
import math.HyperbolicCommutator

/-!
# The sum of spatial jet energies controls all commutators
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {K : Set Space} {n m : ℕ} {a R : ℝ}

def energy (n : ℕ) (u : Vector ι) (t : ℝ) :=
  ∑ w ∈ words n, ∑ i, mass t (jet w (u i))

theorem energy_nonneg (n : ℕ) (u : Vector ι) (t) : 0 ≤ energy n u t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mass_nonneg _ _

theorem component (u : Vector ι) (t) (i) {w : Word} (hw : w.length ≤ n) :
    mass t (jet w (u i)) ≤ energy n u t := by
  refine le_trans (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => mass t (jet w (u j))) (fun j _ => mass_nonneg _ _) (Finset.mem_univ i)) ?_
  exact Finset.single_le_sum (f := fun w => ∑ i, mass t (jet w (u i)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => mass_nonneg _ _) (mem_words.mpr hw)

structure Slice (ι : Type) (K : Set Space) (a R : ℝ) where
  u : Vector ι
  loc : ∀ i, Localized K (u i)
  h : ℝ
  pos : 0 < h
  t : ℝ
  time : |t-a| ≤ R

omit [Fintype ι] in
def Slice.profile (S : Slice ι K a R) : Profile ι :=
  ⟨S.u,fun i => (S.loc i).smooth⟩

def Controlled (n : ℕ) (F : Slice ι K a R → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ S, |F S| ≤ C * energy n S.u S.t

variable {F G : Slice ι K a R → ℝ}

theorem Controlled.add (hf : Controlled n F) (hg : Controlled n G) :
    Controlled n (fun S => F S + G S) := by
  obtain ⟨C,c,hc⟩ := hf
  obtain ⟨D,d,hd⟩ := hg
  refine ⟨C+D,add_nonneg c d,fun S => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc S) (hd S))

theorem Controlled.sum {I : Type} (s : Finset I) {f : I → Slice ι K a R → ℝ}
    (h : ∀ i ∈ s, Controlled n (f i)) :
    Controlled n (fun S => ∑ i ∈ s, f i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Controlled.congr (hf : Controlled n F) (he : ∀ S, F S = G S) :
    Controlled n G := funext he ▸ hf

theorem Controlled.double (hf : Controlled n (fun S => F S + F S)) :
    Controlled n F := by
  obtain ⟨C,c,hc⟩ := hf
  refine ⟨C/2,by positivity,fun S => ?_⟩
  specialize hc S
  simp only [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
  linarith

theorem Terms.control {P : Expression ι} (hp : Terms K m 0 P) (hk : IsCompact K)
    (a R : ℝ) (hm : m ≤ n) (i : ι) {w : Word} (hw : w.length ≤ n) :
    Controlled n (fun S : Slice ι K a R => pair S.t (jet w (S.u i)) (P S.h S.profile)) := by
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp [pair]⟩
  | @atom c hc b j v hv ho =>
    obtain ⟨C,ch,cb⟩ := hc.bound hk a R
    refine ⟨C*2,by positivity,fun S => ?_⟩
    have e := (S.loc i).jets hk w
    have d := (S.loc j).jets hk v
    have ce (x) := cb (S.t,x) S.time
    have q := component S.u S.t i hw
    rw [mul_assoc,two_mul]
    cases b with
    | none =>
      have z := weighted hk e d ch ce 0 0
      rw [move_zero] at z
      exact z.trans (mul_le_mul_of_nonneg_left
        (add_le_add q (component S.u S.t j (hv.trans hm))) ch)
    | some k =>
      have ev : (k::v).length ≤ n := by simp only [order] at ho; simp; omega
      exact (weighted_delta hk e d hc.smooth ch ce S.pos k).trans
        (mul_le_mul_of_nonneg_left (add_le_add q (component S.u S.t j ev)) ch)
  | add ep eq bp bq =>
    apply (bp.add bq).congr
    intro S
    exact (pair_add hk ((S.loc i).jets hk w) (ep.loc _ _).smooth (eq.loc _ _).smooth).symm

end
end Theory.Hyperbolic
