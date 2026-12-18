import math.HyperbolicJetEnergy

/-!
# An energy estimate uniform in the spatial mesh
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι} {n : ℕ}
  {w : Word} {a R : ℝ}

def entryPair (A : Coeff ι) (w : Word) (b : Slot) (i j : ι) (S : Slice ι K a R) :=
  pair S.t (jet w (S.u i)) (A.entry b i j * step S.h b (jet w (S.u j)))

theorem order_zero (ha : A.In K) (hk : IsCompact K) (a R : ℝ) (hw : w.length ≤ n)
    (i j) : Controlled n (entryPair (K:=K) (a:=a) (R:=R) A w none i j) :=
  (Terms.atom (ha none i j) none j w hw
    (show w.length + order none ≤ n+0 from hw)).control hk a R le_rfl i hw

theorem transpose_pair (ha : A.In K) (hk : IsCompact K) (a R : ℝ)
    (hw : w.length ≤ n) (b i j) :
    Controlled n (fun S : Slice ι K a R =>
      entryPair A w b i j S + entryPair A w b j i S) := by
  cases b with
  | none => exact (order_zero ha hk a R hw i j).add (order_zero ha hk a R hw j i)
  | some k =>
    obtain ⟨C,hc,hz⟩ := ((ha (some k) i j).diff hk (axis k)).bound hk a R
    refine ⟨C*2,by positivity,fun S => ?_⟩
    simp only [entryPair,step,A.symm k j i,mul_assoc,two_mul]
    exact (symmetric_pair hk ((S.loc i).jets hk w) ((S.loc j).jets hk w)
      (ha _ i j).smooth hc (fun x => hz (S.t,x) S.time) S.pos).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (component S.u S.t i hw) (component S.u S.t j hw)) hc)

theorem principal_pairs (ha : A.In K) (hk : IsCompact K) (a R : ℝ) (hw : w.length ≤ n) :
    Controlled n (fun S : Slice ι K a R =>
      ∑ i, pair S.t (jet w (S.u i)) (stencil A S.h (liftJet w S.u) i)) := by
  have p (b) : Controlled n (fun S : Slice ι K a R =>
      ∑ i, ∑ j, entryPair A w b i j S) := by
    have c := Controlled.sum Finset.univ (fun i _ =>
      Controlled.sum Finset.univ fun j _ => transpose_pair ha hk a R hw b i j)
    apply Controlled.double
    apply c.congr
    intro S
    simp only [Finset.sum_add_distrib]
    exact congrArg (_ + ·) Finset.sum_comm
  refine (Controlled.sum Finset.univ (fun b _ => p b)).congr fun S => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e := (S.loc i).jets hk w
  have hs (b j) : ContDiff ℝ ∞ (A.entry b i j * step S.h b (jet w (S.u j))) :=
    (ha b i j).smooth.mul (smooth_step (smooth_jet (S.loc j).smooth w) _ b)
  simp only [stencil,action,liftJet,pair_sum Finset.univ hk e
    (fun b => smooth_sum Finset.univ (hs b)),pair_sum Finset.univ hk e (hs _),entryPair]

theorem stable (ha : A.In K) (hk : IsCompact K) (n : ℕ) (a R : ℝ) :
    Controlled n (fun S : Slice ι K a R => ∑ w ∈ words n, ∑ i,
      pair S.t (jet w (S.u i)) (jet w (stencil A S.h S.u i))) := by
  refine Controlled.sum (words n) (f := fun w S => ∑ i,
    pair S.t (jet w (S.u i)) (jet w (stencil A S.h S.u i))) fun w hw => ?_
  have l := mem_words.mp hw
  have r := Controlled.sum Finset.univ (fun i _ => (commutator ha hk w i).control hk a R l i l)
  apply (r.add (principal_pairs ha hk a R l)).congr
  intro S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg (· + _) (pair_sub hk ((S.loc i).jets hk w)
    (smooth_jet (ha.stencil S.profile.property S.h i).smooth w)
    ((principal ha w i).loc S.h S.profile).smooth)).trans (sub_add_cancel ..)

end
end Theory.Hyperbolic
