import math.EventGlobalVacuum
import math.EventAreaAmbiguity

/-!
# Reading a Schwarzschild mass and area from probability tables

Two distinct circular clocks must give equal area estimates. This
condition has to hold on the data, before any geometry is chosen.
Positive coupling sets the mass convention.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

open Orbital Spherical

abbrev Tables := Bool → Snapshot

def agrees (P : Tables) :=
  Spherical.slope (P false) < Spherical.slope (P true) ∧
  estimate (P true) = estimate (P false)

def massOf (G : ℝ) (P : Tables) := √(size (P true))/(2*G)
def areaOf (P : Tables) := estimate (P true)

def Reads (P : Tables) (G M : ℝ) : Prop :=
  agrees P ∧ ∃ H : Exterior, Nonempty (Fits P H) ∧ H.Dominant ∧ H.h = (2*G*M)^2

theorem rigidity {H : Exterior} {P : Tables} (f : Fits P H)
    (n : H.Dominant) (w : agrees P) :
    areaOf P = H.area ∧ size (P true) = H.h ∧
    ∀ x ≥ H.h, H.F x = 1 - √(H.h/x) := by
  obtain ⟨k,_,b⟩ := f.entire_exterior n w.1 w.2
  exact ⟨(f.area_rigidity n w.1 w.2).1.symm,k.symm,fun x h => (b x h).2.2.1⟩

theorem Reads.value {G M : ℝ} {P : Tables} (e : Reads P G M) (g : 0 < G) (p : 0 < M) :
    massOf G P = M ∧ areaOf P = 4*π*(2*G*M)^2 := by
  obtain ⟨a,H,⟨f⟩,b,h⟩ := e
  obtain ⟨x,y,_⟩ := rigidity f b a
  rw [massOf,x,Exterior.area,y,h,sqrt_sq (by positivity : 0 ≤ 2*G*M)]
  exact ⟨by field_simp,rfl⟩

theorem pair {H : Exterior} (u : H.Dominant) (e : ∀ x ≥ H.h, H.D x = 0) :
    ∃ P : Tables, agrees P ∧ Nonempty (Fits P H) := by
  obtain ⟨R,f,_,k,_⟩ := H.survey
  let j : Bool → Ioi H.p := fun b => if b then ⟨H.p+1,by simp⟩ else ⟨H.p+2,by simp⟩
  let P := R ∘ j
  let h : Fits P H := ⟨f.x ∘ j,fun b => f.outer _,fun b => f.good _,fun b => f.seen _⟩
  have v : h.x true < h.x false := by
    change f.x (j true) < f.x (j false)
    simp [k,j]
  have z (i : Bool) : estimate (P i) = H.area := by
    rw [h.estimate_eq,Exterior.area,Exterior.upper,
      ← (H.saturates u (h.outer i)).mpr (e _ (h.inside i))]
  exact ⟨P,⟨h.order.mpr v,(z true).trans (z false).symm⟩,⟨h⟩⟩

variable {s : ℝ}

def scaled (p : 0 < s) : Exterior where
  h := s*vacuum.h
  p := s*vacuum.p
  F x := vacuum.F (x/s)
  A x := vacuum.A (x/s)/s
  J x := vacuum.J (x/s)/s^2
  hh := mul_pos p vacuum.hh
  hp := mul_lt_mul_of_pos_left vacuum.hp p
  horizon := by rw [mul_div_cancel_left₀ _ p.ne',vacuum.horizon]
  photon := by rw [mul_div_cancel_left₀ _ p.ne',vacuum.photon]; field_simp
  first x h := by
    have a := vacuum.first (x/s) ((le_div_iff₀ p).mpr (by rwa [mul_comm]))
    simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using!
      a.comp x ((hasDerivAt_id' x).div_const s)
  second x h := by
    have a := vacuum.second (x/s) ((le_div_iff₀ p).mpr (by rwa [mul_comm]))
    apply ((a.comp x ((hasDerivAt_id' x).div_const s)).div_const s).congr_deriv
    ring
  rising x h := div_pos (vacuum.rising (x/s) ((le_div_iff₀ p).mpr (by rwa [mul_comm]))) p
  falling x h := div_neg_of_neg_of_pos
    (vacuum.falling (x/s) ((le_div_iff₀ p).mpr (by rwa [mul_comm]))) (sq_pos_of_pos p)
  bounded x h := vacuum.bounded (x/s) ((le_div_iff₀ p).mpr (by rwa [mul_comm]))

theorem empty (p : 0 < s) (x : ℝ) (h : (scaled p).h ≤ x) :
    (scaled p).D x = 0 ∧ (scaled p).T x = 0 := by
  have v := (scaled p).hh.trans_le h
  have w := sqrt_pos.mpr (div_pos v p)
  simp only [Exterior.D,Exterior.T,densityTerm,pressureTerm,scaled,vacuum]
  constructor <;> field_simp <;> ring

theorem available {G M : ℝ} (g : 0 < G) (m : 0 < M) :
    ∃ P, Reads P G M := by
  have r := sq_pos_of_pos (mul_pos g m)
  have v : (scaled r).Dominant :=
    ⟨⟨fun x h => (empty r x h).1.ge,
      fun x h => by rw [(empty r x h).1,(empty r x h).2,add_zero]⟩,
      fun x h => by rw [(empty r x h).1,(empty r x h).2]⟩
  obtain ⟨P,w,k⟩ := pair v (fun x h => (empty r x h).1)
  exact ⟨P,w,_,k,v,by simp only [scaled,vacuum]; ring⟩

end
end Theory.EventGeometry.Entropy
