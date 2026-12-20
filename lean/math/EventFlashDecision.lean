import math.EventFlashCopy

/-!
# When one clock and the longer limiting arrival gap fix the area

An exact match forces vacuum throughout the exterior. A mismatch
leaves an open interval of areas, even if all finite arrivals from
the same flash, all local probe records and the full angular
threshold are preserved.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology Orbital

def IdentifiesArea (p : Snapshot) (C : ℝ) :=
  ∀ (G H : Exterior) (F : Flash G) (B : Flash H),
    G.Dominant → H.Dominant → F.accepts p → B.accepts p →
      F.longer = C → B.longer = C → G.area = H.area

variable {G : Exterior} {p : Snapshot} {C : ℝ}

theorem determines (e : lightSize p C = size p) : IdentifiesArea p C := by
  intro G H F B n m h k u v
  exact (F.vacuum n h (by rwa [u])).1.trans (B.vacuum m k (by rwa [v])).1.symm

/-- A common positive lower cutoff on the squared radii of all flashes
suffices. All of them may be recorded, with a continuum of observers. -/
theorem hidden_below (G : Exterior) (n : G.Dominant) (k : 0 < G.D G.h)
    {m ε : ℝ} (p : G.h < m) (e : 0 < ε) :
    ∃ l u : ℝ, l < u ∧ ∀ x ∈ Ioo l u, |x-G.h| < ε ∧
      ∃ H : Exterior, H.h = x ∧ H.Dominant ∧ Shared G H ∧
        (ContinuousOn G.J (Ici G.h) → ContinuousOn H.J (Ici H.h)) ∧
        ∀ F : Flash G, m ≤ F.s^2 → ∃ B : Flash H, Same F B := by
  obtain ⟨s,d,c,h,t,a,w⟩ := Cubic.choose_join G k (lt_min e (sub_pos.mpr p))
  obtain ⟨r,b,z⟩ := Cubic.initial_root h a w.self_of_nhds
  obtain ⟨l,u,mid,q⟩ := (Cubic.vary_root b z w).exists_Ioo_subset
  refine ⟨l,u,mid.1.trans mid.2,?_⟩
  intro x hx
  obtain ⟨v,j₁,y⟩ := q hx
  let j : Cubic.Join G := ⟨s,d,_,x,h,a.1,j₁,v,y⟩
  obtain ⟨t₁,t₂⟩ := lt_min_iff.mp t
  refine ⟨?_,j.model,rfl,j.dominant n,j.shared,j.smooth_join,fun F g => ?_⟩
  · rw [abs_lt]
    constructor <;> linarith only [t₁,a.1,a.2,v.1,v.2,h]
  · have f : j.s < F.s^2 := show s < F.s^2 by linarith only [a.2,g,t₂,h]
    exact F.transfer j.shared (j.inside.2.trans f)
      (fun _ i => (j.beyond (f.le.trans i)).1)

namespace Flash
variable (F : Flash G)

theorem ambiguous (n : G.Dominant) (h : F.accepts p)
    (e : lightSize p F.longer ≠ size p) {ε : ℝ} (v : 0 < ε) :
    ∃ l u : ℝ, l < u ∧ ∀ x ∈ Ioo l u, |x-G.h| < ε ∧
      ∃ (H : Exterior) (B : Flash H), H.h = x ∧ H.Dominant ∧ Shared G H ∧ Same F B := by
  have b := lt_of_le_of_ne (n.1.1 G.h le_rfl)
    (fun j => e ((F.saturation n h).mpr j.symm))
  obtain ⟨l,u,c,w⟩ := hidden_below G n b (inside F.inner) v
  refine ⟨l,u,c,fun x k => ?_⟩
  obtain ⟨i,H,g,d,a,_,r⟩ := w x k
  obtain ⟨B,y⟩ := r F le_rfl
  exact ⟨i,H,B,g,d,a,y⟩

theorem certificate (n : G.Dominant) (h : F.accepts p) :
    IdentifiesArea p F.longer ↔ lightSize p F.longer = size p := by
  refine ⟨fun j => ?_,determines⟩
  by_contra e
  obtain ⟨l,u,v,b⟩ := F.ambiguous n h e zero_lt_one
  have f : ∀ x ∈ Ioo l u, x = G.h := by
    intro x k
    obtain ⟨_,H,B,z,m,_,s⟩ := b x k
    have p := j H G B F m n (s.accepts.mpr h) h s.long rfl
    rw [Exterior.area,Exterior.area,z] at p
    exact mul_left_cancel₀ (by positivity : 4*π ≠ 0) p
  obtain ⟨x,a,c⟩ := exists_between v
  obtain ⟨y,d,g⟩ := exists_between c
  exact d.ne ((f x ⟨a,c⟩).trans (f y ⟨a.trans d,g⟩).symm)

theorem decision (n : G.Dominant) (h : F.accepts p) :
    (lightSize p F.longer = size p ∧ IdentifiesArea p F.longer ∧
      G.area = estimate p ∧ ∀ y ≥ G.h, G.F y = 1-√(G.h/y)) ∨
    (lightSize p F.longer < size p ∧ ¬IdentifiesArea p F.longer ∧
      ∀ ε > (0 : ℝ), ∃ l u : ℝ, l < u ∧ ∀ x ∈ Ioo l u, |x-G.h| < ε ∧
        ∃ (H : Exterior) (B : Flash H), H.h = x ∧ H.Dominant ∧ Shared G H ∧ Same F B) := by
  rcases (F.bracketing n.1.1 h).2.eq_or_lt with e|e
  · exact .inl ⟨e,determines e,F.vacuum n h e⟩
  · exact .inr ⟨e,mt (F.certificate n h).mp e.ne,fun _ v => F.ambiguous n h e.ne v⟩

end Flash
end
end Theory.EventGeometry.Spherical.Optics
