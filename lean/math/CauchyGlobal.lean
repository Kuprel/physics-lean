import math.CauchyContinuation

/-!
# From local solvability to the global Cauchy problem

The only extension input is a local solution near a short shadow.
It can start from the given data or from the trace of an existing
solution. The size of the chart can vary from point to point.
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

variable {M Y : Type} [MetricSpace M]

def LocalExistence (S : Slicing M) (P : Law M Y) (a : ℝ) (d : M → Y) :=
  ∀ p : M, ∃ W ∈ 𝓝 p, ∀ s, S.shadow s p ⊆ W → ∀ g : M → Y,
    ((s = a ∧ g = d) ∨ (∀ q ∈ S.shadow s p, S.t q = s → Near P g q)) →
    ∃ O : Set M, IsOpen O ∧ S.shadow s p ⊆ O ∧
      ∃ v, (∀ q ∈ O, P q v) ∧ ∀ q ∈ O, S.t q = s → v q = g q

variable {S : Slicing M} {P : Law M Y} {a s : ℝ} {d : M → Y}
  {p : M} {D : Development S P a d}

theorem restart (loc : GermLocal P) (cmp : LocalComparison S P P (fun _ => True))
    (maximal : ∀ E : Development S P a d, E.U ⊆ D.U)
    (ht : Beyond a s (S.t p))
    (sol : ∀ g : M → Y,
      ((s = a ∧ g = d) ∨ (∀ q ∈ S.shadow s p, S.t q = s → Near P g q)) →
      ∃ O : Set M, IsOpen O ∧ S.shadow s p ⊆ O ∧
        ∃ v, (∀ q ∈ O, P q v) ∧ ∀ q ∈ O, S.t q = s → v q = g q)
    (base : ∀ q ∈ S.shadow s p, S.t q = s → s = a ∨ q ∈ D.U) :
    p ∈ D.U := by
  classical
  let g := if s = a then d else D.field
  have init : (s = a ∧ g = d) ∨ (∀ q ∈ S.shadow s p, S.t q = s → Near P g q) := by
    by_cases e : s = a
    · exact Or.inl ⟨e,ite_eq_left e⟩
    rw [show g = D.field from ite_eq_right e]
    exact Or.inr fun q h t => D.near ((base q h t).resolve_left e)
  obtain ⟨O,hO,sub,v,hv,h0⟩ := sol g init
  let W := O ∩ {q | S.t q = s → s = a ∨ q ∈ D.U}
  have openW : IsOpen W := by
    apply hO.inter
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    by_cases e : S.t q = s
    · rcases hq e with r|r
      · exact Eventually.of_forall fun _ _ => Or.inl r
      exact (D.opened.eventually_mem r).mono fun _ l _ => Or.inr l
    exact (S.time.tendsto q |>.eventually (isOpen_ne.mem_nhds e)).mono
      fun _ l E => (l E).elim
  have incl : S.shadow s p ⊆ W := fun q hq => ⟨sub hq,base q hq⟩
  let V := S.domain s W ∩ {q | Beyond a s (S.t q)}
  have z {x} (h : x ∈ V) : x ∈ O := (S.domain_sub _ _ h.1).1
  have e : V ⊆ D.U := by
    refine D.enlarge loc maximal ((S.open_domain _ openW).inter (beyond_open S a s))
      (fun _ h => D.cross (fun _ r => r.2) h.1 h.2) v
      (fun q h => hv q (z h)) ?_ ?_
    · intro q hq h
      have eq : s = a := by simpa [h,mem_uIcc] using Beyond.between hq.2
      exact (h0 q (z hq) (h.trans eq.symm)).trans
        (congrFun (show g = d from ite_eq_left eq) q)
    intro x hx hy
    have k : S.shadow s x ⊆ D.U := (S.shorter (Beyond.between hy.2)).trans (D.down x hx)
    have r : S.shadow s x ⊆ O := fun _ hl => (hy.1 hl).1
    refine cmp.global (a:=s) (fun _ h => D.near (k h)) (fun y h =>
      (hO.eventually_mem (r h)).mono (fun _ h' => hv _ h')) (fun _ _ => trivial) ?_
    intro y ty e
    rw [h0 y (r ty) e]
    by_cases E : s = a
    · rw [show g = d from ite_eq_left E]
      exact D.data _ (k ty) (e.trans E)
    rw [show g = D.field from ite_eq_right E]
  exact e ⟨incl,ht⟩

theorem maximal_global (loc : GermLocal P) (cmp : LocalComparison S P P (fun _ => True))
    (sol : LocalExistence S P a d) (maximal : ∀ E : Development S P a d, E.U ⊆ D.U)
    (p : M) : p ∈ D.U := by
  by_contra hn
  obtain ⟨z,⟨hz,out⟩,m⟩ :=
    ((S.compact a p).inter_right D.opened.isClosed_compl).exists_isMinOn
      ⟨p,S.self _ _,hn⟩
      (show Continuous (fun q => |S.t q-a|) from (S.time.sub continuous_const).abs).continuousOn
  obtain ⟨W,hw,he⟩ := sol z
  obtain ⟨δ,hδ,sub⟩ := S.narrow hw
  by_cases e : S.t z = a
  · exact out (restart loc cmp maximal (Or.inl rfl : Beyond a a (S.t z))
      (he a (sub a (by simpa [e]))) (fun _ _ _ => Or.inl rfl))
  obtain ⟨s,l,near,earlier⟩ := closer e hδ
  refine out (restart loc cmp maximal (Or.inr l : Beyond a s (S.t z))
    (he s (sub s near)) (fun q hq eq => Or.inr ?_))
  by_contra bad
  have k := S.nested hz (S.shorter (Beyond.between (Or.inr l : Beyond a s (S.t z))) hq)
  have b : |S.t z-a| ≤ |S.t q-a| := m (show q ∈ _ ∩ D.Uᶜ from ⟨k,bad⟩)
  rw [eq] at b
  exact b.not_gt earlier

def Initial (S : Slicing M) (P : Law M Y) (a : ℝ) (d u : M → Y) :=
  (∀ p, P p u) ∧ ∀ p, S.t p = a → u p = d p

theorem cauchy (loc : GermLocal P) (cmp : LocalComparison S P P (fun _ => True))
    (sol : LocalExistence S P a d) : ∃! u, Initial S P a d u := by
  obtain ⟨D,maxD⟩ := Development.maximal loc cmp a d
  have h := maximal_global loc cmp sol maxD
  refine ⟨D.field,⟨fun p => D.solves p (h p),fun p => D.data p (h p)⟩,fun u hu => ?_⟩
  funext p
  exact cmp.global (a:=a) (fun _ _ => Eventually.of_forall hu.1)
    (fun q _ => D.near (h q)) (fun _ _ => trivial) fun q _ e =>
      (hu.2 q e).trans (D.data q (h q) e).symm

end
end Theory.CauchyEvolution
