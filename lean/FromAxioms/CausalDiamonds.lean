import FromAxioms.CauchyFront

/-!
# Compact diamonds imply a closed causal relation

A point in the closure of the causal relation can be sandwiched between
any timelike predecessor of its first event and any timelike successor
of its second event. Move the successor back, then move the predecessor
forward. Each limit takes place in one fixed compact causal diamond.
-/
namespace FromAxioms.CauchyFront
open Set Filter Topology
noncomputable section

structure Diamonds (M : Type*) [TopologicalSpace M] where
  J : M → M → Prop
  I : M → M → Prop
  compact : ∀ p q, IsCompact {x | J p x ∧ J x q}
  future : ∀ p, IsOpen {q | I p q}
  past : ∀ q, IsOpen {p | I p q}
  refl : ∀ p, J p p
  causal : ∀ {p q}, I p q → J p q
  push : ∀ {p q r}, J p q → I q r → I p r
  pull : ∀ {p q r}, I p q → J q r → I p r
  line : M → ℝ → M
  base : ∀ p, line p 0 = p
  cont : ∀ p, Continuous (line p)
  timelike : ∀ p, ∀ {s t}, s < t → I (line p s) (line p t)

namespace Diamonds
variable {M : Type*} [TopologicalSpace M] (D : Diamonds M)

theorem sandwich {p q : M} (h : (p,q) ∈ closure {z : M × M | D.J z.1 z.2})
    {a b : M} (ha : D.I a p) (hb : D.I q b) : D.J a b := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ := mem_closure_iff.mp h _
    ((D.future a).prod (D.past b)) ⟨ha,hb⟩
  exact D.causal (D.pull hx (D.causal (D.push hxy hy)))

theorem closed [T2Space M] : IsClosed {z : M × M | D.J z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨p,q⟩ h
  have first (a : M) (ha : D.I a p) : D.J a q := by
    have he : Tendsto (D.line q) (𝓝[>] 0) (𝓝 q) := by
      simpa only [D.base] using ((D.cont q).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    have hq : q ∈ {x | D.J a x ∧ D.J x (D.line q 1)} := by
      apply (D.compact a (D.line q 1)).isClosed.mem_of_tendsto he
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      have e := D.timelike q ht.1
      rw [D.base] at e
      exact ⟨D.sandwich h ha e,D.causal (D.timelike q ht.2)⟩
    exact hq.1
  have he : Tendsto (D.line p) (𝓝[<] 0) (𝓝 p) := by
    simpa only [D.base] using ((D.cont p).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Iio 0))
  have hp : p ∈ {x | D.J (D.line p (-1)) x ∧ D.J x q} := by
    apply (D.compact (D.line p (-1)) q).isClosed.mem_of_tendsto he
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with t ht
    have e := D.timelike p ht.2
    rw [D.base] at e
    exact ⟨D.causal (D.timelike p ht.1),first _ e⟩
  exact hp.2
end Diamonds
end
end FromAxioms.CauchyFront
