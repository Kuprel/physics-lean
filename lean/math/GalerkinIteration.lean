import math.IteratedUniform
import math.GalerkinWindows

/-!
# Changing a completed generator

Allow each approximating law to be a separate limit on the test
domain. No bound common to their finite approximations is required.
In particular the approximants need not preserve the test domain.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Set Topology

variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {T : ℝ → Module.End ℂ D} (p : System T)

include p in
theorem System.completed : CompleteLaw (fun s v => (T s v).val) := by
  refine ⟨p.dense,fun _ _ _ h g b c e => Weak.unique (B := T) h g p.tests b c e,?_⟩
  exact fun s x => ⟨p.motion s x,p.initial s x,p.weak s x,p.short s x⟩

theorem System.completed_evolve (s u : ℝ) (x : H) :
    p.completed.evolve s u x = p.evolve s u x :=
  congrFun (p.identify s (ψ := p.completed.motion s x)
    (p.completed.solves s x) (p.completed.bounded s x) (p.completed.initial s x)) u

variable {A : I → J → ℝ → Module.End ℂ D} {B : I → ℝ → D → H}
  {F : ℝ → D → H} {l : Filter I} {r : Filter J} [r.NeBot]

omit [CompleteSpace H] [r.NeBot] in
theorem Joint.iterate (a : ∀ i, Joint r (A i) (B i))
    (h : ∀ s v, Tendsto (fun z : I × ℝ => B z.1 z.2 v) (l ×ˢ 𝓝 s) (𝓝 (F s v))) :
    Joint (l.curry r) (fun z : I × J => A z.1 z.2) F := by
  intro s v
  exact IteratedUniform.joint (l := l) (r := r) (t := s) (v := F s v)
    (A := fun i j t => (A i j t v).val)
    (B := fun i t => B i t v) (fun i t => a i t v) (h s v)

omit [r.NeBot] in
theorem CompleteLaw.sample_time (u : CompleteLaw F) {G : J → ℝ → Module.End ℂ D}
    (a : Joint r G F) (b : ∀ i, System (G i)) (z : ℝ × ℝ × H) :
    Tendsto (fun j => (b j).evolve z.1 z.2.1 z.2.2) r (𝓝 (u.evolve z.1 z.2.1 z.2.2)) :=
  (u.compact_windows a b (isCompact_singleton (x := z))).tendsto_at (mem_singleton _)

theorem CompleteLaw.iterated_windows (u : CompleteLaw F)
    (q : ∀ i, CompleteLaw (B i)) (a : ∀ i, Joint r (A i) (B i))
    (b : ∀ i j, System (A i j))
    (h : ∀ s v, Tendsto (fun z : I × ℝ => B z.1 z.2 v) (l ×ˢ 𝓝 s) (𝓝 (F s v)))
    {C : Set (ℝ × ℝ × H)} (k : IsCompact C) :
    TendstoUniformlyOn (fun i z => (q i).evolve z.1 z.2.1 z.2.2)
      (fun z => u.evolve z.1 z.2.1 z.2.2) l C := by
  have j := Joint.iterate (A := A) (B := B) (F := F) (l := l) (r := r) a h
  have v := u.compact_windows (A := fun z : I × J => A z.1 z.2) j (fun z => b z.1 z.2) k
  exact IteratedUniform.uniform (I := I) (J := J) (E := H) (X := ℝ × ℝ × H)
    (l := l) (r := r) (S := C)
    (B := fun i z => (q i).evolve z.1 z.2.1 z.2.2)
    (f := fun z => u.evolve z.1 z.2.1 z.2.2)
    (A := fun i j z => (b i j).evolve z.1 z.2.1 z.2.2)
    v (fun i => (q i).sample_time (G := A i) (a i) (b i))

end
end Theory.Galerkin
