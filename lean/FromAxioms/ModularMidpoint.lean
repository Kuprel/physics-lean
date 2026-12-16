import FromAxioms.CutBalance

/-!
# Comparing the relative entropies of three null cuts

Use both complementary cocycles at the middle cut. Their product is
the vacuum boost on the original vector. Its translation energy goes
to zero at early boost times. The left and right purifications yield
opposite bounds on the two entropy increments. Adding those bounds
before taking the limit avoids a derivative or convergence assumption
on either purification separately.

The proof uses the energy and entropy identities of Faulkner,
arXiv:2611.11920. We work with finite moments and unitary cocycles.
-/
namespace FromAxioms.CutEntropy.Motion
open Filter Topology Real
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Motion H} {x : H} {h s E : ℝ} {D C : ℝ → ℝ}

/-- The two purified states need only be tested on opposite halves
of the interval. The right unitary preserves the left state at -h
and 0. The left unitary preserves the right state at 0 and h.
The other two inequalities are data processing at nested cuts. -/
structure Pair (B : A.Cocycles x 0 (D 0) (C 0)) (h s : ℝ) where
  commute : Function.Commute (B.U s) (B.V s)
  future : ∀ t, 0 ≤ t → Function.Commute (shift (A.Z t) (B.U s)) (B.V s)
  F : ℝ
  G : ℝ
  first : Energy A.Z (B.U s x) F
  second : Energy A.Z (B.V s x) G
  R : ℝ → ℝ
  L : ℝ → ℝ
  u0 : A.Cocycles (B.U s x) 0 (R 0) (C 0)
  u1 : A.Cocycles (B.U s x) (-h) (R (-h)) (C (-h))
  v0 : A.Cocycles (B.V s x) 0 (D 0) (L 0)
  v1 : A.Cocycles (B.V s x) h (D h) (L h)
  shrink : R 0 ≤ R (-h)
  grow : L 0 ≤ L h

variable {B : A.Cocycles x 0 (D 0) (C 0)}

theorem Pair.total (P : Pair (D:=D) (C:=C) B h s) (e : Energy A.Z x E) :
    P.F+P.G = E*scale s + E := by
  have eq : B.U s (B.V s x) = A.M s x := (B.product s).symm.trans (A.at_zero x s)
  exact e.add P.first P.second (by rw [eq];exact A.scale_energy e s)
    A.origin P.commute P.future

theorem Pair.compare (P : Pair (D:=D) (C:=C) B h s) (e : Energy A.Z x E)
    (left : A.Cocycles x (-h) (D (-h)) (C (-h))) :
    2*D 0 - D (-h) - D h ≤ E * scale s * (2*π*h) := by
  have hu := balance P.first P.u0 P.u1
  have hv := balance P.second P.v0 P.v1
  have a := balance e B left
  have sum := congrArg (fun z : ℝ => z * (2*π*h)) (P.total e)
  linarith only [hu,hv,a,sum,P.shrink,P.grow]

structure Regular (A : Motion H) (x : H) (D C : ℝ → ℝ) (h : ℝ) where
  E : ℝ
  moment : Energy A.Z x E
  middle : A.Cocycles x 0 (D 0) (C 0)
  left : A.Cocycles x (-h) (D (-h)) (C (-h))
  pairs : ∀ᶠ s in atBot, Nonempty (Pair (D:=D) (C:=C) middle h s)

theorem Regular.midpoint (B : Regular A x D C h) : 2*D 0 ≤ D (-h) + D h := by
  have ht : Tendsto scale atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (show 0 < 2*π by positivity))
  have hl := (ht.const_mul B.E).mul_const (2*π*h)
  rw [mul_zero,zero_mul] at hl
  have hb : 2*D 0 - D (-h) - D h ≤ 0 :=
    ge_of_tendsto hl (B.pairs.mono fun s p => p.elim fun P => P.compare B.moment B.left)
  linarith

end
end FromAxioms.CutEntropy.Motion
