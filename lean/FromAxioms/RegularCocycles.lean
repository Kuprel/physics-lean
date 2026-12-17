import FromAxioms.CutPropagation
import FromAxioms.ConeReflection

/-!
# Regular cocycles from relative modular theory at one cut

Use relative modular spectral laws at individual cuts and translation
energies for the two complementary vectors. The final corollary gives
a sufficient condition using a strip of Laplace amplitudes.
The proof derives all six finite pairs of logarithmic moments, all
three translation moments and the two data processing inequalities.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory Filter
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : ℝ → VonNeumannAlgebra H} {A : Motion H} {a x : H} {h : ℝ}

theorem reverse_inclusion {M L : VonNeumannAlgebra H} (i : M ≤ L) :
    L.commutant ≤ M.commutant := fun _ hb =>
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ ht =>
    VonNeumannAlgebra.mem_commutant_iff.mp hb _ (i ht)

/-- An alternative strip criterion. For a bounded preparation
with differentiable orbit, take the natural-cone representative at l.
The last field needs a first moment only at time zero. -/
structure Spatial (A : Motion H) (N : ℝ → VonNeumannAlgebra H) (a : H) where
  powers : ∀ t x, ‖x‖ = 1 → Factors A (N t) a x t
  inverse : ∀ (x : H) (h : ‖x‖ = 1) s y, (powers 0 x h).V s
    (A.about 0 s ((powers 0 x h).V (-s) y)) = A.about 0 s y
  purify : ∀ l (y : States H), (∃ B : (N l).toStarSubalgebra, y.val = B.val a) →
    Differentiable ℝ (fun t => A.Z t y.val) → ∀ e, Energy A.Z y.val e →
    ∃ w : States H, Same (N l).commutant w.val y.val ∧
      Nonempty (Reflection (N l) a w.val) ∧
      Nonempty (Orbit A.Z (fun s => (powers 0 w.val w.property).V s w.val))

structure Inclusion (A : Motion H) (N : ℝ → VonNeumannAlgebra H) (a : H) : Prop where
  unit : ‖a‖ = 1
  inc : Monotone (fun t => (N t).toStarSubalgebra)
  cyc : ∀ t, Cyclic (N t).toStarSubalgebra a
  opp : ∀ t, Cyclic (N t).commutant.toStarSubalgebra a
  back : A.Backward (N 0)
  fixed : ∀ s, A.M s a = a
  left : ∀ s, carries (A.M s) (N 0) (N 0)
  right : ∀ s, carries (A.M s) (N 0).commutant (N 0).commutant

/-- Only the factors for the six vectors and cuts used in the proof are needed. -/
theorem regular_of_factors (p : Factors A (N 0) a x 0) (q : Factors A (N (-h)) a x (-h))
    (c : Inclusion A N a)
    (hh : 0 ≤ h) (hx : ‖x‖ = 1) (r : FiniteAt (N (-h)) a x)
    (l : FiniteAt (N (-h)).commutant a x)
    {E : ℝ} (e : Energy A.Z x E)
    (obtainable : ∀ s, Nonempty (Factors A (N 0) a (p.U s x) 0) ∧
      Nonempty (Factors A (N 0) a (p.V s x) 0) ∧
      Nonempty (Factors A (N (-h)) a (p.U s x) (-h)) ∧
      Nonempty (Factors A (N h) a (p.V s x) h))
    (en : ∀ s, (∃ f, Energy A.Z (p.U s x) f) ∧
      ∃ g, Energy A.Z (p.V s x) g) :
    Nonempty (Motion.Regular A x (fun t => relative (N t) a x)
      (fun t => relative (N t).commutant a x) h) := by
  have i : N (-h) ≤ N 0 := c.inc (neg_nonpos.mpr hh)
  have j : N 0 ≤ N h := c.inc hh
  have d := r.shrink c.unit hx (c.cyc 0) i
  obtain ⟨_,m⟩ := q.at_cut r l e 0
  have k := p.complete_left d m
  refine ⟨⟨_,e,(p.split d k).cocycles,(q.split r l).cocycles,.of_forall fun s => ?_⟩⟩
  obtain ⟨⟨_,f⟩,⟨_,g⟩⟩ := en s
  have u := p.localU s
  have v := p.localV s
  have u' : actsIn (p.U s) (N (-h)).commutant := reverse_inclusion i u
  have v' : actsIn (p.V s) (N h) := j v
  let y := p.U s x
  let z := p.V s x
  have dy : FiniteAt (N 0) a y := (d.move c.unit hx (c.cyc 0) (c.left s)
    (c.fixed s)).congr (c.cyc 0) (p.moved s).1.symm
  have lz : FiniteAt (N 0).commutant a z := by
    apply (k.move c.unit hx (c.opp 0) (c.right s) (c.fixed s)).congr (c.opp 0)
    rw [VonNeumannAlgebra.commutant_commutant]
    exact (p.moved s).2.symm
  have ly : FiniteAt (N 0).commutant a y := by
    apply k.congr (c.opp 0)
    rw [VonNeumannAlgebra.commutant_commutant]
    exact u.same x
  have dz : FiniteAt (N 0) a z := d.congr (c.cyc 0) (v.agree x)
  have ly' : FiniteAt (N (-h)).commutant a y := by
    apply l.congr (c.opp (-h))
    rw [VonNeumannAlgebra.commutant_commutant]
    exact u'.same x
  have dz' : FiniteAt (N h) a z := (d.shrink c.unit hx (c.cyc h) j).congr
    (c.cyc h) (v'.agree x)
  obtain ⟨⟨B⟩,⟨C⟩,⟨F⟩,⟨G⟩⟩ := obtainable s
  obtain ⟨_,ey⟩ := B.at_cut dy ly f (-h)
  obtain ⟨_,ez⟩ := C.at_cut dz lz g h
  have dy' := F.complete_right ly' ey
  have lz' := G.complete_left dz' ez
  refine ⟨⟨u.commutes v,actsIn.future c.back u v,_,_,f,g,
    fun t => relative (N t) a y,fun t => relative (N t).commutant a z,
    ?_,?_,?_,?_,relative_anti i dy' dy,relative_anti (reverse_inclusion j) lz' lz⟩⟩
  · have a₀ := (B.split dy ly).cocycles
    unfold y at a₀
    rw [u.preserve (c.opp 0) x] at a₀
    exact a₀
  · have a₁ := (F.split dy' ly').cocycles
    unfold y at a₁
    rw [u'.preserve (c.opp (-h)) x] at a₁
    exact a₁
  · have a₀ := (C.split dz lz).cocycles
    unfold z at a₀
    rw [v.preserve (c.cyc 0) x] at a₀
    exact a₀
  have a₁ := (G.split dz' lz').cocycles
  unfold z at a₁
  rw [v'.preserve (c.cyc h) x] at a₁
  exact a₁

theorem regular_of_energies (powers : ∀ t x, ‖x‖ = 1 → Factors A (N t) a x t) (c : Inclusion A N a)
    (hh : 0 ≤ h) (hx : ‖x‖ = 1) (r : FiniteAt (N (-h)) a x)
    (l : FiniteAt (N (-h)).commutant a x)
    {E : ℝ} (e : Energy A.Z x E)
    (en : ∀ s, (∃ f, Energy A.Z ((powers 0 x hx).U s x) f) ∧
      ∃ g, Energy A.Z ((powers 0 x hx).V s x) g) :
    Nonempty (Motion.Regular A x (fun t => relative (N t) a x)
      (fun t => relative (N t).commutant a x) h) := by
  refine regular_of_factors (powers 0 x hx) (powers (-h) x hx) c hh hx r l e ?_ en
  intro s
  let p := powers 0 x hx
  have hy := ((p.U s).norm_map x).trans hx
  have hz := ((p.V s).norm_map x).trans hx
  exact ⟨⟨powers 0 _ hy⟩,⟨powers 0 _ hz⟩,⟨powers (-h) _ hy⟩,⟨powers h _ hz⟩⟩

theorem Spatial.regular (b : Spatial A N a) (c : Inclusion A N a)
    (hh : 0 ≤ h) (hx : ‖x‖ = 1) (r : FiniteAt (N (-h)) a x)
    (l : FiniteAt (N (-h)).commutant a x)
    (strip : Orbit A.Z (fun s => (b.powers 0 x hx).V s x)) :
    Nonempty (Motion.Regular A x (fun t => relative (N t) a x)
      (fun t => relative (N t).commutant a x) h) := by
  obtain ⟨⟨_,e⟩,en⟩ := (b.powers 0 x hx).energies (b.inverse x hx) strip
  exact regular_of_energies b.powers c hh hx r l e en

end
end FromAxioms.RelativeGraph
