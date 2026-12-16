import FromAxioms.BitSectors

/-!
# A single omitted outcome and a compact family of settings

Score a test by adding its probabilities on two proposed sure-yes
states and subtracting its probability on a sure-no state. If the
score can approach two, one setting must attain two. For a rotated
one-level readout this forces the two states to coincide.
-/
namespace FromAxioms.RotatedReadout
noncomputable section
open Set SourceNode ModelOperations BitTestLimits

variable {V W D : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : Operations V) (R : Operations W)

def score (x y z : W) : Module.Dual ℝ W →ₗ[ℝ] ℝ :=
  LinearMap.applyₗ x + LinearMap.applyₗ y - LinearMap.applyₗ z

theorem maximize [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (u : Module.Dual ℝ W) (unit : ∀ x ∈ R.states, u x = 1)
    (test : D → Module.Dual ℝ W) (cont : ∀ x ∈ R.states, Continuous fun d => test d x)
    (menu : R.effects ⊆ convexHull ℝ (insert 0 (insert u (range test)))) (h12 : A12 R)
    {x y z : W} (hx : x ∈ R.states) (hy : y ∈ R.states) (hz : z ∈ R.states)
    {e : Module.Dual ℝ W} (valid : MapsTo e R.states (Icc 0 1))
    (ex : e x = 1) (ey : e y = 1) (ez : e z = 0) :
    ∃ d, 2 ≤ score x y z (test d) := by
  obtain ⟨d,_,best⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (((cont x hx).add (cont y hy)).sub (cont z hz)).continuousOn
  let b := max 1 (score x y z (test d))
  have bound : R.effects ⊆ {f | score x y z f ≤ b} := by
    refine menu.trans (convexHull_min ?_ (convex_halfSpace_le (score x y z).isLinear b))
    rintro f (rfl|eq|⟨c,rfl⟩)
    · exact (map_zero (score x y z)).le.trans (zero_le_one.trans (le_max_left _ _))
    · subst f
      change u x + u y - u z ≤ b
      rw [unit x hx,unit y hy,unit z hz,add_sub_cancel_right]
      exact le_max_left _ _
    · have h : score x y z (test c) ≤ score x y z (test d) := best (mem_univ c)
      exact h.trans (le_max_right _ _)
  refine ⟨d,?_⟩
  by_contra! lt
  have pos : b < 2 := max_lt (by norm_num) lt
  obtain ⟨f,hf,close⟩ := h12.approx e valid ((2-b)/4) (by linarith)
  have h : f x + f y - f z ≤ b := bound hf
  have X := (abs_lt.mp (close x hx)).1
  have Y := (abs_lt.mp (close y hy)).1
  have Z := (abs_lt.mp (close z hz)).2
  linarith


/-- A10 supplies compactness in the observable representation. A12
may approximate the affine rule by different mixtures at each accuracy.
No limit-closure of tests or transitivity on pure states is used. -/
theorem unique {X G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Group G] (ρ : G →* (X →L[ℝ] X)) {K : Set X}
    (geometry : Symmetries.FiniteShape K) (stable : ∀ g, ρ g '' K = K)
    (a10 : A10 ρ) (a12 : A12 R) (single : L.states.Subsingleton)
    (p : Module.Dual ℝ W) (hp : p ∈ R.effects) (j : V →ₗ[ℝ] W) (a15 : A15 L R p j)
    (C : W →ₗ[ℝ] ℝ × X) (cal : C '' R.states = (fun v => ((1:ℝ),v)) '' K)
    (u : Module.Dual ℝ W) (unit : ∀ x ∈ R.states, u x = 1)
    (gate : range ρ → Module.End ℝ W)
    (allowed : ∀ d, gate d ∈ R.changes) (inj : ∀ d, InjOn (gate d) R.states)
    (cont : ∀ x ∈ R.states, Continuous fun d => p (gate d x))
    (menu : R.effects ⊆ convexHull ℝ
      (insert 0 (insert u (range fun d => u - p.comp (gate d))))) :
    BitAxioms.SureYesIsUnique K := by
  let _ : CompactSpace (ObservableControls.realized ρ stable) :=
    ObservableControls.compact ρ stable geometry a10
  let _ : CompactSpace (range ρ) := (ObservableControls.identification ρ stable).symm.compactSpace
  let _ : Nonempty (range ρ) := ⟨⟨_,mem_range_self 1⟩⟩
  rintro f r prob ⟨z,hz,no⟩ x hx y hy yes also
  let a : X →ᵃ[ℝ] ℝ := f.toLinearMap.toAffineMap + AffineMap.const ℝ X r
  let e := homogenize C a
  have read : ∀ {w v}, C w = (1,v) → e w = f v + r := fun h => evaluate C a h
  have valid : MapsTo e R.states (Icc 0 1) := by
    intro w hw
    obtain ⟨v,hv,h⟩ := cal.subset (mem_image_of_mem _ hw)
    rw [read h.symm]
    exact prob _ hv
  obtain ⟨b,hb,eb⟩ := cal.symm.subset (mem_image_of_mem _ hx)
  obtain ⟨c,hc,ec⟩ := cal.symm.subset (mem_image_of_mem _ hy)
  obtain ⟨w,hw,ew⟩ := cal.symm.subset (mem_image_of_mem _ hz)
  obtain ⟨d,hd⟩ := maximize R u unit (fun d => u - p.comp (gate d))
    (fun x h => continuous_const.sub (cont x h)) menu a12 hb hc hw valid
    ((read eb).trans yes) ((read ec).trans also) ((read ew).trans no)
  have stay : MapsTo (gate d) R.states R.states :=
    fun _ h => (R.onto _ (allowed d)).subset (mem_image_of_mem _ h)
  change 2 ≤ u b - p (gate d b) + (u c - p (gate d c)) - (u w - p (gate d w)) at hd
  rw [unit _ hb,unit _ hc,unit _ hw] at hd
  have b0 := (R.valid _ hp (stay hb)).1
  have c0 := (R.valid _ hp (stay hc)).1
  have w1 := (R.valid _ hp (stay hw)).2
  have face := single.image j
  rw [a15.2] at face
  have eq := inj d hb hc (face ⟨stay hb,by linarith⟩ ⟨stay hc,by linarith⟩)
  exact congrArg Prod.snd (eb.symm.trans ((congrArg C eq).trans ec))

end
end FromAxioms.RotatedReadout
