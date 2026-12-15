import FromAxioms.SpinTopology

/-!
# The double cover of the proper orthochronous Poincaré group

A motion acts on events by x ↦ a + Λx. The lift retains a and replaces
Λ by either spinor representing it. Both groups have the product topology
and the semidirect product law. The projection is a covering map.
-/

namespace FromAxioms.SpinPoincare
open SpinFrame Wigner Matrix Topology
noncomputable section

variable {G : Type} [Group G]

@[ext] structure Motion (L : G →* Frame) where
  shift : Four
  linear : G

variable {L : G →* Frame}

instance : Group (Motion L) where
  one := ⟨0,1⟩
  mul g h := ⟨g.shift + L g.linear *ᵥ h.shift,g.linear*h.linear⟩
  inv g := ⟨-(L g.linear⁻¹ *ᵥ g.shift),g.linear⁻¹⟩
  one_mul g := by
    refine Motion.ext ?_ (one_mul g.linear)
    change 0 + L 1 *ᵥ g.shift = g.shift
    rw [map_one,one_mulVec,zero_add]
  mul_one g := by
    refine Motion.ext ?_ (mul_one g.linear)
    change g.shift + L g.linear *ᵥ 0 = g.shift
    rw [mulVec_zero,add_zero]
  mul_assoc g h k := by
    refine Motion.ext ?_ (mul_assoc g.linear h.linear k.linear)
    change (g.shift + L g.linear *ᵥ h.shift) + L (g.linear*h.linear) *ᵥ k.shift =
      g.shift + L g.linear *ᵥ (h.shift + L h.linear *ᵥ k.shift)
    rw [map_mul,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]
  inv_mul_cancel g := Motion.ext (neg_add_cancel (L g.linear⁻¹ *ᵥ g.shift)) (inv_mul_cancel g.linear)

def event (g : Motion L) (x : Four) : Four := g.shift + L g.linear *ᵥ x

theorem event_mul (g h : Motion L) (x : Four) : event (g*h) x = event g (event h x) := by
  change (g.shift + L g.linear *ᵥ h.shift) + L (g.linear*h.linear) *ᵥ x = _
  rw [event,event,Matrix.mulVec_add,Matrix.mulVec_mulVec,map_mul,add_assoc]

section Topology
variable [TopologicalSpace G]

instance : TopologicalSpace (Motion L) :=
  TopologicalSpace.induced (fun g => (g.shift,g.linear)) inferInstance

def coordinates (L : G →* Frame) : Motion L ≃ₜ Four × G where
  toFun g := (g.shift,g.linear)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [T2Space G] : T2Space (Motion L) := (coordinates L).isEmbedding.t2Space

theorem topological [IsTopologicalGroup G] (c : Continuous L) :
    IsTopologicalGroup (Motion L) := by
  have a : Continuous (@Motion.shift G _ L) := continuous_fst.comp (coordinates L).continuous
  have f : Continuous (@Motion.linear G _ L) := continuous_snd.comp (coordinates L).continuous
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    exact ((a.comp continuous_fst).add
      ((c.comp (f.comp continuous_fst)).matrix_mulVec (a.comp continuous_snd))).prodMk
      ((f.comp continuous_fst).mul (f.comp continuous_snd))
  · apply continuous_induced_rng.mpr
    exact ((c.comp f.inv).matrix_mulVec a).neg.prodMk f.inv

end Topology

def realFrames : Helicity.properFrames →* Frame where
  toFun g := toMatrix g.1
  map_one' := rfl
  map_mul' _ _ := rfl

def spinFrames : Spinor →* Frame := realFrames.comp project

abbrev Ordinary := Motion realFrames
abbrev Lifted := Motion spinFrames

theorem real_continuous : Continuous realFrames :=
  Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)

instance ordinary_group : IsTopologicalGroup Ordinary := topological real_continuous
instance lifted_group : IsTopologicalGroup Lifted := topological SpinTopology.continuous_matrix

theorem faithful {g h : Ordinary} (e : ∀ x, event g x = event h x) : g = h := by
  have a : g.shift = h.shift := by simpa [event] using e 0
  apply Motion.ext a
  apply Subtype.ext
  apply toMatrix_injective
  apply Matrix.mulVec_injective
  funext x
  have eq := e x
  rw [event,event,a,add_right_inj] at eq
  exact eq

def projection : Lifted →* Ordinary where
  toFun g := ⟨g.shift, project g.linear⟩
  map_one' := Motion.ext rfl (map_one project)
  map_mul' g h := Motion.ext rfl (map_mul project g.linear h.linear)

theorem same_event (g : Lifted) (x : Four) : event (projection g) x = event g x := rfl

def other (g : Lifted) : Lifted := ⟨g.shift,-g.linear⟩

theorem two_lifts (g : Ordinary) :
    ∃ u : Lifted, u ≠ other u ∧ ∀ v, projection v = g ↔ v = u ∨ v = other u := by
  obtain ⟨A,hA⟩ := SpinLift.onto g.linear
  refine ⟨⟨g.shift,A⟩,fun e => SpinLift.distinct A (congrArg Motion.linear e),?_⟩
  intro v
  constructor
  · intro e
    have a : v.shift = g.shift := congrArg Motion.shift e
    have b : project v.linear = g.linear := congrArg Motion.linear e
    rcases (fiber v.linear A).mp (b.trans hA.symm) with pos|neg
    · exact Or.inl (Motion.ext a pos)
    · exact Or.inr (Motion.ext a neg)
  · rintro (rfl|rfl)
    · exact Motion.ext rfl hA
    · exact Motion.ext rfl ((project_neg A).trans hA)

theorem onto : Function.Surjective projection := by
  intro g
  obtain ⟨u,_,h⟩ := two_lifts g
  exact ⟨u,(h u).mpr (.inl rfl)⟩

theorem covering : IsCoveringMap projection := by
  have c : Continuous projection := (coordinates realFrames).symm.continuous.comp
    ((continuous_id.prodMap SpinTopology.continuous_project).comp (coordinates spinFrames).continuous)
  have o : IsOpenMap projection := (coordinates realFrames).symm.isOpenMap.comp
    ((IsOpenMap.id.prodMap SpinTopology.open_map).comp (coordinates spinFrames).isOpenMap)
  obtain ⟨u,_,h⟩ := two_lifts 1
  have f : (projection.ker : Set Lifted).Finite := by
    refine (Set.finite_singleton (other u) |>.insert u).subset ?_
    exact fun v hv => (h v).mp hv
  have q := o.isQuotientMap c onto
  exact (q.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom f.isDiscrete).isCoveringMap

end
end FromAxioms.SpinPoincare
