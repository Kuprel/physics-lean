import math.GlobalClock

/-!
# Untimed experiments with many distinct events on a clock slice

Lift a clock experiment along an arbitrary surjection. The local response
ranges, not the number of times each response occurs, enter the old
clock theorem. Labels in the same fiber remain distinct.
-/

namespace Theory.JacobiEvolution.Coupled.Atlas
noncomputable section
open Set
open scoped Matrix.Norms.Operator

variable {E C I : Type*} {m : ℕ} (L : Atlas m C I) (f : E → C)

def pull : Atlas m E I where
  region i := f ⁻¹' L.region i
  axis := L.axis
  observe i e := L.observe i ⟨f e.val,e.property⟩

variable {L f} {x y : C} {t : ℝ} {o : E}

theorem Covers.pull (cover : L.Covers) (f : E → C) : (L.pull f).Covers :=
  fun x => cover (f x)

theorem Route.lift (d : L.Route x y t) (cover : L.Covers) (all : Function.Surjective f) :
    ∀ a b : E, f a = x → f b = y → ∃ u, (L.pull f).Route a b u := by
  induction d with
  | stay x =>
    intro a b ha hb
    obtain ⟨i,e⟩ := cover x
    exact ⟨_,Route.step i ⟨a,show f a ∈ L.region i from ha.symm ▸ e⟩
      ⟨b,show f b ∈ L.region i from hb.symm ▸ e⟩⟩
  | step i x y =>
    intro a b ha hb
    exact ⟨_,Route.step i ⟨a,show f a ∈ L.region i from ha.symm ▸ x.property⟩
      ⟨b,show f b ∈ L.region i from hb.symm ▸ y.property⟩⟩
  | @join _ z _ _ _ _ _ left right =>
    intro a b ha hb
    obtain ⟨c,hc⟩ := all z
    obtain ⟨_,l⟩ := left a c ha hc
    obtain ⟨_,r⟩ := right c b hc hb
    exact ⟨_,l.join r⟩

theorem Connected.pull (c : L.Connected (f o)) (cover : L.Covers)
    (all : Function.Surjective f) : (L.pull f).Connected o := by
  intro e
  obtain ⟨_,d⟩ := c (f e)
  exact d.lift cover all _ _ rfl rfl

variable [NeZero m]

theorem Realizes.pull {F : Tidal m} {T : C → ℝ} (a : L.Realizes F T)
    (all : Function.Surjective f) : (L.pull f).Realizes F (T ∘ f) := by
  intro i
  obtain ⟨b,h⟩ := a i
  let g : (L.pull f).region i → L.region i := fun e => ⟨f e.val,e.property⟩
  have onto : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := all x
    exact ⟨⟨y,hx⟩,rfl⟩
  have e : range (fun x : (L.pull f).region i => (T ∘ f) x.val - b) =
      range (fun x : L.region i => T x.val - b) :=
    onto.range_comp (fun x : L.region i => T x.val - b)
  refine ⟨b,⟨?_,?_,?_,?_,fun x => h.data (g x)⟩⟩
  · rw [e]; exact h.domain
  · rw [e]; exact h.interval
  · rw [e]; exact h.launch
  · rw [e]; exact h.chart

theorem complete_on (F : Tidal m) (r : Fin m) {T : E → ℝ} (all : Function.Surjective T)
    (z : T o = 0) : ∃ L : Atlas m E ℝ, L.Covers ∧ L.Connected o ∧ L.Realizes F T ∧
      L.Consistent o ∧ L.integrate o = T := by
  obtain ⟨L,cov,c,f,_⟩ := complete_cover r F
  have k : (L.pull T).Connected o := Connected.pull (by rw [z]; exact c) cov all
  have a : (L.pull T).Realizes F T := f.pull all
  exact ⟨_,cov.pull T,k,a,a.consistent k z,(a.agrees.unique k z).symm⟩

/-- A given candidate force requires no existential extension test. -/
theorem realizes_iff {F : Tidal m} (c : L.Connected x) :
    L.Realizes F (L.integrate x) ↔
    L.Closed x ∧ (∀ i, Test (L.axis i) (L.observe i)) ∧
      ∀ i (e : L.region i), F.K (L.integrate x e.val) = L.localForce i (L.clock i e) := by
  constructor
  · intro a
    refine ⟨a.agrees.closed x,?_,a.force_eq⟩
    intro i
    obtain ⟨_,h⟩ := a i
    exact h.test
  · rintro ⟨loop,tests,law⟩ i
    obtain ⟨a,ha⟩ := (tests i).launch
    let b := L.integrate x a.val
    have off (e : L.region i) : L.integrate x e.val - b = L.clock i e := by
      rw [show b = L.integrate x a.val from rfl,agrees c loop i a e,
        show L.clock i a = 0 from ha,sub_zero]
    refine ⟨b,?_⟩
    rw [show (fun e : L.region i => L.integrate x e.val - b) = L.clock i from funext off]
    apply (tests i).realize
    rintro _ ⟨e,rfl⟩
    change F.K (L.clock i e + b) = L.localForce i (L.clock i e)
    rw [show L.clock i e + b = L.integrate x e.val by rw [← off e,sub_add_cancel]]
    exact law i e

end
end Theory.JacobiEvolution.Coupled.Atlas
