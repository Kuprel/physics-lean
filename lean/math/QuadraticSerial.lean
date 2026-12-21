import math.QuadraticSuperposition

/-!
# Realizing an ordered product by one source

Any two pulse instructions can be shifted apart while compensating
their labels. The combined pulse depends only on the labels and the
free time action. It is common to both realizations of the fields.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies Galerkin Set
open CompactDrive (Covers covered)
open PacketFamily (Stationary Act)
open scoped InnerProductSpace

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {f : Prep I → K} {α : Act I}
  (m : Model t x f) (h : Stationary α x) (J L : Pulse I)

theorem Model.ordered (a : ∀ r ≥ 0, J.profile.val r = 0) (b : ∀ r ≤ 0, L.profile.val r = 0)
    (y : K) : m.scatter h (J.join L) y = m.scatter h L (m.scatter h J y) := by
  obtain ⟨R,d,c⟩ := covered J.profile
  obtain ⟨S,_,k⟩ := covered L.profile
  obtain ⟨T,_,l⟩ := covered (J.join L).profile
  let r := max R (max S T)
  have v : 0 ≤ r := d.le.trans (le_max_left _ _)
  have u : Covers J.profile r := fun s e => c s ((le_max_left _ _).trans e)
  have w : Covers L.profile r :=
    fun s e => k s ((le_max_left _ _).trans ((le_max_right _ _).trans e))
  have p : Covers (J.join L).profile r :=
    fun s e => l s ((le_max_right _ _).trans ((le_max_right _ _).trans e))
  have q (z : K) : m.propagator ((J.join L).path h) 0 (-r) z =
      m.propagator (J.path h) 0 (-r) z := by
    rw [m.glue h J L a b,m.late_start h L b _ (neg_nonpos.mpr v),add_sub_cancel_right]
  have e (z : K) : m.propagator ((J.join L).path h) 0 r z =
      m.propagator (L.path h) 0 r z := by
    rw [m.glue h J L a b,m.early_finish h J a _ v,add_sub_cancel_left]
  have i (P : Pulse I) (s : ℝ) (z : K) : m.propagator (P.path h) s s z = z :=
    (m.system _).initial _ _
  have g : m.propagator ((J.join L).path h) (-r) 0 y = m.propagator (J.path h) (-r) 0 y := by
    apply (m.propagator ((J.join L).path h) 0 (-r)).injective
    rw [m.cocycle,q,m.cocycle,i,i]
  have j : m.scatter h J y = m.propagator (J.path h) (-r) 0 y := by
    rw [m.at_radius h J u,← m.cocycle _ (-r) 0,m.early_finish h J a _ v]
  have o (z : K) : m.scatter h L z = m.propagator (L.path h) 0 r z := by
    have z' : m.propagator (L.path h) (-r) 0 z = z := by
      apply (m.propagator (L.path h) 0 (-r)).injective
      rw [m.cocycle,i,m.late_start h L b _ (neg_nonpos.mpr v)]
    rw [m.at_radius h L w,← m.cocycle _ (-r) 0,z']
  rw [m.at_radius _ _ p,← m.cocycle _ (-r) 0,g,e,j,o]

def Pulse.serial (α : Act I) (L J : Pulse I) : Pulse I :=
  (J.delay α (-(covered J.profile).choose)).join (L.delay α (covered L.profile).choose)

theorem Model.serial (y : K) :
    m.scatter h (Pulse.serial α L J) y = m.scatter h L (m.scatter h J y) := by
  have a : ∀ r ≥ 0, (J.delay α (-(covered J.profile).choose)).profile.val r = 0 := by
    intro r hr
    apply (covered J.profile).choose_spec.2
    exact le_trans (by linarith : (covered J.profile).choose ≤ r - -(covered J.profile).choose)
      (le_abs_self _)
  have b : ∀ r ≤ 0, (L.delay α (covered L.profile).choose).profile.val r = 0 := by
    intro r hr
    apply (covered L.profile).choose_spec.2
    exact le_trans (by linarith : (covered L.profile).choose ≤ -(r-(covered L.profile).choose))
      (neg_le_abs _)
  rw [Pulse.serial,m.ordered h _ _ a b,m.scatter_delay,m.scatter_delay]

end
end Theory.QuadraticWords
