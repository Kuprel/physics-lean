import math.QuadraticScattering

/-!
# Time shifts of pulses and scattering

A shift in the time profile together with a compensating change of
the two leg labels leaves the scattering operator exactly unchanged.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies Galerkin Set
open CompactDrive (Covers covered)
open PacketFamily (Stationary Act)
open scoped InnerProductSpace Interval

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {f : Prep I → K} {α : Act I}
  (m : Model t x f) (h : Stationary α x) (J : Pulse I)

def Pulse.delay (α : Act I) (d : ℝ) : Pulse I where
  n := J.n
  legs i := α.change d ∘ J.legs i
  profile := ⟨fun r => J.profile.val (r-d),by
    refine ⟨J.profile.property.1.comp (contDiff_id.sub contDiff_const),?_⟩
    obtain ⟨R,_,c⟩ := covered J.profile
    apply HasCompactSupport.intro (isCompact_Icc (a := d-R) (b := d+R))
    intro r a
    apply c
    by_contra! e
    have b := abs_lt.mp e
    exact a ⟨by linarith,by linarith⟩⟩

omit [CompleteSpace K] in
theorem Pulse.delayed (d r : ℝ) (p : Prep I) :
    insertions (((J.delay α d).path h).legs r) (((J.delay α d).path h).amplitude r) t x f p =
      insertions ((J.path h).legs (r-d)) ((J.path h).amplitude (r-d)) t x f p := by
  have a : ((J.delay α d).path h).legs r = (J.path h).legs (r-d) := by
    funext i k
    change α.change (-r) (α.change d (J.legs i k)) = α.change (-(r-d)) (J.legs i k)
    rw [← α.add,show -r+d = -(r-d) by ring]
  rw [a]
  rfl

theorem Model.delay (d a b : ℝ) (y : K) :
    m.propagator ((J.delay α d).path h) a b y =
      m.propagator (J.path h) (a-d) (b-d) y := by
  let ψ := fun s => m.propagator (J.path h) (a-d) (s-d) y
  have w : Weak (m.test ((J.delay α d).path h)) ψ := by
    apply (m.weak_iff _).mpr
    intro p r
    rw [J.delayed]
    exact (m.trace (J.path h) (a-d) y p (r-d)).comp_sub_const r d
  have k : Bounded ψ := ⟨‖y‖,norm_nonneg _,fun r => (m.system _).short (a-d) y (r-d)⟩
  exact (congrFun ((m.system _).identify a w k (x := y)
    ((m.system (J.path h)).initial (a-d) y)) b).symm

theorem Model.window {R a b : ℝ} (c : Covers J.profile R) (l : a ≤ -R) (r : R ≤ b)
    (y : K) :
    m.propagator (J.path h) a b y = m.scatter h J y := by
  have k : m.propagator (J.path h) a (-R) y = y := by
    apply m.still
    rw [uIcc_of_le l]
    exact fun _ e => J.off h c ((le_neg.mp e.2).trans (neg_le_abs _))
  have w (z : K) : m.propagator (J.path h) R b z = z := by
    apply m.still
    rw [uIcc_of_le r]
    exact fun _ e => J.off h c (e.1.trans (le_abs_self _))
  rw [← m.cocycle _ a (-R),k,← m.cocycle _ (-R) R,w,m.at_radius h J c]

theorem Model.scatter_delay (d : ℝ) (y : K) :
    m.scatter h (J.delay α d) y = m.scatter h J y := by
  obtain ⟨R,_,a⟩ := covered J.profile
  obtain ⟨S,_,b⟩ := covered (J.delay α d).profile
  let T := max S (R+|d|)
  have l : R+|d| ≤ T := le_max_right _ _
  have r : Covers (J.delay α d).profile T :=
    fun s k => b s ((le_max_left _ _).trans k)
  rw [m.at_radius h _ r,m.delay]
  exact m.window h J a (by linarith [neg_le_abs d]) (by linarith [le_abs_self d]) y

end
end Theory.QuadraticWords
