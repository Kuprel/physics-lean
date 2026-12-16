import FromAxioms.NullFirstVariation
import FromAxioms.FrontGenerators

/-!
# Null generators from normal coordinates

The local input is the logarithm in a causally convex normal patch,
the two normal labels over a source point, uniqueness along the axes
and smooth geodesic variations with fixed final point. The initial
direction of the short link need not be normal or tangent to the
incoming generator. Both assertions follow from the first variation.
-/
namespace FromAxioms.NullVariation
open Set Filter Topology HorizonCuts CausalPatches
noncomputable section
variable {M P : Type*} [MetricSpace M] {J I : M → M → Prop}
    {s : P → M} {domain : Set (P × ℝ)} {ray : P × ℝ → M}
    {p : P} {t : ℝ} {q : M}

def k (a : ℝ) : Direction := ⟨a,0,0⟩
def ell (b : ℝ) : Direction := ⟨0,b,0⟩

/-- The energy at z is the squared speed on the unit-time geodesic
from z to q. The frame is normalized so k is the velocity of ray p. -/
structure Frame (I : M → M → Prop) (s : P → M) (domain : Set (P × ℝ))
    (ray : P × ℝ → M) (p : P) (t : ℝ) (q : M) where
  v : Direction
  future : 0 < v.a + v.b
  energy : M → ℝ
  norm : energy (ray (p,t)) = v.normSq
  causal : v.normSq ≤ 0
  timelike : ∀ᶠ z in 𝓝 (ray (p,t)), energy z < 0 → I z q
  exp : Direction → M
  localDomain : Set Direction
  inside : v ∈ localDomain
  endpoint : exp v = q
  plus : ∀ a, 0 < a → k a ∈ localDomain →
    (p,t+a) ∈ domain ∧ exp (k a) = ray (p,t+a)
  minus : t = 0 → ∃ r, s r = s p ∧ ∃ c : ℝ, 0 < c ∧ ∀ b, 0 < b → ell b ∈ localDomain →
    (r,c*b) ∈ domain ∧ exp (ell b) = ray (r,c*b)
  tangent : t = 0 → ∀ i : Fin 2, ∃ u : ℝ → P,
    s (u 0) = ray (p,t) ∧ ContinuousAt (fun r => s (u r)) 0 ∧
    Nonempty (Family (fun r => energy (s (u r))) 0 (v.w i))
  along : 0 < t → Nonempty (Family (fun r => energy (ray (p,r))) t (-v.b))

namespace Frame
variable (F : Frame I s domain ray p t q)

theorem null (C : Chronology J I) (hj : J (s p) (ray (p,t)))
    (hn : q ∉ reach I (range s)) : F.v.normSq = 0 := by
  refine F.causal.eq_or_lt.resolve_right fun h => hn ⟨_,mem_range_self p,C.push hj ?_⟩
  exact F.timelike.self_of_nhds (F.norm.trans_lt h)

theorem normal (ht : t = 0) (h : F.v.normSq = 0)
    (hn : q ∉ reach I (range s)) : F.v.w = 0 := by
  funext i
  obtain ⟨u,hu,hc,⟨V⟩⟩ := F.tangent ht i
  change F.v.w i = 0
  apply V.stationary
  have he : Tendsto (fun r => s (u r)) (𝓝 0) (𝓝 (ray (p,t))) := hu ▸ hc.tendsto
  filter_upwards [he.eventually F.timelike] with r hr
  rw [hu,F.norm,h]
  exact le_of_not_gt fun e => hn ⟨_,mem_range_self (u r),hr e⟩

theorem corner (C : Chronology J I) (ht : 0 < t) (h : F.v.normSq = 0)
    (hn : q ∉ reach I (range s))
    (hc : ContinuousWithinAt (fun r => ray (p,r)) (Iio t) t)
    (hj : ∀ᶠ r in 𝓝[<] t, J (s p) (ray (p,r))) :
    0 < F.v.a ∧ F.v.b = 0 ∧ F.v.w = 0 := by
  apply F.v.aligned F.future h
  obtain ⟨V⟩ := F.along ht
  apply V.one_sided
  filter_upwards [hc.tendsto.eventually F.timelike,hj] with r hr hr'
  rw [F.norm,h]
  exact le_of_not_gt fun e => hn ⟨_,mem_range_self p,C.push hr' (hr e)⟩

theorem follow (ht : 0 ≤ t) (ha : 0 < F.v.a) (hb : F.v.b = 0) (hw : F.v.w = 0) :
    OnRay domain ray q := by
  have e : F.v = k F.v.a := by unfold k; rw [← hb,← hw]
  obtain ⟨hd,he⟩ := F.plus _ ha (e ▸ F.inside)
  exact ⟨p,_,add_nonneg ht ha.le,hd,he.symm.trans ((congrArg F.exp e.symm).trans F.endpoint)⟩

theorem launch (ht : t = 0) (h : F.v.normSq = 0)
    (hn : q ∉ reach I (range s)) : OnRay domain ray q := by
  have hw := F.normal ht h hn
  rcases F.v.axes F.future h hw with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact F.follow ht.ge ha hb hw
  have e : F.v = ell F.v.b := by unfold ell; rw [← ha,← hw]
  obtain ⟨r,_,c,hc,H⟩ := F.minus ht
  obtain ⟨hd,he⟩ := H _ hb (e ▸ F.inside)
  exact ⟨r,_,(mul_pos hc hb).le,hd,he.symm.trans ((congrArg F.exp e.symm).trans F.endpoint)⟩
end Frame

structure Atlas (J I : M → M → Prop) (s : P → M) (domain : Set (P × ℝ))
    (ray : P × ℝ → M) where
  start : ∀ p, (p,0) ∈ domain ∧ ray (p,0) = s p
  causal : ∀ p t, 0 ≤ t → (p,t) ∈ domain → J (s p) (ray (p,t))
  previous : ∀ p t, 0 < t → (p,t) ∈ domain →
    ContinuousWithinAt (fun r => ray (p,r)) (Iio t) t ∧ ∀ᶠ r in 𝓝[<] t, (p,r) ∈ domain
  patch : M → Set M
  cover : ∀ x, x ∈ patch x
  opened : ∀ x, IsOpen (patch x)
  log : ∀ x p t q, 0 ≤ t → (p,t) ∈ domain → ray (p,t) ∈ patch x → q ∈ patch x →
    J (ray (p,t)) q → ray (p,t) ≠ q → Nonempty (Frame I s domain ray p t q)

def Atlas.steps (A : Atlas J I s domain ray) (C : Chronology J I) : Steps J I s domain ray where
  start := A.start
  patch := A.patch
  cover := A.cover
  opened := A.opened
  advance := by
    intro x p t q ht hd hx hq hj ne
    refine or_iff_not_imp_left.mpr fun hn => ?_
    obtain ⟨F⟩ := A.log x p t q ht hd hx hq hj ne
    have h := F.null C (A.causal p t ht hd) hn
    rcases ht.eq_or_lt with he|he
    · exact F.launch he.symm h hn
    obtain ⟨hc,hu⟩ := A.previous p t he hd
    have past : ∀ᶠ r in 𝓝[<] t, J (s p) (ray (p,r)) := by
      filter_upwards [hu,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)] with r hr hr'
      exact A.causal p r (le_of_lt hr') hr
    obtain ⟨ha,hb,hw⟩ := F.corner C he h hn hc past
    exact F.follow ht ha hb hw
end
end FromAxioms.NullVariation
