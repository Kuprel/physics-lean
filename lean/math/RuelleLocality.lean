import math.RuelleDecay

/-!
# Separation of almost local wave packets

Locality applies inside tubes of small relative radius. The tails outside
each tube decrease faster than every inverse power of time. A partition
of unity on the third packet suffices for the iterated commutator.
-/
namespace Theory.Ruelle
open Filter Set
noncomputable section

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
abbrev Velocity := EuclideanSpace ℝ (Fin 3)
abbrev Event := ℝ × Velocity

def Apart (s u : Set Velocity) := ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, ∀ y ∈ u, d ≤ dist x y

theorem Apart.symm {s u} (h : Apart s u) : Apart u s := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, fun x hx y hy => (dist_comm y x) ▸ h y hy x hx⟩

theorem Apart.mono {s u v w} (h : Apart s u) (hv : v ⊆ s) (hw : w ⊆ u) : Apart v w := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, fun x hx y hy => h x (hv hx) y (hw hy)⟩

def tube (s : Set Velocity) (r t : ℝ) : Set Event :=
  {x | |x.1 - t| ≤ r*t ∧ ∃ v ∈ s, dist x.2 (t • v) ≤ r*t}

def Spacelike (s u : Set Event) :=
  ∀ x ∈ s, ∀ y ∈ u, |x.1 - y.1| < dist x.2 y.2

theorem tubes {s u} (h : Apart s u) :
    ∃ r : ℝ, 0 < r ∧ ∀ t > 0, Spacelike (tube s r t) (tube u r t) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d/5, by positivity, ?_⟩
  rintro t ht x ⟨hx, v, hv, h₁⟩ y ⟨hy, w, hw, h₂⟩
  have ha := dist_triangle x.1 t y.1
  rw [dist_comm t, Real.dist_eq, Real.dist_eq, Real.dist_eq] at ha
  have hb := dist_triangle (t • v) x.2 (t • w)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht, dist_comm _ x.2] at hb
  nlinarith [dist_triangle x.2 y.2 (t • w), mul_le_mul_of_nonneg_left (h v hv w hw) ht.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def bracket (a b : Op H) := a * b - b * a

variable {A B D : ℝ → Op H}

def Separated (A B : ℝ → Op H) := Rapid (fun t => bracket (A t) (B t))

theorem Separated.symm (h : Separated A B) : Separated B A := by
  apply (Rapid.neg h).congr
  exact Eventually.of_forall fun t => neg_sub ..

theorem Tame.bracket (ha : Tame A) (hb : Tame B) :
    Tame (fun t => Ruelle.bracket (A t) (B t)) :=
  (ha.product hb fun t => norm_mul_le (A t) (B t)).sub
    (hb.product ha fun t => norm_mul_le (B t) (A t))

theorem Rapid.separated (ha : Rapid A) (hb : Tame B) : Separated A B :=
  (ha.product hb fun t => norm_mul_le (A t) (B t)).sub
    (hb.productRapid ha fun t => norm_mul_le (B t) (A t))

theorem Separated.add (ha : Separated A B) (hd : Separated D B) :
    Separated (fun t => A t + D t) B := by
  apply (Rapid.add ha hd).congr
  filter_upwards with t
  unfold bracket
  noncomm_ring

theorem Separated.nested (ha : Tame A) (hb : Tame B)
    (had : Separated A D) (hbd : Separated B D) :
    Separated (fun t => bracket (A t) (B t)) D := by
  apply (Rapid.sub ((Rapid.separated had hb)) (Rapid.separated hbd ha)).congr
  filter_upwards with t
  unfold bracket
  noncomm_ring

variable [CompleteSpace H]
open ContinuousLinearMap

theorem Tame.adj (ha : Tame A) : Tame (fun t => (A t).adjoint) := by
  simpa only [Tame, adjoint.norm_map] using ha

/-- The local algebras may be represented by their underlying sets. -/
structure Net (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  alg : Set Event → Set (Op H)
  star_mem : ∀ {s a}, a ∈ alg s → adjoint a ∈ alg s
  locality : ∀ {s u a b}, Spacelike s u → a ∈ alg s → b ∈ alg u → Commute a b

variable {N : Net H} {s u : Set Velocity}

def Localized (N : Net H) (s : Set Velocity) (A : ℝ → Op H) :=
  ∀ r > 0, ∃ L : ℝ → Op H, (∀ t > 0, L t ∈ N.alg (tube s r t)) ∧
    Rapid (fun t => A t - L t)

theorem Localized.adj (ha : Localized N s A) :
    Localized N s (fun t => adjoint (A t)) := by
  intro r hr
  obtain ⟨L, hl, he⟩ := ha r hr
  refine ⟨fun t => adjoint (L t), fun t ht => N.star_mem (hl t ht), ?_⟩
  simpa only [Rapid, ← map_sub, adjoint.norm_map] using he

theorem Localized.pair (la : Localized N s A) (lb : Localized N u B)
    (ha : Tame A) (hb : Tame B) (h : Apart s u) : Separated A B := by
  obtain ⟨r, hr, hh⟩ := tubes h
  obtain ⟨L, hl, he⟩ := la r hr
  obtain ⟨K, hk, hf⟩ := lb r hr
  have hn : Tame L := by simpa using ha.sub he.tame
  apply (Rapid.add (he.separated hb) (hf.separated hn).symm).congr
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hc : L t * K t = K t * L t := N.locality (hh t ht) (hl t ht) (hk t ht)
  simp only [bracket, mul_sub, sub_mul, hc]
  abel

/-- Smooth packet labels are closed under cutting the velocity profile.
The two cutoffs add to one on the original packet. -/
structure Packets (I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  net : Net H
  vel : I → Set Velocity
  create : I → ℝ → Op H
  speed : I → ℝ → Op H
  smooth : ∀ i t, HasDerivAt (create i) (speed i t) t
  cont : ∀ i, Continuous (speed i)
  growth : ∀ i, Tame (create i)
  bound : ∀ i, Tame (speed i)
  near : ∀ i, Localized net (vel i) (create i)
  nearSpeed : ∀ i, Localized net (vel i) (speed i)
  cut : ∀ i j k, Apart (vel j) (vel k) → ∃ a b, Apart (vel a) (vel j) ∧
    Apart (vel b) (vel k) ∧ ∀ t, create i t = create a t + create b t

namespace Packets
variable {I : Type*} (P : Packets I H)

def disjoint (i j : I) := Apart (P.vel i) (P.vel j)

theorem pair {i j} (h : P.disjoint i j) : Separated (P.create i) (P.create j) :=
  (P.near i).pair (P.near j) (P.growth i) (P.growth j) h

theorem derivative_pair {i j} (h : P.disjoint i j) : Separated (P.speed i) (P.create j) :=
  (P.nearSpeed i).pair (P.near j) (P.bound i) (P.growth j) h

theorem double (i : I) {j k} (h : P.disjoint j k) :
    Separated (fun t => bracket (adjoint (P.create i t)) (P.create j t)) (P.create k) := by
  obtain ⟨a, b, ha, hb, e⟩ := P.cut i j k h
  have l := (P.near a).adj.pair (P.near j) (P.growth a).adj (P.growth j) ha
  have r := (P.near b).adj.pair (P.near k) (P.growth b).adj (P.growth k) hb
  have g := (Rapid.separated l (P.growth k)).add
    (Separated.nested (P.growth b).adj (P.growth j) r (P.pair h))
  apply (show Rapid _ from g).congr
  filter_upwards with t
  rw [e, map_add]
  unfold bracket
  noncomm_ring

end Packets
end
end Theory.Ruelle
