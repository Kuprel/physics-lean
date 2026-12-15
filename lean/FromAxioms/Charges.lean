import Mathlib

/-!
# Step 10: the charges are forced

One family of matter, as on the page: an up quark and a down quark, each in three colours,
a neutrino and an electron. Left-handed particles come in pairs that the weak force turns
into each other. Right-handed particles are singles.

The W particle carries one unit of charge. Turning an up quark into a down quark, or a
neutrino into an electron, emits one W. So two of the four charges are fixed by the others:

  down = up - 1,    neutrino = electron + 1.

Two numbers stay free: the up quark's charge `qu` and the electron's charge `qe`.

Four sums over the family must vanish for probabilities to add up to one
(cancellation of anomalies). That they must vanish is quantum field theory and is
NOT proved in this file. What is proved here is everything the page marks "shown here":
the sums are what the page says they are, and they vanish only for the charges we observe.
-/

namespace FromAxioms.Charges

noncomputable section

/-- One kind of matter particle, as the forces see it. -/
structure Kind where
  /-- 3 for quarks, which come in three colours. 1 for leptons. -/
  colours : ℕ
  /-- 2 for a left-handed pair linked by the weak force. 1 for a right-handed single. -/
  partners : ℕ
  /-- +1 for left-handed, -1 for right-handed. -/
  hand : ℤ
  /-- Hypercharge: the average electric charge of the members. -/
  Y : ℝ

/-- The strong sum: hypercharges of the coloured kinds, left minus right. -/
def strongSum (l : List Kind) : ℝ :=
  (l.map fun k => if k.colours = 3 then (k.partners : ℝ) * (k.hand : ℝ) * k.Y else 0).sum

/-- The weak sum: hypercharges of the left-handed pairs, one term per colour. -/
def weakSum (l : List Kind) : ℝ :=
  (l.map fun k => if k.partners = 2 then (k.colours : ℝ) * (k.hand : ℝ) * k.Y else 0).sum

/-- The gravity sum: hypercharges of every particle, left minus right. -/
def gravitySum (l : List Kind) : ℝ :=
  (l.map fun k => (k.colours : ℝ) * (k.partners : ℝ) * (k.hand : ℝ) * k.Y).sum

/-- The cubic sum: the same with every hypercharge cubed. -/
def cubicSum (l : List Kind) : ℝ :=
  (l.map fun k => (k.colours : ℝ) * (k.partners : ℝ) * (k.hand : ℝ) * k.Y ^ 3).sum

/-- A list of kinds is consistent when all four sums vanish. -/
def Consistent (l : List Kind) : Prop :=
  strongSum l = 0 ∧ weakSum l = 0 ∧ gravitySum l = 0 ∧ cubicSum l = 0

/-! ## The family of the page, with two free charges -/

/-- Charge of the down quark: one unit below the up quark. -/
def down (qu : ℝ) : ℝ := qu - 1

/-- Charge of the neutrino: one unit above the electron. -/
def neutrino (qe : ℝ) : ℝ := qe + 1

/-- Charge of a proton: two up quarks and one down quark. -/
def proton (qu : ℝ) : ℝ := 2 * qu + down qu

/-- Charge of a neutron: one up quark and two down quarks. -/
def neutron (qu : ℝ) : ℝ := qu + 2 * down qu

/-- Charge of a hydrogen atom: a proton and an electron. -/
def hydrogen (qu qe : ℝ) : ℝ := proton qu + qe

/-- One family without a right-handed neutrino. A left-handed pair has the average charge
of its two members as hypercharge. A right-handed single has its own charge. This builds
in the rule `Q = T3 + Y` that links electric charge to hypercharge (with `T3 = ±1/2` in a
pair and `0` in a single), and with `down` and `neutrino` it builds in that the W carries
one unit of charge. `hypercharges_forced` drops both inputs. -/
def family (qu qe : ℝ) : List Kind :=
  [ { colours := 3, partners := 2, hand := 1, Y := (qu + down qu) / 2 },
    { colours := 3, partners := 1, hand := -1, Y := qu },
    { colours := 3, partners := 1, hand := -1, Y := down qu },
    { colours := 1, partners := 2, hand := 1, Y := (neutrino qe + qe) / 2 },
    { colours := 1, partners := 1, hand := -1, Y := qe } ]

/-- The same family with a right-handed neutrino added. -/
def familyWithNeutrino (qu qe : ℝ) : List Kind :=
  family qu qe ++ [{ colours := 1, partners := 1, hand := -1, Y := neutrino qe }]

/-- The strong sum vanishes for every choice of charges. -/
theorem strongSum_family (qu qe : ℝ) : strongSum (family qu qe) = 0 := by
  norm_num [strongSum, family, down, neutrino]
  ring

/-- The weak sum is `3 qu + qe - 1`. -/
theorem weakSum_family (qu qe : ℝ) : weakSum (family qu qe) = 3 * qu + qe - 1 := by
  norm_num [weakSum, family, down, neutrino]
  ring

/-- The gravity sum is the neutrino's charge, `qe + 1`. -/
theorem gravitySum_family (qu qe : ℝ) : gravitySum (family qu qe) = qe + 1 := by
  norm_num [gravitySum, family, down, neutrino]
  ring

/-- The cubic sum, as stated on the page. -/
theorem cubicSum_family (qu qe : ℝ) :
    cubicSum (family qu qe) = (qe + 1) ^ 3 - 3 / 2 * (3 * qu + qe - 1) := by
  norm_num [cubicSum, family, down, neutrino]
  ring

/-- The weak sum is the charge of a hydrogen atom. So the weak sum vanishes exactly when
a proton and an electron together are neutral. -/
theorem weakSum_eq_hydrogen (qu qe : ℝ) : weakSum (family qu qe) = hydrogen qu qe := by
  rw [weakSum_family]; unfold hydrogen proton down; ring

/-- The page's wording: add the electric charges of all left-handed particles, each quark
counted three times for its colours. The total is twice the charge of a hydrogen atom. -/
theorem leftHanded_charges (qu qe : ℝ) :
    3 * (qu + down qu) + (neutrino qe + qe) = 2 * hydrogen qu qe := by
  unfold hydrogen proton down neutrino; ring

/-- The gravity sum is the charge of the neutrino. -/
theorem gravitySum_eq_neutrino (qu qe : ℝ) : gravitySum (family qu qe) = neutrino qe := by
  rw [gravitySum_family]; rfl

/-- **The charges are forced.** Without a right-handed neutrino, all four sums vanish for
exactly one choice: the up quark has charge 2/3 and the electron has charge -1. -/
theorem charges_forced (qu qe : ℝ) : Consistent (family qu qe) ↔ qu = 2 / 3 ∧ qe = -1 := by
  unfold Consistent
  rw [strongSum_family, weakSum_family, gravitySum_family, cubicSum_family]
  constructor
  · rintro ⟨-, hw, hg, -⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- What follows in our world: the down quark has charge -1/3, the neutrino 0, the proton
+1, the neutron 0, and a hydrogen atom is exactly neutral. -/
theorem our_world (qu qe : ℝ) (h : Consistent (family qu qe)) :
    down qu = -1 / 3 ∧ neutrino qe = 0 ∧ proton qu = 1 ∧ neutron qu = 0 ∧ hydrogen qu qe = 0 := by
  obtain ⟨rfl, rfl⟩ := (charges_forced qu qe).mp h
  norm_num [down, neutrino, proton, neutron, hydrogen]

/-! ## With a right-handed neutrino -/

theorem strongSum_familyWithNeutrino (qu qe : ℝ) : strongSum (familyWithNeutrino qu qe) = 0 := by
  norm_num [strongSum, familyWithNeutrino, family, down, neutrino]
  ring

theorem weakSum_familyWithNeutrino (qu qe : ℝ) :
    weakSum (familyWithNeutrino qu qe) = 3 * qu + qe - 1 := by
  norm_num [weakSum, familyWithNeutrino, family, down, neutrino]
  ring

/-- With a right-handed neutrino the gravity sum vanishes for every choice of charges. -/
theorem gravitySum_familyWithNeutrino (qu qe : ℝ) :
    gravitySum (familyWithNeutrino qu qe) = 0 := by
  norm_num [gravitySum, familyWithNeutrino, family, down, neutrino]
  ring

theorem cubicSum_familyWithNeutrino (qu qe : ℝ) :
    cubicSum (familyWithNeutrino qu qe) = -(3 / 2) * (3 * qu + qe - 1) := by
  norm_num [cubicSum, familyWithNeutrino, family, down, neutrino]
  ring

/-- **The caveat about neutrinos.** With a right-handed neutrino the sums vanish on a whole
line of choices, `3 qu + qe = 1`. The charges are no longer forced. -/
theorem charges_with_right_handed_neutrino (qu qe : ℝ) :
    Consistent (familyWithNeutrino qu qe) ↔ 3 * qu + qe = 1 := by
  unfold Consistent
  rw [strongSum_familyWithNeutrino, weakSum_familyWithNeutrino, gravitySum_familyWithNeutrino,
    cubicSum_familyWithNeutrino]
  constructor
  · rintro ⟨-, hw, -, -⟩
    linarith
  · intro h
    refine ⟨rfl, by linarith, rfl, ?_⟩
    rw [show 3 * qu + qe - 1 = 0 by linarith]; ring

/-- On that line a proton and an electron cancel, and each neutron carries
the opposite of the neutrino charge. -/
theorem on_the_line (qu qe : ℝ) (h : Consistent (familyWithNeutrino qu qe)) :
    hydrogen qu qe = 0 ∧ neutron qu = -neutrino qe := by
  have h' := (charges_with_right_handed_neutrino qu qe).mp h
  unfold hydrogen proton neutron down neutrino
  constructor <;> linarith

/-- For an atom with Z protons, Z electrons and N neutrons, each
proton cancels one electron. The neutrons can leave a residual charge. -/
theorem atomic_charge (qu qe : ℝ) (h : Consistent (familyWithNeutrino qu qe)) (Z N : ℕ) :
    Z * proton qu + Z * qe + N * neutron qu = -(N * neutrino qe) := by
  obtain ⟨hp, hn⟩ := on_the_line qu qe h
  rw [← mul_add, show proton qu + qe = 0 from hp, mul_zero, zero_add, hn, mul_neg]

/-- The alternative charges in the interactive example balance every
anomaly sum and give deuterium charge +1. -/
theorem charged_deuterium :
    Consistent (familyWithNeutrino 1 (-2)) ∧
      hydrogen 1 (-2) = 0 ∧ hydrogen 1 (-2) + neutron 1 = 1 := by
  rw [charges_with_right_handed_neutrino]
  norm_num [hydrogen, proton, neutron, down]

/-! ## Three families -/

theorem strongSum_append (l₁ l₂ : List Kind) :
    strongSum (l₁ ++ l₂) = strongSum l₁ + strongSum l₂ := by
  simp [strongSum]

theorem weakSum_append (l₁ l₂ : List Kind) : weakSum (l₁ ++ l₂) = weakSum l₁ + weakSum l₂ := by
  simp [weakSum]

theorem gravitySum_append (l₁ l₂ : List Kind) :
    gravitySum (l₁ ++ l₂) = gravitySum l₁ + gravitySum l₂ := by
  simp [gravitySum]

theorem cubicSum_append (l₁ l₂ : List Kind) :
    cubicSum (l₁ ++ l₂) = cubicSum l₁ + cubicSum l₂ := by
  simp [cubicSum]

/-- Three identical families force the same charges as one family. The three copies are
given the same two charges `qu` and `qe` by hand. With charges chosen separately for each
family the sums no longer force them: see `three_families_free` and
`three_families_not_forced`. -/
theorem three_families (qu qe : ℝ) :
    Consistent (family qu qe ++ family qu qe ++ family qu qe) ↔ qu = 2 / 3 ∧ qe = -1 := by
  unfold Consistent
  simp only [strongSum_append, weakSum_append, gravitySum_append, cubicSum_append,
    strongSum_family, weakSum_family, gravitySum_family, cubicSum_family]
  constructor
  · rintro ⟨-, hw, hg, -⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **Three families with separate charges.** Give each family its own up-quark charge and
electron charge. The four sums over the three families vanish exactly when the three
hydrogen atoms have total charge zero, the three neutrino charges add up to zero, and one
of the neutrino charges is zero. (For three numbers that add up to zero, the sum of the
cubes is three times the product.) -/
theorem three_families_free (qu₁ qe₁ qu₂ qe₂ qu₃ qe₃ : ℝ) :
    Consistent (family qu₁ qe₁ ++ family qu₂ qe₂ ++ family qu₃ qe₃) ↔
      hydrogen qu₁ qe₁ + hydrogen qu₂ qe₂ + hydrogen qu₃ qe₃ = 0 ∧
        neutrino qe₁ + neutrino qe₂ + neutrino qe₃ = 0 ∧
        neutrino qe₁ * neutrino qe₂ * neutrino qe₃ = 0 := by
  unfold Consistent
  simp only [strongSum_append, weakSum_append, gravitySum_append, cubicSum_append,
    strongSum_family, weakSum_family, gravitySum_family, cubicSum_family]
  unfold hydrogen proton down neutrino
  constructor
  · rintro ⟨-, hw, hg, hc⟩
    have h3 : qe₃ + 1 = -(qe₁ + 1) - (qe₂ + 1) := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    rw [h3]
    rw [h3] at hc
    linear_combination (1 / 3 : ℝ) * hc + (1 / 2 : ℝ) * hw
  · rintro ⟨hh, hn, hp⟩
    have h3 : qe₃ + 1 = -(qe₁ + 1) - (qe₂ + 1) := by linarith
    refine ⟨by norm_num, by linarith, by linarith, ?_⟩
    rw [h3] at hp ⊢
    linear_combination (3 : ℝ) * hp - (3 / 2 : ℝ) * hh

/-- **With separate charges, three families do not force our charges.** The first family
has up-quark charge `1/3` and electron charge `0`, the second `1` and `-2`, the third ours.
All four sums vanish, though the first two families differ from ours. -/
theorem three_families_not_forced :
    Consistent (family (1 / 3) 0 ++ family 1 (-2) ++ family (2 / 3) (-1)) ∧
      ¬ ((1 / 3 : ℝ) = 2 / 3 ∧ (0 : ℝ) = -1) ∧ ¬ ((1 : ℝ) = 2 / 3 ∧ (-2 : ℝ) = -1) := by
  refine ⟨(three_families_free _ _ _ _ _ _).mpr ?_, by norm_num⟩
  unfold hydrogen proton down neutrino
  norm_num

/-! ## The general statement, with five free hypercharges

Here nothing is assumed about how charges of left- and right-handed particles are related.
-/

/-- One family with arbitrary hypercharges: the quark pair, the two quark singles,
the lepton pair, the lepton single. -/
def generic (yQ yu yd yL ye : ℝ) : List Kind :=
  [ { colours := 3, partners := 2, hand := 1, Y := yQ },
    { colours := 3, partners := 1, hand := -1, Y := yu },
    { colours := 3, partners := 1, hand := -1, Y := yd },
    { colours := 1, partners := 2, hand := 1, Y := yL },
    { colours := 1, partners := 1, hand := -1, Y := ye } ]

theorem strongSum_generic (yQ yu yd yL ye : ℝ) :
    strongSum (generic yQ yu yd yL ye) = 2 * yQ - yu - yd := by
  norm_num [strongSum, generic]
  ring

theorem weakSum_generic (yQ yu yd yL ye : ℝ) :
    weakSum (generic yQ yu yd yL ye) = 3 * yQ + yL := by
  norm_num [weakSum, generic]

theorem gravitySum_generic (yQ yu yd yL ye : ℝ) :
    gravitySum (generic yQ yu yd yL ye) = 6 * yQ + 2 * yL - 3 * yu - 3 * yd - ye := by
  norm_num [gravitySum, generic]
  ring

theorem cubicSum_generic (yQ yu yd yL ye : ℝ) :
    cubicSum (generic yQ yu yd yL ye)
      = 6 * yQ ^ 3 + 2 * yL ^ 3 - 3 * yu ^ 3 - 3 * yd ^ 3 - ye ^ 3 := by
  norm_num [cubicSum, generic]
  ring

/-- **Hypercharges are forced up to scale.** The four sums vanish in exactly three ways.
Either the two pairs and the lepton single carry no hypercharge, while the two quark
singles carry opposite hypercharges `yu = -yd` (which may be nonzero), or the hypercharges
stand in the ratios 1 : 4 : -2 : -3 : -6 seen in nature, or the same with the names of the
two quark singles swapped. -/
theorem hypercharges_forced (yQ yu yd yL ye : ℝ) :
    Consistent (generic yQ yu yd yL ye) ↔
      (yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yd = -yu) ∨
      (yL = -3 * yQ ∧ ye = -6 * yQ ∧ yu = 4 * yQ ∧ yd = -2 * yQ) ∨
      (yL = -3 * yQ ∧ ye = -6 * yQ ∧ yu = -2 * yQ ∧ yd = 4 * yQ) := by
  unfold Consistent
  rw [strongSum_generic, weakSum_generic, gravitySum_generic, cubicSum_generic]
  constructor
  · rintro ⟨hs, hw, hg, hc⟩
    have hL : yL = -3 * yQ := by linarith
    have hd : yd = 2 * yQ - yu := by linarith
    have he : ye = -6 * yQ := by linarith
    subst hL hd he
    have key : yQ * (4 * yQ - yu) * (2 * yQ + yu) = 0 := by nlinarith [hc]
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left
        subst h
        refine ⟨rfl, by ring, by ring, by ring⟩
      · right; left
        have : yu = 4 * yQ := by linarith
        subst this
        refine ⟨rfl, rfl, rfl, by ring⟩
    · right; right
      have : yu = -2 * yQ := by linarith
      subst this
      refine ⟨rfl, rfl, rfl, by ring⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;>
      refine ⟨by ring, by ring, by ring, by ring⟩

/-- The page's family is the generic family with `yQ = qu - 1/2`, `yL = qe + 1/2`. -/
theorem family_eq_generic (qu qe : ℝ) :
    family qu qe = generic (qu - 1 / 2) qu (qu - 1) (qe + 1 / 2) qe := by
  simp only [family, generic, down, neutrino]
  congr 3 <;> ring_nf

/-! ## One number from the page -/

/-- If the charges of the proton and the electron failed to cancel by one part in `10^18`,
the electric push between two hydrogen atoms would beat their gravitational pull. At eight
parts in `10^19` gravity still wins. CODATA values in SI units: Coulomb's constant, the
unit of charge, Newton's constant, the mass of a hydrogen atom. -/
theorem electric_beats_gravity :
    (6.67430e-11 : ℝ) * (1.6735e-27) ^ 2 < 8.9875517923e9 * (1e-18 * 1.602176634e-19) ^ 2 ∧
    (8.9875517923e9 : ℝ) * (8e-19 * 1.602176634e-19) ^ 2 < 6.67430e-11 * (1.6735e-27) ^ 2 := by
  constructor <;> norm_num

end

end FromAxioms.Charges
