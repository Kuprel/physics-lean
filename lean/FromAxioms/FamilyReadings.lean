import FromAxioms.PhysicalSources
import FromAxioms.ChiralCharges
import FromAxioms.AnomalyTraces
import FromAxioms.PolarizationRates

/-!
# Reconstructing one minimal chiral family

Start with an unordered sample of Weyl multiplets in the existing weight model.
A state is counted once for each weak weight and colour. A handedness flip
preserves the charge, size of the colour orbit and position in that orbit.
The scan determines the representations up to permutation. Determining the
two remaining charge values requires a separate anomaly test.
-/

namespace FromAxioms
noncomputable section
open Charges ChiralCharges SourceNode

namespace FamilyReadings

structure Reading where
  size : ℕ
  tag : ℕ
  charge : ℝ

def orbit (c : ℕ) (y : ℝ) : List Reading :=
  (List.range c).map fun i => ⟨c, i, y⟩

def modes (k : Kind) : List Reading :=
  (List.range k.partners).flatMap fun i => orbit k.colours (Q k i)

def scan (l : List Kind) := l.flatMap modes

def leftKinds (l : List Kind) := l.filter fun k => decide (k.hand = 1)
def rightKinds (l : List Kind) := l.filter fun k => !(decide (k.hand = 1))
def colourless (l : List Kind) := l.filter fun k => decide (k.colours = 1)

def upper (k : Kind) : Reading := ⟨1, 0, Q k 0⟩

def responds (k : Kind) := ∃ i < k.partners, third k i ≠ 0

def transitions (l : List Kind) := l.filter fun k => decide (1 < k.partners)

/-- Exclude a removable pair of opposite-handed weak singlets with
identical colour orbit and electric charge. For a singlet, Q = Y. -/
def Minimal (l : List Kind) : Prop :=
  ∀ a ∈ leftKinds l, ∀ b ∈ rightKinds l, a.partners = 1 → b.partners = 1 →
    a.colours = b.colours → a.Y ≠ b.Y

/-- One complete family scan. The pairing permits a perfect match or a
single unmatched upper colourless state. Neither the list of multiplets
nor a particular number of colours is supplied. -/
structure Measurements (l : List Kind) : Prop where
  valid : ∀ k ∈ l, 0 < k.colours ∧ 0 < k.partners ∧ (k.hand = 1 ∨ k.hand = -1)
  bound : ∀ k ∈ l, ∀ i < k.partners, |third k i| ≤ 1 / 2
  weak : ∀ k ∈ l, responds k → k.hand = 1
  total : (scan l).length = 15
  uncoloured : (colourless (transitions (leftKinds l))).length = 1
  flips : (scan (leftKinds l)).Perm (scan (rightKinds l)) ∨
    ∃ k ∈ leftKinds l, k.colours = 1 ∧ responds k ∧
      (scan (leftKinds l)).Perm (upper k :: scan (rightKinds l))

end FamilyReadings
open FamilyReadings

/-- A19 applies the scan to one minimal chiral family. -/
structure SourceNode.A19.familyTest (l : List Kind) : Prop extends Measurements l where
  minimal : Minimal l

namespace FamilyReadings

variable {l : List Kind}

theorem split_scan (l : List Kind) : (leftKinds l ++ rightKinds l).Perm l :=
  List.filter_append_perm (fun k : Kind => decide (k.hand = 1)) l

/-- An odd total rules out a perfect match and fixes both populations. -/
theorem populations (h : Measurements l) :
    (scan (leftKinds l)).length = 8 ∧ (scan (rightKinds l)).length = 7 ∧
    ∃ k ∈ leftKinds l, k.colours = 1 ∧ responds k ∧
      (scan (leftKinds l)).Perm (upper k :: scan (rightKinds l)) := by
  have count : (scan (leftKinds l)).length + (scan (rightKinds l)).length = 15 := by
    have he := ((split_scan l).flatMap_right modes).length_eq.trans h.total
    simpa only [scan, List.flatMap_append, List.length_append] using he
  rcases h.flips with perfect | ⟨k,hk,hc,hw,p⟩
  · have eq := perfect.length_eq
    omega
  · have eq := p.length_eq
    rw [List.length_cons] at eq
    exact ⟨by omega, by omega, k, hk, hc, hw, p⟩

/-- In a weight string the largest weight is (d − 1)/2. The observed
bound leaves dimensions one and two, distinguished by the weak test. -/
theorem weak_dimensions (h : Measurements l) {k : Kind} (hk : k ∈ l) :
    0 < k.colours ∧ ((k.hand = 1 ∧ k.partners = 2) ∨
      k.partners = 1) := by
  obtain ⟨hc,hp,hs⟩ := h.valid k hk
  have ht := le_trans (le_abs_self _) (h.bound k hk 0 hp)
  simp only [third, Nat.cast_zero, sub_zero] at ht
  have le : (k.partners : ℝ) ≤ 2 := by linarith
  have hn : k.partners ≤ 2 := by exact_mod_cast le
  refine ⟨hc, ?_⟩
  rcases (show k.partners = 1 ∨ k.partners = 2 by omega) with one | two
  · exact Or.inr one
  · exact Or.inl ⟨h.weak k hk ⟨0, hp, by norm_num [third, two]⟩, two⟩

theorem right_shape (h : Measurements l) {k : Kind} (hk : k ∈ rightKinds l) :
    0 < k.colours ∧ k.hand = -1 ∧ k.partners = 1 := by
  simp [rightKinds] at hk
  obtain ⟨hc,hs⟩ := weak_dimensions h hk.1
  exact ⟨hc, (h.valid k hk.1).2.2.resolve_left hk.2, hs.resolve_left (by omega)⟩

theorem singlet_modes {k : Kind} (p : k.partners = 1) :
    modes k = orbit k.colours k.Y := by
  simp [modes, p, List.range_succ, Q, third]

theorem doublet_modes {k : Kind} (p : k.partners = 2) :
    modes k = orbit k.colours (Q k 0) ++ orbit k.colours (Q k 1) := by
  simp [modes, p, List.range_succ]

theorem doublet_count {k : Kind} (p : k.partners = 2) (s : List Kind) :
    (scan (k :: s)).length = k.colours + k.colours + (scan s).length := by
  simp only [scan, List.flatMap_cons, doublet_modes p, List.length_append, orbit,
    List.length_map, List.length_range]

/-- The six remaining left-handed states cannot fill two coloured
doublets, since each would contribute at least four states. -/
theorem one_triplet {s : List Kind}
    (shape : ∀ k ∈ s, 2 ≤ k.colours ∧ k.partners = 2)
    (count : (scan s).length = 6) :
    ∃ t, s = [t] ∧ t.colours = 3 := by
  match s with
  | [] => simp [scan] at count
  | t :: rest =>
    obtain ⟨ct,pt⟩ := shape t (by simp)
    rw [doublet_count pt] at count
    cases rest with
    | nil =>
      have hn : (scan []).length = 0 := rfl
      exact ⟨t, rfl, by omega⟩
    | cons u tail =>
      obtain ⟨cu,pu⟩ := shape u (by simp)
      rw [doublet_count pu] at count
      omega

/-- A left singlet is inert. After cancelling the unmatched upper state,
its colour and charge must occur on the right, violating minimality.
Cancel the actual occurrence so that degenerate charges are harmless. -/
theorem left_shape (h : A19.familyTest l) {k : Kind} (hk : k ∈ leftKinds l) :
    0 < k.colours ∧ k.hand = 1 ∧ k.partners = 2 := by
  classical
  obtain ⟨hc,hs⟩ := weak_dimensions h.toMeasurements (List.mem_filter.mp hk).1
  refine ⟨hc, hs.resolve_right ?_⟩
  intro one
  obtain ⟨_,_,b,hb,cb,wb,p⟩ := populations h.toMeasurements
  have pb : b.partners = 2 := by
    rcases (weak_dimensions h.toMeasurements (List.mem_filter.mp hb).1).2 with pair | single
    · exact pair.2
    · obtain ⟨i,hi,ne⟩ := wb
      have hi0 : i = 0 := by omega
      simp [third, single, hi0] at ne
  let rest := (leftKinds l).erase b
  have hp : (leftKinds l).Perm (b :: rest) := List.perm_cons_erase hb
  have mem : k ∈ rest :=
    (List.mem_cons.mp (hp.mem_iff.mp hk)).resolve_left (by rintro rfl; omega)
  have perm : (modes b ++ scan rest).Perm (upper b :: scan (rightKinds l)) :=
    (hp.flatMap_right modes).symm.trans p
  have first : orbit b.colours (Q b 0) = [upper b] := by
    simp [cb, orbit, upper, List.range_succ]
  rw [doublet_modes pb, first, List.append_assoc, List.singleton_append] at perm
  have found : (⟨k.colours,0,k.Y⟩ : Reading) ∈ scan rest := by
    refine List.mem_flatMap.mpr ⟨k, mem, ?_⟩
    rw [singlet_modes one]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hc, rfl⟩
  have matched := perm.cons_inv.mem_iff.mp (List.mem_append_right _ found)
  obtain ⟨r,hr,mode⟩ := List.mem_flatMap.mp matched
  have pr := (right_shape h.toMeasurements hr).2.2
  rw [singlet_modes pr] at mode
  obtain ⟨i,_,he⟩ := List.mem_map.mp mode
  have eq := Reading.mk.inj he
  exact h.minimal k hk r hr one pr eq.1.symm eq.2.2.symm

/-- Reorder the left sample and keep the same exceptional state for
the flip test. This also fixes its colour tag. -/
theorem left_content (h : A19.familyTest l) :
    ∃ b t, (leftKinds l).Perm [b,t] ∧ b.colours = 1 ∧ t.colours = 3 ∧
      (scan [b,t]).Perm (upper b :: scan (rightKinds l)) := by
  classical
  obtain ⟨n,_,b,hb,cb,_,p⟩ := populations h.toMeasurements
  have all : transitions (leftKinds l) = leftKinds l := by
    apply List.filter_eq_self.mpr
    intro k hk
    simp [(left_shape h hk).2.2]
  have single := h.uncoloured
  rw [all] at single
  let rest := (leftKinds l).erase b
  have hp : (leftKinds l).Perm (b :: rest) := List.perm_cons_erase hb
  have none : (colourless rest).length = 0 := by
    have he : (colourless (leftKinds l)).length = (colourless (b :: rest)).length :=
      (hp.filter _).length_eq
    rw [single] at he
    simpa [colourless, cb] using he.symm
  have shape : ∀ k ∈ rest, 2 ≤ k.colours ∧ k.partners = 2 := by
    intro k hk
    obtain ⟨hc,_,hw⟩ := left_shape h (hp.mem_iff.mpr (List.mem_cons_of_mem b hk))
    have ne : k.colours ≠ 1 := by
      intro one
      have mem : k ∈ colourless rest := by simp [colourless, hk, one]
      rw [List.length_eq_zero_iff.mp none] at mem
      simp at mem
    exact ⟨by omega, hw⟩
  have sp : (scan (leftKinds l)).Perm (scan (b :: rest)) := hp.flatMap_right modes
  have len := sp.length_eq
  rw [n, doublet_count (left_shape h hb).2.2, cb] at len
  obtain ⟨t,ht,ct⟩ := one_triplet shape (by omega)
  rw [ht] at hp sp
  exact ⟨b, t, hp, cb, ct, sp.symm.trans p⟩

def singlet (c : ℕ) (y : ℝ) : Kind := ⟨c, 1, -1, y⟩

/-- Read one representative per orbit. Multiplicity is retained even
when distinct multiplets have identical electric charge. -/
def decode (s : List Reading) : List Kind :=
  (s.filter fun x => decide (x.tag = 0)).map fun x => singlet x.size x.charge

theorem decode_append (s t : List Reading) :
    decode (s ++ t) = decode s ++ decode t := by
  simp [decode, List.filter_append]

theorem decode_orbit {c : ℕ} (hc : 0 < c) (y : ℝ) :
    decode (orbit c y) = [singlet c y] := by
  have aux (n : ℕ) :
      decode ((List.range (n + 1)).map fun i => ⟨c,i,y⟩) = [singlet c y] := by
    induction n with
    | zero => simp [decode, List.range_succ]
    | succ n ih =>
      rw [List.range_succ, List.map_append, decode_append, ih]
      simp [decode]
  simpa only [orbit, Nat.sub_add_cancel hc] using aux (c - 1)

theorem decode_right {s : List Kind}
    (hs : ∀ k ∈ s, 0 < k.colours ∧ k.hand = -1 ∧ k.partners = 1) :
    decode (scan s) = s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hc,hh,hp⟩ := hs k (by simp)
    have self : singlet k.colours k.Y = k := by
      cases k
      simp only at hh hp
      simp [singlet, hh, hp]
    change decode (modes k ++ scan s) = _
    rw [decode_append, singlet_modes hp, decode_orbit hc, self, ih (fun a ha => hs a (by simp [ha]))]
    rfl

/-- The common weight formula fixes the distance between the two
charges and their mean, for any doublet. -/
theorem doublet_charges {k : Kind} (p : k.partners = 2) :
    Q k 1 = down (Q k 0) ∧ Q k 0 = neutrino (Q k 1) ∧
    (Q k 0 + Q k 1) / 2 = k.Y := by
  norm_num [Q, third, p, down, neutrino]
  constructor
  · ring
  · constructor <;> ring

/-- Reconstruct all five multiplets from an arbitrary listing of the
sample. The two free parameters are the upper coloured and lower
colourless charges. No anomaly equations are used here. -/
theorem fermion_family (h : A19.familyTest l) :
    ∃ q e : ℝ, l.Perm (family q e) := by
  obtain ⟨b,t,p,cb,ct,flips⟩ := left_content h
  obtain ⟨hb,lb,pb⟩ := left_shape h (p.mem_iff.mpr (by simp : b ∈ [b,t]))
  obtain ⟨ht,lt,pt⟩ := left_shape h (p.mem_iff.mpr (by simp : t ∈ [b,t]))
  have dec : (decode (scan [b,t])).Perm (decode (upper b :: scan (rightKinds l))) :=
    (flips.filter _).map _
  have dr := decode_right (s := rightKinds l) (fun _ hk => right_shape h.toMeasurements hk)
  change (decode (modes b ++ (modes t ++ []))).Perm
    (singlet 1 (Q b 0) :: decode (scan (rightKinds l))) at dec
  rw [List.append_nil, doublet_modes pb, doublet_modes pt, decode_append,
    decode_append, decode_append, decode_orbit hb, decode_orbit hb,
    decode_orbit ht, decode_orbit ht, dr, cb, ct] at dec
  have rights : (rightKinds l).Perm [singlet 1 (Q b 1), singlet 3 (Q t 0),
      singlet 3 (Q t 1)] := dec.cons_inv.symm
  have ordered : l.Perm [t, singlet 3 (Q t 0), singlet 3 (Q t 1), b, singlet 1 (Q b 1)] :=
    ((split_scan l).symm.trans (p.append rights)).trans
      ((List.Perm.swap t b _).trans
        (List.Perm.cons t (List.perm_append_comm
          (l₁ := [b, singlet 1 (Q b 1)]) (l₂ := [singlet 3 (Q t 0), singlet 3 (Q t 1)]))))
  obtain ⟨dt,_,mt⟩ := doublet_charges pt
  obtain ⟨_,nb,mb⟩ := doublet_charges pb
  refine ⟨Q t 0, Q b 1, ?_⟩
  unfold family
  rw [← dt, ← nb, mt, mb]
  have et : (⟨3,2,1,t.Y⟩ : Kind) = t := by
    rw [← ct, ← pt, ← lt]
  have eb : (⟨1,2,1,b.Y⟩ : Kind) = b := by
    rw [← cb, ← pb, ← lb]
  rw [et, eb]
  exact ordered

theorem consistent_perm {s : List Kind} (p : l.Perm s) : Consistent l ↔ Consistent s := by
  have eq (f : Kind → ℝ) : (l.map f).sum = (s.map f).sum := (p.map f).sum_eq
  simp only [Consistent, strongSum, weakSum, gravitySum, cubicSum, eq]

/-- Quantization now applies to the measured population in its original order. -/
theorem quantization (h : A19.familyTest l) (hc : Consistent l) :
    l.Perm (family (2/3) (-1)) := by
  obtain ⟨q,e,p⟩ := fermion_family h
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp ((consistent_perm p).mp hc)
  exact p

/-- The diagonal tests and the four anomaly sums agree on this population. -/
theorem traces (h : A19.familyTest l) : AnomalyTraces.Cancel l ↔ Consistent l := by
  obtain ⟨q,e,p⟩ := fermion_family h
  have ha : AnomalyTraces.Allowed l := by
    intro k hk
    have mem := p.mem_iff.mp hk
    simp [family] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp
  have base (a b u : ℝ) : AnomalyTraces.anomaly l a b u 0 0 = 0 := by
    unfold AnomalyTraces.anomaly
    rw [(p.map _).sum_eq]
    norm_num [family, AnomalyTraces.weights]
    ring
  rw [AnomalyTraces.cancel_iff l ha, and_iff_right base]

open PolarizationRates

/-- Permuting the multiplet list in every copy preserves the charge
read by each cell, hence every polarization comparison. -/
theorem probe_perm {s : List Kind} (p : l.Perm s) (A : ArrayProbe) (m : ℕ) (u : ℝ) :
    unchanged A (ChargeTests.copies m l) u ↔ unchanged A (ChargeTests.copies m s) u := by
  have cp : (ChargeTests.copies m l).Perm (ChargeTests.copies m s) := by
    unfold ChargeTests.copies
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      exact p.append ih
  have eq (f : Kind → ℝ) :
      ((ChargeTests.copies m l).map f).sum = ((ChargeTests.copies m s).map f).sum := (cp.map f).sum_eq
  have cell : PolarizationRates.charge A (ChargeTests.copies m l) u =
      PolarizationRates.charge A (ChargeTests.copies m s) u := by
    funext n i
    simp only [PolarizationRates.charge, FluxPump.matter, eq]
  simp only [unchanged, cell]

/-- The separate two-probe hypotheses are still required. Their inputs
can now be copies of the original measured list of multiplets. -/
theorem measured_cancellation (h : A19.familyTest l) (A B : ArrayProbe)
    {m : ℕ} (hm : 0 < m) (ha : unchanged A (ChargeTests.copies m l) 0)
    (hb : unchanged B (ChargeTests.copies m l) 1) :
    Consistent l := by
  obtain ⟨q,e,p⟩ := fermion_family h
  have sums := (PolarizationRates.charges A B hm
    ((probe_perm p A m 0).mp ha) ((probe_perm p B m 1).mp hb)).1
  exact (consistent_perm p).mpr sums

/-- With both probe readings, quantization is a statement about the
measured list, including its handedness and colour multiplicities. -/
theorem measured_charges (h : A19.familyTest l) (A B : ArrayProbe)
    {m : ℕ} (hm : 0 < m) (ha : unchanged A (ChargeTests.copies m l) 0)
    (hb : unchanged B (ChargeTests.copies m l) 1) :
    l.Perm (family (2/3) (-1)) :=
  quantization h (measured_cancellation h A B hm ha hb)

theorem small_weights (k : Kind) (hk : k.partners = 1 ∨ k.partners = 2) :
    ∀ i < k.partners, |third k i| ≤ 1 / 2 := by
  intro i hi
  rcases hk with h | h <;> rw [h] at hi <;> interval_cases i <;> norm_num [third, h]

/-- The scan works for every choice of the two charges, including
degenerate charges. It cannot determine their numerical values. -/
theorem family_test (q e : ℝ) : A19.familyTest (family q e) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩, ?_⟩
  · norm_num [family]
  · intro k hk
    apply small_weights
    simp [family] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp
  · norm_num [family, responds, third, Nat.lt_one_iff]
  · norm_num [scan, family, modes, orbit, List.range_succ]
  · norm_num [colourless, transitions, leftKinds, family]
  · let b : Kind := ⟨1,2,1,(neutrino e + e) / 2⟩
    refine ⟨b, by simp [b, leftKinds, family], rfl, ⟨0, by norm_num [b], by norm_num [b, third]⟩, ?_⟩
    have hi : (1:ℝ)/2 + (q + down q)/2 = q := by unfold down; ring
    have lo : -((1:ℝ)/2) + (q + down q)/2 = down q := by unfold down; ring
    have low : -((1:ℝ)/2) + (neutrino e + e)/2 = e := by unfold neutrino; ring
    norm_num [scan, modes, leftKinds, rightKinds, family, List.range_succ, Q, third, b, upper,
      hi, lo, low, show orbit 1 = fun y => [⟨1,0,y⟩] by funext y; simp [orbit, List.range_succ]]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle (l₁ := orbit 3 q ++ orbit 3 (down q)) (l₂ := [⟨1,0,e⟩])
  · norm_num [Minimal, leftKinds, family]

/-- An extra right-handed neutrino violates the census even if anomaly
cancellation cannot distinguish it. -/
theorem excludes_neutrino (q e : ℝ) : ¬ Measurements (familyWithNeutrino q e) := by
  intro h
  have count := h.total
  norm_num [scan, familyWithNeutrino, family, modes, orbit, List.range_succ] at count

/-- With two colours, a removable two-colour pair fills the missing two
slots. Its charge coincides with that of the unmatched upper state. -/
def extraPair : List Kind :=
  [⟨1,2,1,1/2⟩, ⟨2,2,1,1/2⟩, ⟨2,1,1,1⟩,
   singlet 1 0, singlet 2 1, singlet 2 0, singlet 2 1]

theorem minimal_needed :
    Measurements extraPair ∧ ¬ Minimal extraPair ∧
    ¬ ∃ q e, extraPair.Perm (family q e) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩, ?_, ?_⟩
  · norm_num [extraPair, singlet]
  · intro k hk
    apply small_weights
    simp [extraPair] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [singlet]
  · norm_num [extraPair, singlet, responds, third, Nat.lt_one_iff]
  · norm_num [scan, extraPair, singlet, modes, orbit, List.range_succ]
  · norm_num [colourless, transitions, leftKinds, extraPair, singlet]
  · refine ⟨⟨1,2,1,1/2⟩, by simp [leftKinds, extraPair], rfl,
      ⟨0, by decide, by norm_num [third]⟩, ?_⟩
    norm_num [scan, modes, leftKinds, rightKinds, extraPair, List.range_succ, Q, third,
      upper, orbit, singlet]
  · intro minimal
    exact minimal ⟨2,1,1,1⟩ (by simp [leftKinds, extraPair]) (singlet 2 1)
      (by norm_num [rightKinds, extraPair, singlet]) rfl rfl rfl rfl
  · rintro ⟨q,e,p⟩
    have n := p.length_eq
    simp [extraPair, family] at n

end FamilyReadings
end
end FromAxioms
