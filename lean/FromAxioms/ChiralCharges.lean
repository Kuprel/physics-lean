import FromAxioms.NeutralDecay

/-!
# Broken charges and invisible neutral currents

A weak irreducible multiplet of dimension d has the usual weight string
(d−1)/2, …, −(d−1)/2. Each Kind represents one Weyl multiplet of
either chirality. Count light, invisible, colourless, electrically
neutral final states. The eligibility flag records open kinematics,
negligible mass and experimental invisibility. The sum assumes unmixed
weak weights. Mixing with sterile states is treated separately.
-/
namespace FromAxioms.ChiralCharges
noncomputable section
open Charges GaugeMasses NeutralDecay
open scoped Classical

def third (K : Kind) (i : ℕ) : ℝ := ((K.partners : ℝ)-1)/2 - i
def Q (K : Kind) (i : ℕ) := third K i + K.Y

theorem broken (K : Kind) (i : ℕ) (g g' z a : ℝ) :
    g * third K i * w3 g g' z a + g' * K.Y * hyper g g' z a =
    zCharge g g' (third K i) K.Y * z + electric g g' * Q K i * a :=
  currents ..

theorem doublet (K : Kind) (h : K.partners = 2) :
    Q K 0 = WeakDoublet.high K.Y ∧ Q K 1 = WeakDoublet.low K.Y := by
  simp [Q,third,h,WeakDoublet.high,WeakDoublet.low]
  constructor <;> ring

def spectrum (L : List Kind) :=
  L.flatMap fun k => (List.range k.partners).map (Q k)

theorem family_spectrum {q e : ℝ} (h : Consistent (family q e)) :
    spectrum (family q e) = [2/3,-1/3,2/3,-1/3,0,-1,-1] ∧
    spectrum (familyWithNeutrino q e) = [2/3,-1/3,2/3,-1/3,0,-1,-1,0] := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp h
  norm_num [spectrum,familyWithNeutrino,family,Charges.neutrino,down,List.range_succ,Q,third]

def contribution (M g g' : ℝ) (K : Kind) (eligible : ℕ → Prop) (i : ℕ) :=
  if K.colours = 1 ∧ eligible i ∧ Q K i = 0 then width M (zCharge g g' (third K i) K.Y)
  else 0

def invisible (M g g' : ℝ) (K : Kind) (eligible : ℕ → Prop) :=
  ∑ i ∈ Finset.range K.partners, contribution M g g' K eligible i

variable {M g : ℝ} (g' : ℝ) (K : Kind) (eligible : ℕ → Prop)

theorem ratio (hg : 0 < g) (M : ℝ) (i : ℕ) :
    contribution M g g' K eligible i =
      if K.colours = 1 ∧ eligible i ∧ Q K i = 0 then
        (2*third K i)^2 * width M (zCharge g g' (1/2) (-(1/2))) else 0 := by
  unfold contribution
  split
  · next h =>
      have hy : K.Y = -third K i := by unfold Q at h; linarith [h.2.2]
      rw [hy,neutral_coupling hg,neutral_coupling hg,width,width]
      ring
  · rfl

theorem nonnegative (hM : 0 < M) (i : ℕ) :
    0 ≤ contribution M g g' K eligible i := by
  unfold contribution width
  split <;> positivity

theorem active (hg : 0 < g) (hM : 0 < M) :
    0 < invisible M g g' K eligible ↔
      K.colours = 1 ∧ K.Y ≠ 0 ∧
      ∃ i < K.partners, eligible i ∧ (i : ℝ) = ((K.partners : ℝ)-1)/2 + K.Y := by
  have hn := pos hg g'
  unfold invisible
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => nonnegative g' K eligible hM i)]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [ratio g' K eligible hg] at h
    split at h
    · next hc =>
        obtain ⟨hc,he,hq⟩ := hc
        unfold Q at hq
        refine ⟨hc,?_,i,Finset.mem_range.mp hi,he,by unfold third at hq; linarith⟩
        intro hz
        have : third K i = 0 := by linarith
        simp [this] at h
    · exact (lt_irrefl _ h).elim
  · rintro ⟨hc,hy,i,hi,he,hw⟩
    have ht : third K i = -K.Y := by unfold third; linarith
    have hq : Q K i = 0 := by rw [Q,ht,neg_add_cancel]
    refine ⟨i,Finset.mem_range.mpr hi,?_⟩
    rw [ratio g' K eligible hg,if_pos ⟨hc,he,hq⟩,ht,neutral_coupling hg,width]
    have := neg_ne_zero.mpr hy
    positivity

def total (M g g' : ℝ) (L : List Kind) :=
  (L.map fun k => invisible M g g' k (fun _ => True)).sum

theorem one_family {q e : ℝ} (h : Consistent (family q e)) (M g g' : ℝ) :
    let Γ := width M (zCharge g g' (1/2) (-(1/2)))
    total M g g' (family q e) = Γ ∧ total M g g' (familyWithNeutrino q e) = Γ := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp h
  norm_num [total,familyWithNeutrino,family,Charges.neutrino,down,invisible,Finset.sum_range_succ,
    contribution,Q,third,zCharge,width]

theorem copies {q e : ℝ} (h : Consistent (family q e)) (n : ℕ) (M g g' : ℝ) :
    total M g g' (List.replicate n (family q e)).flatten =
      n * width M (zCharge g g' (1/2) (-(1/2))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    have ha (A B : List Kind) : total M g g' (A ++ B) = total M g g' A + total M g g' B :=
      by simp [total]
    rw [ha,(one_family h M g g').1,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

end
end FromAxioms.ChiralCharges
