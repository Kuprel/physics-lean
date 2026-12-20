import math.EventQuantumWave

/-!
# A raw probability table need not choose a time orientation

The flat model has a reflection that preserves every entry of the
raw probability table. It exchanges two events of strictly negative
signed separation. No strict order determined invariantly by those
entries can choose between the two orientations for that pair.
-/

namespace Theory.EventGeometry
noncomputable section

variable {E : Type*}

def Invariant (P : Table E) (r : E → E → Prop) : Prop :=
  ∀ e : E ≃ E, (∀ x y, P (e x) (e y) = P x y) → ∀ x y, r (e x) (e y) ↔ r x y

def Orients (P : Table E) (r : E → E → Prop) : Prop :=
  ∀ x y, contrast P x y < 0 → (r x y ↔ ¬ r y x)

namespace Wave.Flat
open Matrix
open scoped ContDiff

abbrev Space := Point 2
def table : Table Space := sample (fun _ => 0) id

def reflection : Space ≃ Space where
  toFun z := (-z.1,-z.2.1,z.2.2)
  invFun z := (-z.1,-z.2.1,z.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem preserves (x y : Space) : table (reflection x) (reflection y) = table x y := by
  simp [table,sample,Gaussian.table,Fin.sum_univ_succ,prepare,compare,reflection]
  ring_nf

def a : Space := (1,-1,0)
def b : Space := (-1,1,0)

theorem timelike : contrast table a b = -8 := by
  rw [table,sample_interval]
  norm_num [a,b,interval,form]

theorem no_arrow : ¬ ∃ r : Space → Space → Prop, Invariant table r ∧ Orients table r := by
  rintro ⟨r,i,h⟩
  have k : r b a ↔ r a b := by
    simpa [reflection,a,b] using i reflection preserves a b
  have s := h a b (by rw [timelike]; norm_num)
  tauto

theorem exact : Exact table 2 :=
  (exact_iff table 2).mpr ⟨fun _ => 0,Equiv.refl Space,⟨contDiff_const,fun _ _ => rfl⟩,rfl⟩

theorem result : Valid table ∧ Born table ∧ (∀ x, Lorentzian (contrast table) x 2) ∧
    ¬ ∃ r : Space → Space → Prop, Invariant table r ∧ Orients table r :=
  ⟨(exact.result a).1,(exact.result a).2.1,fun x => (exact.result x).2.2.2.2.1,no_arrow⟩

end Wave.Flat
end
end Theory.EventGeometry
