import math.SliceRun
import physics.SliceSplit

/-!
# Sharp vector products with explicit complex gaps

One list can use many gap labels, or none at all. Choosing a common
finite set of labels for a bra and a ket allows the time-zero field
to be moved between them. This works even when either word is empty.
-/
namespace Theory.SliceRun
open SliceChain SliceTube
open BulkDistribution (Test)
open ScalarHamiltonian (K vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open ComplexClock (E mirror mirror_im mirror_mirror)
open HeatWords (domain)
open Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} {t : ℝ} {ht : Weak t}

variable (A : Model ht)
def stage (n : ℕ) : Row → K A
  | [] => vacuum A
  | (z,f)::w => E A z (SliceInsertion.op f A n (stage n w))

def run (w : Row) := limUnder atTop (fun n => stage A n w)

theorem stage_decode (n : ℕ) (z : ι → ℂ) (w : Word ι) :
    stage A n (decode z w) = vector A w n z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [step]
    change E A (fill z a.1) (SliceInsertion.op a.2 A n (stage A n (decode z w))) = _
    rw [ih]
    rfl

theorem run_decode [Fintype ι] {z : ι → ℂ} (p : z ∈ domain ι) (w : Word ι) :
    run A (decode z w) = V A w z := by
  simp only [run,stage_decode]
  exact (converges A w p).limUnder_eq

theorem limit {w : Row} (h : Regular w) :
    Tendsto (fun n => stage A n w) atTop (𝓝 (run A w)) := by
  obtain ⟨ι,inst,z,_,b,p,_,rfl⟩ := common [] w (by simp [Regular]) h
  let _ := inst
  simp only [stage_decode,run_decode A p]
  exact converges A _ p

@[simp] theorem nil : run A [] = vacuum A :=
  (show Tendsto (fun _ : ℕ => vacuum A) atTop (𝓝 (vacuum A)) from tendsto_const_nhds).limUnder_eq

theorem transfer {u v : Row} (p : Regular u) (q : Regular v) (f : Test) :
    ⟪run A ((0,f)::u),run A v⟫_ℂ = ⟪run A u,run A ((0,f)::v)⟫_ℂ := by
  obtain ⟨ι,inst,z,a,b,h,rfl,rfl⟩ := common u v p q
  let _ := inst
  have e := SliceSplit.transfer A a b f h
  simp only [SliceSplit.split,fill,SliceSplit.at_zero] at e
  change ⟪run A (decode (SliceSplit.flip z) ((none,f)::a)),run A (decode z b)⟫_ℂ =
    ⟪run A (decode (SliceSplit.flip z) a),run A (decode z ((none,f)::b))⟫_ℂ
  simp only [run_decode A h,run_decode A (SliceSplit.flip_mem h)]
  exact e

theorem commute {u v : Row} (p : Regular u) (q : Regular v) (f g : Test) :
    ⟪run A ((0,f)::u),run A ((0,g)::v)⟫_ℂ =
    ⟪run A ((0,g)::u),run A ((0,f)::v)⟫_ℂ := by
  have a (f : Test) : Regular ((0,f)::v) := (cons ..).mpr ⟨Or.inl rfl,q⟩
  rw [transfer A p (a g),transfer A p (a f)]
  obtain ⟨ι,inst,z,i,j,h,rfl,rfl⟩ := common u v p q
  let _ := inst
  have e := SliceSplit.commute A i j f g h
  simp only [SliceSplit.split,fill,SliceSplit.at_zero] at e
  change ⟪run A (decode (SliceSplit.flip z) i),run A (decode z ((none,f)::(none,g)::j))⟫_ℂ =
    ⟪run A (decode (SliceSplit.flip z) i),run A (decode z ((none,g)::(none,f)::j))⟫_ℂ
  simp only [run_decode A h,run_decode A (SliceSplit.flip_mem h)]
  exact e

end
end Theory.SliceRun
