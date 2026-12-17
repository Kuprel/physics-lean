import FromAxioms.SliceSplit

/-!
# Sharp vector products with explicit complex gaps

One list can use many gap labels, or none at all. Choosing a common
finite set of labels for a bra and a ket allows the time-zero field
to be moved between them. This works even when either word is empty.
-/
namespace FromAxioms.SliceRun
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

abbrev Row := List (ℂ × Test)
def Good (z : ℂ) := z = 0 ∨ z.im < 0
def Regular (w : Row) := ∀ a ∈ w, Good a.1

theorem Good.nonpos {z : ℂ} (p : Good z) : z.im ≤ 0 := by
  rcases p with rfl|p
  · exact le_rfl
  exact p.le

theorem Good.add {z w : ℂ} (p : Good z) (q : Good w) : Good (z+w) := by
  rcases p with rfl|p
  · simpa using q
  exact Or.inr (by rw [Complex.add_im]; exact add_neg_of_neg_of_nonpos p q.nonpos)

theorem Good.mirrored {z : ℂ} (p : Good z) : Good (mirror z) := by
  rcases p with rfl|p
  · left; simp [mirror]
  right; rwa [mirror_im]

theorem cons (z : ℂ) (f : Test) (w : Row) :
    Regular ((z,f)::w) ↔ Good z ∧ Regular w := by simp [Regular]

def decode (z : ι → ℂ) (w : Word ι) : Row := w.map fun a => (fill z a.1,a.2)

theorem regular {z : ι → ℂ} (p : z ∈ domain ι) (w : Word ι) : Regular (decode z w) := by
  intro a ha
  obtain ⟨⟨g,f⟩,_,rfl⟩ := List.mem_map.mp ha
  cases g with
  | none => exact Or.inl rfl
  | some i => exact Or.inr (p i)

theorem common (u v : Row) (p : Regular u) (q : Regular v) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (a b : Word ι),
      z ∈ domain ι ∧ decode (SliceSplit.flip z) a = u ∧ decode z b = v := by
  classical
  let S := ((u.map fun a => mirror a.1) ++ v.map Prod.fst).toFinset.filter (fun z => z.im < 0)
  let z : ↥S → ℂ := fun i => i.val
  let lab (w : ℂ) : Option ↥S := if h : w ∈ S then some ⟨w,h⟩ else none
  have na : (0:ℂ) ∉ S := by simp [S]
  refine ⟨↥S,inferInstance,z,u.map (fun a => (lab (mirror a.1),a.2)),
    v.map (fun a => (lab a.1,a.2)),fun i => (Finset.mem_filter.mp i.property).2,?_,?_⟩
  · rw [decode,List.map_map]
    refine (List.map_congr_left (g := id) (fun a ha => ?_)).trans (List.map_id _)
    change (fill (SliceSplit.flip z) (lab (mirror a.1)),a.2) = a
    rcases p a ha with h|h
    · simp [h,lab,mirror,na,fill]
      exact Prod.ext h.symm rfl
    have k : mirror a.1 ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),by rwa [mirror_im]⟩
    simp only [lab,dif_pos k,fill]
    exact Prod.ext (mirror_mirror _) rfl
  rw [decode,List.map_map]
  refine (List.map_congr_left (g := id) (fun a ha => ?_)).trans (List.map_id _)
  change (fill z (lab a.1),a.2) = a
  rcases q a ha with h|h
  · simp [h,lab,na,fill]
    exact Prod.ext h.symm rfl
  have k : a.1 ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),h⟩
  simp [lab,k,fill,z]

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
end FromAxioms.SliceRun
