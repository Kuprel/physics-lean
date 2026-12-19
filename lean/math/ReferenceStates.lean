import math.StateFromTests

/-!
# Reference preparations and joint probabilities

Factorization against one reference suffices to transfer separation from
joint records to marginal readings. An extreme marginal rules out a
nontrivial conditional split. A deterministic marginal needs only
nonnegative cells.
-/
namespace Theory.StateFromTests
open Set
noncomputable section

variable {S B J T U : Type*} (E : Experiment S B J T U)
  {n : ℕ} {tests : Fin n → U}

/-- A finite projection need only resolve the fiber over the chosen
extreme point, and only up to equality of readings. -/
theorem extreme_of_coords {b : B}
    (pureBit : coords E tests b ∈ (range (coords E tests)).extremePoints ℝ)
    (resolve : ∀ c, coords E tests c = coords E tests b → E.bit c = E.bit b) :
    E.bit b ∈ (range E.bit).extremePoints ℝ := by
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ ⟨p,q,hp,hq,sum,h⟩
  apply resolve
  apply pureBit.2 (mem_range_self u) (mem_range_self v)
  exact ⟨p,q,hp,hq,sum,funext fun i => congrFun h (tests i)⟩

/-- The full set of readings may have infinitely many coordinates. -/
theorem extreme_reading {X I : Type*} [Nonempty X] (f : X → I → ℝ)
    (compact : IsCompact (range f)) :
    ∃ x, f x ∈ (range f).extremePoints ℝ := by
  obtain ⟨v,hv⟩ := compact.extremePoints_nonempty (range_nonempty f)
  obtain ⟨x,rfl⟩ := hv.1
  exact ⟨x,hv⟩

/-- The four entries of a binary table are nonnegative exactly on
this interval of joint probabilities. Both endpoints are attainable. -/
theorem cell_interval (p b q : ℝ) :
    (q ∈ Icc 0 p ∧ b - q ∈ Icc 0 (1-p)) ↔ q ∈ Icc (max 0 (p+b-1)) (min p b) := by
  simp only [mem_Icc,max_le_iff,le_min_iff]
  constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- The freedom left in a joint cell is the least of the four
marginal outcome probabilities. -/
theorem cell_width (p b : ℝ) :
    min p b - max 0 (p+b-1) = min (min p (1-p)) (min b (1-b)) := by
  rw [← min_sub_sub_left,sub_zero,← min_sub_sub_right,
    show p - (p+b-1) = 1-b by ring,show b - (p+b-1) = 1-p by ring]
  ac_rfl

theorem cell_forced {p b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    min p b = max 0 (p+b-1) ↔ (p = 0 ∨ p = 1) ∨ (b = 0 ∨ b = 1) := by
  rw [← sub_eq_zero,cell_width]
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ min x (1-x) :=
    le_min hx.1 (sub_nonneg.mpr hx.2)
  have e (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y = 0 ↔ x = 0 ∨ y = 0 := by
    rw [le_antisymm_iff,min_le_iff,and_iff_left (le_min hx hy)]
    exact or_congr ⟨fun h => le_antisymm h hx,Eq.le⟩ ⟨fun h => le_antisymm h hy,Eq.le⟩
  rw [e _ _ (h p hp) (h b hb),e _ _ hp.1 (sub_nonneg.mpr hp.2),
    e _ _ hb.1 (sub_nonneg.mpr hb.2),sub_eq_zero,sub_eq_zero,eq_comm (a := 1) (b := p),
    eq_comm (a := 1) (b := b)]

theorem product_mem {p b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    p*b ∈ Icc (max 0 (p+b-1)) (min p b) := by
  refine ⟨max_le (mul_nonneg hp.1 hb.1) ?_,
    le_min (mul_le_of_le_one_right hp.1 hb.2) (mul_le_of_le_one_left hb.1 hp.2)⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hb.2)]

/-- Independence is forced by the marginals alone exactly when
one of the two events is deterministic. -/
theorem product_iff {p b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∀ q, q ∈ Icc 0 p → b - q ∈ Icc 0 (1-p) → q = p*b) ↔
      (p = 0 ∨ p = 1) ∨ (b = 0 ∨ b = 1) := by
  have prod := product_mem hp hb
  rw [← cell_forced hp hb]
  constructor
  · intro fixed
    have eq (q) (h : q ∈ Icc (max 0 (p+b-1)) (min p b)) : q = p*b := by
      obtain ⟨yes,no⟩ := (cell_interval _ _ _).mpr h
      exact fixed q yes no
    exact (eq _ (right_mem_Icc.mpr (prod.1.trans prod.2))).trans
      (eq _ (left_mem_Icc.mpr (prod.1.trans prod.2))).symm
  intro fixed q yes no
  exact (subsingleton_Icc_of_ge fixed.le) ((cell_interval _ _ _).mp ⟨yes,no⟩) prod

/-- A deterministic marginal fixes a joint cell to its product value. -/
theorem deterministic_cell (z : J) (e : T) (f : U)
    (det : (E.read (E.left z) e = 0 ∨ E.read (E.left z) e = 1) ∨
      (E.bit (E.right z) f = 0 ∨ E.bit (E.right z) f = 1)) :
    E.both z e f = E.read (E.left z) e * E.bit (E.right z) f :=
  (product_iff (E.probLeft _ e) (E.probBit _ f)).mpr det _ (E.yes z e f) (E.no z e f)

private theorem endpoint_mem (z : Bool) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    let q := if z then min (1/2) b else max 0 (1/2 + b - 1)
    q ∈ Icc 0 (1/2) ∧ b - q ∈ Icc 0 (1-1/2) := by
  have h := product_mem (p := 1/2) (by norm_num) hb
  apply (cell_interval _ _ _).mpr
  cases z
  · exact left_mem_Icc.mpr (h.1.trans h.2)
  · exact right_mem_Icc.mpr (h.1.trans h.2)

/-- The two endpoint choices have the same marginal readings. The
first event has probability one half for both preparations. -/
def endpointTables (r : U → ℝ) (prob : ∀ f, r f ∈ Icc (0:ℝ) 1) :
    Experiment Bool Unit Bool Unit U where
  left := id
  right _ := ()
  read _ _ := 1/2
  bit _ := r
  both z _ f := if z then min (1/2) (r f) else max 0 (1/2 + r f - 1)
  probLeft _ _ := by norm_num
  probBit _ := prob
  yes z _ f := (endpoint_mem z (prob f)).1
  no z _ f := (endpoint_mem z (prob f)).2

/-- A single mixed coordinate lets joint readings distinguish the
two endpoints even though their marginal tables are identical. -/
theorem endpoints_injective {r : U → ℝ} (prob : ∀ f, r f ∈ Icc (0:ℝ) 1)
    {f : U} (mixed : 0 < r f ∧ r f < 1) :
    Function.Injective (endpointTables r prob).both := by
  have ne : min (1/2) (r f) ≠ max 0 (1/2 + r f - 1) := by
    rw [Ne,cell_forced (by norm_num) (prob f)]
    norm_num [mixed.1.ne',mixed.2.ne]
  intro x y same
  have at_f := congrFun (congrFun same ()) f
  cases x <;> cases y
  · rfl
  · exact (ne at_f.symm).elim
  · exact (ne at_f).elim
  · rfl

/-- Only genuinely mixed rows require a pair of conditional readings. -/
theorem factor_of_split (z : J) (e : T)
    (pureBit : E.bit (E.right z) ∈ (range E.bit).extremePoints ℝ)
    (split : let p := E.read (E.left z) e
      0 < p → p < 1 → ∃ u v, (∀ f, E.both z e f = p * E.bit u f) ∧
        ∀ f, E.bit (E.right z) f - E.both z e f = (1-p) * E.bit v f)
    (f : U) : E.both z e f = E.read (E.left z) e * E.bit (E.right z) f := by
  obtain ⟨lo,hi⟩ := E.probLeft (E.left z) e
  rcases lo.eq_or_lt with h|h
  · exact deterministic_cell E z e f (.inl (.inl h.symm))
  rcases hi.eq_or_lt with k|k
  · exact deterministic_cell E z e f (.inl (.inr k))
  obtain ⟨u,v,hu,hv⟩ := split h k
  have seg : E.bit (E.right z) ∈ openSegment ℝ (E.bit u) (E.bit v) := by
    refine ⟨_,_,h,sub_pos.mpr k,by ring,?_⟩
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hu,← hv]
    ring
  rw [← pureBit.2 (mem_range_self u) (mem_range_self v) seg]
  exact hu f

/-- Test injectivity using only the records with one fixed right
reading. The right-hand label itself may vary. -/
theorem injective_iff_on_reference (r : U → ℝ)
    (pair : ∀ x, ∃ z, E.left z = x ∧ E.bit (E.right z) = r)
    (indep : ∀ z, E.bit (E.right z) = r → ∀ e f,
      E.both z e f = E.read (E.left z) e * E.bit (E.right z) f) :
    Function.Injective E.read ↔
      ∀ z w, E.bit (E.right z) = r → E.bit (E.right w) = r →
        E.read (E.left z) = E.read (E.left w) → E.both z = E.both w → E.left z = E.left w := by
  refine ⟨fun inj _ _ _ _ h _ => inj h,?_⟩
  intro separate x y h
  obtain ⟨z,hx,hz⟩ := pair x
  obtain ⟨w,hy,hw⟩ := pair y
  have left : E.read (E.left z) = E.read (E.left w) := by rw [hx,hy,h]
  refine hx.symm.trans ((separate z w hz hw left ?_).trans hy)
  funext e f
  rw [indep z hz,indep w hw,left,hz,hw]

/-- With a binary reference reading, equality of the two marginal
tables already fixes all cells. Only the left marginal must be recovered. -/
theorem deterministic_reference (r : U → ℝ) (det : ∀ f, r f = 0 ∨ r f = 1)
    (pair : ∀ x, ∃ z, E.left z = x ∧ E.bit (E.right z) = r) :
    Function.Injective E.read ↔
      ∀ z w, E.bit (E.right z) = r → E.bit (E.right w) = r →
        E.read (E.left z) = E.read (E.left w) → E.both z = E.both w → E.left z = E.left w :=
  injective_iff_on_reference E r pair fun z hz e f =>
    deterministic_cell E z e f (.inr (by rw [hz]; exact det f))

end
end Theory.StateFromTests
