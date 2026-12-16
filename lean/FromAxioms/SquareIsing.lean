import FromAxioms.Peierls

/-!
# Spontaneous magnetization in the square-lattice Ising model

The spin sum has fixed plus exterior. Identify each configuration with
its disagreement bonds, then prove monotonicity under enlargement by the
four functions theorem. The Peierls bound stays positive in the limit
of centered squares.
-/
namespace FromAxioms.SquareIsing
open Classical Peierls Finset Real Filter Topology
noncomputable section
abbrev Site := ℕ × ℕ
abbrev State := Finset Site

def sites (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def start (e : Edge) : Site := (e.1,e.2.1)
def finish (e : Edge) : Site := if e.2.2 then (e.1,e.2.1+1) else (e.1+1,e.2.1)
def mark (A : State) (p : Site) : Bit := if p ∈ A then 1 else 0
def cut (n : ℕ) (A : State) := (Peierls.box n).filter (fun e => mark A (finish e) ≠ mark A (start e))

variable {n : ℕ} {A : State} {S : Walls}

theorem gradient (sub : A ⊆ sites n) (e : Edge) :
    bit (cut n A) e = mark A (finish e) - mark A (start e) := by
  by_cases he : e ∈ Peierls.box n
  · have eq : e ∈ cut n A ↔ mark A (finish e) ≠ mark A (start e) := by simp [cut,he]
    unfold bit
    split_ifs with f
    · exact (show ∀ x y : Bit, x ≠ y → 1 = x - y by decide) _ _ (eq.mp f)
    · rw [not_ne_iff.mp (mt eq.mpr f),sub_self]
  · have h : start e ∉ A := by
      intro m
      have z := sub m
      simp [sites,start] at z
      simp [Peierls.box] at he
      omega
    have k : finish e ∉ A := by
      intro m
      have z := sub m
      unfold finish at z
      split at z <;> simp [sites] at z <;> simp [Peierls.box] at he <;> omega
    have nh : e ∉ cut n A := fun hx => he (mem_filter.mp hx).1
    simp [bit,mark,h,k,nh]

theorem cut_config (sub : A ⊆ sites n) : cut n A ∈ configs n := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_,?_,?_⟩
  · intro x
    have e (i) : (i,0) ∉ A := fun h => by simpa [sites] using sub h
    simp [h,gradient sub,start,finish,mark,e]
  · intro y
    have e (j) : (0,j) ∉ A := fun h => by simpa [sites] using sub h
    simp [v,gradient sub,start,finish,mark,e]
  · intro x y
    simp [h,v,gradient sub,start,finish]

theorem recover (sub : A ⊆ sites n) (x y : ℕ) : spin (cut n A) x y = mark A (x,y) := by
  have hz : (0,y) ∉ A := fun h => by simpa [sites] using sub h
  unfold spin
  simp only [h,gradient sub,start,finish,Bool.false_eq_true,ite_false]
  rw [sum_range_sub (fun i => mark A (i,y)),show mark A (0,y) = 0 by simp [mark,hz],sub_zero]

def decode (n : ℕ) (S : Walls) :=
  (sites n).filter (fun p => spin S p.1 p.2 ≠ 0)

theorem recover_wall (c : S ∈ configs n) : cut n (decode n S) = S := by
  obtain ⟨sub,cl⟩ := mem_filter.mp c
  have b := mem_powerset.mp sub
  have site (x y : ℕ) : mark (decode n S) (x,y) = spin S x y := by
    by_cases here : (x,y) ∈ sites n
    · simp only [mark,decode,mem_filter,here,true_and]
      exact (show ∀ v : Bit, (if v ≠ 0 then 1 else 0) = v by decide) _
    · have out := outside cl b x y (by simp [sites] at here; omega)
      simp [mark,decode,here,out]
  ext ⟨x,y,d⟩
  have hit (e : Edge) : bit S e ≠ 0 ↔ e ∈ S := by simp [bit]
  by_cases he : (x,y,d) ∈ Peierls.box n
  · cases d
    · simp only [cut,mem_filter,he,true_and,start,finish,Bool.false_eq_true,ite_false,site,right,
        ne_eq,add_eq_left]
      exact hit _
    · simp only [cut,mem_filter,he,true_and,start,finish,ite_true,site,up cl,ne_eq,add_eq_left]
      exact hit _
  · simp [cut,he,show (x,y,d) ∉ S from fun h => he (b h)]

/-- Each minus-spin set has weight q per disagreeing bond, where
q = exp(−2βJ). The all-plus configuration has weight one. -/
def weight (n : ℕ) (q : ℝ) (A : State) := q^(cut n A).card
def pin (U : State) (p : Site) := U.powerset.filter (p ∈ ·)

theorem bijection (q : ℝ) (n a b : ℕ) :
    (∑ A ∈ (sites n).powerset, weight n q A) = partition n q ∧
    (∑ A ∈ pin (sites n) (a,b), weight n q A) = down n a b q := by
  have inv (A : State) (ha : A ⊆ sites n) : decode n (cut n A) = A := by
    ext ⟨x,y⟩
    simp [decode,recover ha,mark]
    exact fun h => ha h
  have inj : Set.InjOn (cut n) ((sites n).powerset : Set State) := by
    intro X hx Y hy e
    rw [← inv X (mem_powerset.mp hx),e,inv Y (mem_powerset.mp hy)]
  constructor
  · refine sum_bij (fun A _ => cut n A) (fun A h => cut_config (mem_powerset.mp h))
      (fun _ h _ k => inj h k) ?_ (fun _ _ => rfl)
    exact fun S c => ⟨_,mem_powerset.mpr (filter_subset _ _),recover_wall c⟩
  · refine sum_bij (fun A _ => cut n A) ?_ (fun _ h _ k =>
      inj (mem_filter.mp h).1 (mem_filter.mp k).1) ?_ (fun _ _ => rfl)
    · intro A h
      obtain ⟨ha,hp⟩ := mem_filter.mp h
      have sub := mem_powerset.mp ha
      exact mem_filter.mpr ⟨cut_config sub,by simp [recover sub,mark,hp]⟩
    · intro S h
      obtain ⟨c,neg⟩ := mem_filter.mp h
      have inside : (a,b) ∈ sites n := by
        by_contra nh
        have hb := mem_filter.mp c
        exact neg (outside hb.2 (mem_powerset.mp hb.1) a b (by simp [sites] at nh; omega))
      exact ⟨decode n S,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        mem_filter.mpr ⟨inside,neg⟩⟩,recover_wall c⟩

theorem attractive (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) (A B : State) :
    weight n q A * weight n q B ≤ weight n q (A ∩ B) * weight n q (A ∪ B) := by
  unfold weight
  rw [← pow_add,← pow_add]
  apply pow_le_pow_of_le_one hq h1
  simp only [cut,card_filter,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases x : finish e ∈ A <;> by_cases y : finish e ∈ B <;>
    by_cases z : start e ∈ A <;> by_cases t : start e ∈ B <;>
    norm_num [mark,x,y,z,t]

open scoped FinsetFamily

theorem enlarge {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) (p : Site) (sub : A ⊆ sites n) :
    (∑ X ∈ pin A p, weight n q X) * (∑ Y ∈ (sites n).powerset, weight n q Y) ≤
    (∑ X ∈ A.powerset, weight n q X) * ∑ Y ∈ pin (sites n) p, weight n q Y := by
  have pos : 0 ≤ weight n q := fun S => pow_nonneg hq _
  have hs : pin A p ⊆ (sites n).powerset :=
    (filter_subset _ _).trans (powerset_mono.mpr sub)
  have est := Finset.four_functions_theorem (sites n) pos pos pos pos
    (fun X _ Y _ => attractive n hq h1 X Y) hs (Subset.refl _)
  refine est.trans (mul_le_mul ?_ ?_ (sum_nonneg fun i _ => pos i)
    (sum_nonneg fun i _ => pos i))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
    intro C hc
    obtain ⟨X,hx,Y,_,rfl⟩ := mem_infs.mp hc
    exact mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp (mem_filter.mp hx).1))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
    intro C hc
    obtain ⟨X,hx,Y,hy,rfl⟩ := mem_sups.mp hc
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp (hs hx))
      (mem_powerset.mp hy)),mem_union_left _ (mem_filter.mp hx).2⟩

def shift (p : Site) : Site := (p.1+1,p.2+1)
def move (e : Edge) : Edge := (e.1+1,e.2.1+1,e.2.2)

theorem shift_inj : Function.Injective shift := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [shift]

theorem move_inj : Function.Injective move := by
  rintro ⟨a,b,r⟩ ⟨c,d,s⟩
  simp [move]

theorem nested (n : ℕ) : (sites n).image shift ⊆ sites (n+2) := by
  rw [image_subset_iff]
  intro p h
  simp [sites,shift] at h ⊢
  omega

theorem shifted (A : State) (p : Site) : shift p ∈ A.image shift ↔ p ∈ A := by
  simp only [mem_image,shift_inj.eq_iff,exists_eq_right]

theorem translation {q : ℝ} (sub : A ⊆ sites n) :
    weight (n+2) q (A.image shift) = weight n q A := by
  have eq (p : Site) : mark (A.image shift) (shift p) = mark A p := by
    simp only [mark,shifted]
  have e : cut (n+2) (A.image shift) = (cut n A).image move := by
    ext ⟨x,y,d⟩
    constructor
    · intro he
      have diff := (mem_filter.mp he).2
      have active : finish (x,y,d) ∈ A.image shift ∨ start (x,y,d) ∈ A.image shift := by
        by_contra! no
        simp [mark,no] at diff
      have loc : 0 < x ∧ 0 < y ∧ x ≤ n+1 ∧ y ≤ n+1 := by
        rcases active with f|f <;> obtain ⟨p,hp,e⟩ := mem_image.mp f <;>
          have z := sub hp <;> simp [sites] at z <;>
          cases d <;> simp [shift,start,finish] at e <;> omega
      cases x with
      | zero => omega
      | succ x =>
        cases y with
        | zero => omega
        | succ y =>
          refine mem_image.mpr ⟨(x,y,d),mem_filter.mpr ⟨by simp [Peierls.box]; omega,?_⟩,rfl⟩
          have s : finish (x+1,y+1,d) = shift (finish (x,y,d)) := by cases d <;> rfl
          rw [s,show start (x+1,y+1,d) = shift (start (x,y,d)) from rfl,eq,eq] at diff
          exact diff
    · intro he
      obtain ⟨⟨u,v,r⟩,hu,a⟩ := mem_image.mp he
      simp [move] at a
      obtain ⟨rfl,rfl,rfl⟩ := a
      obtain ⟨hb,hf⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨by simp [Peierls.box] at hb ⊢; omega,?_⟩
      have s : finish (u+1,v+1,r) = shift (finish (u,v,r)) := by cases r <;> rfl
      rw [s,show start (u+1,v+1,r) = shift (start (u,v,r)) from rfl,eq,eq]
      exact hf
  rw [weight,weight,e,card_image_of_injective _ move_inj]

theorem comparison {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) (n a b : ℕ) :
    down n a b q / partition n q ≤ down (n+2) (a+1) (b+1) q / partition (n+2) q := by
  rw [div_le_div_iff₀ (positive _ hq) (positive _ hq)]
  let U := (sites n).image shift
  have z : (∑ X ∈ U.powerset, weight (n+2) q X) = partition n q := by
    unfold U
    rw [powerset_image,sum_image (image_injective shift_inj).injOn,← (bijection q n a b).1]
    exact sum_congr rfl fun S hs => translation (mem_powerset.mp hs)
  have m : pin U (a+1,b+1) = (pin (sites n) (a,b)).image (fun X => X.image shift) := by
    unfold U pin
    rw [powerset_image,filter_image]
    simp only [show (a+1,b+1) = shift (a,b) from rfl,shifted]
  have w := enlarge hq.le h1 (a+1,b+1) (nested n)
  rw [m,sum_image (image_injective shift_inj).injOn,z,
    (bijection q (n+2) (a+1) (b+1)).1,(bijection q (n+2) (a+1) (b+1)).2] at w
  have u : ∑ X ∈ pin (sites n) (a,b), weight (n+2) q (X.image shift) = down n a b q := by
    rw [← (bijection q n a b).2]
    exact sum_congr rfl fun S hs => translation (mem_powerset.mp (mem_filter.mp hs).1)
  rwa [u,mul_comm (partition n q)] at w

/-- The thermodynamic limit at the center of growing plus-boundary
squares exists and is at least one third for all sufficiently large β. -/
theorem spontaneous {J : ℝ} (hj : 0 < J) :
    ∀ᶠ β in atTop, ∃ m : ℝ, 1/3 ≤ m ∧
      Tendsto (fun k : ℕ => magnetization (2*k+1) (k+1) (k+1) β J) atTop (𝓝 m) := by
  filter_upwards [uniform hj,eventually_gt_atTop (0:ℝ)] with β b hb
  let f := fun k : ℕ => magnetization (2*k+1) (k+1) (k+1) β J
  have anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro k
    have e := comparison (exp_pos (-(2*β*J))) (exp_le_one_iff.mpr (by nlinarith))
      (2*k+1) (k+1) (k+1)
    unfold f magnetization
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left e zero_le_two) _
  have low (k : ℕ) : 1/3 ≤ f k := b _ _ _
  have bound : BddBelow (Set.range f) := ⟨1/3,by rintro _ ⟨k,rfl⟩; exact low k⟩
  exact ⟨_,le_ciInf low,tendsto_atTop_ciInf anti bound⟩

end
end FromAxioms.SquareIsing
