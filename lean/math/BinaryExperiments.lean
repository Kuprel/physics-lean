import math.StateFromTests

/-!
# Binary probability tables

A joint distribution of two binary variables has three free entries.
The marginals and one cell determine the other three cells. At nonzero
mass, division gives both conditional distributions with no regularity
assumption. A joint experiment can also carry redundant, invisible data.
-/
namespace Theory.BinaryExperiments
open StateFromTests Set
noncomputable section

abbrev Probability := Icc (0:ℝ) 1

/-- Two marginals and the mass of the joint yes event. -/
structure Table where
  p : Probability
  q : Probability
  r : ℝ
  yes : r ∈ Icc 0 p.val
  no : q.val - r ∈ Icc 0 (1 - p.val)

def product (p q : Probability) : Table where
  p := p
  q := q
  r := p.val * q.val
  yes := ⟨mul_nonneg p.property.1 q.property.1,
    mul_le_of_le_one_right p.property.1 q.property.2⟩
  no := by
    rw [show q.val - p.val * q.val = (1-p.val) * q.val by ring]
    exact ⟨mul_nonneg (sub_nonneg.mpr p.property.2) q.property.1,
      mul_le_of_le_one_right (sub_nonneg.mpr p.property.2) q.property.2⟩

def binary : Experiment Probability Probability Table Unit Unit where
  left := Table.p
  right := Table.q
  read p _ := p.val
  bit q _ := q.val
  both z _ _ := z.r
  probLeft p _ := p.property
  probBit q _ := q.property
  yes z _ _ := z.yes
  no z _ _ := z.no

theorem conditional {p r : ℝ} (hp : 0 < p) (hr : r ∈ Icc 0 p) :
    ∃ q : Probability, r = p * q.val := by
  exact ⟨⟨r/p,div_nonneg hr.1 hp.le,(div_le_one hp).mpr hr.2⟩,
    (mul_div_cancel₀ r hp.ne').symm⟩

theorem table_ext (z w : Table) (hp : z.p.val = w.p.val)
    (hq : z.q.val = w.q.val) (hr : z.r = w.r) : z = w := by
  have p := Subtype.ext hp
  have q := Subtype.ext hq
  cases z
  cases w
  simp only [Table.mk.injEq] at *
  exact ⟨p,q,hr⟩

/-- A pair of separate readings with specified marginal maps.
The joint label can be more or less informative than the readings. -/
def paired {S B J : Type*} (l : J → S) (r : J → B)
    (f : S → Probability) (g : B → Probability) : Experiment S B J Unit Unit where
  left := l
  right := r
  read s _ := (f s).val
  bit b _ := (g b).val
  both z _ _ := (product (f (l z)) (g (r z))).r
  probLeft s _ := (f s).property
  probBit b _ := (g b).property
  yes z _ _ := (product (f (l z)) (g (r z))).yes
  no z _ _ := (product (f (l z)) (g (r z))).no

def low : Probability := ⟨0,le_rfl,zero_le_one⟩
def high : Probability := ⟨1,zero_le_one,le_rfl⟩
def half : Probability := ⟨1/2,by norm_num,by norm_num⟩
def probe (_ : Fin 1) : Unit := ()

theorem separated : Function.Injective (coords binary probe) :=
  fun _ _ h => Subtype.ext (congrFun h 0)

/-- The only bit preparation has probability one half, but conditioning
in a perfectly correlated joint table would require probability one. -/
def locked : Experiment Unit Unit Unit Unit Unit where
  left := id
  right := id
  read _ _ := 1/2
  bit _ _ := 1/2
  both _ _ _ := 1/2
  probLeft _ _ := by norm_num
  probBit _ _ := by norm_num
  yes _ _ _ := by norm_num
  no _ _ _ := by norm_num

abbrev Punctured := Ioc (0:ℝ) 1

def punctured : Experiment Unit Punctured Punctured Unit Unit :=
  paired (fun _ => ()) id (fun _ => low) fun x => ⟨x.val,x.property.1.le,x.property.2⟩

theorem missing_limit : ¬ IsClosed (range (coords punctured probe)) := by
  let f : ℝ → Fin 1 → ℝ := fun t _ => t
  have h : f ⁻¹' range (coords punctured probe) = Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      have e : y.val = x := congrFun hy 0
      exact e ▸ y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  intro closed
  have k := closed.preimage (show Continuous f by unfold f; fun_prop)
  rw [h] at k
  have hz : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  rw [k.closure_eq] at hz
  exact lt_irrefl _ hz.1

end
end Theory.BinaryExperiments
