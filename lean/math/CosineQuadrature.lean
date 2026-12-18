import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
Exact quadrature for finite cosine sums. No regularity or asymptotic
equidistribution hypotheses enter the construction.
-/
noncomputable section
namespace Theory.CosineQuadrature

open Real

/-- One common list of positive times kills every listed nonzero frequency
    at every initial time. The induction appends a half-period translate. -/
theorem half_period_rule (S : Finset ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧
      ∀ w ∈ S, w ≠ 0 → ∀ a : ℝ, (∑ i, cos (w * (t i + a))) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, fun _ => 1, fun _ => one_pos, by simp⟩
  | @insert w S _ ih =>
    obtain ⟨n, hn, t, ht, h⟩ := ih
    by_cases hw : w = 0
    · refine ⟨n, hn, t, ht, ?_⟩
      intro v hv hne
      exact h v ((Finset.mem_insert.mp hv).resolve_left (fun he => hne (he.trans hw))) hne
    let d := Real.pi / w
    have hd : w * d = Real.pi := mul_div_cancel₀ _ hw
    let t₁ := fun i => t i + |d|
    let t₂ := fun i => t i + |d| + d
    refine ⟨n+n, by omega, Fin.append t₁ t₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases (motive := fun j => 0 < Fin.append t₁ t₂ j) ?_ ?_ i
      · intro j
        simp only [Fin.append_left, t₁]
        exact add_pos_of_pos_of_nonneg (ht j) (abs_nonneg _)
      · intro j
        simp only [Fin.append_right, t₂]
        linarith [ht j, neg_le_abs d]
    · intro v hv hne a
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, t₁, t₂]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show v * (t i + |d| + d + a) = v * (t i + |d| + a) + Real.pi by
              linear_combination hd, Real.cos_add_pi, add_neg_cancel]
      · simp only [add_assoc]
        rw [h v hv hne, h v hv hne, add_zero]

end Theory.CosineQuadrature

noncomputable section
namespace Theory.CosineQuadrature

/-- All quadratures annihilating a fixed finite set of nonconstant cosine
    modes give the indicated mean. This treats frequency collisions exactly. -/
def HasCT (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ S : Finset ℝ, ∀ (n : ℕ) (t : Fin n → ℝ),
    (∀ w ∈ S, w ≠ 0 → (∑ i, Real.cos (w * t i)) = 0) →
      (∑ i, f (t i)) = (n : ℝ)*m

namespace HasCT
variable {f g : ℝ → ℝ} {m k : ℝ}

theorem const (x : ℝ) : HasCT (fun _ => x) x :=
  ⟨∅, fun n t _ => by simp⟩

theorem cosine (w : ℝ) :
    HasCT (fun t => Real.cos (w*t)) (if w = 0 then 1 else 0) := by
  classical
  by_cases hw : w = 0
  · simpa [hw] using const 1
  refine ⟨{w}, fun n t h => ?_⟩
  simpa [hw] using h w (by simp) hw

theorem add (hf : HasCT f m) (hg : HasCT g k) :
    HasCT (fun t => f t + g t) (m+k) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨s ∪ r, fun n t h => ?_⟩
  rw [Finset.sum_add_distrib, hs n t (fun w hw => h w (Finset.mem_union_left _ hw)),
      hr n t (fun w hw => h w (Finset.mem_union_right _ hw)), mul_add]

theorem scale (hf : HasCT f m) (a : ℝ) :
    HasCT (fun t => a * f t) (a*m) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun n t h => ?_⟩
  rw [← Finset.mul_sum, hs n t h]
  ring

theorem sub (hf : HasCT f m) (hg : HasCT g k) :
    HasCT (fun t => f t - g t) (m-k) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (M : ι → ℝ)
    (h : ∀ i ∈ s, HasCT (F i) (M i)) :
    HasCT (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pair (u v : ℝ) :
    HasCT (fun t => Real.cos (u*t) * Real.cos (v*t))
      (((if u + v = 0 then 1 else 0) + (if u - v = 0 then 1 else 0)) / 2) := by
  have h := ((cosine (u+v)).add (cosine (u-v))).scale (1/2)
  convert h using 1
  · funext t
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  · ring

/-- A single strictly positive time list can realize any finite set of
    constant coefficients simultaneously, including the normalization. -/
theorem simultaneous {ι : Type*} [Fintype ι]
    (F : ι → ℝ → ℝ) (M : ι → ℝ) (h : ∀ i, HasCT (F i) (M i)) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ, (∀ j, 0 < t j) ∧
      ∀ i, (∑ j, F i (t j)) = (n : ℝ) * M i := by
  classical
  unfold HasCT at h
  choose S hS using h
  obtain ⟨n, hn, t, ht, hzero⟩ :=
    half_period_rule (Finset.univ.biUnion S)
  refine ⟨n, hn, t, ht, fun i => hS i n t ?_⟩
  intro w hw hne
  simpa only [add_zero] using
    hzero w (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩) hne 0

end HasCT
end Theory.CosineQuadrature

/-! Keeping track of which additive subgroup can carry the frequencies of
    a polynomial lets one handle the two parity classes separately. -/
noncomputable section
namespace Theory.CosineQuadrature

open Real

theorem HasCT.unique {f : ℝ → ℝ} {a b : ℝ} (h₁ : HasCT f a) (h₂ : HasCT f b) : a = b := by
  classical
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨r, hr⟩ := h₂
  obtain ⟨n, hn, t, _, h⟩ := half_period_rule (s ∪ r)
  have hz (w) (hw : w ∈ s ∪ r) (hne : w ≠ 0) : (∑ i, cos (w*t i)) = 0 := by
    simpa using h w hw hne 0
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')
  exact (hs n t fun w hw => hz w (Finset.mem_union_left _ hw)).symm.trans
    (hr n t fun w hw => hz w (Finset.mem_union_right _ hw))

inductive CosPoly (S : AddSubgroup ℝ) : (ℝ → ℝ) → Prop where
  | wave {w : ℝ} (h : w ∈ S) : CosPoly S (fun t => cos (w*t))
  | add {f g : ℝ → ℝ} (hf : CosPoly S f) (hg : CosPoly S g) :
      CosPoly S (fun t => f t + g t)
  | scale (a : ℝ) {f : ℝ → ℝ} (hf : CosPoly S f) : CosPoly S (fun t => a * f t)

namespace CosPoly

variable {S R : AddSubgroup ℝ} {f g : ℝ → ℝ}

theorem const (S : AddSubgroup ℝ) (a : ℝ) : CosPoly S (fun _ => a) := by
  simpa using (CosPoly.wave S.zero_mem).scale a

theorem sub (hf : CosPoly S f) (hg : CosPoly S g) : CosPoly S (fun t => f t - g t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (h : ∀ i ∈ s, CosPoly S (F i)) :
    CosPoly S (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const S 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem product_waves (u v t : ℝ) :
    cos (u*t) * cos (v*t) = 1/2 * (cos ((u+v)*t) + cos ((u-v)*t)) := by
  rw [add_mul, sub_mul, cos_add, cos_sub]
  ring

theorem mul (hf : CosPoly S f) (hg : CosPoly S g) : CosPoly S (fun t => f t * g t) := by
  induction hf with
  | @wave u hu =>
    induction hg with
    | @wave v hv =>
      simp_rw [product_waves]
      exact ((wave (S.add_mem hu hv)).add (wave (S.sub_mem hu hv))).scale _
    | add _ _ a b => simpa only [mul_add] using a.add b
    | scale c _ a => simpa only [mul_left_comm] using a.scale c
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale c _ a => simpa only [mul_assoc] using a.scale c

theorem shifted (hf : CosPoly S f) (u : ℝ) :
    ∃ a, HasCT (fun t => f t * cos (u*t)) a := by
  induction hf with
  | wave h => exact ⟨_, HasCT.pair _ _⟩
  | add _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    exact ⟨x+y, by simpa only [add_mul] using hx.add hy⟩
  | scale c _ a =>
    obtain ⟨x,hx⟩ := a
    exact ⟨c*x, by simpa only [mul_assoc] using hx.scale c⟩

def atom (w : ℝ) : ℝ := if w = 0 then 1 else 0

private theorem atom_add (h : Disjoint S R) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ R) :
    atom (u+v) = atom u * atom v := by
  by_cases a : u = 0
  · simp [a, atom]
  have hn : u + v ≠ 0 := by
    intro he
    apply a
    apply AddSubgroup.disjoint_def.mp h hu
    rw [eq_neg_of_add_eq_zero_left he]
    exact R.neg_mem hv
  simp [hn,a,atom]

theorem product_ct (h : Disjoint S R) {u v p q : ℝ} (hu : u ∈ S) (hv : v ∈ R)
    (hp : p ∈ S) (hq : q ∈ R) :
    HasCT (fun t => cos (p*t) * cos (q*t) * cos ((u+v)*t))
      (((atom (p+u)+atom (p-u))/2) * ((atom (q+v)+atom (q-v))/2)) := by
  have he := ((HasCT.pair (p+q) (u+v)).add (HasCT.pair (p-q) (u+v))).scale (1/2)
  change HasCT _ ((1/2)*((atom (p+q+(u+v))+atom (p+q-(u+v)))/2 +
    (atom (p-q+(u+v))+atom (p-q-(u+v)))/2)) at he
  have hneg (x : ℝ) : atom (-x) = atom x := by simp [atom]
  rw [show p+q+(u+v) = (p+u)+(q+v) by ring,
      show p+q-(u+v) = (p-u)+(q-v) by ring,
      show p-q+(u+v) = (p+u)+(-(q-v)) by ring,
      show p-q-(u+v) = (p-u)+(-(q+v)) by ring,
      atom_add h (S.add_mem hp hu) (R.add_mem hq hv),
      atom_add h (S.sub_mem hp hu) (R.sub_mem hq hv),
      atom_add h (S.add_mem hp hu) (R.neg_mem (R.sub_mem hq hv)),
      atom_add h (S.sub_mem hp hu) (R.neg_mem (R.add_mem hq hv)), hneg, hneg] at he
  convert he using 1
  · funext t
    rw [product_waves p q]
    ring
  · ring

end CosPoly
end Theory.CosineQuadrature

end

noncomputable section
namespace Theory.CosineQuadrature.CosPoly
open Real
variable {S R : AddSubgroup ℝ} {f g : ℝ → ℝ} {u v x y : ℝ}

/-- Exact separation of the two parity classes, including shifted moments. -/
theorem factor (h : Disjoint S R) (hu : u ∈ S) (hv : v ∈ R)
    (hf : CosPoly S f) (hg : CosPoly R g)
    (hx : HasCT (fun t => f t * cos (u*t)) x)
    (hy : HasCT (fun t => g t * cos (v*t)) y) :
    HasCT (fun t => f t * g t * cos ((u+v)*t)) (x*y) := by
  induction hf generalizing x with
  | @wave p hp =>
    have ex := hx.unique (HasCT.pair p u)
    subst x
    induction hg generalizing y with
    | @wave q hq =>
      have ey := hy.unique (HasCT.pair q v)
      subst y
      exact product_ct h hu hv hp hq
    | @add g₁ g₂ hg₁ hg₂ ha hb =>
      obtain ⟨a, ea⟩ := hg₁.shifted v
      obtain ⟨b, eb⟩ := hg₂.shifted v
      have ey : y = a+b := hy.unique (by simpa only [add_mul] using ea.add eb)
      rw [ey]
      simpa only [mul_add, add_mul] using (ha ea).add (hb eb)
    | @scale c g₁ hg₁ ha =>
      obtain ⟨a, ea⟩ := hg₁.shifted v
      have ey : y = c*a := hy.unique (by simpa only [mul_assoc] using ea.scale c)
      rw [ey]
      convert (ha ea).scale c using 1
      · funext t
        ring
      · ring
  | @add f₁ f₂ hf₁ hf₂ ha hb =>
    obtain ⟨a, ea⟩ := hf₁.shifted u
    obtain ⟨b, eb⟩ := hf₂.shifted u
    have ex : x = a+b := hx.unique (by simpa only [add_mul] using ea.add eb)
    rw [ex]
    simpa only [add_mul] using (ha ea).add (hb eb)
  | @scale c f₁ hf₁ ha =>
    obtain ⟨a, ea⟩ := hf₁.shifted u
    have ex : x = c*a := hx.unique (by simpa only [mul_assoc] using ea.scale c)
    rw [ex]
    simpa only [mul_assoc] using (ha ea).scale c

end Theory.CosineQuadrature.CosPoly

end

/-! Correction of a finite cosine table by a positive trigonometric polynomial.
The index set takes a single representative of each opposite pair. -/
noncomputable section
namespace Theory.CosineQuadrature

variable {ι : Type*} [Fintype ι]

theorem correction_in {S : AddSubgroup ℝ} (w : ι → ℝ) (hinj : Function.Injective w)
    (hn : ∀ i, w i ≠ 0) (hopp : ∀ i j, w i + w j ≠ 0)
    (F : ℝ → ℝ) (M T : ℝ) (H u : ι → ℝ)
    (hf : ∀ t, 0 ≤ F t) (hm : HasCT F M)
    (hh : ∀ i, HasCT (fun t => F t * Real.cos (w i*t)) (H i))
    (hpoly : CosPoly S F) (hw : ∀ i, w i ∈ S)
    (hslack : M + ∑ i, 2 * |H i - T * u i| < T) :
    ∃ W : ℝ → ℝ, CosPoly S W ∧ (∀ t, 0 < W t) ∧ HasCT W T ∧
      ∀ i, HasCT (fun t => W t * Real.cos (w i*t)) (T * u i) := by
  classical
  let e := fun i => H i - T * u i
  let f := fun i t => (2 * e i) * Real.cos (w i*t)
  let W := fun t => F t + (T-M) - ∑ i, f i t
  have hc (i : ι) : HasCT (fun t => Real.cos (w i*t)) 0 := by
    simpa [hn i] using HasCT.cosine (w i)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · exact (hpoly.add (CosPoly.const S _)).sub
      (CosPoly.sum _ f fun i _ => (CosPoly.wave (hw i)).scale _)
  · intro t
    have hle : (∑ i, f i t) ≤ ∑ i, 2 * |e i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        f i t ≤ |f i t| := le_abs_self _
        _ = 2 * |e i| * |Real.cos (w i*t)| := by simp [f, abs_mul]
        _ ≤ 2 * |e i| := mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    change M + ∑ i, 2 * |e i| < T at hslack
    dsimp [W]
    linarith [hf t]
  · have hz : HasCT (fun t => ∑ i, f i t) 0 := by
      have h := HasCT.sum Finset.univ f (fun _ => 0) (fun i _ => by
        simpa [f] using (hc i).scale (2*e i))
      simpa using h
    have h := (hm.add (HasCT.const (T-M))).sub hz
    rw [show M + (T-M) - 0 = T by ring] at h
    exact h
  · intro j
    have hprod (i : ι) :
        HasCT (fun t => f i t * Real.cos (w j*t)) (if i = j then e j else 0) := by
      have h := (HasCT.pair (w i) (w j)).scale (2 * e i)
      by_cases hij : i = j
      · subst i
        simp only [hopp, ↓reduceIte, sub_self, zero_add] at h
        rw [show 2 * e j * (1/2) = e j by ring] at h
        simpa only [f, mul_assoc, ↓reduceIte] using h
      · simpa [f, mul_assoc, hopp, sub_eq_zero, hinj.eq_iff, hij] using h
    have hs : HasCT (fun t => (∑ i, f i t) * Real.cos (w j*t)) (e j) := by
      have h := HasCT.sum Finset.univ (fun i t => f i t * Real.cos (w j*t))
        (fun i => if i = j then e j else 0) (fun i _ => hprod i)
      simpa [Finset.sum_mul] using h
    have h := ((hh j).add ((hc j).scale (T-M))).sub hs
    rw [show H j + (T-M)*0 - e j = T * u j by dsimp [e]; ring] at h
    simpa only [W, sub_mul, add_mul] using h

end Theory.CosineQuadrature

end
