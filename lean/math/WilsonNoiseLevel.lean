import math.WilsonLumpEffect
import math.WilsonFineLine
import math.WilsonGaussMoment
import math.WilsonNoiseRecursion
import math.WilsonNoiseBound
/-!
# The noise estimate with a constant which does not depend on the number of colours

Independent noise of the size √(p λ) on the links changes a line of level J in the normalised norm of level n by at
most a constant times 2^n √λ, if the plaquettes of the lines of all lower levels are small and if (2^n)^8 λ B^J is
small (`noise_fine`). The constant depends only on the number of axes, and the bound for ε only on m, on the dimension
and on the constant for the plaquettes.

The proof is an induction over the levels. The factors g_l are put on the links one after the other, and `Fine.walk`
adds the changes. The change of one step is bounded by `effect` (`stir_step`), and the size of the bound is computed
in `WilsonNoiseRecursion` from the distances of the lower levels from a flat field (`strain_small`).
-/

set_option autoImplicit false

namespace Theory.WilsonNoiseLevel
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh Theory.WilsonNoise
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonFineLine Theory.WilsonLump
open scoped Matrix Theory.WilsonPairNoise
noncomputable section

/-! ## Numbers -/

/-- The sum of the bounds for all steps of the walk. Here M is the number of steps, t the factor θ^J, g the bound for
the second differences and z the relative error of the first differences. -/
theorem walk_number {M q V t β α g z x L : ℝ} {n : ℕ} (M0 : 0 ≤ M) (hq : 1 ≤ q) (hM : M ≤ q * V) (t0 : 0 ≤ t)
    (h2 : V * t^2 ≤ 1) (h1 : V * t = β) (x0 : 0 ≤ x) (α0 : 0 ≤ α) (hα : α^2 = 18 * (2^n * x)) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (β0 : 0 ≤ β) (g0 : 0 ≤ g) (hg : g ≤ 256 * α^4 + L * (α^2 * (2 * ((2^n)^2 * √x))))
    (sx : 36 * (2^n * √x) ≤ 1) (small : (82944 + 36 * L) * ((2^n)^2 * (x * β)) ≤ 1) :
    M * (1/2 * ((t * (2 * α))^2 + t * (g * 2))) + √((2^(n+1) - 1) * (M * (t * α + t * (α * z))^2)) ≤
      20 * q * (2^n * √x) := by
  have Q1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have e2 : (2:ℝ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
  rw [e2]
  set Q : ℝ := 2^n
  set s : ℝ := √x
  have s0 : 0 ≤ s := Real.sqrt_nonneg x
  have ss : s * s = x := Real.mul_self_sqrt x0
  have q0 : 0 ≤ q := zero_le_one.trans hq
  have Q0 : 0 ≤ Q := zero_le_one.trans Q1
  have w0 : 0 ≤ q * (Q * s) := by positivity
  have s1 : s ≤ Q * s := le_mul_of_one_le_left s0 Q1
  have a1 : M * (2 * (t^2 * α^2)) ≤ q * (Q * s) := by
    calc M * (2 * (t^2 * α^2)) ≤ q * V * (2 * (t^2 * α^2)) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * q * α^2 * (V * t^2) := by ring
      _ ≤ 2 * q * α^2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = q * (Q * s) * (36 * s) := by rw [hα,← ss]; ring
      _ ≤ q * (Q * s) * 1 := mul_le_mul_of_nonneg_left (by linarith only [sx,s1]) w0
      _ = _ := mul_one _
  have a2 : M * (t * g) ≤ q * (Q * s) := by
    have b : β * g ≤ Q * s := by
      have c : g ≤ Q * s * (82944 * (Q^2 * x) + 36 * L * (Q^2 * x)) := by
        refine hg.trans ?_
        have e : 256 * α^4 + L * (α^2 * (2 * (Q^2 * s))) =
            82944 * (Q^2 * x) * (s * s) + Q * s * (36 * L * (Q^2 * x)) := by
          rw [show α^4 = (α^2)^2 by ring,hα,ss]
          ring
        have f : s * s ≤ Q * s * 1 := by
          have := mul_le_mul_of_nonneg_right (by linarith only [sx,s1,s0] : s ≤ 1) s0
          linarith only [this,s1]
        have f' := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 82944 * (Q^2 * x))
        rw [e]
        linarith only [f']
      calc β * g ≤ β * (Q * s * (82944 * (Q^2 * x) + 36 * L * (Q^2 * x))) := mul_le_mul_of_nonneg_left c β0
        _ = Q * s * ((82944 + 36 * L) * (Q^2 * (x * β))) := by ring
        _ ≤ Q * s * 1 := mul_le_mul_of_nonneg_left small (by positivity)
        _ = _ := mul_one _
    calc M * (t * g) ≤ q * V * (t * g) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = q * (β * g) := by rw [← h1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b q0
  have a3 : √((2 * Q - 1) * (M * (t * α + t * (α * z))^2)) ≤ 12 * q * (Q * s) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have b0 : (t * α + t * (α * z))^2 ≤ 4 * (t^2 * α^2) := by
      have c := mul_le_mul_of_nonneg_left z1 (by positivity : 0 ≤ t * α)
      have d := pow_le_pow_left₀ (by positivity) (by linarith only [c] : t * α + t * (α * z) ≤ 2 * (t * α)) 2
      linarith only [d]
    have b1 : M * (t * α + t * (α * z))^2 ≤ 72 * (q * (Q * x)) := by
      calc M * (t * α + t * (α * z))^2 ≤ q * V * (4 * (t^2 * α^2)) :=
            mul_le_mul hM b0 (sq_nonneg _) (M0.trans hM)
        _ = 4 * (q * α^2) * (V * t^2) := by ring
        _ ≤ 4 * (q * α^2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [hα]; ring
    have b2 : (2 * Q - 1) * (M * (t * α + t * (α * z))^2) ≤ (2 * Q) * (72 * (q * (Q * x))) :=
      mul_le_mul (by linarith only) b1 (by positivity) (by positivity)
    have b3 : (12 * q * (Q * s))^2 = 144 * q * (q * (Q^2 * x)) := by rw [← ss]; ring
    have b4 := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 144 * (q * (Q^2 * x)))
    rw [b3]
    linarith only [b2,b4]
  linarith only [a1,a2,a3,w0]

/-- The numbers of the recursion for the noise of the size √λ. -/
theorem noise_scale {m J n : ℕ} (hm : 2^40 ≤ 2*m+1) {θ c w x M : ℝ} (θ0 : 0 ≤ θ) (hθ : θ ≤ 1/(2*m+1)) (c0 : 0 ≤ c)
    (w0 : 0 ≤ w) (hM : 8 * (24 + 16 * (c * w)) ≤ M)
    (small : M * ((2^n)^2 * √(x*(2*m+1)^J)) ≤ 1) :
    Scale J θ c w (3 * √(2^(n+1) * x)) (24 + 16 * (c * w)) M (fun j => (2^n)^2 * √(x*(2*m+1)^j)) := by
  have B : ((2:ℝ)^40) ≤ 2*m+1 := by exact_mod_cast hm
  have B0 : (0:ℝ) < 2*m+1 := by positivity
  have r16 : 16 ≤ √(2*m+1 : ℝ) := Real.le_sqrt_of_sq_le ((by norm_num : (16:ℝ)^2 ≤ 2^40).trans B)
  have rr : √(2*m+1 : ℝ) * √(2*m+1 : ℝ) = 2*m+1 := Real.mul_self_sqrt B0.le
  have e (j : ℕ) : √(x*(2*m+1)^(j+1)) = √(x*(2*m+1)^j) * √(2*m+1 : ℝ) := by
    rw [pow_succ,← mul_assoc,Real.sqrt_mul' _ B0.le]
  refine ⟨θ0,c0,w0,by positivity,fun j => by positivity,fun j _ => ?_,fun j => ?_,small,?_,by linarith only,hM⟩
  · rw [e]
    have a := mul_le_mul_of_nonneg_left r16 (by positivity : 0 ≤ (2^n:ℝ)^2 * √(x*(2*m+1)^j))
    linarith only [a]
  · rw [e]
    have a : θ * √(2*m+1 : ℝ) ≤ 1/2 := by
      have b : θ * (2*m+1) ≤ 1 := by rwa [le_div_iff₀ B0] at hθ
      rw [← rr] at b
      have d := mul_le_mul_of_nonneg_left r16 (mul_nonneg θ0 (Real.sqrt_nonneg (2*m+1 : ℝ)))
      linarith only [b,d]
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2^n:ℝ)^2 * √(x*(2*m+1)^j))
    linarith only [b]
  · rw [pow_zero,mul_one]
    have Q1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have a : √(2^(n+1) * x) ≤ 2 * 2^n * √x := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (Real.sqrt_nonneg x)
      have p := mul_le_mul_of_nonneg_right Q1 (by positivity : (0:ℝ) ≤ 2 * 2^n)
      rw [pow_succ]
      linarith only [p,sq_nonneg ((2:ℝ)^n)]
    have b := mul_le_mul_of_nonneg_right Q1 (by positivity : (0:ℝ) ≤ 24 * (2^n * √x))
    have d : 0 ≤ 16 * (c * w) * ((2^n)^2 * √x) := by positivity
    linarith only [a,b,d]

/-! ## One step of the walk -/

/-- The statement of `effect` with the constant C. -/
def Effect [Extra] (A : Finset Axis) (m : ℕ) (C : ℝ) : Prop :=
  ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {u v w τ : Cell → Uni N}
  {g : Uni N} {l : Cell},
  l.2 ∈ A → (∀ c ∉ A, l.1 c = 0) → u l = τ l → v l = τ l * g → w l = τ l * g⁻¹ →
  (∀ e, e ≠ l → v e = u e ∧ w e = u e) → ∀ (J : ℕ) {e : Cell}, e.2 ∈ A →
  (∀ q, level q ((follow A m v τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)) ≤
    ratio A m^J * level q ((g : Matrix N N ℂ) - 1) +
      rests (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
  (∀ q, level q ((follow A m w τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)) ≤
    ratio A m^J * level q ((g : Matrix N N ℂ) - 1) +
      rests (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
  (∀ q, level q ((follow A m v τ J e : Matrix N N ℂ) + (follow A m w τ J e : Matrix N N ℂ) -
      (2:ℝ) • (follow A m u τ J e : Matrix N N ℂ)) ≤
    (ratio A m^J * level (q+1) ((g : Matrix N N ℂ) - 1))^2 +
      seconds (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
  (e ∉ near A (home m J l.1) → follow A m v τ J e = follow A m u τ J e ∧
    follow A m w τ J e = follow A m u τ J e)

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  {E : Finset Cell}

/-- The distances from a flat field for the three fields of one step, at the level j in the norm of level q. -/
def strain (R : Colour G N) (A : Finset Axis) (m : ℕ) (S : Finset E) (l : E) (j q : ℕ)
    (ω : (E → Uni N) × (Cell → G)) : ℝ :=
  unrest A m l.1.1 (field R ω.2) (part R S ω) (part R (insert l S) ω) (part R (insert l S) (mirror l ω)) j q

variable {R : Colour G N} {A : Finset Axis} {m : ℕ} [Nonempty N]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The bounds of `effect` for one step of the sum over the links. -/
theorem stir_step {C : ℝ} (h : Effect A m C) (hE : ∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0)
    {S : Finset E} {l : E} (hl : l ∉ S) (J n : ℕ) {e : Cell} (he : e.2 ∈ A)
    (ω : (E → Uni N) × (Cell → G)) :
    level n ((1/2 : ℝ) • (stir R A m J e (insert l S) ω - stir R A m J e (insert l S) (mirror l ω))) ≤
      ratio A m^J * level n ((ω.1 l : Matrix N N ℂ) - 1) +
        rests (ratio A m) C (fun q => level q ((ω.1 l : Matrix N N ℂ) - 1)) (fun j q => strain R A m S l j q ω) J n ∧
    level n ((1/2 : ℝ) • ((stir R A m J e (insert l S) ω - stir R A m J e S ω) +
        (stir R A m J e (insert l S) (mirror l ω) - stir R A m J e S ω))) ≤
      1/2 * ((ratio A m^J * level (n+1) ((ω.1 l : Matrix N N ℂ) - 1))^2 +
        seconds (ratio A m) C (fun q => level q ((ω.1 l : Matrix N N ℂ) - 1))
          (fun j q => strain R A m S l j q ω) J n) ∧
    (e ∉ near A (home m J l.1.1) → stir R A m J e (insert l S) ω = stir R A m J e S ω ∧
      stir R A m J e (insert l S) (mirror l ω) = stir R A m J e S ω) := by
  have hi : l ∈ insert l S := mem_insert_self l S
  have em : (mirror l ω).2 = ω.2 := rfl
  have half : |(1/2 : ℝ)| = 1/2 := abs_of_pos (by norm_num)
  obtain ⟨h1,h2,h3,h4⟩ := h (u := part R S ω) (v := part R (insert l S) ω) (w := part R (insert l S) (mirror l ω))
    (τ := field R ω.2) (g := ω.1 l) (l := l.1) (hE l.1 l.2).1 (hE l.1 l.2).2
    (part_out fun i hi q => hl (Subtype.ext q ▸ hi)) (part_in hi)
    (by rw [part_in hi,mirror_same,em])
    (fun f hf => ⟨part_insert hf,by rw [part_insert hf,part_mirror hl]⟩) J he
  refine ⟨?_,?_,fun hn => ?_⟩
  · have x := level_sub n ((follow A m (part R (insert l S) ω) (field R ω.2) J e : Matrix N N ℂ) -
      (follow A m (part R S ω) (field R ω.2) J e : Matrix N N ℂ))
        ((follow A m (part R (insert l S) (mirror l ω)) (field R ω.2) J e : Matrix N N ℂ) -
          (follow A m (part R S ω) (field R ω.2) J e : Matrix N N ℂ))
    rw [sub_sub_sub_cancel_right] at x
    refine (level_smul n _ _).trans ?_
    rw [half,stir,stir,em,sub_sub_sub_cancel_right]
    change _ ≤ ratio A m^J * level n ((ω.1 l : Matrix N N ℂ) - 1) +
      rests (ratio A m) C (fun q => level q ((ω.1 l : Matrix N N ℂ) - 1)) (unrest A m l.1.1 (field R ω.2)
        (part R S ω) (part R (insert l S) ω) (part R (insert l S) (mirror l ω))) J n
    linarith only [x,h1 n,h2 n]
  · refine (level_smul n _ _).trans ?_
    rw [half,stir,stir,stir,em]
    refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (h3 n)) (by norm_num)
    congr 1
    rw [two_smul]
    abel
  · obtain ⟨o1,o2⟩ := h4 hn
    rw [stir,stir,stir,em,o1,o2]
    exact ⟨rfl,rfl⟩

variable {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]

omit [IsTopologicalGroup G] [T2Space G] in
/-- The distances from a flat field are small if the plaquettes and the changes of the lines are small. -/
theorem strain_small (hγ : MeasurePreserving (fun g => g⁻¹) γ γ) {q i : ℕ} {b δ : ℝ}
    (hb : ∀ v, ∀ c ∈ A, ∀ c' ∈ A, Fine P q (fun y => plaq (knits A m i (field R y)) v c c') b)
    (hs : ∀ (S : Finset E) (e : Cell), e.2 ∈ A → Fine (stage γ E P) q (stir R A m i e S) δ)
    (S : Finset E) (l : E) : Small (stage γ E P) (2^(q+1)) (strain R A m S l i q)
      (patch A m * (A.card * (A.card * b) + A.card * (3*δ))) := by
  have hq := exponent_pos q
  have a (z : Axis → ℤ) (c : Axis) (hc : c ∈ A) (c' : Axis) (hc' : c' ∈ A) :
      Small (stage γ E P) (2^(q+1)) (fun ω => level q (plaq (knits A m i (field R ω.2)) (home m i l.1.1 + z) c c')) b :=
    (hb _ c hc c' hc').small.comp state_law
  have d (z : Axis → ℤ) (c : Axis) (hc : c ∈ A) : Small (stage γ E P) (2^(q+1)) (fun ω =>
      level q (stir R A m i (home m i l.1.1 + z,c) S ω) +
        level q (stir R A m i (home m i l.1.1 + z,c) (insert l S) ω) +
        level q (stir R A m i (home m i l.1.1 + z,c) (insert l S) (mirror l ω))) (3*δ) :=
    (((hs S _ hc).small.add hq (hs _ _ hc).small).add hq ((hs _ _ hc).small.comp (mirror_law hγ l))).mono
      (by ring_nf; exact le_rfl)
  have t := Small.sum (μ := stage γ E P) hq (s := brick A (9*m+4))
    (A := fun _ => A.card * (A.card * b) + A.card * (3*δ)) fun z _ =>
      ((Small.sum hq (s := A) (A := fun _ => A.card * b) fun c hc =>
        (Small.sum hq (s := A) (A := fun _ => b) fun c' hc' => a z c hc c' hc').mono (by simp)).mono
          (by simp)).add hq ((Small.sum hq (s := A) (A := fun _ => 3*δ) fun c hc => d z c hc).mono
            (B := A.card * (3*δ)) (by simp))
  exact (t.mono (by rw [sum_const,nsmul_eq_mul]; exact le_rfl)).of_eq fun _ => rfl

end

/-- The factor in the bound for the distances from a flat field. -/
def rate [Extra] (A : Finset Axis) (m : ℕ) (C₀ : ℝ) : ℝ :=
  patch A m * (A.card * (A.card * C₀) + A.card * (3 * (20 * crowd A)))

theorem rate_nonneg [Extra] {A : Finset Axis} {m : ℕ} {C₀ : ℝ} (hC : 0 ≤ C₀) : 0 ≤ rate A m C₀ := by
  unfold rate
  positivity

theorem rate_bound [Extra] {A : Finset Axis} {m : ℕ} {C₀ Q s z : ℝ} (hQ : 1 ≤ Q) (s0 : 0 ≤ s)
    (h : s ≤ z) : patch A m * (A.card * (A.card * (C₀ * (Q^2 * z))) + A.card * (3 * (20 * crowd A * (Q * s)))) ≤
      rate A m C₀ * (Q^2 * z) := by
  have a : Q * s ≤ Q^2 * z := mul_le_mul (le_self_pow₀ hQ (by norm_num)) h s0 (by positivity)
  have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (patch A m : ℝ) * (A.card * (3 * (20 * crowd A))))
  unfold rate
  linarith only [b]

/-- The factor of the block averages is positive. -/
theorem ratio_pos [Extra] {A : Finset Axis} {m : ℕ} : 0 < ratio A m := by
  have h : 0 < (brick A m).card := card_pos.mpr ⟨0,zero_brick⟩
  unfold ratio
  positivity

/-- **The noise estimate.** Let the noise g_l on the links have the size 3√(2^(n+1) x) in the norm of level n. If the
plaquettes of the lines of all levels i < J are at most C₀ (2^n)² √(x B^i) whenever (2^n)^8 x B^i ≤ ε, then the noise
changes a line of level J by at most 20 |crowd| 2^n √x, as long as (2^n)^8 x B^J ≤ 8^8 ε. The bound for ε depends only
on the axes A, on m and on C₀. -/
theorem noise_fine [Extra] {A : Finset Axis} (h2 : 2 ≤ A.card) {m : ℕ} (hm : 2^40 ≤ 2*m+1) {C₀ : ℝ} (hC : 0 ≤ C₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
        [Nonempty N] {R : Colour G N} {E : Finset Cell} {γ : Measure (Uni N)} [IsProbabilityMeasure γ]
        {P : Measure (Cell → G)} [IsProbabilityMeasure P] {x : ℝ}, (∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0) →
        MeasurePreserving (fun g => g⁻¹) γ γ → 0 ≤ x →
        (∀ n : ℕ, Fine γ n (fun g : Uni N => (g : Matrix N N ℂ) - 1) (3 * √(2^(n+1) * x))) →
        ∀ J : ℕ, (∀ i < J, ∀ n, Fit m ε x i n → ∀ v, ∀ c ∈ A, ∀ c' ∈ A,
          Fine P n (fun y => plaq (knits A m i (field R y)) v c c') (C₀*((2^n)^2*√(x*(2*m+1)^i)))) →
        ∀ n, Fit m (8^8*ε) x J n → ∀ (S : Finset E) (e : Cell), e.2 ∈ A →
          Fine (stage γ E P) n (stir R A m J e S) (20*crowd A*(2^n*√x)) := by
  classical
  have m1 : 1 ≤ m := by
    have : 2 ≤ 2^40 := by norm_num
    omega
  -- `positivity` should not look at this number
  have big : Fact (2^40 ≤ 2*m+1) := ⟨hm⟩
  clear hm
  obtain ⟨C,C0,eff⟩ : ∃ C, 0 ≤ C ∧ Effect A m C := by
    obtain ⟨C,C0,h⟩ := effect A m1
    exact ⟨C,C0,fun a b c d f g J e he => h a b c d f g J he⟩
  have hB0 : (0:ℝ) < 2*m+1 := by positivity
  have hB1 : (1:ℝ) ≤ 2*m+1 := by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  set θ : ℝ := ratio A m with hθ
  have θ0 : 0 < θ := ratio_pos
  let c : ℝ := C / θ
  have c0 : 0 ≤ c := div_nonneg C0 θ0.le
  have ec : C = c * θ := (div_mul_cancel₀ C θ0.ne').symm
  obtain ⟨w,hw⟩ : ∃ w, w = rate A m C₀ := ⟨_,rfl⟩
  have w0 : 0 ≤ w := (rate_nonneg hC).trans_eq hw.symm
  let K : ℝ := 24 + 16 * (c * w)
  have K0 : 0 ≤ K := by positivity
  let L : ℝ := c * (1024 * w + 32 * K)
  have L0 : 0 ≤ L := by positivity
  let M : ℝ := 8 * K + (82944 + 36 * L)
  have M1 : 1 ≤ M := by linarith only [K0,L0,(rfl : M = 8 * K + (82944 + 36 * L))]
  have M0 : 0 < M := zero_lt_one.trans_le M1
  refine ⟨(1/M)^2/8^8,by positivity,fun {ε} e0 hε => ?_⟩
  have root : √(8^8*ε) ≤ 1/M := by
    rw [le_div_iff₀ (by positivity)] at hε
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hε]⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R E γ _ P _ x hE hγ x0 ha J
  have grows (i : ℕ) : √x ≤ √(x*(2*m+1)^i) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right x0 (one_le_pow₀ hB1))
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    intro hb n fit S e he
    have Q1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    let y : ℕ → ℝ := fun j => (2^n)^2 * √(x*(2*m+1)^j)
    let α : ℝ := 3 * √(2^(n+1) * x)
    -- the number x B^J is small
    have top4 : (2^n:ℝ)^4 * √(x*(2*m+1)^J) ≤ 1/M := fit.small.trans root
    have top2 : y J ≤ 1/M := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Q1 (by norm_num))
      (Real.sqrt_nonneg _)).trans top4
    have topM : M * y J ≤ 1 := by
      rw [le_div_iff₀ M0] at top2
      linarith only [top2]
    have scale : Scale J θ c w α K M y := noise_scale big.out θ0.le (ratio_le h2) c0 w0
      (by linarith only [L0,(rfl : M = 8 * K + (82944 + 36 * L)),(rfl : K = 24 + 16 * (c * w))]) topM
    -- the sizes of the noise
    have sa (l : E) (i : ℕ) : Small (stage γ E P) (2^(n+i+1))
        (fun ω => level (n+i) ((ω.1 l : Matrix N N ℂ) - 1)) (2^i * α) := by
      refine ((ha (n+i)).small.comp (factor_law l)).mono ?_
      have a : √(2^(n+i+1) * x) ≤ 2^i * √(2^(n+1) * x) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        have p := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^i)
          (by positivity : 0 ≤ 2^i * (2^(n+1) * x))
        calc 2^(n+i+1) * x = 1 * (2^i * (2^(n+1) * x)) := by ring
          _ ≤ 2^i * (2^i * (2^(n+1) * x)) := p
          _ = _ := by ring
      calc 3 * √(2^(n+i+1) * x) ≤ 3 * (2^i * √(2^(n+1) * x)) := mul_le_mul_of_nonneg_left a (by norm_num)
        _ = 2^i * α := by simp only [α]; ring
    -- the distances from a flat field at the lower levels
    have sz (S : Finset E) (l : E) : ∀ j < J, ∀ i ≤ J-j+1, Small (stage γ E P) (2^(n+i+1))
        (strain R A m S l j (n+i)) (w * (4^i * y j)) := by
      intro j hj i hi
      have f : Fit m ε x j (n+i) := by
        refine Fit.down (n := n) (t := J-j) (r := J-j+1) big.out x0 ?_ (by omega) (by omega)
        rwa [Nat.add_sub_cancel' hj.le]
      have f' : Fit m (8^8*ε) x j (n+i) := f.mono (le_mul_of_one_le_left e0.le (by norm_num))
      refine (strain_small hγ (hb j hj (n+i) f)
        (fun S e he => ih j hj (fun i' h' => hb i' (h'.trans hj)) (n+i) f' S e he) S l).mono ?_
      have e4 : (4:ℝ)^i * (2^n)^2 = (2^(n+i))^2 := by
        rw [pow_add,mul_pow,← pow_mul 2 i 2,mul_comm i 2,pow_mul]
        norm_num
        ring
      refine (rate_bound (one_le_pow₀ (by norm_num)) (Real.sqrt_nonneg x) (grows j)).trans (le_of_eq ?_)
      simp only [hw,y]
      rw [← mul_assoc (4^i : ℝ),e4]
    -- the two parts of one step
    let g : ℝ := gain c w α K (y 0) J
    have g0 : 0 ≤ g := scale.gain_nonneg J
    let near' (l : E) : Prop := e ∈ near A (home m J l.1.1)
    let b : ℝ := 1/2 * ((θ^J * (2 * α))^2 + θ^J * (g * 2))
    let d : ℝ := θ^J * α + θ^J * (α * (K * y J))
    have cm (S : Finset E) (l : E) : Continuous fun ω => stir R A m J e S (mirror l ω) :=
      (stir_cont J e S).comp (mirror_cont l)
    have even (S : Finset E) (l : E) (hl : l ∉ S) : Fine (stage γ E P) n (fun ω => (1/2 : ℝ) •
        ((stir R A m J e (insert l S) ω - stir R A m J e S ω) +
          (stir R A m J e (insert l S) (mirror l ω) - stir R A m J e S ω))) b := by
      have z := scale.seconds_size (a := fun q ω => level q ((ω.1 l : Matrix N N ℂ) - 1)) (sa l) (sz S l)
        J 0 rfl 0 le_rfl
      have a : Small (stage γ E P) (2^(n+1)) (fun ω => (θ^J * level (n+1) ((ω.1 l : Matrix N N ℂ) - 1))^2)
          ((θ^J * (2^1 * α))^2) := ((sa l 1).const_mul (pow_nonneg θ0.le J)).sq_level
      refine Fine.of_small (((((stir_cont J e _).sub (stir_cont J e S)).add
        ((cm _ l).sub (stir_cont J e S)))).const_smul (1/2 : ℝ))
          (((a.add (exponent_pos _) z).const_mul (by norm_num : (0:ℝ) ≤ 1/2)).mono (le_of_eq ?_)) fun ω => ?_
      · simp only [b,g]
        norm_num
      · have h := (stir_step (R := R) eff hE hl J n he ω).2.1
        rw [ec] at h
        exact h
    have odd (S : Finset E) (l : E) (hl : l ∉ S) : Fine (stage γ E P) n (fun ω => (1/2 : ℝ) •
        (stir R A m J e (insert l S) ω - stir R A m J e (insert l S) (mirror l ω))) d := by
      have z := scale.rests_size (a := fun q ω => level q ((ω.1 l : Matrix N N ℂ) - 1)) (sa l) (sz S l)
        J le_rfl 0 (Nat.zero_le _)
      refine Fine.of_small (((stir_cont J e _).sub (cm _ l)).const_smul (1/2 : ℝ))
        ((((sa l 0).const_mul (pow_nonneg θ0.le J)).add (exponent_pos _) z).mono (le_of_eq ?_)) fun ω => ?_
      · simp only [d,pow_zero,one_mul]
      · have h := (stir_step (R := R) eff hE hl J n he ω).1
        rw [ec] at h
        exact h
    have walk := Fine.walk (μ := stage γ E P) (T := mirror) mirror_cont (mirror_law hγ) (X := stir R A m J e)
      (stir_cont J e) (stir_empty J e) (fun S l hl ω => by
        rw [stir,stir,part_mirror hl]
        rfl) (b := fun l => if near' l then b else 0) (c := fun l => if near' l then d else 0)
      (fun S l hl => by
        split_ifs with hn
        · exact even S l hl
        · refine Fine.zero.of_eq fun ω => ?_
          obtain ⟨o1,o2⟩ := (stir_step (R := R) eff hE hl J n he ω).2.2 hn
          rw [o1,o2,sub_self,add_zero,smul_zero])
      (fun S l hl => by
        split_ifs with hn
        · exact odd S l hl
        · refine Fine.zero.of_eq fun ω => ?_
          obtain ⟨o1,o2⟩ := (stir_step (R := R) eff hE hl J n he ω).2.2 hn
          rw [o1,o2,sub_self,smul_zero]) S
    refine walk.mono ?_
    have s1 : ∑ l ∈ S, (if near' l then b else 0) = (S.filter near').card * b := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    have s2 : ∑ l ∈ S, (if near' l then d else 0)^2 = (S.filter near').card * d^2 := by
      have : ∀ l ∈ S, (if near' l then d else 0)^2 = if near' l then d^2 else 0 := fun l _ => by
        split_ifs
        · rfl
        · exact zero_pow two_ne_zero
      rw [sum_congr rfl this,← sum_filter,sum_const,nsmul_eq_mul]
    rw [s1,s2]
    -- the numbers
    have q1 : (1:ℝ) ≤ crowd A := by exact_mod_cast crowd_pos (card_pos.mp (by omega : 0 < A.card))
    have y0 := scale.y0 J
    have Ky : K * y J ≤ 1 := by
      have a := mul_le_mul_of_nonneg_right scale.top y0
      have p : 0 ≤ K * y J := mul_nonneg K0 y0
      linarith only [a,p,topM]
    have sx : 36 * (2^n * √x) ≤ 1 := by
      have a : (2:ℝ)^n * √x ≤ y J :=
        mul_le_mul (le_self_pow₀ Q1 (by norm_num)) (grows J) (Real.sqrt_nonneg x) (by positivity)
      have b := mul_le_mul_of_nonneg_right (by linarith only [K0,L0,(rfl : M = 8 * K + (82944 + 36 * L))] : 36 ≤ M) y0
      linarith only [a,b,topM]
    have small : (82944 + 36 * L) * ((2^n)^2 * (x * (2*m+1)^J)) ≤ 1 := by
      have a : (2^n:ℝ)^2 * (x * (2*m+1)^J) ≤ y J * y J := by
        have r := Real.mul_self_sqrt (by positivity : 0 ≤ x * (2*m+1:ℝ)^J)
        have p := mul_le_mul_of_nonneg_right (one_le_pow₀ Q1 : (1:ℝ) ≤ (2^n)^2)
          (by positivity : 0 ≤ (2^n:ℝ)^2 * (x * (2*m+1)^J))
        calc (2^n:ℝ)^2 * (x * (2*m+1)^J) ≤ (2^n)^2 * ((2^n)^2 * (x * (2*m+1)^J)) := by linarith only [p]
          _ = (2^n)^2 * ((2^n)^2 * (√(x * (2*m+1)^J) * √(x * (2*m+1)^J))) := by rw [r]
          _ = y J * y J := by simp only [y]; ring
      have b : y J ≤ 1 := top2.trans ((div_le_one M0).mpr M1)
      have f := mul_le_mul_of_nonneg_left b y0
      have h := mul_le_mul_of_nonneg_left (a.trans f) (by positivity : 0 ≤ 82944 + 36 * L)
      have k := mul_nonneg K0 y0
      have o : M * y J = 8 * (K * y J) + (82944 + 36 * L) * y J := by simp only [M]; ring
      linarith only [h,k,o,topM]
    have hα : α^2 = 18 * (2^n * x) := by
      simp only [α]
      rw [mul_pow,Real.sq_sqrt (by positivity),pow_succ]
      ring
    have hg : g ≤ 256 * α^4 + L * (α^2 * (2 * ((2^n)^2 * √x))) := by
      simp only [g,gain,y,pow_zero,mul_one]
      have p : 0 ≤ L * (α^2 * ((2^n)^2 * √x * (2 * (1/2)^J))) := by positivity
      linarith only [p,(rfl : L = c * (1024 * w + 32 * K))]
    exact walk_number (Nat.cast_nonneg _) q1 (near_card hE J e S) (pow_nonneg θ0.le J) (ratio_sq h2 J) (ratio_one J) x0
      (by positivity) hα (mul_nonneg K0 y0) Ky (by positivity) g0 hg sx small

end
end Theory.WilsonNoiseLevel
