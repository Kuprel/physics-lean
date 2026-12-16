import FromAxioms.ResidualGauge

/-!
# The two physical polarizations

Permute the spatial axes so that k₃ is nonzero. No rotation or special
direction of the null wave is assumed. On the TT slice the entries
h₁₁ and h₁₂ are then free, and the remaining entries are forced.
-/
namespace FromAxioms.WavePolarizations
noncomputable section
open Forces ResidualGauge

def block (a b c d e f : ℝ) : Tensor :=
  ![![0,0,0,0], ![0,a,b,d], ![0,b,c,e], ![0,d,e,f]]

theorem equations (k : ResidualGauge.Vector) (a b c d e f : ℝ) :
    TT k (block a b c d e f) ↔
    k 1 * a + k 2 * b + k 3 * d = 0 ∧ k 1 * b + k 2 * c + k 3 * e = 0 ∧
    k 1 * d + k 2 * e + k 3 * f = 0 ∧ a + c + f = 0 := by
  constructor
  · intro ht
    have h := ht.transverse
    have he := And.intro (congrFun h 1) (And.intro (congrFun h 2)
      (And.intro (congrFun h 3) ht.traceless))
    simpa [tr, contract, sgn, Fin.sum_univ_four, block] using he
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [contract, sgn, Fin.sum_univ_four, block, h1, h2, h3]
    · simpa [tr, sgn, Fin.sum_univ_four, block] using h4

variable {k : ResidualGauge.Vector} {h g : Tensor}

theorem shape (ht : TT k h) :
    h = block (h 1 1) (h 1 2) (h 2 2) (h 1 3) (h 2 3) (h 3 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, ht.temporal, fun l => ht.sym l 0, ht.sym 2 1, ht.sym 3 1, ht.sym 3 2]

theorem amplitudes (hz : k 3 ≠ 0) (a b : ℝ) :
    ∃! H, TT k H ∧ H 1 1 = a ∧ H 1 2 = b := by
  have hn : k 2 ^ 2 + k 3 ^ 2 ≠ 0 := by positivity
  let c := -((k 1 ^ 2 + k 3 ^ 2) * a + 2 * k 1 * k 2 * b) / (k 2 ^ 2 + k 3 ^ 2)
  let d := -(k 1 * a + k 2 * b) / k 3
  let e := -(k 1 * b + k 2 * c) / k 3
  have hc : (k 2 ^ 2 + k 3 ^ 2) * c + (k 1 ^ 2 + k 3 ^ 2) * a + 2 * k 1 * k 2 * b = 0 := by
    unfold c
    rw [mul_div_cancel₀ _ hn]
    ring
  have hd : k 1 * a + k 2 * b + k 3 * d = 0 := by
    unfold d
    rw [ mul_div_cancel₀ _ hz, add_neg_cancel]
  have he : k 1 * b + k 2 * c + k 3 * e = 0 := by
    unfold e
    rw [mul_div_cancel₀ _ hz, add_neg_cancel]
  refine ⟨block a b c d e (-(a+c)), ⟨(equations ..).mpr ⟨hd,he,?_,add_neg_cancel _⟩,rfl,rfl⟩, ?_⟩
  · apply mul_left_cancel₀ hz
    linear_combination k 1 * hd + k 2 * he - hc
  · rintro H ⟨ht,rfl,rfl⟩
    have heq := ht
    rw [shape ht] at heq
    obtain ⟨hd',he',hf',hs⟩ := (equations ..).mp heq
    have hC : H 2 2 = c := by
      apply mul_left_cancel₀ hn
      linear_combination k 1 * hd' + k 2 * he' - k 3 * hf' + k 3 ^ 2 * hs - hc
    have hD : H 1 3 = d := by
      apply mul_left_cancel₀ hz
      linear_combination hd' - hd
    have hE : H 2 3 = e := by
      apply mul_left_cancel₀ hz
      linear_combination he' - he - k 2 * hC
    have hF : H 3 3 = -(H 1 1 + c) := by linarith
    exact (shape ht).trans (by rw [hC, hD, hE, hF])

abbrev Axes := Equiv.Perm (Fin 4)
def permute (p : Axes) (h : Tensor) : Tensor := fun i j => h (p i) (p j)

theorem permuted {p : Axes} (hp : p 0 = 0) (ht : TT k h) : TT (k ∘ p) (permute p h) := by
  have hs (i) : sgn i = sgn (p i) := by
    have s (j) : sgn j = if j = 0 then -1 else 1 := by fin_cases j <;> norm_num [sgn]
    have hi : p i = 0 ↔ i = 0 := by rw [← hp, p.injective.eq_iff, hp]
    simp only [s, hi]
  constructor
  · exact fun i j => ht.sym (p i) (p j)
  · funext j
    simp [permute, hp, ht.temporal]
  · funext j
    simp only [contract, Function.comp_apply, permute]
    calc
      _ = ∑ i, sgn (p i) * k (p i) * h (p i) (p j) := Finset.sum_congr rfl
        (fun i _ => congrArg (fun s => s * k (p i) * h (p i) (p j)) (hs i))
      _ = 0 := (Equiv.sum_comp p (fun i => sgn i * k i * h i (p j))).trans
        (congrFun ht.transverse (p j))
  · unfold tr permute
    calc
      _ = ∑ i, sgn (p i) * h (p i) (p i) :=
        Finset.sum_congr rfl (fun i _ => congrArg (· * h (p i) (p i)) (hs i))
      _ = 0 := (Equiv.sum_comp p (fun i => sgn i * h i i)).trans ht.traceless

theorem choose_axes (hk : k ≠ 0) (hn : ksq k = 0) :
    ∃ p : Axes, p 0 = 0 ∧ k (p 3) ≠ 0 := by
  have ht := time_ne hk hn
  have hx : ∃ i, i ≠ (0 : Fin 4) ∧ k i ≠ 0 := by
    by_contra! hh
    simp only [ksq, Fin.sum_univ_four, sgn_0, hh 1 (by decide), hh 2 (by decide),
      hh 3 (by decide)] at hn
    nlinarith [sq_pos_of_ne_zero ht]
  obtain ⟨i,hi,hk'⟩ := hx
  exact ⟨Equiv.swap i 3, Equiv.swap_apply_of_ne_of_ne hi.symm (by decide), by simpa using hk'⟩

def modes (p : Axes) (k : ResidualGauge.Vector) (h : Tensor) :=
  let H := representative k h
  (H (p 1) (p 1), H (p 1) (p 2))

/-- The map from vacuum solutions to pairs of amplitudes is onto.
Its fibers are precisely the orbits of the residual gauge transformations. -/
theorem two_modes (hk : k ≠ 0) (hn : ksq k = 0) :
    ∃ p : Axes, p 0 = 0 ∧
      (∀ a b : ℝ, ∃ H, TT k H ∧ einstein k H = 0 ∧ modes p k H = (a,b)) ∧
      ∀ h g, Sym h → Sym g → einstein k h = 0 → einstein k g = 0 →
        (Equivalent k h g ↔ modes p k h = modes p k g) := by
  obtain ⟨p,hp,hz⟩ := choose_axes hk hn
  have ht := time_ne hk hn
  have hu := amplitudes (k := k ∘ p) hz
  refine ⟨p, hp, ?_, ?_⟩
  · intro a b
    obtain ⟨H,hH,ha,hb⟩ := (hu a b).exists
    let G := permute p.symm H
    have hg : TT k G := by
      have he := permuted (p := p.symm) (by rw [Equiv.symm_apply_eq, hp]) hH
      simpa [Function.comp_def, G] using he
    refine ⟨G, hg, hg.vacuum hk hn, ?_⟩
    have fixg : representative k G = G := fixes ht hg.temporal 0 (by
      funext i j
      simp [pureGauge])
    simp [modes, fixg, G, permute, ha, hb]
  · intro h g sh sg vh vg
    rw [class_iff ht]
    constructor
    · intro he
      simp [modes, he]
    · intro he
      have tha := permuted hp (transverse_traceless hk hn sh vh)
      have tga := permuted hp (transverse_traceless hk hn sg vg)
      have eq := (hu _ _).unique ⟨tha, rfl, rfl⟩
        ⟨tga, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
      funext i j
      simpa [permute] using congrFun (congrFun eq (p.symm i)) (p.symm j)

/-- For propagation along the third axis these are the usual plus
and cross components in the transverse plane. -/
theorem along_axis (h₁ : k 1 = 0) (h₂ : k 2 = 0) (hz : k 3 ≠ 0) (ht : TT k h) :
    h = block (h 1 1) (h 1 2) (-(h 1 1)) 0 0 0 := by
  apply (amplitudes hz (h 1 1) (h 1 2)).unique ⟨ht, rfl, rfl⟩
  exact ⟨(equations ..).mpr (by simp [h₁, h₂]), rfl, rfl⟩

end
end FromAxioms.WavePolarizations
