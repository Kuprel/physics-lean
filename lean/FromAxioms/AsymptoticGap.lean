import FromAxioms.SchwingerMass

/-!
# Reconstruction from large-time correlations alone

There is no dimension, lattice or coupling in this argument. Doubling
propagates a putative violation at positive time to arbitrarily large
separations with an unbounded prefactor. The bound need only hold
eventually, with a different threshold and prefactor for every packet.
-/
namespace FromAxioms.AsymptoticGap
open SchwingerData SchwingerTime SchwingerSpectrum GramCompletion SchwingerMass
open Filter Topology Real
open scoped InnerProductSpace
noncomputable section

def Tail (d : ℝ) (f : ℝ → ℝ) := ∃ C : ℝ, ∀ᶠ s in atTop, |f s| ≤ C*exp (-d*s)

theorem add {d : ℝ} {f g : ℝ → ℝ} (a : Tail d f) (b : Tail d g) :
    Tail d (fun x => f x+g x) := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  refine ⟨A+B,?_⟩
  filter_upwards [u,v] with x p q
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add p q)

theorem sharpen {f : ℝ → ℝ} {d : ℝ} (p : 0 ≤ f 0)
    (h : ∀ t, 0 ≤ t → f t^2 ≤ f 0 * f (t+t))
    (b : Tail d f) (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 * exp (-d*t) := by
  rcases ht.eq_or_lt with w|w
  · simp [← w]
  obtain ⟨C,u⟩ := b
  obtain ⟨T,a⟩ := eventually_atTop.mp u
  let g (s : ℝ) := f s * exp (d*s)
  have k (s : ℝ) (hs : 0 ≤ s) : g s^2 ≤ f 0 * g (s+s) := by
    simp only [g,mul_pow,mul_add,exp_add,sq (exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h s hs) (exp_pos _).le) (exp_pos _).le
  have v (s) (hs : T ≤ s) : g s ≤ C := by
    have z := (le_abs_self _).trans (a s hs)
    simpa [g,neg_mul,exp_neg,mul_assoc,(exp_pos _).ne'] using
      mul_le_mul_of_nonneg_right z (exp_pos (d*s)).le
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  change g t ≤ f 0
  by_contra! bad
  have grow (n : ℕ) : ∃ s, (n:ℝ)*t ≤ s ∧ t ≤ s ∧
      g t + n*(g t-f 0) ≤ g s := by
    induction n with
    | zero => exact ⟨t,by simpa using ht,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,r,e⟩ := ih
      have a := k s (ht.trans r)
      have l : g t ≤ g s := (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr bad.le))).trans e
      have q : 0 < f 0 := by
        rcases p.eq_or_lt with eq|lt
        · have y := pow_pos ((eq.trans_lt bad).trans_le l) 2
          rw [← eq,zero_mul] at a
          exact False.elim (y.not_ge a)
        exact lt
      have z : 2*g s-f 0 ≤ g (s+s) := by
        apply le_of_mul_le_mul_left _ q
        linarith only [a,sq_nonneg (g s-f 0)]
      refine ⟨s+s,?_,by linarith,?_⟩
      · rw [Nat.cast_succ]; linarith only [hs,r]
      rw [Nat.cast_succ]; linarith only [e,l,z]
  obtain ⟨n,hn⟩ := exists_nat_gt (max (T/t) ((C-g t)/(g t-f 0)))
  obtain ⟨s,hs,_,e⟩ := grow n
  have l := ((div_lt_iff₀ w).mp (max_lt_iff.mp hn).1).le.trans hs
  linarith only [(div_lt_iff₀ (sub_pos.mpr bad)).mp (max_lt_iff.mp hn).2,e,v s l]

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
  {D : Data V B P Q} (L : Regular D) (M : Model D.core) {Δ : ℝ}

def LargeTime (Δ : ℝ) : Prop := ∀ f : D.words, Tail Δ (cov L f.val)

include M in
theorem decay (h : LargeTime L Δ) : Decay L Δ := by
  intro f
  have p : 0 ≤ cov L f.val 0 := by
    rw [initial L M]
    have u : ‖M.j D.empty.val‖ = 1 := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),D.unit,RCLike.one_re,sqrt_one]
    have a := norm_inner_le_norm (𝕜 := ℂ) (M.j D.empty.val) (M.j f.val)
    rw [u,one_mul] at a
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) a 2)
  exact ⟨_,sharpen p (SchwingerMass.doubling L M _) (h f)⟩

variable [IsTopologicalAddGroup V]

theorem reconstruct (b : Boundary L) (hd : 0 < Δ) (h : LargeTime L Δ) :
    ∃ U : Stone.Flow M.F,
      IsSelfAdjoint (Stone.generator U) ∧
      (∀ x : (Stone.generator U).domain, 0 ≤ (⟪x.val,Stone.generator U x⟫_ℂ).re) ∧
      (∀ s, U.U s (M.j D.empty.val) = M.j D.empty.val) ∧
      (∀ x, (x,0) ∈ (Stone.generator U).graph → ∃ a : ℂ, x = a • M.j D.empty.val) ∧
      (∀ r ∈ Set.Ioo 0 Δ, (r:ℂ) ∉ EuclideanGap.spectrum (Stone.generator U)) ∧
      (∀ u v : V, ∀ s, Tendsto (fun y => correlator L u v y s) (𝓝[>] 0)
        (𝓝 ⟪M.j u,U.U s (M.j v)⟫_ℂ)) := by
  have d := decay L M h
  obtain ⟨U,hU⟩ := L.evolution M
  refine ⟨U,Stone.self_adjoint U,positive L M hU,
    fun s => by rw [hU]; exact congrArg M.j (L.vacuum s),?_,
    fun _ hr => gap L M b d hU hr,?_⟩
  · intro x hx
    let Ω := M.j D.empty.val
    let c := ⟪Ω,x⟫_ℂ
    have u : ⟪Ω,Ω⟫_ℂ = 1 := D.unit M
    have k := SchwingerMass.form L M b d hU hx
    rw [inner_zero_right,Complex.zero_re] at k
    have v : ‖x‖^2 - ‖c‖^2 ≤ 0 := nonpos_of_mul_nonpos_right k hd
    have q : ‖x - c • Ω‖^2 = ‖x‖^2 - ‖c‖^2 := by
      have e : ⟪x,Ω⟫_ℂ = starRingEnd ℂ c := inner_conj_symm _ _ |>.symm
      have j : ⟪x - c • Ω,x - c • Ω⟫_ℂ = ⟪x,x⟫_ℂ - (‖c‖:ℂ)^2 := by
        rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
          inner_sub_right,inner_smul_right,e,u,mul_one,show ⟪Ω,x⟫_ℂ = c from rfl,
          sub_self,mul_zero,sub_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using congrArg Complex.re j
    refine ⟨c,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    nlinarith only [q,v,sq_nonneg ‖x - c • Ω‖]
  · intro u v s
    have k := (velocity L M b v).continuousWithinAt.mono
      (show Set.Ioi (0:ℝ) ⊆ Set.Ici 0 from Set.Ioi_subset_Ici_self)
    rw [ContinuousWithinAt,SchwingerMass.zero] at k
    have z := ((U.U s).continuous.tendsto _).comp k
    have q := (tendsto_const_nhds (x := M.j u)).inner (𝕜 := ℂ) z
    simpa only [Function.comp_def,hU,D.gram,correlator] using! q

end
end FromAxioms.AsymptoticGap
