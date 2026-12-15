import FromAxioms.SolidHarmonics
import FromAxioms.WavePackets

/-!
# The regular bound states of hydrogen

For opposite charges use the static interaction from QED. We classify
negative energies in the regular separated channels and construct the
spatial wavefunctions. Their independence follows from their leading
powers at the origin, since no nontrivial regular radial factor vanishes
there after the solid harmonic is removed. Units are ℏ = c = 1.
-/
namespace FromAxioms.Hydrogen
open Schrodinger3 (Space free)
open Real MeasureTheory Filter HydrogenRadial HydrogenSpace AngularData SolidHarmonics
open scoped Topology
noncomputable section

variable {m γ q ε E : ℝ} {n : ℕ}

/-- On a packet the kinetic part multiplies by |p|²/(2m) in momentum
space, and the static part multiplies by the exchange potential in space. -/
theorem packet_hamiltonian {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℂ} {p : α → Space} {ω : α → ℝ}
    (d : WavePackets.Data μ c p) (hw : Measurable ω) (m q ε t : ℝ) (x : Space) :
    operator m (coupling q ε) (WavePackets.packet μ c p ω t) x =
      (∫ a, c a * (Schrodinger3.quadratic m (p a) : ℂ) *
        Schrodinger3.plane (p a) (ω a) t x ∂μ) +
      (QEDCoulomb.potential q (-q) ε x : ℂ) * WavePackets.packet μ c p ω t x := by
  rw [with_potential,WavePackets.operator d hw]

theorem coupling_pos (hq : q ≠ 0) (hε : 0 < ε) : 0 < coupling q ε := by
  unfold coupling
  positivity

theorem energy_neg (hm : 0 < m) (hγ : 0 < γ) (hn : 0 < n) :
    energy m γ n < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm) (by positivity))
    (by positivity)

theorem energy_formula (m q ε : ℝ) (n : ℕ) :
    energy m (coupling q ε) n = -(m*q^4)/(2*(4*π*ε)^2*(n:ℝ)^2) := by
  unfold energy coupling
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Both directions, for all regular, square-integrable radial channels. -/
theorem spectrum (hm : 0 < m) (hq : q ≠ 0) (hε : 0 < ε) (hE : E < 0) :
    (∃ l u, State m (coupling q ε) E l u) ↔
    ∃ n : ℕ, 0 < n ∧ E = -(m*q^4)/(2*(4*π*ε)^2*(n:ℝ)^2) := by
  simp only [← energy_formula,energy_iff hm (coupling_pos hq hε) hE]
  constructor
  · rintro ⟨l,j,he⟩
    exact ⟨l+j+1,by omega,he⟩
  · rintro ⟨n,hn,he⟩
    exact ⟨0,n-1,by rwa [show 0+(n-1)+1=n by omega]⟩

/-- One choice of radial normalization in each allowed angular channel. -/
structure Shell (m γ : ℝ) (n : ℕ) where
  u : Fin n → ℝ → ℝ
  valid : ∀ i, State m γ (energy m γ n) i.val (u i)

theorem available (hm : 0 < m) (hγ : 0 < γ) (hn : 0 < n) :
    Nonempty (Shell m γ n) := by
  have h (i : Fin n) := (shell_iff hm hγ hn i.val).mpr i.isLt
  choose u hu using h
  exact ⟨⟨u,hu⟩⟩

abbrev Orbital (n : ℕ) := Σ i : Fin n, Fin (2*i.val+1)

theorem card_orbitals (n : ℕ) : Fintype.card (Orbital n) = n^2 := by
  simp only [Orbital,Fintype.card_sigma,Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring

variable (R : Shell m γ n)

def mode (a : Orbital n) (x : Space) : ℝ :=
  evalMap a.1.val (AngularData.basis a.1.val a.2) x * R.u a.1 ‖x‖

def wave (a : Orbital n) (x : Space) : ℂ := ↑(mode R a x)

theorem finite_mass (a : Orbital n) : Integrable (fun x => ‖wave R a x‖^2) :=
  spatial_norm (solid (AngularData.basis a.1.val a.2))
    (R.valid a.1).smooth (R.valid a.1).finite

theorem coulomb_equation (S : Shell m (coupling q ε) n) (a : Orbital n)
    (x : Space) (hx : x ≠ 0) :
    free m (wave S a) x + (QEDCoulomb.potential q (-q) ε x : ℂ) * wave S a x =
      ((-(m*q^4)/(2*(4*π*ε)^2*(n:ℝ)^2) : ℝ) : ℂ) * wave S a x := by
  rw [← with_potential,← energy_formula]
  exact eigen (solid (AngularData.basis a.1.val a.2)) (S.valid a.1) hx

/-- Extract the lowest remaining homogeneous term by rescaling a ray.
No orthogonality hypothesis on the chosen angular basis is needed. -/
theorem separate (hm : 0 < m) (hγ : 0 < γ) (v : ∀ i : Fin n, space i.val)
    (hv : ∀ x : Space, ∑ i, evalMap i.val (v i) x * R.u i ‖x‖ = 0)
    (i : Fin n) : v i = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply eval_injective
    rw [map_zero]
    funext x
    let g : ℝ → ℝ := fun t => ∑ j : Fin n,
      t^(j.val-i.val) * evalMap j.val (v j) x * R.u j ‖t • x‖
    have hc : Continuous g := by
      apply continuous_finsetSum
      intro j _
      exact ((continuous_id.pow _).mul continuous_const).mul
        ((R.valid j).smooth.continuous.comp (continuous_id.smul continuous_const).norm)
    have hg (t : ℝ) (ht : 0 < t) : g t = 0 := by
      apply (mul_eq_zero.mp (show t^i.val * g t = 0 from ?_)).resolve_left (by positivity)
      rw [← hv (t • x)]
      unfold g
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val < i.val
      · simp [ih j h]
      · rw [(solid (v j)).scale,← mul_assoc,← mul_assoc,← pow_add,
          Nat.add_sub_of_le (le_of_not_gt h)]
    have hz : g 0 = 0 := by
      apply tendsto_nhds_unique (hc.continuousWithinAt (s := Set.Ioi 0))
      exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
        (hg t ht).symm)
    unfold g at hz
    rw [Finset.sum_eq_single i] at hz
    · simp only [Nat.sub_self,pow_zero,one_mul,zero_smul,norm_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right (origin_nonzero hm
        (energy_neg hm hγ (Nat.zero_lt_of_lt i.isLt)) (R.valid i))
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · simp [ih j h]
      · simp [zero_pow (Nat.sub_pos_of_lt (show i.val < j.val from h)).ne']
    · simp


theorem real_independent (hm : 0 < m) (hγ : 0 < γ) : LinearIndependent ℝ (mode R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let v := fun i : Fin n => ∑ b, c ⟨i,b⟩ • AngularData.basis i.val b
  have hv (x : Space) : ∑ i, evalMap i.val (v i) x * R.u i ‖x‖ = 0 := by
    have hx := congrFun hc x
    rw [Fintype.sum_sigma] at hx
    simpa only [v,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,mul_assoc,Pi.zero_apply,mode] using hx
  exact Fintype.linearIndependent_iff.mp (AngularData.basis a.1.val).linearIndependent
    (fun b => c ⟨a.1,b⟩) (separate R hm hγ v hv a.1) a.2

theorem independent (hm : 0 < m) (hγ : 0 < γ) : LinearIndependent ℂ (wave R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h := Fintype.linearIndependent_iff.mp (real_independent R hm hγ)
  apply Complex.ext
  · apply h (fun i => (c i).re) _ a
    funext x
    simpa [Finset.sum_apply,wave,Complex.re_sum] using
      congrArg Complex.re (congrFun hc x)
  · apply h (fun i => (c i).im) _ a
    funext x
    simpa [Finset.sum_apply,wave,Complex.im_sum] using
      congrArg Complex.im (congrFun hc x)


/-- The space generated by all the regular separated solutions with
homogeneous harmonic Taylor data, with arbitrary complex superpositions. -/
def regular (m γ : ℝ) (n : ℕ) : Set (Space → ℂ) :=
  {ψ | ∃ (l : ℕ) (v : space l) (f : ℝ → ℝ),
    State m γ (energy m γ n) l f ∧ ψ = spatial (evalMap l v) f}

theorem span_regular (hm : 0 < m) (hγ : 0 < γ) (hn : 0 < n) :
    Submodule.span ℂ (regular m γ n) = Submodule.span ℂ (Set.range (wave R)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,v,f,hf,rfl⟩
    let i : Fin n := ⟨l,(shell_iff hm hγ hn l).mp ⟨f,hf⟩⟩
    obtain ⟨c,hc⟩ := proportional hm (energy_neg hm hγ hn) hf (R.valid i)
    have h0 : f 0 = c * R.u i 0 := by
      have ht := (hf.smooth.continuous.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      have ht' := ((R.valid i).smooth.continuous.const_mul c).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)
      exact tendsto_nhds_unique ht (ht'.congr' (eventually_mem_nhdsWithin.mono
        fun t ht => (hc t ht).symm))
    have hall (x : Space) : f ‖x‖ = c * R.u i ‖x‖ := by
      rcases (norm_nonneg x).eq_or_lt with he | he
      · rw [← he,h0]
      exact hc _ he
    let b := AngularData.basis l
    have he : spatial (evalMap l v) f =
        ∑ j, ((c * b.repr v j : ℝ) : ℂ) • wave R ⟨i,j⟩ := by
      funext x
      have hx := congrFun (congrArg (evalMap l) (b.sum_repr v)) x
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hx
      simp only [spatial,hall,← hx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wave,
        mode,Finset.sum_mul,Complex.ofReal_sum,Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [b,i]
      ring
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨a.1.val,AngularData.basis a.1.val a.2,R.u a.1,
      R.valid a.1,rfl⟩

theorem shell_dimension (hm : 0 < m) (hγ : 0 < γ) (hn : 0 < n) :
    Module.finrank ℂ (Submodule.span ℂ (regular m γ n)) = n^2 := by
  obtain ⟨S⟩ := available hm hγ hn
  rw [span_regular S hm hγ hn,finrank_span_eq_card (independent S hm hγ),card_orbitals]

end
end FromAxioms.Hydrogen
