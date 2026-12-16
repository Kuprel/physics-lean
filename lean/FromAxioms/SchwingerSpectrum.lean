import FromAxioms.SchwingerTime
import FromAxioms.StoneCayley

/-!
# The spectrum on the whole generator domain

Test positivity with √(E + ε) on both sides of the split. The imaginary
shift E + i is invertible on tests, so the resulting dense domain is
a core for the full Stone generator. This avoids an assumption of
essential self-adjointness on packets.
-/
namespace FromAxioms.SchwingerSpectrum
open SchwingerData SchwingerTime GramCompletion Complex Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]
variable {D : Data V B P Q} (L : Regular D) (M : Model D.core)

theorem packet (f : V) : 0 ≤ (⟪M.j f,M.j (L.H f)⟫_ℂ).re := by
  have h : Tendsto (fun ε : ℝ => (D.W (D.pair f (L.H f))).re +
      ε * (D.W (D.pair f f)).re) (𝓝[>] 0) (𝓝 (D.W (D.pair f (L.H f))).re) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (α := ℝ)
      (x := 𝓝 0))).mul_const (D.W (D.pair f f)).re |>.const_add (D.W (D.pair f (L.H f))).re
  rw [D.gram]
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg⟩ := L.root ε hε f
  have e : D.pair g g = D.pair f (L.H f) + (ε:ℂ) • D.pair f f := by
    apply D.determine
    funext q
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      D.sew,L.frequency,hg,D.shared,map_mul,conj_ofReal]
    have he : (Real.sqrt (D.energy (D.right q) + ε):ℂ)^2 =
        D.energy (D.right q) + (ε:ℂ) := by
      exact_mod_cast Real.sq_sqrt (add_nonneg (D.support _) (le_of_lt hε))
    linear_combination (starRingEnd ℂ (D.eval f (D.left q)) * D.eval f (D.right q)) * he
  have hg' := D.positive_extension g
  rw [e,map_add,map_smul,smul_eq_mul] at hg'
  simpa using hg'

omit [IsUniformAddGroup B] [ContinuousConstSMul ℂ B] in
theorem resolve (f : V) : ∃ g, L.H g + I • g = f := by
  obtain ⟨g,hg⟩ := L.divide f
  refine ⟨g,D.distinguish ?_⟩
  funext p
  have h : (D.energy p : ℂ) + I ≠ 0 := by
    intro he
    simpa using congrArg Complex.im he
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L.frequency,hg]
  rw [← add_mul,mul_div_cancel₀ _ h]

variable [IsTopologicalAddGroup V] {F : Stone.Flow M.F}
    (hu : ∀ t f, F.U t (M.j f) = M.j (L.shift t f))

include hu in
theorem graph (f : V) : (M.j f,M.j (L.H f)) ∈ (Stone.generator F).graph := by
  have hd : HasDerivAt (fun t => F.U t (M.j f)) (-I • M.j (L.H f)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero,F.zero]
    simp only [zero_add,hu]
    have he := ((D.continuous_embedding M).tendsto _).comp (L.derivative f)
    simp only [Function.comp_def,map_smul,map_sub] at he
    simpa only [← ofReal_inv,coe_smul] using! he
  let x : (Stone.generator F).domain := ⟨M.j f,hd.differentiableAt⟩
  have e : Stone.generator F x = M.j (L.H f) :=
    smul_right_injective M.F (neg_ne_zero.mpr I_ne_zero) ((Stone.at_zero F x).unique hd)
  rw [← e]
  exact (Stone.generator F).mem_graph x


include hu in
theorem positive (x : (Stone.generator F).domain) :
    0 ≤ (⟪x.val,Stone.generator F x⟫_ℂ).re := by
  let A := Stone.generator F
  have hA := Stone.self_adjoint F
  let e := StoneCayley.solve hA I (.inl rfl)
  have hc : Continuous e.symm :=
    ((StoneCayley.lower hA I (.inl rfl)).to_rightInverse
      (g := e.symm) (fun y => e.apply_symm_apply y)).continuous
  have h (y : M.F) : 0 ≤ (⟪(e.symm y).val.1,(e.symm y).val.2⟫_ℂ).re := by
    refine M.dense.induction_on (p := fun z =>
        0 ≤ (⟪(e.symm z).val.1,(e.symm z).val.2⟫_ℂ).re) y ?_ ?_
    · have ht := continuous_subtype_val.comp hc
      exact isClosed_le continuous_const (Complex.continuous_re.comp
        (ht.fst.inner ht.snd))
    · intro f
      obtain ⟨g,hg⟩ := resolve L f
      let p : A.graph := ⟨_,graph L M hu g⟩
      have he : e p = M.j f := by
        change M.j (L.H g) + I • M.j g = _
        rw [← map_smul,← map_add,hg]
      rw [← he,e.symm_apply_apply]
      exact packet L M g
  let p : A.graph := ⟨_, A.mem_graph x⟩
  have ht := h (e p)
  rw [e.symm_apply_apply] at ht
  exact ht



/-- A single spectral distribution at complex time. At each split the
multiplier is exp(−(s+it)E). -/
def correlator (f g : V) (s t : ℝ) :=
  D.W (D.pair f (L.shift t (L.damp s g)))

omit [IsUniformAddGroup B] [ContinuousConstSMul ℂ B] [IsTopologicalAddGroup V] in
theorem kernel (f g : V) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (q : Q) :
    D.test (D.pair f (L.shift t (L.damp s g))) q =
      exp (-((s:ℂ)+I*t)*D.energy (D.right q)) * D.test (D.pair f g) q := by
  rw [D.sew,D.sew,L.time,L.imaginary s hs,character,ofReal_exp]
  have e : -((s:ℂ)+I*t)*D.energy (D.right q) =
      ((-(t*D.energy (D.right q)) : ℝ) : ℂ)*I + ((-s*D.energy (D.right q):ℝ):ℂ) := by
    push_cast
    ring
  rw [e,exp_add]
  ring

omit [IsTopologicalAddGroup V] in
theorem euclidean (f g : D.words) {s : ℝ} (hs : 0 ≤ s) :
    correlator L f.val g.val s 0 =
      D.S ⟨_,D.ordered f ⟨_,L.translate s hs g⟩⟩ := by
  have h (g : V) : L.shift 0 g = g := by
    apply D.distinguish
    funext p
    simp [L.time,character]
  rw [correlator,h]
  exact D.restrict ⟨_,D.ordered f ⟨_,L.translate s hs g⟩⟩

include hu in
theorem boundary (hd : ∀ g, Tendsto (fun s => L.damp s g) (𝓝[>] (0:ℝ)) (𝓝 g))
    (f g : V) (t : ℝ) :
    Tendsto (fun s => correlator L f g s t) (𝓝[>] 0)
      (𝓝 ⟪M.j f,F.U t (M.j g)⟫_ℂ) := by
  have h := ((D.continuous_embedding M).tendsto _).comp (hd g)
  have k := ((F.U t).continuous.tendsto _).comp h
  have e := (tendsto_const_nhds (x := M.j f)).inner (𝕜 := ℂ) k
  simpa only [Function.comp_def,hu,D.gram,correlator] using e

/-- Time-evolution and real-time vacuum reconstruction. Taking f to be
the empty packet gives the Minkowski vacuum functional of a word. -/
theorem reconstruct (hd : ∀ g, Tendsto (fun s => L.damp s g) (𝓝[>] (0:ℝ)) (𝓝 g)) :
    ∃ U : Stone.Flow M.F,
      IsSelfAdjoint (Stone.generator U) ∧
      (∀ x : (Stone.generator U).domain, 0 ≤ (⟪x.val,Stone.generator U x⟫_ℂ).re) ∧
      (∀ t, U.U t (M.j D.empty.val) = M.j D.empty.val) ∧
      (∀ f g : V, ∀ t, Tendsto (fun s => correlator L f g s t) (𝓝[>] 0)
        (𝓝 ⟪M.j f,U.U t (M.j g)⟫_ℂ)) := by
  obtain ⟨U,hU⟩ := L.evolution M
  exact ⟨U,Stone.self_adjoint U,positive L M hU,
    fun t => by rw [hU,L.vacuum],boundary L M hU hd⟩


end
end FromAxioms.SchwingerSpectrum
