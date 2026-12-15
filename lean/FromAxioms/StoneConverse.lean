import FromAxioms.StoneCayley
import FromAxioms.StoneSpectral

/-!
# The converse of Stone's theorem

The unitary Cayley transform C of a self-adjoint operator A has compact
spectrum on the circle. In its continuous functional calculus take
r(z) = (1−z)/(2i) and b(z) = (1+z)/2. Then r(C) is the resolvent
(A+i)⁻¹ and b(C) = A r(C). No boundedness or discrete spectrum required.
-/
namespace FromAxioms.StoneConverse

open Complex Stone StoneCayley StoneSpectral StoneMultiplier
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →ₗ.[ℂ] E}

theorem circle_real (z : ℂ) (hz : ‖z‖ = 1) :
    let u := (2 * I)⁻¹ * (1 - z)
    let v := (2 : ℂ)⁻¹ * (1 + z)
    u ≠ 0 → starRingEnd ℂ (v / u) = v / u := by
  intro u v h
  have hm : z * starRingEnd ℂ z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
  rw [map_div₀, div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr h) h]
  dsimp [u, v]
  simp only [map_mul, map_add, map_sub, map_inv₀, map_ofNat, conj_I, map_one]
  field_simp
  linear_combination -2 * hm

theorem normal (hA : IsSelfAdjoint A) : IsStarNormal (op hA) :=
  (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp (unitary_op hA)).1

abbrev spec (hA : IsSelfAdjoint A) := spectrum ℂ (op hA)
abbrev coordinate (hA : IsSelfAdjoint A) := (ContinuousMap.id ℂ).restrict (spec hA)
abbrev calculus (hA : IsSelfAdjoint A) := cfcHom (R := ℂ) (normal hA)
def resolvent (hA : IsSelfAdjoint A) : C(↥(spec hA), ℂ) :=
  (2 * I)⁻¹ • (1 - coordinate hA)
def numerator (hA : IsSelfAdjoint A) : C(↥(spec hA), ℂ) :=
  (2 : ℂ)⁻¹ • (1 + coordinate hA)

theorem resolvent_apply (hA : IsSelfAdjoint A) (x : A.domain) :
    calculus hA (resolvent hA) (A x + I • x.val) = x.val := by
  unfold calculus resolvent coordinate spec
  rw [map_smul, map_sub, map_one, cfcHom_id, smul_apply,
    sub_apply, one_apply_eq_self, StoneCayley.apply]
  have h : A x + I • x.val - (A x - I • x.val) = (2 * I) • x.val := by
    rw [mul_smul, two_smul]; abel
  rw [h, inv_smul_smul₀ (by exact mul_ne_zero two_ne_zero I_ne_zero)]

theorem numerator_apply (hA : IsSelfAdjoint A) (x : A.domain) :
    calculus hA (numerator hA) (A x + I • x.val) = A x := by
  unfold calculus numerator coordinate spec
  rw [map_smul, map_add (cfcHom (R := ℂ) (normal hA)), map_one, cfcHom_id, smul_apply,
    add_apply, one_apply_eq_self, StoneCayley.apply]
  rw [show A x + I • x.val + (A x - I • x.val) = (2 : ℂ) • A x by rw [two_smul]; abel,
    inv_smul_smul₀ two_ne_zero]

def model (hA : IsSelfAdjoint A) : Model ↥(spec hA) E where
  calcOp := calculus hA
  cont := cfcHom_continuous (normal hA)
  r := resolvent hA
  b := numerator hA
  real x := circle_real x.val (spectrum.norm_eq_one_of_unitary (unitary_op hA) x.property)
  dense := hA.dense_domain.mono (by
    intro v hv
    exact ⟨A ⟨v,hv⟩ + I • v, resolvent_apply hA ⟨v,hv⟩⟩)

def evolutionOf (hA : IsSelfAdjoint A) : Flow E := flow (model hA)

theorem generates (hA : IsSelfAdjoint A) : generator (evolutionOf hA) = A :=
  realizes (model hA) hA fun x => ⟨A x + I • x.val, resolvent_apply hA x, numerator_apply hA x⟩

theorem converse (hA : IsSelfAdjoint A) :
    ∃ F : Flow E, generator F = A ∧
      (∀ x : A.domain, ∀ t, HasDerivAt (fun s => F.U s x.val) (-I • F.U t (A x)) t) ∧
      ∀ x t, x ∈ A.domain ↔ DifferentiableAt ℝ (fun s => F.U s x) t := by
  let F := evolutionOf hA
  refine ⟨F, generates hA, ?_⟩
  have eq : generator F = A := generates hA
  exact eq ▸ (show (∀ x : (generator F).domain, ∀ t, HasDerivAt (fun s => F.U s x.val)
    (-I • F.U t (generator F x)) t) ∧ ∀ x t, x ∈ (generator F).domain ↔
      DifferentiableAt ℝ (fun s => F.U s x) t from ⟨schrodinger F, domain_iff F⟩)

omit [CompleteSpace E] in
/-- Two flows with the same generator have constant mixed matrix coefficients. -/
theorem mixed (F G : Flow E) (h : generator F = generator G)
    (x : (generator F).domain) (y : (generator G).domain) (t : ℝ) :
    ⟪F.U t x.val, G.U t y.val⟫_ℂ = ⟪x.val,y.val⟫_ℂ := by
  have hs : (generator F).IsFormalAdjoint (generator G) := by
    rw [h]; exact symmetric G
  have hd (s : ℝ) :
      HasDerivAt (fun u => ⟪F.U u x.val, G.U u y.val⟫_ℂ) 0 s := by
    apply ((schrodinger F x s).inner ℂ (schrodinger G y s)).congr_deriv
    have ha := hs ⟨_, invariant F x s⟩ ⟨_, invariant G y s⟩
    rw [commute, commute] at ha
    rw [inner_smul_left, inner_smul_right, map_neg, conj_I, neg_neg]
    change ⟪F.U s (generator F x), G.U s y.val⟫_ℂ =
      ⟪F.U s x.val, G.U s (generator G y)⟫_ℂ at ha
    rw [ha, neg_mul, neg_add_cancel]
  simpa only [F.zero, G.zero] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem flow_unique (F G : Flow E) (h : generator F = generator G) : F = G := by
  have hu : F.U = G.U := by
    funext t
    apply LinearIsometryEquiv.ext
    intro x
    refine (Stone.dense F).induction (P := fun x => F.U t x = G.U t x) ?_ (isClosed_eq (F.U t).continuous (G.U t).continuous) x
    intro u hu
    apply ext_inner_right ℂ
    intro z
    obtain ⟨v, rfl⟩ := (G.U t).surjective z
    rw [LinearIsometryEquiv.inner_map_map]
    refine (Stone.dense G).induction
      (P := fun v => ⟪F.U t u, G.U t v⟫_ℂ = ⟪u, v⟫_ℂ) ?_
      (isClosed_eq (continuous_const.inner (G.U t).continuous)
        (continuous_const.inner continuous_id)) v
    intro w hw
    exact mixed F G h ⟨u,hu⟩ ⟨w,hw⟩ t
  cases F
  cases G
  cases hu
  rfl

theorem stone_iff (A : E →ₗ.[ℂ] E) :
    IsSelfAdjoint A ↔ ∃! F : Flow E, generator F = A := by
  constructor
  · intro hA
    exact ⟨evolutionOf hA, generates hA, fun F hF =>
      flow_unique F (evolutionOf hA) (hF.trans (generates hA).symm)⟩
  · rintro ⟨F, rfl, _⟩
    exact self_adjoint F

end
end FromAxioms.StoneConverse
