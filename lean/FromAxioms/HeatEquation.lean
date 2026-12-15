import FromAxioms.GravityLinks

/-!
# From heat flow on local horizons to one cosmological constant

On a smooth four-dimensional chart use any orthonormal frame at each
event. The frames need not vary smoothly. The undetermined scalar is an
entry of a product of smooth tensor fields, so it is smooth without a
choice of a smooth family of local solutions.
-/
namespace FromAxioms.HeatEquation
open Filter Topology Matrix Curvature Horizon Raychaudhuri
noncomputable section

abbrev Event := Fin 4 → ℝ
abbrev Field := Matrix (Fin 4) (Fin 4) (SmoothFn 4)
abbrev Form := Matrix (Fin 4) (Fin 4) ℝ

def ev (x : Event) : SmoothFn 4 →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def point (x : Event) : Field →ₐ[ℝ] Form := (ev x).mapMatrix

def inFrame (L : Form) (A : Field) (x : Event) : Form :=
  Lᵀ * point x A * L

theorem frame_symm (L : Form) (A : Field) (h : Aᵀ = A) (x : Event) :
    (inFrame L A x).IsSymm := by
  have he : (point x A)ᵀ = point x A := congrArg (point x) h
  unfold Matrix.IsSymm inFrame
  rw [transpose_mul, transpose_mul, he, transpose_transpose, Matrix.mul_assoc]

theorem unframe (L D : Form) (h : L * D = 1) (A : Field) (x : Event) :
    Dᵀ * inFrame L A x * D = point x A := by
  unfold inFrame
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, h,
    transpose_one, one_mul, Matrix.mul_assoc, h, mul_one]

/-- Recover the free coefficient by multiplying on the right by the inverse
metric, then reading one diagonal entry. There is no division by a component
of the metric, which could vanish on a null coordinate axis. -/
theorem smooth_multiple (g gi B : Field) (hi : g * gi = 1)
    (localForm : ∀ x, ∃ a : ℝ, point x B = a • point x g) :
    ∃ f : SmoothFn 4, B = f • g := by
  let f := (B * gi) 0 0
  refine ⟨f, ?_⟩
  refine Matrix.ext fun i j => ?_
  apply Subtype.ext
  funext x
  obtain ⟨a, ha⟩ := localForm x
  have he : point x (B * gi) = a • (1 : Form) := by
    rw [map_mul, ha, Matrix.smul_mul, ← map_mul, hi, map_one]
  have hf : ev x f = a := by
    change point x (B * gi) 0 0 = a
    rw [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  change point x B i j = ev x (f * g i j)
  rw [ha, Matrix.smul_apply, smul_eq_mul, map_mul, hf]
  rfl

/-- Local equilibrium, the initial focusing rate, the matter flux and
Clausius' heat law for every light ray in a single orthonormal frame. -/
def LocalLaw (R T : Form) (hbar G κ : ℝ) : Prop :=
  ∃ θ Tk : Event → ℝ → ℝ,
    (∀ k, IsLightRay k → θ k 0 = 0) ∧
    (∀ k, IsLightRay k → HasDerivAt (θ k) (-(quad R k)) 0) ∧
    (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (θ k) s) ∧
    (∀ k, IsLightRay k → Tk k 0 = quad T k) ∧
    (∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt (Tk k) s) ∧
    (∀ k, IsLightRay k → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      heat κ (Tk k) ε = hbar * κ / (2 * Real.pi) *
        (1 / (4 * hbar * G) * areaChange (θ k) ε))

/-- An alternative local law using actual area, normalized to one at the
event. Only agreement at order ε² is required. The screen transport
and its curvature trace are explicit hypotheses. -/
def AreaLaw (R T : Form) (hbar G κ : ℝ) : Prop :=
  ∀ k, IsLightRay k →
    ∃ (J V K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (flux : ℝ → ℝ),
      (∀ᶠ s in 𝓝 (0 : ℝ), Deviation J V K s) ∧ (J 0).det = 1 ∧
      deformation J V 0 = 0 ∧ (K 0).trace = quad R k ∧ flux 0 = quad T k ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt flux s) ∧
      Tendsto (fun ε => (heat κ flux ε - hbar * κ / (2 * Real.pi) *
        (1 / (4 * hbar * G) * ((J 0).det - (J (-ε)).det))) / ε ^ 2)
        (𝓝[>] 0) (𝓝 0)

/-- Compare the actual area deficit and the heat flux in the limit. -/
theorem area_relation (R T : Form) (hbar G κ : ℝ)
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hκ : κ ≠ 0) (h : AreaLaw R T hbar G κ)
    (k : Event) (hk : IsLightRay k) :
    8 * Real.pi * G * quad T k = quad R k := by
  obtain ⟨J,V,K,flux,hd,hj,hp,ht,hf,hc,hl⟩ := h k hk
  have ha := true_area_limit J V K hd (by rw [hj]; exact one_ne_zero) hp
  have he := (heat_limit κ flux hc).sub
    ((ha.const_mul (1 / (4 * hbar * G))).const_mul (hbar * κ / (2 * Real.pi)))
  have hl' : Tendsto (fun ε => heat κ flux ε / ε ^ 2 -
      hbar * κ / (2 * Real.pi) * (1 / (4 * hbar * G) *
      (((J 0).det - (J (-ε)).det) / ε ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    refine hl.congr' (Eventually.of_forall fun ε => ?_)
    ring
  have hlim := tendsto_nhds_unique he hl'
  rw [hj, mul_one, ht, hf] at hlim
  have hπ := Real.pi_ne_zero
  field_simp at hlim
  rw [mul_zero, mul_eq_zero] at hlim
  linarith only [hlim.resolve_left hκ]

/-- On a smooth chart with conserved symmetric stress, the local law at
every event gives the full field equation with one real constant Λ. -/
theorem einstein_from_horizons (g gi T : Field) (hg : gᵀ = g) (hi : g * gi = 1)
    (hs : Tᵀ = T)
    (hc : ∀ d, divergence (smoothD 4) (leviCivita (smoothD 4) g gi) gi T d = 0)
    (hbar G : ℝ) (hh : hbar ≠ 0) (hG : G ≠ 0)
    (law : ∀ x, ∃ (L D : Form) (κ : ℝ), L * D = 1 ∧ inFrame L g x = eta ∧ κ ≠ 0 ∧
      let R := inFrame L (ricci (smoothD 4) (leviCivita (smoothD 4) g gi)) x
      let U := inFrame L T x
      LocalLaw R U hbar G κ ∨ AreaLaw R U hbar G κ) :
    ∃ Λ : ℝ, einstein (smoothD 4) (leviCivita (smoothD 4) g gi) g gi + Λ • g =
      (8 * Real.pi * G) • T := by
  let R := ricci (smoothD 4) (leviCivita (smoothD 4) g gi)
  let c := 8 * Real.pi * G
  have hr : Rᵀ = R := by
    refine Matrix.ext fun i j => ?_
    exact ricci_symm (smoothD 4) _ g gi (smoothD_commuting 4)
      (leviCivita_torsion_free _ g gi hg) hg hi (leviCivita_compatible _ g gi hg hi) j i
  have he : ∀ x, ∃ a : ℝ, point x (c • T - R) = a • point x g := by
    intro x
    obtain ⟨L,D,κ,hD,he,hκ,h⟩ := law x
    have hlocal : ∃ a : ℝ, inFrame L R x + a • eta = c • inFrame L T x := by
      rcases h with ⟨θ,Tk,h0,hd,hθc,hT0,hTc,hcl⟩ | harea
      · exact clausius_on_every_light_ray_gives_einstein _ _
          (frame_symm L R hr x) (frame_symm L T hs x) hbar G κ hh hG hκ θ Tk
          h0 hd hθc hT0 hTc hcl
      · exact light_ray_relations_give_einstein _ _
          (frame_symm L R hr x) (frame_symm L T hs x) G
          (area_relation _ _ hbar G κ hh hG hκ harea)
    obtain ⟨a,ha⟩ := hlocal
    rw [← he] at ha
    have hu := congrArg (fun B => Dᵀ * B * D) ha
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      unframe L D hD] at hu
    refine ⟨a, ?_⟩
    rw [map_sub, map_smul, sub_eq_iff_eq_add', hu]
  obtain ⟨f,hf⟩ := smooth_multiple g gi (c • T - R) hi he
  exact smooth_einstein_equation g gi hg hi f c T hc (sub_eq_iff_eq_add'.mp hf).symm

end
end FromAxioms.HeatEquation
