import FromAxioms.VacuumLimit

/-!
# Strong convergence on the common invariant vacuum domain
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open WightmanDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (D : GramCompletion.Model (vacuum E).core)

theorem ccr (f g : E) :
    field D f * field D g - field D g * field D f =
      (kernel f g - kernel g f) • 1 := by
  apply on_words
  intro x
  simp only [LinearMap.sub_apply,Module.End.mul_apply,field_vector,prepend_ket,
    LinearMap.smul_apply,Module.End.one_apply]
  apply Subtype.ext
  apply word_ext D
  intro p
  change ⟪_,D.j (ket (f::g::x)) - D.j (ket (g::f::x))⟫_ℂ =
    ⟪_,_ • D.j (ket x)⟫_ℂ
  rw [inner_sub_right,inner_smul_right,correlation,correlation,correlation]
  exact wick_exchange f g p.reverse x

variable {ι T : Type*} {u : Filter ι} {a : ι → T → E} {b : T → E}

omit [CompleteSpace E] in
theorem correlations (h : ∀ x, Tendsto (fun i => a i x) u (𝓝 (b x))) (l : List T) :
    Tendsto (fun i => wick kernel (l.map (a i))) u (𝓝 (wick kernel (l.map b))) := by
  simp_rw [wick_map]
  exact wick_limit (A := fun i x y => kernel (a i x) (a i y))
    (fun x y => (h x).inner (h y)) l

theorem mixed {S : Type*} {c : ι → S → E} {d : S → E}
    (h : ∀ x, Tendsto (fun i => a i x) u (𝓝 (b x)))
    (k : ∀ x, Tendsto (fun i => c i x) u (𝓝 (d x))) (p : List T) (l : List S) :
    Tendsto (fun i => ⟪D.j (ket (p.map (a i))),D.j (ket (l.map (c i)))⟫_ℂ) u
      (𝓝 ⟪D.j (ket (p.map b)),D.j (ket (l.map d))⟫_ℂ) := by
  have he : ∀ x, Tendsto (fun i => Sum.elim (a i) (c i) x) u (𝓝 (Sum.elim b d x)) := by
    rintro (x|x)
    · exact h x
    · exact k x
  have hv := correlations (a := fun i => Sum.elim (a i) (c i)) he
    (p.reverse.map Sum.inl ++ l.map Sum.inr)
  simp only [correlation,vacuum]
  simpa [List.map_map,Function.comp_def] using hv

theorem vector_limit (h : ∀ x, Tendsto (fun i => a i x) u (𝓝 (b x))) (l : List T) :
    Tendsto (fun i => D.j (ket (l.map (a i)))) u (𝓝 (D.j (ket (l.map b)))) := by
  have he : ∀ x, Tendsto (fun _ : ι => b x) u (𝓝 (b x)) := fun _ => tendsto_const_nhds
  have hv := ((mixed D h h l l).sub (mixed D (c := fun _ => b) h he l l)).sub
    ((mixed D (a := fun _ => b) he h l l).sub
      (mixed D (a := fun _ => b) (c := fun _ => b) he he l l))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,inner_sub_right]
  simpa only [sub_self,Complex.zero_re,Real.sqrt_zero,Function.comp_apply]
    using! (Complex.continuous_re.continuousAt.tendsto.comp hv).sqrt


/-- Strong convergence on every vector of the invariant dense domain.
No bounded-operator topology is assumed for fields. -/
theorem strong {f : ι → E} {g : E} (h : Tendsto f u (𝓝 g)) (v : domain D) :
    Tendsto (fun i => (field D (f i) v).val) u (𝓝 (field D g v).val) := by
  obtain ⟨x,rfl⟩ := onto D v
  simp_rw [field_vector]
  induction x using WightmanDomain.induction with
  | zero => simp [tendsto_const_nhds]
  | add x y hx hy =>
    simp only [map_add,Submodule.coe_add]
    exact hx.add hy
  | smul z x hx =>
    simp only [map_smul,Submodule.coe_smul_of_tower]
    exact hx.const_smul _
  | word x =>
    simp only [prepend_ket]
    let a : ι → Option E → E := fun i o => o.getD (f i)
    let b : Option E → E := fun o => o.getD g
    have ha : ∀ o, Tendsto (fun i => a i o) u (𝓝 (b o)) := by
      rintro (_|e)
      · exact h
      · exact tendsto_const_nhds
    simpa [a,b,Function.comp_def] using! vector_limit D ha (none :: x.map some)

theorem commutator_limit {f g : ι → E} {p q : E}
    (h : Tendsto f u (𝓝 p)) (k : Tendsto g u (𝓝 q)) (v : domain D) :
    Tendsto (fun i => ((field D (f i) * field D (g i) - field D (g i) * field D (f i)) v).val)
      u (𝓝 ((field D p * field D q - field D q * field D p) v).val) := by
  simp only [ccr,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul_of_tower]
  exact ((h.inner k).sub (k.inner h)).smul tendsto_const_nhds


end
end FromAxioms.FreeField
