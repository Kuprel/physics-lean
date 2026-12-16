import FromAxioms.SlaterSector
import FromAxioms.ConfinedOrbitals

/-!
# Norm completeness and spectrum of the Slater expansion

The coefficient map is isometric. Projections onto finite collections of
determinants converge in squared norm. In tensor coordinates the independent
Hamiltonian is the sum of its one-body actions on the separate factors.
-/
namespace FromAxioms.SlaterSector
open Equiv Filter Topology OrbitalFilling
noncomputable section
variable {ι : Type*} [LinearOrder ι] {n : ℕ}

theorem sign_norm (σ : Perm (Fin n)) : ‖sign σ‖ = 1 := by
  rcases Int.units_eq_one_or σ.sign with e|e <;> simp [sign,e]

theorem parseval {ψ : Tuple ι n → ℂ} (h : Anti ψ) (a : ℝ) :
    HasSum (fun q => ‖ψ q‖ ^ 2) a ↔ HasSum (fun s => ‖coeff ψ s‖ ^ 2) a := by
  let F := fun q => ‖ψ q‖ ^ 2
  have hz (q) (hq : q ∉ Set.range label) : F q = 0 := by
    have hn : ¬ Function.Injective q := fun hi => hq (enumerate hi)
    simp [F,pauli h hn]
  have row (s : Config ι n) : HasSum (fun σ => F (label (s,σ))) (‖coeff ψ s‖^2) := by
    have he : ∀ σ, F (label (s,σ)) = ‖ψ (sorted s)‖^2 := by
      intro σ
      simp only [F,label,h (sorted s) σ,norm_mul,sign_norm,one_mul]
    simp_rw [he]
    rw [(hasSum_fintype _).summable.hasSum_iff,tsum_fintype]
    simp [Fintype.card_perm,coeff,root,mul_pow,Real.sq_sqrt]
  change HasSum F a ↔ _
  rw [← distinct.hasSum_iff hz]
  constructor
  · exact fun hs => hs.prod_fiberwise row
  intro hs
  have ht : Summable (F ∘ label) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun s => (row s).summable,hs.summable.congr fun s => (row s).tsum_eq.symm⟩
  apply ht.hasSum_iff.mpr
  rw [ht.tsum_prod]
  simpa only [Function.comp_apply,fun s => (row s).tsum_eq] using hs.tsum_eq

theorem unit (s : Config ι n) : HasSum (fun q => ‖slater s q‖^2) 1 := by
  apply (parseval (alternating s) _).mpr
  exact (hasSum_ite_eq' s (1:ℝ)).congr_fun fun t => by
    rw [coefficient]
    split <;> simp

theorem disjoint (s t : Config ι n) (hne : s ≠ t) (q : Tuple ι n) :
    star (slater s q) * slater t q = 0 := by
  by_cases hi : Function.Injective q
  · obtain ⟨⟨r,σ⟩,rfl⟩ := enumerate hi
    rw [label,alternating s,alternating t,slater,slater,coordinates,coordinates]
    split_ifs <;> simp_all
  · rw [pauli (alternating t) hi,mul_zero]

def projection (ψ : Tuple ι n → ℂ) (A : Finset (Config ι n)) (q : Tuple ι n) :=
  ∑ s ∈ A, coeff ψ s * slater s q

theorem remainder {ψ : Tuple ι n → ℂ} (h : Anti ψ) (A : Finset (Config ι n)) :
    Anti (fun q => ψ q - projection ψ A q) := by
  intro q σ
  simp only [projection,h q σ,fun s => alternating s q σ,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem project_coeff (ψ : Tuple ι n → ℂ) (A : Finset (Config ι n)) (t : Config ι n) :
    coeff (projection ψ A) t = if t ∈ A then coeff ψ t else 0 := by
  rw [coeff,projection,Finset.mul_sum]
  have he (s) : root n * (coeff ψ s * slater s (sorted t)) =
      coeff ψ s * coeff (slater s) t := by simp only [coeff]; ring
  simp_rw [he,coefficient]
  simp

theorem norm_complete {ψ : Tuple ι n → ℂ} (h : Anti ψ) {a : ℝ}
    (ha : HasSum (fun q => ‖ψ q‖ ^ 2) a) :
    Tendsto (fun A => ∑' q, ‖ψ q - projection ψ A q‖ ^ 2) atTop (𝓝 0) := by
  have hs := (parseval h a).mp ha
  have hlim := (tendsto_const_nhds (x := a)).sub hs
  rw [sub_self] at hlim
  refine hlim.congr fun A => ?_
  symm
  apply HasSum.tsum_eq
  apply (parseval (remainder h A) _).mpr
  have hf := hasSum_sum_of_ne_finset_zero (s := A) (L := .unconditional _)
    (f := fun t => if t ∈ A then ‖coeff ψ t‖ ^ 2 else 0)
    (fun t ht => if_neg ht)
  simp only [Finset.sum_ite_mem, Finset.inter_self] at hf
  refine (hs.sub hf).congr_fun fun t => ?_
  have e : coeff (fun q => ψ q - projection ψ A q) t =
      coeff ψ t - coeff (projection ψ A) t := by simp [coeff,mul_sub]
  rw [e,project_coeff]
  by_cases ht : t ∈ A <;> simp [ht]

/-- Sum of one-particle energies, acting on the tensor coordinates. -/
def independent (ε : ι → ℝ) (ψ : Tuple ι n → ℂ) (q : Tuple ι n) :=
  ∑ j, (ε (q j) : ℂ) * ψ q

theorem eigen (ε : ι → ℝ) (s : Config ι n) (q : Tuple ι n) :
    independent ε (slater s) q = (energy ε s.val : ℂ) * slater s q := by
  rw [independent,← Finset.sum_mul]
  by_cases hi : Function.Injective q
  · obtain ⟨⟨t,σ⟩,rfl⟩ := enumerate hi
    by_cases he : s = t
    · subst t
      have hq : Finset.univ.image (label (s,σ)) = s.val := by
        apply Finset.coe_injective
        rw [Finset.coe_image,Finset.coe_univ,Set.image_univ,label_range]
      rw [energy, ← hq,Finset.sum_image hi.injOn,Complex.ofReal_sum]
    · rw [label,alternating s,slater,coordinates,if_neg he]
      simp
  · simp [pauli (alternating s) hi]

theorem filling {ε : ℕ → ℝ} (he : Monotone ε) {ψ : Tuple ℕ n → ℂ}
    (h : Anti ψ) (hn : HasSum (fun q => ‖ψ q‖^2) 1)
    (E : ℝ) (hE : HasSum (fun s : Config ℕ n => ‖coeff ψ s‖^2 * energy ε s.val) E) :
    energy ε (Finset.range n) ≤ E :=
  expectation he n (fun s : Config ℕ n => s.val) (fun s => s.property)
    _ (fun _ => sq_nonneg _) ((parseval h _).mp hn) E hE

end
end FromAxioms.SlaterSector
