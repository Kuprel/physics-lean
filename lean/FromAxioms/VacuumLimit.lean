import FromAxioms.VacuumWick
import FromAxioms.WightmanDomain

/-!
# Positive vacuum correlations on the one-particle Hilbert space

Finite mode projections converge to the one-particle inner product by
Parseval. All Gram matrices converge by Wick's rule. This constructs
a common representation even for infinite mode sets.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock WightmanDomain

section finite
variable {M T : Type*} [Fintype M] (A : T → M → ℂ)

def realize : Words T →ₗ[ℂ] Hilbert M :=
  Finsupp.linearCombination ℂ fun l => embed (product A l 1)

theorem realize_ket (l : List T) : realize A (ket l) = embed (product A l 1) := by
  simp [realize,ket,Finsupp.linearCombination_single]

theorem realized (u v : Words T) :
    form (moment A) u v = ⟪realize A u,realize A v⟫_ℂ := by
  induction u using WightmanDomain.induction with
  | zero => simp
  | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,inner_add_left,hx,hy]
  | smul a x h => rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,map_smul,inner_smul_left,h]
  | word x =>
    induction v using WightmanDomain.induction with
    | zero => simp
    | add y z hy hz => rw [map_add,map_add,inner_add_right,hy,hz]
    | smul a y h => rw [map_smul,smul_eq_mul,map_smul,inner_smul_right,h]
    | word y =>
      rw [realize_ket,realize_ket,overlap,ket,ket,entry]
      simp

theorem exchange (f g : T) (l r : List T) :
    moment A (l ++ f :: g :: r) - moment A (l ++ g :: f :: r) =
      (cov (A f) (A g) - cov (A g) (A f)) * moment A (l ++ r) := by
  simp only [moment,prod_append,prod_cons,Module.End.mul_apply]
  rw [← inner_sub_right,← map_sub,← map_sub]
  have h := LinearMap.congr_fun (commutator (A f) (A g)) (product A r 1)
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Module.End.one_apply] at h
  rw [h,map_smul,map_smul,inner_smul_right]
end finite

theorem form_limit {T ι : Type*} {l : Filter ι} {V : ι → List T → ℂ} {W : List T → ℂ}
    (h : ∀ x, Tendsto (fun i => V i x) l (𝓝 (W x))) (u v : Words T) :
    Tendsto (fun i => form (V i) u v) l (𝓝 (form W u v)) := by
  induction u using WightmanDomain.induction with
  | zero => simp [tendsto_const_nhds]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply]; exact hx.add hy
  | smul a x hx =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    exact hx.const_mul _
  | word x =>
    induction v using WightmanDomain.induction with
    | zero => simp [tendsto_const_nhds]
    | add y z hy hz => simp only [map_add]; exact hy.add hz
    | smul a y hy => simp only [map_smul,smul_eq_mul]; exact hy.const_mul _
    | word y => simpa [ket,entry] using h (x.reverse++y)


variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def kernel (x y : E) := ⟪x,y⟫_ℂ
def restrictModes (b : HilbertBasis J ℂ E) (s : Finset J) (f : E) (j : s) := ⟪b j,f⟫_ℂ

theorem cov_limit (b : HilbertBasis J ℂ E) (f g : E) :
    Tendsto (fun s => cov (restrictModes b s f) (restrictModes b s g)) atTop
      (𝓝 (kernel f g)) := by
  simp only [cov,restrictModes,inner_conj_symm]
  simp_rw [Finset.sum_coe_sort _ (fun j => ⟪f,b j⟫_ℂ * ⟪b j,g⟫_ℂ)]
  exact b.hasSum_inner_mul_inner f g

theorem moment_limit (b : HilbertBasis J ℂ E) (x : List E) :
    Tendsto (fun s => moment (restrictModes b s) x) atTop (𝓝 (wick kernel x)) := by
  simp_rw [lattice_wick]
  exact wick_limit (A := fun s f g => cov (restrictModes b s f) (restrictModes b s g))
    (cov_limit b) x

variable [CompleteSpace E]

def vacuum (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Moments E where
  W := wick kernel
  unit := rfl
  positive v := by
    obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ E
    have h := form_limit (V := fun s => moment (restrictModes b s)) (moment_limit b) v v
    simp_rw [realized] at h
    refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h)
      (Eventually.of_forall fun _ => inner_self_nonneg (𝕜 := ℂ)),?_⟩
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h)
      (tendsto_const_nhds.congr (fun _ => (inner_self_im (𝕜 := ℂ) _).symm))


theorem wick_exchange (f g : E) (p l : List E) :
    wick kernel (p ++ f :: g :: l) - wick kernel (p ++ g :: f :: l) =
      (kernel f g - kernel g f) * wick kernel (p ++ l) := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℂ E
  refine tendsto_nhds_unique ((moment_limit b _).sub (moment_limit b _)) ?_
  simp_rw [exchange]
  exact ((cov_limit b f g).sub (cov_limit b g f)).mul (moment_limit b _)


end
end FromAxioms.FreeField
