import math.LegendreFrame
import math.WernerBound

/-!
# From a realizable polynomial to Werner locality

A single local zonal polynomial with a sufficiently large linear
coefficient suffices. Compactness gives the vector maximizer. The
Legendre bounds at that maximizer hold in every finite experiment.
The number of non-linear terms below matches the numerical filter,
whose final odd degree is 7999.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open Set WernerLocality

theorem sphere_compact : CompactSpace Dir := by
  apply isCompact_iff_compactSpace.mp
  have c : IsCompact {x : Vec | ∀ i, x i ∈ Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine c.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx i
  exact abs_le.mp (coordinate ⟨x,hx⟩ i)

theorem optimum {m n : ℕ} (F : Table m n →ₗ[ℝ] ℝ) :
    ∃ (a : Fin m → Dir) (b : Fin n → Dir), Best F a b ∧ 0 ≤ F (dots a b) := by
  let : CompactSpace Dir := sphere_compact
  let s := fun p : (Fin m → Dir) × (Fin n → Dir) => F (dots p.1 p.2)
  have c : Continuous s := F.continuous_of_finiteDimensional.comp
    (show Continuous (fun p : (Fin m → Dir) × (Fin n → Dir) => dots p.1 p.2) by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have ci : Continuous (fun p : (Fin m → Dir) × (Fin n → Dir) => p.1 i) :=
        (continuous_apply i).comp continuous_fst
      have cj : Continuous (fun p : (Fin m → Dir) × (Fin n → Dir) => p.2 j) :=
        (continuous_apply j).comp continuous_snd
      have coe : Continuous (fun x : Dir => (x.val : Vec)) := continuous_subtype_val
      have ev (k : Fin 3) : Continuous (fun x : Dir => x.val k) :=
        (continuous_apply k).comp coe
      exact continuous_finsetSum _ fun k _ => ((ev k).comp ci).mul ((ev k).comp cj))
  let x : Dir := ⟨![1,0,0],by simp [Fin.sum_univ_succ]⟩
  let y : Dir := ⟨![0,1,0],by simp [Fin.sum_univ_succ]⟩
  obtain ⟨⟨a,b⟩,_,h⟩ := isCompact_univ.exists_isMaxOn
    ⟨(fun _ => x,fun _ => y),mem_univ _⟩ c.continuousOn
  refine ⟨a,b,fun u v => h (mem_univ (u,v)),?_⟩
  have e : dots (m:=m) (n:=n) (fun _ => x) (fun _ => y) = 0 := by
    ext i j
    simp [dots,x,y,Fin.sum_univ_succ]
  have ht : F (dots (fun _ => x) (fun _ => y)) ≤ F (dots a b) :=
    h (mem_univ (fun _ => x,fun _ => y))
  rw [e,map_zero] at ht
  exact ht

abbrev Terms := Fin 3999
def degree (k : Terms) := 2*k.val+3

def kernelTable {m n : ℕ} (L : ℝ) (c : Terms → ℝ) (a : Fin m → Dir) (b : Fin n → Dir) :
    Table m n := L • dots a b + ∑ k, c k • (fun i j => P (degree k) (dots a b i j))

theorem certificate {r L : ℝ} (c : Terms → ℝ)
    (margin : r + ∑ k, |c k| ≤ L)
    (model : ∀ m n (a : Fin m → Dir) (b : Fin n → Dir), Local (kernelTable L c a b)) :
    WernerBound.Certificate r := by
  intro m n a b F hf
  obtain ⟨u,v,best,nn⟩ := optimum F
  refine ⟨F (dots u v),L,c,fun k => F (fun i j => P (degree k) (dots u v i j)),
    nn,best a b,?_,fun k => legendre_score best _ (by unfold degree;omega),margin⟩
  have h := inequality hf (model m n u v)
  simpa only [kernelTable,map_add,map_smul,map_sum,smul_eq_mul] using h

theorem transfer {r L : ℝ} (hr : 0 ≤ r) (c : Terms → ℝ)
    (margin : r + ∑ k, |c k| ≤ L)
    (model : ∀ m n (a : Fin m → Dir) (b : Fin n → Dir), Local (kernelTable L c a b)) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility :=
  WernerBound.transfer hr (certificate c margin model)

end
end Theory.TangentScore
