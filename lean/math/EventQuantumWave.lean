import math.EventBorn
import math.EventSignature

/-!
# Quantum comparisons for wave geometry

The forward construction realizes every profile. The converse separates
consistency of the normalized geometry from the stronger condition that
every raw table entry has the specified Gaussian realization.
-/

namespace Theory.EventGeometry.Wave
noncomputable section
open Matrix
open scoped Real

variable {n : ℕ} {E : Type*} {h : Point n → ℝ} {P : Table E}

def prepare (z : Point n) : Fin (n+3) → ℝ :=
  vecCons z.1 (vecCons z.2.1 (vecCons (z.1^2) z.2.2))

def compare (h : Point n → ℝ) (z : Point n) : Fin (n+3) → ℝ :=
  vecCons (z.2.1 + h z * z.1) (vecCons z.1 (vecCons (-h z / 2) z.2.2))

def sample (h : Point n → ℝ) (f : E → Point n) : Table E :=
  Gaussian.table (prepare ∘ f) (compare h ∘ f)

theorem born (h : Point n → ℝ) (f : E → Point n) : Born (sample h f) :=
  Gaussian.born _ _

theorem valid (h : Point n → ℝ) (f : E → Point n) : Valid (sample h f) :=
  Gaussian.valid _ _

theorem sample_interval (h : Point n → ℝ) (f : E → Point n) (x y : E) :
    contrast (sample h f) x y = interval h (f x) (f y) := by
  rw [sample,Gaussian.difference]
  simp only [Fin.sum_univ_succ,Function.comp_apply,prepare,compare,cons_val_zero,
    cons_val_succ,interval,form,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,← sq]
  ring

theorem sample_marks (hh : Profile h) (e : E ≃ Point n) :
    (Marks.pull e).Fits (contrast (sample h e)) h := by
  have rep := sample_interval h e
  refine ⟨?_,fun x => ?_,fun x y => ?_⟩
  · rw [show (Marks.pull e).locate (contrast (sample h e)) = ⇑e from funext (recover hh rep)]
    exact e.bijective
  · rw [recover hh rep,recover_height hh rep]
  · rw [recover hh rep,recover hh rep,rep]

theorem sample_geometry (hh : Profile h) (e : E ≃ Point n) (p : E) :
    dimension (contrast (sample h e)) p = n+2 ∧ Lorentzian (contrast (sample h e)) p n ∧
      Metric (contrast (sample h e)) p := by
  have a := (sample_marks hh e).passes hh
  exact ⟨a.rank p,a.lorentzian p,(a.lorentzian p).metric⟩

/-- This equivalence concerns the normalized observations. -/
theorem contrast_iff (P : Table E) (n : ℕ) :
    (∃ (h : Point n → ℝ) (e : E ≃ Point n), Profile h ∧
      contrast P = contrast (sample h e)) ↔
    ∃ M : Marks E n, M.Passes (contrast P) := by
  rw [← realization_iff]
  constructor
  · rintro ⟨h,e,a,b⟩
    exact ⟨h,a,e,by rw [b]; exact sample_interval h e⟩
  · rintro ⟨h,a,e,b⟩
    exact ⟨h,e,a,funext fun x => funext fun y => (b x y).trans (sample_interval h e x y).symm⟩

/-- Stronger test for the raw probabilities including the diagonal. -/
def Exact (P : Table E) (n : ℕ) : Prop :=
  ∃ (M : Marks E n) (a : M.Passes (contrast P)),
    P = sample (M.field (contrast P) a.full) (M.locate (contrast P))

theorem exact_iff (P : Table E) (n : ℕ) :
    Exact P n ↔ ∃ (h : Point n → ℝ) (e : E ≃ Point n), Profile h ∧ P = sample h e := by
  constructor
  · rintro ⟨M,a,b⟩
    exact ⟨_,M.grid _ a.full,a.profile,b⟩
  · rintro ⟨h,e,hh,rfl⟩
    have a := sample_marks hh e
    refine ⟨Marks.pull e,a.passes hh,?_⟩
    rw [a.field_eq,show (Marks.pull e).locate (contrast (sample h e)) = ⇑e from
      funext (recover hh (sample_interval h e))]

theorem Exact.result (a : Exact P n) (p : E) :
    Valid P ∧ Born P ∧ @T2Space E (topology (contrast P)) ∧
    dimension (contrast P) p = n+2 ∧ Lorentzian (contrast P) p n ∧ Metric (contrast P) p := by
  obtain ⟨h,e,hh,rfl⟩ := (exact_iff P n).mp a
  exact ⟨valid _ _,born _ _,((sample_marks hh e).passes hh).hausdorff,sample_geometry hh e p⟩

end
end Theory.EventGeometry.Wave
