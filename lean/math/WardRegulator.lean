import math.WardLine

/-!
# Open and closed insertions with a common regulator

The regulator acts on the whole sum of terms before integration. For
example, regulator species can have different masses and signed weights.
Only the summed quantities need be integrable. The closed-line argument
uses translation of the loop variable, so a cutoff that spoils the
translation cannot silently be discarded.
-/
namespace Theory.WardTakahashi
noncomputable section
open Theory.QEDScattering
open Theory.Soft (slash dot gam)
open MeasureTheory
open scoped Matrix.Norms.Elementwise
local instance : ContinuousENorm SpinMatrix := SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- Remaining photon factors, end matrices, traces, and symmetry weights
are linear in the selected fermion line. -/
structure Term where
  mass : ℝ
  links : List Link
  finish : SpinMatrix →ₗ[ℝ] SpinMatrix

def traced (M : SpinMatrix) : SpinMatrix →ₗ[ℝ] SpinMatrix where
  toFun X := Matrix.trace X • M
  map_add' X Y := by simp [add_smul]
  map_smul' t X := by
    simp only [Matrix.trace_smul, RingHom.id_apply]
    exact smul_assoc t _ _

def ends (A B : SpinMatrix) : SpinMatrix →ₗ[ℝ] SpinMatrix where
  toFun X := A * X * B
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' t X := by simp

def value (l : List Term) (p : Four) : SpinMatrix :=
  (l.map fun t => t.finish (chain t.mass p t.links)).sum

def radiation (l : List Term) (p q : Four) : Vertex :=
  fun μ => (l.map fun t => t.finish (attach t.mass p q t.links μ)).sum

def away (l : List Term) (p : Four) :=
  ∀ t ∈ l, admissible t.mass p t.links

theorem add_contract (q : Four) (v w : Vertex) :
    contract q (v+w) = contract q v + contract q w := by
  simp [contract,slash,smul_add,Finset.sum_add_distrib]

theorem map_contract (q : Four) (v : Vertex) (L : SpinMatrix →ₗ[ℝ] SpinMatrix) :
    contract q (fun μ => L (v μ)) = L (contract q v) := by simp [contract,slash]

theorem sum_insertions {p q : Four} {l : List Term} (h : away l p) (h' : away l (p+q)) :
    contract q (radiation l p q) = value l p - value l (p+q) := by
  induction l with
  | nil => simp [contract,slash,radiation,value]
  | cons t l ih =>
    have hv (x : Four) : value (t::l) x = t.finish (chain t.mass x t.links) + value l x := by
      simp [value]
    have hr : radiation (t::l) p q = (fun μ => t.finish (attach t.mass p q t.links μ)) +
        radiation l p q := by funext μ; simp [radiation]
    rw [hr,add_contract,map_contract,telescoping (h t (by simp)) (h' t (by simp)),
      map_sub,ih (fun s hs => h s (.tail _ hs)) (fun s hs => h' s (.tail _ hs)),hv,hv]
    abel


variable {K : Type} [MeasurableSpace K]

/-- The internal momentum at a link is the routed momentum `r x` plus
the link offset. All three integrals use the same regulator. -/
structure Batch (μ : Measure K) (q : Four) where
  terms : K → List Term
  r : K → Four
  safe : ∀ᵐ x ∂μ, away (terms x) (r x) ∧ away (terms x) (r x + q)
  before : Integrable (fun x => value (terms x) (r x)) μ
  after : Integrable (fun x => value (terms x) (r x + q)) μ
  inserted : ∀ i, Integrable (fun x => radiation (terms x) (r x) q i) μ

namespace Batch
variable {μ : Measure K} {q : Four} (b : Batch μ q)

def start := ∫ x, value (b.terms x) (b.r x) ∂μ
def stop := ∫ x, value (b.terms x) (b.r x + q) ∂μ
def correction : Vertex := fun i => ∫ x, radiation (b.terms x) (b.r x) q i ∂μ

theorem open_line : contract q b.correction = b.start - b.stop := by
  let F := fun i x => q i • radiation (b.terms x) (b.r x) q i
  have hf : ∀ i ∈ Finset.univ, Integrable (F i) μ :=
    fun i _ => (b.inserted i).smul (q i)
  calc
    _ = ∫ x, ∑ i, F i x ∂μ := by
      rw [integral_finsetSum _ hf]
      simp only [contract,slash,correction,F,integral_smul]
    _ = _ := by
      rw [start,stop,← integral_sub b.before b.after]
      apply integral_congr_ae
      filter_upwards [b.safe] with x hx
      exact sum_insertions hx.1 hx.2

/-- Route q around a closed charged loop. A shift of its integration
variable leaves all offsets and spectator factors unchanged. -/
theorem closed_line [AddGroup K] [MeasurableAdd K] [μ.IsAddRightInvariant]
    (v : K) (ht : ∀ᵐ x ∂μ, b.terms (x+v) = b.terms x)
    (hr : ∀ᵐ x ∂μ, b.r (x+v) = b.r x + q) : contract q b.correction = 0 := by
  rw [open_line,sub_eq_zero,start,stop,
    ← integral_add_right_eq_self (fun x => value (b.terms x) (b.r x)) v]
  apply integral_congr_ae
  filter_upwards [ht,hr] with x h h'
  rw [h,h']

end Batch


end
end Theory.WardTakahashi
