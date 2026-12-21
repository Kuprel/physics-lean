import CheckSlide
import checks.CheckSlabReflection

/-!
# Keeping the center fixed when enlarging a slab

Translate a narrow odd function into the interior by the difference
of half-widths. It is now odd for the larger slab's reflection.
The inverse translation on configurations leaves the detector value
unchanged. All distances are integer lattice distances.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set YangMills Wilson Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} {K L : ℕ} {a : C(Configuration g l,ℂ)}

theorem room (h : 2*K < l.val) (c : L ≤ K) (u : InSlab (2*L) a) :
    InSlab (2*K) (later (K-L) a) :=
  Rectangle.later_in h (by omega) u

theorem centered (c : L ≤ K)
    (k : ∀ U, a (timeMirrorLinks (advance g l (2*L) U)) = -a U) (U : Configuration g l) :
    later (K-L) a (timeMirrorLinks (advance g l (2*K) U)) = -later (K-L) a U := by
  change a (advance g l (K-L) (timeMirrorLinks (advance g l (2*K) U))) =
    -a (advance g l (K-L) U)
  rw [show 2*K = (K-L)+(2*L+(K-L)) by omega,← advance_add,advance_mirror,← advance_add,k]

theorem undo (d : ℕ) (a : C(Configuration g l,ℂ)) (U : Configuration g l) :
    later d a (shifted g (-(jump l d)) U) = a U := by
  apply congrArg a
  funext e
  change U (e.1 + jump l d + -(jump l d),e.2) = U e
  rw [add_neg_cancel_right]

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.room
#print axioms WilsonPublicCheck.SlabReflection.centered
#print axioms WilsonPublicCheck.SlabReflection.undo
