import math.ThermalLength

/-!
# The Einstein equation for the metric of the quantum transports

An independent prescription evolves each frame in one variable.
The squared length read from its matrix velocity agrees on every
differentiable path with a smooth solution of the vacuum Einstein
equation. The angular period is respected by the metric even if
the frames themselves have monodromy.
-/
namespace Theory.ThermalCircle.Frame
noncomputable section
set_option autoImplicit false
open Matrix AdSGlobal BTZQuotient AdSCylinder Real Wave
open scoped Matrix.Norms.Operator ContDiff

variable {Q : QuadraticForm ℝ Mat} {X A B : ℝ → SL} {L : ℝ}
  {d e : ℕ} {z w G : ℝ} {a : Wave.Vector d} {b : Wave.Vector e}

def Develops (L G z w : ℝ) (a : Wave.Vector d) (b : Wave.Vector e) (A B : ℝ → SL) :=
  Transport true (fun y => 4*G/L * stress w b y) A ∧
  Transport false (fun y => 4*G/L * stress z a y) B

theorem exists_unique (L G z w : ℝ) (a : Wave.Vector d) (b : Wave.Vector e) :
    ∃! p : (ℝ → SL) × (ℝ → SL), Develops L G z w a b p.1 p.2 := by
  obtain ⟨U,u,r⟩ := transport true
    ((smooth w b).continuous.const_mul (4*G/L))
  obtain ⟨V,v,s⟩ := transport false
    ((smooth z a).continuous.const_mul (4*G/L))
  exact ⟨(U,V),⟨u,v⟩,fun _ h => Prod.ext (r _ h.1) (s _ h.2)⟩

theorem quadratic (L p r q u k v : ℝ) :
    ![u,k,v] ⬝ᵥ (AdSGravity.bulk (exp q) ((p+r)/2) ((p-r)/2) L *ᵥ ![u,k,v]) =
      L^2 * line p r (exp q) u (exp q*k) v := by
  simp [AdSGravity.bulk,AdSGravity.metric,BTZ.metric,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three,line]
  ring

theorem pullback (h : FrameLaw Q) (ha : Aligned Q X) (p : Develops L G z w a b A B)
    {t q x : ℝ → ℝ} {s u k v : ℝ}
    (ht : HasDerivAt t u s) (hq : HasDerivAt q k s) (hx : HasDerivAt x v s) :
    interval L Q A B X t q x s =
      ![u,k,v] ⬝ᵥ (Wave.metric L (observation L G z w a b) (t s) (q s) (x s) *ᵥ ![u,k,v]) := by
  rw [reading h ha p.1 p.2 L ht hq hx,Wave.metric,quadratic]
  simp only [observation,Wave.transport,sub_eq_add_neg]

def Induces (L : ℝ) (Q : QuadraticForm ℝ Mat) (A B X : ℝ → SL) (u : Global L) :=
  ∀ (t q x : ℝ → ℝ) (s h k v : ℝ),
    HasDerivAt t h s → HasDerivAt q k s → HasDerivAt x v s →
    interval L Q A B X t q x s =
      ![h,k,v] ⬝ᵥ (metricTensor u (Circle.exp (x s),t s,q s) *ᵥ ![h,k,v])

theorem emerges (hL : L ≠ 0) (h : FrameLaw Q) (ha : Aligned Q X)
    (p : Develops L G z w a b A B) :
    ∃! u : Global L, reads u (observation L G z w a b) ∧ Induces L Q A B X u ∧
      (∀ i j, ContDiff ℝ ∞ (fun y : Cover => metricTensor u (AngularCover.project y) i j)) ∧
      AdSGravity.Vacuum BTZ.radius BTZ.reciprocal u.val.val.1 u.val.val.2 AdSBoundary.D L := by
  let u := solution hL G z w a b
  have r : reads u (observation L G z w a b) := realizes hL G z w a b
  refine ⟨u,⟨r,?_,smooth_metric _,field_equation _⟩,
    fun v f => Wave.unique hL f.1 r⟩
  intro t q x s i j l dt dq dx
  rw [pullback h ha p dt dq dx,Wave.metric_eq hL r]

theorem construction (hL : L ≠ 0) (G z w : ℝ) (a : Wave.Vector d) (b : Wave.Vector e) :
    ∃ A B u, Develops L G z w a b A B ∧ reads u (observation L G z w a b) ∧
      Induces L measurement A B base u ∧
      AdSGravity.Vacuum BTZ.radius BTZ.reciprocal u.val.val.1 u.val.val.2 AdSBoundary.D L := by
  obtain ⟨⟨A,B⟩,p,_⟩ := exists_unique L G z w a b
  obtain ⟨u,⟨r,l,_,v⟩,_⟩ := emerges hL exists_measure (aligned exists_measure) p
  exact ⟨A,B,u,p,r,l,v⟩

end
end Theory.ThermalCircle.Frame
