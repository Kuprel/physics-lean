import math.EventWave

/-!
# The Lorentzian signature of the recovered form

A diagonal frame is an output. The polarized form is unique as a
bilinear map on the rates of observables. It can be evaluated without
choosing the frame produced in the proof.
-/

namespace Theory.EventGeometry
noncomputable section
open LinearMap

variable {E : Type*} {D : Table E} {p : E} {n : ℕ}

/-- Existence includes uniqueness on the whole intrinsic tangent space. -/
def Metric (D : Table E) (p : E) : Prop :=
  ∃ r : Regular D p, ∃! g : LinearMap.BilinForm ℝ (Tangent D p),
    g.IsSymm ∧ g.Nondegenerate ∧ ∀ v w, g v w = r.pair v w

theorem metric_of_model {A : Type*} [AddCommGroup A] [Module ℝ A]
    (r : Regular D p) (e : A ≃ₗ[ℝ] Tangent D p) (g : LinearMap.BilinForm ℝ A)
    (symm : g.IsSymm) (nd : g.Nondegenerate) (h : ∀ v, r.square (e v) = g v v) :
    Metric D p := by
  let b := LinearMap.BilinForm.congr e g
  have a (v w : Tangent D p) : b v w = r.pair v w := by
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨y,rfl⟩ := e.surjective w
    rw [Regular.pair,← map_add,h,h,h]
    simp only [b,LinearMap.BilinForm.congr_apply,LinearEquiv.symm_apply_apply,
      map_add,LinearMap.add_apply,symm.eq y x]
    ring
  refine ⟨r,b,⟨⟨fun v w => by rw [a,a,r.pair_symm]⟩,nd.congr e,a⟩,?_⟩
  intro k hk
  exact LinearMap.BilinForm.ext fun v w => (hk.2.2 v w).trans (a v w).symm

namespace Wave

def minkowski (n : ℕ) : LinearMap.BilinForm ℝ (Point n) :=
  LinearMap.mk₂ ℝ (fun v w : Point n =>
    -(v.1*w.1) + v.2.1*w.2.1 + ∑ i, v.2.2 i * w.2.2 i)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,
        Finset.sum_add_distrib]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_assoc,
        ← Finset.mul_sum]; ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,
        Finset.sum_add_distrib]; ring)
    (by
      intros
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intros; ring)

theorem minkowski_eq (v w : Point n) :
    minkowski n v w = -(v.1*w.1) + v.2.1*w.2.1 + ∑ i, v.2.2 i * w.2.2 i := rfl

theorem minkowski_symm (n : ℕ) : (minkowski n).IsSymm :=
  ⟨fun x y => by simp only [minkowski_eq,mul_comm]⟩

theorem minkowski_nondegenerate (n : ℕ) : (minkowski n).Nondegenerate := by
  have a : (minkowski n).SeparatingLeft := by
    intro v hv
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [minkowski_eq] using hv (1,0,0)
    · simpa [minkowski_eq] using hv (0,1,0)
    · funext i
      simpa [minkowski_eq,axis,Pi.single_apply,mul_ite] using hv (axis i)
  exact ⟨a,fun v hv => a v (fun w => ((minkowski_symm n).eq v w).trans (hv w))⟩

/-- Adapt an orthonormal frame to the recovered null coordinates. -/
def nullFrame (n : ℕ) (a : ℝ) : Point n ≃ₗ[ℝ] Point n where
  toFun v := (v.2.1+v.1, (v.2.1-v.1-a*(v.2.1+v.1))/2,v.2.2)
  invFun w := ((w.1-2*w.2.1-a*w.1)/2,(w.1+2*w.2.1+a*w.1)/2,w.2.2)
  left_inv := by intro v; ext <;> simp <;> ring
  right_inv := by intro v; ext <;> simp <;> ring
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro c x; ext <;> simp <;> ring

theorem diagonal (a : ℝ) (v : Point n) :
    form a (nullFrame n a v) = minkowski n v v := by
  simp only [nullFrame,form,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    minkowski_eq,← sq]
  ring

end Wave
open Wave

def Lorentzian (D : Table E) (p : E) (n : ℕ) : Prop :=
  ∃ r : Regular D p, ∃ e : Point n ≃ₗ[ℝ] Tangent D p,
    ∀ v, r.square (e v) = minkowski n v v

theorem Lorentzian.metric (h : Lorentzian D p n) : Metric D p := by
  obtain ⟨r,e,b⟩ := h
  exact metric_of_model r e _ (minkowski_symm n) (minkowski_nondegenerate n) b

theorem Lorentzian.signs (h : Lorentzian D p n) (r : Regular D p) :
    (∃ v, r.square v = -1) ∧ (∃ w, r.square w = 1) ∧ (∃ u, u ≠ 0 ∧ r.square u = 0) := by
  obtain ⟨s,e,b⟩ := h
  refine ⟨⟨e (1,0,0),?_⟩,⟨e (0,1,0),?_⟩,e (1,1,0),?_,?_⟩
  · rw [b]; simp [minkowski_eq]
  · rw [b]; simp [minkowski_eq]
  · simp
  · rw [b]; simp [minkowski_eq]

theorem no_self_lorentzian {P : Table E} (valid : Valid P) (diag : ∀ x, P x x = 1) :
    ¬ Lorentzian (contrast P) p n := by
  intro h
  obtain ⟨r,_⟩ := id h
  obtain ⟨v,e⟩ := (h.signs r).1
  linarith [Regular.self_nonneg valid diag r v]

theorem Wave.Marks.Passes.lorentzian {M : Marks E n} (a : M.Passes D) (p : E) :
    Lorentzian D p n := by
  refine ⟨a.regular p,(nullFrame n (M.height D p)).trans (a.chart p).tangentEquiv,fun v => ?_⟩
  rw [LinearEquiv.trans_apply,a.recovered_square,diagonal]

end
end Theory.EventGeometry
