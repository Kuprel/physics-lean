import FromAxioms.ScalarSplit
import FromAxioms.PatchCuts

/-!
# Independence of the undeformed scalar algebra from the patch

The Weyl action on coherent states depends only on the two one-particle
vectors. It extends continuously to the common real subspace. Thus all
charts have exactly the same commutant before any displacement.
-/
namespace FromAxioms.ScalarPlane.Split
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum CyclicIsometry ScalarCoherent
  LightFrontShell Set CutEntropy
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℝ} {D : Set H} (q : Split m D)

theorem add (f g : Test × Test) : q.packet (f+g) = q.packet f + q.packet g := by
  have e (a : Test × Test) :
      ⟪q.packet a,q.packet (f+g) - (q.packet f + q.packet g)⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_add_right,q.gram,q.gram,q.gram,Prod.fst_add,
      Prod.snd_add,sum_right,sum_right]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,inner_add_left,e,e,e,zero_add,sub_zero]

theorem neg (f : Test × Test) : q.packet (-f) = -q.packet f :=
  eq_neg_of_add_eq_zero_left (by rw [← q.add,neg_add_cancel,q.zero])

def project (D : Set H) (v : H) : States D :=
  (space (fun x : D => normalized x.val)).orthogonalProjectionOnto (normalized v)

theorem project_cont (D : Set H) : Continuous (project D) :=
  (space (fun x : D => normalized x.val)).orthogonalProjectionOnto.continuous.comp
    continuous_normalized

theorem project_eq (f : Test × Test) : project D (q.packet f) = q.vector f :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (q.vector f)

def shift (D : Set H) (u v : H) : States D :=
  Complex.exp (-Complex.I * (⟪u,v⟫_ℂ).im) • project D (u+v)

theorem shift_cont (D : Set H) : Continuous (Function.uncurry (shift D)) := by
  unfold Function.uncurry shift
  have e : Continuous (fun z : H × H => Complex.exp (-Complex.I * (⟪z.1,z.2⟫_ℂ).im)) := by
    fun_prop
  exact e.smul ((project_cont D).comp (continuous_fst.add continuous_snd))

def W := NullPatch.W (vacuum m) (vacuum m) q.product

theorem action (f g : Test × Test) :
    q.W f (q.vector g) = shift D (q.packet f) (q.packet g) := by
  rw [shift,← q.add,q.project_eq,q.gram,Complex.add_im,Complex.ofReal_add,mul_add,
    Complex.exp_add]
  change _ = (factor (spectrum m) f.1 g.1 * factor (spectrum m) f.2 g.2) •
    q.vector ((f+g).1,(f+g).2)
  rw [← q.product_pair,Prod.fst_add,Prod.snd_add]
  rw [← q.product_pair,W,NullPatch.action]
  simp only [WeylVacuum.vector,← mul_apply_eq_comp,(vacuum m).weyl,smul_apply,
    map_smul q.product.pair,map_smul,smul_smul]
  rw [mul_comm]

theorem on_domain (f : Test × Test) {v : H} (hv : v ∈ D) :
    q.W f (project D v) = shift D (q.packet f) v := by
  have h : closure (range q.packet) ⊆ {y | q.W f (project D y) = shift D (q.packet f) y} := by
    apply closure_minimal _ (isClosed_eq ((q.W f).continuous.comp (project_cont D))
      ((shift_cont D).comp (continuous_const.prodMk continuous_id)))
    rintro _ ⟨g,rfl⟩
    change q.W f (project D (q.packet g)) = _
    rw [q.project_eq,q.action]
    rfl
  rw [q.dense] at h
  exact h hv

theorem mem (g : Test × Test) : q.packet g ∈ D := by
  exact q.dense.subset (subset_closure (mem_range_self g))

theorem tested (T : States D →L[ℂ] States D) (f : Test × Test)
    {v w : H} (hv : v ∈ D) (hw : w ∈ D) :
    ⟪project D v,(q.W f * T) (project D w)⟫_ℂ =
      ⟪project D v,(T * q.W f) (project D w)⟫_ℂ ↔
    ⟪shift D (-q.packet f) v,T (project D w)⟫_ℂ =
      ⟪project D v,T (shift D (q.packet f) w)⟫_ℂ := by
  have e : star (q.W f) = q.W (-f) := NullPatch.adj _ _ _ _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,e,q.on_domain _ hv,q.neg,q.on_domain _ hw]

theorem transfer (p : Split m D) (T : States D →L[ℂ] States D)
    (h : ∀ f, q.W f * T = T * q.W f) (f : Test × Test) :
    p.W f * T = T * p.W f := by
  let L := p.W f * T
  let R := T * p.W f
  have eq (g : Test × Test) : L (q.vector g) = R (q.vector g) := by
    apply sub_eq_zero.mp
    apply q.total
    intro k
    rw [inner_sub_right,sub_eq_zero,← q.project_eq,← q.project_eq]
    apply (p.tested T f (q.mem k) (q.mem g)).mpr
    have closed : closure (range q.packet) ⊆ {u |
        ⟪shift D (-u) (q.packet k),T (project D (q.packet g))⟫_ℂ =
          ⟪project D (q.packet k),T (shift D u (q.packet g))⟫_ℂ} := by
      apply closure_minimal _ (isClosed_eq
        (((shift_cont D).comp (continuous_neg.prodMk continuous_const)).inner continuous_const)
        (continuous_const.inner (T.continuous.comp
          ((shift_cont D).comp (continuous_id.prodMk continuous_const)))))
      rintro _ ⟨i,rfl⟩
      exact (q.tested T i (q.mem k) (q.mem g)).mp (by rw [h])
    rw [q.dense] at closed
    exact closed (p.mem f)
  have e := full q.total (S:=LinearMap.eqLocus L.toLinearMap R.toLinearMap)
    (isClosed_eq L.continuous R.continuous) eq
  exact ContinuousLinearMap.ext fun x =>
    (show x ∈ LinearMap.eqLocus L.toLinearMap R.toLinearMap by rw [e];exact Submodule.mem_top)

def left := NullPatch.left (vacuum m) (vacuum m) q.product

theorem mem_left (T : States D →L[ℂ] States D) :
    T ∈ q.left 0 ↔ ∀ f, q.W f * T = T * q.W f := by
  have e (f : Test × Test) :
      NullPatch.W (NullWedge.shifted (vacuum m) 0) (vacuum m) q.product f = q.W f := by
    apply q.product.ext
    intro x y
    rw [W,NullPatch.action,NullPatch.action]
    change q.product.pair ((NullWedge.translateBy (vacuum m) 0).conjStarAlgEquiv
      ((vacuum m).W f.1) x) _ = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,NullWedge.inverse,
      neg_zero,NullWedge.origin,NullWedge.origin]
  simp only [left,NullPatch.mem_left,e]

theorem same_cut (p : Split m D) : q.left 0 = p.left 0 := by
  apply le_antisymm
  · exact fun T h => (p.mem_left T).mpr (q.transfer p T ((q.mem_left T).mp h))
  exact fun T h => (q.mem_left T).mpr (p.transfer q T ((p.mem_left T).mp h))

end
end FromAxioms.ScalarPlane.Split
