import FromAxioms.Reconstruction
import FromAxioms.DeviceExample

/-!
# The laboratories of the complex matrix family

Use trace as total weight and the original bounded readings on every
cone. Their joint readings are traces against tensor products. This
also proves that retaining either answer gives a preparation.
-/

namespace FromAxioms.MatrixLabs
open Matrix QuantumCone QuantumOperations StateAutomorphisms StateEffects ManyBitPauli
open Products StateCount TestCones Postselection Apart Laboratory Reconstruction
open scoped TensorProduct ComplexOrder Kronecker
noncomputable section

variable {n a b : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def read (E : M) : Module.Dual ℝ (Space n) :=
  (odds E).comp (Submodule.subtype _)

theorem total (x : Space n) : read 1 x = x.val.trace.re := by
  change ((1 : M) * x.val).trace.re = _
  rw [one_mul]

def weight (n : ℕ) : Weight (quantumSystem n) where
  total := read 1
  pos := by
    intro x hx h
    have p : x.val.PosSemidef := hx
    have t := Complex.nonneg_iff.mp p.trace_nonneg
    rw [total]
    exact t.1.lt_of_ne fun e => h (Subtype.ext (p.trace_eq_zero_iff.mp (Complex.ext e.symm t.2.symm)))

theorem normalized (n : ℕ) : base (weight n) = (family n).states := by
  ext x
  change x.val.PosSemidef ∧ read 1 x = 1 ↔ x.val.PosSemidef ∧ x.val.trace = 1
  rw [total]
  exact and_congr_right fun hx =>
    ⟨fun h => Complex.ext h (Complex.nonneg_iff.mp hx.trace_nonneg).2.symm,
      fun h => by rw [h,Complex.one_re]⟩

theorem read_effect {E : M} (he : Effect E) : read E ∈ (family n).effects :=
  fun _ hx => valid he hx

theorem on_cone {e : Module.Dual ℝ (Space n)} (he : e ∈ (family n).effects)
    {x : Space n} (hx : x ∈ (quantumSystem n).cone) : 0 ≤ e x := by
  by_cases nz : x = 0
  · simp [nz]
  obtain ⟨y,hy,h⟩ := normalize (weight n) hx nz
  rw [normalized] at hy
  rw [h,map_smul,smul_eq_mul]
  exact mul_nonneg ((weight n).pos x hx nz).le ((family n).valid e he hy).1

theorem complete (n : ℕ) : TestCones.Complete (A := quantumSystem n) (family n).effects := by
  intro x
  refine ⟨fun hx _ he => on_cone he hx,fun h => ?_⟩
  apply positive_of_pure ((mem_span_iff x.val).mp x.property)
  intro v hv
  rw [trace_mul_comm]
  exact h _ (read_effect ⟨(ketbra_mem hv).1,complement_pure hv⟩)

theorem pointed (n : ℕ) : Pointed (quantumSystem n) := by
  intro x hx hn
  by_contra h
  have h1 := (weight n).pos _ hx h
  have h2 := (weight n).pos _ hn (neg_ne_zero.mpr h)
  rw [map_neg] at h2
  exact (not_lt_of_ge h1.le) (neg_pos.mp h2)

def tests (n : ℕ) : TestsFor (quantumSystem n) :=
  of_complete _ (read 1) (complete n) (pointed n) (by
    intro e he x hx
    rw [LinearMap.sub_apply,total,show x.val.trace = 1 from hx.2,Complex.one_re]
    exact ⟨sub_nonneg.mpr ((family n).valid e he hx).2,
      sub_le_self _ ((family n).valid e he hx).1⟩)

theorem realized {e : Module.Dual ℝ (Space n)} (he : e ∈ (family n).effects) :
    ∃ E : M, Effect E ∧ e = read E := by
  obtain ⟨E,hE,val⟩ := (identifies_chart (Equiv.refl (Fin n))).effect _ he
  have eq (x : Space n) (hx : x ∈ (quantumSystem n).cone) : e x = read E x := by
    by_cases nz : x = 0
    · simp [nz]
    obtain ⟨y,hy,h⟩ := normalize (weight n) hx nz
    rw [normalized] at hy
    rw [h,map_smul,map_smul]
    exact congrArg (_ • ·) (show e y = read E y from val y hy)
  refine ⟨E,hE,LinearMap.ext fun x => ?_⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := (quantumSystem n).difference x
  rw [map_sub,map_sub,eq y hy,eq z hz]

def tomography : Laboratory.Tomography quantumSystem :=
  fun a b _ _ => ⟨(quantumTables a b).table,(quantumTables a b).separates⟩

theorem tensor_read {E : Matrix (Fin a) (Fin a) ℂ} {F : Matrix (Fin b) (Fin b) ℂ}
    (he : E.IsHermitian) (hf : F.IsHermitian)
    (t : Space a ⊗[ℝ] Space b) :
    read F (slice t (read E)) = read (kr E F) (kronEquiv a b t) := by
  induction t with
  | zero => simp [slice]
  | add x y hx hy =>
    rw [← ProductLimits.read] at hx hy ⊢
    rw [map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [slice_product,map_smul,smul_eq_mul]
    change (E*x.val).trace.re * (F*y.val).trace.re = (kr E F * kr x.val y.val).trace.re
    have tr (A : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
        (A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).trace = A.trace :=
      finProdFinEquiv.symm.sum_comp (fun i => A i i)
    rw [kr,kr,submatrix_mul_equiv,← mul_kronecker_mul,tr,trace_kronecker,
      ← trace_real he ((mem_span_iff _).mp x.property),
      ← trace_real hf ((mem_span_iff _).mp y.property),← Complex.ofReal_mul]
    rfl

theorem joint (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odds (tomography a b ha hb) (tests a).tests (tests b).tests := by
  intro z hz e he f hf
  obtain ⟨E,hE,rfl⟩ := realized he
  obtain ⟨F,hF,rfl⟩ := realized hf
  rw [tensor_read hE.1.isHermitian hF.1.isHermitian]
  change 0 ≤ read _ (kronEquiv a b ((kronEquiv a b).symm z))
  rw [LinearEquiv.apply_symm_apply]
  exact (Capacity.trace_mul_posSemidef_nonneg _ _ (kr_posSemidef hE.1 hF.1) hz).1

theorem present (hn : 1 ≤ n) : (base (tests n).weight).Nonempty := by
  change (base (weight n)).Nonempty
  rw [normalized]
  let v : Fin n → ℂ := Pi.single ⟨0,hn⟩ 1
  have hv : Universal.ketbra v v ∈ densities (Fin n) := ketbra_mem (by simp [v])
  exact ⟨⟨_,hermitian_mem_span hv.1.isHermitian⟩,hv⟩

def labs : Labs tomography where
  tests := tests
  odds := fun _ _ ha hb => joint ha hb
  left := fun _ _ ha hb => (retain_iff _ _ _ (joint ha hb)).mpr
    (conditioning _ _ _ (complete _) (joint ha hb))
  right := by
    intro a b ha hb
    have h : Odds (JointProducts.swap (tomography a b ha hb)) (tests b).tests (tests a).tests := by
      intro z hz f hf e he
      exact (JointProducts.read_swap _ e f) ▸ joint ha hb z hz e he f hf
    exact (retain_iff _ _ _ h).mpr (conditioning _ _ _ (complete _) h)
  separate := by
    intro a b ha hb
    have h : ProductPreparations (tomography a b ha hb) := (quantumTables a b).prepare
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ (compatible_of_products _ _ _ _ h)
      (present ha) (present hb)⟩⟩

def dynamics : Dynamics labs where
  changes n := (family n).changes
  onto := by
    intro n g hg
    change ⇑g '' base (weight n) = base (weight n)
    rw [normalized]
    exact (family n).onto g hg

theorem same_family : observed dynamics = family := by
  funext n
  have e : base (labs.tests n).weight = (family n).states := normalized n
  unfold observed
  simp only [e]
  rfl

open BitCoords PairTables
local notation "S" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem first (x : Space 2) : (blochChart.coords x).1 = read 1 x := by
  rw [total,Matrix.trace,Fin.sum_univ_two]
  rfl

theorem bit_states (x : Space 2) : x ∈ (family 2).states ↔
    x ∈ (quantumSystem 2).cone ∧ (blochChart.coords x).1 = 1 := by
  rw [← normalized,first]
  rfl

theorem all_bit_tests : Laboratory.ExactBitTests labs blochChart := by
  intro e he x hx
  obtain ⟨hpos,h1⟩ := (bit_states _).mp hx
  obtain ⟨t,_,a,ha,eq⟩ := blochChart.image.subset ⟨x,hpos,rfl⟩
  rw [eq] at h1
  change t * 1 = 1 at h1
  rw [mul_one] at h1
  rw [h1,one_smul] at eq
  rw [homog_unit _ _ eq]
  exact he a ha

theorem one_level : Single labs blochChart := by
  intro e he hz
  have bound (a) (ha : a ∈ S) : e a ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨x,hx,eq⟩ := blochChart.image.symm.subset
      (show (1,a) ∈ {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • (1,x)} from
        ⟨1,zero_le_one,a,ha,(one_smul _ _).symm⟩)
    rw [← homog_unit _ _ eq]
    exact (family 2).valid _ he ((bit_states _).mpr ⟨hx,by rw [eq]⟩)
  let g := e.linear.toContinuousLinearMap
  have eq (a) : e a = g a + e 0 := congrFun e.decomp a
  intro x hx y hy
  obtain ⟨z,hz,zero⟩ := hz
  exact QuantumSystems.model.unique g (e 0) (fun a ha => by rw [← eq]; exact bound a ha)
    ⟨z,hz,(eq _).symm.trans zero⟩ x hx.1 y hy.1 ((eq _).symm.trans hx.2) ((eq _).symm.trans hy.2)

end
end FromAxioms.MatrixLabs
