import FromAxioms.DiracBranches

/-!
# Energy projections and evolution on the physical Hilbert space

Measurable matrix contractions act by Fourier multiplication. All pointwise
identities are transported through the almost-everywhere equivalence relation.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

theorem ext_fourier {x y : Space} (h : 𝓕 x = 𝓕 y) : x = y :=
  (Lp.fourierTransformₗᵢ X S).injective h

theorem norm_fourier_ext {x y : Space}
    (h : ∀ᵐ k ∂volume, ‖(𝓕 x) k‖ = ‖(𝓕 y) k‖) : ‖x‖ = ‖y‖ := by
  rw [← Lp.norm_fourier_eq x,← Lp.norm_fourier_eq y]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.ge))

structure Contraction (T : X → Op) : Prop where
  measurable : Measurable T
  small : ∀ k v, ‖T k v‖ ≤ ‖v‖

namespace Contraction
variable {T : X → Op} (a : Contraction T)

theorem mem (x : Space) (a : Contraction T) :
    MemLp (fun k => T k ((𝓕 x) k)) 2 volume := by
  apply (Lp.memLp (𝓕 x)).mono _ (Eventually.of_forall fun k => a.small k _)
  have he : Continuous (fun p : Op × S => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact he.comp_aestronglyMeasurable (a.measurable.aestronglyMeasurable.prodMk
    (Lp.aestronglyMeasurable (𝓕 x)))

def applyTo (a : Contraction T) (x : Space) : Space := 𝓕⁻ ((a.mem x).toLp _)

theorem spec (x : Space) :
    ∀ᵐ k ∂volume, (𝓕 (a.applyTo x)) k = T k ((𝓕 x) k) := by
  rw [applyTo,FourierTransform.fourier_fourierInv_eq]
  exact (a.mem x).coeFn_toLp

def operator : Space →L[ℂ] Space := LinearMap.mkContinuous
  ({ toFun := a.applyTo
     map_add' := by
       intro x y
       apply ext_fourier
       rw [FourierTransform.fourier_add]
       apply Lp.ext
       filter_upwards [a.spec (x+y),a.spec x,a.spec y,Lp.coeFn_add (𝓕 x) (𝓕 y),
         Lp.coeFn_add (𝓕 (a.applyTo x)) (𝓕 (a.applyTo y))] with k h hx hy hs hr
       rw [FourierTransform.fourier_add,hs] at h
       simp only [hr,Pi.add_apply,h,hx,hy,map_add]
     map_smul' := by
       intro c x
       apply ext_fourier
       simp only [RingHom.id_apply,FourierTransform.fourier_smul]
       apply Lp.ext
       filter_upwards [a.spec (c • x),a.spec x,Lp.coeFn_smul c (𝓕 x),
         Lp.coeFn_smul c (𝓕 (a.applyTo x))] with k h hx hs hr
       rw [FourierTransform.fourier_smul,hs] at h
       simp only [hr,Pi.smul_apply,h,hx,map_smul] } : Space →ₗ[ℂ] Space)
  1 (by
    intro x
    change ‖a.applyTo x‖ ≤ 1 * ‖x‖
    rw [one_mul,← Lp.norm_fourier_eq x,← Lp.norm_fourier_eq (a.applyTo x)]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [a.spec x] with k hk
    rw [hk]
    exact a.small _ _)
end Contraction


theorem energy_cont (m : ℝ) : Continuous (energy m) := by
  simp_rw [show energy m = fun k => Real.sqrt (m^2 + (2*Real.pi)^2 * ‖k‖^2)
    from funext (energy_physical m)]
  fun_prop

theorem sign_meas (m : ℝ) : Measurable (signOp m) := by
  apply Measurable.ite ((isClosed_eq (energy_cont m) continuous_const).measurableSet)
    measurable_const
  exact ((continuous_ofReal.comp (energy_cont m)).measurable.inv).smul
    (mult_cont (free m)).measurable

theorem plus_contract (m : ℝ) : Contraction (plus m) := by
  refine ⟨(show Measurable (fun _ : X => (2:ℂ)⁻¹) from measurable_const).smul
    ((show Measurable (fun _ : X => (1:Op)) from measurable_const).add (sign_meas m)),?_⟩
  intro k v
  nlinarith [split_norm m k v,sq_nonneg ‖minus m k v‖,norm_nonneg v]

theorem minus_contract (m : ℝ) : Contraction (minus m) := by
  refine ⟨(show Measurable (fun _ : X => (2:ℂ)⁻¹) from measurable_const).smul
    ((show Measurable (fun _ : X => (1:Op)) from measurable_const).sub (sign_meas m)),?_⟩
  intro k v
  nlinarith [split_norm m k v,sq_nonneg ‖plus m k v‖,norm_nonneg v]

theorem mode_contract (m t : ℝ) : Contraction (mode m t) := by
  have hc : Continuous (fun e => phase e t) := by unfold phase; fun_prop
  exact ⟨((hc.comp (energy_cont m)).measurable.smul (plus_contract m).measurable).add
    ((hc.comp (energy_cont m).neg).measurable.smul (minus_contract m).measurable),
    fun k v => (mode_norm m t k v).le⟩

def positive (m : ℝ) := (plus_contract m).operator
def negative (m : ℝ) := (minus_contract m).operator
def propagate (m t : ℝ) := (mode_contract m t).operator

theorem pos_spec (m : ℝ) (x : Space) :
    ∀ᵐ k ∂volume, (𝓕 (positive m x)) k = plus m k ((𝓕 x) k) := (plus_contract m).spec x

theorem neg_spec (m : ℝ) (x : Space) :
    ∀ᵐ k ∂volume, (𝓕 (negative m x)) k = minus m k ((𝓕 x) k) := (minus_contract m).spec x

theorem prop_spec (m t : ℝ) (x : Space) :
    ∀ᵐ k ∂volume, (𝓕 (propagate m t x)) k = mode m t k ((𝓕 x) k) := (mode_contract m t).spec x


theorem complementary (m : ℝ) (x : Space) : positive m x + negative m x = x := by
  apply ext_fourier
  rw [FourierTransform.fourier_add]
  apply Lp.ext
  filter_upwards [pos_spec m x,neg_spec m x,
    Lp.coeFn_add (𝓕 (positive m x)) (𝓕 (negative m x))] with k hp hn hs
  rw [hs,Pi.add_apply,hp,hn,split]

theorem projections (m : ℝ) (x : Space) :
    positive m (positive m x) = positive m x ∧ negative m (negative m x) = negative m x := by
  constructor <;> apply ext_fourier <;> apply Lp.ext
  · filter_upwards [pos_spec m x,pos_spec m (positive m x)] with k hx hp
    rw [hp,hx,(proj m k _).1]
  · filter_upwards [neg_spec m x,neg_spec m (negative m x)] with k hx hn
    rw [hn,hx,(proj m k _).2.1]

theorem sectors_orthogonal (m : ℝ) (x y : Space) :
    ⟪positive m x,negative m y⟫_ℂ = 0 := by
  rw [← Lp.inner_fourier_eq,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [pos_spec m x,neg_spec m y] with k hp hn
  rw [hp,hn,orthogonal]
  rfl

theorem norm_split (m : ℝ) (x : Space) :
    ‖x‖^2 = ‖positive m x‖^2 + ‖negative m x‖^2 := by
  simp only [sq]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (sectors_orthogonal m x x),
    complementary]

theorem conservation (m t : ℝ) (x : Space) :
    ‖positive m (propagate m t x)‖ = ‖positive m x‖ ∧
    ‖negative m (propagate m t x)‖ = ‖negative m x‖ := by
  constructor <;> apply norm_fourier_ext
  · filter_upwards [pos_spec m (propagate m t x),pos_spec m x,prop_spec m t x] with k h hp ht
    rw [h,hp,ht,(branches m t k _).1,norm_smul,phase_norm,one_mul]
  · filter_upwards [neg_spec m (propagate m t x),neg_spec m x,prop_spec m t x] with k h hn ht
    rw [h,hn,ht,(branches m t k _).2,norm_smul,phase_norm,one_mul]


theorem prop_zero (m : ℝ) (x : Space) : propagate m 0 x = x := by
  apply ext_fourier
  apply Lp.ext
  filter_upwards [prop_spec m 0 x] with k hk
  rw [hk,mode_zero]

theorem prop_add (m t s : ℝ) (x : Space) :
    propagate m t (propagate m s x) = propagate m (t+s) x := by
  apply ext_fourier
  apply Lp.ext
  filter_upwards [prop_spec m t (propagate m s x),prop_spec m s x,prop_spec m (t+s) x]
    with k h h' h''
  rw [h,h',h'',mode_add]

theorem prop_norm (m t : ℝ) (x : Space) : ‖propagate m t x‖ = ‖x‖ := by
  apply norm_fourier_ext
  filter_upwards [prop_spec m t x] with k hk
  rw [hk,mode_norm]

def unitary (m t : ℝ) : Space ≃ₗᵢ[ℂ] Space where
  toFun := propagate m t
  invFun := propagate m (-t)
  left_inv x := by simp only [prop_add,neg_add_cancel,prop_zero]
  right_inv x := by simp only [prop_add,add_neg_cancel,prop_zero]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := prop_norm m t

theorem intertwine (m t : ℝ) {x y : Space} (hxy : (x,y) ∈ (H (free m)).graph) :
    (propagate m t x,propagate m t y) ∈ (H (free m)).graph := by
  rw [domain_action (hermitian m)] at hxy ⊢
  filter_upwards [hxy,prop_spec m t x,prop_spec m t y] with k hk hx hy
  rw [hx,hy,hk]
  change mode m t k (D m k _) = D m k (mode m t k _)
  have he (v : S) : D m k v = (energy m k : ℂ) • plus m k v + -(energy m k : ℂ) • minus m k v := by
    rw [← (eigen m k v).1,← (eigen m k v).2,← map_add,split]
  rw [he,he (mode _ _ _ _),(branches m t k _).1,(branches m t k _).2]
  obtain ⟨a,b,c,d⟩ := proj m k ((𝓕 x) k)
  simp only [mode,_root_.add_apply,_root_.smul_apply,map_add,map_smul,a,b,c,d]
  module


end
end FromAxioms.DiracHamiltonian
