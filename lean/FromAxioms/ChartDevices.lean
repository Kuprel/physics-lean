import FromAxioms.MatrixBasis
import FromAxioms.MatrixLabs

/-!
# All admissible bit coordinates give the same pair and register devices

A different calibration of the single bit acts on each tensor factor.
The two-bit table in that calibration gives exactly the old triple
after this common change of basis. Thus it gives the same set of pair
states and the same group of reversible maps.
-/

namespace FromAxioms.ChartDevices
open QuantumSystems QuantumCone QuantumOperations BitCoords PairTables QuantumReadings
open Matrix QuantumPairExample QubitFromModel ThreeDimensions TwoBits MatrixBasis
open ManyTables PairWigner PairGates PairFromModel
open scoped TensorProduct ComplexOrder
noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "C" => blochChart
local notation "L" => quantumTables 2 2
local notation "S" => Metric.closedBall (0 : E) 1
local notation "Axes" => E ≃ᵃ[ℝ] (Coord 2 → ℝ)
local notation "ix" => (finProdFinEquiv (m := 2) (n := 2))

def bit (K : Axes) : Space 2 ≃ₗ[ℝ] Space 2 :=
  SiteAxes.sites (F := quantumSystem) C model.inside K standard 0

theorem sites (K : Axes) : SiteAxes.sites (F := quantumSystem) C model.inside K standard =
    uniform (bit K) := by
  funext i
  simp only [bit,uniform,SiteAxes.sites,SiteAxes.axis,standard,or_true,if_true]

theorem on_bit (K : Axes) {x : Space 2} {a : E} (hx : blochChart.coords x = (1,a)) :
    blochChart.coords (bit K x) = (1,labels.symm (K a)) := by
  let B := bitEquiv C model.inside
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr
    ((SiteAxes.axis standard 0).trans labels.symm)
  change B (B.symm (e (SiteAxes.lift K (blochChart.coords x)))) = _
  rw [B.apply_symm_apply,hx]
  have eq : SiteAxes.lift K (1,a) = (1,K a) := by
    change ((1 : ℝ),K.linear a + (1 : ℝ) • K 0) = _
    rw [one_smul]
    exact congrArg (fun v => ((1 : ℝ),v)) (congrFun K.toAffineMap.decomp a).symm
  rw [eq]
  simp [e,SiteAxes.axis]

theorem bit_image :
    ⇑blochChart.coords '' (family 2).states = (fun a : E => ((1:ℝ),a)) '' S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hc,h1⟩ := (MatrixLabs.bit_states x).mp hx
    obtain ⟨t,_,a,ha,eq⟩ := blochChart.image.subset ⟨x,hc,rfl⟩
    rw [eq] at h1
    change t * 1 = 1 at h1
    rw [mul_one] at h1
    rw [h1,one_smul] at eq
    exact ⟨a,ha,eq.symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx,eq⟩ := blochChart.image.symm.subset
      (show ((1 : ℝ),a) ∈ {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, v = t • (1,x)} from
        ⟨1,zero_le_one,a,ha,(one_smul _ _).symm⟩)
    exact ⟨x,(MatrixLabs.bit_states _).mpr ⟨hx,by rw [eq]⟩,eq⟩

variable {K : Axes}

theorem calibration (hk : Coordinates model K) : ∃ s, BasisChange s (bit K) := by
  apply classify
  apply Set.image_injective.mpr (show Function.Injective blochChart.coords from
    (bitEquiv C model.inside).injective)
  rw [bit_image]
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨a,ha,h⟩ := bit_image.subset ⟨x,hx,rfl⟩
    have hp := hk.ball.subset ⟨a,ha,rfl⟩
    have hq : labels.symm (K a) ∈ S := by
      obtain ⟨b,hb,eq⟩ := labels_ball.symm.subset hp
      rw [← eq,labels.symm_apply_apply]
      exact hb
    exact ⟨_,hq,(on_bit K h.symm).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,e⟩ := hk.ball.symm.subset (labels_ball.subset ⟨a,ha,rfl⟩)
    obtain ⟨x,hx,ex⟩ := bit_image.symm.subset ⟨b,hb,rfl⟩
    exact ⟨_,⟨_,hx,rfl⟩,by rw [on_bit K ex,e,labels.symm_apply_apply]⟩

def pair (K : Axes) : Space 4 ≃ₗ[ℝ] Space 4 := assemble model.tables (uniform (bit K)) 1

theorem on_pair (K : Axes) (z : Space 4) :
    pairTriple C L K z = pairTriple C L axesChart (pair K z) := by
  suffices pairTriple C L K = pairTriple C L axesChart ∘ₗ (pair K).toLinearMap from
    DFunLike.congr_fun this z
  apply product_ext C L model.inside
  intro a b w hw
  let B := bitEquiv C model.inside
  let x := B.symm (1,a)
  let y := B.symm (1,b)
  have hx : blochChart.coords x = (1,a) := B.apply_symm_apply _
  have hy : blochChart.coords y = (1,b) := B.apply_symm_apply _
  have e : (L).table (pair K w) = bit K x ⊗ₜ[ℝ] bit K y := by
    let P := kronEquiv 2 2
    change P.symm (P (TensorProduct.congr (bit K) (bit K) ((L).table w))) = _
    rw [P.symm_apply_apply,hw,TensorProduct.congr_tmul]
  change _ = pairTriple C L axesChart (pair K w)
  rw [pairTriple_product _ _ _ hx hy hw,pairTriple_product _ _ _ (on_bit K hx) (on_bit K hy) e]
  simp only [axesChart,LinearEquiv.coe_toAffineEquiv,labels.apply_symm_apply]

theorem trace (z : Space 4) : total C L z = z.val.trace.re := by
  rw [total_trace]
  exact congrArg Complex.re (chart_trace ix z)

theorem normalized_pair : normalized C L = (family 4).states := by
  rw [← MatrixLabs.normalized]
  ext x
  change _ ∧ total C L x = 1 ↔ _ ∧ MatrixLabs.read 1 x = 1
  rw [trace,MatrixLabs.total]

theorem states (hk : Coordinates model K) : model.states K = qubitPairs := by
  obtain ⟨s,hb⟩ := calibration hk
  have hp : BasisChange s (pair K) := assembly hb 1
  change pairStates C L K = _
  rw [← pairStates_eq]
  change pairTriple C L K '' normalized C L = pairTriple C L axesChart '' normalized C L
  rw [normalized_pair,show ⇑(pairTriple C L K) = ⇑(pairTriple C L axesChart) ∘ ⇑(pair K) from
    funext (on_pair K),Set.image_comp,hp.states]

local notation "H" => Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

theorem pair_action (g : Module.End ℝ (Space 4)) :
    g ∈ (family 4).changes ↔ ∃ U : H, g = conjugate U := by
  constructor
  · intro hg
    obtain ⟨U,hu,h⟩ := change ix hg
    let u : H := ⟨U,Matrix.mem_unitaryGroup_iff'.mpr hu⟩
    exact ⟨u,LinearMap.ext fun z => unpack_inj
      ((h z).trans (unpack_conjugate u z).symm)⟩
  · rintro ⟨U,rfl⟩
    obtain ⟨f,hf,h⟩ := gate ix (Matrix.mem_unitaryGroup_iff'.mp U.property)
    have e : f = conjugate U :=
      LinearMap.ext fun z => unpack_inj ((h z).trans (unpack_conjugate U z).symm)
    rwa [← e]

theorem acts (K : Axes) (R : Pair 2 ≃ᵃ[ℝ] Pair 2) :
    R ∈ model.changes K ↔ ∃ g ∈ (family 4).changes, ∀ z : Space 4, total C L z = 1 →
      R (pairTriple C L K z) = pairTriple C L K (g z) := by
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨conjugate U,(pair_action _).mpr ⟨_,rfl⟩,
      fun _ h => onTriples_apply C L K model.inside action U h⟩
  · rintro ⟨g,hg,h⟩
    obtain ⟨U,rfl⟩ := (pair_action _).mp hg
    refine ⟨U,AffineEquiv.ext fun w => ?_⟩
    obtain ⟨e,eq⟩ := atOne_spec C L K model.inside w
    rw [← eq]
    exact (onTriples_apply C L K model.inside action U e).trans (h _ e).symm

theorem changes (hk : Coordinates model K) : model.changes K = pairChanges := by
  obtain ⟨s,hb⟩ := calibration hk
  have hp : BasisChange s (pair K) := assembly hb 1
  have ht (z : Space 4) : total C L (pair K z) = total C L z := by
    rw [trace,trace,hp.trace]
  ext R : 1
  rw [acts,show pairChanges = model.changes axesChart from rfl,acts]
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨g',hg',e⟩ := hp.push hg
    refine ⟨g',hg',?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := (pair K).surjective y
    rw [ht] at hy
    rw [← on_pair, h z hy,on_pair,e]
  · rintro ⟨g,hg,h⟩
    obtain ⟨g',hg',e⟩ := hp.pull hg
    refine ⟨g',hg',fun z hz => ?_⟩
    rw [on_pair K,on_pair K,e,h _ ((ht z).trans hz)]

open ChartOrientation in
theorem orientation {J : Chart} (ho : Orientation J) (he : ⇑J '' qubitPairs = qubitPairs) :
    J = standard := by
  rcases ho with e|rfl
  · exact e
  have bad := (branch_iff_chart true bell_mem.1.isHermitian bell_mem.2).mpr
      (he.subset ⟨_,(branch_iff_chart false bell_mem.1.isHermitian bell_mem.2).mp bell_mem,rfl⟩)
  exact (ChartOrientation.mirror_bell bad).elim

theorem wiring (hk : Coordinates model K) :
    OperationalRegisters.Wiring model family K := by
  intro J ho hj
  rw [states hk] at hj
  rw [orientation ho hj,changes hk]
  change OperationalRegisters.Devices model.tables (SiteAxes.sites (F := quantumSystem)
    C model.inside K standard) pairChanges standard family
  rw [sites]
  obtain ⟨_,hb⟩ := calibration hk
  exact MatrixBasis.devices hb

theorem extend (hk : Coordinates model K) :
    SwapCnot.Extends (model.states K) (linearMaps (model.changes K)) := by
  rw [states hk,changes hk]
  exact QuantumChanges.quantum_extends

theorem paths_standard : QuantumLinks.PairPaths qubitPairs pairChanges := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := PairLocal.extremePoints_qubitPairs hx
  obtain ⟨v,hv,rfl⟩ := PairLocal.extremePoints_qubitPairs hy
  obtain ⟨U,cu,u0,_,unit,uv⟩ := Universal.continuous_reversible_path u v hu hv
  let A := fun t : unitInterval => (⟨U t,unit t⟩ : H)
  have start : A 0 = 1 := Subtype.ext u0
  refine ⟨fun t => QuantumChanges.rep (A t),?_,fun t => ⟨A t,rfl⟩,?_,?_⟩
  · change QuantumChanges.rep (A 0) = 1
    rw [start,map_one]
  · rintro _ ⟨X,⟨hX,htr⟩,rfl⟩
    have h : Continuous fun t : unitInterval => U t * X * (U t)ᴴ :=
      ((cu.comp continuous_subtype_val).mul continuous_const).mul
        (cu.comp continuous_subtype_val).matrix_conjTranspose
    have c : Continuous (fun X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => blochPair X) := by
      unfold blochPair blochLeft blochRight blochCorr expect
      fun_prop
    exact (c.comp h).congr fun t => (QuantumChanges.rep_apply (A t) X hX.isHermitian htr).symm
  · have h := StateAutomorphisms.ketbra_mem hu
    change QuantumChanges.rep (A 1) (blochPair (Universal.ketbra u u)) = _
    rw [QuantumChanges.rep_apply _ _ h.1.isHermitian h.2]
    change blochPair (KadisonWigner.conjN (U 1) (Universal.ketbra u u)) = _
    rw [KadisonWigner.conjN_ketbra,uv]

theorem paths (hk : Coordinates model K) : QuantumLinks.PairPaths (model.states K) (model.changes K) := by
  rw [states hk,changes hk]
  exact paths_standard

end
end FromAxioms.ChartDevices
