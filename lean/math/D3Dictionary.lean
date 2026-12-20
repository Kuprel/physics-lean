import math.D3Ground
import math.D3Bridge

/-!
# The scalar-compatible giant sector and the traceless oscillator

Each occupied one-brane Fourier component must have a saturated
scalar partner. The giant space, its inner product and the free
time action were specified before the choice of a matrix basis.
The matching of probes here uses normalized elementary transitions.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.TraceBasis HamiltonianDictionary
open InnerProductSpace

def scalarPartner {N : ℕ} (j : Slot N) :=
  ∃ i, KaluzaKlein.energy i = j.val ∧ KaluzaKlein.charge i = (j.val:ℤ)

abbrev Matched (N : ℕ) := States (scalarPartner (N := N))
def clock (N : ℕ) := evolution (scalarPartner (N := N))

variable {N : ℕ}

theorem partner_iff (j : Slot N) : scalarPartner j ↔ 2 ≤ j.val := by
  constructor
  · rintro ⟨i,d,e⟩
    obtain ⟨k,rfl⟩ := (KaluzaKlein.saturated i).mp (by rw [d,e])
    rw [KaluzaKlein.primary_energy] at d
    omega
  exact fun h => (KaluzaKlein.unique_saturated _ h).exists

def enumerate (N : ℕ) : Mode N ↪ Slot N where
  toFun j := ⟨j.val+2,by omega⟩
  inj' i j h := Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

theorem partner (j : Mode N) : scalarPartner (enumerate N j) := (partner_iff _).mpr
  (show 2 ≤ j.val + 2 by omega)

theorem image (N : ℕ) : Set.range (enumerate N) = {j | scalarPartner j} := by
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    exact partner i
  intro h
  have d := (partner_iff j).mp h
  exact ⟨⟨j.val-2,by omega⟩,Fin.ext (Nat.sub_add_cancel d)⟩

def toTower (N : ℕ) : Matched N ≃ₗᵢ[ℂ] TowerSpace N := occupationUnitary (enumerate N) (image N)

def elementary (N : ℕ) : Option (Mode N) → Matched N
  | none => vacuum _
  | some j => single _ (partner j)

theorem in_tower (i : Option (Mode N)) : toTower N (elementary N i) = oneBoson N i := by
  cases i with
  | none =>
    rw [elementary,oneBoson,toTower,empty_map]
    congr 1
    exact Subsingleton.elim _ _
  | some j => exact charge_map (enumerate N) (image N) j (partner j)

def source (N : ℕ) :=
  CompactDrive.functional (clock N) (transition (elementary N)) (elementary N none)

variable [NeZero N]

def toMatrix (N : ℕ) [NeZero N] : Matched N ≃ₗᵢ[ℂ] MatrixSpace N :=
  (toTower N).trans (fromTower N)

theorem on_elementary (i : Option (Mode N)) :
    toMatrix N (elementary N i) = oneTrace N i := by
  rw [toMatrix,LinearIsometryEquiv.trans_apply,in_tower,elementary_map]

theorem on_vacuum (N : ℕ) [NeZero N] : toMatrix N (elementary N none) = empty N :=
  on_elementary none

theorem on_time (t : ℝ) (x : Matched N) :
    toMatrix N ((clock N).U t x) = (matrixFlow N).U t (toMatrix N x) := by
  have e : toTower N ((clock N).U t x) = (towerFlow N).U t (toTower N x) :=
    occupation_time (enumerate N) (image N) t x
  rw [toMatrix,LinearIsometryEquiv.trans_apply,e,tower_time]
  rfl

theorem on_transition (a : Transition N) (x : Matched N) :
    toMatrix N (transition (elementary N) a x) = transition (oneTrace N) a (toMatrix N x) := by
  rw [transition,transition,rankOne_apply,rankOne_apply,map_smul,← on_elementary,
    ← on_elementary,LinearIsometryEquiv.inner_map_map]

theorem on_sources (J : CompactDrive.Source (Transition N)) : source N J = traceZ N J := by
  rw [source,traceZ,← on_vacuum]
  exact CompactDrive.matching _ _ _ on_time on_transition

theorem at_rest (N : ℕ) [NeZero N] :
    source N (CompactDrive.silent _) = 1 ∧ traceZ N (CompactDrive.silent _) = 1 := by
  rw [on_sources]
  exact ⟨(normalized_source N).2,(normalized_source N).2⟩

theorem dictionary (N : ℕ) [NeZero N] :
    CyclicDictionary.Duality (elementary N none) (empty N)
      (HamiltonianDictionary.action (clock N)) (HamiltonianDictionary.action (matrixFlow N))
      (fun i => transition (elementary N) i) (fun i => transition (oneTrace N) i)
      (source N) (traceZ N) :=
  ⟨toMatrix N,on_vacuum N,on_time,on_transition,on_sources⟩

end
end Theory.Giant
