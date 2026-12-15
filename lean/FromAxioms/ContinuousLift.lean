import FromAxioms.TimeReadout

/-!
# A continuous choice of phase for a one-parameter group

A local section of the unitary representatives starts at the identity.
Translate the section along the whole time axis by integer powers of
its endpoint. Adjacent copies agree at the endpoints. Then apply the
phase lift to get the group law and a single Hermitian generator.
-/

namespace FromAxioms.ContinuousLift
open TimeReadout Evolution ModelOperations StateAutomorphisms StateEffects
open Matrix KadisonWigner UnitaryActions
noncomputable section

variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ
local notation "G" => Matrix.unitaryGroup (Fin N) ℂ

def repeatPath (B : G) (W : ℝ → M) (x : ℝ) : M :=
  (B ^ ⌊x⌋).val * W (Int.fract x)

theorem repeat_cont (B : G) (W : ℝ → M) (hw : Continuous W) (w0 : W 0 = 1)
    (w1 : W 1 = B.val) : Continuous (repeatPath B W) := by
  have step (n : ℤ) : ContinuousOn (repeatPath B W) (Set.Icc (n : ℝ) (n+1)) := by
    have c : Continuous fun x : ℝ => (B ^ n).val * W (x - n) :=
      continuous_const.mul (hw.comp (continuous_id.sub continuous_const))
    apply c.continuousOn.congr
    intro x hx
    rcases hx.2.eq_or_lt with e|h
    · subst x
      rw [repeatPath,show (n : ℝ) + 1 = ↑(n+1 : ℤ) by push_cast; rfl,
        Int.floor_intCast,Int.fract_intCast,w0,mul_one,_root_.zpow_add,zpow_one]
      push_cast
      rw [add_sub_cancel_left,w1]
    · have he := Int.floor_eq_iff.mpr ⟨hx.1,h⟩
      simp only [repeatPath,Int.fract,he]
  rw [continuous_iff_continuousAt]
  intro x
  let n := ⌊x⌋
  have a := (step (n-1)).union_of_isClosed (step n) isClosed_Icc isClosed_Icc
  rw [Int.cast_sub,Int.cast_one,sub_add_cancel,Set.Icc_union_Icc_eq_Icc
    (by linarith) (by linarith)] at a
  exact a.continuousAt (Icc_mem_nhds ((sub_lt_self _ zero_lt_one).trans_le (Int.floor_le x))
    (Int.lt_floor_add_one x))

def Law (U : ℝ → M) : Prop :=
  (∀ X, conjN (U 0) X = X) ∧
  ∀ s t X, conjN (U (s+t)) X = conjN (U s) (conjN (U t) X)

theorem steps {U : ℝ → M} (law : Law U) (B : G) (d : ℝ)
    (b : ∀ X, conjN B.val X = conjN (U d) X) (n : ℤ) (X : M) :
    conjN (B ^ n).val X = conjN (U (n*d)) X := by
  induction n using Int.induction_on generalizing X with
  | zero =>
    rw [zpow_zero,Int.cast_zero,zero_mul,law.1]
    exact conjN_one _
  | succ i ih =>
    rw [_root_.zpow_add,zpow_one,Int.cast_add,Int.cast_one,add_mul,one_mul,law.2]
    exact (conjN_mul _ _ X).trans ((ih _).trans (congrArg _ (b X)))
  | pred i ih =>
    let Y := conjN (B ^ (-(i:ℤ) - 1)).val X
    have e : conjN (U d) Y = conjN (U ((-(i:ℤ) : ℤ) * d)) X := by
      rw [← b,← ih]
      unfold Y
      rw [← conjN_mul]
      have a : B * B ^ (-(i:ℤ) - 1) = B ^ (-(i:ℤ)) := by
        simpa only [zpow_one,show (1 : ℤ) + (-↑i - 1) = -↑i by omega] using
          (_root_.zpow_add B 1 (-(i:ℤ)-1)).symm
      have c := congrArg Subtype.val a
      change B.val * (B ^ (-(i:ℤ) - 1)).val = (B ^ (-(i:ℤ))).val at c
      rw [c]
    have cancel : conjN (U (-d)) (conjN (U d) Y) = Y := by
      rw [← law.2,neg_add_cancel,law.1]
    rw [e,← law.2] at cancel
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_neg_add _ d]
    exact cancel.symm

theorem lift {U : ℝ → M} (a : Fin N) (hu : ∀ t, (U t)ᴴ * U t = 1)
    (p : Readings U) (law : Law U) :
    ∃ W : ℝ → M, Continuous W ∧ (∀ t, (W t)ᴴ * W t = 1) ∧
      (∀ t X, conjN (W t) X = conjN (U t) X) ∧
      ∀ s t, EqUpToPhase (W (s+t)) (W s * W t) := by
  obtain ⟨d,hd,V,hv,v0,v⟩ := local_lift a hu p (fun X _ => law.1 X)
  have good (x) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      (V (x*d))ᴴ * V (x*d) = 1 ∧ conjN (V (x*d)) = conjN (U (x*d)) := by
    obtain ⟨z,hz,e⟩ := v (x*d) ⟨mul_nonneg hx.1 hd.le,mul_le_of_le_one_left hd.le hx.2⟩
    rw [e]
    exact ⟨unitary_smul (hu _) hz,phase_eq hz _⟩
  have endpt := good 1 ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at endpt
  let B : G := ⟨V d, Matrix.mem_unitaryGroup_iff'.mpr endpt.1⟩
  let W := fun t : ℝ => repeatPath B (fun x => V (x*d)) (t/d)
  have cont : Continuous W :=
    (repeat_cont B _ (hv.comp (continuous_id.mul continuous_const))
      (by simp [v0]) (by simp [B])).comp (continuous_id.div_const _)
  have ok (t : ℝ) := good (Int.fract (t/d)) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have unit (t : ℝ) : (W t)ᴴ * W t = 1 :=
    unitary_mul (Unitary.star_mul_self_of_mem (B ^ ⌊t/d⌋).property) (ok t).1
  have same (t : ℝ) (X : M) : conjN (W t) X = conjN (U t) X := by
    change conjN ((B ^ ⌊t/d⌋).val * V (Int.fract (t/d)*d)) X = _
    rw [conjN_mul,(ok t).2,steps law B d (fun Y => DFunLike.congr_fun endpt.2 Y),
      ← law.2,← add_mul,add_comm,Int.fract_add_floor,div_mul_cancel₀ _ hd.ne']
  refine ⟨W,cont,unit,same,fun s t => phase a (unitary_mul (unit s) (unit t)) ?_⟩
  intro X _
  rw [conjN_mul,same,same,same,law.2]

/-- Continuity is imposed only on the probabilities of actual tests on
actual preparations. The resulting group implements the given changes
in the original identification, with the same H at every time. -/
theorem hamiltonian {V : Type*} [AddCommGroup V] [Module ℝ V]
    {O : Operations V} {C : V →ₗ[ℝ] M} (hc : Identifies O C) (hN : 1 ≤ N)
    (g : ℝ → Module.End ℝ V) (hg : ∀ t, g t ∈ O.changes)
    (at_zero : ∀ x ∈ O.states, g 0 x = x)
    (group : ∀ s t, ∀ x ∈ O.states, g (s+t) x = g s (g t x))
    (prob : ∀ x ∈ O.states, ∀ e ∈ O.effects, Continuous fun t => e (g t x)) :
    ∃ (W : ℝ → M) (H : M), H.IsHermitian ∧ Continuous W ∧
      (∀ t, (W t)ᴴ * W t = 1) ∧ (∀ s t, W (s+t) = W s * W t) ∧
      (∀ t, ∀ x ∈ O.states, C (g t x) = conjN (W t) (C x)) ∧
      ∀ t i j, HasDerivAt (fun s => W s i j) ((-(Complex.I • H) * W t) i j) t := by
  choose U hu applyU using fun t => hc.change _ (hg t)
  have reads : Readings U := by
    intro A ha E he
    obtain ⟨x,hx,rfl⟩ := hc.states.surjOn ha
    obtain ⟨e,he,eq⟩ := hc.test E he
    apply (prob _ hx _ he).congr
    intro t
    rw [eq _ (moves _ (hg t) hx),applyU _ _ hx]
  have law : Law U := by
    constructor
    · intro X
      have e : ∀ Y ∈ densities (Fin N), conjN (U 0) Y = conjN 1 Y := by
        intro Y hy
        obtain ⟨x,hx,rfl⟩ := hc.states.surjOn hy
        rw [← applyU _ _ hx,at_zero _ hx,conjN_one]
      exact (determine e X).trans (conjN_one X)
    · intro s t X
      rw [← conjN_mul]
      apply determine
      intro Y hy
      obtain ⟨x,hx,rfl⟩ := hc.states.surjOn hy
      rw [conjN_mul,← applyU _ _ hx,group s t _ hx,applyU _ _ (moves _ (hg t) hx),
        applyU _ _ hx]
  obtain ⟨A,ca,ua,same,proj⟩ := lift ⟨0,hN⟩ hu reads law
  obtain ⟨z,cz,hz,mul⟩ := bargmann_lift A ua (fun i j => ca.matrix_elem i j) proj
  let W := fun t => z t • A t
  have cw : Continuous W := cz.smul ca
  have uw (t : ℝ) : (W t)ᴴ * W t = 1 := unitary_smul (ua t) (hz t)
  obtain ⟨H,hH,der⟩ := Continuity.schrodinger_for_matrices W mul uw (fun i j => cw.matrix_elem i j)
  refine ⟨W,H,hH,cw,uw,mul,?_,der⟩
  intro t x hx
  unfold W
  rw [applyU _ _ hx,phase_eq (hz t),same]

end
end FromAxioms.ContinuousLift
