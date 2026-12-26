import math.WilsonCharges

/-!
# Decay of functions of a half space

`Limit.decay` says that one step of a string between two rails costs at least the factor exp(-σR),
for all functions of one slice. The same holds for n steps, and for all functions of finitely many
links of a half space which lie between the rails (`Limit.half_decay`). `Limit.rails_slow` is the
part of the proof which is true for rails of any form: if the products of the two rails decay in
the mean, then all functions between the rails are slow.
-/

set_option autoImplicit false

namespace Theory.WilsonFrames
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {W : Submodule ℝ V}
  {Z : V →ₗ[ℝ] V}

/-- The pairing of a slow vector with its image after n steps. -/
theorem Slow.steps {c : ℝ} {x : V} (h : Frame B W Z) (s : Slow B W Z c x) (hx : x ∈ W)
    (c0 : 0 ≤ c) (n : ℕ) : B x ((Z^n) x) ≤ c^n * B x x := by
  have a := s.uniform h (I := 0) (by simpa using hx) n
  rw [add_zero,pow_zero,one_apply_eq_self] at a
  have b := schwarz (h.symm _ _) h.pos hx (h.iterate_keep hx n)
  have p := h.pos x hx
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg c0 n) p))
  calc _ ≤ _ := b
    _ ≤ B x x * (c^(2*n) * B x x) := mul_le_mul_of_nonneg_left a p
    _ = _ := by rw [pow_mul']; ring

end
end Theory.WilsonFrames

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **All functions between two rails are slow**, if the products of each rail decay in the mean.
The first rail lies in the slices 0, -1, …, and the second one in the slices T+1, T+2, …. -/
theorem _root_.Theory.WilsonVacuum.Limit.rails_slow [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) {r T : ℕ} (hr : 1 ≤ r) {A B : (Cell → G) → Matrix N N ℂ} (cA : Continuous A)
    (cB : Continuous B) (lA : Late fun z => A (fold z)) (lB : Late B)
    {Λ : C(Cell → G,Frob N →L[ℝ] Frob N)} (e : ∀ z, Λ z = sand (A z) (B z)) (a : Ahead Λ)
    (f : Faces r Λ Λ) (calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t) {K c₁ c₂ c : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack (fun z => A (fold z)) r (2*n) (fold z)),
      ofMat (stack (fun z => A (fold z)) r (2*n) z)⟫_ℝ ∂P.map axial ≤ K * c₁^(2*n))
    (h₂ : ∀ᶠ n in atTop, ∫ z, ⟪ofMat (stack B r (2*n) (fold z)),ofMat (stack B r (2*n) z)⟫_ℝ
      ∂P.map axial ≤ K * c₂^(2*n)) (hc : c₁ * c₂ = c^2) {S : Finset Cell}
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) {W : C(Cell → G,Frob N)}
    (tW : Thru R S W) : Slow (pr P (Frob N)) (Half (Frob N)) (trans Λ r) c W := by
  have k : (fun z => sand (A (fold (fold z))) (B z)) = Λ := funext fun z => by rw [fold_fold,e]
  refine h.slow_matrix a f (c := c) (S := S) (fun i j x => h.ruled hb hr a f ?_ T calm S hS) tW
  have s := h.split_sand (r := r) (c := c) hb.le (U := fun z => A (fold z)) (V := B)
    (cA.comp fold_cont) lA cB lB hK hK h₁ h₂ hc i j x
  rwa [k] at s

/-- **n steps of a string between two thin rails.** The state W is a function of finitely many
links of a half space. -/
theorem _root_.Theory.WilsonVacuum.Limit.half_decay (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {u v : Axis → ℤ} {T : ℕ} (u0 : u 0 = 0)
    (u1 : u 1 = 0) (v0 : v 0 = T+1) (v1 : v 1 = 0) {S : Finset Cell}
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 1 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1)
    {W : C(Cell → G,Frob N)} (tW : Thru R S W) (n : ℕ) :
    ∫ z, ⟪W (reflectAlong 1 z),sand (R.ρ (path 1 u n z)) (R.ρ (path 1 v n z))
      (W (shift (ahead n) z))⟫_ℝ ∂P.map axial ≤
        Real.exp (-(tension R P * (T+1 : ℕ)))^n *
          ∫ z, ⟪W (reflectAlong 1 z),W z⟫_ℝ ∂P.map axial := by
  classical
  have := h.prob
  have ap : (1 : Axis) ≠ 0 := WilsonMidplane.apart
  have cρ := R.cont
  have cl (e : Cell) : Continuous fun z : Cell → G => R.ρ (z e) := cρ.comp (continuous_apply e)
  let Λ : C(Cell → G,Frob N →L[ℝ] Frob N) :=
    ⟨fun z => sand (R.ρ (z (u,1))) (R.ρ (z (v,1))),sand_cont (cl _) (cl _)⟩
  let u' : Axis → ℤ := u + unit 0
  have u'0 : u' 0 = 1 := by simp [u',u0,unit]
  have o : opp (u,1) = (u',1) := by
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases k : b = 0
    · subst k; simp [opp,u'0,u0]
    simp [opp,k,u',unit]
  have ahead : Ahead Λ := ⟨{(u,1),(v,1)},by simp [u1,v1],fun x y k => by
    change sand _ _ = sand _ _
    rw [k (u,1) (by simp),k (v,1) (by simp)]⟩
  have turned (w : Axis → ℤ) (w1 : w 1 = 0) (z : Cell → G) :
      R.ρ (reflectAlong 1 (shift (WilsonRail.ahead 1) z) (w,1)) = (R.ρ (z (w,1)))ᴴ := by
    rw [mirror_apply,ite_eq_left rfl,R.unitary]
    refine congrArg (fun e => (R.ρ (z e))ᴴ) (Prod.ext (funext fun b => ?_) rfl)
    by_cases k : b = 1
    · subst k; simp [facing,unit,w1]
    simp [facing,k,unit]
  have faces : Faces 1 Λ Λ := fun z X Y => by
    change ⟪sand (R.ρ (reflectAlong 1 _ (u,1))) (R.ρ (reflectAlong 1 _ (v,1))) X,Y⟫_ℝ =
      ⟪X,sand (R.ρ (z (u,1))) (R.ρ (z (v,1))) Y⟫_ℝ
    rw [turned u u1,turned v v1,sand_adjoint,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t := fun t t1 t2 z i g hi _ => by
    have a : (u,(1:Axis)) ≠ i := fun k => by
      have : u 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    have b : (v,(1:Axis)) ≠ i := fun k => by
      have : v 0 = i.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    change sand (R.ρ (Function.update z i g (u,1))) (R.ρ (Function.update z i g (v,1))) = _
    rw [Function.update_of_ne a,Function.update_of_ne b]
    rfl
  let σ := tension R P
  let c := Real.exp (-(σ * (T+1 : ℕ)))
  have late {w : Axis → ℤ} (hw : 1 ≤ w 0) : Late fun z : Cell → G => R.ρ (z (w,1)) :=
    ⟨{(w,1)},by simp [ap,hw],fun x y k => congrArg R.ρ (k (w,1) (by simp))⟩
  have n0 : 0 ≤ (Fintype.card N : ℝ) := Nat.cast_nonneg _
  have rail {w : Axis → ℤ} {t : ℕ} (hw : w 0 = t+1) (n : ℕ) :
      ∫ z, ⟪ofMat (stack (fun z => R.ρ (z (w,1))) 1 (2*n) (fold z)),
        ofMat (stack (fun z => R.ρ (z (w,1))) 1 (2*n) z)⟫_ℝ ∂P.map axial ≤
          Fintype.card N * Real.exp (-(σ * (2*t+1 : ℕ)))^(2*n) := by
    simp only [stack_path]
    rw [h.rail_mean hw]
    exact mul_le_mul_of_nonneg_left (h.mean_exp hb small (by omega) _) n0
  have folded : (fun z : Cell → G => R.ρ (fold z (u,1))) = fun z => R.ρ (z (u',1)) :=
    funext fun z => congrArg (fun e => R.ρ (z e)) o
  have slow := h.rails_slow hb le_rfl (T := T) (c := c) (cl (u,1)) (cl (v,1))
    (folded ▸ late u'0.ge) (late (by omega)) (Λ := Λ) (fun z => rfl) ahead faces calm n0
    (Eventually.of_forall fun n => by
      rw [folded]
      exact rail (t := 0) (by simpa using u'0) n) (Eventually.of_forall (rail v0))
    (by
      rw [← Real.exp_add,sq,← Real.exp_add]
      congr 1
      push_cast
      ring) (S := S) (fun i hi => ⟨(hS i hi).1,(hS i hi).2.2⟩) tW
  have F := h.frame ahead faces
  have k := slow.steps F ⟨S,fun i hi => (hS i hi).2.1,tW.sees⟩ (Real.exp_pos _).le n
  rw [pr_apply,pr_apply] at k
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_)) k
  have e := climb_sand (fun z => R.ρ (z (u,1))) (fun z => R.ρ (z (v,1))) 1 n z
  rw [stack_path,stack_path] at e
  dsimp only
  rw [trans_pow,mul_one,← e]
  rfl

end

end
end Theory.WilsonRail
