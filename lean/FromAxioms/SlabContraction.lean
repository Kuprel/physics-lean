import FromAxioms.FieldProducts

/-!
# Bounded insertions between two time slices

The Euclidean multiplication bound alone controls the ordinary second
moment. Alternating an insertion with its time reverse makes the
reflected squared norms convex and bounded above. They therefore
decrease. This gives the norm estimate in the physical quotient.
-/
namespace FromAxioms.SlabContraction
open QuarticLattice BulkState BulkSymmetry PositiveTime ForwardShift Filter
open QuarticReflection TorusReflection
open SmearFourth (Weak)
open MirrorState (TestR)
noncomputable section
variable {t : ℝ} (ht : Weak t) {x y : algebra ht} {v : Clock}

def Local (x : algebra ht) : Prop :=
  ∀ u : Clock, Size 0 u → Reads ht (T ht u x)

theorem now (p : Local ht x) : Reads ht x := by
  have a := p 0 ⟨0,Eventually.of_forall fun _ => by simp⟩
  rwa [ForwardShift.zero] at a

theorem later (p : Local ht x) (h : Size 0 v) : Local ht (T ht v x) := by
  intro w hw
  rw [← ForwardShift.plus]
  exact p _ (by simpa only [zero_add] using hw.plus h)

theorem one : Local ht 1 :=
  fun _ _ => Eventually.of_forall fun _ => ⟨fun _ => 1,measurable_const,fun _ => rfl⟩

theorem mul (p : Local ht x) (q : Local ht y) : Local ht (x*y) := by
  intro w h
  filter_upwards [p w h,q w h] with n a b
  obtain ⟨F,r,u⟩ := a
  obtain ⟨G,s,z⟩ := b
  exact ⟨fun j => F j*G j,r.mul s,fun i => congrArg₂ (·*·) (u i) (z i)⟩

theorem sub (p : Local ht x) (q : Local ht y) : Local ht (x-y) := by
  intro w h
  filter_upwards [p w h,q w h] with n a b
  obtain ⟨F,r,u⟩ := a
  obtain ⟨G,s,z⟩ := b
  exact ⟨fun j => F j-G j,r.sub s,fun i => congrArg₂ (·-·) (u i) (z i)⟩

theorem scale (p : Local ht x) (c : ℝ) : Local ht (c • x) := by
  intro w h
  filter_upwards [p w h] with n a
  obtain ⟨F,r,u⟩ := a
  exact ⟨fun j => c*F j,measurable_const.mul r,fun i => congrArg (c*·) (u i)⟩

theorem words (p : Future ht x) : Local ht x :=
  fun _ h => reads ht (future ht h p)

theorem positive (p : Local ht x) : 0 ≤ pairing ht x x := by
  have q (n : ℕ) : ∃ F : TestR n, Measurable F ∧
      ((∃ G : TestR n, Measurable G ∧ ∀ a, x.val n a = G (wall a,plus a)) →
        ∀ a, x.val n a = F (wall a,plus a)) := by
    by_cases a : ∃ G : TestR n, Measurable G ∧ ∀ z, x.val n z = G (wall z,plus z)
    · obtain ⟨G,k,e⟩ := a
      exact ⟨G,k,fun _ => e⟩
    exact ⟨fun _ => 0,measurable_const,fun u => (a u).elim⟩
  choose F a e using q
  apply BulkState.reflection ht _ F a
  filter_upwards [now ht p] with n hn
  funext z
  change x.val n z * x.val n (mirror.turn z) = _
  have b : wall (mirror.turn z) = wall z := by
    ext1 i
    change z (flip n i.val) = _
    rw [i.property]; rfl
  rw [e n hn,e n hn,b]
  rfl

theorem convex (p : Local ht x) (q : Local ht y) :
    2*pairing ht x y ≤ pairing ht x x + pairing ht y y := by
  have a := positive ht (sub ht p q)
  unfold pairing at a
  rw [map_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub] at a
  have b := PositiveTime.symm ht x y
  unfold pairing at b ⊢
  linarith only [a,b]

structure Step (B : algebra ht → algebra ht) : Prop where
  localize : ∀ x, Local ht x → Local ht (B x)
  energy : ∀ x, state ht ((B x)^2) ≤ state ht (x^2)

def Partners (B C : algebra ht → algebra ht) : Prop :=
  ∀ x y, pairing ht (B x) y = pairing ht x (C y)

theorem flip {B C : algebra ht → algebra ht} (a : Partners ht B C) : Partners ht C B := by
  intro x y
  rw [PositiveTime.symm,← a y x,PositiveTime.symm ht x]

theorem contract {B C : algebra ht → algebra ht} (p : Step ht B) (q : Step ht C)
    (a : Partners ht B C) (u : Local ht x) :
    pairing ht (B x) (B x) ≤ pairing ht x x := by
  let d := pairing ht (B x) (B x) - pairing ht x x
  let J := state ht (x^2)
  have grow (n : ℕ) (F G : algebra ht → algebra ht) (f : Step ht F) (g : Step ht G)
      (k : Partners ht F G) (y : algebra ht) (h : Local ht y)
      (l : state ht (y^2) ≤ J) (r : d ≤ pairing ht (F y) (F y) - pairing ht y y) :
      pairing ht y y + n*d ≤ J := by
    induction n generalizing F G y with
    | zero => simpa using (BulkPackets.reflected_le y).trans l
    | succ n ih =>
      have z := f.localize _ h
      have b := convex ht h (g.localize _ z)
      rw [← k] at b
      have w := ih G F g f (flip ht k) (F y) z ((f.energy y).trans l) (by linarith only [b,r])
      push_cast
      linarith only [w,r]
  by_contra! b
  have pos : 0 < d := sub_pos.mpr b
  obtain ⟨n,hn⟩ := exists_nat_gt ((J-pairing ht x x)/d)
  linarith only [(div_lt_iff₀ pos).mp hn,grow n B C p q a x u le_rfl le_rfl]

def insert (f : algebra ht) (v : Clock) (x : algebra ht) := f * T ht v x

def UnitBound (f : algebra ht) := ∀ n z, |f.val n z| ≤ 1

theorem step {f : algebra ht} (p : Local ht f) (h : Size 0 v) (b : UnitBound ht f) :
    Step ht (insert ht f v) := by
  refine ⟨fun _ u => mul ht p (later ht u h),fun x => ?_⟩
  rw [← Motion.state_eq ht (tick v) (x^2),Motion.pow]
  apply BulkDistribution.mono
  intro n z
  change (f.val n z * (T ht v x).val n z)^2 ≤ (T ht v x).val n z ^ 2
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (b n z)

theorem partners {f g : algebra ht}
    (a : BulkTransport.Agree ht (T ht v (Motion.act ht mirror g)) f) :
    Partners ht (insert ht f v) (insert ht g v) := by
  intro x y
  unfold insert pairing
  conv_rhs =>
    rw [Motion.mul,← Motion.state_eq ht (tick v),Motion.mul,Motion.mul]
  change state ht (f*T ht v x * _) = state ht (T ht v x *
    (T ht v (Motion.act ht mirror g) * T ht v (Motion.act ht mirror (T ht v y))))
  rw [ForwardShift.reflect,mul_left_comm (T ht v x),a,mul_assoc]

theorem bound {f g : algebra ht} (p : Local ht f) (q : Local ht g)
    (b : UnitBound ht f) (c : UnitBound ht g) (h : Size 0 v)
    (a : BulkTransport.Agree ht (T ht v (Motion.act ht mirror g)) f) (u : Local ht x) :
    pairing ht (insert ht f v x) (insert ht f v x) ≤ pairing ht x x :=
  contract ht (step ht p h b) (step ht q h c) (partners ht a) u

def domain : Submodule ℝ (algebra ht) where
  carrier := {x | Local ht x}
  zero_mem' := words ht .zero
  add_mem' {x y} p q := by
    change Local ht (x+y)
    simpa only [neg_one_smul,sub_neg_eq_add] using sub ht p (scale ht q (-1))
  smul_mem' c _ p := scale ht p c

structure Map where
  op : algebra ht →ₗ[ℝ] algebra ht
  safe : ∀ x, Local ht x → Local ht (op x)
  bounded : ∀ x, Local ht x → pairing ht (op x) (op x) ≤ pairing ht x x

def skip : Map ht := ⟨LinearMap.id,fun _ h => h,fun _ _ => le_rfl⟩

def between {f g : algebra ht} (p : Local ht f) (q : Local ht g)
    (b : UnitBound ht f) (c : UnitBound ht g) (h : Size 0 v)
    (a : BulkTransport.Agree ht (T ht v (Motion.act ht mirror g)) f) : Map ht where
  op := { toFun := insert ht f v
          map_add' := by intros; rw [insert,map_add,mul_add]; rfl
          map_smul' := by intros; rw [insert,map_smul,mul_smul_comm]; rfl }
  safe := (step ht p h b).localize
  bounded x u := bound ht (x := x) p q b c h a u

end
end FromAxioms.SlabContraction
