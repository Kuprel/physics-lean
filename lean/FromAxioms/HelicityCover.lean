import FromAxioms.FiniteHelicity

/-!
# Half-integer helicity on the double cover of the proper light-ray little group

Adjoin a square root of the rotation phase. A turn through 2π goes to
the other lift of the identity. A turn through 4π closes. Classify the
finite-dimensional irreducible isometric actions continuous on turns by
reducing to the ordinary little group with twice the angle.

`SpinLittle.lightEquiv` identifies this group with the stabilizer on the
spacetime double cover. `SpinWave.lightParticle` extends the helicity
characters to wavefunctions on the full positive light cone.
-/

namespace FromAxioms.HelicityCover

open Helicity FiniteHelicity Complex
noncomputable section

/-- Pairs (g,z) satisfying z² = phase(g), with componentwise multiplication. -/
def cover : Subgroup (littleGroup × ℂˣ) where
  carrier := {p | p.2 ^ 2 = phaseHom p.1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.2 ^ 2 = phaseHom a.1 at ha
    change b.2 ^ 2 = phaseHom b.1 at hb
    change (a.2 * b.2) ^ 2 = phaseHom (a.1 * b.1)
    rw [mul_pow, ha, hb, map_mul]
  inv_mem' := by
    intro a ha
    change a.2 ^ 2 = phaseHom a.1 at ha
    change a.2⁻¹ ^ 2 = phaseHom a.1⁻¹
    rw [inv_pow, ha, map_inv]

def project : cover →* littleGroup := (MonoidHom.fst _ _).comp cover.subtype

def root : cover →* ℂˣ := (MonoidHom.snd _ _).comp cover.subtype

theorem square (g : cover) : root g ^ 2 = phaseHom (project g) := g.2

theorem ext {g k : cover} (base : project g = project k) (z : root g = root k) : g = k :=
  Subtype.ext (Prod.ext base z)

theorem phase_move (a b t : ℝ) :
    (phaseHom (move a b t) : ℂ) = Complex.exp (t * I) :=
  phase_planeMotion a b t

def translation (a b : ℝ) : cover :=
  ⟨(shift a b,1), by
    change (1 : ℂˣ) ^ 2 = phaseHom (move a b 0)
    apply Units.ext
    rw [phase_move]
    simp⟩

/-- The lift through the identity uses half the rotation angle. -/
def turn (t : ℝ) : cover :=
  ⟨(rotation t,Units.mk0 (Complex.exp ((t/2 : ℝ)*I)) (Complex.exp_ne_zero _)), by
    change (Units.mk0 _ (Complex.exp_ne_zero _)) ^ 2 = phaseHom (move 0 0 t)
    apply Units.ext
    rw [phase_move, sq, Units.val_mul, Units.val_mk0, ← Complex.exp_add]
    push_cast
    ring_nf⟩

theorem root_turn (t : ℝ) : (root (turn t) : ℂ) = Complex.exp ((t/2 : ℝ)*I) := rfl

theorem turn_zero : turn 0 = 1 := by
  apply ext rotation_zero
  apply Units.ext
  rw [root_turn,map_one]
  simp

theorem turn_two_pi : project (turn (2 * Real.pi)) = 1 ∧ root (turn (2 * Real.pi)) = -1 := by
  refine ⟨rotation_two_pi,Units.ext ?_⟩
  rw [root_turn, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Complex.exp_pi_mul_I]
  rfl

theorem turn_add (s t : ℝ) : turn s * turn t = turn (s+t) := by
  apply ext (rotation_add s t)
  apply Units.ext
  rw [map_mul, Units.val_mul, root_turn, root_turn, root_turn, ← Complex.exp_add]
  push_cast
  ring_nf

theorem turn_four_pi : turn (4 * Real.pi) = 1 := by
  rw [show (4:ℝ)*Real.pi = 2*Real.pi + 2*Real.pi by ring, ← turn_add]
  apply ext
  · rw [map_mul, turn_two_pi.1, map_one, one_mul]
  · rw [map_mul, turn_two_pi.2, map_one, neg_mul_neg, one_mul]

theorem project_flip (h : cover) : project (h * turn (2*Real.pi)) = project h :=
  (map_mul project h _).trans ((congrArg (project h * ·) turn_two_pi.1).trans (mul_one _))

theorem same_project (h k : cover) :
    project k = project h ↔ k = h ∨ k = h * turn (2*Real.pi) := by
  constructor
  · intro e
    have sq : (root k : ℂ)^2 = (root h : ℂ)^2 := by
      have u : root k ^ 2 = root h ^ 2 := by rw [square, square, e]
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos | neg
    · exact Or.inl (ext e (Units.ext pos))
    · right
      apply ext
      · exact e.trans (project_flip h).symm
      · rw [map_mul, turn_two_pi.2, mul_neg_one]
        exact Units.ext neg
  · rintro (rfl|rfl)
    · rfl
    · exact project_flip h

/-- Each ordinary frame has exactly two preimages, related by a full turn. -/
theorem two_lifts (g : littleGroup) :
    ∃ h : cover, project h = g ∧ h * turn (2*Real.pi) ≠ h ∧
      ∀ k, project k = g ↔ k = h ∨ k = h * turn (2*Real.pi) := by
  obtain ⟨a,b,t,rfl⟩ := exists_move g
  let h := translation a b * turn t
  have ph : project h = move a b t := shift_mul_rotation a b t
  refine ⟨h,ph,?_,fun k => by rw [← ph]; exact same_project h k⟩
  · intro eq
    have ne := mul_left_cancel (eq.trans (mul_one h).symm)
    have z := congrArg root ne
    rw [turn_two_pi.2,map_one] at z
    have z' : (-1 : ℂ) = 1 := congrArg Units.val z
    norm_num at z'

/-- The representation of helicity n/2. -/
def spin (n : ℤ) : cover →* ℂˣ := (zpowGroupHom (-n)).comp root

theorem spin_turn (n : ℤ) (t : ℝ) :
    (spin n (turn t) : ℂ) = Complex.exp (-((n:ℂ)/2*t)*I) := by
  rw [spin, MonoidHom.comp_apply, zpowGroupHom_apply, Units.val_zpow_eq_zpow_val,
    root_turn, ← Complex.exp_int_mul]
  push_cast
  ring_nf

theorem spin_half_sign : spin 1 (turn (2*Real.pi)) = -1 := by
  rw [spin, MonoidHom.comp_apply, zpowGroupHom_apply, turn_two_pi.2]
  simp

theorem norm_root (g : cover) : ‖(root g : ℂ)‖ = 1 := by
  have h : ‖(phaseHom (project g) : ℂ)‖ = 1 := by
    obtain ⟨a,b,t,e⟩ := exists_move (project g)
    rw [e,phase_move,Complex.norm_exp_ofReal_mul_I]
  rw [← square, Units.val_pow_eq_pow_val,norm_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)

theorem norm_spin (n : ℤ) (g : cover) : ‖(spin n g : ℂ)‖ = 1 := by
  rw [spin, MonoidHom.comp_apply, zpowGroupHom_apply, Units.val_zpow_eq_zpow_val,
    norm_zpow, norm_root, one_zpow]

/-- With the half-angle phase fixed to one, only the shifts remain. -/
theorem kernel {g : cover} (h : root g = 1) : ∃ a b, g = translation a b := by
  have p := (square g).symm
  obtain ⟨a,b,t,e⟩ := exists_move (project g)
  rw [h, one_pow,e] at p
  have z : Complex.exp (t * I) = 1 :=
    (phase_move a b t).symm.trans (congrArg Units.val p)
  have c := congrArg Complex.re z
  have s := congrArg Complex.im z
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at c
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at s
  refine ⟨a,b,ext (e.trans ?_) h⟩
  change move a b t = move a b 0
  apply mat_injective
  rw [mat_move,mat_move,Wigner.planeMotion,Wigner.planeMotion]
  simp only [Wigner.rotZ,c,s,Real.cos_zero,Real.sin_zero]

theorem root_double (t : ℝ) : root (turn (2*t)) = phaseHom (rotation t) := by
  apply Units.ext
  rw [root_turn, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (phase_move 0 0 t).symm

theorem phase_range (g : cover) : ∃ k, phaseHom k = root g := by
  refine ⟨rotation (Complex.arg (root g)),Units.ext ?_⟩
  rw [Helicity.rotation,phase_move]
  simpa only [norm_root,Complex.ofReal_one,one_mul] using
    Complex.norm_mul_exp_arg_mul_I (root g)

theorem root_range (k : littleGroup) : ∃ g, root g = phaseHom k := by
  obtain ⟨a,b,t,rfl⟩ := exists_move k
  refine ⟨turn (2*t),?_⟩
  rw [root_double, Helicity.rotation]
  apply Units.ext
  rw [phase_move, phase_move]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem shifts_trivial (U : cover →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => U (turn t) v) 0)
    (a b : ℝ) : U (translation a b) = 1 := by
  apply trivial_by_small_turns U turn turn_zero unit cont
  intro t ht
  obtain ⟨x,y,e⟩ := shifted_center a b ht
  refine ⟨translation x y, ext e ?_⟩
  change root (turn t) * 1 = 1 * (1 * root (turn t))
  simp

/-- The action factors through the half-angle phase. -/
theorem depends_on_root (U : cover →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => U (turn t) v) 0)
    {g k : cover} (e : root g = root k) : U g = U k := by
  have h : root (g * k⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨a,b,eq⟩ := kernel h
  rw [show g = translation a b * k from (mul_inv_eq_iff_eq_mul.mp eq), map_mul,
    shifts_trivial U unit cont, one_mul]

set_option maxHeartbeats 600000 in
/-- On the double cover every finite irreducible polarization space has
one state, and one integer n gives its action on every group element.
Its helicity is n/2 by the formula for a lifted turn. -/
theorem classification [Nontrivial W] (U : cover →* Module.End ℂ W)
    (unit : ∀ g v, ‖U g v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => U (turn t) v) 0)
    (irr : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, U g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ W = 1 ∧ ∃ n : ℤ, ∀ g v, U g v = (spin n g : ℂ) • v := by
  choose L hL using root_range
  have eq {g k : cover} (e : root g = root k) := depends_on_root U unit cont e
  let V : littleGroup →* Module.End ℂ W := {
    toFun := fun k => U (L k)
    map_one' := by
      apply Eq.trans _ (map_one U)
      exact eq (by rw [hL,map_one,map_one])
    map_mul' := by
      intro g k
      rw [← map_mul]
      exact eq (by rw [hL,map_mul,map_mul,hL,hL]) }
  have lifted (t : ℝ) : V (rotation t) = U (turn (2*t)) :=
    eq ((hL _).trans (root_double t).symm)
  have rot (v : W) : ContinuousAt (fun t => V (rotation t) v) 0 := by
    simp_rw [lifted]
    have h : ContinuousAt (fun t => U (turn t) v) (2 * 0) := by simpa using cont v
    exact h.comp (f := fun t => 2*t) (continuousAt_id.const_mul 2)
  have same (g : cover) : ∃ k, V k = U g ∧ phaseHom k = root g := by
    obtain ⟨k,hk⟩ := phase_range g
    exact ⟨k,eq ((hL k).trans hk),hk⟩
  have simple : ∀ S : Submodule ℂ W, (∀ g, ∀ x ∈ S, V g x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S h
    apply irr S
    intro g x hx
    obtain ⟨k,hk,_⟩ := same g
    rw [← hk]
    exact h k x hx
  obtain ⟨dim,n,hn⟩ := proper_classification V (fun k => unit (L k)) rot simple
  refine ⟨dim,n,fun g v => ?_⟩
  obtain ⟨k,e,hk⟩ := same g
  rw [← e, hn, helicity, spin, MonoidHom.comp_apply, MonoidHom.comp_apply, hk]

end
end FromAxioms.HelicityCover
