import math.EventLandmarks

/-!
# A criterion for wave geometry using only pair readings

The input type has no topology, dimension, chart or time function. Search
for a finite tuple of events. Its explicit polynomials must distinguish
all events, cover the inferred coordinate range and reproduce all readings.
The height recovered by the tuple must be a smooth profile.
-/

namespace Theory.EventGeometry.Wave
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} {D : Table E} {n m : ℕ} {h : Point n → ℝ}

def Matches (D : Table E) (h : Point n → ℝ) : Prop :=
  ∃ e : E ≃ Point n, ∀ z w, D z w = interval h (e z) (e w)

namespace Marks
variable (M : Marks E n) (D : Table E)

def grid (b : Function.Bijective (M.locate D)) := Equiv.ofBijective (M.locate D) b

def field (b : Function.Bijective (M.locate D)) := M.height D ∘ (M.grid D b).symm

@[simp] theorem field_locate (b : Function.Bijective (M.locate D)) (p : E) :
    M.field D b (M.locate D p) = M.height D p := by
  change M.height D ((M.grid D b).symm (M.grid D b p)) = _
  rw [Equiv.symm_apply_apply]

/-- Pointwise consistency for a specified profile. -/
def Fits (h : Point n → ℝ) : Prop :=
  Function.Bijective (M.locate D) ∧
  (∀ z, M.height D z = h (M.locate D z)) ∧
  ∀ z w, D z w = interval h (M.locate D z) (M.locate D w)

/-- Test when no profile is specified. -/
structure Passes : Prop where
  full : Function.Bijective (M.locate D)
  profile : Profile (M.field D full)
  reproduces : ∀ z w, D z w =
    form ((M.height D z + M.height D w)/2) (M.locate D z - M.locate D w)

variable {M D}

theorem Passes.fits (a : M.Passes D) : M.Fits D (M.field D a.full) :=
  ⟨a.full,fun z => (M.field_locate D _ z).symm,fun z w => by
    rw [interval,field_locate,field_locate,a.reproduces z w]⟩

theorem Fits.field_eq (a : M.Fits D h) : M.field D a.1 = h := by
  funext y
  obtain ⟨z,rfl⟩ := a.1.surjective y
  rw [field_locate,a.2.1]

theorem Fits.passes (a : M.Fits D h) (hh : Profile h) : M.Passes D :=
  ⟨a.1,by rw [a.field_eq]; exact hh,fun z w => by rw [a.2.2,interval,← a.2.1,← a.2.1]⟩

theorem Fits.matches (a : M.Fits D h) : Matches D h :=
  ⟨M.grid D a.1,a.2.2⟩

end Marks

theorem matches_iff (hh : Profile h) : Matches D h ↔ ∃ M : Marks E n, M.Fits D h := by
  constructor
  · rintro ⟨e,rep⟩
    refine ⟨Marks.pull e,?_,fun z => ?_,fun z w => ?_⟩
    · rw [show (Marks.pull e).locate D = ⇑e from funext (recover hh rep)]
      exact e.bijective
    · rw [recover hh rep,recover_height hh rep]
    · rw [recover hh rep,recover hh rep,rep]
  · rintro ⟨_,a⟩
    exact a.matches

theorem realization_iff (D : Table E) (n : ℕ) :
    (∃ h : Point n → ℝ, Profile h ∧ Matches D h) ↔ ∃ M : Marks E n, M.Passes D := by
  constructor
  · rintro ⟨_,hh,a⟩
    obtain ⟨M,b⟩ := (matches_iff hh).mp a
    exact ⟨M,b.passes hh⟩
  · rintro ⟨M,a⟩
    exact ⟨M.field D a.full,a.profile,a.fits.matches⟩

theorem form_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ × Point n => form x.1 x.2) := by
  unfold form
  fun_prop

theorem interval_smooth (hh : Profile h) (y : Point n) :
    ContDiff ℝ ∞ (fun z => interval h z y) := by
  have a := hh.smooth
  exact (form_smooth n).comp (f := fun z => ((h z + h y)/2,z-y)) (by fun_prop)

theorem form_scale (b a : ℝ) (v : Point n) : form b (a • v) = a^2 * form b v := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_pow,
    ← Finset.mul_sum]
  ring

namespace Marks.Passes
variable {M : Marks E n} (a : M.Passes D)

def chart (p : E) : Patch D p (Point n) where
  read := M.locate D
  write := (M.grid D a.full).symm
  smooth := M.smooth D p
  continuous := M.tendsto D p
  plot := by
    intro w
    have e : (fun z => D ((M.grid D a.full).symm z) w) =
        (fun z => interval (M.field D a.full) z (M.locate D w)) := by
      funext z
      rw [a.fits.2.2]
      change interval _ ((M.grid D a.full) ((M.grid D a.full).symm z)) _ = _
      rw [Equiv.apply_symm_apply]
    rw [e]
    exact (interval_smooth a.profile _).contDiffAt
  left := Eventually.of_forall (M.grid D a.full).symm_apply_apply
  right := Eventually.of_forall (M.grid D a.full).apply_symm_apply

include a in
theorem hausdorff : @T2Space E (topology D) :=
  (hausdorff_iff D).mpr fun x _ => (a.chart x).separates

include a in
theorem rank (p : E) : dimension D p = n + 2 := by
  rw [(a.chart p).rank]
  simp only [Point,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin]
  omega

include a in
theorem unique_size {N : Marks E m} (b : N.Passes D) : n = m :=
  Nat.add_right_cancel ((a.rank M.origin).symm.trans (b.rank M.origin))

theorem gives (p : E) : (a.chart p).Gives (form (M.height D p)) := by
  let Q : E → Point n → ℝ := fun z => form ((M.height D z + M.height D p)/2)
  have e : Q p = form (M.height D p) := by unfold Q; rw [add_self_div_two]
  rw [← e]
  refine (a.chart p).gives_of_expansion Q (fun _ => form_scale _) ?_
    (Eventually.of_forall (fun z => a.reproduces z p))
  intro v
  have r := (((M.tendsto_height D p).comp (tendsto_fst (g := 𝓝 v))).add
    (tendsto_const_nhds (x := M.height D p))).div_const 2
  exact (form_smooth n).continuous.continuousAt.tendsto.comp (r.prodMk_nhds tendsto_snd)

include a in
theorem regular (p : E) : Regular D p := (a.gives p).regular

theorem recovered_square (p : E) (v : Point n) :
    (a.regular p).square ((a.chart p).tangentEquiv v) = form (M.height D p) v :=
  (a.gives p).square _ v

theorem overlap {N : Marks E m} (b : N.Passes D) (p : E) (v : Point n) :
    form (N.height D p) ((a.chart p).jac (b.chart p) v) = form (M.height D p) v :=
  (a.gives p).isometry (b.gives p) v

end Marks.Passes
end
end Theory.EventGeometry.Wave
