import math.FrameDynamics

/-!
# Recovering the generator up to a scalar

Probabilities determine the commutator. A scalar multiple of the
identity cancels from it. Choosing the traceless representative removes
exactly that freedom.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms StateEffects SchrodingerMath KadisonWigner
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)}
variable {H K : Matrix (Fin n) (Fin n) ℂ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def velocity (H : M) : M →ₗ[ℝ] M where
  toFun X := -(Complex.I • (H * X - X * H))
  map_add' X Y := by simp only [mul_add,add_mul,smul_sub,smul_add]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,← smul_sub,
      smul_neg,smul_comm c Complex.I]

theorem velocity_hermitian (h : H.IsHermitian) {X : M} (hx : X.IsHermitian) :
    (velocity H X).IsHermitian := by
  change (-(Complex.I • (H * X - X * H)))ᴴ = -(Complex.I • (H * X - X * H))
  rw [conjTranspose_neg,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_mul,h.eq,hx.eq,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,
    neg_sub]

theorem Generates.velocity_eq (h : Generates f H) (k : Generates f K)
    {X : M} (hx : X ∈ densities (Fin n)) : velocity H X = velocity K X := by
  have a := h.von_neumann (table_law hx)
  have b := k.von_neumann (table_law hx)
  have e := (a.2 0).unique (b.2 0)
  have z : decode _ (f 0 (table _ X)) = X := a.1.trans (decode_table hx.1.isHermitian)
  simp only [z] at e
  exact e

theorem Generates.of_velocity (h : Generates f H) (hk : K.IsHermitian)
    (e : ∀ X, velocity H X = velocity K X) : Generates f K := by
  refine ⟨hk,fun t X hx => ?_⟩
  have a := h.von_neumann (table_law hx)
  let ρ := fun s => decode _ (f s (table _ X))
  have sol : Conjugates K X ρ := by
    refine ⟨a.1.trans (decode_table hx.1.isHermitian),fun s => ?_⟩
    exact (a.2 s).congr_deriv (e _)
  have eq : ρ t = conjN (propagator K t) X :=
    (conjugation (show star K = K from hk) _ _).mp sol t
  rw [← eq]
  exact (law_coordinates ((h.motion.affine t).maps _ (table_law hx))).2.symm

theorem Generates.shift (h : Generates f H) (r : ℝ) :
    Generates f (H + (r : ℂ) • (1 : M)) := by
  apply h.of_velocity (h.hermitian.add (isHermitian_one.smul (by
    rw [isSelfAdjoint_iff,Complex.star_def,Complex.conj_ofReal])))
  intro X
  change -(Complex.I • (H * X - X * H)) =
    -(Complex.I • ((H + (r : ℂ) • (1 : M)) * X - X * (H + (r : ℂ) • (1 : M))))
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_sub_add_right_eq_sub]

/-- Commuting with densities suffices to commute with every matrix unit. -/
theorem scalar_difference (hn : 1 ≤ n) (hh : H.IsHermitian) (hk : K.IsHermitian)
    (e : ∀ X ∈ densities (Fin n), velocity H X = velocity K X) :
    ∃ r : ℝ, H - K = (r : ℂ) • (1 : M) := by
  have comm (X : M) : X * (H - K) = (H - K) * X := by
    refine by_density (P := fun Y => Y * (H - K) = (H - K) * Y)
      (by simp) ?_ ?_ ?_ X
    · intro A B ha hb; rw [add_mul,mul_add,ha,hb]
    · intro c A ha; rw [smul_mul_assoc,mul_smul_comm,ha]
    intro Y hy
    have eq : H * Y - Y * H = K * Y - Y * K :=
      smul_right_injective M Complex.I_ne_zero (neg_injective (e _ hy))
    rw [mul_sub,sub_mul]
    apply sub_eq_zero.mp
    calc
      _ = (K * Y - Y * K) - (H * Y - Y * H) := by abel
      _ = 0 := sub_eq_zero.mpr eq.symm
  have mem : H - K ∈ Set.range (Matrix.scalar (Fin n)) :=
    mem_range_scalar_of_commute_single (fun _ _ _ => comm _)
  obtain ⟨c,hc⟩ := mem
  have her := hh.sub hk
  rw [← hc,scalar_apply,isHermitian_diagonal_iff] at her
  have real : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp (her ⟨0,hn⟩)
  exact ⟨c.re,by rw [real,smul_one_eq_diagonal,← hc,scalar_apply]⟩

theorem Generates.classification (hn : 1 ≤ n) (h : Generates f H) :
    Generates f K ↔ ∃ r : ℝ, K = H + (r : ℂ) • (1 : M) := by
  constructor
  · intro k
    obtain ⟨r,e⟩ := scalar_difference hn k.hermitian h.hermitian
      (fun _ hx => k.velocity_eq h hx)
    exact ⟨r,by rw [← e]; abel⟩
  · rintro ⟨r,rfl⟩; exact h.shift r

theorem Generates.centered (hn : 1 ≤ n) (h : Generates f H) :
    ∃ K : M, Generates f K ∧ K.trace = 0 := by
  have real : (H.trace.re : ℂ) = H.trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def,← trace_conjTranspose,h.hermitian.eq]
  refine ⟨_,h.shift (-(H.trace.re / n)),?_⟩
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_natCast,real,
    neg_mul,div_mul_cancel₀ _ nz,add_neg_cancel]

theorem traceless_unique (hn : 1 ≤ n) (hh : H.IsHermitian) (hk : K.IsHermitian)
    (th : H.trace = 0) (tk : K.trace = 0)
    (e : ∀ X ∈ densities (Fin n), velocity H X = velocity K X) : H = K := by
  obtain ⟨r,er⟩ := scalar_difference hn hh hk e
  have ht := congrArg Matrix.trace er
  rw [trace_sub,th,tk,sub_zero,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := (mul_eq_zero.mp ht.symm).resolve_right nz
  exact sub_eq_zero.mp (by rw [er,hr,zero_smul])

/-- Selecting trace zero gives each measured motion exactly one generator, even
though the phases of the vectors were never specified. -/
theorem canonical_generator (hn : 1 ≤ n) (b : Probes n)
    (f : ℝ → ListSpace (Fin n) → ListSpace (Fin n)) :
    Motion f ∧ b.Measured f ↔ ∃! H : M, Generates f H ∧ H.trace = 0 := by
  rw [dynamics_iff hn]
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨K,k,tk⟩ := h.centered hn
    exact ⟨K,⟨k,tk⟩,fun L l => traceless_unique hn l.1.hermitian
      k.hermitian l.2 tk (fun _ hx => l.1.velocity_eq k hx)⟩
  · rintro ⟨H,h,_⟩; exact ⟨H,h.1⟩

end
end Theory.FrameTheory
