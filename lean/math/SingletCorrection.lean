import math.SingletPackets

/-!
# One additional channel repairs the pair Gram matrix

Two independent scalar packets give the two direct products. The other
channel symmetrizes four uncoloured constituents. At finite colour number
the free pair must also lose weight. The two squared weights are unique
among constant mixtures that work for every propagator.
-/
namespace Theory.SingletPackets
noncomputable section
set_option autoImplicit false
open BosonPermanent UnsolvedTargets.SingletProbe
open scoped InnerProductSpace ComplexConjugate

def shape (a b : ℂ) (g : Propagator) : ℂ :=
  a*free g + b*(4*(free g+4*cross g))

theorem shape_iff {D : ℕ} (hD : 0 < D) {a b : ℂ} :
    (∀ g, shape a b g = wick D g) ↔
      a = 1-1/(D:ℂ) ∧ b = 1/(4*(D:ℂ)) := by
  have p : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · intro h
    have eq (g : Propagator) :
        shape a b g - free g = 4/(D:ℂ)*cross g := by rw [h,SingletFour.coefficient hD]
    have k := eq (fun i j => if i = j then 1 else 0)
    have l := eq (fun _ _ => 1)
    norm_num [shape,free,cross] at k l
    have t : b = 1/(4*(D:ℂ)) := by
      have b' : 16*b = 4/(D:ℂ) := by linear_combination l - 2*k
      field_simp at b' ⊢
      linear_combination b'/4
    refine ⟨?_,t⟩
    rw [t] at k
    field_simp at k ⊢
    linear_combination k
  rintro ⟨rfl,rfl⟩ g
  rw [shape,sub_eq_iff_eq_add.mp (SingletFour.coefficient hD g)]
  field_simp
  ring

theorem scale_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (ha : 0 ≤ a) (x y : H) :
    ⟪(↑(Real.sqrt a):ℂ) • x,(↑(Real.sqrt a):ℂ) • y⟫_ℂ = (a:ℂ)*⟪x,y⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,← sq,Real.sq_sqrt ha]

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev Channels (K H : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  WithLp 2 (Fock K × Fock H)

def mix (a b : ℝ) (u : Fin 2 → K) (x : Fin 2 → H) : Channels K H :=
  WithLp.toLp 2 ((↑(Real.sqrt a):ℂ) • sym u,(↑(Real.sqrt b):ℂ) • sym (x ∘ slot))

theorem scalar_pair {u v : Fin 2 → K} {g : Propagator}
    (k : ∀ i j, ⟪u i,v j⟫_ℂ = g i j ^ 2) :
    ⟪sym u,sym v⟫_ℂ = free g := by
  rw [two,free,k,k,k,k]
  ring

theorem mix_inner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : Fin 2 → K} {x y : Fin 2 → H}
    (k : ∀ i j, ⟪u i,v j⟫_ℂ = ⟪x i,y j⟫_ℂ ^ 2) :
    ⟪mix a b u x,mix a b v y⟫_ℂ = shape a b (kernel x y) := by
  rw [mix,mix,WithLp.prod_inner_apply]
  change ⟪(↑(Real.sqrt a):ℂ) • sym u,(↑(Real.sqrt a):ℂ) • sym v⟫_ℂ +
    ⟪(↑(Real.sqrt b):ℂ) • sym (x ∘ slot),(↑(Real.sqrt b):ℂ) • sym (y ∘ slot)⟫_ℂ = _
  rw [scale_inner ha,scale_inner hb,scalar_pair (g := kernel x y) k,four,shape]

def corrected (D : ℕ) (u : Fin 2 → K) (x : Fin 2 → H) :=
  mix (1-1/(D:ℝ)) (1/(4*(D:ℝ))) u x

theorem corrected_inner {D : ℕ} (hD : 0 < D) {u v : Fin 2 → K} {x y : Fin 2 → H}
    (k : ∀ i j, ⟪u i,v j⟫_ℂ = ⟪x i,y j⟫_ℂ ^ 2) :
    ⟪corrected D u x,corrected D v y⟫_ℂ = ⟪pair D x,pair D y⟫_ℂ := by
  have d : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h : 0 ≤ 1-1/(D:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr d)
  rw [corrected,corrected,mix_inner h (by positivity) k,pair_inner]
  push_cast
  exact (shape_iff hD).mpr ⟨rfl,rfl⟩ _

end
end Theory.SingletPackets
