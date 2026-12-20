import math.ThermalCopies

/-!
# Quantum evolution on a sector of the cylinder spectrum

In one copy occupy one antiperiodic level on each side. Fix all
other copies in definite occupation states. This gives an honest
tensor product of one-particle spaces inside the counted system.
The time coordinate here is dimensionless cylinder time.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Complex (I)
open scoped ComplexConjugate

def pairMode (j k : ℕ) : State :=
  Sum.inl ⟨({j},{k}),by norm_num [evenSector]⟩

def active {m : ℕ} (u : System m) (j k : ℕ) : System (m+1) :=
  Fin.cons (pairMode j k) u

def frequency (j : ℕ) : ℝ := j+1/2

def offsets {m : ℕ} (u : System m) : ℝ × ℝ :=
  (plus m u - 1/48,minus m u - 1/48)

variable {m d e : ℕ}

theorem active_energy (u : System m) (j k : ℕ) :
    plus (m+1) (active u j k) = (offsets u).1 + frequency j ∧
    minus (m+1) (active u j k) = (offsets u).2 + frequency k := by
  simp only [offsets,plus,minus,active,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    left,right,pairMode,side,energy,Finset.sum_singleton,frequency]
  constructor <;> ring

theorem active_injective (u : System m) :
    Function.Injective (fun p : ℕ × ℕ => active u p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have a := congrFun h 0
  simp only [active,Fin.cons_zero,pairMode,Sum.inl.injEq] at a
  have b : (({i},{j}) : Pair) = ({k},{l}) := congrArg Subtype.val a
  simpa only [Prod.mk.injEq,Finset.singleton_inj] using b

def phase (w t : ℝ) := Complex.exp (-(w:ℂ)*I*t)

theorem phase_d (w t : ℝ) : HasDerivAt (phase w) (-(w:ℂ)*I * phase w t) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  apply (ht.const_mul (-(w:ℂ)*I)).cexp.congr_deriv
  unfold phase
  ring

theorem phase_add (a b t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  rw [phase,phase,phase,← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem add_time (w t s : ℝ) : phase w (t+s) = phase w t * phase w s := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem norm_phase (w t : ℝ) : ‖phase w t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem reverse_phase (w t : ℝ) : conj (phase w t) = phase (-w) t := by
  simp [phase,← Complex.exp_conj]

theorem cancel (w t : ℝ) : conj (phase w t) * phase w t = 1 := by
  rw [reverse_phase,← phase_add,neg_add_cancel]
  simp [phase]

abbrev Vector (d : ℕ) := Fin d → ℂ

def normSq (v : Vector d) := ∑ j, ‖v j‖^2

def evolve (z t : ℝ) (v : Vector d) : Vector d :=
  fun j => phase (z+frequency j.val) t * v j

theorem unitary (z t : ℝ) (v : Vector d) : normSq (evolve z t v) = normSq v := by
  simp only [normSq,evolve,norm_mul,norm_phase,one_mul]

theorem evolution (z t s : ℝ) (v : Vector d) :
    evolve z t (evolve z s v) = evolve z (t+s) v := by
  funext j
  rw [evolve,evolve,evolve,add_time,mul_assoc]

def hamiltonian {n : ℕ} (u : System n) := plus n u + minus n u

theorem schrodinger (u : System m) (a : Vector d) (b : Vector e)
    (i : Fin d) (j : Fin e) (t : ℝ) :
    let ψ (s : ℝ) := evolve (offsets u).1 s a i * evolve (offsets u).2 s b j
    HasDerivAt ψ (-(hamiltonian (active u i.val j.val):ℂ) * I * ψ t) t := by
  intro ψ
  have f : ψ = fun s => phase (hamiltonian (active u i.val j.val)) s * (a i * b j) := by
    funext s
    rw [hamiltonian,(active_energy u _ _).1,(active_energy u _ _).2,phase_add]
    exact mul_mul_mul_comm _ _ _ _
  rw [f]
  simpa only [mul_assoc] using (phase_d (hamiltonian (active u i.val j.val)) t).mul_const
    (a i * b j)

end
end Theory.ThermalCircle.Wave
