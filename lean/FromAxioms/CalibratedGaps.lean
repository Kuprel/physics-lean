import FromAxioms.ModelOperations
import FromAxioms.QEDGauge
import FromAxioms.QEDCoulomb
import FromAxioms.QuantumField

/-!
# A calibrated three-level experiment with two allowed values of α

Specify two energy references at the same nonzero separation x. They
are the static Coulomb energy between equal charges and ℏc/‖x‖. Use
the first as the energy unit in a three-level Hamiltonian. The choice
of this laboratory Hamiltonian is an input. Both charges also admit
solutions of the coupled massless Maxwell and Dirac equations.

One preparation, one delay and one test distinguish the two models,
even in any operational system identified with three quantum levels.
This tests freedom of the coupling in these equations. Constructing
a full relativistic interacting theory with gravity is a separate task.
-/
namespace FromAxioms.CalibratedGaps
open Matrix QEDGauge QEDCoulomb StateEffects ModelOperations StateAutomorphisms
open KadisonWigner QuantumField
open scoped ComplexOrder
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Energy := Fin 3 → ℝ
def Charge := {e : ℝ // 0 < e ∧
  MaxwellDirac polyD polyConst polyConj e 0 (examplePotential e) exampleSpinor}

def levels (h c ε : ℝ) (x : Space) (q : Charge) : Energy :=
  ![0,1,(h*c/‖x‖) / potential q.val q.val ε x]

theorem realize {h c ε : ℝ} (hh : 0 < h) (hc : 0 < c) (he : 0 < ε)
    {x : Space} (hx : x ≠ 0) {u : ℝ} (hu : 0 < u) :
    ∃ q, levels h c ε x q = ![0,1,u] ∧
      alpha q.val h c ε = 1/u := by
  obtain ⟨e,hp,ha⟩ := alpha_free (1/u) h c ε (by positivity) hh hc he
  refine ⟨⟨e,hp,example_maxwell_dirac e⟩,?_,ha⟩
  have eq := congrArg Inv.inv ((alpha_eq_ratio e h c ε x hx).trans ha)
  rw [inv_div,one_div,inv_inv] at eq
  simp [levels,eq]

def unit (E : Energy) (t : ℝ) : Mat :=
  diagonal fun i => phase (-(E i * t))

theorem unitary (E : Energy) (t : ℝ) : (unit E t)ᴴ * unit E t = 1 := by
  rw [unit,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply,Complex.star_def]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase,one_pow,Complex.ofReal_one]

theorem time_law (E : Energy) (s t : ℝ) : unit E (s+t) = unit E s * unit E t := by
  unfold unit
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_add,neg_add,phase_add]

theorem generator (E : Energy) (ψ : Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => unit E s *ᵥ ψ)
      ((-Complex.I) • (diagonal (fun i => (E i : ℂ)) *ᵥ (unit E t *ᵥ ψ))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [unit,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  apply ((phase_derivative ((hasDerivAt_id' t).const_mul (E i)).neg).mul_const (ψ i)).congr_deriv
  simp only [Pi.neg_apply,Complex.ofReal_neg]
  ring_nf

private theorem last {X : Type*} (x : X) (f : Fin 2 → X) :
    Matrix.vecCons x f (2 : Fin 3) = f 1 := rfl

def probe : Mat := !![1/2,0,1/2; 0,0,0; 1/2,0,1/2]
def probability (E : Energy) (t : ℝ) := odds probe (conjN (unit E t) probe)

theorem protocol : probe ∈ densities (Fin 3) ∧ Effect probe := by
  have hh : probeᴴ = probe := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [probe]
  have he : probe * probe = probe := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [probe,mul_apply,Fin.sum_univ_three,last]
  have hp := posSemidef_self_mul_conjTranspose probe
  rw [hh,he] at hp
  refine ⟨⟨hp,by norm_num [probe,Matrix.trace,Fin.sum_univ_three,last]⟩,hp,?_⟩
  have hc := posSemidef_self_mul_conjTranspose (1-probe)
  rwa [conjTranspose_sub,conjTranspose_one,hh,Matrix.sub_mul,one_mul,
    Matrix.mul_sub,mul_one,he,sub_self,sub_zero] at hc

theorem reading (u : ℝ) (s : ℂ) (hs : phase (-(u * Real.pi)) = s) :
    probability ![0,1,u] Real.pi = ((1+s+star s+s*star s)/4).re := by
  have e : phase 0 = 1 := by simp [phase]
  change (probe * (unit _ _ * probe * (unit _ _)ᴴ)).trace.re = _
  rw [unit,diagonal_conjTranspose]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_three,
    diagonal_apply,probe,Pi.star_apply]
  simp only [show (0:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, if_false]
  norm_num [last,hs,e]
  ring1

theorem distinct :
    probability ![0,1,2] Real.pi = 1 ∧ probability ![0,1,3] Real.pi = 0 := by
  have e : phase (-Real.pi) = -1 := by
    rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have e2 : phase (-(2 * Real.pi)) = 1 := by
    rw [show -(2 * Real.pi) = -Real.pi + -Real.pi by ring,phase_add,e]
    norm_num
  have e3 : phase (-(3 * Real.pi)) = -1 := by
    rw [show -(3 * Real.pi) = -(2 * Real.pi) + -Real.pi by ring,phase_add,e2,e,one_mul]
  rw [reading _ _ e2,reading _ _ e3]
  norm_num

theorem pair {h c ε : ℝ} (hh : 0 < h) (hc : 0 < c) (he : 0 < ε) {x : Space} (hx : x ≠ 0) :
    let E := levels h c ε x
    let ratio := fun m => (E m 2 - E m 0) / (E m 1 - E m 0)
    ∃ a b, StrictMono (E a) ∧ StrictMono (E b) ∧ ratio a ≠ ratio b ∧
      ∃ t : ℝ, 0 < t ∧ probability (E a) t ≠ probability (E b) t := by
  obtain ⟨a,ha,_⟩ := realize hh hc he hx (show (0:ℝ) < 2 by norm_num)
  obtain ⟨b,hb,_⟩ := realize hh hc he hx (show (0:ℝ) < 3 by norm_num)
  dsimp only
  refine ⟨a,b,?_,?_,?_,Real.pi,Real.pi_pos,?_⟩
  · rw [ha]
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h <;> norm_num [last]
  · rw [hb]
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h <;> norm_num [last]
  · norm_num [ha,hb,last]
  · rw [ha,hb,distinct.1,distinct.2]
    norm_num

/-- One actual preparation and one effect suffice for all settings of
the Hamiltonian and all times in the reconstructed three-level system. -/
theorem operational {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
    (C : V →ₗ[ℝ] Mat) (hC : Identifies O C) :
    ∃ x ∈ O.states, ∃ f ∈ O.effects, ∀ E t, ∃ g ∈ O.changes,
      C (g x) = conjN (unit E t) probe ∧ f (g x) = probability E t := by
  obtain ⟨x,hx,hp⟩ := hC.states.surjOn protocol.1
  obtain ⟨f,hf,hq⟩ := hC.test probe protocol.2
  refine ⟨x,hx,f,hf,fun E t => ?_⟩
  obtain ⟨g,hg,hu⟩ := hC.gate _ (unitary E t)
  refine ⟨g,hg,by rw [hu x hx,hp],?_⟩
  rw [hq _ (moves O hg hx),hu x hx,hp]
  rfl

end
end FromAxioms.CalibratedGaps
