import FromAxioms.ScalarCoherent

/-!
# The Gaussian scalar wedge vacuum from its momentum measure

Start with the wedge spectrum. Square integrability follows from the
same majorant used for the analytic two-point function. The exponential
vectors and the Weyl shift construction give the vacuum representation.
-/
namespace FromAxioms.ScalarWedge
noncomputable section
open WedgeWave WedgeTest WedgeCorrelation WeylVacuum ScalarCoherent
  MeasureTheory Complex CyclicIsometry
open scoped InnerProductSpace ComplexConjugate

variable (S : Spectrum)

abbrev One := ↥(Lp ℂ 2 S.μ)

theorem square_integrable (f : Test) : MemLp (fun p => packet f p 0) 2 S.μ := by
  have h : Continuous (fun p : X => (p,(0:ℂ))) := by fun_prop
  have c : Continuous (fun p => packet f p 0) := by
    simpa only [Function.comp_def,Function.uncurry] using (packet_cont f).comp h
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact (finite_pair S f f).norm.congr (ae_of_all _ fun p => by
    simp [sq])

def oneParticle (f : Test) : One S := (square_integrable S f).toLp _

theorem inner_one (f g : Test) :
    ⟪oneParticle S f,oneParticle S g⟫_ℂ = cov S f g := by
  rw [L2.inner_def,cov]
  apply integral_congr_ae
  filter_upwards [(square_integrable S f).coeFn_toLp,(square_integrable S g).coeFn_toLp]
    with p hp hq
  simp only [oneParticle,hp,hq,RCLike.inner_apply,mul_comm]

instance sectorComplete {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :
    CompleteSpace (sector H n).space := by
  cases n with
  | zero => exact inferInstanceAs (CompleteSpace ℂ)
  | succ n => exact inferInstanceAs (CompleteSpace (NullPatch.Tensor (sector H n).space H))

def coherent (f : Test) := normalized (oneParticle S f)

abbrev States := ↥(space (coherent S))

def covariance : Test →+ Test →+ ℂ where
  toFun f := AddMonoidHom.mk' (cov S f) (fun g h => sum_right S g h f)
  map_zero' := by
    ext g
    change cov S 0 g = 0
    simpa only [zero_add,left_eq_add] using sum_left S 0 0 g
  map_add' f g := by ext h;exact sum_left S f g h

theorem gram (f g : Test) : ⟪embed (coherent S) f,embed (coherent S) g⟫_ℂ =
    WeylConstruction.kernel (covariance S) f g := by
  change ⟪normalized (oneParticle S f),normalized (oneParticle S g)⟫_ℂ =
    exp (-(cov S f f + cov S g g)/2 + cov S f g)
  rw [gaussian,inner_one,inner_one,inner_one]

theorem exists_vacuum : Nonempty (Vacuum S (States S)) := by
  obtain ⟨W,h₀,h₁,h₂,h₃,h₄⟩ := WeylConstruction.vacuum (covariance S) (hermitian S)
    (embed (coherent S)) (ScalarCoherent.total _) (gram S)
  exact ⟨⟨embed (coherent S) 0,W,h₀,h₁,h₂,h₃,h₄⟩⟩

def vacuum : Vacuum S (States S) := (exists_vacuum S).some

end
end FromAxioms.ScalarWedge
