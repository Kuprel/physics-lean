import FromAxioms.GaugeMasses

/-!
# Chiral two-body decay of a Z at rest

Use relativistic normalization, the massless Weyl spin densities E ± σ·p,
three rest-frame vector polarizations, and the tree-level decay rule.
The phase-space integral below uses a normalized energy window in place
of the energy delta. The zero-width limit includes its Jacobian.
-/
namespace FromAxioms.NeutralDecay
noncomputable section
open Matrix Complex Filter Topology Real
open WeakDoublet (Mat)

def σ₁ : Mat := !![0,1;1,0]
def σ₂ : Mat := !![0,-I;I,0]
def σ₃ : Mat := !![1,0;0,-1]

theorem completeness (X : Mat) :
    σ₁ * X * σ₁ + σ₂ * X * σ₂ + σ₃ * X * σ₃ = X.trace • (2 : Mat) - X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_two,Matrix.trace_fin_two,
      show (2 : Mat) = 1 + 1 from one_add_one_eq_two.symm] <;>
    simp [σ₁,σ₂,σ₃] <;> ring_nf <;> simp [I_sq] <;> ring

def spatial (x y z : ℝ) : Mat :=
  !![(z : ℂ), x-I*y; x+I*y, -(z : ℂ)]

theorem square (x y z : ℝ) :
    spatial x y z * spatial x y z =
      ((x^2 + y^2 + z^2 : ℝ) : ℂ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatial,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp [I_sq]

def density (E x y z : ℝ) := (E : ℂ) • (1 : Mat) + spatial x y z

theorem opposite {E x y z : ℝ} (hs : E^2 = x^2+y^2+z^2) :
    density E x y z * density E (-x) (-y) (-z) = 0 := by
  have hn : spatial (-x) (-y) (-z) = -spatial x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spatial] <;> ring
  rw [density,density,hn,← sub_eq_add_neg,add_mul,mul_sub,mul_sub,square,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,one_mul,Matrix.mul_smul,mul_one,
    smul_smul,← hs,Complex.ofReal_pow,sq]
  abel

def spinSum (A B : Mat) :=
  (A * (σ₁ * B * σ₁ + σ₂ * B * σ₂ + σ₃ * B * σ₃)).trace

theorem trace_density (E x y z : ℝ) : (density E x y z).trace = 2 * (E : ℂ) := by
  simp [density,spatial,Matrix.trace_fin_two]
  ring

theorem angular {E x y z : ℝ} (hs : E^2 = x^2+y^2+z^2) :
    spinSum (density E x y z) (density E (-x) (-y) (-z)) = 8 * (E : ℂ)^2 := by
  rw [spinSum,completeness,mul_sub,opposite hs,sub_zero,Matrix.mul_smul,
    show (2 : Mat) = 1 + 1 from one_add_one_eq_two.symm,mul_add,mul_one,
    trace_smul,trace_add,trace_density,trace_density,smul_eq_mul]
  ring

def averaged (c E : ℝ) :=
  c^2 * (spinSum (density E 0 0 E) (density E 0 0 (-E))).re / 3

theorem average (c E : ℝ) : averaged c E = (8*c^2/3) * E^2 := by
  have h := angular (E := E) (x := 0) (y := 0) (z := E) (by ring)
  simp only [neg_zero] at h
  rw [averaged,h]
  simp [sq]
  ring

/-- Integrate over cos θ, azimuth and the radial momentum. After the
spatial delta, r² cancels the two factors of r from the particle
normalizations. The energy window has height 1/(2ε). -/
def window (M c ε : ℝ) :=
  (∫ _u : ℝ in (-1)..1, ∫ _φ : ℝ in 0..(2*π),
    ∫ r in ((M-ε)/2)..((M+ε)/2), averaged c r) /
    (2*M*(2*π)^2*4*(2*ε))

def width (M c : ℝ) := M*c^2/(24*π)

theorem exact_window {M ε : ℝ} (hM : 0 < M) (he : 0 < ε) (c : ℝ) :
    window M c ε = width M c + ε^2*c^2/(72*π*M) := by
  unfold window width
  simp_rw [average,intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const,
    smul_eq_mul]
  norm_num
  field_simp
  ring

theorem rate {M : ℝ} (hM : 0 < M) (c : ℝ) :
    Tendsto (window M c) (𝓝[>] 0) (𝓝 (width M c)) := by
  have h : Continuous (fun ε : ℝ => width M c + ε^2*c^2/(72*π*M)) := by fun_prop
  have ht := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,add_zero] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ he => (exact_window hM he c).symm)

open GaugeMasses

theorem neutral_coupling {g : ℝ} (hg : 0 < g) (g' t : ℝ) :
    zCharge g g' t (-t) = neutral g g' * t := by
  rw [zCharge,div_eq_iff (pos hg g').ne']
  linear_combination -t * neutral_sq g g'

def fermi (v : ℝ) := 1 / (Real.sqrt 2 * v^2)

theorem neutrino_width {g v : ℝ} (hg : 0 < g) (g' : ℝ) (hv : 0 < v) :
    let M := mZ g g' v
    let c := zCharge g g' (1/2) (-(1/2))
    width M c = neutral g g'^2 * M / (96*π) ∧
      width M c = fermi v * M^3 / (12*Real.sqrt 2*π) := by
  dsimp only
  rw [neutral_coupling hg,width,fermi,mZ]
  constructor
  · ring
  · have ht : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

theorem leading {g v : ℝ} (hg : 0 < g) (g' : ℝ) (hv : 0 < v) :
    let M := mZ g g' v
    Tendsto (window M (zCharge g g' (1/2) (-(1/2)))) (𝓝[>] 0)
      (𝓝 (fermi v * M^3 / (12*Real.sqrt 2*π))) := by
  dsimp only
  rw [← (neutrino_width hg g' hv).2]
  apply rate
  unfold mZ
  have := pos hg g'
  positivity

end
end FromAxioms.NeutralDecay
