import FromAxioms.QuantumField
import FromAxioms.DiagonalEnergy

/-!
# Square-summable smearings in a periodic box

For a massive field the free positive-frequency coefficient is uniformly
bounded, even near the edges of the lattice momentum band. We use
Fourier projection onto the retained modes at each mesh size.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open DiagonalEnergy QuantumField

variable {J : Type*}

theorem square_iff (f : J → ℂ) : Memℓp f 2 ↔ Summable (fun j => ‖f j‖^2) := by
  simpa using memℓp_gen_iff (f := f) (p := 2) (by norm_num)

theorem square_sum (f : Space J) : Summable (fun j => ‖f j‖^2) :=
  (square_iff _).mp f.property

theorem norm_squared (f : Space J) : ‖f‖^2 = ∑' j, ‖f j‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2 : ENNReal).toReal) f

def smear (f : Space J) (c : J → ℂ) {B : ℝ} (h : ∀ j, ‖c j‖ ≤ B) : Space J :=
  ⟨fun j => f j * c j, by
    apply (square_iff _).mpr
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((square_sum f).mul_right (B^2))
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j) _) (sq_nonneg _)⟩

theorem smear_limit {ι : Type*} {u : Filter ι} (f : Space J)
    (a : ι → J → ℂ) (b : J → ℂ) {B : ℝ} (ha : ∀ i j, ‖a i j‖ ≤ B) (hb : ∀ j, ‖b j‖ ≤ B)
    (h : ∀ j, Tendsto (fun i => a i j) u (𝓝 (b j))) :
    Tendsto (fun i => smear f (a i) (ha i)) u (𝓝 (smear f b hb)) := by
  have ht : Tendsto (fun i => ∑' j, ‖f j * a i j - f j * b j‖^2) u (𝓝 (∑' _ : J, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence ((square_sum f).mul_right ((B+B)^2))
      (fun j => ?_) (Eventually.of_forall fun i j => ?_)
    · simpa using (((h j).const_mul (f j)).sub_const (f j * b j)).norm.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _),← mul_sub,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (ha i j) (hb j))) _) (sq_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : ∀ v : Space J, ‖v‖ = Real.sqrt (∑' j, ‖v j‖^2) := by
    intro v
    rw [← norm_squared,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hs]
  simpa only [tsum_zero,Real.sqrt_zero] using! ht.sqrt


variable {d : ℕ} {m : ℝ}

def freq (m : ℝ) (p : Fin d → ℝ) := Real.sqrt (m^2 + ∑ r, (p r)^2)

def grid (p : Fin d → ℝ) (a : ℝ) := fun r => latticeMomentum (p r) a

def waveFactor (m t : ℝ) (p : Fin d → ℝ) :=
  phase (freq m p * t) / (Real.sqrt (2*freq m p) : ℂ)

theorem freq_bound (m : ℝ) (p : Fin d → ℝ) : m ≤ freq m p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem wave_bound (hm : 0 < m) (t : ℝ) (p : Fin d → ℝ) :
    ‖waveFactor m t p‖ ≤ 1 / Real.sqrt (2*m) := by
  rw [waveFactor,norm_div,norm_phase,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (freq_bound m p) (by norm_num)))

theorem freq_cont (m : ℝ) : Continuous (freq (d := d) m) := by
  unfold freq
  fun_prop

theorem wave_cont (hm : 0 < m) (t : ℝ) : Continuous (waveFactor (d := d) m t) := by
  have hc := freq_cont (d := d) m
  unfold waveFactor phase
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    have := hm.trans_le (freq_bound m p)
    exact_mod_cast (by positivity : Real.sqrt (2*freq m p) ≠ 0)

theorem grid_limit (p : Fin d → ℝ) : Tendsto (grid p) (𝓝[≠] 0) (𝓝 p) :=
  tendsto_pi_nhds.mpr fun r => continuum_momentum (p r)


def limitProfile (hm : 0 < m) (k : J → Fin d → ℝ) (t : ℝ) (f : Space J) :=
  smear f (fun j => waveFactor m t (k j)) (fun _ => wave_bound hm t _)

open scoped Classical in
def cut (s : Finset J) (a m t : ℝ) (k : J → Fin d → ℝ) (j : J) :=
  if j ∈ s then waveFactor m t (grid (k j) a) else 0

theorem cut_bound (s : Finset J) (a : ℝ) (hm : 0 < m) (t : ℝ) (k : J → Fin d → ℝ)
    (j : J) : ‖cut s a m t k j‖ ≤ 1 / Real.sqrt (2*m) := by
  unfold cut
  split
  · exact wave_bound hm t _
  · rw [norm_zero]; positivity

def latticeProfile (s : Finset J) (a : ℝ) (hm : 0 < m)
    (k : J → Fin d → ℝ) (t : ℝ) (f : Space J) :=
  smear f (cut s a m t k) (cut_bound s a hm t k)

theorem profile_limit {ι : Type*} {u : Filter ι} {s : ι → Finset J} {a : ι → ℝ}
    (hs : ∀ j, ∀ᶠ i in u, j ∈ s i) (ha : Tendsto a u (𝓝[≠] 0))
    (hm : 0 < m) (k : J → Fin d → ℝ) (t : ℝ) (f : Space J) :
    Tendsto (fun i => latticeProfile (s i) (a i) hm k t f) u (𝓝 (limitProfile hm k t f)) := by
  refine smear_limit f (fun i => cut (s i) (a i) m t k) _
    (fun i => cut_bound (s i) (a i) hm t k) _ ?_
  intro j
  have h := ((wave_cont hm t).continuousAt.tendsto.comp ((grid_limit (k j)).comp ha))
  apply h.congr'
  filter_upwards [hs j] with i hi
  simp [cut,hi]


/-- Period L, with 2n+1 sites per axis. -/
abbrev Index (d : ℕ) := Fin d → ℤ

def band (d n : ℕ) : Finset (Index d) :=
  Finset.Icc (fun _ => -(n:ℤ)) (fun _ => (n:ℤ))

def mesh (L : ℝ) (n : ℕ) := L / ((2*n+1:ℕ) : ℝ)

def momentum (L : ℝ) (j : Index d) := fun r => 2 * Real.pi * (j r : ℝ) / L

theorem band_exhausts (j : Index d) : ∀ᶠ n in atTop, j ∈ band d n := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ r, (j r).natAbs ≤ n :=
    eventually_all.mpr fun r => eventually_ge_atTop _
  filter_upwards [he] with n hn
  rw [band,Finset.mem_Icc]
  constructor <;> intro r <;> specialize hn r <;> dsimp <;> omega

theorem mesh_shrinks {L : ℝ} (hL : 0 < L) : Tendsto (mesh L) atTop (𝓝[≠] 0) := by
  have he : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp he),
    Eventually.of_forall fun n => ne_of_gt (by unfold mesh; positivity)⟩


end
end FromAxioms.FreeField
