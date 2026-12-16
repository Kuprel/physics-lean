import FromAxioms.SoftBand
import FromAxioms.VacuumLimit

/-!
# Inclusive soft correction in the external-current approximation

At leading soft order the recoiling charge acts as a prescribed current
on a free photon field. Use the formal Taylor coefficients of exp(i Φ(f))
on the invariant polynomial domain. A real phase at second order may
depend on the regulator. The calculation concerns the soft part only,
with a fixed upper matching energy. It does not evaluate hard loops.
-/
namespace FromAxioms.SoftRadiation
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace
open WightmanDomain
open scoped ComplexConjugate

abbrev B := (FreeField.vacuum Modes).representation

def coefficient (f : Modes) (n : ℕ) : B.F :=
  (Complex.I^n / n.factorial : ℂ) • ((field B f ^ n) (Ω B)).val

def virtual (f : Modes) (phase : ℝ) : ℂ :=
  ⟪(Ω B).val,coefficient f 2⟫_ℂ + Complex.I * phase

theorem contraction (f : Modes) :
    ⟪(Ω B).val,(field B f (field B f (Ω B))).val⟫_ℂ = ⟪f,f⟫_ℂ := by
  have h := vacuum_value B [f,f]
  change _ = FreeField.wick FreeField.kernel [f,f] at h
  rw [FreeField.wick_two] at h
  exact h

theorem virtual_value (f : Modes) (phase : ℝ) :
    virtual f phase = -(1/2:ℂ)*⟪f,f⟫_ℂ + Complex.I * phase := by
  rw [virtual,coefficient,inner_smul_right,Complex.I_sq,sq,Module.End.mul_apply,
    contraction]
  norm_num [Nat.factorial]

theorem real_value (f : Modes) : ‖coefficient f 1‖^2 = ‖f‖^2 := by
  simp only [coefficient,pow_one,Nat.factorial_one,Nat.cast_one,div_one,norm_smul,
    Complex.norm_I,one_mul]
  have h := symmetric_on_domain B f (Ω B) (field B f (Ω B))
  rw [contraction,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h


/-- Interference with the elastic channel plus the one-photon probability.
The hard amplitude may be complex. -/
def inclusive (hard : ℂ) (all unresolved : Modes) (phase : ℝ) : ℝ :=
  2 * (conj hard * (hard * virtual all phase)).re + ‖hard • coefficient unresolved 1‖^2

theorem probability (hard : ℂ) (f g : Modes) (phase : ℝ) :
    inclusive hard f g phase = ‖hard‖^2 * (‖g‖^2 - ‖f‖^2) := by
  rw [inclusive,virtual_value,← mul_assoc,Complex.conj_mul',norm_smul,mul_pow,real_value,
    inner_self_eq_norm_sq_to_K]
  change 2 * (((‖hard‖:ℂ)^2) * (-(1/2:ℂ)*(‖f‖:ℂ)^2 + Complex.I*phase)).re + _ = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow]
  simp [Complex.mul_re,-Complex.ofReal_pow]
  ring

variable {m a d b p e : ℝ}

theorem norm_packet (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (p e : ℝ) :
    ‖packet hm ha p e b‖^2 = rate m p e * log (b/a) := by
  have h := packet_inner hm ha hab p e
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

theorem cancellation (hm : 0 < m) (ha : 0 < a) (had : a ≤ d) (hdb : d ≤ b)
    (p e : ℝ) (hard : ℂ) (phase : ℝ) :
    inclusive hard (packet hm ha p e b) (packet hm ha p e d) phase =
      ‖hard‖^2 * rate m p e * log (d/b) := by
  have hd := ha.trans_le had
  have hb := hd.trans_le hdb
  rw [probability,norm_packet hm ha had,norm_packet hm ha (had.trans hdb),
    Real.log_div hd.ne' ha.ne',Real.log_div hb.ne' ha.ne',Real.log_div hd.ne' hb.ne']
  ring


/-- The matching remainder need only have a finite infrared limit.
The unobservable phase need not converge. -/
theorem remove_regulator (hm : 0 < m) (hd : 0 < d) (hdb : d ≤ b)
    (p e : ℝ) (hard : ℂ) (phase : ℝ → ℝ) {remainder : ℝ → ℝ} {r : ℝ}
    (hr : Tendsto remainder (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun a => remainder a + if ha : 0 < a then
      inclusive hard (packet hm ha p e b) (packet hm ha p e d) (phase a) else 0)
      (𝓝[>] 0) (𝓝 (r + ‖hard‖^2 * rate m p e * log (d/b))) := by
  apply hr.add
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with a ha had
  rw [dif_pos (show 0 < a from ha),cancellation hm ha (le_of_lt had) hdb]

theorem resolution (hm : 0 < m) (ha : 0 < a) {d' : ℝ} (had : a ≤ d)
    (h : d < d') (hdb : d' ≤ b) (hp : p ≠ 0) (he : e ≠ 0)
    {hard : ℂ} (hh : hard ≠ 0) (phase : ℝ) :
    inclusive hard (packet hm ha p e b) (packet hm ha p e d) phase <
      inclusive hard (packet hm ha p e b) (packet hm ha p e d') phase := by
  have hd := ha.trans_le had
  have hb := (hd.trans h).trans_le hdb
  rw [cancellation hm ha had (h.le.trans hdb),cancellation hm ha (had.trans h.le) hdb]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hd hb)
    (div_lt_div_of_pos_right h hb)) (mul_pos (by positivity) (rate_pos hm hp he))


end
end FromAxioms.SoftRadiation
