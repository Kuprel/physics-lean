import FromAxioms.AnnulusSeries

/-!
# The open-channel spectrum

Count degenerate eigenvalues separately and remove the common vacuum
energy before normalization. The spectral sums give the trace powers
for every real n > 0 and the von Neumann entropy. Differentiation at
order one proves the replica limit for these actual eigenvalues.
-/
namespace FromAxioms.Annulus
open Filter Topology Real Set
noncomputable section
variable {ι : Type*}

structure Spectrum (ι : Type*) extends Series ι where
  one : ∀ i, weight i = 1
  inhabited : Nonempty ι

namespace Spectrum
variable (S : Spectrum ι) {t n : ℝ}

def p (t : ℝ) (i : ι) := exp (-(t*S.energy i))/S.Z t
def moment (t n : ℝ) := ∑' i, S.p t i ^ n
def entropy (t : ℝ) := ∑' i, -(S.p t i * log (S.p t i))

theorem pos (ht : 0 < t) : 0 < S.Z t := by
  obtain ⟨i⟩ := S.inhabited
  exact (S.finite t ht).tsum_pos (fun j => by rw [S.one]; positivity) i (by rw [S.one]; positivity)

theorem normalized (ht : 0 < t) : HasSum (S.p t) 1 := by
  have h : HasSum (S.term t) (S.Z t) := (S.finite t ht).hasSum
  have e := h.div_const (S.Z t)
  rw [div_self (S.pos ht).ne'] at e
  exact e.congr_fun fun i => by simp [p,Series.term,S.one]

theorem trace_powers (ht : 0 < t) (hn : 0 < n) :
    HasSum (fun i => S.p t i ^ n) (S.Z (n*t)/S.Z t ^ n) := by
  have h : HasSum (S.term (n*t)) (S.Z (n*t)) := (S.finite _ (mul_pos hn ht)).hasSum
  refine (h.div_const (S.Z t ^ n)).congr_fun fun i => ?_
  rw [p,div_rpow (exp_pos _).le (S.pos ht).le,← exp_mul,Series.term,S.one,one_mul]
  ring_nf

theorem log_moment (ht : 0 < t) (hn : 0 < n) :
    log (S.moment t n) = log (S.Z (n*t)) - n*log (S.Z t) := by
  rw [moment,(S.trace_powers ht hn).tsum_eq,log_div (S.pos (mul_pos hn ht)).ne'
    (rpow_pos_of_pos (S.pos ht) n).ne',log_rpow (S.pos ht)]

theorem entropy_sum (ht : 0 < t) :
    HasSum (fun i => -(S.p t i * log (S.p t i))) (log (S.Z t) - t*(S.D t/S.Z t)) := by
  have h : HasSum (S.rate t) (S.D t) := (S.summable_rate ht).hasSum
  have e := ((S.normalized ht).mul_left (log (S.Z t))).sub ((h.div_const (S.Z t)).mul_left t)
  rw [mul_one] at e
  refine e.congr_fun fun i => ?_
  simp only [p,Series.rate,Series.term,S.one,one_mul,log_div (exp_pos _).ne' (S.pos ht).ne',
    log_exp]
  ring

theorem replica (ht : 0 < t) :
    Tendsto (fun n => log (S.moment t n)/(1-n)) (𝓝[≠] 1) (𝓝 (S.entropy t)) := by
  let G := fun n => log (S.Z (n*t)) - n*log (S.Z t)
  have h1 : G 1 = 0 := by simp [G]
  have d : HasDerivAt G (-S.entropy t) 1 := by
    have hd := (S.diff (show 0 < 1*t by simpa)).log (S.pos (show 0 < 1*t by simpa)).ne'
    have e := (hd.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const t)).sub
      ((hasDerivAt_id' (1:ℝ)).mul_const (log (S.Z t)))
    simp only [one_mul] at e
    rw [entropy,(S.entropy_sum ht).tsum_eq]
    convert! e using 1
    ring
  have e := d.tendsto_slope.neg
  rw [neg_neg] at e
  refine e.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n hn
  rw [slope_def_field,h1,sub_zero,← div_neg,neg_sub,S.log_moment ht hn]
end Spectrum
end
end FromAxioms.Annulus
