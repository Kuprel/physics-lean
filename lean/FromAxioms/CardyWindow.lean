import FromAxioms.CardyTails

/-!
# A finite-window Cardy estimate

At the two saddles the leading entropy is 2(X+Y). Count the individual
states within relative distance 4t in both cylinder energies. The lower
bound also proves that the window is populated.
-/

namespace FromAxioms.CardyWindow
noncomputable section
open Real ModularSpectrum CardyTails

theorem logarithms {N X R C : ℝ} (hc : 0 ≤ C)
    (hu : N * exp (-X-R) ≤ exp (X+C))
    (hl : exp X ≤ N * exp (-X+R) + exp X/2) :
    0 < N ∧ |log N - 2*X| ≤ R + (C + log 2) := by
  have h2 : 0 < exp X/2 := by positivity
  have he : exp X/2 ≤ N * exp (-X+R) := by linarith
  have hn := pos_of_mul_pos_left (h2.trans_le he) (exp_pos _).le
  have u : log N + (-X-R) ≤ X+C := by
    simpa only [log_mul hn.ne' (exp_pos _).ne',log_exp] using
      log_le_log (mul_pos hn (exp_pos _)) hu
  have l : X - log 2 ≤ log N + (-X+R) := by
    simpa only [log_mul hn.ne' (exp_pos _).ne',log_div (exp_pos X).ne' (by norm_num : (2:ℝ) ≠ 0),
      log_exp] using log_le_log h2 he
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  exact ⟨hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {ι : Type*} {c E F t : ℝ} (S : Spectrum ι c)
  (A : Saddle c E) (B : Saddle c F)

theorem inside {e : ℝ} (he : |e-E| ≤ 4*t*E) :
    |A.b*e - A.X| ≤ 4*t*A.X := by
  rw [← A.center,← mul_sub,abs_mul,abs_of_pos A.pos]
  exact (mul_le_mul_of_nonneg_left he A.pos.le).trans_eq (by ring)

def number (t E F : ℝ) : ℕ := (window S t E F).ncard
def entropy (t E F : ℝ) := log (number S t E F : ℝ)

theorem estimate (ht : 0 < t) (hu : t ≤ 1/4)
    (hA : S.cost + log 8 ≤ 2*t^2*A.X) (hB : S.cost + log 8 ≤ 2*t^2*B.X) :
    (window S t E F).Finite ∧ 0 < number S t E F ∧
      |entropy S t E F - 2*(A.X+B.X)| ≤ 4*t*(A.X+B.X) + (S.cost + log 2) := by
  have he : ∀ i ∈ window S t E F,
      exp (-(A.X+B.X) - 4*t*(A.X+B.X)) ≤ weight S.p S.q A.b B.b i ∧
      weight S.p S.q A.b B.b i ≤ exp (-(A.X+B.X) + 4*t*(A.X+B.X)) := by
    rintro i ⟨hp,hq⟩
    obtain ⟨u,v⟩ := abs_le.mp (inside A hp)
    obtain ⟨w,z⟩ := abs_le.mp (inside B hq)
    simp only [weight,exp_le_exp]
    constructor <;> linarith
  obtain ⟨hf,u,v⟩ := WindowCount.bounds (S.finite _ _ A.pos B.pos)
    (fun i => (exp_pos _).le) _ (outside S A B ht hu hA hB) (exp_pos _) he
  have h := S.hot A.pos B.pos (by linarith [A.hot, A.pos]) (by linarith [B.hot,B.pos])
  rw [A.dual,B.dual] at h
  obtain ⟨hn,he'⟩ := logarithms S.cost_nonneg (u.trans h.2) (h.1.trans v)
  exact ⟨hf,by unfold number;exact_mod_cast hn,he'⟩

end
end FromAxioms.CardyWindow
