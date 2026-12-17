import FromAxioms.SectionDecay
import FromAxioms.TimeBlocks

/-!
# Integrable bounds in the real time variables

The same bound gives integrability in each coordinate and on the
hyperplane of equal times, including after a permutation.
-/
namespace FromAxioms.TimeDecay
open MeasureTheory Function
open SectionDecay (Times tail tail_nonneg)
noncomputable section
variable {k n : ℕ}

def Bounded (f : Times k → ℂ) (C : ℝ) := ∀ t, ‖f t‖ ≤ tail t * C

structure Rapid (f : Times k → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ C, 0 ≤ C ∧ Bounded f C

theorem mono {x : Times k} {y : Times n} (a : k ≤ n) (b : ‖x‖ ≤ ‖y‖) : tail y ≤ tail x := by
  unfold tail
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (by gcongr : 1+‖x‖ ≤ 1+‖y‖) _).trans
    (pow_le_pow_right₀ (by simp) (Nat.succ_le_succ a))

theorem mono_insert (i : Fin (n+1)) (x : ℝ) (u : Times n) :
    tail (i.insertNth (α := fun _ => ℝ) x u) ≤ tail u := by
  apply mono (Nat.le_succ _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [Fin.insertNth_apply_succAbove] using
    norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) x u) (i.succAbove j)

theorem square (i : Fin (n+1)) (x : ℝ) (u : Times n) :
    tail (i.insertNth (α := fun _ => ℝ) x u) ≤ ((1+‖x‖)^2)⁻¹ := by
  have b : ‖x‖ ≤ ‖i.insertNth (α := fun _ => ℝ) x u‖ := by
    simpa only [Fin.insertNth_apply_same] using norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) x u) i
  unfold tail
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (by gcongr : 1+‖x‖ ≤ 1+‖i.insertNth (α := fun _ => ℝ) x u‖) _).trans
    (pow_le_pow_right₀ (by simp) (by omega))

theorem integrable_square : Integrable (fun x : ℝ => ((1+‖x‖)^2)⁻¹) volume := by
  have e := integrable_one_add_norm (μ := volume) (show
    (Module.finrank ℝ ℝ : ℝ) < ((2:ℕ):ℝ) by simp)
  have p (x : ℝ) : (1+‖x‖)^(-((2:ℕ):ℝ)) = ((1+‖x‖)^((2:ℕ):ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) _
  simp_rw [p,Real.rpow_natCast] at e
  exact e

theorem insert_cont (i : Fin (n+1)) :
    Continuous (fun p : ℝ × Times n => i.insertNth (α := fun _ => ℝ) p.1 p.2) := by
  apply continuous_pi
  rw [Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨continuous_fst,fun j => (continuous_apply j).comp continuous_snd⟩

theorem norm_relabel (e : Equiv.Perm (Fin k)) (t : Times k) : ‖t ∘ e‖ = ‖t‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm t (e j)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    simpa only [comp_apply,e.apply_symm_apply] using norm_le_pi_norm (t ∘ e) (e.symm j)

theorem tail_relabel (e : Equiv.Perm (Fin k)) (t : Times k) : tail (t ∘ e) = tail t := by
  rw [tail,tail,norm_relabel]

variable {f g : Times k → ℂ} {C D : ℝ}

theorem Bounded.relabel (h : Bounded f C) (e : Equiv.Perm (Fin k)) :
    Bounded (fun t => f (t ∘ e)) C := by
  intro t
  simpa only [tail_relabel] using h (t ∘ e)

theorem Bounded.sub (h : Bounded f C) (j : Bounded g D) :
    Bounded (fun t => f t - g t) (C+D) := by
  intro t
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h t) (j t))

theorem Rapid.integrable (h : Rapid f) : Integrable f volume := by
  obtain ⟨C,_,b⟩ := h.bound
  exact (SectionDecay.integrable.mul_const C).mono' h.cont.aestronglyMeasurable
    (ae_of_all _ b)

theorem Rapid.slice {f : Times (n+1) → ℂ} (h : Rapid f) (i : Fin (n+1)) (u : Times n) :
    Integrable (fun x => f (i.insertNth (α := fun _ => ℝ) x u)) volume := by
  obtain ⟨C,p,b⟩ := h.bound
  exact (integrable_square.mul_const C).mono'
    (h.cont.comp ((insert_cont i).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun x => (b _).trans (mul_le_mul_of_nonneg_right (square i x u) p))

theorem Rapid.relabel (h : Rapid f) (e : Equiv.Perm (Fin k)) :
    Rapid (fun t => f (t ∘ e)) := by
  obtain ⟨C,p,b⟩ := h.bound
  exact ⟨h.cont.comp (continuous_pi fun i => continuous_apply (e i)),C,p,b.relabel e⟩

theorem Rapid.sub (h : Rapid f) (j : Rapid g) : Rapid (fun t => f t - g t) := by
  obtain ⟨C,p,b⟩ := h.bound
  obtain ⟨D,q,d⟩ := j.bound
  exact ⟨h.cont.sub j.cont,C+D,add_nonneg p q,b.sub d⟩

theorem Rapid.add (h : Rapid f) (j : Rapid g) : Rapid (fun t => f t + g t) := by
  obtain ⟨C,p,b⟩ := h.bound
  obtain ⟨D,q,d⟩ := j.bound
  refine ⟨h.cont.add j.cont,C+D,add_nonneg p q,fun t => ?_⟩
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (b _) (d _))

end
end FromAxioms.TimeDecay
