import math.BMNBESOdd

/-!
# Reindexing a double sum with support on odd index differences
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

def increasing (p : ℕ × ℕ) := (p.1,p.1+oddIndex p.2)

theorem increasing_lt (p : ℕ × ℕ) : (increasing p).1 < (increasing p).2 := by
  simp [increasing,oddIndex]

theorem increasing_injective : Function.Injective increasing := by
  intro p q e
  simp only [increasing,oddIndex,Prod.mk.injEq] at e
  exact Prod.ext e.1 (by omega)

theorem even_of_outside (p : ℕ × ℕ) (hp : p.1 < p.2) (ho : p ∉ Set.range increasing) :
    ∃ m, p.1 + p.2 = 2*m := by
  by_contra h
  have q : p.1 + p.2 ≠ 2*((p.1+p.2)/2) := fun e => h ⟨_,e⟩
  apply ho
  exact ⟨(p.1,(p.2-p.1)/2),Prod.ext rfl (by simp only [increasing,oddIndex]; omega)⟩

theorem triangle_sum {f : ℕ × ℕ → ℂ} {a : ℂ}
    (hf : HasSum (f ∘ increasing) a)
    (hz : ∀ p m, p.1+p.2 = 2*m → f p = 0) :
    HasSum (fun p => if p.1 < p.2 then f p else 0) a := by
  apply (increasing_injective.hasSum_iff ?_).mp
  · simpa only [Function.comp_def,ite_eq_left (increasing_lt _)] using hf
  intro p hp
  split
  · rename_i h
    obtain ⟨m,e⟩ := even_of_outside p h hp
    exact hz p m e
  rfl

theorem double_sum {f : ℕ × ℕ → ℂ} {a : ℂ}
    (hf : HasSum (f ∘ increasing) a)
    (hs : HasSum ((f ∘ Prod.swap) ∘ increasing) a)
    (hz : ∀ p m, p.1+p.2 = 2*m → f p = 0) :
    HasSum f (a+a) := by
  have b := triangle_sum hs (fun p m e => hz p.swap m (by simpa [add_comm] using e))
  have s := (triangle_sum hf hz).add ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr b)
  convert s using 1
  ext p
  simp only [Function.comp_def,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap]
  rcases lt_trichotomy p.1 p.2 with h|h|h
  · simp [h,h.not_gt]
  · simp [h,hz p p.1 (by omega)]
  simp [h,h.not_gt]

end
end Theory.PlaneWave.BES
