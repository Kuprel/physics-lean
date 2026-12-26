import math.BMNPair

/-!
# Normal ordering on the finite particle core
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open FiniteBosons DiagonalEnergy

/-- The operator word a†ᵢ a†ⱼ aⱼ aᵢ. All intermediate vectors must exist
in the Hilbert space. -/
def Ordered (i j : Bool) (x z : Waves) :=
  ∃ y u v, Lowers i x y ∧ Lowers j y u ∧ Raises j u v ∧ Raises i v z

def pairs (i j : Bool) (m : Occupation) : ℝ :=
  m i * ((m j:ℝ) - if j = i then 1 else 0)

theorem count {i j : Bool} {x z : Waves} (h : Ordered i j x z) (m : Occupation) :
    z m = (pairs i j m:ℂ)*x m := by
  obtain ⟨y,u,v,a,b,c,d⟩ := h
  rw [d]
  by_cases e : m ∈ Set.range (inc i)
  · obtain ⟨q,rfl⟩ := e
    rw [up_inc,number b c,a,down,pairs,inc_self]
    have r : inc i q j = q j + if j = i then 1 else 0 := by
      simp [inc,Pi.single_apply]
    rw [r]
    have hh := root_sq (q i+1)
    push_cast at hh ⊢
    linear_combination ((q j:ℂ) * x (inc i q))*hh
  rw [up_zero _ _ e,pairs,(outside i m).mp e]
  simp

def Simple (x : Waves) := ∃ (m : Occupation) (a : ℂ), x = ket m a

theorem Simple.lower {x : Waves} (h : Simple x) (i : Bool) :
    ∃ y, Lowers i x y ∧ Simple y := by
  obtain ⟨m,a,rfl⟩ := h
  by_cases e : m ∈ Set.range (inc i)
  · obtain ⟨q,rfl⟩ := e
    refine ⟨ket q (root (q i+1)*a),?_,q,_,rfl⟩
    intro n
    by_cases b : n = q
    · subst n
      simp [down,ket]
    simp [down,ket,lp.single_apply,b,(inc_injective i).eq_iff]
  refine ⟨ket m 0,?_,m,0,rfl⟩
  intro n
  have b : inc i n ≠ m := fun d => e ⟨n,d⟩
  simp [down,ket,lp.single_apply,b]

theorem Simple.raise {x : Waves} (h : Simple x) (i : Bool) :
    ∃ y, Raises i x y ∧ Simple y := by
  obtain ⟨m,a,rfl⟩ := h
  refine ⟨ket (inc i m) (root (m i+1)*a),?_,_,_,rfl⟩
  intro n
  by_cases e : n ∈ Set.range (inc i)
  · obtain ⟨q,rfl⟩ := e
    rw [up_inc]
    by_cases b : q = m
    · subst q
      simp [ket]
    simp [ket,lp.single_apply,b,(inc_injective i).eq_iff]
  rw [up_zero _ _ e]
  simp [ket,lp.single_apply,show n ≠ inc i m from fun d => e ⟨m,d.symm⟩]

theorem ordered_basis (i j : Bool) (m : Occupation) :
    Ordered i j (state m) ((pairs i j m:ℂ) • state m) := by
  have h : Simple (state m) := ⟨m,1,rfl⟩
  obtain ⟨y,a,hy⟩ := h.lower i
  obtain ⟨u,b,hu⟩ := hy.lower j
  obtain ⟨v,c,hv⟩ := hu.raise j
  obtain ⟨z,d,_⟩ := hv.raise i
  have r : Ordered i j (state m) z := ⟨y,u,v,a,b,c,d⟩
  have f : z = (pairs i j m:ℂ) • state m := by
    apply lp.ext
    funext n
    rw [count r,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    by_cases e : n = m <;> simp [e,state,ket,lp.single_apply]
  rwa [← f]

end
end Theory.PlaneWave.Sphere
