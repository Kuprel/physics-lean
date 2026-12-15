import FromAxioms.FockSteps

/-!
# The finite-particle domain

Use the Hilbert direct sum of the already constructed exchange sectors.
Finite particle number places no bound on how many modes occur in a state.
Both ladders preserve this dense linear subspace.
-/

namespace FromAxioms.FiniteParticles
noncomputable section
open DiagonalEnergy FockSteps
open scoped InnerProductSpace ENNReal

abbrev SumSpace (M : Type*) (ε : ℂ) := lp (fun n => ↥(L M ε n)) 2

variable {M : Type*} {ε : ℂ}

def Cut (N : ℕ) (f : ∀ n, L M ε n) := ∀ n, N < n → f n = 0

def domain (M : Type*) (ε : ℂ) : Submodule ℂ (SumSpace M ε) where
  carrier := {x | ∃ N, Cut N x}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' {x y} hx hy := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j, fun n hn => ?_⟩
    change x n + y n = _
    rw [hi _ (by omega), hj _ (by omega), add_zero]
  smul_mem' c x hx := by
    obtain ⟨i,hi⟩ := hx
    refine ⟨i, fun n hn => ?_⟩
    change c • x n = _
    rw [hi n hn, smul_zero]

abbrev D (M : Type*) (ε : ℂ) := domain M ε

theorem valid {f : ∀ n, L M ε n} (h : ∃ N, Cut N f) : Memℓp f 2 := by
  obtain ⟨N,hN⟩ := h
  apply Memℓp.of_exponent_ge (q := 0) _ (by simp)
  apply memℓp_zero
  exact (Set.finite_Iic N).subset fun n hn => le_of_not_gt (fun h => hn (hN n h))

def pure (n : ℕ) (x : L M ε n) : D M ε :=
  ⟨lp.single (E := fun k => ↥(L M ε k)) 2 n x, n, fun _ hk => lp.single_apply_ne _ _ _ (ne_of_gt hk)⟩

theorem norm_pure (n : ℕ) (x : L M ε n) : ‖pure n x‖ = ‖x‖ :=
  lp.norm_single (E := fun k => ↥(L M ε k)) (by norm_num : (0 : ℝ≥0∞) < 2) n x

theorem dense (M : Type*) (ε : ℂ) : Dense (domain M ε : Set (SumSpace M ε)) := by
  intro f
  exact mem_closure_of_tendsto (lp.hasSum_single (by simp) f)
    (Filter.Eventually.of_forall fun _ => (domain M ε).sum_mem fun n _ => (pure n (f n)).property)

variable (h : Law ε) (v : Space M)

def more (f : D M ε) : ∀ n, L M ε n
  | 0 => 0
  | n+1 => up h v n (f.val n)

def less (f : D M ε) (n : ℕ) := down v ε n (f.val (n+1))

theorem more_finite (f : D M ε) : ∃ N, Cut N (more h v f) := by
  obtain ⟨N,hN⟩ := f.property
  refine ⟨N+1,fun n hn => ?_⟩
  cases n with
  | zero => rfl
  | succ n => rw [more, hN n (by omega), map_zero]

theorem less_finite (f : D M ε) : ∃ N, Cut N (less v f) := by
  obtain ⟨N,hN⟩ := f.property
  refine ⟨N,fun n hn => ?_⟩
  rw [less, hN (n+1) (by omega), map_zero]

def create : Module.End ℂ (D M ε) where
  toFun f := ⟨⟨more h v f,valid (more_finite h v f)⟩,more_finite h v f⟩
  map_add' f g := by
    apply Subtype.ext; apply lp.ext; funext n
    change more h v (f+g) n = more h v f n + more h v g n
    cases n <;> simp [more]
  map_smul' c f := by
    apply Subtype.ext; apply lp.ext; funext n
    change more h v (c • f) n = c • more h v f n
    cases n <;> simp [more]

def annihilate : Module.End ℂ (D M ε) where
  toFun f := ⟨⟨less v f,valid (less_finite v f)⟩,less_finite v f⟩
  map_add' f g := by
    apply Subtype.ext; apply lp.ext; funext n
    exact map_add (down v ε n) (f.val (n+1)) (g.val (n+1))
  map_smul' c f := by
    apply Subtype.ext; apply lp.ext; funext n
    exact map_smul (down v ε n) c (f.val (n+1))

private theorem shift_inner {G : ℕ → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (x y a b : lp G 2)
    (hz : x 0 = 0) (he : ∀ n, ⟪x (n+1), y (n+1)⟫_ℂ = ⟪a n, b n⟫_ℂ) :
    ⟪x,y⟫_ℂ = ⟪a,b⟫_ℂ := by
  have hr := (lp.hasSum_inner (𝕜 := ℂ) x y).summable.tsum_eq_zero_add
  rw [hz, inner_zero_left, zero_add] at hr
  exact hr.trans (tsum_congr he)

theorem adjoint (f g : D M ε) :
    ⟪(create h v f).val, g.val⟫_ℂ = ⟪f.val,(annihilate v g).val⟫_ℂ :=
  shift_inner (create h v f).val g.val f.val (annihilate v g).val rfl
    (fun n => FockSteps.adjoint h v (f.val n) (g.val (n+1)))

end
end FromAxioms.FiniteParticles
