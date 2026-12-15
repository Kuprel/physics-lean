import FromAxioms.FockLayers

/-!
# Splitting off the first one-particle index

The empty word is the vacuum. Decomposition of every other word into its
first letter and its tail lets us sum without hypotheses on the size of
the one-particle basis.
-/

namespace FromAxioms.FockSlices
noncomputable section
open DiagonalEnergy ExchangeSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {M J : Type*}

theorem square (f : J → ℂ) : Memℓp f 2 ↔ Summable (fun i => ‖f i‖^2) := by
  simpa using (memℓp_gen_iff (f := f) (p := 2) (by norm_num))

theorem mass (x : Space J) : (∑' i, ‖x i‖^2) = ‖x‖^2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x).symm

def join (p : M × List M) := p.1 :: p.2

theorem inj : Function.Injective (join (M := M)) := by
  rintro ⟨i,w⟩ ⟨j,z⟩ h
  simpa [join] using h

theorem missed {E : Type*} [Zero E] {f : List M → E} (h : f [] = 0) :
    ∀ w ∉ Set.range join, f w = 0 := by
  rintro (_ | ⟨i,w⟩) hw
  · exact h
  exact (hw ⟨(i,w),rfl⟩).elim

def slice (x : Full M) (i : M) : Full M :=
  ⟨fun w => x (i::w), (square _).mpr (((square _).mp x.property).comp_injective
    (i := List.cons i) (by intros a b h; simpa using h))⟩

theorem slice_eval (x : Full M) (i : M) (w : List M) : slice x i w = x (i::w) := rfl

theorem slice_sum (x : Full M) : Summable (fun i => ‖slice x i‖^2) ∧
    (∑' i, ‖slice x i‖^2) ≤ ‖x‖^2 := by
  have hs := (square _).mp x.property
  have h := hs.comp_injective inj
  have ht : (fun i => ‖slice x i‖^2) = fun i => ∑' w, ‖x (i::w)‖^2 :=
    funext fun i => (mass (slice x i)).symm
  rw [ht, ← mass x]
  refine ⟨h.prod, ?_⟩
  exact h.tsum_prod.symm.le.trans (h.tsum_le_tsum_of_inj join inj (fun _ _ => sq_nonneg _)
    (fun _ => le_rfl) hs)

theorem slice_inner (x y : Full M) (h : x [] = 0 ∨ y [] = 0) :
    HasSum (fun i => ⟪slice x i, slice y i⟫_ℂ) ⟪x, y⟫_ℂ := by
  have hs := (inj.hasSum_iff (f := fun w => ⟪x w,y w⟫_ℂ) (missed
    (by rcases h with h | h <;> simp [h]))).mpr (lp.hasSum_inner x y)
  exact hs.prod_fiberwise (fun i => lp.hasSum_inner (slice x i) (slice y i))

def front (v : Space M) (f : Full M) : List M → ℂ
  | [] => 0
  | i::w => v i * f w

theorem front_mem (v : Space M) (f : Full M) : Memℓp (front v f) 2 := by
  rw [square, ← inj.summable_iff (missed (by simp [front]))]
  have h := ((square _).mp v.property).mul_of_nonneg ((square _).mp f.property)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  simpa only [Function.comp_def, join, front, norm_mul, mul_pow] using h

def extend (v : Space M) : Full M →ₗ[ℂ] Full M where
  toFun f := ⟨front v f, front_mem v f⟩
  map_add' f g := by
    apply lp.ext
    funext w
    change front v (f + g) w = front v f w + front v g w
    cases w <;> simp [front,mul_add]
  map_smul' c f := by
    apply lp.ext
    funext w
    cases w <;> simp [front,mul_left_comm]

theorem front_slice (v : Space M) (f : Full M) (i : M) :
    slice (extend v f) i = v i • f := by
  apply lp.ext
  rfl

theorem slices_eq (x : Full M) (hx : x [] = 0) : (∑' i, ‖slice x i‖^2) = ‖x‖^2 := by
  have hs := (inj.hasSum_iff (f := fun w => ‖x w‖^2) (missed (by simp [hx]))).mpr
    (show HasSum (fun w => ‖x w‖^2) (‖x‖^2) by
      rw [← mass x]; exact ((square _).mp x.property).hasSum)
  exact (hs.prod_fiberwise (g := fun i => ‖slice x i‖^2)
    (fun i => by rw [← mass (slice x i)]; exact ((square _).mp (slice x i).property).hasSum)).tsum_eq

theorem norm_front (v : Space M) (f : Full M) : ‖extend v f‖ = ‖v‖ * ‖f‖ := by
  have h := slices_eq (extend v f) rfl
  simp only [front_slice, norm_smul, mul_pow, tsum_mul_right, mass v] at h
  nlinarith [norm_nonneg (extend v f), mul_nonneg (norm_nonneg v) (norm_nonneg f)]

def prepend (v : Space M) : Full M →L[ℂ] Full M :=
  (extend v).mkContinuous ‖v‖ (fun x => (norm_front v x).le)

def reduce (v : Space M) : Full M →L[ℂ] Full M := (prepend v).adjoint

theorem reduce_right (v : Space M) (x y : Full M) :
    ⟪x, reduce v y⟫_ℂ = ⟪extend v x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem reduce_left (v : Space M) (x y : Full M) :
    ⟪reduce v x, y⟫_ℂ = ⟪x, extend v y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem reduce_le (v : Space M) (x : Full M) : ‖reduce v x‖ ≤ ‖v‖ * ‖x‖ := by
  apply ((reduce v).le_opNorm x).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [reduce, ContinuousLinearMap.adjoint.norm_map]
  exact (extend v).mkContinuous_norm_le (norm_nonneg _) _

theorem reduce_sum (v : Space M) (x : Full M) (w : List M) :
    HasSum (fun i => conj (v i) * x (i::w)) (reduce v x w) := by
  classical
  have h := slice_inner (extend v (ket w 1)) x (.inl rfl)
  rw [← reduce_right] at h
  simpa only [front_slice, inner_smul_left, ket, lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, slice_eval] using h

theorem reduce_exchange (v : Space M) (x : Full M) {ε : ℂ} (hx : Exchange ε x) :
    Exchange ε (reduce v x) := by
  intro p a b q
  refine (reduce_sum v x _).unique (((reduce_sum v x _).mul_left ε).congr_fun fun i => ?_)
  simp only [← List.cons_append, hx (i::p) a b q, mul_left_comm]

theorem slice_reduce (v : Space M) (x : Full M) {ε : ℂ} (hx : Exchange ε x) (i : M) :
    slice (reduce v x) i = ε • reduce v (slice x i) := by
  apply lp.ext
  funext w
  change reduce v x (i::w) = ε * reduce v (slice x i) w
  refine (reduce_sum v x _).unique (((reduce_sum v (slice x i) w).mul_left ε).congr_fun fun j => ?_)
  have h : x (j::i::w) = ε * x (i::j::w) := hx [] j i w
  rw [h, slice_eval, mul_left_comm]

end
end FromAxioms.FockSlices
