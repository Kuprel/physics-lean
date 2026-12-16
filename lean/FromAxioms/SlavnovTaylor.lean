import FromAxioms.BRST

/-! ## Covariant gauge fixing, ghost action and external sources -/
namespace FromAxioms.BRST
noncomputable section
variable {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
open Term Generator
variable (M : Model n R) (m : Fin n → ℝ) (α : ℝ)

def total (f : Fin n → Term n) := (List.finRange n).foldr (fun i p => add (f i) p) zero

omit [Algebra ℝ R] in
theorem fold (f : Fin n → Term n) (h : Term n → R) (hz : h zero = 0)
    (ha : ∀ x y, h (add x y) = h x + h y) :
    h (total f) = ∑ i, h (f i) := by
  have e (l : List (Fin n)) : h (l.foldr (fun i p => add (f i) p) zero) =
      (l.map (fun i => h (f i))).sum := by
    induction l with
    | nil => exact hz
    | cons i l ih => simp only [List.foldr_cons,ha,ih,List.map_cons,List.sum_cons]
  rw [total,e,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp

theorem ev_total (f : Fin n → Term n) :
    ev M (total f) = ∑ i, ev M (f i) := fold f _ rfl (fun _ _ => rfl)

theorem s_total (f : Fin n → Term n) :
    ev M (s (total f)) = ∑ i, ev M (s (f i)) :=
  fold f (fun x => ev M (s x)) rfl (fun _ _ => rfl)

def YM : Term n := total fun i => total fun j =>
  scale (m i*m j / 4) (mul (curvature i j) (curvature i j))

def condition : Term n := total fun i => scale (m i) (dx i (atom (A i)))

def fermion : Term n := mul (atom bar) (add (condition m) (scale (α/2) (atom b)))

def sources : Term n :=
  add (total fun i => mul (atom (K i)) (rule (A i))) (mul (atom L) (rule c))

def tree := add (add (YM m) (s (fermion m α))) sources

def FP := - ∑ i, m i • M.d i (cov M i (M.val c))

theorem connection_rule (i : Fin n) : ev M (rule (A i)) = cov M i (M.val c) := by
  simp [rule,cov,sub_eq_add_neg]

theorem gauge_fixing :
    ev M (s (fermion m α)) =
      M.val b * (ev M (condition m) + (α/2) • M.val b) + M.val bar * FP M m := by
  have e : ev M (s (condition m)) = -FP M m := by
    rw [condition,s_total,FP,neg_neg]
    simp only [s,vary,ev,connection_rule]
  simp only [fermion,s,vary,ev,twist,parity,rule,↓reduceIte,smul_zero,add_zero]
  rw [e,neg_mul_neg]

theorem source_invariant : ev M (s sources) = 0 := by
  change ev M (s (total fun i => mul (atom (K i)) (rule (A i)))) +
    ev M (s (mul (atom L) (rule c))) = 0
  rw [s_total]
  have e (a : Generator n) (ha : rule a = zero) (y : Generator n) :
      ev M (s (mul (atom a) (rule y))) = 0 := by
    change ev M (rule a) * ev M (rule y) + ev M (twist (atom a)) * ev M (s (rule y)) = _
    rw [ha,ev,nil_field,zero_mul,mul_zero,add_zero]
  rw [Finset.sum_eq_zero (fun i _ => e (K i) rfl _),e L rfl,add_zero]


variable {T : Type*} [AddCommGroup T] [Module ℝ T] (tr : R →ₗ[ℝ] T)

/-- Only cyclicity past even factors is required of the colour trace. -/
def Cyclic := ∀ p : Term n, twist p = p → ∀ x, tr (ev M p * x) = tr (x * ev M p)

theorem trace_square (h : Cyclic M tr) (i j : Fin n) :
    tr (ev M (s (mul (curvature i j) (curvature i j)))) = 0 := by
  let q := curvature i j
  change tr (ev M (s q) * ev M q + ev M (twist q) * ev M (s q)) = _
  have he : twist q = q := by simp [q,curvature,twist,parity]
  have hv : ev M (s q) = ev M q * M.val c - M.val c * ev M q := covariance M i j
  rw [he,hv,show (ev M q * M.val c - M.val c * ev M q) * ev M q +
    ev M q * (ev M q * M.val c - M.val c * ev M q) =
    ev M q * (ev M q * M.val c) - M.val c * ev M q * ev M q by noncomm_ring]
  rw [map_sub,h q he,mul_assoc (ev M q),h q he,mul_assoc (M.val c),sub_self]

theorem invariant (h : Cyclic M tr) : tr (ev M (s (tree m α))) = 0 := by
  change tr ((ev M (s (YM m)) + ev M (s (s (fermion m α)))) + ev M (s sources)) = _
  rw [nilpotent,source_invariant,add_zero,add_zero,YM,s_total,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [s_total,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  change tr ((m i*m j/4) • ev M (s (mul (curvature i j) (curvature i j)))) = _
  rw [map_smul,trace_square M tr h,smul_zero]


end
end FromAxioms.BRST

/-!
# The tree Slavnov–Taylor functional

External sources are placed on the left. Extract their coefficients from
the action itself. Pair them with the odd field variation, including
b times the antighost derivative. Keeping the derivatives on the
variations avoids a choice of boundary conditions for integrations by
parts. The identity holds before the spacetime integral.
-/
namespace FromAxioms.BRST
noncomputable section
variable {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
open Term Generator
variable (M : Model n R) (m : Fin n → ℝ) (α : ℝ)

def perturb (k : Fin n → R) (l : R) : Model n R :=
  { M with val := fun a => match a with
      | K i => M.val (K i) + k i
      | L => M.val L + l
      | a => M.val a }

theorem source_response (k : Fin n → R) (l : R) :
    ev (perturb M k l) (tree m α) - ev M (tree m α) =
      (∑ i, k i * ev M (rule (A i))) + l * ev M (rule c) := by
  have hy : ev (perturb M k l) (YM m) = ev M (YM m) := by
    simp only [YM,ev_total,ev,curvature,perturb]
  have hg : ev (perturb M k l) (s (fermion m α)) = ev M (s (fermion m α)) := by
    rw [gauge_fixing,gauge_fixing]
    simp only [condition,ev_total,ev,FP,cov,perturb]
  have h (a : Generator n) : ev (perturb M k l) (rule a) = ev M (rule a) := by
    cases a <;> simp [rule,perturb]
  simp only [tree,ev,hy,hg,sources,ev_total,h]
  simp only [perturb,add_mul,Finset.sum_add_distrib]
  abel

def dK (p : Term n) (i : Fin n) := ev (perturb M (Pi.single i 1) 0) p - ev M p
def dL (p : Term n) := ev (perturb M 0 1) p - ev M p

theorem dK_tree (i : Fin n) : dK M (tree m α) i = ev M (rule (A i)) := by
  rw [dK,source_response]
  simp [Pi.single_apply,ite_mul]

theorem dL_tree : dL M (tree m α) = ev M (rule c) := by
  rw [dL,source_response]
  simp

/-- First variation with the odd parameter moved to the far left. -/
def first (v : Generator n → R) : Term n → R
  | zero => 0
  | atom a => v a
  | neg x => -first v x
  | scale r x => r • first v x
  | add x y => first v x + first v y
  | mul x y => first v x * ev M y + ev M (twist x) * first v y
  | dx i x => M.d i (first v x)

theorem first_rule (p : Term n) :
    first M (fun a => ev M (rule a)) p = ev M (s p) := by
  induction p <;> simp_all only [first,s,vary,ev]

/-- The local form of the Zinn–Justin pairing. The A and c components
come from the K and L derivatives. The two sources and b remain fixed. -/
def slavnovDirection (p : Term n) : Generator n → R
  | A i => dK M p i
  | c => dL M p
  | bar => M.val b
  | _ => 0

variable {T : Type*} [AddCommGroup T] [Module ℝ T] (tr : R →ₗ[ℝ] T)

def slavnov (p : Term n) := tr (first M (slavnovDirection M p) p)

theorem tree_identity (h : Cyclic M tr) : slavnov M tr (tree m α) = 0 := by
  have hv : slavnovDirection M (tree m α) = fun a => ev M (rule a) := by
    funext a
    cases a <;> simp only [slavnovDirection,dK_tree,dL_tree] <;> rfl
  rw [slavnov,hv,first_rule,invariant M m α tr h]


end
end FromAxioms.BRST
