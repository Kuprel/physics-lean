import math.SingletFourPoint
import math.UnsolvedTargets

/-!
# A finite-word obstruction to a unitary dictionary

The difference of two ordered vacuum responses is a telescoping sum
of local intertwining defects. Each is tested against the prefix in
one model and the suffix in the other. Their norms give an a posteriori
bound, with no operator norm estimates away from these vectors.

In particular a bulk model with a free four-point response cannot be
exactly dual to a boundary model with the finite-colour Wick response
when the four propagators are nonzero.
-/
namespace Theory.DictionaryDefect
noncomputable section
set_option autoImplicit false
open CyclicDictionary UnsolvedTargets.SingletProbe
open scoped InnerProductSpace

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {A : I → H → H} {B : I → K → K} {j : I → I}

def defect (T : H ≃ₗᵢ[ℂ] K) (A : I → H → H) (B : I → K → K) (i : I) (x : H) :=
  T (A i x) - B i (T x)

/-- The test at each cut uses the adjoint of the entire preceding prefix. -/
def terms (T : H ≃ₗᵢ[ℂ] K) (A : I → H → H) (B : I → K → K)
    (j : I → I) (Ω : H) : K → List I → ℂ
  | _, [] => 0
  | y, i::w => ⟪y,defect T A B i (word A Ω w)⟫_ℂ + terms T A B j Ω (B (j i) y) w

def cost (A : I → H → H) (B : I → K → K) (j : I → I) (Ω : H) : K → List I → ℝ
  | _, [] => 0
  | y, i::w => ‖y‖ * ‖word A Ω w‖ + cost A B j Ω (B (j i) y) w

/-- Only the suffix vectors of the chosen word are tested. -/
def within (T : H ≃ₗᵢ[ℂ] K) (A : I → H → H) (B : I → K → K) (Ω : H)
    (ε : ℝ) : List I → Prop
  | [] => True
  | i::w => ‖defect T A B i (word A Ω w)‖ ≤ ε*‖word A Ω w‖ ∧ within T A B Ω ε w

variable {T : H ≃ₗᵢ[ℂ] K} {ε : ℝ}

theorem telescope (hb : Paired B j) (ht : T Ω = ω) (y : K) (w : List I) :
    ⟪y,T (word A Ω w)⟫_ℂ - ⟪y,word B ω w⟫_ℂ = terms T A B j Ω y w := by
  induction w generalizing y with
  | nil => simp [terms,word,ht]
  | cons i w ih =>
    rw [terms,← ih,defect,inner_sub_right,word,word,hb.right,hb.right]
    abel

theorem identity (hb : Paired B j) (ht : T Ω = ω) (w : List I) :
    response A Ω w - response B ω w = terms T A B j Ω ω w := by
  rw [response,response,← T.inner_map_map Ω (word A Ω w),ht,telescope hb ht]

theorem bound {w : List I} (hw : within T A B Ω ε w) (j : I → I) (y : K) :
    ‖terms T A B j Ω y w‖ ≤ ε * cost A B j Ω y w := by
  induction w generalizing y with
  | nil => simp [terms,cost]
  | cons i w ih =>
    obtain ⟨h,r⟩ := hw
    rw [terms,cost,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih r _))
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left h (norm_nonneg y)).trans_eq (by ring))

theorem response_bound (hb : Paired B j) (ht : T Ω = ω) {w : List I}
    (hw : within T A B Ω ε w) :
    ‖response A Ω w - response B ω w‖ ≤ ε * cost A B j Ω ω w := by
  rw [identity hb ht]
  exact bound hw _ _

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] in
theorem cost_le (ha : ∀ i x, ‖A i x‖ ≤ ‖x‖) (hb : ∀ i y, ‖B i y‖ ≤ ‖y‖)
    (ho : ‖Ω‖ ≤ 1) (hy : ‖ω‖ ≤ 1) (j : I → I) (w : List I) :
    cost A B j Ω ω w ≤ w.length := by
  have k (v : List I) : ‖word A Ω v‖ ≤ 1 := by
    induction v with
    | nil => exact ho
    | cons i v ih => exact (ha i _).trans ih
  induction w generalizing ω with
  | nil => simp [cost]
  | cons i w ih =>
    rw [cost,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ)]
    exact add_le_add (mul_le_one₀ hy (norm_nonneg _) (k w)) (ih ((hb _ ω).trans hy))

theorem four_point_lower {D : ℕ} (hD : 0 < D) {G : Propagator} {w : List I}
    (bulk : response A Ω w = free G) (boundary : response B ω w = wick D G)
    (hb : Paired B j) (ht : T Ω = ω) (hw : within T A B Ω ε w) :
    4/(D:ℝ)*‖cross G‖ ≤ ε * cost A B j Ω ω w := by
  have b := response_bound hb ht hw
  rw [bulk,boundary,norm_sub_rev,SingletFour.coefficient hD,norm_mul,norm_div] at b
  simpa using b

theorem four_contractions {D : ℕ} (hD : 0 < D) {G : Propagator} {w : List I}
    (bulk : response A Ω w = free G) (boundary : response B ω w = wick D G)
    (len : w.length = 4) (ha : ∀ i x, ‖A i x‖ ≤ ‖x‖) (hb : ∀ i y, ‖B i y‖ ≤ ‖y‖)
    (ho : ‖Ω‖ ≤ 1) (pair : Paired B j) (ht : T Ω = ω) (he : 0 ≤ ε)
    (hw : within T A B Ω ε w) : ‖cross G‖/(D:ℝ) ≤ ε := by
  have hy : ‖ω‖ ≤ 1 := by rw [← ht,T.norm_map]; exact ho
  have b := (four_point_lower hD bulk boundary pair ht hw).trans
    (mul_le_mul_of_nonneg_left (cost_le ha hb ho hy j w) he)
  rw [len,Nat.cast_ofNat,div_mul_eq_mul_div, mul_div_assoc] at b
  linarith

section Exact
variable {Obs Src : Type} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Ω : H} {ω : K} {U : ℝ → H → H} {V : ℝ → K → K}
  {A : Obs → H → H} {B : Obs → K → K} {Z W : Src → ℂ}

theorem required {D : ℕ} (hD : 0 < D) {G : Propagator} {w : List (ℝ ⊕ Obs)}
    (boundary : response (act V B) ω w = wick D G)
    (dual : UnsolvedTargets.duality Ω ω U V A B Z W) :
    response (act U A) Ω w - free G = 4/(D:ℂ)*cross G := by
  obtain ⟨T,hT⟩ := Duality.dictionary dual
  rw [hT.responses w,boundary,SingletFour.coefficient hD]

theorem obstruction {D : ℕ} (hD : 0 < D) {G : Propagator} {w : List (ℝ ⊕ Obs)}
    (bulk : response (act U A) Ω w = free G)
    (boundary : response (act V B) ω w = wick D G) (hc : cross G ≠ 0) :
    ¬UnsolvedTargets.duality Ω ω U V A B Z W := by
  intro dual
  have k := required hD boundary dual
  rw [bulk,sub_self] at k
  exact mul_ne_zero (div_ne_zero (by norm_num) (by exact_mod_cast hD.ne')) hc k.symm

end Exact
end
end Theory.DictionaryDefect
