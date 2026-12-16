import FromAxioms.DysonTerms

/-!
# Unitary propagators of norm-continuous Hamiltonians

The proof is in a unital C*-algebra, in particular the bounded
operators on a complex Hilbert space. The norm derivative argument
first gives an isometry. The composition law then supplies its inverse.
-/
namespace FromAxioms.Dyson
noncomputable section
variable {A : Type*} [CStarAlgebra A] {L : ℝ → A}

theorem constant_product {X : ℝ → A} (h : ∀ t, star (L t) = -L t)
    (hd : ∀ t, HasDerivAt X (L t * X t) t) (a t : ℝ) :
    star (X t) * X t = star (X a) * X a := by
  have d (s : ℝ) : HasDerivAt (fun s => star (X s) * X s) 0 s := by
    apply ((hd s).star.mul (hd s)).congr_deriv
    rw [star_mul,h,mul_neg,neg_mul,mul_assoc,neg_add_cancel]
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t a

theorem unique {X Y : ℝ → A} (h : ∀ t, star (L t) = -L t)
    (dx : ∀ t, HasDerivAt X (L t * X t) t) (dy : ∀ t, HasDerivAt Y (L t * Y t) t)
    {a : ℝ} (he : X a = Y a) : X = Y := by
  have d (s : ℝ) : HasDerivAt (X-Y) (L s * (X-Y) s) s := by
    rw [Pi.sub_apply,mul_sub]
    exact (dx s).sub (dy s)
  funext t
  have ht := constant_product h d a t
  rw [Pi.sub_apply _ _ a,he,sub_self,mul_zero] at ht
  have hz := congrArg norm ht
  rw [CStarRing.norm_star_mul_self,norm_zero,mul_self_eq_zero,norm_eq_zero] at hz
  exact sub_eq_zero.mp hz

variable [Nontrivial A]

theorem compose (hc : Continuous L) (h : ∀ t, star (L t) = -L t) (a b t : ℝ) :
    U L b t * U L a b = U L a t := by
  have d (s : ℝ) : HasDerivAt (fun r => U L b r * U L a b)
      (L s * (U L b s * U L a b)) s := by
    rw [← mul_assoc]
    exact (rate b hc s).mul_const _
  exact congrFun (unique h d (rate a hc) (a := b) (by rw [initial b hc,one_mul])) t

theorem is_unitary (hc : Continuous L) (h : ∀ t, star (L t) = -L t) (a t : ℝ) :
    U L a t ∈ unitary A := by
  have he := constant_product h (rate a hc) a t
  rw [initial a hc,star_one,mul_one] at he
  have hi : U L a t * U L t a = 1 := (compose hc h t a t).trans (initial t hc)
  have hh : star (U L a t) = U L t a := by
    calc
      _ = star (U L a t) * (U L a t * U L t a) := by rw [hi,mul_one]
      _ = _ := by rw [← mul_assoc,he,one_mul]
  exact Unitary.mem_iff.mpr ⟨he,hh.symm ▸ hi⟩


theorem backwards (hc : Continuous L) (h : ∀ t, star (L t) = -L t) (a t : ℝ) :
    star (U L a t) = U L t a := by
  have he := (Unitary.mem_iff.mp (is_unitary hc h a t)).1
  have hi := (compose hc h t a t).trans (initial t hc)
  rw [← one_mul (U L t a),← he,mul_assoc,hi,mul_one]

theorem start_rate (hc : Continuous L) (h : ∀ t, star (L t) = -L t) (a t : ℝ) :
    HasDerivAt (fun b => U L b t) (-(U L a t * L a)) a := by
  have he := (rate t hc a).star
  simpa only [star_mul,backwards hc h,h,mul_neg] using he

theorem joint_continuous (hc : Continuous L) (h : ∀ t, star (L t) = -L t) :
    Continuous (fun p : ℝ × ℝ => U L p.1 p.2) := by
  have ht : Continuous (U L 0) :=
    continuous_iff_continuousAt.mpr fun t => (rate 0 hc t).continuousAt
  have ha : Continuous (fun a => U L a 0) :=
    continuous_iff_continuousAt.mpr fun a => (start_rate hc h a 0).continuousAt
  have he : (fun p : ℝ × ℝ => U L p.1 p.2) =
      fun p => U L 0 p.2 * U L p.1 0 := funext fun _ => (compose hc h _ _ _).symm
  rw [he]
  exact (ht.comp continuous_snd).mul (ha.comp continuous_fst)

def generator (H : ℝ → A) (t : ℝ) := -Complex.I • H t

theorem propagator {H : ℝ → A} (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) :
    let V := U (generator H)
    Continuous (fun p : ℝ × ℝ => V p.1 p.2) ∧
    (∀ a, V a a = 1) ∧
    (∀ a t, V a t ∈ unitary A ∧ HasDerivAt (V a) (-Complex.I • (H t * V a t)) t) ∧
    (∀ a b t, V b t * V a b = V a t) ∧
    ∀ a t, HasSum (fun n => term (generator H) a n t) (V a t) ∧
      ∀ k : ℕ, ‖V a t - ∑ n ∈ Finset.range k, term (generator H) a n t‖ ≤
        ∑' n : ℕ, |mass H a t|^(n+k) / (n+k).factorial := by
  have h : Continuous (generator H) := continuous_const.smul hc
  have hs (t : ℝ) : star (generator H t) = -generator H t := by
    simp [generator,(hh t).star_eq]
  refine ⟨joint_continuous h hs,fun a => initial a h,fun a t => ⟨is_unitary h hs a t,?_⟩,
    compose h hs,fun a t => ⟨(series a h t).hasSum,fun k => ?_⟩⟩
  · rw [← smul_mul_assoc]
    exact rate a h t
  · have he : mass (generator H) a t = mass H a t := by simp [mass,generator,norm_smul]
    exact he ▸ tail a h t k


end
end FromAxioms.Dyson
