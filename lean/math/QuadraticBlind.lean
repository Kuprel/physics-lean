import math.QuadraticPhase
import math.QuadraticIdentification

/-!
# What is invisible with one packet pair

For any one component the extra pair phase can cancel the two leg
phases. Even if the time profile varies freely, this gives the same
vacuum amplitude before and after relabelling.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies Galerkin
open PacketFamily (Act Stationary)
open scoped InnerProductSpace ComplexConjugate

variable {H K E I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {f : Prep I → K} {g : Prep I → E} {t : ℂ} {α : Act I}
  (b : Phase I) (m : Model t x f) {c : ℂ} (d : conj c*c = 1)

theorem Phase.creates (z : Fin 2 → I) (e : c*(b.val (z 0)*b.val (z 1)) = 1) (p : Prep I) :
    create z (b.mark c f) p = b.tag c p • create z f p := by
  rw [create,Phase.mark,b.add_leg,e,one_mul,create]

include m d in
theorem Phase.removes (z : Fin 2 → I) (e : c*(b.val (z 0)*b.val (z 1)) = 1) (p : Prep I) :
    annihilate t (b.relabel x) z (b.mark c f) p = b.tag c p • annihilate t x z f p := by
  have n := b.model c m d
  apply sub_eq_zero.mp
  apply n.total
  intro q
  rw [inner_sub_right,← test _ n.realizes,b.creates z e,Phase.mark,Phase.mark,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    test _ m.realizes,sub_self]

variable [CompleteSpace H] [CompleteSpace K] (h : Stationary α x) (s : b.fixed α)
  (J : Pulse I)

omit [CompleteSpace K] in
include m d in
theorem Phase.term_match (e : ∀ j, c*(b.val (J.legs j 0)*b.val (J.legs j 1)) = 1)
    (r : ℝ) (p : Prep I) :
    insertions ((J.path (b.stationary s h)).legs r) (J.profile.val r)
      t (b.relabel x) (b.mark c f) p =
    b.tag c p • insertions ((J.path h).legs r) (J.profile.val r) t x f p := by
  rw [insertions,insertions,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : c*(b.val ((J.path h).legs r j 0)*b.val ((J.path h).legs r j 1)) = 1 := by
    simp only [Pulse.path,Function.comp_apply,s (-r),e]
  change (J.profile.val r j • create ((J.path h).legs r j) (b.mark c f) p +
    conj (J.profile.val r j) • annihilate t (b.relabel x) ((J.path h).legs r j) (b.mark c f) p) = _
  rw [b.creates _ a,b.removes m d _ a,smul_add,smul_comm _ (b.tag c p),smul_comm (conj _) (b.tag c p)]

theorem Phase.silent_change (e : ∀ j, c*(b.val (J.legs j 0)*b.val (J.legs j 1)) = 1) :
    m.response h J = (b.model c m d).response (b.stationary s h) J := by
  let n := b.model c m d
  let l := b.stationary s h
  let a := -(CompactDrive.covered J.profile).choose
  let ψ := fun r => m.propagator (J.path h) a r (f vac)
  have w : Weak (n.test (J.path l)) ψ := by
    apply (n.weak_iff _).mpr
    intro p r
    change HasDerivAt (fun u => ⟪ψ u,b.tag c p • f p⟫_ℂ)
      (Complex.I * ⟪ψ r,insertions ((J.path (b.stationary s h)).legs r)
        (J.profile.val r) t (b.relabel x) (b.mark c f) p⟫_ℂ) r
    rw [b.term_match m d h s J e,inner_smul_right,mul_left_comm]
    simp only [inner_smul_right]
    exact (m.trace (J.path h) a (f vac) p r).const_mul _
  have i : ψ a = f vac := (m.system _).initial _ _
  have z : Bounded ψ := (m.system _).bounded _ _
  have r : m.scatter h J (f vac) = n.scatter l J (f vac) :=
    congrFun ((n.system _).identify _ w z i) _
  have v : b.mark c f vac = f vac := by rw [Phase.mark,b.empty,one_smul]
  rw [Model.response,Model.response,v,r]

theorem Phase.cancel (w : J.n ≤ 1) :
    ∃ c : ℂ, conj c*c = 1 ∧ ∀ j, c*(b.val (J.legs j 0)*b.val (J.legs j 1)) = 1 := by
  by_cases a : Nonempty (Fin J.n)
  · obtain ⟨j⟩ := a
    let v := b.val (J.legs j 0)*b.val (J.legs j 1)
    have r : conj v*v = 1 := by
      rw [show v = b.val (J.legs j 0)*b.val (J.legs j 1) from rfl,map_mul,
        mul_mul_mul_comm,b.unit,b.unit,one_mul]
    refine ⟨conj v,by rw [starRingEnd_self_apply,mul_comm,r],?_⟩
    intro i
    have h : i = j := Fin.ext (by omega)
    subst i
    exact r
  exact ⟨1,by simp,fun j => (a ⟨j⟩).elim⟩

variable [CompleteSpace E] (n : Model t (b.relabel x) g)

theorem Phase.invisible (w : J.n ≤ 1) :
    m.response h J = n.response (b.stationary s h) J := by
  obtain ⟨c,d,p⟩ := b.cancel J w
  exact (b.silent_change m d h s J p).trans
    (((source_iff_words (b.model c m d) n (b.stationary s h) (b.stationary s h)).mpr
      (gram_words (b.model c m d) n rfl (fun _ _ => rfl))) J)

end
end Theory.QuadraticWords
