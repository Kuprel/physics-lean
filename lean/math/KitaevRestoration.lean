import math.KitaevTransport

/-!
# Restoration on a full interval of couplings

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Doublet`, `MatrixElement`, `Site`, `Continuation`, `Restoration`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Supersymmetry forces one common energy on the two-dimensional block -/

section Scalar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {e y d x : A}

theorem scalar_positive (he : IsStarProjection e) (ne : e ≠ 0)
    (single : ∀ u : A, ∃ z : ℂ, e*u*e = z • e)
    (h : 0 ≤ y) (t : e*y*e = y) : y = ‖y‖ • e := by
  obtain ⟨z,hz⟩ := single y
  rw [t] at hz
  have a := congrArg star hz
  rw [(IsSelfAdjoint.of_nonneg h).star_eq, star_smul,ps he,hz] at a
  have w : star z = z := smul_left_injective ℂ ne a.symm
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp w
  rw [Complex.coe_smul] at hz
  have r0 : 0 ≤ r := by
    apply (smul_le_smul_iff_of_pos_right (lt_of_le_of_ne he.nonneg ne.symm)).mp
    rw [zero_smul,← hz]
    exact h
  rw [hz,norm_smul,norm_proj he ne,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]

theorem odd_zero (h : x*d = -(d*x)) (a : e*d = e) (b : d*e = e) :
    e*x*e = 0 := by
  have v : e*x*e = -(e*x*e) := by
    calc
      _ = e*(x*d)*e := by rw [mul_assoc e (x*d),mul_assoc x,b,mul_assoc]
      _ = _ := by rw [h,mul_neg,neg_mul, ← mul_assoc e d,a]
  have u : (2:ℝ) • (e*x*e) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp v.symm
  exact (smul_eq_zero.mp u).resolve_left (by norm_num)

end Scalar

def edge (N : ℕ) [NeZero N] (s : ℝ) := (p N).vac * odd N s * (q N).vac
def level (N : ℕ) [NeZero N] (s : ℝ) := (1/2:ℝ) * ‖edge N s‖^2

theorem level_nonneg : 0 ≤ level N s := by unfold level;positivity

theorem edge_adj (hN : 2 < N) (s : ℝ) :
    star (edge N s) = (q N).vac * odd N s * (p N).vac := by
  rw [edge,star_mul,star_mul,ps (q N).vP_all,ps (p N).vP_all,odd_sa hN,mul_assoc]

theorem odd_block (hN : 2 < N) (s : ℝ) :
    P N * odd N s * P N = edge N s + star (edge N s) := by
  have a : (p N).vac * odd N s * (p N).vac = 0 :=
    odd_zero (odd_parity hN s) PiP.2 PiP.1
  have b : (q N).vac * odd N s * (q N).vac = 0 :=
    odd_zero (d := -parityOp N) (by rw [mul_neg,odd_parity hN,neg_mul])
      (by rw [mul_neg,PiQ.2,neg_neg]) (by rw [neg_mul,PiQ.1,neg_neg])
  rw [edge_adj hN,edge,P,add_mul,add_mul,mul_add,mul_add,a,b,zero_add,add_zero,add_comm]

theorem edge_left (s : ℝ) : (p N).vac * edge N s = edge N s := by
  rw [edge,← mul_assoc,← mul_assoc,pm (p N).vP_all]

theorem edge_right (s : ℝ) : edge N s * (q N).vac = edge N s := by
  rw [edge,mul_assoc,pm (q N).vP_all]

theorem edge_nil (s : ℝ) : edge N s * edge N s = 0 := by
  calc
    _ = edge N s * (q N).vac * ((p N).vac * edge N s) := by rw [edge_left,edge_right]
    _ = 0 := by rw [← mul_assoc,mul_assoc _ (q N).vac,tqp,mul_zero,zero_mul]

theorem edge_sq (hN : 2 < N) (s : ℝ) :
    (edge N s + star (edge N s)) * (edge N s + star (edge N s)) =
      ‖edge N s‖^2 • P N := by
  let v := edge N s
  have a : v * star v = ‖v‖^2 • (p N).vac := by
    have g : star v * (p N).vac = star v := by
      simpa only [ps (p N).vP_all,star_mul] using! congrArg star (edge_left (N := N) s)
    have t : (p N).vac * v = v := edge_left s
    rw [pow_two,← CStarRing.norm_self_mul_star]
    exact scalar_positive (p N).vP_all pne (system (show 1 < N by omega)).fz.single
      (mul_star_self_nonneg _) (by rw [← mul_assoc,t,mul_assoc,g])
  have b : star v * v = ‖v‖^2 • (q N).vac := by
    have g : (q N).vac * star v = star v := by
      simpa only [ps (q N).vP_all,star_mul] using! congrArg star (edge_right (N := N) s)
    have t : v * (q N).vac = v := edge_right s
    rw [pow_two,← CStarRing.norm_star_mul_self]
    exact scalar_positive (q N).vP_all qne (system (show 1 < N by omega)).fx.single
      (star_mul_self_nonneg _) (by rw [← mul_assoc,g,mul_assoc,t])
  have z : v*v=0 := edge_nil s
  change (v+star v)*(v+star v) = ‖v‖^2 • P N
  rw [add_mul,mul_add,mul_add,z,← star_mul,z,star_zero,zero_add,add_zero,a,b,P,smul_add,add_comm]

theorem level_eq (hN : 2 < N) (h : Good N s) :
    moved N s * P N = level N s • P N := by
  have hp := proj (show 1 < N by omega)
  have c : Commute (P N) (odd N s) := separated_commute hp (moved_sa hN _) h.2 h.1
    (odd_sa hN _) (odd_comm hN _)
  have a : odd N s*P N = edge N s + star (edge N s) := by
    rw [← odd_block hN,c.eq, mul_assoc,pm hp]
  rw [moved_sq hN,smul_mul_assoc,show odd N s * odd N s * P N =
    odd N s * P N * (odd N s * P N) by
      rw [← mul_assoc,mul_assoc _ (P N) (odd N s),c.eq,← mul_assoc,mul_assoc _ (P N) (P N),pm hp],
    a,edge_sq hN,smul_smul,level]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Suppression of the matrix element between the two vacua -/

theorem cross (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (h : (system hN).Near (-m:ℤ) (2*m) x) :
    ‖(p N).vac*x*(q N).vac‖ ≤ ‖x‖*(1/2:ℝ)^(m/4) := by
  have u : Commute ((p N).V m m) x := by
    apply Cells.Vcom
    intro i hi hk
    exact (h i (out_after (by omega) (by omega))).1
  have z : (p N).vac * (p N).V m m = (p N).vac :=
    pmL (p N).vP_all ((p N).vP ..) ((p N).vac_le _ _)
  have e : (p N).vac*x*(q N).vac =
      (p N).vac * (x * ((p N).V m m * (q N).vac)) := by
    rw [← mul_assoc x,← u.eq,← mul_assoc,← mul_assoc,z]
  rw [e]
  apply (pn_mul (p N).vP_all _).trans
  have bb : ‖(p N).V m m * (q N).vac‖ ≤ (1/2:ℝ)^(m/4) := by
    change ‖(system hN).p.V m m * (system hN).q.V 0 N‖ ≤ _
    exact (system hN).p_q (i:=m) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left bb (norm_nonneg _))

theorem cross_approx (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (dx : tail (m-1) x ≤ (4*expansion)/weight.w (m-1+1)) (nx : ‖x‖ ≤ 2) :
    ‖(p N).vac*x*(q N).vac‖ ≤ (4*expansion)*scale^14/(m:ℝ)^14 + 4*(1/2:ℝ)^(m/4) := by
  obtain ⟨y,hy,t⟩ := closest (m-1) x
  have dy := t.le.trans (dx.trans (reciprocal_weight (by omega)))
  have ny : ‖y‖ ≤ 4 := by
    linarith [norm_le_norm_sub_add y x, norm_sub_rev x y, tail_norm (m-1) x]
  apply (norm_le_norm_sub_add _ ((p N).vac*y*(q N).vac)).trans
  apply add_le_add
  · rw [← sub_mul,← mul_sub]
    exact (mul_pn _ (q N).vP_all).trans ((pn_mul (p N).vP_all _).trans dy)
  · exact (cross hN hm hn (hy.near hN (by omega))).trans
      (mul_le_mul_of_nonneg_right ny (by positivity))

theorem edge_sum (hN : 2 < N) (s : ℝ) :
    edge N s = -(shift N).S ((p N).vac * adj (U N s) (r N s 0 * parityOp N) * (q N).vac) := by
  have e (x : Register N) : (shift N).S (-x) = -(shift N).S x := by simp [Shift.S]
  rw [adj_mul ((path hN).unit _),adj_fixed ((path hN).unit _) (PiU hN s),
    mul_assoc _ (_ * parityOp N),mul_assoc _ (parityOp N),PiQ.1,mul_neg,mul_neg,e,neg_neg,
    Shift.mul_S _ _ _ (Cells.svac _),Shift.S_mul _ _ _ (Cells.svac _)]
  rw [translate_adj hN,edge,odd,R,mul_assoc]

theorem edge_bound (hN : 2 < N) (hs : s ∈ Icc 0 stepSize)
    {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N) :
    ‖edge N s‖ ≤ (N:ℝ) * ((4*expansion)*scale^14/(m:ℝ)^14 + 4*(1/2:ℝ)^(m/4)) := by
  have z : ‖r N s 0 * parityOp N‖ ≤ 2 := (normR _ Pi_norm).trans (nr (short hs))
  have t := moved_tail hN (narrow hs) (short_speed hs) (offr s) z (m-1)
  rw [edge_sum hN,norm_neg]
  exact ((shift N).S_norm _).trans (mul_le_mul_of_nonneg_left
    (cross_approx (by omega) hm hn t ((adj_norm ((path hN).unit _) _).le.trans z))
    (by positivity))

theorem edge_decay (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (N:ℝ)*‖edge N s‖ ≤ (1/2:ℝ)^24 := by
  let m := N/3
  have hm : 1024 ≤ m := by dsimp [m];omega
  have v : (357913941:ℝ) ≤ m := by
    exact_mod_cast (by dsimp [m]; omega : 357913941 ≤ m)
  have p : 0 < (m:ℝ) := by linarith
  have e : (N:ℝ) ≤ 4*m := by exact_mod_cast (by dsimp [m];omega : N ≤ 4*m)
  have a := edge_bound (show 2 < N by omega) hs hm (by dsimp [m];omega)
  have he : 0 < expansion := by unfold expansion;positivity
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, ← pow_two]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity)).trans
  have b : (m:ℝ)^2 * ((4*expansion)*scale^14/(m:ℝ)^14) ≤ (1/2:ℝ)^31 := by
    have f := pow_le_pow_left₀ (by norm_num) v 12
    field_simp
    norm_num [scale,reach,expansion] at f ⊢
    linarith
  have k := System.poly_exp hm
  linarith

theorem level_small (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    level N s ≤ gap/2 := by
  have n : (16:ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  have a : ‖edge N s‖ ≤ (1/2:ℝ)^26 := by
    linarith [edge_decay hN hs,mul_le_mul_of_nonneg_right n (norm_nonneg (edge N s))]
  rw [level,gap]
  nlinarith [norm_nonneg (edge N s)]

end JW



end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### The correction annihilates both product vacua before summing translates -/

section Sectors
variable {A : Type*} [CStarAlgebra A] {H x : A}

theorem low_comm (h : IsSelfAdjoint H) {u : A} (hu : Commute u H) (hv : Commute u x) :
    Commute u (low H x) := by
  have e : (bracketL u) (low H x) = low H 0 := low_cov _ h fun t => by
    change br u (evolve H t x) = _
    rw [br_eq (evolve_comm h hu hv _),evolve,adj_zero]
  apply sub_eq_zero.mp
  change br u _ = _
  exact e.trans (by simp [low,evolve])

variable {N : ℕ} [NeZero N] [PartialOrder A] [StarOrderedRing A]
    {T : Shift N A} {C : Cells T} {u : ℤ → A}

theorem Frame.kill_site (F : Frame C u) {y : A} (c : Commute C.vac y)
    (h : T.S y * C.vac = 0) : y * C.vac = 0 := by
  have a := F.vac_id y
  rw [mul_assoc,h,mul_zero,c.eq,mul_assoc,pm C.vP_all] at a
  exact (smul_eq_zero.mp a.symm).resolve_left (by exact_mod_cast (NeZero.ne N))

end Sectors

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

/-- Every parameter reached so far has the required block structure. -/
def History (N : ℕ) [NeZero N] (s : ℝ) := ∀ x : ℝ, Good N (max 0 (min x s))

theorem history_iff (hs : 0 ≤ s) : History N s ↔ ∀ x ∈ Icc 0 s, Good N x := by
  constructor
  · intro g x hx
    simpa only [min_eq_left hx.2, max_eq_right hx.1] using g x
  · intro g x
    exact g _ ⟨le_max_left ..,max_le hs (min_le_right ..)⟩

theorem history_closed (hN : 2 < N) : IsClosed {s : ℝ | History N s} := by
  have eq : {s : ℝ | History N s} =
      ⋂ x : ℝ, (fun s => max 0 (min x s)) ⁻¹' {t | Good N t} := by
    ext s
    simp only [History,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [eq]
  apply isClosed_iInter
  intro x
  exact (good_closed hN).preimage (continuous_const.max (continuous_const.min continuous_id))

theorem portion_blocks (hn : 1073741824 ≤ N) (g : Good N s) :
    Commute (P N) (portion N s) ∧ Commute (parityOp N) (portion N s) := by
  have hN : 2 < N := by omega
  have h := (path hN).unit s
  constructor
  · rw [portion,low_adj (Hself hN _) h]
    apply Commute.smul_right
    exact low_split (proj (by omega)) (moved_sa hN _) g.2 g.1 (adj_sa _ (input_sa (size_ok hn) s))
  · have ev : EvenOp (inputH N s) := Taper.local_even (by omega) _ _
    have e := adj_comm h (low_comm (Hself hN s) (PiH hN s) ev)
    rw [adj_fixed h (PiU hN _)] at e
    exact e.smul_right _

theorem correction_comm (hN : 2 < N) (hs : 0 ≤ s) {u : Register N}
    (a : ∀ t ∈ Icc 0 s, Commute u (portion N t)) (c : ℝ) :
    Commute u (errorSite N s c) := by
  have e : Commute u (increment N s) := by
    apply sub_eq_zero.mp
    change (bracketL u) (increment N s) = 0
    rw [increment,← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((portion_cont hN).intervalIntegrable _ _)]
    apply Eq.trans _ (intervalIntegral.integral_zero (a:=0) (b:=s) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact br_eq (a t ht)
  exact ((Commute.one_right u).smul_right _).sub_right e

/-- Separate the two rank-one sectors by their parity eigenvalues.
The shift sum kills each sector, so the compression of one summand vanishes. -/
theorem site_cancellation (hn : 1073741824 ≤ N) (hs : 0 ≤ s) (g : History N s) :
    errorSite N s (level N s) * P N = 0 := by
  have hN : 2 < N := by omega
  let x := errorSite N s (level N s)
  let S := system (show 1 < N by omega)
  have k := (history_iff hs).mp g
  have a : Commute (P N) x :=
    correction_comm hN hs (fun t ht => (portion_blocks hn (k t ht)).1) _
  have b : Commute (parityOp N) x :=
    correction_comm hN hs (fun t ht => (portion_blocks hn (k t ht)).2) _
  have d := b.mul_left a
  have p_id : (p N).vac = (1/2:ℝ) • (P N + parityOp N * P N) := by
    rw [P,mul_add,PiQ.1,PiP.1]
    module
  have q_id : (q N).vac = (1/2:ℝ) • (P N - parityOp N * P N) := by
    rw [P,mul_add,PiQ.1,PiP.1]
    module
  have cp : Commute (p N).vac x := by rw [p_id];exact (a.add_left d).smul_left _
  have cq : Commute (q N).vac x := by rw [q_id];exact (a.sub_left d).smul_left _
  have z : (shift N).S x * P N = 0 := by
    unfold x
    rw [sum_errorSite hN,sub_mul,annihilate hN,smul_mul_assoc,sub_mul,
      level_eq hN (k s (right_mem_Icc.mpr hs)),smul_mul_assoc,one_mul,sub_self,smul_zero,sub_zero]
  have t := S.Zkill z
  have cp' : x * (p N).vac = 0 := S.fz.kill_site cp t.1
  have cq' : x * (q N).vac = 0 := S.fx.kill_site cq t.2
  change x * P N = 0
  rw [P,mul_add,cq',cp',zero_add]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### The continuation argument -/

section Safety
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {p E F : A}

theorem sandwich_smul (hp : IsStarProjection p) (c : ℝ) :
    p*(c • (1:A))*p = c • p := by
  rw [mul_smul_comm,mul_one,smul_mul_assoc,pm hp]

theorem margin (hp : IsStarProjection p) (h : IsSelfAdjoint E) (k : IsSelfAdjoint F)
    (small : p*E*p ≤ (gap/2) • p)
    (large : (23/2*gap) • (1-p) ≤ E)
    (v : ‖F-E‖ ≤ gap/2) : Separated p F := by
  have a := star_right_conjugate_le_conjugate (leR (k.sub h) v) p
  rw [ps hp,sandwich_smul hp,mul_sub,sub_mul] at a
  have b := star_right_conjugate_le_conjugate (leR (h.sub k)
    (by rw [norm_sub_rev];exact v : ‖E-F‖ ≤ gap/2)) (1-p)
  rw [ps hp.one_sub,sandwich_smul hp.one_sub,mul_sub (1-p) E F,sub_mul] at b
  have w := star_right_conjugate_le_conjugate large (1-p)
  rw [ps hp.one_sub,mul_smul_comm,pm hp.one_sub,smul_mul_assoc,pm hp.one_sub] at w
  constructor
  · exact (sub_le_iff_le_add.mp a).trans ((add_le_add le_rfl small).trans_eq
      (by rw [← add_smul,add_halves]))
  · apply le_trans _ (sub_le_comm.mp b)
    rw [le_sub_iff_add_le,← add_smul]
    exact (smul_le_smul_of_nonneg_right (by linarith [gap_pos]) hp.one_sub.nonneg).trans w

end Safety

theorem good_zero (hN : 1073741824 ≤ N) : Good N 0 := by
  have hp := proj (show 1 < N by omega)
  have h := annihilate (show 2 < N by omega)
  have u : P N * H N 0 = 0 := by
    simpa only [star_mul,ps hp,(Hself (show 2 < N by omega) 0).star_eq,star_zero] using
      congrArg star h
  rw [Good,moved_init (by omega)]
  refine ⟨u.trans h.symm, margin hp (Hself (by omega) 0) (Hself (by omega) _) ?_ ?_ ?_⟩
  · rw [u,zero_mul]; exact smul_nonneg (by have := gap_pos; positivity) hp.nonneg
  · exact (smul_le_smul_of_nonneg_right (by norm_num [gap]) hp.one_sub.nonneg).trans
      (reference_long (show 65536 ≤ N by omega))
  · rw [sub_self,norm_zero];have := gap_pos;positivity

theorem improved (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (g : History N s) :
    (23/2*gap) • (1-P N) ≤ moved N s - level N s • (1:Register N) := by
  apply upgraded hN hs (site_cancellation hN hs.1 g)
  rw [abs_of_nonneg level_nonneg]
  exact level_small hN hs

theorem next (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (g : History N s) :
    ∀ᶠ t in 𝓝 s, Separated (P N) (moved N t) := by
  have now := (history_iff hs.1).mp g s (right_mem_Icc.mpr hs.1)
  have hp := proj (show 1 < N by omega)
  have u : P N * moved N s * P N ≤ (gap/2) • P N := by
    rw [now.1.eq,mul_assoc,pm hp,level_eq (by omega) now]
    exact smul_le_smul_of_nonneg_right (level_small hN hs) hp.nonneg
  have h : 2 < N := by omega
  have v := Metric.tendsto_nhds.mp ((moved_cont h).tendsto s)
    (gap/2) (by have := gap_pos; positivity)
  have large := (improved hN hs g).trans (sub_le_self _ (smul_nonneg level_nonneg zero_le_one))
  filter_upwards [v] with t ht
  rw [dist_eq_norm] at ht
  exact margin hp (moved_sa h _) (moved_sa h _) u large ht.le

/-- All earlier points remain admissible as the interval extends to the right. -/
theorem history (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) : History N s := by
  have h : 2 < N := by omega
  have init : History N 0 := by
    intro x
    rw [max_eq_left (min_le_right ..)]
    exact good_zero hN
  suffices Icc 0 stepSize ⊆ {t | History N t} from this hs
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    ((history_closed h).inter isClosed_Icc) init
  rintro a ⟨ga,ha⟩
  have prior := (history_iff ha.1).mp ga
  have now := prior a (right_mem_Icc.mpr ha.1)
  have e : {t | Separated (P N) (moved N t)} ∈ 𝓝[>] a :=
    nhdsWithin_le_nhds (next hN (mem_Icc_of_Ico ha) ga)
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨b,hb,?_⟩
  intro t ht
  apply (history_iff (ha.1.trans ht.1.le)).mpr
  intro x hx
  rcases le_or_gt x a with u|u
  · exact prior x ⟨hx.1,u⟩
  have k := hx.2.trans ht.2
  refine ⟨stable_block h u.le now.1 ?_,sub ⟨u,k⟩⟩
  intro y hy
  rcases hy.1.eq_or_lt with rfl|w
  · exact now.2
  · exact sub ⟨w,hy.2.trans k⟩

theorem good (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) : Good N s :=
  (history_iff hs.1).mp (history hN hs) s (right_mem_Icc.mpr hs.1)

theorem exact_level (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    moved N s * P N = level N s • P N :=
  level_eq (by omega) (good hN hs)

theorem gap_above (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (23/2*gap) • (1-P N) ≤ moved N s - level N s • (1:Register N) :=
  improved hN hs (history hN hs)

/-- A rigorous finite-ring upper bound on the energy in the transported sector. -/
theorem level_rate (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (N:ℝ)^2 * level N s ≤ (1/2:ℝ)^49 := by
  have v := pow_le_pow_left₀ (by positivity) (edge_decay hN hs) 2
  rw [mul_pow] at v
  rw [level]
  linarith

end JW


end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Return to the periodic Hamiltonian and ground energy -/

theorem make_ground {α E : ℝ} {w : Register N} (nw : w ≠ 0)
    (ps : 0 ≤ hamiltonian N α - E • (1 : Register N))
    (act : hamiltonian N α * w = E • w) : ground N α E := by
  have z : ∃ j, w.col j ≠ 0 := by
    by_contra! h
    apply nw
    ext i j
    exact congrFun (h j) i
  obtain ⟨j,hj⟩ := z
  refine ⟨by rw [Complex.coe_smul]; exact nonneg_iff_posSemidef.mp ps,w.col j,hj,?_⟩
  rw [Complex.coe_smul]
  funext i
  exact congrArg (fun x : Register N => x i j) act

theorem exact_ground (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize)
    {α : ℝ} (e : 2*(1+s)*α = 1) : ground N α ((2*α)^2 * level N s) := by
  have h : 2 < N := by omega
  have t := (path h).unit s
  have w : U N s * P N ≠ 0 := by
    intro a
    have k := congrArg (star (U N s) * ·) a
    rw [← mul_assoc,t.1,one_mul,mul_zero] at k
    exact P_ne k
  apply make_ground w
  · have z : 0 ≤ moved N s - level N s • (1:Register N) :=
      (smul_nonneg (by have := gap_pos;positivity)
        (proj (show 1 < N by omega)).one_sub.nonneg).trans (gap_above hN hs)
    have v : 0 ≤ adj (star (U N s)) (moved N s - level N s • (1:Register N)) :=
      star_left_conjugate_nonneg z _
    rw [adj_sub,moved,adj_cancel' t,adj_smul,adj_fixed (adj_star_mem t) (Commute.one_left _)] at v
    rw [ham_rescale h _ _ e,← smul_smul,← smul_sub]
    exact smul_nonneg (by positivity) v
  · have k := congrArg (U N s * ·) (exact_level hN hs)
    rw [moved,adj,← mul_assoc,← mul_assoc,← mul_assoc,t.2,one_mul,mul_smul_comm,mul_assoc] at k
    rw [ham_rescale h _ _ e,smul_mul_assoc,k,smul_smul]

end JW

/-- The width used in the statement of the theorem. -/
def epsilonWidth : ℝ := 1/10^6

/-- Left endpoint of the interval stated in the paper. -/
def upper : ℝ := 1/2 - epsilonWidth

theorem upper_pos : 0 < upper := by norm_num [upper,epsilonWidth]
theorem upper_lt : upper < 1/2 := by norm_num [upper,epsilonWidth]
theorem upper_exact : upper = 1/2 - 1/10^6 := rfl
theorem upper_decimal : upper = 0.499999 := by norm_num [upper,epsilonWidth]

/-- The proof continues to a coupling strictly smaller than the stated endpoint. -/
def pathLeft : ℝ := 1/(2*(1+JW.stepSize))

theorem path_exact : pathLeft = 1/2 - epsilonWidth/(1-epsilonWidth) := by
  norm_num [pathLeft,JW.stepSize,epsilonWidth]

theorem path_pos : 0 < pathLeft := by norm_num [pathLeft,JW.stepSize]

theorem path_lt_upper : pathLeft < upper := by
  norm_num [pathLeft,JW.stepSize,upper,epsilonWidth]

theorem path_lt_half : pathLeft < 1/2 := path_lt_upper.trans upper_lt

variable {α : ℝ}
theorem path_mem (ha : α ∈ Icc pathLeft (1/2:ℝ)) : α ∈ Icc 0 (1/2:ℝ) :=
  ⟨path_pos.le.trans ha.1,ha.2⟩

theorem path_parametrization (ha : α ∈ Icc pathLeft (1/2:ℝ)) :
    ∃ s ∈ Icc 0 JW.stepSize, 2*(1+s)*α = 1 := by
  have p := lt_of_lt_of_le path_pos ha.1
  have a := (div_le_iff₀ (by have := JW.step_pos; positivity)).mp ha.1
  refine ⟨(1-2*α)/(2*α),⟨div_nonneg (by linarith [ha.2]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

/-- On the entire interval the unscaled ring energy decays at least quadratically. -/
theorem path_rate {N : ℕ} [NeZero N] (hN : 1073741824 ≤ N)
    (ha : α ∈ Icc pathLeft (1/2:ℝ)) {E : ℝ} (g : ground N α E) :
    0 ≤ E ∧ (N:ℝ)^2 * E ≤ (1/2:ℝ)^49 := by
  obtain ⟨s,hs,e⟩ := path_parametrization ha
  rw [ground_unique g (JW.exact_ground hN hs e)]
  refine ⟨mul_nonneg (sq_nonneg _) JW.level_nonneg,?_⟩
  have t : (2*α)^2 ≤ 1 := pow_le_one₀ (by linarith [(path_mem ha).1]) (by linarith [ha.2])
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left JW.level_nonneg t)
    (sq_nonneg _)).trans (JW.level_rate hN hs)

/-- Zero limiting density for every α in a nontrivial left neighborhood of 1/2. -/
theorem path_zero (ha : α ∈ Icc pathLeft (1/2:ℝ)) : densityE α = 0 := by
  have v : Tendsto (fun n : ℕ => (1:ℝ) / ((n+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine le_antisymm (le_of_tendsto_of_tendsto (ring_limit (path_mem ha)) v ?_)
    (density_nonneg (path_mem ha))
  filter_upwards [eventually_ge_atTop 1073741824] with n hn
  obtain ⟨e,h⟩ := path_rate (by omega) ha (ring_ground α n)
  have k : (1:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+3 by omega)
  exact div_le_div_of_nonneg_right
    ((le_mul_of_one_le_left e (one_le_pow₀ k)).trans
      (h.trans (by norm_num))) (by positivity)

/-- The limiting statement directly for any target ground-energy sequence. -/
theorem path_restoration (ha : α ∈ Icc pathLeft (1/2:ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, ground (n+3) α (E n)) :
    Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) := by
  have h : E = ringE α := funext fun n => ground_unique (g n) (ring_ground _ _)
  rw [h,← path_zero ha]
  exact ring_limit (path_mem ha)

/-- Restrict the extended path to the interval in the theorem. -/
theorem in_path (ha : α ∈ Icc upper (1/2:ℝ)) : α ∈ Icc pathLeft (1/2:ℝ) :=
  ⟨path_lt_upper.le.trans ha.1,ha.2⟩

theorem upper_mem (ha : α ∈ Icc upper (1/2:ℝ)) : α ∈ Icc 0 (1/2:ℝ) :=
  path_mem (in_path ha)

theorem parametrization (ha : α ∈ Icc upper (1/2:ℝ)) :
    ∃ s ∈ Icc 0 JW.stepSize, 2*(1+s)*α = 1 :=
  path_parametrization (in_path ha)

theorem ring_rate {N : ℕ} [NeZero N] (hN : 1073741824 ≤ N)
    (ha : α ∈ Icc upper (1/2:ℝ)) {E : ℝ} (g : ground N α E) :
    0 ≤ E ∧ (N:ℝ)^2 * E ≤ (1/2:ℝ)^49 :=
  path_rate hN (in_path ha) g

theorem zero_interval (ha : α ∈ Icc upper (1/2:ℝ)) : densityE α = 0 :=
  path_zero (in_path ha)

theorem restoration (ha : α ∈ Icc upper (1/2:ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, ground (n+3) α (E n)) :
    Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) :=
  path_restoration (in_path ha) g

/-- A zero strictly to the left of the displayed cutoff. -/
theorem zero_before_upper :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 - 1/10^6 ∧ densityE α = 0 :=
  ⟨pathLeft,path_pos.le,path_lt_upper,path_zero ⟨le_rfl,path_lt_half.le⟩⟩

theorem first_zero_le :
    ∃ a : ℝ, π/(π+4) ≤ a ∧ a ≤ upper ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a,h,_,z,p⟩ := first_zero
  exact ⟨a,h,le_of_not_gt (fun t => (p upper upper_pos.le t).ne'
    (zero_interval ⟨le_rfl,upper_lt.le⟩)),z,p⟩


end
end Theory.KitaevStrict
