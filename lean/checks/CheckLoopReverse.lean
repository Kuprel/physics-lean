import checks.CheckLoopPaths

/-!
# Cutting a Wilson rectangle at a site or through a row of links

For a link cut the cut links must be identity matrices. The lower
rectangle is read by a reflected upper path, with its end links
reversed, so the statement applies to noncommuting matrices.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l)
  {i : Axis} (r m n c : ℕ)
attribute [local simp] disp_zero disp_one

def lower (c : ℕ) (x : Site l) := timeMirror x - disp l timeAxis c

def flip (c : ℕ) (g : GaugeGroup) (l : ℕ+) :=
  (reversal g l).comp (shifted g (-disp l timeAxis c))

theorem flip_space (h : i ≠ timeAxis) :
    flip c g l U (x,i) = U (lower c x,i) := by
  simp only [flip,ContinuousMap.comp_apply,reversal,ContinuousMap.coe_mk,timeMirrorLinks,ite_eq_right h,
    shifted,slide,Equiv.coe_fn_mk,lower,sub_eq_add_neg]

theorem flip_time :
    flip c g l U (x,timeAxis) = (U (lower c x - unitStep l timeAxis,timeAxis))⁻¹ := by
  simp only [flip,ContinuousMap.comp_apply,reversal,ContinuousMap.coe_mk,timeMirrorLinks,ite_true,
    shifted,slide,Equiv.coe_fn_mk,lower,single_site]
  rw [← sub_eq_add_neg,sub_right_comm]

theorem lower_space (h : i ≠ timeAxis) :
    lower c (x+disp l i r) = lower c x + disp l i r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [disp_add,disp_one,← add_assoc,← add_assoc,← ih]
    unfold lower
    rw [spatial _ h,add_sub_right_comm]

theorem lower_time :
    lower c (x+disp l timeAxis n) = lower c x - disp l timeAxis n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [disp_add,disp_one,← add_assoc,← sub_sub,← ih]
    unfold lower
    rw [forward,sub_right_comm]

theorem lower_origin : lower c (0:Site l) = -disp l timeAxis c := by
  have h : timeMirror (0:Site l) = 0 := by ext; simp [timeMirror]
  rw [lower,h,zero_sub]

theorem across (h : i ≠ timeAxis) :
    line (flip c g l U) x i r = line U (lower c x) i r := by
  induction r with
  | zero => rfl
  | succ k ih => rw [line,line,ih,flip_space _ _ _ h,lower_space _ _ _ h]

theorem descending :
    line (flip c g l U) x timeAxis m =
      (line U (lower c x-disp l timeAxis m) timeAxis m)⁻¹ := by
  induction m with
  | zero => simp [line]
  | succ k ih =>
    rw [line,ih,flip_time,lower_time,← mul_inv_rev,disp_add,disp_one,← sub_sub]
    rw [show k+1 = 1+k by omega,line_add,line_one,disp_one,sub_add_cancel]

theorem arch_back (h : i ≠ timeAxis) :
    let y := -disp l timeAxis c - disp l timeAxis m
    arch (flip c g l U) 0 i timeAxis r m =
      (line U y timeAxis m)⁻¹ * (line U y i r * line U (y + disp l i r) timeAxis m) := by
  dsimp only
  rw [arch,descending,across _ _ _ _ h,descending,lower_time,lower_space _ _ _ h,lower_origin,
    inv_inv,add_sub_right_comm]

theorem arch_split :
    arch U x i timeAxis r (m+n) =
      line U x timeAxis m *
        (arch U (x+disp l timeAxis m) i timeAxis r n *
          (line U (x+disp l i r) timeAxis m)⁻¹) := by
  simp only [arch,line_add,disp_add,← add_assoc,add_right_comm x (disp l i r) (disp l timeAxis m),
    mul_inv_rev,mul_assoc]

theorem stitch (h : i ≠ timeAxis)
    (a : arch U (-disp l timeAxis c) i timeAxis r (c+n) = arch U 0 i timeAxis r n) :
    (colour g).trace (arch U 0 i timeAxis r n * (arch (flip c g l U) 0 i timeAxis r m)⁻¹) =
      rectangle U (-disp l timeAxis c - disp l timeAxis m) i timeAxis r (m+(c+n)) := by
  rw [arch_back U r m c h,rectangle,arch_split,sub_add_cancel,a]
  simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [(colour g).cyclic (line U _ timeAxis m)]
  simp only [mul_assoc]

theorem site_stitch (h : i ≠ timeAxis) :
    (colour g).trace (arch U 0 i timeAxis r n * (arch (timeMirrorLinks U) 0 i timeAxis r m)⁻¹) =
      rectangle U (-disp l timeAxis m) i timeAxis r (m+n) := by
  have z : flip 0 g l U = timeMirrorLinks U := by
    have q : shifted g (0:Site l) U = U := by
      funext a; simp [shifted,slide]
    simp only [flip,ContinuousMap.comp_apply,disp_zero,neg_zero,q,reversal,ContinuousMap.coe_mk]
  simpa only [z,disp_zero,neg_zero,zero_sub,zero_add] using stitch U r m n 0 h (by simp)

theorem link_stitch (h : i ≠ timeAxis)
    (a : U (-unitStep l timeAxis,timeAxis) = 1)
    (b : U (-unitStep l timeAxis+disp l i r,timeAxis) = 1) :
    (colour g).trace (arch U 0 i timeAxis r n * (arch (flip 1 g l U) 0 i timeAxis r m)⁻¹) =
      rectangle U (-unitStep l timeAxis - disp l timeAxis m) i timeAxis r (m+(1+n)) := by
  rw [← disp_one]
  apply stitch U r m n 1 h
  rw [arch_split]
  simp [line_one,a,b]

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.lower
#print axioms WilsonPublicCheck.Creutz.flip
#print axioms WilsonPublicCheck.Creutz.flip_space
#print axioms WilsonPublicCheck.Creutz.flip_time
#print axioms WilsonPublicCheck.Creutz.lower_space
#print axioms WilsonPublicCheck.Creutz.lower_time
#print axioms WilsonPublicCheck.Creutz.lower_origin
#print axioms WilsonPublicCheck.Creutz.across
#print axioms WilsonPublicCheck.Creutz.descending
#print axioms WilsonPublicCheck.Creutz.arch_back
#print axioms WilsonPublicCheck.Creutz.arch_split
#print axioms WilsonPublicCheck.Creutz.stitch
#print axioms WilsonPublicCheck.Creutz.site_stitch
#print axioms WilsonPublicCheck.Creutz.link_stitch
