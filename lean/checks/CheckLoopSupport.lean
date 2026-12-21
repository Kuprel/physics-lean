import checks.CheckLoopPaths

/-!
# The three sides of an open path stay inside the chosen half

The last horizontal side may be on the closing wall. Oriented temporal
links are based strictly below it. This distinction is needed for both
site cuts and link cuts.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {l : ℕ+} {i : Axis} {r t T : ℕ} {x : Site l}
attribute [local simp] disp_zero disp_one

theorem space_height (h : i ≠ timeAxis) (x : Site l) (r : ℕ) :
    height (x + disp l i r) = height x := by
  induction r with
  | zero => simp
  | succ k ih => rw [disp_add,disp_one,← add_assoc,time_spatial _ h,ih]

theorem time_height (a : height x = 0) (h : t < l.val) :
    height (x + disp l timeAxis t) = t := by
  have e : x timeAxis = 0 := (ZMod.val_eq_zero _).mp a
  rw [height,disp,unitStep,Pi.add_apply,e,Pi.smul_apply,Pi.single_eq_same,
    zero_add,nsmul_eq_mul,mul_one,ZMod.val_natCast_of_lt h]

theorem horizontal (h : i ≠ timeAxis) (a : height x ≤ T)
    {U V : Configuration g l} (e : EqOn U V (front l T ∪ walls l T)) (m : ℕ) :
    line U x i m = line V x i m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have s := e ((spatial_closed T (x+disp l i k) h).mpr (by rwa [space_height h]))
    rw [line,line,ih,s]

theorem vertical (h : T < l.val) (a : height x = 0)
    {U V : Configuration g l} (e : EqOn U V (front l T ∪ walls l T)) (m : t ≤ T) :
    line U x timeAxis t = line V x timeAxis t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have s := e ((temporal_closed T (x+disp l timeAxis k)).mpr
      (by rw [time_height a (by omega)]; omega))
    rw [line,line,ih (by omega),s]

theorem arch_reads (h : i ≠ timeAxis) (a : T < l.val) (u : t ≤ T)
    {U V : Configuration g l} (e : EqOn U V (front l T ∪ walls l T)) :
    arch U 0 i timeAxis r t = arch V 0 i timeAxis r t := by
  have z : height (0:Site l) = 0 := by simp [height]
  have y : height ((0:Site l)+disp l i r) = 0 := by rw [space_height h,z]
  have k := time_height z (lt_of_le_of_lt u a)
  rw [arch,arch,vertical a z e u,horizontal h (k.le.trans u) e,vertical a y e u]

def archMap (g : GaugeGroup) (l : ℕ+) (i : Axis) (r t : ℕ) :
    C(Configuration g l,g.image) := ⟨fun U => arch U 0 i timeAxis r t,arch_cont _ _ _ _ _⟩

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.space_height
#print axioms WilsonPublicCheck.Creutz.time_height
#print axioms WilsonPublicCheck.Creutz.horizontal
#print axioms WilsonPublicCheck.Creutz.vertical
#print axioms WilsonPublicCheck.Creutz.arch_reads
#print axioms WilsonPublicCheck.Creutz.archMap
