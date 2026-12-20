import math.EventTorusTable

/-!
# Local charts for the compact example

The stereographic charts miss the antipodes. At each event one such
chart works on a neighborhood, and every profile is smooth in it.
-/

namespace Theory.EventGeometry.Torus
noncomputable section
open Filter Topology Set
open scoped ContDiff

def coords (p x : Events) : Readings 4 := fun i => project (p i) (x i)
def write (p : Events) (v : Readings 4) : Events := fun i => rotate (p i) (v i)
def Good (p x : Events) := ∀ i, 1 + dot (p i) (x i) ≠ 0

@[simp] theorem center (p : Events) : coords p p = 0 := by
  ext i
  simp [coords,project]

theorem good (p : Events) : Good p p := by intro i; simp

theorem good_near {p q : Events} (m : Good p q) : ∀ᶠ x in near D q, Good p x := by
  rw [near,topology_eq]
  apply eventually_all.mpr
  intro i
  exact (show Continuous (fun x : Events => 1+dot (p i) (x i)) from by
    unfold dot; fun_prop).continuousAt.eventually_ne (m i)

theorem left {p x : Events} (h : Good p x) : write p (coords p x) = x :=
  funext fun i => rotate_project _ _ (h i)

theorem right (p : Events) (v : Readings 4) : coords p (write p v) = v :=
  funext fun _ => project_rotate _ _

theorem smooth {p q : Events} (m : Good p q) : SmoothAt D q (coords p) := by
  intro X _ _ c x e h
  apply contDiffAt_pi.mpr
  intro i
  obtain ⟨a,b⟩ := plots h i
  have z : 1+dot (p i) (c x i) ≠ 0 := by rw [e]; exact m i
  exact ((contDiffAt_const.mul b).sub (contDiffAt_const.mul a)).div
    (contDiffAt_const.add ((contDiffAt_const.mul a).add (contDiffAt_const.mul b))) z

theorem continuous {p q : Events} (m : Good p q) :
    Tendsto (coords p) (near D q) (𝓝 (coords p q)) := by
  rw [near,topology_eq]
  apply tendsto_pi_nhds.mpr
  intro i
  have a : Continuous (fun x : Events => det (p i) (x i)) := by unfold det; fun_prop
  have b : Continuous (fun x : Events => 1 + dot (p i) (x i)) := by unfold dot; fun_prop
  exact a.continuousAt.div b.continuousAt (m i)

theorem plot (p : Events) (v : Readings 4) : Plot D (write p) v := by
  intro a
  simp_rw [eval]
  apply ContDiffAt.sum
  intro i _
  have d : 1 + (v i)^2 ≠ 0 := (denom _).ne'
  simp only [chord,write,rotate,cosPart,sinPart]
  fun_prop (disch := exact d)

theorem joint (p : Events) : Joint D p := by
  intro X _ _ c w x _ _ s t
  simp_rw [eval]
  apply ContDiffAt.sum
  intro i _
  obtain ⟨a,b⟩ := plots s i
  obtain ⟨u,v⟩ := plots t i
  exact (contDiffAt_const.mul (((a.sub u).pow 2).add ((b.sub v).pow 2))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))

def chart {p q : Events} (m : Good p q) : Patch D q (Readings 4) where
  read := coords p
  write := write p
  smooth := smooth m
  continuous := continuous m
  plot := plot p _
  left := (good_near m).mono fun _ h => left h
  right := Eventually.of_forall (right p)

theorem covered : Covered D (Readings 4) := by
  intro p
  have a : ∀ᶠ q in near D p, LocalTest D q (coords p) :=
    (good_near (good p)).mono fun _ m => (chart m).localTest
  obtain ⟨U,h,_⟩ := Region.of_local a
  exact ⟨U,h⟩

end
end Theory.EventGeometry.Torus
