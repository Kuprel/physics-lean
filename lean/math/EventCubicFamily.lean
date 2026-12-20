import math.EventCubicSafety
import math.EventJoinLimit
import math.EventCubicJoin

/-!
# A continuum of nearby inner zeroes

Select one join, one depth interval and a neighbourhood of the
cubic coefficient on which all the strict tests hold together.
After finding one zero, solve for the coefficient as a continuous
function of the desired squared horizon radius.
-/
namespace Theory.EventGeometry.Spherical.Cubic
noncomputable section
open Real Set Filter Topology

variable (G : Exterior)

def feasible (s d c : ℝ) :=
  ∀ t ∈ Icc 0 (2*d), room G s (G.F s) (G.A s) (G.J s) c t d

theorem choose_join (k : 0 < G.D G.h) {ε : ℝ} (e : 0 < ε) :
    ∃ s d c₀ : ℝ, 0 < d ∧ 2*d < ε ∧ s ∈ Ioo G.h (G.h+d) ∧
      ∀ᶠ c in 𝓝 c₀, feasible G s d c := by
  obtain ⟨s,j,a,b,f,g⟩ := G.joins
  obtain ⟨c₀,m⟩ := limit_test G k
  let L : Filter (ℝ × ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝 c₀ ×ˢ 𝓝 0)
  have u : Tendsto (fun z => z.1) L (𝓝[>] (0:ℝ)) := tendsto_fst
  have v : Tendsto (fun z => z.2) L (𝓝 c₀ ×ˢ 𝓝 (0:ℝ)) := tendsto_snd
  have r := test_limit m (a.comp u) (b.comp u) (f.comp u) (g.comp u)
    (tendsto_fst.comp v) (tendsto_snd.comp v) (u.mono_right nhdsWithin_le_nhds)
  obtain ⟨p,hp,q,hq,y⟩ := eventually_prod_iff.mp r
  obtain ⟨l,hl,w,hw,z⟩ := eventually_prod_iff.mp hq
  obtain ⟨i,o,b₀,subset⟩ := hw.exists_Ioo_subset
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), d < min (ε/2) (o/2) :=
    (gt_mem_nhds (lt_min (by linarith) (by linarith [b₀.2])) : ∀ᶠ d in 𝓝 (0:ℝ),
      d < min (ε/2) (o/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,u₁,u₂⟩ := (eventually_mem_nhdsWithin.and (hp.and h)).exists
  have dd : 0 < d := hd
  obtain ⟨a₁,a₂⟩ := lt_min_iff.mp u₂
  refine ⟨s d,d,c₀,dd,by linarith,j d dd,?_⟩
  filter_upwards [hl] with c c₁
  intro t t₁
  exact y u₁ (z c₁ (subset (show t ∈ Ioo i o from
    ⟨b₀.1.trans_le t₁.1,lt_of_le_of_lt t₁.2 (by linarith only [a₂])⟩)))

variable {G} {s d c : ℝ}

theorem initial_root (u : 0 < d) (v : s ∈ Ioo G.h (G.h+d)) (w : feasible G s d c) :
    ∃ r ∈ Ioo (s-2*d) s, leftF G s c r = 0 := by
  have a := (w 0 ⟨le_rfl,by positivity⟩).2.2.1
  obtain ⟨b,g⟩ := G.near_horizon v
  have k : leftF G s c (s-2*d) < 0 := by
    rw [leftF,sub_sub_cancel,value]
    linarith only [mul_neg_of_pos_of_neg u a,g]
  have h : ContinuousOn (leftF G s c) (Icc (s-2*d) s) :=
    fun _ _ => (differentiableF G s c _).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo (by linarith) h ⟨k,by rwa [matchF]⟩

def fit (G : Exterior) (s x : ℝ) :=
  -(G.F s-G.A s*(s-x)+G.J s*(s-x)^2/2)/(s-x)^3

theorem fit_iff {x : ℝ} (a : x < s) :
    fit G s x = c ↔ leftF G s c x = 0 := by
  rw [fit,div_eq_iff (pow_ne_zero 3 (sub_pos.mpr a).ne'),leftF,value]
  constructor <;> intro h <;> linarith only [h]

theorem vary_root {r : ℝ} (h : r ∈ Ioo (s-2*d) s) (m : leftF G s c r = 0)
    (w : ∀ᶠ l in 𝓝 c, feasible G s d l) :
    ∀ᶠ x in 𝓝 r, x ∈ Ioo (s-2*d) s ∧ feasible G s d (fit G s x) ∧
      leftF G s (fit G s x) x = 0 := by
  have g : ContinuousAt (fit G s) r := by
    have k := (sub_pos.mpr h.2).ne'
    unfold fit
    fun_prop (disch := positivity)
  rw [← (fit_iff h.2).mpr m] at w
  filter_upwards [isOpen_Ioo.eventually_mem h,g.tendsto.eventually w] with x a b
  exact ⟨a,b,(fit_iff a.2).mp rfl⟩

end
end Theory.EventGeometry.Spherical.Cubic
