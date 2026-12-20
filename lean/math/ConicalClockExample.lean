import math.ConicalClockEntropy
import math.ConicalSimilarity
import math.ConicalExactExample

/-!
# Predicting a fourth clock before counting any states
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle.Exact (level)

def sites : Sites := ⟨32,40,48,by norm_num,by norm_num,by norm_num⟩
def data : Data := ⟨2/107,5/773,1/316⟩

theorem origin : outer 48 16 4 1 = 24 := by
  rw [outer,chiral,chiral,show 12*(4:ℝ)/↑(48:ℕ) = 1 by norm_num,
    show 12*(1:ℝ)/↑(48:ℕ) = (1/2)^2 by norm_num,sqrt_one,sqrt_sq (by norm_num)]
  norm_num

theorem outside : outer 48 16 4 1 < sites.a := by rw [origin]; norm_num [sites]

theorem observed : survey sites 48 16 4 1 1 = data := by
  have h := exterior (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16)
    (by norm_num : (0:ℝ) < 4) one_pos outside
  have f (x : ℝ) (d : 0 < rate 16 (massDatum 48 4 1) (fluxDatum 48 16 4 1) x) :
      signal 16 (massDatum 48 4 1) (fluxDatum 48 16 4 1) 1 x =
        (1+x*lapse 16 (massDatum 48 4 1) (fluxDatum 48 16 4 1) x)⁻¹ := by
    rw [signal,probability,one_mul,sq_sqrt d.le,stationary]
  rw [survey,record,triple,f _ h.1,f _ h.2.1,f _ h.2.2]
  norm_num [sites,data,lapse,profile,massDatum,fluxDatum]

theorem fourth_clock :
    forecast sites data 64 = 4/3469 ∧
    signal 16 (massDatum 48 4 1) (fluxDatum 48 16 4 1) 1 64 = 4/3469 := by
  have b : forecast sites data 64 = 4/3469 := by
    norm_num [sites,data,forecast,model,leading,middle,trailing,slope,encode]
  refine ⟨b,?_⟩
  have h := exterior (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16)
    (by norm_num : (0:ℝ) < 4) one_pos outside
  have d := runs (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16) (by norm_num : (0:ℝ) < 4)
    one_pos (by rw [origin]; norm_num : outer 48 16 4 1 < 64)
  rw [← fourth h 1 (by norm_num) d]
  exact (congrArg (fun w => forecast sites w 64) observed).trans b

theorem calibrated :
    duration sites 16 data = 1 ∧ parameter sites 16 data = 5/2 ∧
      electricSq sites 16 data = 144 ∧ inferred sites 16 data = 24 ∧
      inferredArea sites 16 data = 6144*π := by
  have r := boundary (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16)
    (by norm_num : (0:ℝ) < 4) one_pos outside one_pos
  rw [observed,origin] at r
  rw [inferredArea,r]
  norm_num [duration,parameter,electricSq,leading,middle,trailing,slope,encode,sites,data,
    sectionScale]
  ring

def stations (s : ℕ) : Sites :=
  if h : 0 < (s:ℝ) then enlarge sites s h else sites

theorem scaled {s : ℕ} (hs : 0 < s) :
    outer 48 16 ((s:ℝ)^2*4) (s^2*1) < (stations s).a ∧
    survey (stations s) 48 16 ((s:ℝ)^2*4) (s^2*1) (1/√((s:ℝ)^3)) = data := by
  have h : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [stations,dif_pos h,scale_outer h,scale_survey h,observed]
  exact ⟨mul_lt_mul_of_pos_left outside h,rfl⟩

theorem runs_all :
    Generates 48 16 stations (fun _ => data) (fun s => s^2*4+1) (fun s => s^2*1+1) := by
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h (x : ℕ) : level 48 (fun j => j^2*x+1) s = (s:ℝ)^2*x := by
    unfold level
    push_cast
    ring
  rw [h,h]
  push_cast
  exact ⟨(scaled hs).1,_,by positivity,(scaled hs).2⟩

theorem clock_quarter :
    Tendsto (fun s => ratio (stations s) 48 16 data) atTop (𝓝 (1/4)) :=
  quarter (by decide) (by norm_num) (ThermalCircle.Exact.integral 4 1)
    (ThermalCircle.Exact.integral 1 1) (by norm_num) (by norm_num) runs_all

theorem area_at_scale {s : ℕ} (hs : 0 < s) :
    inferredArea (stations s) 16 data = 6144*π*s := by
  have a : 0 < (s:ℝ) := by exact_mod_cast hs
  have h := same_probabilities a (by decide : 0 < 48) (by norm_num : (0:ℝ) < 16)
    (by norm_num : (0:ℝ) < 4) one_pos sites outside 1 one_pos
  dsimp only at h
  rw [observed,calibrated.2.2.2.2] at h
  rw [stations,dif_pos a,h,mul_comm]

theorem twice_as_many {s : ℕ} (hs : 0 < s) :
    (possible (stations s) 48 16 data).Finite ∧
    (possible (stations s) 48 16 data).ncard = 2*(Example.same s).ncard := by
  have z : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn : 0 < 48 := by decide
  have hl : (0:ℝ) < 16 := by norm_num
  have a : states 48 16 ((s:ℝ)^2*4) (s^2*1) = Example.same s := by
    ext u
    rw [states_iff hn hl,Example.precise,mul_one]
  have f := (Example.cardinal s).1
  rw [← a] at f
  have h := multiplicity hn hl (by positivity) (by positivity) (scaled hs).1
    (by positivity : 0 < 1/√((s:ℝ)^3)) f
  dsimp only at h
  rw [(scaled hs).2,if_neg (by nlinarith),a] at h
  exact h

end
end Theory.ThermalSphere.Clocks
