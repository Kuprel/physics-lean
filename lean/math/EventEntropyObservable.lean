import math.EventEntropyLadder
import math.EventEntropyClocks

/-!
# The quarter coefficient with area and gaps read from orbit tables

Use two calibrated circular probes per level and a sequence of
two-sector experiments. Agreement with the wave creation strength
is a comparison between signals. The conclusion concerns both
state counts and directly reconstructed log probability ratios.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

abbrev Survey := ℕ → Tables

def gaps (G : ℝ) (P : Survey) := step (fun n => massOf G (P n))
def wave (G : ℝ) (P : Survey) (n : ℕ) :=
  production G (massOf G (P (n+1))) (gaps G P n)

structure Accepted (G : ℝ) (P : Survey) : Prop where
  gravity : 0 < G
  orbit : ∀ n, ∃ m > 0, Reads (P n) G m
  increasing : ∀ n, 0 < gaps G P n
  far : Tendsto (fun n => massOf G (P n)) atTop atTop
  fine : Tendsto (fun n => gaps G P n/massOf G (P (n+1))) atTop (𝓝 0)

variable {G : ℝ} {P : Survey}

namespace Accepted
variable (v : Accepted G P)
include v

theorem decoded (n : ℕ) : 0 < massOf G (P n) ∧
    areaOf (P n) = 4*π*(2*G*massOf G (P n))^2 := by
  obtain ⟨m,p,u⟩ := v.orbit n
  obtain ⟨a,b⟩ := u.value v.gravity p
  rwa [a,and_iff_right p]

def inferred : Ladder G where
  gravity := v.gravity
  mass n := massOf G (P n)
  pos n := (v.decoded n).1
  grows n := sub_pos.mp (v.increasing n)
  large := v.far
  fine := v.fine

theorem state_count (S : States) (h : S.Agrees (wave G P)) :
    Tendsto (fun n => log (S.count n)/(areaOf (P n)/G)) atTop (𝓝 (1/4)) := by
  apply (S.quarter v.inferred h v.inferred.spectrum).congr
  intro n
  rw [(v.decoded n).2]
  rfl

theorem predicted (S : States) (h : S.Agrees (wave G P)) :
    Tendsto (fun n => (∑ k ∈ Finset.Ico 0 n, log (S.odds k))/(areaOf (P n)/G))
      atTop (𝓝 (1/4)) := by
  have d := (tendsto_const_nhds (x:=S.entropy 0)).div_atTop v.inferred.far
  have b := (v.state_count S h).sub d
  rw [sub_zero] at b
  apply b.congr
  intro n
  rw [S.increments (Nat.zero_le n),(v.decoded n).2,sub_div]
  rfl

end Accepted

theorem obtain_tables (L : Ladder G) :
    ∃ P : Survey, Accepted G P ∧ (∀ n, massOf G (P n) = L.mass n) ∧
      wave G P = L.light := by
  choose P e using fun n => available L.gravity (L.pos n)
  have a (n) := ((e n).value L.gravity (L.pos n)).1
  have b : gaps G P = L.gap := by
    funext n
    simp only [gaps,step,Ladder.gap,a]
  refine ⟨P,⟨L.gravity,fun n => ⟨_,L.pos n,e n⟩,?_,?_,?_⟩,a,?_⟩
  · rw [b]; exact L.gap_pos
  · simp_rw [a]; exact L.large
  · simp_rw [a,b]; exact L.fine
  funext n
  rw [wave,b,a]
  rfl

theorem realized (g : 0 < G) {μ : ℝ} (p : 0 < μ) :
    ∃ (P : Survey) (S : States), Accepted G P ∧
      (∀ n, massOf G (P n)^2 = μ*(n+1:ℝ)) ∧ S.count 0 = 1 ∧
      S.Agrees (wave G P) ∧
      Tendsto (fun n => log (S.count n)/(areaOf (P n)/G)) atTop (𝓝 (1/4)) ∧
      Tendsto (fun n => (∑ k ∈ Finset.Ico 0 n, log (S.odds k))/(areaOf (P n)/G))
        atTop (𝓝 (1/4)) := by
  obtain ⟨P,v,e,l⟩ := obtain_tables (levels g p)
  obtain ⟨S,b,w,_⟩ := example_count g p
  rw [← l] at w
  exact ⟨P,S,v,fun n => by rw [e]; exact level_sq p n,b,w,v.state_count S w,v.predicted S w⟩

end
end Theory.EventGeometry.Entropy
