import math.TorusIndex
import math.MeasureWard
import math.ChargeTests

/-!
# Chiral transport on a closed array of cells

A transverse magnetic torus supplies the two chiral kernels. The
longitudinal levels move through zero under a change of holonomy.
A crossing carries its electric charge and a normalized spatial
profile. For each chirality and each level the profile can differ.
The local electric flux is arbitrary. Only arbitrarily large compatible
fluxes are required, so charges with a common denominator can be tested.

This is a compact probe model. Its inputs are the chiral mode equation,
longitudinal dispersion, charges, normalization and a local Gauss law.
The calculation requires no determinant invariance or curved probe.
-/
namespace Theory.FluxPump
open Filter Topology Charges AnomalyTraces ChargeTests ChiralMeasure
noncomputable section

def flux (n : ℕ) (q : ℝ) : ℤ :=
  if q < 0 then -(band n q : ℤ) else band n q

def levels (n : ℕ) (q : ℝ) := Finset.Icc 1 (band n q)

/-- Exactly the strictly positive levels that have reached or passed
zero, with the longitudinal coordinate oriented along the shift. -/
theorem crossing (n : ℕ) (q : ℝ) (m : ℕ) :
    m ∈ levels n q ↔ 0 < m ∧ (m:ℝ) - area n * |q| ≤ 0 := by
  have ha : 0 ≤ area n * |q| := by unfold area; positivity
  rw [levels,Finset.mem_Icc,band,Nat.le_floor_iff ha,sub_nonpos]
  rfl

def rank (n : ℕ) (d : ℤ) := Module.finrank ℂ (TorusIndex.space (area n) d)

theorem difference (n : ℕ) (d : ℤ) :
    (rank n d : ℝ) - rank n (-d) = (d:ℝ) := by
  have h := TorusIndex.index_eq (show 0 < area n by unfold area; positivity) d
  unfold TorusIndex.index at h
  unfold rank
  exact_mod_cast h

variable {C : Type} [Fintype C]

structure Profile (C : Type) [Fintype C] where
  ρ : ℝ → ℤ → ℕ → ℕ → C → ℝ
  positive : ∀ q d i j x, 0 ≤ ρ q d i j x
  norm : ∀ q d i j, ∑ x, ρ q d i j x = 1

variable (P : Profile C)

def population (n : ℕ) (q : ℝ) (d : ℤ) (x : C) :=
  ∑ i ∈ Finset.range (rank n d), ∑ m ∈ levels n q, P.ρ q d i m x

theorem count (n : ℕ) (q : ℝ) (d : ℤ) :
    ∑ x, population P n q d x = (rank n d:ℝ) * band n q := by
  unfold population
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := levels n q),P.norm]
  simp [levels,Nat.card_Icc]

def transfer (n : ℕ) (q : ℝ) (x : C) :=
  let d := flux n q
  q * (if q < 0 then (-1:ℝ) else 1) * (population P n q d x - population P n q (-d) x)

/-- The two sign reversals for negative charge are independent.
One interchanges the transverse chiralities and the other reverses
the longitudinal motion. -/
theorem total (n : ℕ) (q : ℝ) : ∑ x, transfer P n q x = q * (band n q:ℝ)^2 := by
  unfold transfer
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,count,count,← sub_mul,difference]
  by_cases h : q < 0 <;> simp only [flux,h,ite_true,ite_false,Int.cast_neg,Int.cast_natCast] <;> ring

def matter (l : List Kind) (n : ℕ) (a u : ℝ) (x : C) :=
  (l.map fun k => weights k (fun q => transfer P n q x) a 0 u 1).sum

private theorem collect (k : Kind) (n : ℕ) (a u : ℝ) :
    (∑ x, weights k (fun q => transfer P n q x) a 0 u 1) / area n ^ 2 =
      weights k (density MeasureWard.flat n) a 0 u 1 := by
  unfold weights
  simp only [density,MeasureWard.flat,ChiralRegulator.index,Nat.cast_zero,sub_zero,add_zero]
  split_ifs <;> simp only [← Finset.mul_sum,Finset.sum_add_distrib,total,div_pow] <;> ring

theorem net (l : List Kind) (n : ℕ) (a u : ℝ) :
    (∑ x, matter P l n a u x) / area n ^ 2 =
      (l.map fun k => weights k (density MeasureWard.flat n) a 0 u 1).sum := by
  induction l with
  | nil => simp [matter]
  | cons k l ih =>
    unfold matter at *
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,add_div,ih,collect]

/-- The directed electric flux through the faces of a cell. Pairs of
nonadjacent cells may be assigned zero. There is no exterior boundary. -/
def divergence (E : C → C → ℝ) (x : C) := ∑ y, (E x y - E y x)

theorem closed (E : C → C → ℝ) : ∑ x, divergence E x = 0 := by
  simp only [divergence,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,sub_self]

/-- A probe exists when the change in the electric flux satisfies
Gauss' law at each cell. Both the array and the profiles may vary. -/
def admits (l : List Kind) (a u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : Profile (Fin (m+1))) (E : Fin (m+1) → Fin (m+1) → ℝ),
    ∀ x, divergence E x = matter P l n a u x

theorem necessary {l : List Kind} {a u : ℝ} (h : admits l a u) :
    anomaly l a 0 u 1 0 = 0 := by
  have hk (k : Kind) :
      Tendsto (fun n => weights k (density MeasureWard.flat n) a 0 u 1) atTop
        (𝓝 (weights k (fun q => q^3 + 0*q) a 0 u 1)) := by
    have ht (q : ℝ) := density_limit MeasureWard.flat q
    simp only [MeasureWard.flat,ChiralRegulator.index,Nat.cast_zero,sub_zero] at ht
    unfold weights
    split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add | exact ht _
  have ht (L : List Kind) :
      Tendsto (fun n => (L.map fun k => weights k (density MeasureWard.flat n) a 0 u 1).sum)
        atTop (𝓝 (anomaly L a 0 u 1 0)) := by
    induction L with
    | nil => exact tendsto_const_nhds
    | cons k l ih => exact (hk k).add ih
  apply tendsto_nhds_unique_of_frequently_eq (ht l) tendsto_const_nhds
  apply h.mono
  rintro n ⟨m,Q,E,he⟩
  rw [← net Q l n a u,← funext he,closed,zero_div]

theorem separate {l : List Kind} (hl : Allowed l) (a u : ℝ) (hz : anomaly l a 0 u 1 0 = 0) :
    6*a^2 * strongSum l + 6*u^2 * weakSum l + cubicSum l = 0 := by
  have pure : anomaly l a 0 u 0 0 = 0 := by
    have hc (k : Kind) : weights k (fun q => q^3 + 0*q) a 0 u 0 = 0 := by
      unfold weights
      split_ifs <;> ring
    simp only [anomaly,hc]
    simp
  rw [polynomial _ hl,pure] at hz
  linear_combination hz

theorem copies {m : ℕ} (hm : 0 < m) {l : List Kind} {a u : ℝ}
    (h : admits (ChargeTests.copies m l) a u) : anomaly l a 0 u 1 0 = 0 := by
  have hh := necessary h
  unfold anomaly ChargeTests.copies at hh
  rw [List.map_flatten,List.map_replicate,List.sum_flatten,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

/-- In the specified family the weak and cubic tests force the
gravitational sum as well. No separate gravitational index is needed. -/
theorem gauge_anomaly_cancellation {q e : ℝ} {m : ℕ} (hm : 0 < m)
    (h₀ : admits (ChargeTests.copies m (family q e)) 0 0)
    (h₁ : admits (ChargeTests.copies m (family q e)) 0 1) :
    Consistent (family q e) := by
  have h (u : ℝ) (test : admits (ChargeTests.copies m (family q e)) 0 u) :
      6*u^2 * weakSum (family q e) + cubicSum (family q e) = 0 := by
    simpa using separate (allowed q e) 0 u (copies hm test)
  have hc : cubicSum (family q e) = 0 := by simpa using h 0 h₀
  have hw : weakSum (family q e) = 0 := by linarith [h 1 h₁]
  refine ⟨strongSum_family q e,hw,?_,hc⟩
  rw [gravitySum_family]
  rw [weakSum_family] at hw
  rw [cubicSum_family,hw] at hc
  exact (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp (by linarith)

/-- Charge balance is also sufficient on a connected array with a
central cell. Flux can be routed through that cell from every other
cell. This works for any normalized profiles. -/
theorem route (o : C) (l : List Kind) (n : ℕ) (a u : ℝ)
    (h : (l.map fun k => weights k (density MeasureWard.flat n) a 0 u 1).sum = 0) :
    ∃ E : C → C → ℝ, ∀ x, divergence E x = matter P l n a u x := by
  classical
  have hp : area n ≠ 0 := by unfold area; positivity
  have hz : ∑ x, matter P l n a u x = 0 :=
    (div_eq_zero_iff.mp ((net P l n a u).trans h)).resolve_right (pow_ne_zero _ hp)
  refine ⟨fun x y => if y = o then matter P l n a u x else 0,?_⟩
  intro x
  rw [divergence,Finset.sum_sub_distrib]
  by_cases he : x = o
  · simp [he,hz]
  · simp [he]

/-- Total balance characterizes solvability. A single central cell is
enough to route the flux on each of the selected arrays. -/
theorem admits_iff_balanced (l : List Kind) (a u : ℝ) :
    admits l a u ↔ ∃ᶠ n in atTop, ∃ (m : ℕ) (P : Profile (Fin (m+1))),
      ∑ i, matter P l n a u i = 0 := by
  constructor
  · intro h
    apply h.mono
    rintro n ⟨m,P,E,hE⟩
    exact ⟨m,P,by rw [← funext hE,closed]⟩
  · intro h
    apply h.mono
    rintro n ⟨m,P,hz⟩
    exact ⟨m,P,route P 0 l n a u (by rw [← net P,hz,zero_div])⟩

private theorem exact_band (r : ℕ) (q : ℝ) (m : ℕ) (h : 6*|q| = m) :
    density MeasureWard.flat (6*r+5) q = q^3 := by
  have eq : area (6*r+5) = 6*((r:ℝ)+1) := by unfold area; push_cast; ring
  have he : (band (6*r+5) q : ℝ) = area (6*r+5) * |q| := by
    have hm : area (6*r+5)*|q| = ((↑((r+1)*m : ℕ)):ℝ) := by
      rw [eq]
      push_cast
      rw [← h]
      ring
    rw [band,hm,Nat.floor_natCast]
  have hp : area (6*r+5) ≠ 0 := by unfold area; positivity
  rw [density,he,mul_div_cancel_left₀ _ hp,sq_abs]
  simp only [MeasureWard.flat,ChiralRegulator.index]
  push_cast
  ring

private theorem exact_family (r : ℕ) (u : ℝ) (hu : u = 0 ∨ u = 1) :
    ((family (2/3) (-1)).map fun k =>
      weights k (density MeasureWard.flat (6*r+5)) 0 0 u 1).sum = 0 := by
  have up := exact_band r (2/3) 4 (by norm_num)
  have down' := exact_band r (-(1/3)) 2 (by norm_num)
  have electron := exact_band r (-1) 6 (by norm_num)
  rcases hu with rfl|rfl <;> norm_num [family,weights,down,neutrino]
  · norm_num [up,down',electron,exact_band r (-(1/2)) 3 (by norm_num),
      exact_band r (1/6) 1 (by norm_num)]
  · norm_num [up,down',electron,exact_band r (7/6) 7 (by norm_num),
      exact_band r (-(5/6)) 5 (by norm_num),exact_band r (1/2) 3 (by norm_num),
      exact_band r (-(3/2)) 9 (by norm_num)]

theorem realizable (m : ℕ) (u : ℝ) (hu : u = 0 ∨ u = 1) :
    admits (ChargeTests.copies m (family (2/3) (-1))) 0 u := by
  apply frequently_atTop.mpr
  intro r
  let Q : Profile (Fin 1) := ⟨fun _ _ _ _ _ => 1,by intros; exact zero_le_one,by simp⟩
  refine ⟨6*r+5,by omega,0,Q,route Q 0 _ _ _ _ ?_⟩
  rw [ChargeTests.copies,List.map_flatten,List.map_replicate,List.sum_flatten,
    List.map_replicate,List.sum_replicate,exact_family r u hu,smul_zero]

theorem family_iff {m : ℕ} (hm : 0 < m) (q e : ℝ) :
    (admits (ChargeTests.copies m (family q e)) 0 0 ∧
      admits (ChargeTests.copies m (family q e)) 0 1) ↔ q = 2/3 ∧ e = -1 := by
  constructor
  · rintro ⟨h₀,h₁⟩
    exact (charges_forced q e).mp (gauge_anomaly_cancellation hm h₀ h₁)
  · rintro ⟨rfl,rfl⟩
    exact ⟨realizable m _ (Or.inl rfl),realizable m _ (Or.inr rfl)⟩

open ChiralRegulator RegulatedWard

/-- The regulated polarization tests on arbitrary additional
backgrounds now follow. -/
theorem all_tests {q e τ : ℝ} {m : ℕ} {g : Kind → ℝ}
    (hm : 0 < m) (ht : 0 < τ) (G : Gravity (family q e) g)
    (h₀ : admits (ChargeTests.copies m (family q e)) 0 0)
    (h₁ : admits (ChargeTests.copies m (family q e)) 0 1)
    (B : Background) (D : Geometry (Channels (family q e))) (d : Direction) :
    Test (family q e) g B τ D d := by
  rw [test_iff _ _ _ ht,WardTraces.universal _ _ G.E G.k G.angle G.positive
    G.energy G.transfer G.transverse G.frames]
  exact (family_cancel _ _).mpr ((family_iff hm q e).mp ⟨h₀,h₁⟩) _ _ _ _ _

end
end Theory.FluxPump
