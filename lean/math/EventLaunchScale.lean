import math.EventLaunchError

/-!
# Why the quadratic error scale cannot be relaxed

Any two tidal histories can be sampled at the same positive
internal displacements tending to zero. Both log costs then differ
by the same amount. Dividing that difference by the squared dial
gives exactly the difference of the launch tides in the limit.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Relational

def offset (p q : Pair) := cost q.1 - cost p.1

theorem matched {p q : Pair} (e : dial p = dial q) :
    cost q.2-cost p.2 = offset p q := by
  unfold dial Spherical.Normal.response at e
  unfold offset
  linarith only [e]

theorem quadratic {p q : Pair} (e : dial p = dial q) (v : dial p ≠ 0) :
    baseError p q = estimate p - estimate q := by
  change (cost q.1-cost p.1)/dial p^2 =
    (1+(1-cost p.1)/dial p^2) - (1+(1-cost q.1)/dial q^2)
  rw [← e]
  field_simp
  ring

variable {m : ℕ} [NeZero m] {F G : Tidal m} {i j : Fin m} {p q : Stream}

theorem difference (f : Forward p F i) (g : Forward q G j)
    (e : ∀ n, dial (p n) = dial (q n)) :
    Tendsto (fun n => baseError (p n) (q n)) atTop (𝓝 (F.K 0 i i - G.K 0 j j)) := by
  apply (f.limit.sub g.limit).congr
  intro n
  exact (quadratic (e n) (f.positive n).ne').symm

theorem sharp (F G : Tidal m) (i j : Fin m) :
    ∃ p q : Stream, Forward p F i ∧ Forward q G j ∧
      (∀ n, dial (p n) = dial (q n)) ∧
      (∀ n, cost (q n).2-cost (p n).2 = offset (p n) (q n)) ∧
      Tendsto (fun n => baseError (p n) (q n)) atTop (𝓝 (F.K 0 i i - G.K 0 j j)) ∧
      Tendsto (fun n => shiftError (p n) (q n)) atTop (𝓝 0) ∧
      Tendsto (fun n => offset (p n) (q n)) atTop (𝓝 0) := by
  obtain ⟨p,q,f,g,e⟩ := aligned F G i j
  have d := difference f g e
  refine ⟨p,q,f,g,e,fun n => matched (e n),d,?_,?_⟩
  · have a := d.mul f.small
    rw [mul_zero] at a
    apply a.congr
    intro n
    rw [baseError,shiftError,matched (e n),offset]
    have z := (f.positive n).ne'
    field_simp
  have a := d.mul (f.small.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  apply a.congr
  intro n
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (f.positive n).ne')

end
end Theory.EventGeometry.Crossing
