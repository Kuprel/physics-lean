import math.LatticeBalance

/-!
# Resolving the Gauss constraint on a one-particle sector

A basis vector specifies both a matter site and an integer edge flux.
A spanning choice of open strings embeds one-particle wavefunctions
into the gauge model. Different sites remain distinguishable even if
their fluxes coincide.
-/

namespace Theory.LatticeGauge
noncomputable section
open OneParticle QuantumField
variable {V E W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℂ W]
  (D : Modes V W)

open Classical in
def ket (i : V) (a : E → ℤ) : State E W :=
  fun b => if b = a then D.create i D.vacuum else 0

theorem ket_ne (i : V) (a : E → ℤ) : ket D i a ≠ 0 := by
  intro h
  have z := congrArg (D.remove i) (congrFun h a)
  exact D.nonzero (by simpa [ket,D.pair] using z)

theorem diagonal_ket (f : (E → ℤ) → ℂ) (i : V) (a : E → ℤ) :
    diag f (ket D i a) = f a • ket D i a := by
  funext b
  by_cases hb : b = a
  · subst b; rfl
  · simp [ket,hb]

theorem line_ket (i j k : V) (a b : E → ℤ) :
    line D i j b (ket D k a) = if j = k then ket D i (a+b) else 0 := by
  classical
  funext c
  simp only [line, dress_apply, Modes.move, Module.End.mul_apply, ket, sub_eq_iff_eq_add]
  by_cases hc : c = a+b <;> by_cases hj : j = k <;> simp [hc,hj,D.pair,ket]

theorem density_ket (x i : V) (a : E → ℤ) :
    density D x (ket D i a) = (if x = i then (1 : ℂ) else 0) • ket D i a := by
  change line D x x 0 _ = _
  rw [line_ket]
  split <;> subst_vars <;> simp

variable [Fintype V]

def embed (b : V → E → ℤ) : (V → ℂ) →ₗ[ℂ] State E W where
  toFun u := ∑ i, u i • ket D i (b i)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z u := by simp [Finset.smul_sum, smul_smul]

theorem embed_single (b : V → E → ℤ) (i : V) (z : ℂ) :
    embed D b (Pi.single i z) = z • ket D i (b i) := by simp [embed, Pi.single_apply]

theorem read_site (b : V → E → ℤ) (i : V) (u : V → ℂ) :
    D.remove i (embed D b u (b i)) = u i • D.vacuum := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul]
  rw [Finset.sum_eq_single i]
  · simp [ket,D.pair]
  · intro j _ hj
    unfold ket
    split <;> simp [D.pair,Ne.symm hj]
  · simp

theorem embed_faithful (b : V → E → ℤ) : Function.Injective (embed D b) := by
  intro u v eq
  funext i
  apply smul_left_injective ℂ D.nonzero
  exact (read_site D b i u).symm.trans (by rw [eq, read_site])

theorem line_embed (b : V → E → ℤ) (u : V → ℂ) (i j : V) (a : E → ℤ) :
    line D i j a (embed D b u) = u j • ket D i (b j + a) := by
  change line D i j a (∑ k, u k • ket D k (b k)) = _
  simp [map_sum, map_smul, line_ket, apply_ite]

variable [Fintype E] (G : FluxGraph V E)

omit [Fintype V] in
theorem gauss_ket (x i : V) (a : E → ℤ) :
    gauss D G x (ket D i a) =
      (((G.boundary a x : ℤ) : ℂ) - if x = i then 1 else 0) • ket D i a := by
  rw [gauss, flux, LinearMap.sub_apply, diagonal_ket, density_ket, sub_smul]

/-- Fix the negative background at r. An open string from r to each
occupied site enforces Gauss' law on every superposition. -/
theorem gauss_embed (r : V) (b : V → E → ℤ) (path : ∀ i x, G.boundary (b i) x = change x i r)
    (u : V → ℂ) (x : V) :
    gauss D G x (embed D b u) =
      (if x = r then (-1 : ℂ) else 0) • embed D b u := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, gauss_ket, path,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (u i)]
  unfold change
  split_ifs <;> norm_num

end
end Theory.LatticeGauge
