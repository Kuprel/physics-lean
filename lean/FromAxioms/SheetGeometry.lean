import FromAxioms.RayContinuation

/-!
# The screen equations on a closed generator

The Gram matrix of the parallel frame is constant and the separation
vectors stay perpendicular to the ray. Both calculations take place
before projection, so they remain valid at conjugate points.
-/

namespace FromAxioms.RayBundle
noncomputable section
open RayTransport Matrix Curvature Raychaudhuri Horizon Set

variable {g q : Field} {Γ : Conn} {s : Path} {p k : Pt} {L t : ℝ}

theorem MovesOn.position (h : MovesOn g q Γ s L) (ht : t ∈ Icc 0 L) :
    HasDerivAt (pos s) (vel s t) t :=
  (split_deriv (h t ht)).1

theorem MovesOn.transport (h : MovesOn g q Γ s L) (ht : t ∈ Icc 0 L) (i : Fin 4) :
    HasDerivAt (frame s i) (0 - A Γ s t *ᵥ frame s i t) t :=
  hasDerivAt_pi.mp (split_deriv (split_deriv (h t ht)).2).1 i

theorem MovesOn.screen_transport (h : MovesOn g q Γ s L) (ht : t ∈ Icc 0 L) (i : Fin 2) :
    HasDerivAt (side s i) (0 - A Γ s t *ᵥ side s i t) t := by
  fin_cases i
  · exact h.transport ht 2
  · exact h.transport ht 3

theorem MovesOn.separation (h : MovesOn g q Γ s L) (ht : t ∈ Icc 0 L) (i : Fin 2) :
    HasDerivAt (sep s i) (rate s i t - A Γ s t *ᵥ sep s i t) t :=
  hasDerivAt_pi.mp (split_deriv (split_deriv (split_deriv (h t ht)).2).2).1 i

theorem MovesOn.jacobi (h : MovesOn g q Γ s L) (ht : t ∈ Icc 0 L) (i : Fin 2) :
    HasDerivAt (rate s i)
      (-force g q Γ (pos s t) (vel s t) (sep s i t) - A Γ s t *ᵥ rate s i t) t :=
  hasDerivAt_pi.mp (split_deriv (split_deriv (split_deriv (h t ht)).2).2).2 i

private theorem conserved {f : ℝ → ℝ} (hd : ∀ u ∈ Icc 0 L, HasDerivAt f 0 u)
    (ht : t ∈ Icc 0 L) : f t = f 0 := by
  have h := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun u hu => (hd u hu).hasDerivWithinAt)
    (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [sub_eq_zero] using h

private theorem tested (h : MovesOn g q Γ s L) (hc : Compatible (smoothD 4) Γ g)
    (ht : t ∈ Icc 0 L) {y z : ℝ → Pt} {w : Pt}
    (dy : HasDerivAt y (0 - A Γ s t *ᵥ y t) t)
    (dz : HasDerivAt z (w - A Γ s t *ᵥ z t) t) :
    HasDerivAt (fun u => pair (atPoint g (pos s u)) (y u) (z u))
      (pair (atPoint g (pos s t)) (y t) w) t := by
  simpa only [pair, zero_dotProduct, zero_add] using!
    RayTransport.product hc (h.position ht) dy dz

theorem MovesOn.calibrated (h : MovesOn g q Γ s L) (hc : Compatible (smoothD 4) Γ g)
    (h₀ : Starts p k s) (hp : atPoint g p = eta) (ht : t ∈ Icc 0 L) :
    Calibrated (atPoint g (pos s t)) (s t).2.1 := by
  obtain ⟨l, e, hf, hstart⟩ := h₀
  intro i j
  let f := fun u => pair (atPoint g (pos s u)) (frame s i u) (frame s j u)
  refine (conserved (f := f) ?_ ht).trans ?_
  · intro u hu
    simpa only [pair, mulVec_zero, dotProduct_zero] using!
      tested h hc hu (h.transport hu i) (h.transport hu j)
  · unfold f pos frame
    rw [hstart, show (seed p (basis k l e)).1 = p from rfl, hp]
    exact initially hf i j


private theorem pair_neg (G : Mat) (y z : Pt) : pair G y (-z) = -pair G y z := by
  rw [pair, pair, mulVec_neg, dotProduct_neg]

theorem MovesOn.perp (h : MovesOn g q Γ s L) (hc : Compatible (smoothD 4) Γ g)
    (hi : g * q = 1) (hs : ∀ x, LightSheets.RiemannSymmetries (rm g Γ x))
    (h₀ : Starts p k s) (hp : atPoint g p = eta) (ht : t ∈ Icc 0 L) (b : Fin 2) :
    pair (atPoint g (pos s t)) (vel s t) (sep s b t) = 0 ∧
    pair (atPoint g (pos s t)) (vel s t) (rate s b t) = 0 := by
  obtain ⟨l, e, hf, hstart⟩ := h₀
  let f (y : ℝ → Pt) (u : ℝ) := pair (atPoint g (pos s u)) (vel s u) (y u)
  have hw : ∀ u ∈ Icc 0 L, f (rate s b) u = 0 := by
    intro u hu
    refine (conserved (f := f (rate s b)) ?_ hu).trans ?_
    · intro r hr
      have hd := tested h hc hr (h.transport hr 0) (h.jacobi hr b)
      rw [pair_neg, force_pair hi, show frame s 0 = vel s from rfl,
        tidalPair_left _ (fun a b c d => (hs _).skew b a c d), neg_zero] at hd
      exact hd
    · simp [f, rate, hstart, seed, pair]
  refine ⟨(conserved (f := f (sep s b)) ?_ ht).trans ?_, hw t ht⟩
  · intro u hu
    have hd := tested h hc hu (h.transport hu 0) (h.separation hu b)
    rw [show frame s 0 = vel s from rfl, show pair _ _ _ = 0 from hw u hu] at hd
    exact hd
  · simpa only [f, pos, vel, frame, sep, hstart, seed, hp, screen_basis] using! hf.ke b

theorem MovesOn.deviation (h : MovesOn g q Γ s L) (hc : Compatible (smoothD 4) Γ g)
    (hi : g * q = 1) (hs : ∀ x, LightSheets.RiemannSymmetries (rm g Γ x))
    (h₀ : Starts p k s) (hp : atPoint g p = eta) (ht : t ∈ Icc 0 L) :
    Deviation (J g s) (V g s) (K g Γ s) t := by
  constructor
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    exact tested h hc ht (h.screen_transport ht i) (h.separation ht j)
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    have hd := tested h hc ht (h.screen_transport ht i) (h.jacobi ht j)
    have hz := (h.perp hc hi hs h₀ hp ht j).1
    rw [pair_neg, force_pair hi, show vel s t = (s t).2.1 0 from rfl,
      project (h.calibrated hc h₀ hp ht) (hs (pos s t)) _ _ hz] at hd
    rw [Matrix.neg_apply, Matrix.mul_apply]
    exact hd

end
end FromAxioms.RayBundle
