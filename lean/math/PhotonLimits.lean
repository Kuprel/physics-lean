import math.PhotonLocality

/-!
# Maxwell fields for limits of photon packets

A complex spacetime test supplies two square-integrable packets, one for
creation and the other for annihilation. Their limits define an operator
on the original finite-particle polynomial domain. No convergence in the
Schwartz topology or operator norm is required. Spacelike separation is
tested on approximants, since limiting packets have no spacetime support
assigned to them.
-/
namespace Theory.MaxwellReadings.PacketLimit
noncomputable section
set_option autoImplicit false
open Filter Topology PhotonField FieldPolynomials SpinPoincare
open scoped InnerProductSpace

abbrev Data := Modes × Modes

def packets (f : Test) : Data := (packet f, packet (adjointTest f))

def smear (x : Data) : Operator := field (probe x.2.ofLp) x.1.ofLp

theorem on_test (f : Test) : smear (packets f) = strengthField photon f := rfl

theorem pairing (x y : Data) :
    vacuum (smear x (smear y 1)) = ⟪x.2, y.1⟫_ℂ :=
  (two_point _ _ _ _).trans (probe_apply _ _)

/-- The action on the polynomial domain determines both packets. -/
theorem faithful : Function.Injective smear := by
  intro x y h
  apply Prod.ext
  · apply ext_inner_left ℂ
    intro v
    exact (pairing (0,v) x).symm.trans (by rw [h, pairing])
  · apply ext_inner_right ℂ
    intro v
    exact (pairing x (v,0)).symm.trans (by rw [h, pairing])

theorem zero : smear 0 = 0 := by
  have adj : adjointTest 0 = 0 := by simpa using adjoint_scale 0 0
  have p : packets 0 = 0 := by simp [packets, packet, adj]
  rw [← p, on_test, map_zero]

/-- Each choice of helicity already gives a nonzero field in this extension. -/
theorem nontrivial (b : Bool) :
    ∃ f : Test, (packets f).1 (!b) = 0 ∧ smear (packets f) ≠ 0 := by
  obtain ⟨f, k, h, active⟩ := both_helicities b
  refine ⟨f, h, fun e => active ?_⟩
  rw [← on_test, ← on_test, e]
  simp

def change (g : Lifted) (x : Data) : Data :=
  (modeAction (projection g) x.1, modeAction (projection g) x.2)

theorem change_packets (g : Lifted) (f : Test) :
    change g (packets f) = packets (testAction g f) := by
  simp only [change, packets, mode_packet, covariant.adjoint]

theorem covariance (g : Lifted) (x : Data) (p : PhotonField.State) :
    transform photon g (smear x p) = smear (change g x) (transform photon g p) := by
  refine (transport_iff (T := (photon.carry g).toLinearMap) (v := x.1.ofLp)
    (w := (change g x).1.ofLp) (a := probe x.2.ofLp)
    (b := probe (change g x).2.ofLp)).mpr ⟨rfl, ?_⟩ p
  intro v
  rw [probe_apply, probe_apply]
  exact (modeAction (projection g)).inner_map_map x.2 (WithLp.toLp 2 v)

theorem commute_iff (x y : Data) :
    Commute (smear x) (smear y) ↔ ⟪x.2, y.1⟫_ℂ = ⟪y.2, x.1⟫_ℂ := by
  rw [smear, smear, commute_iff_pairing, probe_apply, probe_apply]

variable {ι : Type*} {u : Filter ι} {f k : ι → Test} {x y : Data}

theorem change_limit (g : Lifted) (hf : Tendsto (fun i => packets (f i)) u (𝓝 x)) :
    Tendsto (fun i => packets (testAction g (f i))) u (𝓝 (change g x)) := by
  simp_rw [← change_packets]
  have c : Continuous (change g) :=
    ((modeAction (projection g)).continuous.comp continuous_fst).prodMk
      ((modeAction (projection g)).continuous.comp continuous_snd)
  exact (c.tendsto x).comp hf

/-- Two vacuum readings determine the approximation error, including
for complex tests whose two packets can have different norms. -/
theorem distance (a b : Test) :
    dist (packets a) (packets b) =
      max (Real.sqrt (correlation photon [adjointTest (a-b), a-b]).re)
          (Real.sqrt (correlation photon [a-b, adjointTest (a-b)]).re) := by
  have size (f : Test) :
      Real.sqrt (correlation photon [adjointTest f, f]).re = ‖packet f‖ := by
    rw [positive_pair (D := photon) launch_value receive_value, ← Complex.ofReal_pow,
      Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have other := size (adjointTest (a-b))
  rw [adjoint_involutive] at other
  rw [size, other, Prod.dist_eq]
  simp only [packets, dist_eq_norm, adjoint_difference, packet, map_sub, WithLp.toLp_sub]

/-- A Cauchy family specifies one packet pair, hence one field on polynomials. -/
theorem complete (h : Cauchy (Filter.map (fun i => packets (f i)) u)) :
    ∃! x : Data, Tendsto (fun i => packets (f i)) u (𝓝 x) := by
  obtain ⟨x, hx⟩ := CompleteSpace.complete h
  have : u.NeBot := (cauchy_map_iff.mp h).1
  exact ⟨x, hx, fun _ hy => tendsto_nhds_unique hy hx⟩

/-- Ordered vacuum correlations converge jointly for each finite word. -/
theorem correlations {J : Type*} {F : ι → J → Test} {X : J → Data}
    (h : ∀ j, Tendsto (fun i => packets (F i j)) u (𝓝 (X j))) (l : List J) :
    Tendsto (fun i => correlation photon (l.map (F i))) u
      (𝓝 (vacuum ((l.map (fun j => smear (X j))).prod 1))) := by
  change Tendsto _ u (𝓝 (moment (fun j => probe (X j).2.ofLp) (fun j => (X j).1.ofLp) l))
  simp_rw [wick, FreeField.wick_map, moment_wick]
  apply FreeField.wick_limit
  intro i j
  change Tendsto (fun n => receive (F n i) (launch (F n j))) u _
  simp_rw [pairing_formula, probe_apply, WithLp.toLp_ofLp]
  exact (h i).snd_nhds.inner (𝕜 := ℂ) (h j).fst_nhds

variable [u.NeBot]

theorem source_free (hf : Tendsto (fun i => packets (f i)) u (𝓝 x))
    (hd : ∀ᶠ i in u, divergence (f i)) : smear x = 0 := by
  have eq : x = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq hf tendsto_const_nhds ?_
    filter_upwards [hd] with i hi
    exact faithful ((on_test _).trans ((photon_equations _ hi).trans zero.symm))
  exact eq ▸ zero

/-- Each pair may approach the light cone. No uniform separation is needed. -/
theorem locality (hf : Tendsto (fun i => packets (f i)) u (𝓝 x))
    (hk : Tendsto (fun i => packets (k i)) u (𝓝 y))
    (sep : ∀ᶠ i in u, separated (f i) (k i)) : Commute (smear x) (smear y) := by
  apply (commute_iff x y).mpr
  refine tendsto_nhds_unique_of_eventuallyEq (hf.snd_nhds.inner (𝕜 := ℂ) hk.fst_nhds)
    (hk.snd_nhds.inner (𝕜 := ℂ) hf.fst_nhds) ?_
  filter_upwards [sep] with i hi
  exact (commute_iff (packets (f i)) (packets (k i))).mp (spacelike_commutation hi)

/-- Weak convergence tests each packet against fixed one-particle vectors.
The two slots follow the order of the vacuum pairing. -/
def WeakLimit (f : ι → Test) (u : Filter ι) (x : Data) : Prop :=
  ∀ z : Modes,
    Tendsto (fun i => ⟪(packets (f i)).2, z⟫_ℂ) u (𝓝 ⟪x.2, z⟫_ℂ) ∧
    Tendsto (fun i => ⟪z, (packets (f i)).1⟫_ℂ) u (𝓝 ⟪z, x.1⟫_ℂ)

omit [u.NeBot] in
theorem weak_of_limit (hf : Tendsto (fun i => packets (f i)) u (𝓝 x)) :
    WeakLimit f u x :=
  fun z => ⟨hf.snd_nhds.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z)),
    (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) hf.fst_nhds⟩

/-- With tests in two fixed spacelike separated regions it suffices to take
weak limits independently. The two approximation indices may be unrelated. -/
theorem weak_locality {κ : Type*} {v : Filter κ} [v.NeBot] {g : κ → Test}
    (hf : WeakLimit f u x) (hg : WeakLimit g v y)
    (sep : ∀ᶠ i in u, ∀ᶠ j in v, separated (f i) (g j)) :
    Commute (smear x) (smear y) := by
  apply (commute_iff x y).mpr
  refine tendsto_nhds_unique_of_eventuallyEq (hf y.1).1 (hf y.2).2 ?_
  filter_upwards [sep] with i hi
  refine tendsto_nhds_unique_of_eventuallyEq (hg (packets (f i)).2).2
    (hg (packets (f i)).1).1 ?_
  filter_upwards [hi] with j hj
  exact (commute_iff (packets (f i)) (packets (g j))).mp (spacelike_commutation hj)

end
end Theory.MaxwellReadings.PacketLimit
