import FromAxioms.RayTransport

/-!
# Local geodesics with a parallel frame and two Jacobi fields

Solve one autonomous initial-value problem. The unknowns are the position,
four transported vectors (the first one is the velocity), and two separation
vectors with their covariant rates. All of them are four-vectors. No
projected deviation equation or prescribed tidal matrix enters the system.
-/
namespace FromAxioms.RayBundle
noncomputable section
open RayTransport Matrix Curvature Raychaudhuri Horizon Filter Topology
abbrev Axes := Fin 4 → Pt
abbrev State := Pt × Axes × Pair × Pair

def screen (F : Axes) : Pair := ![F 2, F 3]
def basis (k l : Pt) (e : Pair) : Axes := ![k, l, e 0, e 1]

@[simp] theorem screen_basis (k l : Pt) (e : Pair) : screen (basis k l e) = e := by
  funext i
  fin_cases i <;> rfl

/-- Raise the first slot of the metric curvature R(·,v,z,v). -/
def force (g q : Field) (Γ : Conn) (p v z : Pt) : Pt :=
  atPoint q p *ᵥ ((Matrix.of (tidalForm (rm g Γ p) v)) *ᵥ z)

theorem force_pair {g q : Field} (hi : g * q = 1) (Γ : Conn) (p v y z : Pt) :
    pair (atPoint g p) y (force g q Γ p v z) = tidalPair (rm g Γ p) v y z := by
  rw [pair, force, mulVec_mulVec, RayTransport.inverse hi p, one_mulVec]
  simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, tidalPair]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def rhs (g q : Field) (Γ : Conn) (s : State) : State :=
  let v := s.2.1 0
  let A := connection Γ s.1 v
  (v, fun i => 0 - A *ᵥ s.2.1 i,
      fun b => s.2.2.2 b - A *ᵥ s.2.2.1 b,
      fun b => -force g q Γ s.1 v (s.2.2.1 b) - A *ᵥ s.2.2.2 b)

private theorem sample (f : SmoothFn 4) : ContDiff ℝ 1 (fun s : State => ev s.1 f) :=
  ((smooth_contDiff f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)))).comp
    (contDiff_fst (E := Pt) (F := Axes × Pair × Pair))

theorem regular (g q : Field) (Γ : Conn) : ContDiff ℝ 1 (rhs g q Γ) := by
  have hA (i j : Fin 4) :
      ContDiff ℝ 1 (fun s : State => connection Γ s.1 (s.2.1 0) i j) := by
    simp only [connection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, atPoint,
      Matrix.map_apply]
    exact ContDiff.sum fun _ _ => ContDiff.mul (by fun_prop) (sample _)
  have hF (b : Fin 2) (i : Fin 4) : ContDiff ℝ 1
      (fun s : State => force g q Γ s.1 (s.2.1 0) (s.2.2.1 b) i) := by
    simp only [force, mulVec, dotProduct, atPoint, Matrix.map_apply, of_apply,
      tidalForm, rm, LightSheets.atEvent]
    refine ContDiff.sum fun _ _ => (sample _).mul ?_
    refine ContDiff.sum fun _ _ => ContDiff.mul ?_ (by fun_prop)
    exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
      ((sample _).mul (by fun_prop)).mul (by fun_prop)
  unfold rhs
  apply ContDiff.prodMk (by fun_prop)
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct]
    exact contDiff_const.sub (ContDiff.sum fun _ _ => (hA _ _).mul (by fun_prop))
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [Pi.sub_apply, mulVec, dotProduct]
    exact ContDiff.sub (by fun_prop) (ContDiff.sum fun _ _ => (hA _ _).mul (by fun_prop))
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [Pi.sub_apply, Pi.neg_apply, mulVec, dotProduct]
    exact (hF _ _).neg.sub (ContDiff.sum fun _ _ => (hA _ _).mul (by fun_prop))

def seed (p : Pt) (F : Axes) : State := (p, F, screen F, 0)

def Moves (g q : Field) (Γ : Conn) (s : ℝ → State) :=
  ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt s (rhs g q Γ (s t)) t

theorem local_solution (g q : Field) (Γ : Conn) (p : Pt) (F : Axes) :
    ∃ s, s 0 = seed p F ∧ Moves g q Γ s := by
  have hc := (regular g q Γ).contDiffAt (x := seed p F)
  obtain ⟨s, hs, ε, he, h⟩ :=
    hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨s, hs, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : 0 - ε < 0)
    (by linarith : 0 < 0 + ε)] with t ht using h t ht

/-- Initial data for a parallel pencil of light. -/
def Starts (p k : Pt) (s : ℝ → State) :=
  ∃ l e, ScreenFrame k l e ∧ s 0 = seed p (basis k l e)

theorem exists_bundle (g q : Field) (Γ : Conn) (p : Pt) {k : Pt}
    (hk : IsLightRay k) (hn : k ≠ 0) :
    ∃ s, Starts p k s ∧ Moves g q Γ s := by
  obtain ⟨l, e, he⟩ := exists_screenFrame hk hn
  obtain ⟨s, hs, hm⟩ := local_solution g q Γ p (basis k l e)
  exact ⟨s, ⟨l,e,he,hs⟩, hm⟩


abbrev Path := ℝ → State
def pos (s : Path) (t : ℝ) := (s t).1
def frame (s : Path) (i : Fin 4) (t : ℝ) := (s t).2.1 i
abbrev vel (s : Path) := frame s 0
def side (s : Path) (i : Fin 2) (t : ℝ) := screen (s t).2.1 i
def sep (s : Path) (i : Fin 2) (t : ℝ) := (s t).2.2.1 i
def rate (s : Path) (i : Fin 2) (t : ℝ) := (s t).2.2.2 i

private theorem parts {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E × F} {v : E × F} {t : ℝ}
    (hd : HasDerivAt x v t) :
    HasDerivAt (fun r => (x r).1) v.1 t ∧ HasDerivAt (fun r => (x r).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hd,
   (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hd⟩

variable {g q : Field} {Γ : Conn} {s : Path}

def A (Γ : Conn) (s : Path) (t : ℝ) := connection Γ (pos s t) (vel s t)

theorem Moves.position (h : Moves g q Γ s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (pos s) (vel s t) t :=
  h.mono fun _ ht => (parts ht).1

theorem Moves.transport (h : Moves g q Γ s) (i : Fin 4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (frame s i) (0 - A Γ s t *ᵥ frame s i t) t :=
  h.mono fun _ ht => hasDerivAt_pi.mp (parts (parts ht).2).1 i

theorem Moves.screen_transport (h : Moves g q Γ s) (i : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (side s i) (0 - A Γ s t *ᵥ side s i t) t := by
  fin_cases i
  · exact h.transport 2
  · exact h.transport 3

theorem Moves.separation (h : Moves g q Γ s) (i : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (sep s i) (rate s i t - A Γ s t *ᵥ sep s i t) t :=
  h.mono fun _ ht => hasDerivAt_pi.mp (parts (parts (parts ht).2).2).1 i

theorem Moves.jacobi (h : Moves g q Γ s) (i : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (rate s i)
      (-force g q Γ (pos s t) (vel s t) (sep s i t) - A Γ s t *ᵥ rate s i t) t :=
  h.mono fun _ ht => hasDerivAt_pi.mp (parts (parts (parts ht).2).2).2 i

theorem Moves.gram (h : Moves g q Γ s) (hc : Compatible (smoothD 4) Γ g) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, pair (atPoint g (pos s t)) (frame s i t) (frame s j t) =
      pair (atPoint g (pos s 0)) (frame s i 0) (frame s j 0) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    RayTransport.parallel hc h.position (h.transport i) (h.transport j)

/-- Any initial velocity admits a local geodesic. Its causal type is preserved. -/
theorem geodesic (g q : Field) (Γ : Conn) (hc : Compatible (smoothD 4) Γ g) (p k : Pt) :
    ∃ x v : ℝ → Pt, x 0 = p ∧ v 0 = k ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (v t) t ∧
        HasDerivAt v (-(connection Γ (x t) (v t) *ᵥ v t)) t ∧
        pair (atPoint g (x t)) (v t) (v t) = pair (atPoint g p) k k := by
  obtain ⟨s, h₀, h⟩ := local_solution g q Γ p (basis k 0 0)
  have hp : pos s 0 = p := by rw [pos, h₀]; rfl
  have hv : vel s 0 = k := by rw [vel, frame, h₀]; rfl
  refine ⟨pos s, vel s, hp, hv, ?_⟩
  filter_upwards [h.position, h.transport 0, h.gram hc] with t dx dv hg
  rw [zero_sub] at dv
  exact ⟨dx, dv, (hg 0 0).trans (by rw [hp, show frame s 0 0 = k from hv])⟩

end
end FromAxioms.RayBundle
