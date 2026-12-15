import FromAxioms.RayBundle

/-!
# Projecting the metric Jacobi equation

The two separation vectors and their rates stay perpendicular to the
tangent. In a transported null frame a perpendicular vector has only a
screen component and a multiple of the tangent. Curvature kills the latter.
-/

namespace FromAxioms.RayBundle
noncomputable section
open RayTransport Matrix Curvature Raychaudhuri Horizon Filter Topology

def J (g : Field) (s : Path) (t : ℝ) : Screen :=
  Matrix.of fun a b => pair (atPoint g (pos s t)) (side s a t) (sep s b t)

def V (g : Field) (s : Path) (t : ℝ) : Screen :=
  Matrix.of fun a b => pair (atPoint g (pos s t)) (side s a t) (rate s b t)

def K (g : Field) (Γ : Conn) (s : Path) (t : ℝ) :=
  screenTidal (rm g Γ (pos s t)) (vel s t) (fun i => side s i t)

def Calibrated (G : Mat) (F : Axes) :=
  ∀ i j, pair G (F i) (F j) =
    (!![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1] : Mat) i j

theorem initially {k l : Pt} {e : Pair} (hf : ScreenFrame k l e) :
    Calibrated eta (basis k l e) := by
  have hs : etaᵀ = eta := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hl : pair eta l k = -1 := (swap hs _ _).trans hf.kl
  have hu (a : Fin 2) : pair eta (e a) k = 0 := (swap hs _ _).trans (hf.ke a)
  have hw (a : Fin 2) : pair eta (e a) l = 0 := (swap hs _ _).trans (hf.le a)
  have hkk : pair eta k k = 0 := hf.kk
  have hll : pair eta l l = 0 := hf.ll
  have hkl : pair eta k l = -1 := hf.kl
  have hk (a : Fin 2) : pair eta k (e a) = 0 := hf.ke a
  have he (a : Fin 2) : pair eta l (e a) = 0 := hf.le a
  have hh (a b : Fin 2) : pair eta (e a) (e b) = if a = b then 1 else 0 := hf.ee a b
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [basis, hl, hu, hw, hkk, hll, hkl, hk, he, hh]

theorem decompose {G : Mat} {F : Axes} (h : Calibrated G F) (z : Pt)
    (hz : pair G (F 0) z = 0) :
    ∃ c : ℝ, z = c • F 0 +
      (pair G (F 2) z) • F 2 + (pair G (F 3) z) • F 3 := by
  let B : Mat := Matrix.of fun i j => F j i
  let D : Mat := Matrix.of fun i j => ![-F 1, -F 0, F 2, F 3] i j
  have hentry (i j : Fin 4) : (D * (G * B)) i j =
      pair G (![-F 1, -F 0, F 2, F 3] i) (F j) := by
    simp only [D, B, Matrix.mul_apply, of_apply, pair, dotProduct, mulVec]
  have hn (a b : Pt) : pair G (-a) b = -pair G a b := neg_dotProduct _ _
  have hid : D * G * B = 1 := by
    rw [Matrix.mul_assoc]
    apply Matrix.ext
    intro i j
    unfold Calibrated at h
    rw [hentry]
    fin_cases i <;> fin_cases j <;> simp [hn, h]
  have recov : B *ᵥ (D *ᵥ (G *ᵥ z)) = z := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm.mp hid, one_mulVec]
  refine ⟨-pair G (F 1) z, ?_⟩
  conv_lhs => rw [← recov]
  funext i
  rw [mulVec_apply, dotProduct, Fin.sum_univ_four]
  change F 0 i * pair G (-F 1) z + F 1 i * pair G (-F 0) z +
    F 2 i * pair G (F 2) z + F 3 i * pair G (F 3) z = _
  simp only [hn, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem project {G : Mat} {F : Axes} (h : Calibrated G F)
    {R : LightSheets.Tensor} (hs : LightSheets.RiemannSymmetries R) (x z : Pt)
    (hz : pair G (F 0) z = 0) :
    tidalPair R (F 0) x z =
      ∑ i, tidalPair R (F 0) x (screen F i) * pair G (screen F i) z := by
  obtain ⟨c, he⟩ := decompose h z hz
  have hb : tidalPair R (F 0) x (F 0) = 0 := by
    apply tidalPair_right
    intro a b d e
    rw [hs.pair a b e d, hs.skew e d, hs.pair d e]
  let L (y : Pt) := tidalPair R (F 0) x y
  have add (a b : Pt) : L (a + b) = L a + L b := by
    simp only [L, tidalPair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have scale (a : ℝ) (b : Pt) : L (a • b) = a * L b := by
    simp only [L, tidalPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change L z = _
  conv_lhs => rw [he, add, add, scale, scale, scale, show L (F 0) = 0 from hb]
  rw [Fin.sum_univ_two]
  change _ = L (F 2) * pair G (F 2) z + L (F 3) * pair G (F 3) z
  ring


variable {g q : Field} {Γ : Conn} {s : Path} {p k : Pt}

theorem Starts.initial (h : Starts p k s) (hp : atPoint g p = eta) :
    pos s 0 = p ∧ vel s 0 = k ∧ J g s 0 = 1 ∧ V g s 0 = 0 ∧
      ∃ l e, ScreenFrame k l e ∧ (fun a => side s a 0) = e := by
  obtain ⟨l, e, hf, h₀⟩ := h
  have hx : pos s 0 = p := by rw [pos, h₀]; rfl
  have hy : vel s 0 = k := by rw [vel, frame, h₀]; rfl
  have hs : (fun a => side s a 0) = e := by simp [side, h₀, seed]
  refine ⟨hx, hy, ?_, ?_, l, e, hf, hs⟩
  · apply Matrix.ext
    intro a b
    change pair (atPoint g (pos s 0)) (side s a 0) (sep s b 0) = _
    rw [hx, hp, congrFun hs a, show sep s b 0 = e b by simp [sep, h₀, seed],
      Matrix.one_apply]
    exact hf.ee a b
  · ext a b
    simp [V, rate, h₀, seed, pair]

theorem Moves.calibrated (h : Moves g q Γ s) (hc : Compatible (smoothD 4) Γ g)
    (h₀ : Starts p k s) (hp : atPoint g p = eta) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Calibrated (atPoint g (pos s t)) (s t).2.1 := by
  obtain ⟨l, e, hf, hstart⟩ := h₀
  filter_upwards [h.gram hc] with t ht i j
  refine (ht i j).trans ?_
  rw [pos, frame, frame, hstart, show (seed p (basis k l e)).1 = p from rfl, hp]
  exact initially hf i j

theorem Moves.perp (h : Moves g q Γ s) (hc : Compatible (smoothD 4) Γ g)
    (hi : g * q = 1) (hs : ∀ x, LightSheets.RiemannSymmetries (rm g Γ x))
    (h₀ : Starts p k s) (hp : atPoint g p = eta) (b : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), pair (atPoint g (pos s t)) (vel s t) (sep s b t) = 0 ∧
      pair (atPoint g (pos s t)) (vel s t) (rate s b t) = 0 := by
  let L (y : ℝ → Pt) (t : ℝ) := pair (atPoint g (pos s t)) (vel s t) (y t)
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), L (rate s b) t = 0 := by
    have hzero : L (rate s b) 0 = 0 := by
      obtain ⟨l,e,_,hstart⟩ := h₀
      simp [L, rate, hstart, seed, pair]
    refine (RayTransport.constant (f := L (rate s b)) ?_).mono fun _ ht => ht.trans hzero
    filter_upwards [h.position, h.transport 0, h.jacobi b] with t dx dv dw
    have hn : pair (atPoint g (pos s t)) (vel s t)
        (-force g q Γ (pos s t) (vel s t) (sep s b t)) = 0 := by
      rw [show ∀ (G : Mat) (y z : Pt), pair G y (-z) = -pair G y z by
        intros; rw [pair, pair, mulVec_neg, dotProduct_neg], force_pair hi,
        tidalPair_left _ (fun a b c d => (hs _).skew b a c d), neg_zero]
    have hd := RayTransport.product hc dx dv dw
    rw [show frame s 0 = vel s from rfl, hn, add_zero] at hd
    simpa only [pair, zero_dotProduct] using! hd
  have hz : L (sep s b) 0 = 0 := by
    obtain ⟨l,e,hf,hstart⟩ := h₀
    simpa only [L, pos, vel, frame, sep, hstart, seed, hp, screen_basis] using! hf.ke b
  have hsep : ∀ᶠ t in 𝓝 (0 : ℝ), L (sep s b) t = L (sep s b) 0 := by
    apply RayTransport.constant
    filter_upwards [h.position, h.transport 0, h.separation b, hw] with t dx dv dz ht
    have hd := RayTransport.product hc dx dv dz
    rw [show frame s 0 = vel s from rfl, show pair _ _ _ = 0 from ht, add_zero] at hd
    simpa only [pair, zero_dotProduct] using! hd
  exact (hsep.and hw).mono fun _ ht => ⟨ht.1.trans hz, ht.2⟩

theorem Moves.deviation (h : Moves g q Γ s) (hc : Compatible (smoothD 4) Γ g)
    (hi : g * q = 1) (hs : ∀ x, LightSheets.RiemannSymmetries (rm g Γ x))
    (h₀ : Starts p k s) (hp : atPoint g p = eta) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Deviation (J g s) (V g s) (K g Γ s) t := by
  filter_upwards [h.position, h.calibrated hc h₀ hp, eventually_all.mpr h.screen_transport,
      eventually_all.mpr h.separation, eventually_all.mpr h.jacobi,
      eventually_all.mpr (h.perp hc hi hs h₀ hp)] with t dx hcal de dz dw hz
  constructor
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    simpa only [J, V, of_apply, pair, zero_dotProduct, zero_add] using!
      RayTransport.product hc dx (de i) (dz j)
  · refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
    have hd := RayTransport.product hc dx (de i) (dw j)
    have hn (G : Mat) (y z : Pt) : pair G y (-z) = -pair G y z := by
      rw [pair, pair, mulVec_neg, dotProduct_neg]
    rw [hn, force_pair hi, show vel s t = (s t).2.1 0 from rfl,
      project hcal (hs (pos s t)) _ _ (hz j).1,
      show pair (atPoint g (pos s t)) 0 (rate s j t) = 0 from zero_dotProduct _, zero_add] at hd
    rw [Matrix.neg_apply, Matrix.mul_apply]
    exact hd

end
end FromAxioms.RayBundle
