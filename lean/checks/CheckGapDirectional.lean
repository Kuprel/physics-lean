import checks.CheckGapFrames
import checks.CheckGapSpeed

/-!
# Uniform decay near a fixed spacelike direction

Two nearby inertial frames suffice to handle one shift in the original
time direction. Their constants can depend on the chosen direction.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis WilsonTime Real
variable {m a b c r s t : ℝ} {w : Word T}

variable {k : ℝ}

theorem boost_correlation (h : T.Reconstructed) (c : ℝ) (w : Word T) (z : Spacetime) :
    correlation T (product T (transform T (-c) w)) (B (-c) z) =
      correlation T (product T w) z := by
  have e : B c (B (-c) z) = z := by simpa only [neg_neg] using cancel_boost (-c) z
  rw [correlation,correlation,product_vector,product_vector,← vector_transform h,
    Motion.conjugate,e,Motion.inner_U]

theorem absorb (u : ℝ) (l : b < a*k) :
    ∀ᶠ r : ℝ in atTop, exp (-a*(k*r)) * |u| ≤ exp (-b*r)/2 := by
  have h := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr l))
  filter_upwards [h.eventually_ge_atTop (2*|u|)] with r p
  change 2*|u| ≤ exp ((a*k-b)*r) at p
  rw [le_div_iff₀ (by norm_num),show -b*r = -a*(k*r)+(a*k-b)*r by ring,exp_add]
  rw [mul_assoc,mul_comm |u|]
  exact mul_le_mul_of_nonneg_left p (exp_pos _).le

theorem gain (v : 2*k < factor s c) (L : ℝ) :
    ∀ᶠ p : ℝ × ℝ in (atTop : Filter ℝ) ×ˢ 𝓝 s,
      2*(k*p.1)+L ≤ room (B (-c) (radial p.1 p.2)) := by
  obtain ⟨b,j,t⟩ := exists_between v
  have f : Continuous (fun x => factor x c) :=
    factor_continuous.comp (f := fun t : ℝ => (t,c)) (by fun_prop)
  have u : ∀ᶠ x in 𝓝 s, b < factor x c := f.continuousAt.eventually (lt_mem_nhds t)
  have y : ∀ᶠ r : ℝ in atTop, 0 ≤ r ∧ L ≤ (b-2*k)*r :=
    (eventually_ge_atTop 0).and
      ((tendsto_id.const_mul_atTop (sub_pos.mpr j)).eventually_ge_atTop _)
  filter_upwards [y.prod_mk u] with ⟨r,x⟩ h
  obtain ⟨⟨i,m⟩,n⟩ := h
  rw [factor_scale i]
  linarith only [m,mul_le_mul_of_nonneg_left n.le i]

theorem direction (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (i : CompactWord T w) (q : 0 < a) (l : a < m) (p : 0 < k)
    (g : b < a*k) (v : 2*k < factor s c) (y : Spacetime) (u : ℝ) :
    ∀ᶠ x : ℝ × ℝ in (atTop : Filter ℝ) ×ˢ 𝓝 s,
      ‖correlation T (product T w) (radial x.1 x.2+y+B c (along u)) -
        correlation T (product T w) (radial x.1 x.2+y)‖ ≤ exp (-b*x.1)/2 := by
  obtain ⟨d,r,j⟩ := compact_inside (compact_transform i (-c))
  have k' := (tendsto_id.const_mul_atTop p).eventually (time_decay h P e q l j r)
  let z := B (-c) y
  filter_upwards [gain v (7*d+8+|u|+(|z 0|+|time z|)),
    k'.prod_inl (𝓝 s),(absorb u g).prod_inl (𝓝 s)] with x t a₁ a₂
  rw [← boost_correlation h c w,← boost_correlation h c w (radial x.1 x.2+y),
    map_add,cancel_boost]
  refine le_trans (a₁ _ u ?_) a₂
  rw [map_add]
  exact (show 2*(k*x.1)+7*d+8+|u| ≤ room (B (-c) (radial x.1 x.2)) -
    (|z 0|+|time z|) by linarith only [t]).trans (room_add _ _)

theorem near (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (i : CompactWord T w) (p : 0 < b) (q : b < m/2) (s t : ℝ) :
    ∀ᶠ x : ℝ × ℝ in (atTop : Filter ℝ) ×ˢ 𝓝 s,
      ‖correlation T (product T w) (radial x.1 x.2+along t) -
        correlation T (product T w) (radial x.1 x.2)‖ ≤ exp (-b*x.1) := by
  obtain ⟨a,j,l⟩ := exists_between (show 2*b < m by linarith)
  have r : 0 < a := by linarith
  obtain ⟨k,f,g⟩ := exists_between (show b/a < 1/2 by rw [div_lt_iff₀ r]; linarith)
  have u : 0 < k := (div_pos p r).trans f
  have y : b < a*k := (div_lt_iff₀' r).mp f
  have t₁ : 2*k < 1 := by linarith
  obtain ⟨c,hc,t₂⟩ := two_frames t₁ s
  obtain ⟨v,z,d⟩ := decompose hc t
  have m₁ := direction h P e i r l u y (show 2*k < factor s s by rwa [factor_self]) 0 v
  have m₂ := direction h P e i r l u y t₂ (B s (along v)) z
  filter_upwards [m₁,m₂] with x o n
  simp only [add_zero] at o
  rw [d,← add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (correlation T (product T w) (radial x.1 x.2 + B s (along v))) _).trans ?_
  exact (add_le_add n o).trans_eq (add_halves _)

theorem uniform (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (i : CompactWord T w) (p : 0 < b) (q : b < m/2) (K t : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ s ∈ Icc (-K) K,
      ‖correlation T (product T w) (radial r s+along t) -
        correlation T (product T w) (radial r s)‖ ≤ exp (-b*r) := by
  have y : ∀ᶠ x : ℝ × ℝ in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (Icc (-K) K),
      ‖correlation T (product T w) (radial x.1 x.2+along t) -
        correlation T (product T w) (radial x.1 x.2)‖ ≤ exp (-b*x.1) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall (fun s _ => near h P e i p q s t)
  exact y.curry.mono fun _ z => z.self_of_nhdsSet

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.boost_correlation
#print axioms WilsonPublicCheck.Charge.absorb
#print axioms WilsonPublicCheck.Charge.gain
#print axioms WilsonPublicCheck.Charge.direction
#print axioms WilsonPublicCheck.Charge.near
#print axioms WilsonPublicCheck.Charge.uniform
