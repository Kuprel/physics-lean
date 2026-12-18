import math.WightmanCovariance
import math.SpinStatistics

/-!
# Local operator-valued distributions on real Schwartz tests

A tempered n-point function is used only through its values on products
of tests, which are jointly continuous. The norm of a field acting on a
word involves two insertions. Joint continuity suffices to control it.
-/
namespace Theory.WightmanSchwartz
noncomputable section
open WightmanDomain GramCompletion Filter Topology
open scoped SchwartzMap InnerProductSpace

abbrev Event := Fin 4 → ℝ
abbrev Test := 𝓢(Event, ℝ)

def Separated (f g : Test) :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, 0 < SpinStatistics.interval (x-y)

structure Distributions (w : Moments Test) extends Multilinear w where
  tempered : ∀ n : ℕ, Continuous (fun f : Fin n → Test => w.W (List.ofFn f))
  local_pairs : ∀ f g, Separated f g →
    ∀ l r, w.W (l ++ f :: g :: r) = w.W (l ++ g :: f :: r)

variable {w : Moments Test} (h : Distributions w) (M : Model w.core)

include h in
theorem families {X : Type*} [TopologicalSpace X] (l : List C(X,Test)) :
    Continuous (fun f : X => w.W (l.map (fun a => a f))) := by
  have hc : Continuous (fun f : X => fun i : Fin l.length => l.get i f) :=
    continuous_pi fun i => (l.get i).continuous
  have he (f : X) : l.map (fun a => a f) = List.ofFn (fun i => l.get i f) := by
    simpa only [List.ofFn_get,Function.comp_def] using
      (List.map_ofFn (f := l.get) (g := fun a => a f))
  simp_rw [he]
  exact (h.tempered l.length).comp hc

include h in
theorem two_slots (l r : List Test) (p q : C(Test,Test)) :
    Continuous (fun f => w.W (l ++ p f :: q f :: r)) := by
  simpa [List.map_map,Function.comp_def] using families h
    (l.map (ContinuousMap.const Test) ++ p :: q :: r.map (ContinuousMap.const Test))

include h in
theorem on_word (l : List Test) : Continuous (fun f => M.j (ket (f :: l))) := by
  let v := fun f => M.j (ket (f :: l))
  have hj (p q : C(Test,Test)) : Continuous (fun f => ⟪v (p f),v (q f)⟫_ℂ) := by
    simp only [v,correlation,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact two_slots h _ _ p q
  have hn : Continuous (fun f => ‖v f‖^2) := by
    have he (f) : ‖v f‖^2 = RCLike.re ⟪v f,v f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    simp_rw [he]
    exact RCLike.continuous_re.comp (hj (ContinuousMap.id _) (ContinuousMap.id _))
  apply continuous_iff_continuousAt.mpr
  intro g
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun f => dist (v f) (v g)) := by
    have hfg : Continuous (fun f => RCLike.re ⟪v f,v g⟫_ℂ) :=
      RCLike.continuous_re.comp (hj (ContinuousMap.id _) (ContinuousMap.const _ g))
    have he (f) : dist (v f) (v g) = Real.sqrt
        (‖v f‖^2 - 2 * RCLike.re ⟪v f,v g⟫_ℂ + ‖v g‖^2) := by
      rw [← norm_sub_sq (𝕜 := ℂ),Real.sqrt_sq (norm_nonneg _),dist_eq_norm]
    simp_rw [he]
    exact (hn.sub (continuous_const.mul hfg) |>.add continuous_const).sqrt
  simpa only [dist_self] using hc.tendsto g

include h in
theorem continuous_field (x : domain M) :
    Continuous (fun f => (WightmanDomain.field M f x).val) := by
  obtain ⟨v,rfl⟩ := onto M x
  simp only [field_vector]
  change Continuous (fun f => M.j (prepend f v))
  induction v using WightmanDomain.induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | smul a x hx => simp only [map_smul]; exact (continuous_const (y := a)).smul hx
  | word l => simp only [prepend_ket]; exact on_word h M l

def distribution (x : domain M) : Test →L[ℝ] M.F where
  toFun f := (WightmanDomain.field M f x).val
  map_add' f g := congrArg (fun A : Module.End ℂ (domain M) => (A x).val)
    (map_add (scalar M h.toMultilinear) f g)
  map_smul' a f := congrArg (fun A : Module.End ℂ (domain M) => (A x).val)
    (map_smul (scalar M h.toMultilinear) a f)
  cont := continuous_field h M x

include h in
theorem locality (f g : Test) (sep : Separated f g) :
    Commute (WightmanDomain.field M f) (WightmanDomain.field M g) :=
  local_commutation M f g (h.local_pairs f g sep)

end
end Theory.WightmanSchwartz
