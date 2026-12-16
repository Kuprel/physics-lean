import FromAxioms.SymanzikSector
import FromAxioms.SectorScale

/-!
# Finiteness by sector forest subtraction in four dimensions

Use the projective Schwinger representation for massive scalar graphs
with unit propagator powers. In each Hepp ordering the ultraviolet faces
are a nested flag of edge sets. Different orders include incomparable,
overlapping sets. Apply the Taylor finite part at every singular face
of each flag, with the overall momentum subtraction of SectorScale.
This is a sector prescription. No identification of finite parts in
different renormalization schemes is needed.

The Jacobian contributes x_i^(k−1) for a block of k smaller lines,
and U⁻² contributes x_i^(−2h), with h the loop number of the block.
The proof factors these powers out of the actual Symanzik polynomials
before any face subtraction. The remaining denominator is strictly
positive even where several coordinates are zero.
-/
namespace FromAxioms.ForestSubtraction
open HeppSector SymanzikSector FaceTaylor Finset MeasureTheory Filter Topology
noncomputable section
variable {n : ℕ}

def jac (i : Edge n) := cut i - 1
def pole (w : Order n) (T : Finset (Edge n)) (i : Edge n) :=
  2 * degree w T i - jac i
def gain (w : Order n) (T : Finset (Edge n)) (i : Edge n) :=
  jac i - 2 * degree w T i

def powers (f : Edge n → ℕ) (x : Point (Edge n)) := ∏ i, x i ^ f i

theorem powers_regular (f : Edge n → ℕ) : Regular (powers f) :=
  Regular.prod _ (F := fun i x => x i ^ f i) (fun i _ => (Regular.coord i).pow _)

theorem balance (w : Order n) (T : Finset (Edge n)) (x : Point (Edge n)) :
    powers jac x * powers (pole w T) x = powers (gain w T) x * (leading w T x)^2 := by
  unfold powers leading
  rw [← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul,← pow_add,← pow_add]
  congr 1
  unfold pole gain
  omega

variable (G : Graph n) (w : Order n) (T : Finset (Edge n))

def raw (x : Point (Edge n)) :=
  powers jac x * SectorScale.scale (n+1) G.loops (G.mass w x)
    (G.V w x / G.U w x) (x (Fin.last n)) / G.U w x ^ 2

def smoothPart (x : Point (Edge n)) :=
  powers (gain w T) x * SectorScale.scale (n+1) G.loops (G.mass w x)
    (G.cutPart w T x / G.treePart w T x) (x (Fin.last n)) / G.treePart w T x ^ 2

theorem split (best : G.trees.Best (weight w) T) (x : Point (Edge n)) (hx : ∀ i, 0 < x i) :
    raw G w x = smoothPart G w T x / powers (pole w T) x := by
  have hl : 0 < leading w T x := prod_pos fun i _ => pow_pos (hx i) _
  have hp : 0 < powers (pole w T) x := prod_pos fun i _ => pow_pos (hx i) _
  have he := (eq_div_iff hp.ne').mpr (balance w T x)
  obtain ⟨hu,hv⟩ := G.factor w T best x
  rw [raw,smoothPart,hv,hu,mul_div_mul_left _ _ hl.ne',he,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem finite_part (ht : T ∈ G.trees.bases) : Regular (smoothPart G w T) := by
  have h := G.tree_pos w T ht
  have ha := G.tree_regular w T
  have hb := (G.cut_regular w T).div ha (fun x hx => (h x hx).ne')
  have hq := SectorScale.regular (n+1) G.loops (G.mass_regular w) hb
    (Regular.coord (Fin.last n)) (G.mass_pos w)
    (fun x hx => div_nonneg (G.cut_nonneg w T x hx) (h x hx).le)
    (fun _ hx => hx.1 _)
  exact ((powers_regular _).mul hq).div (ha.pow 2) (fun x hx => pow_ne_zero 2 (h x hx).ne')

/-- The forest relation includes an exact identity with the input
integrand off the faces. All edge orderings occur, with no condition
that the superficially divergent subgraphs of G be nested. -/
def Subtracted (q : Order n → Fn (Edge n)) :=
  ∀ w, ∃ T ∈ G.trees.bases, G.trees.Best (weight w) T ∧
    (∀ x, (∀ i, 0 < x i) → raw G w x = smoothPart G w T x / powers (pole w T) x) ∧
    Forest (pole w T) univ.toList (smoothPart G w T) (q w)

theorem forests : ∃ q, Subtracted G q := by
  have h (w : Order n) : ∃ q, ∃ T ∈ G.trees.bases, G.trees.Best (weight w) T ∧
      (∀ x, (∀ i, 0 < x i) → raw G w x = smoothPart G w T x / powers (pole w T) x) ∧
      Forest (pole w T) univ.toList (smoothPart G w T) q := by
    obtain ⟨T,ht,best⟩ := greedy G.trees w
    obtain ⟨q,_,e⟩ := iterate (pole w T) univ.toList (finite_part G w T ht)
    exact ⟨q,T,ht,best,split G w T best,e⟩
  exact ⟨fun w => (h w).choose,fun w => (h w).choose_spec⟩


theorem sector_finite {q : Order n → Fn (Edge n)} (h : Subtracted G q) (w : Order n) :
    IntegrableOn (q w) (cube _) := by
  obtain ⟨T,ht,_,_,hf⟩ := h w
  have aux {f g : Fn (Edge n)} {is : List (Edge n)}
      (e : Forest (pole w T) is f g) (r : Regular f) : Regular g := by
    induction e with
    | empty => exact r
    | next _ h _ ih => exact ih h
  exact (aux hf (finite_part G w T ht)).finite

def box (n : ℕ) := {x : Point (Edge n) | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1}

def sector (f : Fn (Edge n)) (δ : ℝ) :=
  ∫ x in box n, (Set.Ici (fun _ => δ)).indicator f x

theorem remove_cutoff {f : Fn (Edge n)} (h : IntegrableOn f (cube _)) :
    Tendsto (sector f) (𝓝[>] 0) (𝓝 (∫ x in box n, f x)) := by
  classical
  have hf : IntegrableOn f (box n) :=
    h.mono_set (fun x hx => ⟨fun i => (hx i).1.le,fun i => (hx i).2⟩)
  have hm : MeasurableSet (box n) := by
    have e : box n = ⋂ i, (fun x : Point (Edge n) => x i) ⁻¹' Set.Ioc 0 1 := by
      ext x; simp [box]
    rw [e]
    exact MeasurableSet.iInter fun i => (continuous_apply i).measurable measurableSet_Ioc
  unfold sector
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun _ => (hf.integrable.indicator measurableSet_Ici).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun x => by
      rw [Set.indicator_apply]; split <;> simp
  · filter_upwards [ae_restrict_mem hm] with x hx
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ ≤ x i :=
      Filter.eventually_all.mpr fun i => (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hx i).1))
    exact he.mono fun δ hδ => (Set.indicator_of_mem (show x ∈ Set.Ici (fun _ => δ) from hδ) f).symm

def cutoff (q : Order n → Fn (Edge n)) (δ : ℝ) := ∑ w, sector (q w) δ
def value (q : Order n → Fn (Edge n)) := ∑ w, ∫ x in box n, q w x

theorem graph_finite {q : Order n → Fn (Edge n)} (h : Subtracted G q) :
    Tendsto (cutoff q) (𝓝[>] 0) (𝓝 (value q)) :=
  tendsto_finsetSum _ fun w _ => remove_cutoff (sector_finite G h w)

/-- Arbitrary finite graph sum at a perturbative order. The graphs can
have different sizes. Symmetry factors and couplings enter as weights. -/
theorem order_finite {J : Type} [Fintype J] (lines : J → ℕ)
    (graphs : ∀ j, Graph (lines j)) (weight : J → ℝ) :
    ∃ q : ∀ j, Order (lines j) → Fn (Edge (lines j)),
      (∀ j, Subtracted (graphs j) (q j)) ∧
      (∀ j w, IntegrableOn (q j w) (cube _)) ∧
      Tendsto (fun δ => ∑ j, weight j * cutoff (q j) δ) (𝓝[>] 0)
        (𝓝 (∑ j, weight j * value (q j))) := by
  choose q h using fun j => forests (graphs j)
  exact ⟨q,h,fun j => sector_finite _ (h j),tendsto_finsetSum _
    (fun j _ => (graph_finite _ (h j)).const_mul (weight j))⟩



/-- Even when two subgraphs overlap, each is a block in some sector.
Incomparable blocks need not be subtracted in the same flag. -/
theorem coverage (S : Finset (Edge n)) (hs : S.Nonempty) (hp : S ⊂ univ) :
    ∃ w : Order n, ∃ i, block w i = S := by
  have hc := card_lt_card hp
  rw [card_univ,Fintype.card_fin] at hc
  have hn := card_pos.mpr hs
  let k : Edge n := ⟨S.card,hc⟩
  let i : Edge n := ⟨S.card-1,by omega⟩
  obtain ⟨w,he⟩ := Equiv.Perm.exists_map_finset_eq S (Iio k) (by rw [Fin.card_Iio])
  have hi : cut i = k.val := by unfold cut i k; dsimp; split <;> omega
  refine ⟨w,i,?_⟩
  ext e
  have h : w e ∈ Iio k ↔ e ∈ S := by rw [← he,mem_map_equiv,w.symm_apply_apply]
  simpa only [block,mem_filter,mem_univ,true_and,hi,weight,mem_Iio,Fin.lt_def] using! h


end
end FromAxioms.ForestSubtraction
