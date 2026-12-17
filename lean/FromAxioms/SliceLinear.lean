import FromAxioms.SliceSplit

/-!
# Real multilinearity of sharp vectors

Linearity holds in the spatial profiles, so two spacetime representatives
of one profile can be used interchangeably. Only ordinary products on
the imaginary axes are needed for the proof.
-/
namespace FromAxioms.SliceLinear
open BulkState (algebra)
open BulkDistribution (Test)
open SliceSections (sectionAt)
open SliceSources (Source data)
open SliceChain SliceTube
open SliceLift (ket)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open HeatWords (domain)
open PacketLift (encode project)
open SlabSpace (realization)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

theorem ket_add {x y z : Source ht} (h : x.val = y.val + z.val) :
    ket A x = ket A y + ket A z := by
  let C := realization ht
  have e : data ht x = data ht y + data ht z := Subtype.ext h
  unfold ket
  rw [e, ← map_add]
  apply congrArg (project C A)
  apply ComplexOrbit.ext
  · change (0:ℂ) = 0 + 0
    simp
  · exact map_add C.j _ _
  · change (0:C.H) = 0 + 0
    simp

theorem ket_smul {x y : Source ht} {c : ℝ} (h : x.val = c • y.val) :
    ket A x = (c:ℂ) • ket A y := by
  have e : data ht x = c • data ht y := Subtype.ext h
  unfold ket
  rw [e,← map_smul,PacketInsertion.rescale]

variable {ι : Type} {s : ι → ℝ}

theorem cons (a : Letter ι) (w : Word ι) :
    (assemble ht s (a::w)).val =
      ForwardShift.T ht (BulkPackets.clock (max 0 (fill s a.1)))
        (SliceField.field ht 0 (sectionAt 0 a.2) * (assemble ht s w).val) := rfl

theorem plus {i : Option ι} {f g h : Test} (b : sectionAt 0 f = sectionAt 0 g + sectionAt 0 h)
    (p q : Word ι) :
    (assemble ht s (p ++ (i,f)::q)).val =
      (assemble ht s (p ++ (i,g)::q)).val + (assemble ht s (p ++ (i,h)::q)).val := by
  induction p with
  | nil =>
    simp only [List.nil_append,cons,b,map_add,add_mul]
  | cons j p ih =>
    simp only [List.cons_append,cons]
    rw [ih,mul_add,map_add]

theorem scale {i : Option ι} {f g : Test} {c : ℝ}
    (b : sectionAt 0 f = c • sectionAt 0 g) (p q : Word ι) :
    (assemble ht s (p ++ (i,f)::q)).val =
      c • (assemble ht s (p ++ (i,g)::q)).val := by
  induction p with
  | nil => simp only [List.nil_append,cons,b,map_smul,smul_mul_assoc]
  | cons j p ih =>
    simp only [List.cons_append,cons]
    rw [ih,mul_smul_comm,map_smul]

variable [Fintype ι] {z : ι → ℂ}

theorem add (p q : Word ι) (i : Option ι) (f g : Test) (hz : z ∈ domain ι) :
    V A (p ++ (i,f+g)::q) z = V A (p ++ (i,f)::q) z + V A (p ++ (i,g)::q) z := by
  apply SliceTube.identity (holomorphic A _) ((holomorphic A _).add (holomorphic A _)) _ hz
  intro s hs
  simp only [Pi.add_apply,identify A _ s hs,euclidean]
  exact ket_add A (plus (map_add (sectionAt 0) f g) p q)

theorem smul (p q : Word ι) (i : Option ι) {f g : Test} {c : ℝ}
    (b : sectionAt 0 f = c • sectionAt 0 g) (hz : z ∈ domain ι) :
    V A (p ++ (i,f)::q) z = (c:ℂ) • V A (p ++ (i,g)::q) z := by
  apply SliceTube.identity (holomorphic A _) ((holomorphic A _).const_smul (c:ℂ)) _ hz
  intro s hs
  simp only [Pi.smul_apply,identify A _ s hs,euclidean]
  exact ket_smul A (scale b p q)

theorem congr (p q : Word ι) (i : Option ι) {f g : Test}
    (b : sectionAt 0 f = sectionAt 0 g) (hz : z ∈ domain ι) :
    V A (p ++ (i,f)::q) z = V A (p ++ (i,g)::q) z := by
  simpa only [Complex.ofReal_one,one_smul] using
    smul A p q i (f := f) (g := g) (c := 1) (by rw [one_smul,b]) hz

def weight (f : Test) := ‖sectionAt 0 f‖
def normalize (f : Test) := (weight f)⁻¹ • f

theorem recover (f : Test) : sectionAt 0 f = weight f • sectionAt 0 (normalize f) := by
  rw [normalize,map_smul,smul_smul]
  by_cases h : weight f = 0
  · rw [h,zero_mul,zero_smul]
    exact norm_eq_zero.mp h
  rw [mul_inv_cancel₀ h,one_smul]

theorem normalized (f : Test) : SliceInsertion.Ball 1 (normalize f) := by
  rw [SliceInsertion.Ball,normalize,map_smul,norm_smul,Real.norm_eq_abs,weight,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_le_one

def factors (w : Word ι) : ℝ := (w.map (fun a => weight a.2)).prod
def rescale (w : Word ι) : Word ι := w.map (fun a => (a.1,normalize a.2))

omit [Fintype ι] in
theorem factors_nonneg (w : Word ι) : 0 ≤ factors w := by
  induction w with
  | nil => simp [factors]
  | cons a w ih => exact mul_nonneg (norm_nonneg _) ih

omit [Fintype ι] in
theorem factors_sized (w : Word ι) : Sized 1 (rescale w) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact normalized _

theorem normalization (p w : Word ι) (hz : z ∈ domain ι) :
    V A (p ++ w) z = (factors w:ℂ) • V A (p ++ rescale w) z := by
  induction w generalizing p with
  | nil => simp [factors,rescale]
  | cons a w ih =>
    obtain ⟨i,f⟩ := a
    rw [smul A p w i (recover f) hz]
    have h := ih (p ++ [(i,normalize f)])
    simp only [List.append_assoc,List.singleton_append] at h
    rw [h,smul_smul]
    simp only [rescale,factors,List.map_cons,List.prod_cons,Complex.ofReal_mul]

theorem growth (l : ℕ) : ∃ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Word ι), w.length = l →
    VectorTube.Bound (V A w) d (B * factors w) := by
  obtain ⟨d,B,b,h⟩ := SliceTube.growth (ι := ι) A 1 l
  refine ⟨d,B,b,fun w u z y p q k => ?_⟩
  have a := h (rescale w) (by simpa [rescale] using u) (factors_sized w) z y p q k
  have e := normalization A [] w (show z ∈ domain ι from fun i => neg_pos.mp (p.trans_le (k i)))
  rw [List.nil_append,List.nil_append] at e
  rw [e,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factors_nonneg w),
    mul_assoc,mul_comm B,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (factors_nonneg w)

end
end FromAxioms.SliceLinear
