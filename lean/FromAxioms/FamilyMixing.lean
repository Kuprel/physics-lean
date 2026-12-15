import FromAxioms.HiggsTerms

/-!
# Which family counts allow a complex quark quartet?

Use one Higgs doublet, identical copies of the charged family and arbitrary
full-rank up and down Yukawa matrices with positive distinct singular
values. Anomaly cancellation and a nonreal mixing quartet hold together
exactly for n ≥ 3. The allowed mixing is unchanged when the singular values
are varied. Two explicit spectra at n = 3 give different mass ratios.
-/
namespace FromAxioms.FamilyMixing
open Matrix Charges AnomalyTraces HiggsTerms
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def CP (V : Mat n) := ∃ i k j l, (V i j * V k l * star (V i l * V k j)).im ≠ 0

theorem minimum {V : Mat n} (hV : V * Vᴴ = 1) (hcp : CP V) : 3 ≤ n := by
  obtain ⟨i,k,j,l,h⟩ := hcp
  have realPair (a b : ℂ) : (a * b * star (b * a)).im = 0 := by
    rw [mul_comm b a,Complex.star_def,Complex.mul_conj,Complex.ofReal_im]
  by_cases hik : i = k
  · subst k
    exact False.elim (h (realPair _ _))
  by_cases hjl : j = l
  · subst l
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_im] at h
    exact False.elim (h rfl)
  by_contra! small
  have all : ({j,l} : Finset (Fin n)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hjl]; omega)
  let w : Fin n → ℂ := fun a => V i a * star (V k a)
  have hz : ∑ a, w a = 0 := by
    simpa [mul_apply,w,one_apply,hik] using congrArg (fun X : Mat n => X i k) hV
  rw [← all, Finset.sum_pair hjl] at hz
  have he : V i j * V k l * star (V i l * V k j) = w j * star (w l) := by
    simp only [w,star_mul,star_star]
    ring
  rw [he,eq_neg_of_add_eq_zero_left hz,neg_mul,Complex.star_def,Complex.mul_conj] at h
  simp at h

/-- A phase of i on the uniform mode and identity on its orthogonal complement. -/
def phase (n : ℕ) : ℂ := (Complex.I - 1) / (n : ℂ)
def rotation (n : ℕ) : Mat n := 1 + Matrix.of fun _ _ => phase n

theorem unitary (hn : 0 < n) : rotation n * (rotation n)ᴴ = 1 := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : star (phase n) + phase n + (n:ℂ) * (phase n * star (phase n)) = 0 := by
    simp only [phase,Complex.star_def,map_div₀,map_sub,map_natCast,map_one,Complex.conj_I]
    field_simp
    linear_combination -Complex.I_sq
  rw [rotation,conjTranspose_add,conjTranspose_one,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply,conjTranspose_apply,of_apply,mul_apply,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination e

theorem violates (hn : 3 ≤ n) : CP (rotation n) := by
  let i : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,by omega⟩
  have hik : i ≠ k := by simp [i,k]
  refine ⟨i,k,i,k,?_⟩
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hz : phase n = (Complex.I - 1) / ((n : ℝ) : ℂ) := by simp [phase]
  simp only [rotation,Matrix.add_apply,one_apply,ite_true,if_neg hik,
    if_neg hik.symm,of_apply,zero_add,hz,Complex.star_def,Complex.mul_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  apply ne_of_gt
  field_simp
  nlinarith [mul_pos hp (sub_pos.mpr hn')]

def Spectrum (s : Fin n → ℝ) := (∀ i, 0 < s i) ∧ Function.Injective s

/-- A nonsingular Yukawa matrix with a singular value decomposition. -/
def Sector (Y U : Mat n) (s : Fin n → ℝ) :=
  IsUnit Y ∧ Spectrum s ∧ U * Uᴴ = 1 ∧
    ∃ W : Mat n, W * Wᴴ = 1 ∧ Y = U * diagonal (fun i => (s i : ℂ)) * Wᴴ

def allowed (u d : Fin n → ℝ) (V : Mat n) :=
  ∃ Yu Yd Uu Ud : Mat n, Sector Yu Uu u ∧ Sector Yd Ud d ∧ V = Uuᴴ * Ud

def mixing (n : ℕ) := {V : Mat n | ∃ u d, allowed u d V}

theorem sector {s : Fin n → ℝ} (hs : Spectrum s) {U : Mat n} (hu : U * Uᴴ = 1) :
    Sector (U * diagonal (fun i => (s i : ℂ))) U s := by
  refine ⟨?_,hs,hu,1,by simp,by simp⟩
  apply (isUnit_iff_exists_inv.mpr ⟨Uᴴ,hu⟩).mul
  rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (hs.1 i).ne')

theorem arbitrary_masses {u d : Fin n → ℝ} (hu : Spectrum u) (hd : Spectrum d) (V : Mat n) :
    allowed u d V ↔ V * Vᴴ = 1 := by
  constructor
  · rintro ⟨Yu,Yd,Uu,Ud,h₁,h₂,rfl⟩
    have hx : Uuᴴ * Uu = 1 := mul_eq_one_comm.mp h₁.2.2.1
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Uuᴴ Ud,h₂.2.2.1,mul_one,hx]
  · intro hv
    exact ⟨_,_,1,V,sector hu (by simp),sector hd hv,by simp⟩

def masses (n : ℕ) (i : Fin n) := (i.val : ℝ) + 1

theorem spectrum (n : ℕ) : Spectrum (masses n) := by
  refine ⟨fun i => by unfold masses; positivity,?_⟩
  intro i j he
  exact Fin.ext (Nat.cast_injective (add_right_cancel he : (i.val : ℝ) = j.val))

theorem mixing_iff (V : Mat n) : V ∈ mixing n ↔ V * Vᴴ = 1 := by
  constructor
  · rintro ⟨u,d,h⟩
    have ⟨_,_,_,_,hu,hd,_⟩ := h
    exact (arbitrary_masses hu.2.1 hd.2.1 V).mp h
  · exact fun h => ⟨_,_,(arbitrary_masses (spectrum n) (spectrum n) V).mpr h⟩

theorem anomaly_free (n : ℕ) :
    Consistent (List.replicate n (family (2/3) (-1))).flatten := by
  have h := (charges_forced (2/3) (-1)).mpr ⟨rfl,rfl⟩
  induction n with
  | zero => simp [Consistent,strongSum,weakSum,gravitySum,cubicSum]
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,Consistent,strongSum_append,
      weakSum_append,gravitySum_append,cubicSum_append]
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]

theorem families (n : ℕ) (hn : 0 < n) :
    (Consistent (List.replicate n (family (2/3) (-1))).flatten ∧
      ∃ V ∈ mixing n, CP V) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨_,V,hv,hcp⟩
    exact minimum ((mixing_iff V).mp hv) hcp
  · exact fun h => ⟨anomaly_free n,rotation n,(mixing_iff _).mpr (unitary hn),violates h⟩

/-- For these charges a single doublet works for all family indices.
The two up spectra share the down spectrum and the same mixing matrix. -/
theorem two_spectra :
    (-left (2/3) (-1) .quark + charge .conjugate + right (2/3) (-1) .up = 0 ∧
     -left (2/3) (-1) .quark + charge .direct + right (2/3) (-1) .down = 0) ∧
    ∃ (u u' d : Fin 3 → ℝ) (V : Mat 3),
      allowed u d V ∧ allowed u' d V ∧ CP V ∧ u 1 / u 0 ≠ u' 1 / u' 0 := by
  have hc := (family_cancel (2/3) (-1)).mpr ⟨rfl,rfl⟩
  have h : Spectrum (![1,3,5] : Fin 3 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at e
  refine ⟨⟨(yukawa hc _ _ _).mpr (by decide),(yukawa hc _ _ _).mpr (by decide)⟩,
    masses 3,![1,3,5],masses 3,rotation 3,
    (arbitrary_masses (spectrum 3) (spectrum 3) _).mpr (unitary (by decide)),
    (arbitrary_masses h (spectrum 3) _).mpr (unitary (by decide)),violates (by decide),?_⟩
  norm_num [masses]

end
end FromAxioms.FamilyMixing
