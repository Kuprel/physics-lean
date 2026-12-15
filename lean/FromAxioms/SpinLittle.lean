import FromAxioms.SpinLift
import FromAxioms.HelicityCover

/-!
# The two spinor stabilizers

At rest the momentum is a positive multiple of the identity, so its
stabilizer is SU(2). At a reference light ray the lower right entry of
the triangular spinor gives exactly the square root of the plane rotation
used for half-integer helicity.
-/

namespace FromAxioms.SpinLittle
open SpinFrame SpinLift Wigner Matrix
open Complex (I)
noncomputable section

variable {m : ℝ}

abbrev Massive (hm : 0 < m) := MulAction.stabilizer Spinor (rest hm)
abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ

theorem pack_rest (hm : 0 < m) : pack (rest hm).momentum = (m:ℂ) • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rest,pack]

theorem mem_massive (hm : 0 < m) (A : Spinor) :
    A ∈ Massive hm ↔ mat A ∈ SU := by
  have e : A • rest hm = rest hm ↔ pack (A • rest hm).momentum = pack (rest hm).momentum :=
    ⟨fun h => by rw [h],fun h => Shell.ext (SpinFrame.injective h)⟩
  rw [Massive,MulAction.mem_stabilizer_iff,e,SpinOrbit.transform,pack_rest,
    Matrix.mul_smul,mul_one,Matrix.smul_mul,
    (smul_right_injective Mat (Complex.ofReal_ne_zero.mpr hm.ne')).eq_iff,
    SU,Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose,det_mat,eq_self,and_true]

def restEquiv (hm : 0 < m) : Massive hm ≃* SU where
  toFun A := ⟨mat A.1,(mem_massive hm A.1).mp A.2⟩
  invFun U :=
    let A : Spinor := ⟨U.1,(Matrix.mem_specialUnitaryGroup_iff.mp U.2).2⟩
    ⟨A,(mem_massive hm A).mpr U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev Light := MulAction.stabilizer Spinor lightRay

def down : Light →* Helicity.littleGroup where
  toFun A := ⟨project A.1,A.2⟩
  map_one' := Subtype.ext (map_one project)
  map_mul' A B := Subtype.ext (map_mul project A.1 B.1)

def move (a b t : ℝ) : Light :=
  ⟨shear a b * rot t, by
    change project (shear a b * rot t) ∈ Helicity.littleGroup
    rw [lift_move]
    exact (Helicity.move a b t).2⟩

theorem down_move (a b t : ℝ) : down (move a b t) = Helicity.move a b t :=
  Subtype.ext (lift_move a b t)

theorem exists_move (A : Light) : ∃ a b t, A = move a b t := by
  obtain ⟨a,b,t,e⟩ := Helicity.exists_move (down A)
  have h : project A.1 = project (shear a b * rot t) := by
    rw [lift_move]
    exact congrArg Subtype.val e
  rcases (fiber _ _).mp h with same | neg
  · exact ⟨a,b,t,Subtype.ext same⟩
  refine ⟨a,b,t+2*Real.pi,Subtype.ext ?_⟩
  change A.1 = shear a b * rot _
  rw [rot_add,rot_two_pi,mul_neg_one,mul_neg,neg]

theorem triangular (A : Light) : mat A.1 1 0 = 0 := by
  obtain ⟨a,b,t,rfl⟩ := exists_move A
  change mat (shear a b * rot t) 1 0 = 0
  rw [mat_mul,mat_rot]
  simp [mat,shear,Qubit.U,Matrix.mul_apply,Fin.sum_univ_two]

def entry : Light →* ℂ where
  toFun A := mat A.1 1 1
  map_one' := by change mat 1 1 1 = 1; rw [mat_one]; rfl
  map_mul' A B := by
    change mat (A.1 * B.1) 1 1 = _
    rw [mat_mul,Matrix.mul_apply,Fin.sum_univ_two,triangular,zero_mul,zero_add]

theorem entry_move (a b t : ℝ) : entry (move a b t) = Complex.exp ((t/2:ℝ)*I) := by
  change mat (shear a b * rot t) 1 1 = _
  rw [mat_mul,mat_rot]
  simp [mat,shear,Qubit.U,Matrix.mul_apply,Fin.sum_univ_two]

theorem entry_square (A : Light) : entry.toHomUnits A ^ 2 = Helicity.phaseHom (down A) := by
  obtain ⟨a,b,t,rfl⟩ := exists_move A
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,down_move,HelicityCover.phase_move]
  change entry (move a b t) ^ 2 = _
  rw [entry_move,sq,← Complex.exp_add]
  push_cast
  ring_nf

def identify : Light →* HelicityCover.cover where
  toFun A := ⟨(down A,entry.toHomUnits A),entry_square A⟩
  map_one' := Subtype.ext (Prod.ext (map_one down) (map_one entry.toHomUnits))
  map_mul' A B := Subtype.ext (Prod.ext (map_mul down A B) (map_mul entry.toHomUnits A B))

theorem identify_move (a b t : ℝ) :
    identify (move a b t) = HelicityCover.translation a b * HelicityCover.turn t := by
  apply HelicityCover.ext
  · exact (down_move a b t).trans (Helicity.shift_mul_rotation a b t).symm
  · rw [map_mul,show HelicityCover.root (HelicityCover.translation a b) = 1 from rfl,one_mul]
    exact Units.ext (entry_move a b t)

theorem injective : Function.Injective identify := by
  intro A B h
  have p : project A.1 = project B.1 :=
    congrArg (fun g => (HelicityCover.project g).1) h
  rcases (fiber _ _).mp p with pos|neg
  · exact Subtype.ext pos
  have e : mat A.1 1 1 = mat B.1 1 1 :=
    congrArg (fun g => (HelicityCover.root g : ℂ)) h
  rw [neg,mat_neg,Matrix.neg_apply] at e
  exact False.elim ((neg_ne_self.mpr (entry.toHomUnits B).ne_zero) e)

theorem onto : Function.Surjective identify := by
  intro g
  obtain ⟨a,b,t,h⟩ := Helicity.exists_move (HelicityCover.project g)
  rcases (HelicityCover.same_project (identify (move a b t)) g).mp
      (h.trans (down_move a b t).symm) with pos|neg
  · exact ⟨_,pos.symm⟩
  · refine ⟨move a b (t+2*Real.pi),?_⟩
    rw [neg,identify_move,identify_move,mul_assoc,HelicityCover.turn_add]

def lightEquiv : Light ≃* HelicityCover.cover :=
  MulEquiv.ofBijective identify ⟨injective,onto⟩

end
end FromAxioms.SpinLittle
