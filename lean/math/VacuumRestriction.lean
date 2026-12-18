import math.VacuumLimit
import math.WightmanCovariance

/-!
# Restricting the test labels of a positive vacuum

A map of labels need not be injective or linear. Positivity tests all
finite complex superpositions of words, including relations introduced
when labels coincide.
-/
namespace Theory.WightmanDomain
noncomputable section

variable {T S : Type*}

def relabel (f : T → S) : Words T →ₗ[ℂ] Words S :=
  Finsupp.linearCombination ℂ (fun x => ket (x.map f))

theorem relabel_ket (f : T → S) (x : List T) : relabel f (ket x) = ket (x.map f) := by
  simp [relabel,ket,Finsupp.linearCombination_single]

theorem form_relabel (W : List S → ℂ) (f : T → S) (x y : Words T) :
    form (fun l => W (l.map f)) x y = form W (relabel f x) (relabel f y) := by
  induction x using WightmanDomain.induction with
  | zero => simp
  | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
  | smul a u hu => simp only [map_smulₛₗ,RingHom.id_apply,LinearMap.smul_apply,hu]
  | word u =>
    induction y using WightmanDomain.induction with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul a v hv => simp only [map_smul,hv]
    | word v =>
      rw [relabel_ket,relabel_ket,ket,ket,ket,ket,entry,entry,List.map_append,List.map_reverse]

def Moments.restrict (w : Moments S) (f : T → S) : Moments T where
  W l := w.W (l.map f)
  unit := w.unit
  positive x := by
    rw [form_relabel]
    exact w.positive _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Gaussian vacuum associated with an arbitrary set of Hilbert vectors. -/
def gaussian (f : T → E) : Moments T := (FreeField.vacuum E).restrict f

theorem gaussian_wick (f : T → E) (l : List T) :
    (gaussian f).W l = FreeField.wick (fun i j => inner ℂ (f i) (f j)) l :=
  FreeField.wick_map f FreeField.kernel l

/-- Preserving the two-point kernel suffices for unitary implementation
on the completed vacuum space. No action on the original modes is needed. -/
theorem gaussian_symmetry {G : Type*} [Group G] [MulAction G T] (f : T → E)
    (pairs : ∀ (g : G) i j, inner ℂ (f (g • i)) (f (g • j)) = inner ℂ (f i) (f j)) :
    Nonempty (Motion (gaussian f).representation G) := by
  apply unitary
  intro g l
  rw [gaussian_wick,gaussian_wick,FreeField.wick_map]
  exact congrArg (fun B => FreeField.wick B l) (funext fun i => funext (pairs g i))

/-- Commutation of two reconstructed fields is already decided on the vacuum. -/
theorem gaussian_commute_iff (f : T → E) (i j : T) :
    Commute (field (gaussian f).representation i) (field (gaussian f).representation j) ↔
      inner ℂ (f i) (f j) = inner ℂ (f j) (f i) := by
  let M := (gaussian f).representation
  constructor
  · intro h
    have eq : field M i (field M j (Ω M)) = field M j (field M i (Ω M)) :=
      DFunLike.congr_fun h.eq (Ω M)
    have e : (gaussian f).W [i,j] = (gaussian f).W [j,i] := by
      rw [← vacuum_value M,← vacuum_value M]
      exact congrArg (fun v : domain M => inner ℂ (Ω M).val v.val) eq
    simpa only [gaussian_wick,FreeField.wick_two] using e
  · intro h
    apply local_commutation
    intro p l
    change FreeField.wick FreeField.kernel ((p ++ i :: j :: l).map f) =
      FreeField.wick FreeField.kernel ((p ++ j :: i :: l).map f)
    simp only [List.map_append,List.map_cons]
    apply sub_eq_zero.mp
    rw [FreeField.wick_exchange,FreeField.kernel,FreeField.kernel,h,sub_self,zero_mul]

end
end Theory.WightmanDomain
