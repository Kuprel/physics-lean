import FromAxioms.SliceRun

/-!
# Absolute complex times and the Gram identity

A path records absolute times. Successive differences are the inputs
of the semigroup. Moving one insertion across the inner product also
moves the origin, and the corresponding difference changes to its
reflected value. Iteration identifies every split with the same scalar
moment, including products of different lengths.
-/
namespace FromAxioms.SlicePath
open SliceRun
open BulkDistribution (Test)
open ScalarHamiltonian (K vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open ComplexClock (E mirror)
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

def path : ℂ → Row → Row
  | _, [] => []
  | p, (z,f)::u => (z-p,f)::path z u

def Origin (p : ℂ) (u : Row) := Regular (path p u)

theorem origin (p z : ℂ) (f : Test) (u : Row) :
    Origin p ((z,f)::u) ↔ Good (z-p) ∧ Origin z u := by
  rw [Origin,path,SliceRun.cons]; rfl

theorem at_head {z : ℂ} {u : Row} (h : Origin z u) (f : Test) : Origin z ((z,f)::u) :=
  (origin ..).mpr ⟨Or.inl (sub_self _),h⟩

theorem advance {p z : ℂ} (h : Good (z-p)) {u : Row} (q : Origin z u) :
    Origin p u := by
  match u with
  | [] => exact fun _ k => by cases k
  | (y,f)::v =>
    rw [origin] at q ⊢
    exact ⟨by rw [← sub_add_sub_cancel y z p]; exact q.1.add h,q.2⟩

def ket (p : ℂ) (u : Row) := run A (path p u)

theorem start {p z : ℂ} (h : Good (z-p)) {u : Row} (q : Origin z u) :
    ket A p u = E A (z-p) (ket A z u) := by
  have a (n : ℕ) : stage A n (path p u) = E A (z-p) (stage A n (path z u)) := by
    match u with
    | [] => exact (ComplexClock.stationary A _).symm
    | (y,f)::v =>
      let x := SliceInsertion.op f A n (stage A n (path y v))
      change E A (y-p) x = E A (z-p) (E A (y-z) x)
      have e : y-p = z-p + (y-z) := by ring
      exact (congrArg (fun t => E A t x) e).trans
        (ComplexClock.add A h.nonpos ((origin ..).mp q).1.nonpos x)
  exact tendsto_nhds_unique (limit A (advance h q))
    ((((E A (z-p)).continuous.tendsto _).comp (limit A q)).congr fun n => (a n).symm)

theorem step {p z : ℂ} {f : Test} {u v : Row}
    (h : Origin p ((z,f)::u)) (q : Origin (conj p) v) :
    ⟪ket A p ((z,f)::u),ket A (conj p) v⟫_ℂ =
      ⟪ket A z u,ket A (conj z) ((conj z,f)::v)⟫_ℂ := by
  obtain ⟨a,b⟩ := (origin ..).mp h
  have e : mirror (z-p) = conj p - conj z := by simp [mirror]
  have m := a.mirrored
  rw [e] at m
  rw [start A a (at_head b f),ComplexClock.adjoint A a.nonpos,e,← start A m q]
  simp only [ket,path,sub_self]
  exact transfer A b (advance m q) f

def first : Row → ℂ
  | [] => 0
  | (z,_)::_ => z

def Ordered (u : Row) := Origin (first u) u

theorem ordered {p : ℂ} {u : Row} (h : Origin p u) : Ordered u := by
  match u with
  | [] => exact h
  | (z,f)::v => exact at_head ((origin ..).mp h).2 _

def moment (u : Row) := ⟪vacuum A,ket A (first u) u⟫_ℂ

theorem vacuum_pair {p : ℂ} {u : Row} (h : Origin p u) :
    ⟪vacuum A,ket A p u⟫_ℂ = moment A u := by
  match u with
  | [] => rfl
  | (z,f)::v =>
    obtain ⟨a,b⟩ := (origin ..).mp h
    have c := a.mirrored.nonpos
    rw [start A a (at_head b f), ← ComplexClock.mirror_mirror (z-p),
      ← ComplexClock.adjoint A c,ComplexClock.stationary]
    rfl

def reflected (u : Row) := (u.map fun a => (conj a.1,a.2)).reverse

theorem gram {p : ℂ} {u v : Row} (h : Origin p u) (q : Origin (conj p) v) :
    ⟪ket A p u,ket A (conj p) v⟫_ℂ = moment A (reflected u ++ v) := by
  induction u generalizing p v with
  | nil =>
    simp only [ket,path,SliceRun.nil,reflected,List.map_nil,List.reverse_nil,List.nil_append]
    exact vacuum_pair A q
  | cons a u ih =>
    obtain ⟨z,f⟩ := a
    obtain ⟨b,c⟩ := (origin ..).mp h
    have e : mirror (z-p) = conj p - conj z := by simp [mirror]
    have m := b.mirrored
    rw [e] at m
    rw [step A h q,ih c (at_head (advance m q) f)]
    simp [reflected]

def move (a : ℂ) (u : Row) : Row := u.map fun j => (j.1+a,j.2)

theorem translate (a p : ℂ) (u : Row) : path (p+a) (move a u) = path p u := by
  induction u generalizing p with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨z,f⟩ := j
    change path (p+a) ((z+a,f)::move a u) = _
    rw [path,path,add_sub_add_right_eq_sub,ih]

theorem invariant (a : ℂ) (u : Row) : moment A (move a u) = moment A u := by
  match u with
  | [] => rfl
  | (z,f)::w =>
    unfold moment ket
    change ⟪_,run A (path (z+a) (move a ((z,f)::w)))⟫_ℂ = _
    rw [translate]
    rfl

theorem gram_zero {u v : Row} (h : Origin 0 u) (q : Origin 0 v) :
    ⟪ket A 0 u,ket A 0 v⟫_ℂ = moment A (reflected u ++ v) := by
  simpa only [map_zero] using gram A h (v := v) (by rw [map_zero]; exact q)

end
end FromAxioms.SlicePath
