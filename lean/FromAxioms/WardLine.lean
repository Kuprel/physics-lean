import FromAxioms.QEDScattering

/-!
# A charge-stripped photon inserted along a QED fermion line

Fix the loop momenta. Read a line from the outgoing end to the incoming
end, so the factors to the left of an insertion carry the extra momentum.
Each link is a momentum-independent matrix followed by a free propagator
with momentum p plus a fixed offset. An end matrix can multiply on the right.
-/
namespace FromAxioms.WardTakahashi
noncomputable section
open FromAxioms.QEDScattering
open FromAxioms.Soft (slash dot gam)

abbrev Vertex := Fin 4 → SpinMatrix

def contract (q : Four) (v : Vertex) : SpinMatrix := slash v q

def regular (m : ℝ) (p : Four) := dot p p + m^2 ≠ 0

theorem bare (m : ℝ) (p q : Four) :
    contract q gam = dirac m (p+q) - dirac m p := by
  rw [← vertex_identity,add_sub_cancel_left]
  rfl

theorem collapse {m : ℝ} {p q : Four} (h : regular m p) (h' : regular m (p+q)) :
    electron m (p+q) * contract q gam * electron m p =
      electron m p - electron m (p+q) := by
  rw [bare m p q,mul_sub,sub_mul,(electron_inverse m _ h').2,one_mul,
    mul_assoc,(electron_inverse m _ h).1,mul_one]

abbrev Link := SpinMatrix × Four

def chain (m : ℝ) (p : Four) : List Link → SpinMatrix
  | [] => 1
  | (A,k) :: l => A * electron m (p+k) * chain m p l

def attach (m : ℝ) (p q : Four) : List Link → Vertex
  | [] => fun _ => 0
  | (A,k) :: l => fun μ =>
      A * (electron m (p+q+k) * gam μ * electron m (p+k)) * chain m p l +
      A * electron m (p+q+k) * attach m p q l μ

def admissible (m : ℝ) (p : Four) (l : List Link) :=
  ∀ t ∈ l, regular m (p+t.2)

theorem telescoping {m : ℝ} {p q : Four} {l : List Link}
    (h : admissible m p l) (h' : admissible m (p+q) l) :
    contract q (attach m p q l) = chain m p l - chain m (p+q) l := by
  induction l with
  | nil => simp [contract,slash,attach,chain]
  | cons t l ih =>
    obtain ⟨A,k⟩ := t
    have h₁ : regular m (p+k) := h (A,k) (by simp)
    have h₂ : regular m (p+q+k) := h' (A,k) (by simp)
    have hc : electron m (p+q+k) * contract q gam * electron m (p+k) =
        electron m (p+k) - electron m (p+q+k) := by
      rw [add_right_comm] at h₂ ⊢
      exact collapse h₁ h₂
    specialize ih (fun t ht => h t (.tail _ ht)) (fun t ht => h' t (.tail _ ht))
    have hs : contract q (attach m p q ((A,k)::l)) =
        A * (electron m (p+q+k) * contract q gam * electron m (p+k)) * chain m p l +
        A * electron m (p+q+k) * contract q (attach m p q l) := by
      simp only [contract,slash,attach,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
        Matrix.smul_mul,smul_add,Finset.sum_add_distrib]
    rw [hs,hc,ih,chain,chain,mul_sub,sub_mul,mul_sub]
    abel


/-- The two one-loop integrands before contraction with the regulated photon
tensor. Identical photon weights can be applied to the two sides. -/
def selfIntegrand (m : ℝ) (p k : Four) (a b : Fin 4) : SpinMatrix :=
  gam a * electron m (p-k) * gam b

def vertexIntegrand (m : ℝ) (p q k : Four) (a b : Fin 4) : Vertex :=
  fun μ => gam a * (electron m (p+q-k) * gam μ * electron m (p-k)) * gam b

theorem one_loop {m : ℝ} {p q k : Four} (a b : Fin 4)
    (h : regular m (p-k)) (h' : regular m (p+q-k)) :
    contract q (vertexIntegrand m p q k a b) =
      selfIntegrand m p k a b - selfIntegrand m (p+q) k a b := by
  have hc : electron m (p+q-k) * contract q gam * electron m (p-k) =
      electron m (p-k) - electron m (p+q-k) := by
    rw [add_sub_right_comm] at h' ⊢
    exact collapse h h'
  calc
    _ = gam a * (electron m (p+q-k) * contract q gam * electron m (p-k)) * gam b := by
      simp only [contract,slash,vertexIntegrand,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
        Matrix.smul_mul]
    _ = _ := by rw [hc,mul_sub,sub_mul,selfIntegrand,selfIntegrand]


end
end FromAxioms.WardTakahashi
