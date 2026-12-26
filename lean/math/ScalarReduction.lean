import math.ScalarPackets

/-!
# LSZ reduction for stable scalar wave packets

Use the usual weak asymptotic creation and annihilation conditions on
disjoint packets, as in Buchholz and Dybalski, arXiv:math-ph/0509047,
§3. This is the reduction step. Existence of the asymptotic fields is a
separate scattering-theory input. No mass-shell limit of a correlator is
assumed.

The oriented energy gap is E − √(m² + |p|²), with the incoming Fourier
argument reversed. Each packet has already been smeared in spatial
momentum. The normal-variable test is exactly −2πi times that gap times
a delta sequence and the Fourier transform of a normalized time profile
(ShellSmearing.symbol and ShellSmearing.restriction). Time ordering only
enters for disjoint temporal supports. Contact terms at finite times may
be arbitrary. Take successive distributional restrictions.
-/
namespace Theory.ScalarReduction
open Filter Topology ContinuousLinearMap ScalarPackets ShellSmearing
open scoped InnerProductSpace
noncomputable section

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An outgoing insertion is on the bra, an incoming one on the ket. -/
def insertAt (out : Bool) (A B : E →L[ℂ] E) :=
  if out then (adjoint A).comp B else B.comp A

def tests (w : α → Window) (labels : List α) (times : List ℝ) :=
  labels.zipWith (fun l t => (l,amputate (w l) t)) times

/-- The weak conditions concern a single translated field acting on
a scattering state. They involve neither a time-ordered product with
other fields nor an amputated Green function. -/
def Weak (v : ℝ → E) (x : E) :=
  ∀ u : E, Tendsto (fun t => ⟪u,v t⟫_ℂ) atTop (𝓝 ⟪u,x⟫_ℂ)

structure Fields (D : Theory α E) where
  w : α → Window
  product : List (α × Test) → E →L[ℂ] E
  empty : product [] = ContinuousLinearMap.id ℂ E
  linear : ∀ l rest, IsLinearMap ℂ (fun f : Test => product ((l,f) :: rest))
  direct : α → ℝ → E →L[ℂ] E
  opposite : α → ℝ → E →L[ℂ] E
  order : ∀ l ls ts, ∀ᶠ t in atTop,
    let R := tests w ls ts
    product ((l,shift (w l) t)::R) =
      insertAt (D.outgoing l) (direct l t) (product R) ∧
    product ((l,shift (w l) (-t))::R) =
      insertAt (!D.outgoing l) (opposite l t) (product R)
  creation : ∀ l used, l ∉ used → used.Nodup →
    Weak (fun t => direct l t (D.raw (D.outgoing l) used))
      (D.create l (D.particle l) (D.raw (D.outgoing l) used))
  annihilation : ∀ l used, l ∉ used → used.Nodup →
    Weak (fun t => opposite l t (D.raw (!D.outgoing l) used)) 0

variable {D : Theory α E}

omit [CompleteSpace E] in
theorem Weak.left {v : ℝ → E} {x : E} (h : Weak v x) (u : E) :
    Tendsto (fun t => ⟪v t,u⟫_ℂ) atTop (𝓝 ⟪x,u⟫_ℂ) := by
  simpa only [← starRingEnd_apply,inner_conj_symm] using! (h u).star

theorem Weak.right {v : ℝ → E} {x : E} (h : Weak v x) (u : E) (B : E →L[ℂ] E) :
    Tendsto (fun t => ⟪u,B (v t)⟫_ℂ) atTop (𝓝 ⟪u,B x⟫_ℂ) := by
  simpa only [adjoint_inner_left] using! h (adjoint B u)

def matrix (D : Theory α E) (used : List α) (B : E →L[ℂ] E) :=
  ⟪D.raw true used,B (D.raw false used)⟫_ℂ

theorem step (F : Fields D) {l : α} {used : List α} (hn : l ∉ used)
    (hd : used.Nodup) (B : E →L[ℂ] E) :
    Tendsto (fun t =>
      matrix D used (insertAt (D.outgoing l) (F.direct l t) B) -
      matrix D used (insertAt (!D.outgoing l) (F.opposite l t) B)) atTop
      (𝓝 (matrix D (l::used) B)) := by
  have hp := F.creation l used hn hd
  have hm := F.annihilation l used hn hd
  cases h : D.outgoing l
  · rw [h] at hp hm
    simpa [matrix,insertAt,adjoint_inner_right,Theory.raw,Theory.state,h] using!
      (hp.right (D.raw true used) B).sub (hm.left (B (D.raw false used)))
  · rw [h] at hp hm
    simpa [matrix,insertAt,adjoint_inner_right,Theory.raw,Theory.state,h] using!
      (hp.left (B (D.raw false used))).sub (hm.right (D.raw true used) B)


def green (F : Fields D) (used ls : List α) (ts : List ℝ) :=
  matrix D used (F.product (tests F.w ls ts))

theorem one_leg (F : Fields D) {l : α} {used : List α} (hn : l ∉ used)
    (hd : used.Nodup) (ls : List α) (ts : List ℝ) :
    Tendsto (fun t => green F used (l::ls) (t::ts)) atTop
      (𝓝 (green F (l::used) ls ts)) := by
  apply (step F hn hd (F.product (tests F.w ls ts))).congr'
  filter_upwards [F.order l ls ts] with t he
  change _ = matrix D used (F.product ((l,amputate (F.w l) t) :: tests F.w ls ts))
  rw [amputate,(F.linear l (tests F.w ls ts)).map_sub,he.1,he.2]
  simp [matrix,inner_sub_right]

/-- A successive limit, with the first listed variable taken first. -/
def Restricts : ℕ → (List ℝ → ℂ) → ℂ → Prop
  | 0, f, z => f [] = z
  | n+1, f, z => ∃ g : List ℝ → ℂ,
      (∀ ts, ts.length = n → Tendsto (fun t => f (t::ts)) atTop (𝓝 (g ts))) ∧
      Restricts n g z

theorem reduce (F : Fields D) (ls used : List α) (hd : (ls.reverse ++ used).Nodup) :
    Restricts ls.length (green F used ls)
      (matrix D (ls.reverse ++ used) (ContinuousLinearMap.id ℂ E)) := by
  induction ls generalizing used with
  | nil => simp [Restricts,green,tests,F.empty]
  | cons l ls ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at hd ⊢
    have h := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1)
    exact ⟨green F (l::used) ls,fun ts _ => one_leg F h.1 h.2 ls ts, ih (l::used) hd⟩

/-- LSZ with one √Z per leg on the scattering-amplitude side.
On the left all insertions are in a vacuum time-ordered correlator. -/
theorem lsz (F : Fields D) (ls : List α) (hd : ls.Nodup) :
    Restricts ls.length
      (fun ts => ⟪D.vacuum,F.product (tests F.w ls ts) D.vacuum⟫_ℂ)
      (((ls.map D.weight).prod:ℝ) * D.amplitude ls.reverse) := by
  have e := reduce F ls [] (by simpa using hd)
  rw [List.append_nil] at e
  have eq : matrix D ls.reverse (ContinuousLinearMap.id ℂ E) =
      ((ls.map D.weight).prod:ℝ) * D.amplitude ls.reverse := by
    simpa only [List.map_reverse,List.prod_reverse] using! D.overlap ls.reverse
  rw [eq] at e
  exact e


end
end Theory.ScalarReduction
