import math.EventSpanSqueeze

/-!
# Open sets that suffice for a radial prediction

The numerical inequalities use only three local output vectors.
They persist if the inferred values are restricted to sufficiently
small neighborhoods.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

abbrev Points := Point × Point × Point
abbrev Result := Sparse.Triple × ℝ

def output (p : Point) (m : ℝ) : Result := (p.1,lapse p/m^2)
def conclusion {G : Exterior} (U : Factor G) (F : Flash G) : Result :=
  (Sparse.result F,U.D F.o*G.F F.x)

variable {G : Exterior} {U : Factor G} {B : Flash G}

theorem requested {V : Set Result} (h : V ∈ 𝓝 (conclusion U B)) :
    ∃ l u, multiplier U B.o ∈ Ioo l u ∧
      ∃ S ∈ 𝓝 (point U B), ∀ a ∈ S, ∀ v ∈ Ioo l u, output a v ∈ V := by
  have x := (positive U B.outer).ne'
  have k : ContinuousAt (fun p : Point × ℝ => output p.1 p.2) (point U B,multiplier U B.o) := by
    unfold output lapse
    fun_prop (disch := first | exact x | exact pow_ne_zero _ x)
  have e : output (point U B) (multiplier U B.o) = conclusion U B :=
    Prod.ext rfl (radial_value U B)
  rw [← e] at h
  obtain ⟨S,b,R,q,w⟩ := mem_nhds_prod_iff.mp (k.preimage_mem_nhds h)
  obtain ⟨l,u,v,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp q
  exact ⟨l,u,v,S,b,fun x j y p => @w (x,y) ⟨j,g p⟩⟩

variable {l u : ℝ} {a b c : Point}

theorem open_test (m : 0 < radius a) (h : separates a b c l u) :
    ∀ᶠ z : Points in 𝓝 (a,b,c), separates z.1 z.2.1 z.2.2 l u := by
  obtain ⟨x,y,k,t⟩ := h
  have p : (0:ℝ) < radius c := m.trans (x.trans y)
  have w : Continuous radius := by unfold radius; fun_prop
  have v : ContinuousAt (fun z : Points => lower z.1 z.2.1) (a,b,c) := by
    have r := (sub_pos.mpr x).ne'
    have s := m.ne'
    unfold lower secant factorAt lapse radius
    unfold radius at r s
    fun_prop (disch := first | exact r | exact s | exact pow_ne_zero _ s)
  have v' : ContinuousAt (fun z : Points => upper z.2.1 z.2.2) (a,b,c) := by
    have r := (sub_pos.mpr y).ne'
    have s := p.ne'
    unfold upper secant factorAt lapse radius
    unfold radius at r s
    fun_prop (disch := first | exact r | exact s | exact pow_ne_zero _ s)
  have A : Tendsto id (𝓝 (a,b,c)) (𝓝 (a,b,c)) := tendsto_id
  have L := (w.tendsto a).comp A.fst_nhds
  have M := (w.tendsto b).comp A.snd_nhds.fst_nhds
  have R := (w.tendsto c).comp A.snd_nhds.snd_nhds
  filter_upwards [L.eventually_lt M x,M.eventually_lt R y,v.tendsto.eventually_const_lt k,
    v'.tendsto.eventually_lt_const t] with z i j o q using ⟨i,j,o,q⟩

theorem split_test (m : 0 < radius a) (h : separates a b c l u)
    {V : Set Result} {S : Set Point} (s : S ∈ 𝓝 b)
    (w : ∀ x ∈ S, ∀ v ∈ Ioo l u, output x v ∈ V) :
    ∃ X ∈ 𝓝 a, ∃ Y ∈ 𝓝 b, ∃ Z ∈ 𝓝 c,
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z,
        separates x y z l u ∧ ∀ v ∈ Ioo l u, output y v ∈ V := by
  obtain ⟨X,i,T,k,d⟩ := mem_nhds_prod_iff.mp (open_test m h)
  obtain ⟨Y,j,Z,n,e⟩ := mem_nhds_prod_iff.mp k
  exact ⟨X,i,Y ∩ S,inter_mem j s,Z,n,
    fun x r y p z q => ⟨@d (x,y,z) ⟨r,@e (y,z) ⟨p.1,q⟩⟩,w _ p.2⟩⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
