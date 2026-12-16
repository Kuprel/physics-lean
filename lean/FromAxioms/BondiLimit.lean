import FromAxioms.BondiCutoff

/-!
# Removing the radial regulator

In two boundary dimensions the covariant components of the stress have
conformal weight zero. Rescale the metric in the trace reversal after
combining the extrinsic curvature and the counterterm. The resulting
expression extends continuously to z = 0.
-/

namespace FromAxioms.BondiLimit
noncomputable section
open Filter Topology CutoffForm YorkMomentum BondiCutoff
open scoped Real

theorem rescale (g B : Form) {s : ℝ} (hs : s ≠ 0) :
    tr (s • g) B • (s • g) = tr g B • g := by
  rw [smul_smul,tr,tr,det_scale,co_smul]
  congr 1
  by_cases h : det g = 0
  · simp [h]
  field_simp

variable (P Q U V L G : ℝ)

def extension (z : ℝ) : Form :=
  let b := finite P Q U V L z
  (1 / (8*π*G)) • (tr (induced P Q z) b • induced P Q z - b)

def physical : Form := (L/(4*π*G)) • ![P,Q,P]

theorem agrees {z : ℝ} (hl : 0 < L) (hz : 0 < z) (hf : 0 < f P Q z) :
    stress G L (h P Q L z) (K P Q U V L z) = extension P Q U V L G z := by
  rw [stress,finite_eq _ _ _ _ _ _ hl hf hz.ne',scale _ _ _ _ hz.ne',
    rescale _ _ (by positivity)]
  rfl

theorem limit_value : extension P Q U V L G 0 = physical P Q L G := by
  have e : shift P Q 0 = -2*P := by simp [shift,f]; ring
  have ht : tr (induced P Q 0) (finite P Q U V L 0) = 0 := by
    simp [tr,co,induced,finite,e,det]
    ring
  simp only [extension,ht,zero_smul,zero_sub,physical]
  funext i
  fin_cases i <;> simp [finite,e] <;> ring

theorem regular : ContinuousAt (extension P Q U V L G) 0 := by
  have hi : ContinuousAt (induced P Q) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [induced] <;> fun_prop
  have hf : ContinuousAt (f P Q) 0 := by unfold f;fun_prop
  have hr : ContinuousAt (fun z => Real.sqrt (f P Q z)) 0 := hf.sqrt
  have hs : ContinuousAt (shift P Q) 0 := by
    unfold shift
    exact ContinuousAt.div (by fun_prop) (hr.add continuousAt_const) (by norm_num [f])
  have hb : ContinuousAt (finite P Q U V L) 0 := by
    have hd : ContinuousAt (fun z => 2*L*z / Real.sqrt (f P Q z)) 0 :=
      ContinuousAt.div (by fun_prop) hr (by simp [f])
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [finite] <;> fun_prop
  have ht : ContinuousAt (fun z => tr (induced P Q z) (finite P Q U V L z)) 0 := by
    simp only [tr,det_induced,co]
    have a := continuousAt_pi.mp hi
    have b := continuousAt_pi.mp hb
    exact ContinuousAt.div ((((a 0).mul (b 2)).add ((a 2).mul (b 0))).sub
      ((continuousAt_const.mul (a 1)).mul (b 1))) hf.neg (by simp [f])
  have hc : ContinuousAt (fun _ : ℝ => 1 / (8*π*G)) 0 := continuousAt_const
  exact hc.smul ((ht.smul hi).sub hb)

theorem outside : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < f P Q z := by
  have hc : ContinuousAt (f P Q) 0 := by unfold f;fun_prop
  exact (hc.eventually (lt_mem_nhds (show 0 < f P Q 0 by simp [f]))).filter_mono nhdsWithin_le_nhds

theorem brown_york (hl : 0 < L) :
    Tendsto (fun z => stress G L (h P Q L z) (K P Q U V L z))
      (𝓝[>] 0) (𝓝 (physical P Q L G)) := by
  rw [← limit_value P Q U V L G]
  apply ((regular P Q U V L G).continuousWithinAt (s := Set.Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, outside P Q] with z hz hf
  exact (agrees P Q U V L G hl hz hf).symm

end
end FromAxioms.BondiLimit
