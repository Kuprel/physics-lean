import FromAxioms.SoftDetector
import FromAxioms.ObservedTests

/-!
# What the two anomaly probes can determine

Construct the tests for the standard charges, with arbitrary nonempty
arrays and beams on the compatible volumes. Exhibit distinct matter
lists with identical local charge transfers in every cell. This is
non-identifiability for this family of tests.
-/
namespace FromAxioms.ProbeModels
open Filter Charges AnomalyTraces ChargeTests ModelOperations TransitionMeter
  RayEmission SoftDetector
noncomputable section

def standard := family (2/3) (-1)

def extra (y : ℝ) (l : List Kind) : List Kind :=
  ⟨1,1,1,y⟩ :: ⟨1,1,-1,y⟩ :: l

theorem distinct (y : ℝ) (l : List Kind) : extra y l ≠ l := by
  intro he
  have h := congrArg List.length he
  simp [extra] at h
  omega

theorem pair_allowed (y : ℝ) (l : List Kind) (hl : Allowed l) : Allowed (extra y l) := by
  intro k hk
  simp only [extra,List.mem_cons] at hk
  rcases hk with rfl|rfl|hk
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  exact hl k hk

theorem pair_sums (y : ℝ) (l : List Kind) : Consistent (extra y l) ↔ Consistent l := by
  simp [Consistent,strongSum,weakSum,gravitySum,cubicSum,extra]

variable {ι : Type} [Fintype ι]

theorem cell (y : ℝ) (l : List Kind) (P : FluxPump.Profile ι) (n : ℕ) (a u : ℝ) (i : ι) :
    FluxPump.matter P (extra y l) n a u i = FluxPump.matter P l n a u i := by
  simp [FluxPump.matter,extra,weights]

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

theorem identical (y : ℝ) (l : List Kind) (P : FluxPump.Profile ι) (B : Beam ι)
    (n : ℕ) (a u : ℝ) :
    read D B (fun i => (FluxPump.matter P (extra y l) n a u i : ℂ)) =
      read D B (fun i => (FluxPump.matter P l n a u i : ℂ)) := by
  simp only [cell]

theorem unchanged (y : ℝ) (l : List Kind) (u : ℝ) :
    probe D (extra y l) u ↔ probe D l u := by simp only [probe,cell]

/-- On the same unbounded set of volumes, every normalized profile
and every admissible beam satisfies the low-frequency comparison. -/
theorem all_beams (m : ℕ) (u : ℝ) (hu : u = 0 ∨ u = 1) :
    ∃ᶠ n in atTop, ∀ (P : FluxPump.Profile ι) (B : Beam ι),
      agrees D B (fun i => (FluxPump.matter P (copies m standard) n 0 u i : ℂ)) := by
  apply (FluxPump.realizable m u hu).mono
  rintro n ⟨k,Q,E,hE⟩ P B
  rw [iff_zero,← Complex.ofReal_sum,Complex.ofReal_eq_zero]
  have hz := FluxPump.net Q (copies m standard) n 0 u
  change ∀ i, FluxPump.divergence E i = FluxPump.matter Q (copies m standard) n 0 u i at hE
  rw [← funext hE,FluxPump.closed,zero_div] at hz
  have he := (FluxPump.net P (copies m standard) n 0 u).trans hz.symm
  exact (div_eq_zero_iff.mp he).resolve_right (by unfold ChiralMeasure.area; positivity)

def passes (l : List Kind) := probe D l 0 ∧ probe D l 1

theorem construct (m : ℕ) : passes D (copies m standard) := by
  have build (u : ℝ) (hu : u = 0 ∨ u = 1) : probe D (copies m standard) u := by
    let P : FluxPump.Profile (Fin 1) :=
      ⟨fun _ _ _ _ _ => 1,by intros; exact zero_le_one,by simp⟩
    exact (all_beams (ι := Fin 1) D m u hu).mono fun _ h =>
      ⟨0,P,FrameDetector.parallel _,h P _⟩
  exact ⟨build 0 (Or.inl rfl),build 1 (Or.inr rfl)⟩

theorem standard_passes : passes D standard := by
  simpa only [copies,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil] using
    construct D 1

theorem alternatives (y : ℝ) :
    extra y standard ≠ standard ∧ Allowed (extra y standard) ∧
    Consistent (extra y standard) ∧ passes D standard ∧ passes D (extra y standard) := by
  have hc : Consistent standard := (charges_forced _ _).mpr ⟨rfl,rfl⟩
  exact ⟨distinct _ _,pair_allowed _ _ (ChargeTests.allowed _ _),(pair_sums _ _).mpr hc,
    standard_passes D,(unchanged _ _ _ _).mpr (standard_passes D).1,
    (unchanged _ _ _ _).mpr (standard_passes D).2⟩

theorem fails : ¬ passes D (family 0 0) := by
  intro h
  have eq := (SoftDetector.gauge_anomaly_cancellation D (m := 1) one_pos 0 0).mp (by
    simpa only [passes,copies,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil]
      using h)
  have he := (charges_forced _ _).mp eq
  norm_num at he

open QuantumSystems QuantumOperations MatrixLabs Reconstruction

theorem concrete :
    ∃ D : Meter (observed dynamics 2), (∀ m, passes D (copies m standard)) ∧
      (∀ y, extra y standard ≠ standard ∧ Allowed (extra y standard) ∧
        Consistent (extra y standard) ∧ passes D standard ∧ passes D (extra y standard)) ∧
      ¬ passes D (family 0 0) := by
  obtain ⟨_,D,_⟩ := ObservedTests.concrete.{0}
  exact ⟨D,construct D,alternatives D,fails D⟩

end
end FromAxioms.ProbeModels
