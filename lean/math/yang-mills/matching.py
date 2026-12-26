"""Prepare the pinned November matching definitions for Lean 4.38.

The release uses Lean 4.32. No definition gets a new meaning in the
temporary copy. Mathlib now writes a multilinear map over a ring
homomorphism, so every such map over a ring R names the identity of R.
The other changes are in proof scripts, apart from new notation in a few
definitions. The digest covers the original contents of the entire local
import closure of YangMills.PerturbativeMatching.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

# OpenAI-YM-20261104, commit c1bb5a5566b2bad9d593980d470439f815895317.
DIGEST = "f38138dc3465219b5025aeb6611a59125a3b4c222636d253f61750011eefa066"
MULTILINEAR = re.compile(r"(?<![\w.])MultilinearMap ([ℝℂR])(?= )")
# The changes after that, each with its place in the original text.
EDITS = {
    "FormalConversion": [
        ("""  real (d k) (p : B.sector d) : (∀ m, (MvPolynomial.coeff m p.val).im = 0) →
    ∀ m, (MvPolynomial.coeff m (Z d k p).val).im = 0""",
         """  real (d k) (p : B.sector d) : (∀ m, (p.val.coeff m).im = 0) →
    ∀ m, ((Z d k p).val.coeff m).im = 0"""),
    ],
    "MSNumericalAdjustment": [
        ("""      (hv : ∀ m, (MvPolynomial.coeff m v.val).im = 0) :
    ∀ m, (MvPolynomial.coeff m (value d t v).val).im = 0""",
         """      (hv : ∀ m, (v.val.coeff m).im = 0) :
    ∀ m, ((value d t v).val.coeff m).im = 0"""),
    ],
    "MSOrdinaryOPE": [
        ("      ∀ t : ℝ, MvPolynomial.coeff u (p w k t x).val = q.eval (t : ℂ)",
         "      ∀ t : ℝ, (p w k t x).val.coeff u = q.eval (t : ℂ)"),
        ("MvPolynomial.coeff u (p w k t x).val)",
         "(p w k t x).val.coeff u)"),
        ("‖MvPolynomial.coeff u (p w k t x).val‖",
         "‖(p w k t x).val.coeff u‖"),
    ],
    "MSPositionScreens": [
        ("""  real (p : B.sector d) : (∀ m, (MvPolynomial.coeff m p.val).im = 0) →
    ∀ m, (MvPolynomial.coeff m (A p).val).im = 0""",
         """  real (p : B.sector d) : (∀ m, (p.val.coeff m).im = 0) →
    ∀ m, ((A p).val.coeff m).im = 0"""),
    ],
    "YM.Analysis.Multilinear": [
        ("  exact ((MultilinearMap.fromDFinsuppEquiv o R) (fun p => MultilinearMap.piRingEquiv (Q p))).compLinearMap",
         "  exact ((MultilinearMap.fromDFinsuppEquiv o (RingHom.id R)) (fun p => MultilinearMap.piRingEquiv (Q p))).compLinearMap"),
    ],
    "YM.Euclid.Comparator": [
        ("Register.coord]; exact one_smul _ _,",
         "Register.coord],"),
    ],
    "YM.Gauge.Lie": [
        ("  carrier := G.Generates",
         "  carrier := {X | G.Generates X}"),
        ("    simpa only [ha, one_mul, star_one, G.generates_skew h, mul_one,",
         "    simpa only [ha, one_mul, star_one, G.generates_skew ((mem_lie G).mp h), mul_one,"),
    ],
    "YM.Labels.Action": [
        ("""  fun i => e i (A i)
""",
         """  fun i => e i (A i)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in"""),
        ("""    exact (show changedJet _ (colored u A) = colored u (changedJet (fun i => Taylor.turn (j := i) s⁻¹) A) from
      funext fun i => (Taylor.turn_paint ..).symm) ▸ p.property.2 _ u ⟩""",
         """    have h : changedJet (fun i => Taylor.turn (j := i) s⁻¹) (colored u A) =
        colored u (changedJet (fun i => Taylor.turn (j := i) s⁻¹) A) :=
      funext fun i => (Taylor.turn_paint ..).symm
    rw [h]
    exact p.property.2 _ u ⟩"""),
    ],
    "YM.Labels.Grading": [
        ("MvPolynomial.coeff a v.val",
         "v.val.coeff a"),
        ("MvPolynomial.coeff 0 v.val",
         "v.val.coeff 0"),
        ("(Ne.symm ha),",
         "ha,"),
    ],
    "YM.MS.Arc.House": [
        ("    toFun := (smulRightL ℝ E F A)",
         "    toFun := (smulRightL ℝ ℝ ℝ E F A)"),
    ],
    "YM.MS.Color.Group": [
        ("lemma wc_conjugate (g:G.El) (i j:CI G): wc g i j= wc g⁻¹ j i:=congr_arg _ (weight_adj g i j)",
         "lemma wc_conjugate (g:G.El) (i j:CI G): wc g i j= wc g⁻¹ j i:=congr_arg Complex.ofReal (weight_adj g i j)"),
    ],
    "YM.MS.LandauMatch": [
        ("ring_nf; exact Or.inl rfl",
         "ring_nf"),
    ],
    "YM.MS.Local.Differential": [
        ("rfl; have",
         "have"),
    ],
    "YM.MS.Shine.Led": [
        ("   have ht(_a:A) (t:E→L[ℝ] F): t= ∑ i, smulRightL ℝ E F (V i) (t (B i)):= by",
         "   have ht(_a:A) (t:E→L[ℝ] F): t= ∑ i, smulRightL ℝ ℝ ℝ E F (V i) (t (B i)):= by"),
        ("E F (V i) (D a (B i))) from funext fun i=> ht i _]; exact U.aestronglyMeasurable_fun_sum fun i _=> (smulRightL",
         "ℝ ℝ E F (V i) (D a (B i))) from funext fun i=> ht i _]; exact U.aestronglyMeasurable_fun_sum fun i _=> (smulRightL ℝ ℝ"),
    ],
    "YM.MS.Theater.Scale": [
        ("[PiLp.smul_apply,smul_eq_mul,cl,EuclideanSpace.single_apply,↓reduceIte,",
         "[PiLp.smul_apply,smul_eq_mul,cl,PiLp.single_apply,↓reduceIte,"),
    ],
    "YM.MS.Wilson.DyedAction": [
        ("[Gauge.conjugate,Maurer.runmat]; rfl",
         "[Gauge.conjugate,Maurer.runmat]"),
    ],
    "YM.Maxwell.Equation": [
        ("""      MvPolynomial.X ⟨i.1,j⟩
""",
         """      MvPolynomial.X ⟨i.1,j⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in"""),
    ],
    "YM.Next.MAXWELL.Caps": [
        ("Register.coord]; exact (L.level p.1).coords.symm_apply_apply _",
         "Register.coord]"),
    ],
    "YM.Next.MAXWELL.Contact": [
        ("import YM.Next.MAXWELL.Regulator",
         """import YM.Next.MAXWELL.Regulator
import Batteries.Tactic.OpenPrivate"""),
        ("set_option autoImplicit false",
         """set_option autoImplicit false

open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv' Real.lt Real.le
  from Mathlib.Basic.Real.Basic
set_option allowUnsafeReducibility true in
attribute [irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv' Real.lt
  Real.le nhds fderiv MeasureTheory.integral
"""),
    ],
    "YM.Next.MAXWELL.Fock": [
        ("(MvPolynomial.coeff s p)*MvPolynomial.coeff s q)",
         "(p.coeff s)*q.coeff s)"),
        ("(MvPolynomial.coeff i p)*MvPolynomial.coeff i q)",
         "(p.coeff i)*q.coeff i)"),
        ("MvPolynomial.coeff i p",
         "p.coeff i"),
        ("MvPolynomial.coeff s p)",
         "p.coeff s)"),
        ("""  induction h : r.length using Nat.strong_induction_on generalizing r with
  | h n ih =>""",
         """  induction h : r.length using Nat.strong_induction_on generalizing r with
  | ind n ih =>"""),
        ("""  induction h : v.length using Nat.strong_induction_on generalizing v with
  | h n ih =>""",
         """  induction h : v.length using Nat.strong_induction_on generalizing v with
  | ind n ih =>"""),
        ("  | h n ih =>",
         "  | ind n ih =>"),
    ],
    "YM.Next.MAXWELL.Force": [
        ("(HasDerivAt.sub",
         "(HasDerivAt.fun_sub"),
    ],
    "YM.Next.MAXWELL.Fusion": [
        ("      rw [← h]; simp",
         """      rw [← h, Finset.sum_eq_single a]
      · exact if_pos rfl
      · intro b _ hba
        exact if_neg fun h' => hba (Option.some.inj (e.injective h').symm)
      · simp"""),
    ],
    "YM.Next.MAXWELL.Gram": [
        ("""open Factorization
""",
         """open Factorization

set_option synthInstance.maxHeartbeats 200000 in"""),
    ],
    "YM.Next.MAXWELL.Lid": [
        ("Finset.prod_le_prod",
         "Finset.prod_le_prod₀"),
    ],
    "YM.Next.MAXWELL.Pulls": [
        ("  | h n ih =>",
         "  | ind n ih =>"),
        ("  | h m ih =>",
         "  | ind m ih =>"),
    ],
    "YM.Next.MAXWELL.Regulator": [
        ("""        apply ContinuousAt.inv₀
        · fun_prop""",
         """        refine ContinuousAt.inv₀ (f := fun w : ℝ × E4 => w.1^2+‖w.2‖^2) (by fun_prop) ?_
        change z.1^2+‖z.2‖^2 ≠ 0"""),
    ],
    "YM.RG.ActivityBounds": [
        ("Finset.prod_le_prod",
         "Finset.prod_le_prod₀"),
    ],
    "YM.RG.Block": [
        ("""    Measurable fun U : Config G f => S.connector U t e := by
  refine measurable_pi_lambda _ fun i ↦ ?_""",
         """    Measurable fun U : Config G f => S.connector U t e := by
  refine Measurable.of_eval fun i ↦ ?_"""),
        ("measurable_pi_lambda _",
         "Measurable.of_eval"),
    ],
    "YM.RG.PathActions": [
        ("Finset.prod_le_prod",
         "Finset.prod_le_prod₀"),
    ],
    "YM.Source.Preservation": [
        ("Finset.prod_le_prod",
         "Finset.prod_le_prod₀"),
    ],
    "YangMills.PerturbativeMatching.Asymptotics": [
        ("  ∑ m ∈ v.val.support, ‖MvPolynomial.coeff m v.val‖",
         "  ∑ m ∈ v.val.support, ‖v.val.coeff m‖"),
        ("‖MvPolynomial.coeff m v.val‖",
         "‖v.val.coeff m‖"),
        ("(MvPolynomial.coeff j v.val))",
         "(v.val.coeff j))"),
    ],
    "YangMills.PerturbativeMatching.PositionFrame": [
        ("(MvPolynomial.coeff m (v i).val).im",
         "((v i).val.coeff m).im"),
    ],
}


def path(name):
    return Path(name.replace(".", "/") + ".lean")


def prepare(source, build):
    modules = {}

    def visit(name):
        if name in modules or name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std"}:
            return
        raw = (source / path(name)).read_bytes()
        for dep in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", raw.decode(), re.M):
            visit(dep)
        modules[name] = raw

    visit("YangMills.PerturbativeMatching")
    manifest = "".join(f"{name} {sha256(modules[name]).hexdigest()}\n" for name in sorted(modules))
    if sha256(manifest.encode()).hexdigest() != DIGEST:
        raise SystemExit("Unexpected November matching sources. See docs/README.md for the pinned revision.")
    for name, raw in modules.items():
        text = MULTILINEAR.sub(r"MultilinearMap (RingHom.id \1)", raw.decode())
        for before, after in EDITS.get(name, ()):
            if text.count(before) != 1:
                raise SystemExit(f"Unexpected text in {name}")
            text = text.replace(before, after)
        target = build / path(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        print(target.relative_to(build).with_suffix(""))


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]))
