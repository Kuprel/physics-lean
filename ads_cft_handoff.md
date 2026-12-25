# AdS/CFT (U23) handoff

Updated 2026-12-25. Claude covered the work through 7o.
Codex continued through 7y and the U23–U32 work below. Claude added
row 7z and two rounds on 21 December: U27/U30 witnesses and sharp
moments, then an exact U32 solution and rows 7aa–7ac ("Claude round 2"
below). Rounds 4 to 13 are lattice Yang–Mills. On 22 December 2026 all code
and notes in the working tree were committed, and the session moved to
conductor. It ended on 24 December 2026 with all its work committed and pushed.
Round 10 (24 December 2026) is committed and pushed too. Rounds 11 and 12 (the same day) are below
and are committed. Round 13 (the same day) is committed too, and the proof index, the map and the essay have it.
The session of 25 December 2026 moved the library towards Lean 4.38.0-rc2. That work is not finished.
Update this file when a result lands, the plan changes or the session ends.

## Restart here

### 25 December 2026: the move to Lean 4.38.0-rc2 (not finished)

**State.** When the session ended, 1305 of 7235 compiled on Lean 4.38.0-rc2 and none was waiting for a repair. `main` stays on Lean 4.33.0 until
all of them compile. The branch `lean-4.38-wip` holds a snapshot of the changes. It is not a release: most of its files have not been
compiled yet. The session "Quantum-scratch lean audit" continues the work and does the release. At about 10 files a minute the first pass
needs about 10 more hours.

**Where.** The work happens in memory, in `/dev/shm/brett-jepa-lib438` on conductor, and is lost at a reboot.
- `src` is a copy of `lean/`. Its `git diff` is the port. `build` has the compiled files (keep them), `status.txt` the progress and the failures,
  `logs` the messages. A star in `status.txt` marks a file that waits for a person.
- `ym/public` has the public Wilson definitions for 4.38. `src/math/yang-mills/matching.py` makes them from the original files.
- Tools are in `~/quantum-scratch/lean438`: `start.sh a` starts the driver, `touch /dev/shm/brett-jepa-lib438/stop-a` stops it, `mine.py` and
  `mine.py b` list the failures of the two halves, `one.py` checks single proofs, `save.sh` saves the port as `port.patch` and `public.patch`.
- All compiles together use at most three slots (`slot.sh`).

**Main cause of the failures.** Mathlib used to lock about 120 definitions with `irreducible_def`: real arithmetic, integrals, derivatives, limits and
others. Now it hides them with `@[no_expose]`, which works only for files with a `module` header. Ours have none, so Lean unfolded real numbers down
to Cauchy sequences. `math/Irreducible.lean` locks the ones we may need again. It has only attributes. The 292 base files with `import Mathlib`
also import it, and most other files inherit it. After a new time-out, first check that the file inherits it, and only then raise a limit.

**Statements with a new hypothesis.** `GaussianDisplacement.moment` and `.integrable` need `[BorelSpace E]`, and `WilsonSize.Small.mem` needs `1 ≤ q`,
because two definitions of Mathlib changed for degenerate cases. Everything else keeps its meaning. The full list is `CHANGES.md` next to the tools.

**What is left.**
1. Let the driver finish and repair what fails.
2. Run `medits.py write` once more if a file in `ym/public` changed, and complete `CHANGES.md`.
3. Release: `release.py`, the 211 Wilson checks, the yang-mills checks, a new proof index and pages, then `main` with the new pin. Then republish
   the two artifacts.
4. Keep `build` until the release is done.

`math/area-law` keeps its own pin.

**Not in this file.** Some work is kept on the user's machine on purpose. Never push a local branch whose name starts with `private/`.

### Claude round 13 on 24 December 2026: for d = 3 the constant does not depend on N

**State.** Committed: 41 new modules `Trace*` and `Wilson*` in `lean/math`, `lean/checks/CheckWilsonUniform.lean`, 41 lines in `All.lean`,
a new version of the string tension paper (45 pages), a changed section in `docs/WilsonStrongCoupling.md`, and this file. No old module was
changed. The names of the new modules: `ls ~/quantum-scratch/ym/tension/notes/uniform/lean/math` (same files).

- *Checked:* the 41 modules were compiled from scratch in import order, with warnings as errors, on top of 187 old modules whose sources are
  the ones in the tree. `CheckWilsonUniform` passes. Only the three standard axioms. `leanchecker` accepts all 41 modules. None of
  the 759 new names exists elsewhere in the library. The paper compiles without undefined references.
- *Not done:* `All.lean` was not compiled as a whole, and `release.py` was not run.

**Public pages.** The proof index of `977a0d92` contains the 41 modules. The Wilson loop box M93 (`map/data-3.js`) and step 9 of the essay
(`tools/checked.html`, which `tools/insert_checked.py` copies into `info/essay.html`) state `Limit.tension_uniform` since the commit after it.

**Theorem.** For every d ≥ 3 there is a constant C, which depends only on d, such that σ ≤ C λ² for all N, all closed G ⊂ U(N), all
λ = N/β ≤ 1/4 and all limits of cubic even tori (`Limit.tension_uniform` in `WilsonUniform`). In Lean C is chosen before the group, the
representation, β and the limit. The statement is new only for d = 3, because λ^(d−1) is better for d ≥ 4. For SU(N) and d = 3 this is the
expected order, uniformly in N. C is not explicit and astronomically large (blocks of side 2⁴⁰ + 1). It is an upper bound only. U18 and U23 stay open.

**What is different from the proof with C_N** (Sections 10 to 16 of the paper; Section 17 names the Lean files of every step).
- All matrix functions are measured in the norms (E tr|F|^p)^(1/p) with tr = Tr/N and p = 2^(n+1). In Lean this is "level n". A product
  costs one level.
- *Noise:* noncommutative Khintchine for Gaussian matrices (`kick_fine`) and the inequality of Ball, Carlen and Lieb. Result: `noise_fine`.
- *Reflection gain:* 2 − 1/p in the place of 2, by Stein interpolation between L² and L^∞ (`Limit.fold_fine`).
- *The √T law for sums along an axis* was the missing step (Part XXXIV of the notes). It follows from exponential moments. The proof of
  the multivariate Golden–Thompson inequality (Sutter, Berta, Tomamichel) reduces E tr exp(S) to the mean square of a product, and reflection
  positivity bounds this mean square (`golden`, `Mirror.edge`, `Limit.total_fine`). No Markov property is needed.
- *Induction:* `Limit.levels_fine`. The end of the proof is the old one (`Limit.thick_decay`, `Limit.fat_string`).

**Review.** Referee agents read Sections 10 to 16 and marked every statement and every step of the proofs as correct. They found two faults, a
missing recent reference (Tomar, arXiv:2611.38488) and the Lean section. Both are repaired. The numbers which the second paper cites
(Theorems 1, 3, 4, 5, Proposition 7, Section 8) did not change.

**Before the submission.** The abstract has 1623 characters, arXiv allows 1920 (limit from memory). Two references were not fully checked: the
journal data of Tropp (Appl. Comput. Harmon. Anal. 44 (2018), 700–736) and the abstract of King (Comm. Math. Phys. 105 (1986), 675–690).

**What could come next.**
- *Second paper, easy:* in Corollary 4(c) of `centre-charge.tex` the constant C_N for d = 3 becomes universal. In Lean, `all_quadratic` in
  `WilsonWeakCharge` has to use `Limit.tension_uniform`. The draft was left as it is, so that it still agrees with Lean.
- *All charges for d = 3 without the logarithm (sketch, not proved).* The levels need not be done again for ρ^{⊗m}. Take the thick string F of the
  last step and use F^{⊗m}. For unitary F and F′ we have ‖F^{⊗m} − F′^{⊗m}‖ ≤ m ‖F − F′‖ in the normalised L² norm. So strings of length
  and duration of order 1/(m²λ) should give σ_S ≤ C (m²λ)² for every limit. Missing: `Limit.thick_decay` for the representation U^{⊗m}.
- *Better in m (sketch, not proved).* E Re (tr F*F′)^m loses only about m E tr|F−F′|²/2 + m² E(Im tr F*F′)²/2. The trace of the
  noise on one link has variance of order λ/N², so the second term should be small for m ≤ N². This would give σ_S ≤ C (mλ)². Missing: an
  estimate of the trace part of thick lines through all levels.
- *Subadditivity without clustering:* averaging `Limit.pair_loops` along axis 2 and Jensen's inequality give σ(S⊗S) ≤ 2σ(S) only if the
  character of S is real. Then the centre acts trivially in S⊗S for irreducible S, so this says nothing new.
- *U23–U32:* nothing was proved in this round, only the Lean statements were read. U32 (`nonlinearAdSConcentration`) is the only one of
  them which is a closed proposition. The others take the physical data as parameters.

Sources and scripts: `~/quantum-scratch/ym/tension/notes/uniform`, and Part XXXVI of `notes.md` there. From now on edit the paper in the repository
and not `uniform.tex`. The build folder was deleted. `build.py $D checks/CheckWilsonUniform` (below) builds everything from scratch.

### Claude round 12 on 24 December 2026: weak coupling for all charges, without clustering

**State.** New modules `WilsonCopies`, `WilsonCopyStep`, `WilsonCopyWeave`, `WilsonCopyGrowth`, `WilsonCopyForce`, `WilsonPowerTension`
(namespace `Theory.WilsonCopies`, 124 + 2 names, no clash with the library), `lean/checks/CheckWilsonPowerTension.lean`, six lines in
`All.lean`, Theorem 5, Corollary 6 and Section 8 of `docs/centre-charge/centre-charge.tex` (20 pages), a paragraph in
`docs/WilsonStrongCoupling.md`. All six compile, `leanchecker` passes on each, only the three standard axioms. `All.lean` was not compiled as a
whole. No old module was changed. The code is commit `e384b1c6`. The proof index, the Wilson loop box of the map and step 9 of the essay have
the theorem too.

**Theorem.** d ≥ 3, G compact with a faithful ρ of dimension N in the action, *any* limit P of cubic even tori, l = N²/β (λ of the paper).
Let every central z act as a scalar a(z) in ρ and as a(z)^m in S. If q = m²l ≤ 1/4, then
- d ≥ 4: σ_S ≤ 10(d−1) q (125440000 (D²+5D+5)² q)^(d−2) with D = d − 3 (`Limit.power_dim`); d = 4: 7·10²¹ q³ (`Limit.power_cube`);
- d ≥ 3: the same with logarithms (`Limit.power_dim_log`); d = 3: 5·10¹¹ q² log(1/q) (`Limit.power_plane`).

SU(n): m = min(k, n−k) for the N-ality k (`special_dim`, `special_plane`). For β ≥ n⁴ all irreducible representations together
(`every_dim`, `every_cube`, `every_plane`), q = n⁴/(4β). It is an upper bound only. U18 and U23 stay open.

**Compared with round 11.** No clustering and general G, but m^(2(d−1)) in the place of m, only for m²l ≤ 1/4, and a logarithm for d = 3.

**Proof idea.** By Theorem B take S = ρ^{⊗m}. The box proof of the string tension paper needs functions which are affine in each link. The
weight exp(β Re tr xy*) is the product of m equal factors with β/m, so the m tensor factors may be treated as m copies of the link with
*independent* noise of variance m/β (`Limit.copy_step`). Then every tensor factor is affine in its own copy. Two routes with c common links
cost at most (1+2ml)^(mc) − 1 (`middle_slots`, by Cauchy–Schwarz, no counting of traces). The trace loses at most m² times as much as for ρ
(`cable_trace`). A *slot* is a *-homomorphism M_N → M_I, and S(g) is an ordered product of slots of ρ(g) (`Cabled`). A limit depends on ρ
only through its normalised trace (`Limit.recolour`), so the old lemmas apply to ρ⊗1 on the larger space.

**What could come next.**
- *Idea, not worked out:* put the m lines of ρ^{⊗m} into m disjoint boxes. Then the noise costs m instead of m², which should give
  m^(2d−3) l^(d−1). One needs strings with charges at m different sites; the handles of Theorem C do this for two sites.
- d = 3 without the logarithm for all charges: not started. Round 13 has a sketch which needs only the last step of the proof for ρ^{⊗m}.
- m²l > 1/4: nothing is proved there without clustering.

### Claude round 11 on 24 December 2026: weak coupling for all charges

**State.** New: `lean/math/WilsonWeakCharge.lean`, `lean/checks/CheckWilsonWeakCharge.lean`, Corollary 4 of
`docs/centre-charge/centre-charge.tex`, a paragraph in `docs/WilsonStrongCoupling.md` and one line in `All.lean`. Compiled, only the three
standard axioms, `leanchecker` passes on the module. It is in commit `e384b1c6` and in the proof index.

**Result.** SU(n), action of the defining representation, any limit P of cubic even tori, S irreducible, l = n²/β (λ of the paper):
- every S has an N-ality (`exists_nality`);
- n ≤ 3, every β > 0: σ_S = 0 or σ_S = σ_1 (`special_two_values`);
- every n, if P clusters in the mean: σ_S ≤ ⌊n/2⌋ σ_1 (`special_half`);
- l ≤ 1/4, and n ≤ 3 or P clusters: σ_S ≤ ⌊n/2⌋ C_d l^(d−1) for d ≥ 4 (`small_dim`, `all_dim`), σ_S ≤ C l² for d = 3 (`all_quadratic`). The
  constants do not depend on S. For d = 4 and n ≤ 3 the bound is 7·10²¹ l³ (`small_cube`).

This combines round 9 with round 10. It is a short corollary, and only an upper bound. U18 and U23 stay open.

The clustering is removed in round 12 above, at the price of a larger power of m.

### Claude round 10 on 24 December 2026: the string tension depends only on the charge of the centre

**State.** Lean modules, check files and a paper draft are on `main`. The user asked to
"continue, we want original results". The paper is `docs/centre-charge/centre-charge.tex` (15 pages, tectonic).

**Theorem B.** Let d ≥ 3, β > 0, G compact with a faithful ρ in the action, and P any limit of cubic periodic tori of even
side. If the centre of G acts in S and S′ by the same scalars, then σ_S = σ_S′. For every T ≥ 0 and n ≥ 1
W_S′(T+1,2n) ≤ exp(−σ_S(2T+1)n). For SU(n) the string tension depends only on the N-ality. It is 0 if the centre acts trivially.

**Theorem C.** If P also clusters in the mean along the axis 2 (for example if this translation is ergodic, or d = 4 and
β ≤ 1/1152), then σ(S⊗S′) ≤ σ(S) + σ(S′). So for SU(n) σ_k ≤ min(k,n−k) σ_1, σ_1 ≤ m σ_k if m k ≡ ±1 mod n, and for n prime either
all σ_k with k ≢ 0 are positive or all are 0.

**Neither U18 nor U23 is proved.** No string tension is shown to be positive, and there is no continuum limit.

**Is it new?** Two literature searches and a citation review found no proof of Theorem B for a non-trivial central character and none
of Theorem C. *The case of a trivial character is not new*: Evertz et al. 1987 (adjoint loops, one sentence), Nissim 2026 (perimeter law for
all centre-neutral representations, if the limit is unique), Zhang, Chen and Eriksson (December and November 2026 preprints). Borgs
and Seiler 1983 conjecture an equality which would imply Theorem B. Not read, because not accessible: Seiler, LNP 159 (1982).
Read it before a submission, and also Borgs' thesis (Munich 1986) and Snyderman and Hung,
"N-ality dependence of string tension" (LBL-15353, 1982, only the title is known to us).

**Reviews.** Two reviewers went through the written proofs and found no error in a proof. One compared the paper with Lean, one checked
the citations. Their corrections are in the paper. Two apparent counterexamples are discussed there: Nguyen–Tanizaki–Ünsal
(flat S_N part, so the weight is not positive) and Armoni–Lucini (leading strong-coupling term, a fixed loop as β → 0).

**Proof idea.** (1) In the axial gauge look at a long loop of S′ with rails in the direction of the axis 1 at the times 0 and
T+1. Functions W*X between the rails, where W is a *handle* (a local function near the upper rail which changes S′ into S),
grow at most like exp(−σ_S(T+½)n), because the rails with W are strings of S (`Handle.grow`). (2) Local functions Y_j which transform
under S ⊗ S′* exist exactly because the centre acts by the same scalars (`exists_cover`). (3) Y_j may be small in the relevant
state. So use translates along the axis 2: Σ Y_j*(Y_j adj B) = det B · 1, and the product of 1 − det/sup over many translates
tends to 0 (`Limit.rare`). The growth bound does not depend on X, so 1 itself grows at most like this. (4) For Theorem C the
handle is a parallel transport from 0 to m e₂, which is unitary. This bounds two parallel loops at every distance m
(`Limit.pair_loops`), and the average over m gives the product of the two means.

**Lean.** Namespace `Theory.WilsonScreening`, in import order: `WilsonTwoColours`, `WilsonTwoDecay`, `WilsonStrict`, `WilsonLead`,
`WilsonDipole`, `WilsonRare`, `WilsonCovariants`, `WilsonHandles`, `WilsonCentre`, `WilsonCentreTension` (Theorem B),
`WilsonSplit`, `WilsonNality` (Theorem C and SU(n)); and `WilsonScreening`, `WilsonScreens`, `WilsonAdjoint` (the static potential of a screened
charge is bounded at every β; known since 1987, a different proof). Checks: `CheckWilsonCentre`, `CheckWilsonNality`,
`CheckWilsonScreening`. `Final.centre_special` and `Final.nality_special` are the statements for SU(n) in plain terms.

**What could come next.**
- Remove the assumption of clustering from Theorem C. Reflection positivity alone is not enough: sums of fields which are constant along one
  axis are reflection positive, symmetric and ergodic under ℤ^d, but not under one translation.
- A lower bound: some σ_k > 0 at a β outside strong coupling. That would be real progress on U18, and nothing here gives it.
- Relate σ to the 't Hooft tension (the conjecture of Borgs and Seiler).

**Pitfall.** `Limit.string_decay` exists already in `WilsonString`. Names of the form `_root_.Theory.WilsonVacuum.Limit.x` are shared by
all modules, so compare them with the whole library before a file goes into `All.lean`. `All.lean` itself was not compiled in this round.

**Public pages.** The Wilson loop box of the proof map and the essay state both theorems, and the index has the 15 modules
(rebuilt with `map/tools/reindex.py`, 113 files). None of the 272 new names exists elsewhere in the library. The two public
Claude artifacts were republished on 24 December from `124af230`, so they have both theorems too.

Notes, scripts and the written proofs: `~/quantum-scratch/ym/screening/` (`planB.md`, `proofs.md`, `one.sh`, `replay.sh`, and the PDF in
`paper/`). The build folder of this round was deleted.

### Claude round 9 on 22 to 24 December 2026: the string tension at weak coupling

**State at the end of the session.** Nothing is half done. The paper with Theorems 1 to 5 (41 pages) is on `main` since
eb978527. All its theorems are proved in Lean with the three standard axioms. The proof map, the essay and both public
artifacts state the bound for d = 3 and say that its written proof is in the paper. This session left no process and no
build folder. Its notes are in `~/quantum-scratch/ym/tension/` on conductor.

The user asked to continue and to "get to a publishable result". The paper
draft is `docs/string-tension/string-tension.tex`. It is not about the gap theorem
of round 8, because that overlaps recent work (see "Prior work" below).

**Theorem (upper bounds, third version, 23 December 2026).** Let λ = N/β ≤ 1/4, with weight exp(−β Σ Re Tr(1 − U_p)).
For every closed G ⊂ U(N) and every limit of cubic periodic tori:

- d ≥ 4: σ ≤ C_d λ^(d−1), and R × T loops with T ≤ R satisfy 1 − W ≤ C λ R;
- d = 3: σ ≤ C λ² log(1/λ), and 1 − W ≤ C λ R (1 + log T). Since then also σ ≤ C λ² (round 13 above).

Both bounds for σ follow from the **box theorem**: σ ≤ 10(d−1)λ/w^(d−2) for every w ≥ 1 with
250(d−1)(w+1)λ ≤ 1 and 4(d²−d−1)²(1 − W(w+1,w+1)) ≤ 1.

**Theorem (sharp loop bounds, fourth version, 23 December 2026).** For G = U(N), and for SU(N) with N ≥ 2, with
constants that do not depend on N, for all β > 0 and 1 ≤ T ≤ R:

- d ≥ 4: 1 − W ≥ (c/d) min(1, λR); d = 3: 1 − W ≥ c min(1, λR(1 + log T));
- d ≥ 3: W(R,T)² ≤ (1 + λ/(4(d−1)))^(−T), so V(R) ≥ λ/(16(d−1)) for λ ≤ 1/4 and all R;
- if the loops of the box theorem satisfy its condition, then λ(w+1) ≤ (d−1)/12, and λ(w+1) log(1/λ) ≤ 56 for
  d = 3. So the box theorem cannot give better powers, and for d = 3 it cannot give a bound without the logarithm.

The classical bound is O(λ). For SU(N) in d = 3 the expected order is λ². The first version (pushed as 186f0e7d) had
σ ≤ C λ² exp(C √log(1/λ)), and the second one λ² for d ≥ 4 and λ² log²(1/λ) for d = 3.
**Neither U18 nor U23 is proved**: there is no lower bound on σ and no continuum limit.

If d = 3 and G contains the scalars U(1), then V(R) ≥ c log(R+1)/(1+Nβ) is known (Glimm–Jaffe 1977, Fröhlich 1979,
short proof in Chatterjee, arXiv:2602.00436). The paper cites this. It is not in Lean. For SU(N) we have the logarithm
for loops, but not for V(R).

**Proof idea for the loops.** (1) One step in time: for averages Ψ of ordered products along
paths, E‖Ψ(x) − Ψ(y)‖² ≤ N(E(1+2λ)^I − 1), where I counts the common edges of
two random paths. (2) Paths with E I = O(log w + R/w). (3) Comparison of two scales: the drift in
time is a quadratic form, so the mean drift of the paths is the drift of the mean plus the variance.
Hence √ℓ(R,w) enters with the coefficient 1 and not √2, and the costs of the scales add up in ℓ
itself. This gives one logarithm. (4) For d ≥ 4 a second transverse direction is used: paths with
heights up to w and depths up to √w have E I = O(1 + R/w^(3/2)), and the costs have a finite sum.

**Proof idea for the box theorem.** (5) *String decay:* in the axial gauge every combination A of paths
between two planes at distance R satisfies ⟨A,𝕋A⟩ ≤ e^(−σR)⟨A,A⟩, not only the straight line. Exchange
the axes 0 and 1: the ends become two rails, whose growth is given by Wilson loops, and the growth is the
same for all functions of the links between the rails (weights exp(−β agree) for the slices 0 and 1, then
the heat kernel of one link maps polynomials onto themselves). (6) *Box:* lines go from any of the
n = w^(d−2) sites of a cross section to any other, so two lines share only O(w/n) edges in the mean. Let B be the
transfer operator along the string for two lines in neighbouring slices, with norm μ, and B̃ the same with
common noise. Then ⟨1,B̃^M 1⟩ ≤ K(μ+3δ)^M with δ = O(λw/n), and with (5) μ ≤ e^(−σ(w+1))(μ+3δ).
A trial state shows μ ≥ 3/4. So σ(w+1) ≤ 4δ.

**Proof idea for the sharp loop bounds.** (7) Multiply the time-like links of one step j on the right by
V⁻¹exp(t a X_k)V, with an orthonormal family X_k in the Lie algebra, ΣX_k*X_k = κN. The frames V read only spatial links and
later time-like links, so scores of different steps are orthogonal. If a = 1 on one side of the loop and 0 on the other,
the loop is multiplied by exp(tX_k). (8) d ≥ 3, only the links of the loop: insert (K − F_j)/(K + κN), F_j = Σ_k f_jk X_k,
after the loop for every j. Each factor has mean square ≤ K/(K + κN), and the product gives the exponential decay.
(9) d = 3: all links within the distance M move, a is logarithmic, and V runs along a comb in the next slice. The
Cramér–Rao inequality gives κλ T H_M W² ≤ 196 (1 − W²) if 8λM⁴ ≤ 1.

**Everything is proved in Lean, in every dimension**, for every `Limit R ν β P` (l = N²/β in the
convention of the library, so l = λ): the box theorem is `Limit.tension_width`, the bounds for σ are
`Limit.tension_dim` (d ≥ 4) and `Limit.tension_dim_log` (d ≥ 3), with the special cases
σ ≤ 7·10²¹ l³ for d = 4 (`Limit.tension_cube`) and σ ≤ 5·10¹¹ l² log(1/l) for d = 3 (`Limit.tension_plane`).

**The dimension is now a parameter of the lattice library.** `math.WilsonClustering` defines
`Axis := Fin (Extra.D + 3)`. `Extra` is a class with the instance D = 1, so statements without
`[Extra]` are about ℤ⁴ as before. `[Deep]` means D > 0. Results at strong coupling
(β ≤ 1/1152) are still for ℤ⁴ only.

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonCharge` | `Charged`: an observable that transforms like an open line. `Charged.form`: its correlation in time has a positive quadratic form, so it is convex, log-convex and decreasing. `Form.power`. |
| `WilsonHarmonic` | `step`: the one-step inequality for functions with the Gaussian mean value property. |
| `WilsonCloud`, `WilsonWords` | Independent Gaussian matrices; `pair_noise`: the noise in two words with k common letters costs at most N((1+2N/b)^k − 1). `mix_step`. |
| `WilsonPathStep` | `Limit.average_step`: the one-step inequality for a mean of lattice routes in every infinite-volume limit. |
| `WilsonStairs`, `WilsonStaircase` | The staircases, their common links (`shared_sum`, `common_stair`) and their distance from the straight line (`stair_flat`). |
| `WilsonScaleStep` | `loss`: the induction over scales, with the facts about ℓ as hypotheses (`Loss`). |
| `WilsonTension` | `Limit.any_loop`: loops do not depend on place and plane. `Limit.loss`: all hypotheses of `Loss` hold. |
| `WilsonWeakTension` | `Limit.mean_power`, `Limit.rate_tendsto` (σ exists and is the infimum), and the first version of the bounds. |
| `WilsonRoutes`, `WilsonFar` | Slabs of a route, and the L² distance of two routes in terms of loops. `hat_near`: a staircase is close to the route of constant height. |
| `WilsonPlanar` | `family_drift`: the variance argument. `Limit.planar`: the comparison of two scales for d ≥ 3. |
| `WilsonScaleLog` | The induction with one logarithm. |
| `WilsonDepth`, `WilsonDeepRoutes`, `WilsonTwoScales` | The paths with a height and a depth. `Limit.spread`: the comparison of two scales for d ≥ 4. |
| `WilsonScaleSum` | The induction without a logarithm. |
| `WilsonPerimeter` | `Limit.loop_log` (d ≥ 3), `Limit.loop_le` (d ≥ 4), and the second version of the bounds for σ. |
| `WilsonAxial`, `WilsonAxialLaw`, `WilsonAxialCut`, `WilsonAxialForm` | The axial gauge and its law: reflection positivity for all functions, the cut between the times 0 and 1, the weight exp(−β agree). |
| `WilsonFrames` | Rates of a symmetric operator on a semidefinite form: `Slow`, `Frame.rate`. |
| `WilsonLetters`, `WilsonRail`, `WilsonClamp`, `WilsonSeed` | Growth under a transport for all functions of the slices 0 and 1 (`Limit.seed`). |
| `WilsonLadder`, `WilsonQuiet`, `WilsonPeel`, `WilsonSlices` | From one slice to the next (`Limit.peel`, `Limit.ruled`). |
| `WilsonSandwich`, `WilsonDecay`, `WilsonCharges` | String decay (`Limit.charged_decay`). |
| `WilsonAmplitude` | The norm of a transport on the functions of two slices (`Limit.amp_trans`, `Limit.amp_sand`). |
| `WilsonOneStep`, `WilsonMiddle`, `WilsonTrain`, `WilsonBlocks`, `WilsonParts` | Noise with a matrix in the middle, and products of M blocks (`Limit.chain_step`). |
| `WilsonLoom`, `WilsonWeave`, `WilsonStrip`, `WilsonString`, `WilsonGrowth`, `WilsonForce` | Any family of routes between two cross sections. `Loom.tension_le`: σ r ≤ 4δ. |
| `WilsonLegs`, `WilsonReach`, `WilsonWays`, `WilsonBox`, `WilsonTrial`, `WilsonTour` | The routes in a box, their overlap, and the trial state. |
| `WilsonBreadth`, `WilsonSharp` | `Limit.tension_width`, then the powers of λ. |
| `WilsonGenerators`, `UnitaryGenerators` | `Generators R K C`: orthonormal directions with the Casimir sum C. `bend_le`: the second derivative of a plaquette. The directions for SU(n) (`special`, C = n − 1) and U(n) (`unitary`, C = n). |
| `WilsonScore`, `WilsonResponse` | Integration by parts for one step, orthogonal steps, and the inequality for the mean of the loop (`response`). |
| `WilsonLoopBound`, `LogarithmicCutoff`, `WilsonPlaneFrames` | `single` (links of the loop only), the cutoff, and `plane` (the logarithm for d = 3). |
| `WilsonTower`, `WilsonLoopDecay` | `Tower.tower_bound`: the product over all steps. `decay`: exponential decay for all β > 0. `decay_of` allows second derivatives that depend on the spatial links. |
| `WilsonTwoSided`, `WilsonPotential`, `WilsonNear` | `Limit.two_sided_plane`, `Limit.two_sided`; the static potential; `Limit.near_side`, `Limit.near_plane` (how wide the boxes can be). |

The modules are imported in `lean/math/All.lean`. `lean/checks/CheckWilsonTension.lean`,
`lean/checks/CheckWilsonPerimeter.lean` and `lean/checks/CheckWilsonSharp.lean` spell out the definitions,
state the results for SU(n) and print the axioms (`Final.sharp_three`, `Final.sharp_four`, `Final.sharp`,
`Final.wide` in the last one). `lean/checks/CheckWilsonTwoSided.lean` does this for the sharp loop bounds, the
potential and the box widths, for SU(n) and U(n).
All changed and new files compile with warnings as errors. Every module of `lean/math` above the
changed base and 180 of the check files that use the lattice were recompiled after commit e35a5aeb, without
an error. The modules of the fourth version and the modules that use the changed `WilsonSkew` pass in the same way.
`release.py` was not run, and nothing was added to `results.tsv` or `evidence.tsv`.

**Prior work found in this round.** The gap closing (round 8) is not new in
substance for d = 4: Rémondière (Zenodo 24157182, SU(2)), Boiko (Zenodo
24531438, SU(2), free limit) and truth-mines PR 978 (Lean, SU(N), merged
21 December 2026, before our commit). Do not claim priority for it. For the
string tension bound, searches of the web, arXiv, Zenodo and GitHub found
nothing. **Borgs–Seiler has now been read** (the preprint MPI-PAE/PTh 16/83, 88 pages, a scan in
KEK's public library; not the journal version). It has no upper bound on σ: (II.48) and
(II.50) are σ_tH ≤ σ_P and σ_P(∞) ≤ σ_W. Its infrared bound (III.59) has the factor
(1+2λ)^L − 1 of our straight line, by the same count, so only the average over paths and the
zero-temperature use are ours. It gives deconfinement for L ≲ c/λ time layers in d ≥ 4, which
suggests σ = O(λ²) there but does not prove it. INSPIRE's list of papers citing it was
checked by title only. Ito, Nucl. Phys. B 205 (1982) 440, bounds σ above for U(1), d = 3,
Villain action, exponentially small (abstract read only). The paper draft says all this.

**Next steps, in order.**

1. The paper compiles (45 pages since round 13, tectonic) and has its author line and AI-use section since
   186f0e7d. The arXiv submission is in the user's hands. It needs the .tex file, not a PDF. Send no emails about it
   without the user's go-ahead.
2. Any copy of the paper without Theorem 5 (no logarithm for d = 3), or with a constant C_N in it, is older. Use the current file.
3. The user wants every statement of the paper proved in Lean first, with the three standard axioms only. After a change
   compare each statement with its Lean version. Section 17 of the paper names the files.
4. If the user wants a stronger result, a candidate without a proof so far is the logarithm in V(R) for SU(N) and d = 3. The idea is
   below. More candidates are in round 13 above.
5. Optional: the round 8 result for `wilsonLaw` in `CheckLatticeMass`.

**The logarithm in V(R) for SU(N), d = 3 (hand sketch, not proved).** Use `decay_of` with the comb frames. Its bound is
the mean of Π_j J_j/(J_j + κλ), where J_j depends on the spatial links of the slice j + 1. For typical links J_j ≤ C/log M. The slices with
rough links need a bound of the kind E exp(s Σ_j cost(p + j e₀)) ≤ (1 − s)^(−N²T) for one spatial plaquette in T slices,
from Gaussian domination. This should give V(R) ≥ cκλ(1 + log min(R, 1/(Nλ))).

**The last logarithm for d = 3 is removed (Lean and paper, 23 December 2026).** Round 13 has replaced this version by one in which C
depends only on d. The older proof is still in the library.
For every N and every d ≥ 3 there is a constant C such that σ ≤ C λ² for all closed G ⊂ U(N), all λ ≤ 1/4 and all
limits of cubic periodic tori (`Limit.tension_quadratic` in `WilsonQuadratic`). C depends only on N and d. It is not
explicit. The blocks of the proof have a side of about 2·10²⁴, so C is astronomically large. The statement is new only for d = 3; for d ≥ 4 the bound λ^(d−1) is better.
Lean accepts the theorem with the axioms `propext`, `Classical.choice` and `Quot.sound` only.

- *Files.* 78 new modules in `lean/math` (all imported by `WilsonQuadratic`) and `lean/checks/CheckWilsonQuadratic.lean`, with the
  statements for SU(n) and U(n) in dimension 3. They were built from scratch together with all library modules below them
  (the new ones with warnings as errors), and Lean's `leanchecker` was run on them. `release.py` was not run. The written
  proof in the paper (Sections 10 to 16) follows the Lean proof, and Section 17 lists the Lean file of every step. An older hand proof,
  which differs in details, is in `~/quantum-scratch/ym/tension/notes/nolog` on conductor.
- *Idea.* Thin lines have a self-energy with a logarithm. So the string is made of fat lines. The lattice is divided into
  blocks of side B, and the line of the next level is a unitary average of B lines in a row over the sites of a block
  (`WilsonCayley`, `WilsonMesh`). This is repeated up to the width ≈ 1/λ.
- *One step in time* (`WilsonSmear`, `WilsonPairNoise`, `WilsonThird`). One step between two slices is not worse than
  independent noise of variance 1/β on every link. This holds for all functions, not only for polynomials.
- *Noise estimate* (`WilsonNoiseBound`). Such noise changes a line of any level in L^(2k) by at most C k² √λ, if the
  plaquettes made of the lines of the lower levels are small. No logarithm appears, because each link enters a fat line with
  a weight that decreases geometrically with the level.
- *Many steps* (`WilsonCurrentSum`, `WilsonSlack`). By reflection positivity s steps cost only √s times one step.
- *Induction* (`WilsonTwist`, `WilsonFoldChain`, `WilsonTwistClimb`, `WilsonEveryLevel`). The averages in a slice across one
  axis are compared with averages in all directions. The difference is of the second order, and reflection makes its sum over a
  block smaller by the factor 1 − 1/(8k). So the plaquettes of the lines of level j stay below C k³ √(λ Bʲ).
- *End* (`WilsonThick`, `WilsonBeak`, `WilsonFatString`). A string whose ends become thin like a cone still decays at least
  like e^(−σR) per step. Moved by s ≈ c/λ steps, a string of length ≈ c/λ hardly changes. So σ (c/λ)² ≤ 1.

Notes on what does not work (for later attempts on better constants or other bounds):

- *Obstruction.* Let W₀ be the rectangular loops of the Gaussian U(1) field on ℤ³ and s = c λ² log²(1/λ).
  W = W₀ exp(−sRT) is symmetric, has reflection positivity in both directions, and satisfies the
  loop bound of the paper for d = 3. Its string tension is s. So rectangles, positivity and the loop bound alone
  cannot give more than log².
- *The box theorem* cannot do it for U(N) and SU(N): its condition fails for w ≥ C/(λ log(1/λ)) (`Limit.near_plane`).
- *Averages of thin lines cannot do it.* Every thin line has a self-energy of order λ w log w. Jumps of size v
  cost λ v log v, so within a cost of order λ per unit length the lines spread only over v ≤ w/log w.
  Any balance of jumps against the attraction of two lines gives λ² log(1/λ) again.

Still open for d = 3: a lower bound on σ of the order λ², and an explicit constant without the logarithm.

**Beyond λ^(d−1) for d ≥ 4 (open).** The box stops at w ≈ 1/λ because thin lines lose their mean there. Heuristically
two lines with short jumps would give λ⁵ for d = 4 and σ = 0 for d ≥ 5 (the relative motion of two lines has no bound state
in d − 2 ≥ 3 dimensions). The missing step is a bound for the contact density of the lowest state of two lines in
terms of energies measured relative to that state. Deconfinement for d ≥ 5 at zero temperature is not
known for nonabelian groups, as far as we know, so this step should be hard.

### Claude round 8 on 22 December 2026: the mass gap closes as β → ∞

The user asked for "a publishable result". This is the candidate. For every
ε > 0 there is β₀ such that for all β ≥ β₀ the lattice mass is less than ε, in
every infinite-volume limit on ℤ⁴ and along every axis. It holds for SU(n)
with n ≥ 2, and for every compact group with a one-parameter subgroup that
moves in the representation. Finite groups are excluded. So the correlation
length diverges, which a continuum limit needs. **Neither U18 nor U23 is
proved.** There is no rate, no positive lower bound on the mass at large β and
no continuum limit. The statement and a proof outline are in
`docs/WilsonStrongCoupling.md`, "The mass tends to zero at weak coupling".

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonFrobenius` | The real inner product on matrices and its invariance under the group. |
| `WilsonGaussian` | `quadratic`, `quartic`: Gaussian domination for a reflected pair of fields. The direction may depend on the field. |
| `WilsonCurrent` | `Limit.current`: b·E⟨J′,J⟩ ≤ d Σφ² for a covariant weighted change of links in one time step. `Limit.quartic_face`: b²·E‖ρ(U_p)−1‖⁴ ≤ 48d² for every plaquette. b = β/N, d the real dimension of the matrices. |
| `WilsonSkew` | `Limit.skew`: a move of finitely many links may depend on all links it does not move. |
| `WilsonComb`, `WilsonRough` | The gauge of a comb of paths. `Flat R k F`: F is at most C·(roughness)^k. `Flat.mean`: b^(k/2)·E\|F\| ≤ C for k ≤ 4. |
| `WilsonFlow` | One-parameter subgroups and the first and second differences of a plaquette along them. |
| `WilsonProbe` | The observable: the largest inner product of a weighted sum of plaquettes with a conjugate of X. `probe_energy` bounds its change in one step. |
| `WilsonVariance` | `density_square` and `variance`: a lower bound for the variance which does not depend on β. |
| `WilsonTent` | `data`: the explicit weights, products of tent functions. |
| `WilsonCritical` | `slow`, `critical`, `mass_vanishes`, and for SU(n) `special_flow`, `special_slow`, `special_critical`. |

- Checks: `CheckWilsonCritical` is new. It also proves `finite_none`,
  `no_uniform_gap` and `energy_vanishes`. All eleven modules and the check
  pass with warnings as errors, with standard axioms only. The whole library
  was not rebuilt, and `check_wilson_frontier.py` was not run.
- Prior work (superseded, see round 9: earlier proofs exist for SU(N)): a search on 22 December 2026 found no earlier proof that the
  infinite-volume mass tends to zero for a nonabelian group in four
  dimensions. Chatterjee's survey (arXiv:1803.01950, Problems 5.1 and 5.2)
  poses the mass gap and the diverging correlation length as open. Read those
  two problems again before citing them. A search does not prove novelty.

**Next steps, in order.**

1. The paper draft: statement, proof, relation to prior work, what Lean
   checks, and what it does not show. Not started.
2. State the result for `wilsonLaw` in `CheckLatticeMass`, as for rounds 5 to 7.
3. Optional: the correlation at every distance, Cov(O, O n steps later)
   > qⁿ Var(O), from positivity of T. Dimensions d ≥ 5 should follow in the
   same way. In d = 3 the weights must change, because the comb uses the third
   spatial axis. A power-law rate from exponential moments is a paper idea
   and has not been checked.

**The move to conductor.** The clone is `~/quantum` on `brett@conductor`.
Data that is not in git (Erdős certificates, PDFs, CSV files,
`map/tools/decls.json`) was copied into it. On 22 December the Erdős work moved
to its own repository, `github.com/Kuprel/erdos` (`~/erdos` on the Mac). Scratch files are in
`~/quantum-scratch/ym/`: `thooft/` has the build scripts and logs, `lit/` has
the preprints used in the search. They are untrusted downloads: run Python on
them with `-I`. `tension/` has the notes of round 9 and a build script. The build folder of round 9 in `/var/tmp` was
deleted on 24 December. Do not use the older scripts in `thooft/` for a final check: they link compiled files from
before the dimension parameter, and Lean gives no error when old and new compiled files are mixed. Build in an empty
folder instead. This compiles a file and everything it imports from the last commit, with three jobs at once:

```
D=$(mktemp -d /var/tmp/brett-jepa-ym.XXXXXXXX)
B=~/quantum-scratch/ym/tension/build.py
python3 -B $B $D checks/CheckWilsonQuadratic                                   # 188 modules, about 22 minutes
python3 -B $B $D checks/CheckWilsonQuadratic --replay math/WilsonQuadratic     # Lean's leanchecker on one module
rm -rf $D
```

### Claude round 7 on 22 December 2026: the Hamiltonian at fixed spacing (committed as `fabf375f`)

The user asked for the next step named in round 6: T is injective on the
gauge-invariant states for β > 0, which gives H with T = e^(−H). It is done
for every faithful representation, in every infinite-volume limit and along
every axis, and also for `wilsonLaw`. **Neither U18 nor U23 is proved**, and
this gives no positive lower bound on the mass for β > 1/1152. Exact
statements are in `docs/WilsonStrongCoupling.md`.

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonLayer` | `layer`: on a torus of even side one term of the exponential series of the cut plaquettes gives a nonnegative form, at most n!/βⁿ times the form with the full weight. The constant does not depend on the volume. |
| `WilsonMoves` | `Limit.move`: multiplying finitely many links by fixed group elements changes a limit state only by the local weight, at every real β and for every limit. `Realizes.renewed`: averaging over links at times ≥ 1 keeps the state of an observable. |
| `WilsonNull` | `Realizes.null`: if Tψ = 0, then ψ is orthogonal to every later observable times one term of the series. |
| `WilsonKernel` | `Realizes.kernel`: for β > 0 and a faithful representation, Tψ = 0 exactly when ψ is orthogonal to all gauge-invariant local states. |
| `PositiveHeat` | Abstract and reusable. `generates_iff`: a positive contraction is e^(−A) for some A exactly when it is injective. `Generates.unique`. `Generates.mass_iff`: T ≤ e^(−m) off a fixed vector exactly when A ≥ m there. `GeneratesOn` is the version for a step that lives on a subspace. Built on `HeatGenerator`. |
| `WilsonHamiltonian` | `physical` (closed span of the gauge-invariant local states) and, for `RealizesAlong`: `kernel`, `injective_on`, `never_zero` (connected correlations are strictly positive), `hamiltonian` (exactly one H), `energy` (self-adjoint, H ≥ 0, HΩ = 0, lowest energy above the vacuum = lattice mass, unique unitary flow), `energy_le`, `strong_energy`. |

- Changed: `WilsonStrongCoupling` (`special_kernel`, `special_hamiltonian`,
  `special_energy`; it now imports `WilsonHamiltonian`) and
  `CheckLatticeMass` (`step_kernel`, `has_hamiltonian`, `lowest_energy`).
- Checks: `CheckWilsonHamiltonian` is new. It also proves that both
  hypotheses are needed: `zero_coupling` (β = 0) and
  `trivial_representation`. It and the four checks that use changed modules
  pass with warnings as errors, with standard axioms only. The whole library
  was not rebuilt.
- Not proved: any bound on the spectrum of T near zero, and a version for
  representations that are not faithful.
- Not registered: no map boxes and no `results.tsv` rows.
- The conductor directory for this round was deleted.

### Claude round 6 on 22 December 2026: the time step is a positive operator (committed as `9db42722`)

The user asked for the third next step named in round 4: positivity of the
one-step time operator T by reflection through links. It is done, for every
β ≥ 0. **Neither U18 nor U23 is proved**, and this gives no lower bound on
the mass for β > 1/1152. Exact statements are in
`docs/WilsonStrongCoupling.md`.

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonMidplane` | `positive`: on a periodic lattice of side 2H the Wilson law is reflection positive in the planes halfway between the times 0, 1 and H, H+1, for β ≥ 0. Each cut link is split into a product of two Haar variables, so no gauge fixing is needed. |
| `PositiveStep` | Abstract facts for a positive contraction T that fixes a unit vector: square root, log-convex correlations, `one_step` and `gap_iff` (a gap is seen after one step), spectrum in [0,1], real powers `flow` with the same gap. Reusable. |
| `WilsonPositive` | `Realizes.positive_iff`: T is positive exactly when the state is reflection positive in the plane between two time slices. `RealizesAlong.positive`: T is positive in every limit, along every axis, at every β ≥ 0. Also `gap_step`, `effective_mass`, `spectrum_real`, `real_time`. |
| `WilsonSector` | `Limit.regauge`: every limit is gauge invariant. `Realizes.averaged`: T maps every local state to a gauge-invariant local state. `RealizesAlong.gauge_mass` (every real β): the lattice mass is the mass of the gauge-invariant states. `RealizesAlong.gauge_step` (β ≥ 0): it is at least m exactly when every gauge-invariant local observable has G(1) ≤ e^(−m) G(0). |

- Changed: `WilsonHalfSpace` (steps of the proof of `gap_iff` are now named
  lemmas; no statement changed), `WilsonStrongCoupling` (`special_positive`,
  `special_one_step`), `CheckLatticeMass` (`gauge_mass`, `positive_step`,
  `one_step` for `wilsonLaw`).
- Checks: `CheckWilsonPositive` is new. It and the three checks that use
  changed modules (`CheckLatticeMass`, `CheckWilsonMassBound`,
  `CheckWilsonStrongCoupling`) pass with warnings as errors, with standard
  axioms only. The whole library was not rebuilt.
- Left open then: T is injective on the gauge-invariant states for β > 0.
  Round 7 proves it.
- Literature: arXiv 2606.19362 (Faizal, Shabir) claims a continuum SU(N)
  theory with a gap. Claude read only the steps that carry the gap between
  scales. Theorems 5.4 and 11.1 treat blocking to a coarser lattice,
  a_(k+1) = b·a_k, and need e^(a_k) bounded along the flow. The continuum
  limit there uses a_k = b^(−k)·a_0. As written that is not a route to U18.
- Not registered: no map boxes and no `results.tsv` rows.
- The conductor directory for this round was deleted.

### Claude round 5 on 21–22 December 2026: the lattice mass is finite (committed as `61a35994`)

The user asked for the two next steps named in round 4: a finite gap for
β > 0, then the same results for the public `wilsonLaw`. Both are done.
**Neither U18 nor U23 is proved.** Exact statements are in
`docs/WilsonStrongCoupling.md`.

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonPair` | Two squares coupled along time, as an integral over eight group elements. `tube_floor`: their characters have correlation at least e^(−4β)(β⁴/24)(2N)⁻⁶·variance². |
| `WilsonPairVariance` | `variance_ge`: the normalized real trace of any nontrivial N-dimensional unitary representation has Haar variance ≥ 1/(2N²). |
| `WilsonPairTorus` | `torus_tube`: exact identity on every torus of side ≥ 5 at every real β, after the neighbouring plaquette weights are divided out. |
| `WilsonHalfSpace`, `WilsonLimits` | Transfer operator for any reflective state, `Realizes.gap_iff`, limits of even periodic lattices at every real β (`exists_limit`, `Limit.reflective`). |
| `WilsonGauge` | `regauge`, `GaugeInvariant`: the dressed squares are gauge invariant. |
| `WilsonMassBound` | `Realizes.finite_gap`, `Realizes.mass_le`: for β > 0 the lattice mass is finite and ≤ 140β + 4 log(1/β) + log(49152 N¹⁰). Only gauge-invariant local observables are used, so this also bounds the mass of the gauge-invariant states. |
| `WilsonVacuumAxes` | Limits are invariant under relabeling of the axes. The mass is the same in all four directions (`RealizesAlong.same_mass`). |

- Changed from round 4: `WilsonInfiniteLocal`, `WilsonInfinite` and
  `WilsonVacuum` now give decay at any rate q ≥ 576β (q = 1/2 before), so
  the mass is ≥ log(1/β) − log 576 for 0 < β ≤ 1/1152. `WilsonStrongCoupling`
  has the SU(n) versions (`special_mass_finite`, `special_mass_between`).
  The main round 4 theorems (`mass_gap`, `cluster`, `area_law`, `special_*`)
  are unchanged. `local_decay`, `cluster_complex` and `later_decay` now take
  the rate q.
- Public law: `lean/checks/CheckLatticeMass.lean` restates everything for
  `wilsonLaw`, public gauge groups and the public time axis. It is listed in
  `ROOTS` of `check_wilson_frontier.py`. The finite bound covers every gauge
  group with more than one element, so every simple one. `special n` is
  SU(n+1) as a public `GaugeGroup`.
- Checks: `CheckWilsonMassBound`, `CheckWilsonStrongCoupling`,
  `CheckWilsonMirror`, `CheckLatticeMass`. All modules and checks pass with
  warnings as errors on conductor. The whole library was not rebuilt.
- Module names `WilsonTube` and `WilsonAxes` were already taken by unrelated
  files. Look for a free name before adding a `Wilson*` module.
- Still not proved: a lower bound on the mass for β > 1/1152, and anything
  about β → ∞. The upper bound grows with β, so it says nothing about the mass
  in physical units.
- Not registered: no map boxes and no `results.tsv` rows.
- The conductor directory for this round was deleted. The public modules
  compile there in about three minutes from the pinned checkout with
  `matching.py`, using the flags in `check_wilson_frontier.py`.

### Claude round 4 on 21 December 2026: strong-coupling Yang–Mills (committed as `ae79476e`)

The user asked to continue toward U18 or U23, proving theorems along the way.
**Neither U18 nor U23 is proved.** What landed is the strong-coupling lattice
theory, for the actual Wilson measure in four dimensions with
0 ≤ β ≤ 1/1152. See `docs/WilsonStrongCoupling.md` for exact statements.

| Module (`lean/math/`) | Content |
|---|---|
| `WilsonSlabs`, `WilsonAreaLaw` | Area law on periodic lattices, uniform in the volume. `loop_reduction` holds at every real β and reduces the area law to a two-link correlation in one slab. |
| `WilsonInfiniteLocal`, `WilsonInfinite` | Infinite-volume state on ℤ⁴: exists, unique (single-link conditional equations), translation invariant, clusters like 2⁻ⁿ. |
| `WilsonMirror` | Site-reflection positivity of the periodic law at every real β, even side. |
| `ReflectionGap` | Abstract step: positive form + symmetric step + decay with any prefactor gives a self-adjoint contraction with a gap. Reusable. |
| `WilsonVacuum` | `mass_gap`: transfer operator with norm ≤ 1/2 off the vacuum. |
| `WilsonStrongCoupling` | Area law on ℤ⁴, and both results for SU(n), n ≥ 2, in the defining representation. |

- Checks: `CheckWilsonMirror`, `CheckWilsonStrongCoupling` (28 theorems,
  standard axioms only). All eight modules pass with warnings as errors.
  Imports were added to `All.lean`, but the whole library was not rebuilt.
- Not registered: no map boxes and no `results.tsv` rows.
- The three next theorems named here were proved in rounds 5 and 6.
- What still blocks U18 is unchanged: an estimate that is uniform as β → ∞ on
  a matched run. Nothing in this round helps with that crossover.
- The conductor directory for this round was deleted.

### Claude round 3 on 21 December 2026: U1 and U2 searches (stopped, not committed)

The user asked to "try to get to proving U1–U32, any of them" and said U6
is already proved. Every other target is a recognised open problem. Only
three have a finite witness that a computer could find: U1 (a better
protocol), U2 (a violating state) and U3 (a distilling vector, believed not
to exist). Claude tried U1 and U2. **Nothing was solved.** The user then
asked to stop gracefully. All jobs were stopped, and the conductor directory
`/var/tmp/brett-jepa-u1.SHaAt8r5` was deleted (no process left).

- **U1.** Code, method, validation and results are in `work/u1-magic/README.md`
  (untracked). Every stabilizer protocol is an (n+1)-qubit graph state up to
  local Cliffords, with 8 corner states per input. The search is exact over
  all LC orbits of connected graphs up to 10 vertices (n ≤ 9 inputs,
  4.1·10⁹ cases), with arithmetic in ℤ[√7]. Nothing beats 3/√7. The value is
  reached only by the pass-through (n=1), the five-qubit code (n=5) and their
  composition (n=9). Annealing for 10–15 inputs found nothing better either. A
  hub-with-leaves family approaches 3/√7 from below; its limit is the
  pass-through. The literature had covered all 5-qubit codes, some 7-qubit
  codes and GF(4)-linear codes below 20 qubits. The negative direction (no
  protocol at any n) is the real open problem. A one-qubit induction fails
  because ρ_T(ε₅) = t Σ_P Π_P⁺ − (3t−1) I/2 has a negative weight.
- **U2.** A gradient search (`work/u1-magic/zy.py`) of ZY/I(A:B) over
  four-party qubit and 3·2·2·3 states found no violation (110 restarts, all
  ≈ 0). Preprints arXiv:2612.03820 and 2612.06097 (December 2026) violate
  the five-party conditioned inequality. They say the four-party case is open,
  and that duality constructions cannot reach four parties.
- Tooling notes: compiling and running the downloaded nauty source was
  refused by the permission classifier, so `lcgen.c` has its own isomorphism
  test. Zsh does not split `$var` into words. Use bash for argument loops.

### Claude round 2 on 21 December 2026 (done, committed on 22 December)

After the first round the user said "Try harder", switched the session
to Fable 5.2 and turned ultracode on (it is off again). Three
multi-agent workflows and several single agents ran. The user later
asked for speed, so compiles ran three at a time and late agents ran at
effort high. Four results landed. **No open target is solved.**
It was committed on 22 December 2026, when the session moved to conductor.

**1. U32: an exact solution other than empty space**
(`lean/math/AdSAnalyticEvolution.lean`, namespace `Theory.AdSAnalytic`;
page `docs/AdSAnalyticSolution.md`; one sentence in `refactor-plan.md`).
U32 (`UnsolvedTargets.nonlinearAdSConcentration`) is the only closed
proposition among U23–U32. Before this round Lean had no solution of
its system except the vacuum, which satisfies the statement only for
ε > 1 (there A = 1 everywhere).

- `exists_nontrivial_evolution (k) (hε : 0 < ε)`: there are T > 0 and
  an `Evolution` with `solves T`, `small k ε` and A(T, x) < 1 at some
  interior x. No hypotheses.
- `concentration_of_one_le (k) (hε : 1 ≤ ε)`: U32's statement holds for
  every ε ≥ 1. The case ε = 1 is new.
- `concentration_iff`: U32 is equivalent to its restriction to
  0 < ε < 1. That range is the instability conjecture of Bizoń and
  Rostworowski and **stays open**. The solution lives for a short time
  (|t| < 1/60000) and says nothing about long-time dynamics.

Method: Cauchy–Kovalevskaya in a regular variable. With y = sin²x,
φ = cos⁴x·Ψ, velocity = cos⁴x·X, g = (1−y)Ψ_y − 2Ψ,
e = (1−y)³(4y g² + (1−y)X²), a = A e^(−δ) the system is Ψ_t = aX,
X_t = 8ag + 4y(ag)_y, δ_y = −e/2,
y(1−y)A_y = (1+y)(1−A) − y(1−y)Ae/2, with polynomial coefficients and
no singular point at y = 0 or y = 1. Data Ψ = c, X = 0 (the lowest
mode). The chain, 30 modules:

| Step | Modules | Content |
|---|---|---|
| Definitions | `AdSRegularSystem`, `DoubleSeries`, `DoubleSeriesOps` | The regular system `Fields.Solves τ r`; `Formal := PowerSeries (PowerSeries ℝ)`. |
| Back to the target | `AdSRegularSlices`, `AdSRegularInitial`, `AdSRegularEvolution` | A solution of the regular system on a box gives an `Evolution` with `solves T` (`evolution_solves`), a smooth cutoff outside the box (`exists_cutoff`), smallness and A < 1 from the data (`lt_one_of_data`). |
| Formal solution | `AdSSeriesAlgebra`, `AdSSeriesExp`, `AdSSeriesSystem`, `AdSSeriesCausal`, `AdSSeriesSolution` | Namespace `Theory.AdSSeries`: `psi c`, `chi c`, `A`, `δ` as double power series by recursion on the order in t; `psi_equation`, `chi_equation`, `solution_unique`. |
| Weighted norms | `DoubleSeriesTameWeights`, `DoubleSeriesNorm`, `DoubleSeriesNormOps`, `DoubleSeriesTame`, `DoubleSeriesTameOps`, `DoubleSeriesTameCausal`, `DoubleSeriesTameStep` | Namespace `Theory.DoubleSeries`: `nrm ρ m U`, `Tame K ρ₀ B M U` (order m in t bounded by B Kᵐ/((m+1)²(ρ₀−ρ)ᵐ) on every radius ρ < ρ₀), loss of one derivative, `Tame.step_of_dt` (needs 4C ≤ BK), `converges_of_tame`. |
| Convergence | `AdSConvergeDerived`, `AdSConvergeStep`, `AdSConvergeSolution` | Namespace `Theory.AdSConverge`: `hyp_all` for |c| ≤ 1/400000 with K = 60000 and ρ₀ = 4; `convergentSolution` with τ = 1/60000, radius 2 in y, and |coeff (1−A) m n| ≤ (1/400)·30000ᵐ·(1/2)ⁿ. |
| Series to functions | `DoubleSeriesEvalSum`, `DoubleSeriesEvalMul`, `DoubleSeriesEvalDeriv`, `DoubleSeriesEvalSmooth`, `DoubleSeriesEvalCalculus` | Namespace `Theory.DoubleSeriesEval`: `evalCalculus τ r : Theory.AdSAnalytic.EvalCalculus τ r` (sums, products, exponential, both derivatives and smoothness of convergent double series). |
| Assembly | `AdSAnalyticCalculus`, `AdSAnalyticSolves`, `AdSAnalyticAssembly`, `AdSAnalyticEvolution` | `ConvergentSolution` and `EvalCalculus` are structures, so the last file is three short applications. |

Checks: `CheckAdSRegularEvolution`, `CheckAdSSeries`,
`CheckDoubleSeriesTame`, `CheckAdSConverge`,
`CheckAdSAnalyticEvolution` (restates the three theorems with root
names `_root_.UnsolvedTargets…`, including the ε = 1 instance).

**2. U23 row 7aa: every order of the SU(N) torus expansion**
(`EuclideanWordTorusOrdersPoly`, `EuclideanWordTorusOrders`,
`EuclideanWordTorusSeries`; check `CheckEuclideanWordTorusOrders`).
`coefSU j t` is the sum over pairs of diagrams of
exp(−t(|λ|+|μ|)/2)·`orderPoly t (c(λ)+c(μ)) (|λ|−|μ|) j`, where
`orderPoly` is the coefficient of zʲ in exp(−tcz + te²z²/2).
`torusZSU_orders` (N^h times the remainder after h terms tends to
`coefSU h t`), `torusZSU_orders_bound` (remainder ≤ K/N^h for all
N ≥ 1), `coefSU_zero`, `coefSU_two = torusCorrection`, `coefSU_odd`,
`torusZSU_evenExpansion`, which is the predicate
`UnsolvedTargets.Infrared.evenExpansion` that U28 states for Wilson
loops in four dimensions. U28 itself is not addressed. The expansion
is asymptotic; no convergence in 1/N is claimed.

**3. U23 row 7ab: branched covers of the torus without characters**
(19 modules `EuclideanWordHurwitz*`, `EuclideanWordBranchedCovers`,
`EuclideanWordBranchedCoversSeries`; seven check files
`CheckEuclideanWordHurwitz*`, `CheckEuclideanWordBranchedCovers`).
`Hurwitz.coverCount n k` counts tuples (a, b, τ₁…τ_k) in S_n with every
τᵢ a transposition and a b a⁻¹ b⁻¹ τ₁⋯τ_k = 1.
`coverCount_eq (n k)`: it equals n!·∑ over diagrams with n boxes of
content^k, for all n and k, with no hypotheses. The textbook proof
uses the characters of S_n, which Mathlib lacks. This one does not:

- `coverCount_eq_trace` (`…HurwitzCount`, `…CountPairs`): the count is
  n! times the trace of the k-th power of "sum over the products with
  all transpositions" on class functions;
- `cutJoin N n : CutJoin N n` (`…CutJoinSums/Poly/Matrix/Trace`,
  `…CutJoin`): multiplied by the Vandermonde product, that operator is
  diagonal on monomials;
- `independent n : Independent n` (`…Orbits`, `…Independent`,
  `…IndependentPowerSums`): the products of power sums are independent;
- `trace_swapOpClass_pow` (`…Diagrams`, `…Alternating`,
  `…SpectrumCount`, `…SpectrumMap`, `…Spectrum`): hence the trace is
  the sum of content^k.

Corollaries: `factorial_dvd_coverCount`, `coverCount_zero`,
`card_commute_eq_factorial_mul_card_diagrams`, `coverCount_odd`,
`coverCount_two`, and in the series file `torusCorrection_eq_covers`
(the content term of the 1/N² coefficient of row 7z as a generating
function of covers with two branch points).

**4. U23 row 7ac: the Gross–Taylor form of every coefficient**
(`EuclideanWordTorusGrossTaylor`; check
`CheckEuclideanWordTorusGrossTaylor`). With
`branchedWeight n k = coverCount n k / n!`, `coefSU_eq_covers`:
for t > 0 and every j, `coefSU j t` is the convergent sum over (n, m)
of exp(−t/2)^(n+m)·`sheetCoef t j n m`, where `sheetCoef` is a finite
sum over l with 2l ≤ j, k = j − 2l, of
(t(n−m)²/2)^l/l!·(−t)^k/k!·∑ᵢ C(k,i)·w(n,i)·w(m,k−i).
`sheetCoef_odd`: odd orders vanish at each (n, m). The expansion is
restated with these coefficients (`torusZSU_orders_covers`,
`torusZSU_even_bound_covers`, `torusZSU_evenExpansion_covers`).

**Not proved in rows 7aa–7ac.** Migdal's formula stays an input.
`coverCount` counts tuples of permutations; the passage to covering
maps of the torus is proved only without branch points (rows 7p, 7q).
The connected covers (the free energy), a geometric reading of the
(n−m)² insertions, U(N), the sphere and higher genus are open.

**Verification by Claude, from the installed files, on conductor,
with warnings as errors.** U32: 30 modules and 5 checks, all exit 0,
152 axiom reports. Rows 7aa and 7ab: 22 modules and 8 checks, all
exit 0, 97 reports. Row 7ac: 1 module and 1 check, exit 0, 16 reports.
Every report lists only `propext`, `Classical.choice`, `Quot.sound`.
A text scan of the 53 modules and their checks found no `sorry`,
`axiom`, `native_decide`, `unsafe`, `opaque` or `implemented_by`, no
option other than `autoImplicit false`, and two local instances (a
`HasAntidiagonal` instance with its proof field in
`DoubleSeriesEvalSum`, and `open scoped Classical in` in the Hurwitz
definitions). A name scan found no clash between the 944 public
declarations of the 53 modules and the other modules of `lean/math`.
`All.lean` itself was not compiled. The sources in the compile base
equalled the repository before the comment fixes described next.

**Independent verifier agents** then passed both U23 lanes. All
orders: recompile, axiom reports for all 53 public declarations, the
expansion checked in 80-digit arithmetic to order 8 at t = 3 and
t = 11/2. Cover count: recompile, 351 axiom reports, a negative
control (a false value, an unused hypothesis and a `sorry` were each
rejected), the count by enumeration for n, k ≤ 4 and by convolution
for n, k ≤ 6, `CutJoin` for 17 pairs (N, n). Their wording remarks
were applied to five comments (the Hurwitz definition files and
`EuclideanWordBranchedCovers` now say that the tuples are not
identified with covering maps; `EuclideanWordTorusCorrection` and
`CheckEuclideanWordTorusOrders` point to the new modules), and the 35
affected files were recompiled once more: all exit 0, 124
axiom reports, standard axioms only. The U32 chain had no separate
verifier agent, because its workflow was stopped once the parts
existed. Its check is Claude's recompile, the statements pinned to the
root names of `UnsolvedTargets` in the check file, and a reading of the
target's definitions.

**Minor points left as they are** (from the cover-count verifier).
`trace_swapOpClass_pow` keeps `CutJoin n n` and `Independent n` as
hypotheses although both are theorems now; `coverCount_eq` discharges
them. Two helper lemmas are proved twice in different namespaces
(`CutJoinProof.euler_monomial` and `Spectrum.euler_monomial`;
`CutJoinProof.mem_swaps_iff` and `mem_swaps`). The short name
`Hurwitz.independent` also exists as `Theory.EuclideanWord.independent`
in `EuclideanWordCutoffs`; use full names when both namespaces are
open. Attributions in module headers (Frobenius, Hurwitz, Goulden and
Jackson, Dijkgraaf, Gross and Taylor) were written from memory and
not checked against the papers.

**Docs written.** `docs/AdSAnalyticSolution.md` (new); three sections
at the end of `docs/EuclideanWord.md` ("Every order on the torus",
"Counting branched covers without characters", "Every coefficient
counts pairs of covers"); rows 7aa, 7ab, 7ac in `docs/U23Roadmap.md`;
one sentence on U32 in `refactor-plan.md`.

**`All.lean`.** The 53 modules are imported at their alphabetical
positions. During the round another session sorted the whole file and
removed the imports of about 88 modules it deleted; those hunks are
not Claude's. If a commit is requested, stage only the 53 added lines
(a patch with `git apply --cached`), and stage the files of this round
by explicit path: the 53 modules, the 14 new check files, the comment
change in `lean/math/EuclideanWordTorusCorrection.lean`,
`docs/AdSAnalyticSolution.md` and this file. `docs/EuclideanWord.md`,
`docs/U23Roadmap.md` and `refactor-plan.md` also carry one-line hunks of
other sessions (EuclideanWord line 410; U23Roadmap lines 112, 115,
126, 220; refactor-plan lines 146–910). Stage only this round's hunks there:
the last three sections of EuclideanWord and the sentence before them,
rows 7z–7ac, and the U32 sentence after "Neither touches the gauge
theories the targets name."

**Not done.** No commit. No `lean/results.tsv` code, no proof-map box,
no artifact republished (another session edits those files).
`docs/U23Roadmap.md` has two links to `BMNBESIdentification.lean` and
`BMNDiagramPrediction.lean`, which another session deleted from the
working tree; that is its work in progress.

**What could come next.** For U32 nothing short of long-time control:
the statement for 0 < ε < 1 asks for concentration at late times, and
this construction gives a short time only. For U23: the connected
covers (logarithm of the generating function, the free energy
F₁ = −log φ and its 1/N² correction), the U(N) theory with its charge,
the monodromy correspondence for branched covers (needs covering-space
theory with punctures), and the sphere (Douglas–Kazakov).

**Lessons for the next multi-agent round.**
- State interfaces as structures (`EvalCalculus`, `ConvergentSolution`,
  `CutJoin`, `Independent`) and let each agent prove one against the
  others as hypotheses. The final assembly is then a few lines, and
  slow lanes do not block fast ones.
- A single agent with a narrow brief and effort high finished each U32
  part in about twenty minutes. The broad workflow lanes took hours.
- Give every agent its own namespace when two might prove similar
  lemmas (`Theory.DoubleSeries` and `Theory.DoubleSeriesEval`).
- A shared compile base must be refreshed when an installed file
  changes: a stale compiled copy of `EuclideanWordHurwitzCount` kept an
  old lemma name and clashed with a later module. Compare checksums of
  the base against the repository before the final recompile.
- zsh does not split an unquoted variable into words. Put lists in a
  file and use `$(cat file)`, or run the script with bash.

**Infrastructure.** The conductor directory of this round
(`/var/tmp/brett-jepa-u23.qrpxN2wZ`, peak about 340 MB) was deleted at
the end, with no process left. The helper
scripts lived in the session scratch folder and are gone with it. The
rules are in "Compiling Lean on conductor" below: `nice -n 19`, one
thread per compile, processes named `jepa`, at most three compiles at
once (the user agreed to three on 21 December).

### Claude round on 21 December 2026 (done)

The user asked Claude to continue U23–U32 and approved four rungs. One
agent proved each and an independent agent rechecked it. Claude then
recompiled every installed file verbatim on conductor: all exit 0, and
every axiom report lists only propext, Classical.choice and Quot.sound.
**None of them solves an open target.** They were committed on main on
21 December 2026 as `ff4ef50e` and pushed to `origin/main` at the
user's request, with no `lean/results.tsv` code or proof-map box.
`docs/EuclideanWord.md` has never been committed and still is not.

1. **U27 witness** (`math.GaussianString`, `GaussianStringCot`,
   `GaussianStringKernel`, `GaussianStringThermal`; checks in
   `CheckGaussianString`). A free Gaussian string with D − 2 = 2 on a
   spatial lattice: the zero-point sum is exactly cot(π/(4r)) − 1, and
   the thermal part has an explicit limit. `staticForce_iff` gives force
   exactly σ + π/(12R²) with U27's order of limits, so
   `confiningStringForce_gaussian` witnesses the U27 predicate. Written
   up in `docs/WilsonLoopPositivity.md#a-free-string-meets-the-target`.
   It says nothing about SU(3).
2. **U30 witness** (`math.MinimalThetaSeries`, `Modular`, `Slope`,
   `Line`, `MinimalTheta`; checks in `CheckMinimalTheta`). Montgomery's
   theorem at α = 1: on the chamber the lattice theta function is
   strictly smallest at (1+i√3)/2, so S(τ) = {−Θ(τ)} satisfies
   `selfDualScalarMaximum`. The route is a Poisson dual series, a
   termwise comparison at fixed height and a contraction on the middle
   line, with no derivatives. Written up in `docs/MinimalTheta.md`.
   Other α, monotonicity in Re τ and anything about 𝒩=4 are not proved.
3. **Row 7z** (`math.EuclideanWordTorusExpansion`, `Content`,
   `Correction`, `Moments`, `Second`; checks in
   `CheckEuclideanWordTorusCorrection`). The SU(N) torus partition
   function has no 1/N term, and N²(Z_N − Z_∞) tends to an explicit
   positive Z₂ given in closed form. Written up in
   `docs/EuclideanWord.md#corrections-on-the-torus` and row 7z of
   `docs/U23Roadmap.md`. Branch points, the sphere and higher genus
   remain open.
4. **Sharp moment constants** (`math.MomentSharpSpread`, `Two`,
   `Plane`, `Ratio`; checks in `CheckMomentSharp`). All three sketches
   below are now proved. Not yet written up in `docs/`.

Two sentences of `refactor-plan.md`, after the U24–U32 paragraph, mention the
model witnesses. `lean/math/All.lean` imports all the new modules.

**Infrastructure lesson.** Lean resolves the root `math` in the first
`LEAN_PATH` entry that has a `math/` directory. A private agent build
directory therefore hides a shared base build, and imports of base
modules fail. The fix used here symlinks every base `.olean` and
`.ilean` into the agent's `build/math/` and removes the target's own
outputs before each compile, so nothing is written through a link. The
conductor directory `/var/tmp/brett-jepa-u23.YjKp6cAs` was deleted when
the round ended.

### Session close on 21 December 2026

The user asked to publish the session to GitHub and stop. **U18 and
U23–U32 remain open.** The earlier eight solved benchmarks have different
statements. See [the comparison](docs/HolographyBenchmarks.md).

| Topic | Result and boundary |
|---|---|
| U23 | Localized packet limits, concentration and rank recovery in the free cylinder model. The interacting AdS/CFT construction is missing. |
| U24 and U18 | An affirmative U24 implies U18 via `WilsonPublicCheck.matched_of_localization`. The new wall, loop and spectral results reduce the remaining question to estimates that must be uniform. No positive common gap has been proved. |
| U25 | The work on cyclic domains and phase comparison gives ways to transfer matching information. The required convergence across periods remains open. |
| Droplet model | Lean proves the exact sample counts even with independent errors through 0.07%. The generalized arguments apply to arbitrary finite log-convex tables, photon counts and quantum overlaps. |
| Manuscripts | [Rényi range](output/pdf/renyi-affinity.pdf) and [Petz overlap dimension](output/pdf/overlap-dimension.pdf) are research drafts with TeX sources. Each identifies its Lean coverage. No paper was submitted and priority remains unconfirmed. |

**Verification.** The session added 390 math modules and 574 check
modules. The final comparison matched all 1,964 source modules in the
targeted build to compiled outputs on conductor. Across 587 check modules,
3,851 axiom reports used only the permitted set. This includes dependencies
and does not cover the whole repository. The private scratch directory
occupied 883 MiB at the final check and was removed under its lock.
Start any future build in a fresh directory. The GitHub update includes
the required existing imports and the previously corrected U32 regularity
annotation. Other work in the shared checkout stays local.

### Final generalizations from the droplet test

**Lean results.** In `Theory.Droplet.MomentFit`, `robust_minimum` covers
0 ≤ δ ≤ 7/10000 with an independent relative error per reading and a
common gain per order. For 2 ≤ N ≤ 6 even the full table fits. For
7 ≤ N ≤ 25 four readings are necessary and sufficient for rejection,
for instance (6,2), (2,2), (6,3), (3,3). For N ≥ 26 two suffice and
one cannot. The pair (6,2), (5,2) works uniformly over N ≥ 26 exactly
when δ < 10306/13758533 by `pair_uniform`.

In `Theory.MomentApproximation.two`, take any finite nonempty list of
strictly increasing real orders sᵢ and positive log-convex values Mᵢ.
There are at most as many positive locations xⱼ as readings, with
nonnegative weights wⱼ, such that

    Mᵢ < Σⱼ wⱼ xⱼ^(sᵢ) < 2 Mᵢ   for all i.

Choose supporting slopes of log M. Divide each exponential support by
the table to obtain a positive unimodal row peaking at one. A functional
separating the row cone from the open box (1,2)ⁿ would have positive
total and nonpositive pairing with every row. Decomposing rows into
levels then gives a negative-sum interval through each peak. A minimal
subcover has multiplicities one or two, contradicting nonnegativity of
the functional on the closed box. Rescaling the weights by 2/3 gives
relative error below 1/3. See `finite_prefix` for consecutive orders,
`three_fifths` for ratio errors below 60% after multiplying the gain
by 4/5, and `Theory.PhotonStatistics.realize_finite` for converting finite
atoms into normalized Poisson mixtures.

In `Theory.PhotonStatistics`, let Dⱼ = j! pⱼ for a strictly positive
normalized count distribution and assume Dⱼ² ≤ Dⱼ₋₁ Dⱼ₊₁ at every
interior index. For integers 0 < a < b < m, the four readings are

    g D(m−a)/D(m−b),   g D(m+b)/D(m+a),
    h D(m)/D(m−b),     h D(m+b)/D(m).

With free positive gains g,h and independent relative errors 0 ≤ δ < 1,
`optimal` says every such table admits a mixed Poisson explanation
for these readings exactly when δ ≥ (1−c)/(1+c), where
c = 2^(−2(b−a)/(2b−a)). For a = 1 and b = 3 this is about 27.04%.
Below the cutoff, `strict_example` gives counterexamples even with all
adjacent inequalities strict. Under strict inequalities `any_three`
fits three ratios of a common step by two Poisson means and one gain.
In `beyond_adjacent`, Dⱼ proportional to 1 + 64·8^|j−4| passes every
such triple while the four readings at (m,a,b) = (4,1,3) exclude a
mixture even at 25% error.

**Sharp constants, proved on 21 December 2026** (`Theory.MomentSharp`,
checks in `CheckMomentSharp`). These concern optimal universal
constants and a change of dimension. They are separate from the
checked four-reading cutoff above. Lean proves, for moments of finitely
many atoms:

- The spread inequality A ≤ cosh((a/b) arcosh B) (`spreads`), from
  inverting `SymmetricMoments.envelope`.
- Sketch 1: for every F < 2 a strictly log-convex five-entry table
  meeting the hypotheses of `MomentApproximation.two` has no fit with
  M ≤ L ≤ F·M (`two_optimal`). For five-entry tables the best factor
  is exactly 2 (`factor_iff`). At fixed γ the tables r^|t| force
  F ≥ 2^(1−γ) (`limit_bound`). The strict example is exp(c|t| + t²),
  not the sketch's family.
- Sketch 2: a tolerance is universal for the four readings exactly
  when δ ≥ 3/5, even with the fitter's own gains (`universal_iff`,
  `ratio_readings_sharp`). The condition b > 2a is not needed.
- Sketch 3: for every δ < 1 there are n and T > 0 such that the
  two-variable readings admit no fit (`no_universal`); n > (1+δ)/(1−δ)
  suffices in the proof. The data are log-convex along every line
  (`line_slopes`).

Not covered: measures with infinitely many atoms, tables with fewer
than five entries, whether 2^(1−γ) is attained, other reading schemes,
and the statement for every large n and T. The original sketches
follow.

1. Put A = √(M(m−a)M(m+a))/M(m), define B at b, and set γ = a/b.
   For moments, A ≤ C(B) where C(z) = cosh(γ arcosh z). Take the
   log-convex table M(j) = r^|j−m| at the five indicated orders.
   If moments L satisfy M ≤ L ≤ F M, then rᵃ ≤ L(m) C(F rᵇ/L(m))
   ≤ F C(rᵇ) since C(z)/z decreases. Let r grow, then let γ go to
   zero. This forces a universal F ≥ 2. Strict examples use
   (1 + r·r^|j−m|)/(1+r) with the same limit.
2. Keep the first two ratios but use h M(m)/M(m−a) and
   h M(m+a)/M(m) for the last two, taking b > 2a. Write
   s = (1−δ)/(1+δ). A fit with spreads A′,B′ forces A′ ≥ √s A
   and B′/A′ ≤ B/(√s A). Splitting at B′ = B and using monotonicity
   of C and C(z)/z gives √s A ≤ C(B). The same family forces
   s ≤ 2^(−2(1−γ)) in the limit, hence the universal ratio tolerance
   must reach 3/5 as γ goes to zero.
3. In two variables take vᵢ = (i,1) and F(v) = exp(T ‖v‖). Compare
   F(vᵢ)/F(0) with F(vᵢ+vⱼ)/F(vⱼ) using one gain per i. For moments
   the matrix Gᵢⱼ = M(0)M(vᵢ+vⱼ)/(M(vᵢ)M(vⱼ)) minus the all-ones
   matrix is a covariance matrix. Thus Σᵢⱼ Gᵢⱼ ≥ n². The diagonal
   entries are at most 1/s and the others tend to zero by the strict
   triangle inequality as T grows. Choosing n > 1/s rules out any
   fixed universal δ < 1 for these multivariate data.

### Detailed session record

**Continuation on 2026-12-21 UTC.** The new U23 calculations start with
`SqueezeRank`. For D > 0 colours and a fixed a > 0, the proposed survival
probability cosh(a/√(2D))^(−D) decreases strictly in D. This follows from
the strict decrease of log(cosh x)/x² for x > 0. All 12 reports in
`CheckSqueezeRank` passed. Connecting this formula to the localized
evolution is a separate step. No physical target was closed.

`CheckPacketLocalization` passed 18 reports for `PacketLocalization`,
`IteratedUniform` and `GalerkinIteration`. A normalized, nonnegative
continuous weight with shrinking support is enough for joint convergence
of a vector-valued average, even as the observation time varies. A
concrete weight is constructed for a finite measure with full support.
The Galerkin result passes through the inner limit separately for each
parameter. It gives uniform convergence on compact sets of both endpoint
times and the input vector without a common bound on the pulse heights.

`CheckPacketConcentration` passed four reports. For a finite Borel
measure on a compact metric space with null singletons, every positive
measurable set contains a strictly smaller positive measurable set.
Every family of normalized weights as above has divergent squared
integral. A uniform L² bound on these spatial densities cannot hold.

For U25 and U18, `CyclicDomain` proves that matching word Gram
matrices give a unique unitary carrying the exact domains as well as
their closures. Polarization transports bounded operators when their
diagonal readings agree. `CyclicLabels` identifies the label spaces by
faithful actions of a common surjective token family. The two checks
passed 11 and four reports. `HalfPlaneIdentity` passed nine reports
for uniqueness on the upper half-plane when the boundary function
extends continuously by zero. A rectangle argument and Morera's
theorem justify gluing on the boundary. `TemperedRay` supplies the
test-function argument. Boundedness away from height zero permits
holomorphic smearing. Uniform boundedness on joint Schwartz tests
controls moving test functions as the height tends to zero. Two rays
then agree on a test at every positive height if their boundary values
agree on its real translates. `TensorDetermination` detects a continuous
kernel using one smooth bump per coordinate. Its measure needs full
support and does not have to factor. These checks passed eight and
four reports respectively.

The U25/U18 unitary comparison proposed at the previous checkpoint
now passes against the pinned Wilson interface. See
`docs/WilsonPhaseComparison.md`. The three `CheckToken*` files passed
32 reports. `CheckSparseRay`, `CheckSparseInverse`, `CheckSparseUnitary`
and `CheckSparseSelection` passed 35. Under the stated reconstruction
and adjoint hypotheses, separated Euclidean signatures, vacuum product
data and a unitary on all microscopic words determine each other.
This unitary transports the exact common field domains, field graphs,
translations and all measurable joint spectral projections. Under an
alignment, such a unitary for the distinguished theories is equivalent
to matching their selected characters. It conjugates the Hamiltonians
and transfers any existing gap.

`CheckPhaseVariance`, `CheckSparseGrades`, `CheckSparseCoupling` and
`CheckSparsePurity` passed another 27 reports. The same labels work
for all corresponding phases and identify the raw null spaces in
each grade. A coupling admitting word unitaries almost everywhere
must be the graph measure of the unique alignment. Under the table,
reconstruction, adjoint and phase correlation laws, factorization of
the two-copy train on just the raw basis samples is equivalent to a
singleton character space. The actual convergence, factorization and
positive gap estimates remain open.

**U24 work earlier in this session.** The user asked to prove U24 and asked about
brute force. Include U18 in any progress table. Affirmative U24
implies U18 in exactly the registered interpretation by
`WilsonPublicCheck.matched_of_localization`. The November sibling's
`Comparators/Matching/Solution.lean` gives a theorem with the type
`MatchingExistence`. The local check imports the public definitions,
not that solution. A sweep of boxes would miss the ordered unbounded
quantifiers. Keep the work mathematical.

The finite calculation in `WallReciprocal`, `WallMarginal`, `WallDetector`,
`WallCopies`, `WallReplicaScore` and `CheckWallPlaquettes` passed 54
new reports. For the actual Wilson density take b = exp(2 |β| H)
where H counts plaquettes touching visible links. H is at most six
times the number of these links. The wall marginal relative to product
Haar is in [1/b,b]. A Chebyshev inverse of degree at most n−1,
n = ⌈b⌉, gives a visible detector whose score is between 8/9 of
the optimum and the optimum. It is a fixed sum of product Haar
integrals on at most 2n+1 copies, sharing the visible links, with
only the global partition function as normalizer. This removes all
detector choices at fixed slab and controls relative error even for
small scores. It does not show the optimum stays comparable to the
full reflection norm. The copy count can be exponential in H.

`WallDisplacement`, `CheckSlabReflection`, `WallContrast`, `WallScale`
and `CheckSlabCenter` passed 23 reports. Two reflections give a shift.
Compare the overlap with a detector and with its translate to the
adjacent slab. Twice their difference less the detector's squared
norm is eight times the sum of two odd scores for scaled detectors.
Conversely, a bound on the sum of N translated overlaps and a score
of εV on the first slab give an adjacent pair with contrast at least
εV/(4N²) when Nε ≥ 4. The geometry permits centering a narrower
detector at the prescribed half-width k⌈√t⌉.

`HaarCertificate`, `WallPayoff`, `FiniteGame` and `HaarGrid` passed 35
reports. Strict comparison of a fixed detector score with a multiple
of a reflection norm is positivity of one unnormalized Haar integral.
On a compact group use a finite grid with translation errors ≤ δ in
both directions and approximate every product entry to within δ.
The rational matrix gives a bounded search over integer weights.
A pass proves positivity. A failure implies that the integral is
at most 5δ. Every strictly positive integral eventually passes on
fine enough certified grids. Compactness proves grids exist but
does not give an effective mesh for arbitrary continuous observables.
The estimates here concern one box at a time.

The second finite calculation now reaches the optimal score directly.
`HaarEstimate`, `WallEnvelope`, `WallMesh`, `WallIntegral`,
`WallQuadrature`, `WallSearch`, `WallDecision`, `WallSurvey`,
`CheckWallResolution` and `CheckWallBox` passed 93 reports.
Use a single n-point grid controlling both translated and masked
arguments. For each placement use three arrays of n⁴ samples of the
density and its products with the two real components, and n² samples
for the weighted reference. All entries have rational error ≤ δ.
Rational bisection with the finite matrix test gives a Haar estimate
within 4δ. Maximizing 2ra − ma² for |a| ≤ M avoids instability when
the marginal m is tiny. If both components of the target are bounded
by M, the resulting rational estimate of Z times (optimum minus
reference mean) has error at most (32(M²+2M)+4)δ.

For a positive reference, require its computed unnormalized mean
to exceed three error allowances. All placements can meet that
condition on one common grid. A hit proves some score exceeds the
reference mean. A miss proves every score is below twice that mean.
Either outcome is sound for every suitably resolved input, including
at equality. The ordered limits and a lower bound uniform in those
limits remain necessary. No box experiment was run.

The user then specified to skip any finite sweep that cannot prove
the result. `WallTelescoping` passed two reports. For translates of a
detector against a unit difference, a small endpoint difference divided
by the number of steps forces the overlap to fall. A small second
difference permits taking the shift to be even. `RadialStress` and
`WallDistance` passed 16 reports. Write Y for the positive energy
correlation above its plateau and X for −Y′. Differentiating
t⁷(YY″−X²) and controlling its value at infinity gives X² ≤ YY″.
Completing a square in the angular formula gives a bound on every
spatial loss by 5Y/3. A sufficient shift budget is
N = ⌈√(32tY/(εX))⌉. Since 6Y ≤ tX it is at most linear.
A positive limiting rate gives N = O(√t). Conversely even frequently
having N² ≤ Kt forces the rate to be at least 32/(Kε). This last
necessity concerns that particular budget. It does not exclude a
shorter successful shift.

`WallGain`, `WallPrefix` and `WallRun` passed 18 arithmetic and
finite-sum reports. Write V for the squared time-reflection norm
of the target and U for the squared norm of its one-step change.
For disjoint copies of width W with nonpositive pairings, the sum of
N detectors with weight 1/2 has score at least Nq/2 − (NW)²U under
the stated pairing estimates, where q is the score of one detector.
When tU ≤ BV, a fraction W/(C√t) suffices to give a fixed fraction
min(1/8,1/(32BC²)) inside the same width budget C√t. For a detector
of arbitrary parity, stationary arrays with even and odd components
of opposite correlation signs have every prefix second moment bounded
by its length times the sum of the first and last per-copy costs.
The Wilson applications are checked separately.

The Wilson applications passed 119 new reports across 15 checks.
See `docs/WilsonWallAmplification.md`. On the same matched refinement
and axis, `CheckWallAmplify` proves the width-dependent test is
**equivalent** to U24. Even a fixed width with fraction ≥ c/√t would
suffice. `CheckWallScaleTest` gives an equivalent test on two adjacent
slabs of prescribed half-width k⌈√t⌉. `CheckRowLocalization` removes
the parity restriction and measures one overlap A with a detector,
its second moment b and the second moment S of a sum of N translated
copies. It suffices and is necessary to reach N(2A−b)−S ≥ 4V in
total width O(√t) in the ordered sense of the question. N and the
width can both depend on the box. `CheckWallUnsigned` gives another
equivalence with a single unrestricted score and a positive energy
rate. `CheckCopyCapture` and `CheckFiniteCapture` pass the product
Haar and rational tests through all the quantifiers. There is still
no uniform lower bound for a matched refinement.

**Stronger U24 implication.** `WallBessel`, `WallStride`, `WallSharp`,
`CheckWallTranslate`, `CheckWallStrideWilson`, `CheckWallOddStride`
and `CheckWallRate` passed 35 new reports. For the variable-width
criterion with constant C, `MatchedModel.visibility_energy` now gives
m ≥ 5/(27 C²) and `visibility_spectrum` excludes the interval
(0,1/(43200000 C²)). These improve the previous constants by a
factor of 25. For the original test take C = max(√D,√D/ε). Use
positive parts in two Bessel bounds for the same row, one against
the target and one against its weighted spatial difference. The
endpoint costs at most V/N for N copies. This still requires finding
the detector. The proof uses no search or numerical measurements.

**A strict ceiling in U24.** The 19 new checks through
`CheckSlabCeiling` passed 109 new axiom reports. For every matched
refinement, spatial axis and D > 0 there exists 0 < c < 1 such that
eventually every allowed width and placement has odd score < cV.
See `MatchedModel.fraction_ceiling`. If the energy rate is zero every
positive odd fraction fails. For positive rate even detectors of
arbitrary parity on the patch obey a strict ceiling. The proof bounds
high differences of their spatial autocorrelations by reflection
positivity. A sum of consecutive gradients has an explicit limiting
profile which violates the bound at a fixed sufficiently large order.
This excludes arbitrarily accurate recovery with one fixed width
budget. It allows positive partial recovery, which is what U24 asks
for. See `docs/WilsonWallAmplification.md` for constants and details.

`WallEllipse` and `CheckWallFraction` passed nine more reports. For
the original U24 constants put P = 2(1−√(1−ε²)). Frequent capture
forces ε < 1, P > ε² and m ≥ 5P/(27D). The same Hamiltonian has
no spectrum in (0,P/(43200000D)). The proof keeps the full row
inequality through both limits and then optimizes the weight.

`CheckSparseMatch` passed six reports. The coupling condition above
on every pair of schedules characterizes U25 once matched runs exist.
For any settling run the raw label kernels agree in each grade.
Factorization on one schedule identifies all the selected Hamiltonians
of that run up to unitary equivalence.

The user asked to solve any of U23–U32 if possible and requested
a high-level table. Include U18 with the ten targets.
For U27, `LoopBounds` passed nine reports. It interleaves even and odd
endpoint comparisons and propagates a positive one-square bound to
rectangles by one-step log convexity.

**U27 positivity is proved for the Wilson measure.** See
`docs/WilsonLoopPositivity.md`. The other thirteen checks through
`CheckLoopPositive` and `CheckHaarSeams` passed 145 reports.
For every matched run and every spatial axis the elementary trace
tends uniformly to one as the mesh is removed. Both reflection cuts
work on the periodic lattice, including the second time seam.
For every 0 < ε < 1 the rectangle mean is eventually at least
(1−ε)^(rt) for all periods and all side lengths below the lattice
period. `four_corners` gives the strict positivity demanded by U27.
`full_square` covers every cell of the physical unit square.
`static_iff` leaves precisely the ordered force limits. This estimate
alone gives no positive lower bound in physical units as d grows.

The next 18 checks through `CheckLoopStatic` and `CheckLoopProbeSizes`
passed 117 reports. One can now prove the microscopic U27 limits
using only larger rectangles. See the second part of
`docs/WilsonLoopPositivity.md`. The adjacent-size inequalities are
strengthened to all finite quadratic forms in the half-path heights.
An exponential tilt preserves them. Fourth differences of tilted
values are nonnegative. This gives a third-difference estimate for
their logarithms on a smaller window. Two products of opposite corners
relative to the center control the error in the force comparison.
The test permits aspect ratios growing with time. The order of limits
is checked in `LoopOrdered`. `CheckLoopStatic.force_of_probes` uses the
actual matched table with explicit hypotheses on macroscopic values
and a supporting potential. The hypotheses still need proof from
the gauge measure. No U number has been closed.

Another 13 checks through `CheckLoopRational` passed 100 reports.
A countable set of measurements suffices for the cutoff and volume
limits of the microscopic force. Test the log mean on rectangles
with positive rational sides after one common affine subtraction at
each period and cutoff. See `RationalLimits` in `LoopCharts` for the
two quantifiers on the periods. Separate convexity deals with all
other lengths and all nearby roundings. The required convergence on
rational sides remains unproved for the matched measure.

Nine checks through `CheckLoopThermal` passed another 38 reports.
Given the rational test, let G be the normalized infinite-volume
log mean. Suppose G(x,t)/t tends to −V(x) for every x > 0. At a
positive integer R where V has a derivative, a uniform upper bound
on G(R,T−6q)+G(R,T+6q)−2G(R,T), q = ⌊T/12⌋, suffices to prove
that the three nested limits give V′(R). The spatial secants
shrink like 1/T and the time interval grows like T. With these
conditions at every positive integer R, the string expansion for
V implies U27 for a matched SU(3) family. These hypotheses are open.

Five checks through `CheckLoopDyadicForce` passed another 32 reports.
The upper bound for 2G(x,t)+G(x,4t)−3G(x,2t) at t = 2^n for each
positive rational radius replaces the time limit and the three-time
bound above. `energy_bracket` gives the energy with error ≤ C/2^n.
`CheckLoopNormalize` and `CheckLoopReference` passed 12 reports.
A prescribed affine subtraction using the physical rectangles
(1,1), (2,1), (1,2) works whenever any common affine subtraction
gives the rational limits. See `docs/WilsonLoopPositivity.md`.

**U23 in the free model.** The five new checks through
`CheckCylinderLocalRank` passed 73 reports. The previous checks on
the distributed sources, two-component threshold and Galerkin criterion
were also replayed. `Model.window` for the distributed source is now
`Model.continuumWindow` to avoid a name collision with finite pulses.
Smooth sources concentrating at a single angular direction and time
recover the squeezing formula at the top of this file. The duration
and spatial radius can shrink at independent rates. At fixed disk
label z, angular centre and pulse area u > 0 the same input on the
collective and boundary sides gives exactly equal readings at every
resolution for equal ranks. For unequal ranks the probabilities are
separated by a fixed positive amount eventually. See the last section
of `docs/AdSCylinder.md`. The disk regulator is held fixed here and
the theories are free singlet sectors. This does not prove U23.

Eight checks through `CheckWallGradientProfile` passed 50 new reports.
Under m > 0, at separations d with d√(m/t) → s > 0, the normalized
Wilson gradient autocorrelation tends to
(1−11s²/5+19s⁴/35−s⁶/35) exp(−s²/2). No detector is assumed.
A sum of k translated gradients differs from k times the first by
at most k²√U in reflection norm. With k√(m/t) → h, the resulting
error on the normalized autocorrelation is eventually at most 12h.
The proof takes h to zero after the ordered limits. See
`docs/WilsonWallAmplification.md`.

Eight checks through `CheckWallTripletLimit` passed 42 new reports.
For U24 with fixed D > 0, let s = max(4,√(Dm)). The new
`MatchedModel.explicit_fraction` bounds any frequently retained
fraction strictly below 1−s⁸ exp(−(s+2/s)²)/6250000. Use the odd
projection and a second translate at scaled spacing 1/s. Reflection
positivity bounds a combination of three correlations with the first
displacement covering the slab. The limiting gradient violates this
bound by a quantified amount. See the end of
`docs/WilsonWallAmplification.md`. Existence of a smaller positive
fraction is still open.

**U26 in the selected vacuum.** Fourteen checks through
`CheckTraceThreshold` passed 96 new reports. The selected connected
trace F is nonnegative and clusters to zero for every matched refinement.
Any open Hamiltonian gap (0,m) gives F(t) ≤ exp(−m(t−r)) F(r)
for all t ≥ r > 0. Given the nonnegative mass representation at positive
integers, this proves zero mass below m. A positive atom at m then
forces m into the spectrum by closedness. The limit of F(n+1)/Kₘ(n+1)
is the weight of the atom. See `docs/WilsonTraceThreshold.md`.
This leaves the invariant-mass representation, the gap and an isolated
positive atom to establish in the same SU(3) refinement.

Eight checks through `CheckTraceSpatial` passed 62 new reports.
The selected real trace pair is radial. Every finite cloud of equally
weighted spatial probes has a nonnegative energy measure for its
positive-time correlation. In particular `Trace.spectral` constructs
ν with F(t) = ∫ exp(−tE) dν(E) for all t > 0. This is an energy
representation. Recovering the measure on invariant mass requires
accounting for the three spatial momenta.

Fifteen checks through `CheckTraceReading` passed 110 new reports.
For every matched refinement the function
L(t) = (t/π) ∫ F(√(t²+x²)) dx on the full spatial line is finite
at all t > 0 and has a positive Laplace measure. Finite differences
in t permit two spatial integrations without assuming fast decay.
The remaining weighted row inequality at t and 2t bounds the
unweighted line integral. See `docs/WilsonTraceThreshold.md`.

**U26 mass representation proved.** The ten checks through
`CheckTraceMass` passed 52 new reports. `Trace.mass_exists` gives a
unique nonnegative invariant-mass law for the selected connected
trace at all positive separations on every matched refinement. Its
Laplace transform is L above. `AbelLayer` writes the threshold factor
as half a momentum interval. `AbelRescale` and `AbelPolar` give the
spatial line integral of one kernel, including zero mass. The
difference identity then recovers F pointwise in `AbelInversion`.
`Trace.mass_growth` gives the high-mass limit without an assumed law.
`Trace.mass_criterion` leaves a physical gap and the isolated positive
weight test on the same SU(3) refinement.

Six checks through `CheckTraceWindows` passed 40 new reports.
`Trace.window_criterion` is equivalent to U26 for the constructed
measure. It uses just signs on three consecutive positive integer
readings at arbitrarily late common indices. Every compactly smeared
field word tests the open Hamiltonian gap. The line integral L of
the trace tests the atom and its isolation. No residue, error
constant or assumed representation remains. The proof and signs are
in `docs/WilsonTraceThreshold.md`. The estimates still need to hold
for one matched SU(3) model.

**Full energy spectrum up to its threshold.** The 14 checks
through `CheckBoostScalar` passed 88 new reports. For every matched
refinement M let Δ be the infimum of the positive spectrum.
`Motion.ray` proves spectrum = {0} ∪ [Δ,∞), with 0 ≤ Δ finite.
`Motion.spectral_type` proves that the projection on a Borel set S
is zero exactly when 0 ∉ S and S ∩ (Δ,∞) is Lebesgue null. In
particular the Hamiltonian has no positive point spectrum. U18
requires Δ > 0 on one model for each group. U26 requires Δ > 0
and a positive isolated **invariant-mass** atom at Δ on one matched
SU(3) model. `Motion.glueball` gives the three-reading test at this
intrinsic Δ. See `docs/WilsonTraceThreshold.md`.

**U24 with three ordinary overlaps.** The 15 checks through
`CheckWallWideTest` passed 54 new reports. For a fixed positive
integer k set W = 2k⌈√t⌉. For any continuous detector a in a patch
of width W on the two time walls, let g(j) be its ordinary real
Wilson overlap after translation by j units with Tf, and b its
mean square. Write Y(t) for the energy correlation above its plateau.
`MatchedModel.wide_iff` and `ordinary_iff` prove that the U24 claim
is equivalent to 2(2g(W)−g(0)−g(2W))−b ≥ δY(t) for some k, δ > 0
and detectors with the same nested quantifiers. Model and axis stay
fixed. No parity is imposed. The score is at most W⁴U, so any such
δ satisfies δ ≤ (1008/5) k⁴ m² where m is the energy rate.
`MatchedModel.excess_gap` excludes positive energies below
√(5δ/(1008 k⁴))/8000000 on this model. No positive lower bound on
the score is assumed in the equivalence. Establishing one on a
matched model per group would prove U24 and U18.

**U24 by summing translates.** Eleven checks through
`CheckWallArrayGap` passed 41 new reports. `MatchedModel.seed_iff`
gives an equivalent test with four readings of one observable.
Put L = 2k⌈√t⌉ and choose J = 2 or 3 once for the whole refinement.
For a detector in a width-L slab let B > 0 bound each row sum of the
ordinary correlation matrix of its first L unit translates. Write
A = g(L)−g(0)−g((J+1)L)+g(JL). It suffices and is necessary that
L A² ≥ δY(t) B for some fixed δ > 0 with the nested quantifiers.
`SideMirror.seed_build` scales a sum of translates to get an
adjacent detector. A concrete sufficient test uses L² observables
in one patch with L shifts each. It needs a uniform row bound B
and A ≥ α√(Y(t)/L³) for each observable. `MatchedModel.array_captures`
takes J ≥ 2. `MatchedModel.transverse_gap` gives a spectral interval
even for J = 1. Both uniform estimates still need proof. See
`docs/WilsonWallAmplification.md` for the distinctions.

**The energy above its plateau.** The 23 checks from
`CheckBernsteinWalk` through `CheckEnergyReadingLaw` passed 127 new
reports. For every matched refinement the function
L(t) = (2t/(45π)) ∫₀^∞ r⁴ Y(√(t²+r²)) dr is the Laplace transform
of a positive measure supported on [0,∞). Here Y is exactly the
excess used in the U24 detector tests. The proof applies finite
reflection positivity to time differences of spatial probes, then
removes a Gaussian weight together with the time step. It allows
zero energy rate. See `docs/WilsonEnergyMeasure.md`.

Eight more checks through `CheckEnergyThreshold` passed 55 reports.
For each matched M the reading determines a unique ν. Its support
has minimum m = M.energyRate. If ν vanishes below a > 0, the
Hamiltonian spectrum misses (0,a/8000000). The exact limit of
exp(mt)t^(7/2)Y(t) is 15m² ν({m}) profile(m,0), with the conventions
of `MassProfile`. It is zero at m = 0 and also if there is no atom at m.
The key identity is that P²Y/15 has the ordinary four-dimensional
mass law ν, where P integrates rY(r) from t to infinity. Two
applications of l'Hôpital give t²Y/(P²Y/15) → 15m². This argument
keeps the possibility of zero rate throughout.

Eight further checks through `CheckWallReferenceMass` passed
35 new reports. The ratio t^(7/2) Y(t)/L(t) tends to
15m² profile(m,0) even for a continuous distribution right down to m.
For Q the ordinary three-reading score of width W = 2k⌈√t⌉, the
test Q ≥ δ L(t)/t^(7/2) is equivalent to U24 on the same model and
axis. Replacing L(t) by exp(−mt) is equivalent to U24 together with
a positive atom of the energy measure at m. The latter test forces
δ ≤ 3024 k⁴ m⁴ profile(m,0) ν({m}). This is distinct from U26.

Five checks through `CheckWallArraySpectrum` passed 23 reports.
For either reference R = L or R = exp(−mt), the corresponding test
is equivalent to A² ≥ δ B R(t)/t⁴ on one row, with A, B and J as
in the four-reading criterion above. It suffices to use W² probes
with W shifts each, W = 2k⌈√t⌉, and a uniform row bound B. Each
probe must have A ≥ α√(R(t)/t⁵). At the pure exponential scale
this implies α²/B ≤ 378 J² k m⁴ profile(m,0) ν({m}).
There is no proof that the Wilson walls meet either lower bound.

**Exact energy inversion.** Seventeen checks through `CheckEnergyBounds`
passed 90 reports. Define K(t,x) as the integral over E > x of
(E²−x²)^(5/2) exp(−tE). Every matched M satisfies Y(t) = ∫ K(t,x) dν(x)
at every positive time. Its effective mass squared is the average
of x² with weights K(t,x) dν(x). The first two radial Laplacians
give the unnormalized second and fourth moments. For 0 < s ≤ t
the ratio Y(t)/Y(s) lies between the corresponding single-shell ratios
at M.effectiveMass s and at m. The proof compares a weighted Wronskian
with its limit at infinity. For any 0 ≤ a ≤ m, Y(t)/K(t,a) decreases
to ν({a}). In particular t⁶ Y(t) tends to 120 ν({0}).

Seven checks through `CheckEnergyGrowth` passed 41 new reports.
For d = dim 𝔤 the short-distance coefficient 3d/π⁴ of Y gives
t²L(t) → d/(240π⁴) at zero. Polynomial approximation with continuous
cutoffs gives ν([0,R])/R² → d/(480π⁴) at infinity. For any fixed
c > 1 the support intersects (R,cR] for all sufficiently large R.
See `docs/WilsonEnergyMeasure.md` for the normalization.

**What the rescaled energy sees.** The 25 checks through
`CheckEnergyCorrected` passed 153 reports. The positive Laplace
measure ω of Z(t) = t^(7/2)Y(t) has support [m,∞). It vanishes on
a Borel set exactly if that set has zero length above m and zero
original ν weight at positive masses. On Lebesgue-null Borel sets
it equals ν multiplied by c(x) = 15x² profile(x,0). This recovers
every atom except at zero. Each individual mass gives a rescaled
kernel with second derivative (x² + 35/(4t²)) times the kernel.
The inverse-square term adds a positive continuous distribution
above the mass. Do not read isolation from ω.

All signed derivatives of exp(at) Z(t) are strictly positive for
a ≤ m. The corrected logarithmic slope q(t) = −Z′(t)/Z(t) has
strictly negative derivative q²−b(t)²−35/(4t²) and limit m.
Here b is the Wilson effective mass. At positive s < t,
m < q(t) < (log Z(s)−log Z(t))/(t−s) < q(s). The middle quotient
decreases strictly in each endpoint and tends to m for any
positive spacing as s tends to infinity. These are upper bounds.

**Physical trace state for U26.** Ten checks through
`CheckTraceJoint` passed 65 new reports. In each selected Hilbert
space, shrink a unit-integral test at the origin after applying
exp(−H/2) to the centered trace insertion. The vectors converge
in norm to v. Its physical joint law Q is the diagonal of the
energy and momentum projections on v. For every s ≥ 0 and spatial x,
the integral of exp(−sE) cos(p·x) against Q is the selected trace
at √((1+s)²+‖x‖²). See `Trace.physical_vector` and
`docs/WilsonTraceThreshold.md`.

The next 16 checks through `CheckTraceParticle` passed 107 new
reports. For the same nonzero v, push Q to (m,E) with m the square
root of Minkowski square. The result is exactly
1_{E>m} √(E²−m²) exp(−E) dρ(m) dE where ρ = Trace.mass M.
Apply the Euclidean Laplacian repeatedly on both sides, recover
each mass-weighted energy measure, and solve the compact moment
problem on every bounded energy window. For any Borel B, the
projection of v onto invariant masses in B is zero iff ρ(B)=0.
`Trace.particle_criterion` uses this physical vector at the
threshold and in the interval immediately above it.

**No massless trace particle.** The 25 checks through
`CheckTraceSuppression` passed 207 new reports. For every matched
refinement, `Trace.no_massless` proves ρ({0}) = 0, and
`Trace.inverse_fourth` proves integrability of m⁻⁴ against ρ on
(0,1]. The input is the same selected stress as in the trace.
Rotation and the public Ward divergence give a mixed differential
identity. Apply it to the positive spectral laws for the trace,
T₄₄ and their sum with coefficient L². On 2 < E ≤ 3 the resulting
measure inequality bounds ρ(S) by exp(6) L⁴ times the fixed finite
T₄₄ distribution on the same mass set S ⊆ [0,L], 0 < L ≤ 1.
This excludes a massless trace particle even without a gap.
See the proof in `docs/WilsonTraceThreshold.md`.

The next four checks through `CheckTraceInfrared` passed 18 new
reports. In the same model t⁴ L(t) and t⁶ F(t) tend to zero at
infinity. The third time moment of the normalized line reading L
and the fifth of the local trace F are finite above every positive
time. By `Trace.endpoint_iff`, a visible isolated atom at the infimum
Δ of the positive energies suffices for U26 even without separately
proving Δ positive. The atom would force positivity.

The five checks through `CheckTraceTwoTimes` passed 26 new reports.
In `Trace.two_times_criterion` neither a candidate mass nor a
reference pole weight is supplied. Let J act as exp(−E/2) at
positive energy and zero at E = 0. U26 is equivalent to finding
one SU(3) model, η > 0 and arbitrarily late n such that
(1−exp(−η(n+1))) L(n+1) ‖Jv‖² ≤ L(n+2) ‖v‖² on the entire
linear span of compact field words acting on the vacuum. Here L
is the normalized line reading. See `docs/WilsonTraceThreshold.md`.
The required uniform comparison remains open.

**From the Wilson energy rate to the selected theory.** The nine
checks through `CheckGapStressEnergy` passed 53 new reports.
`Charge.density_exclusion` shows that every state made by applying
the energy density T₄₄ to the vacuum with any Schwartz test has zero
energy measure in (0,m), where m is the decay rate of the unselected
Wilson energy excess. This holds for each matched refinement.
The proof uses full support of the phase measure, convexity of
scaled successive differences, and positivity after smearing. It
does not assume that the one field generates all physical states.

The four checks through `CheckChargeEstimate` passed 24 new reports.
A weighted average over times in [−R,R] costs at most 2π in norm
on the high-energy subspace, while a constant matrix element gets
an exponentially growing weight. See `docs/WilsonChargeBound.md`.

The next eleven checks through `CheckGapOrbit` and `CheckGapDistance`
passed 83 new reports. Three more through `CheckChargeStrip` passed
26. Five checks through `CheckGapDirectional` passed 38. For each
compact field word, fixed time shift and compact interval of boost
parameters, real autocorrelation increments at spacelike radius r
are bounded by exp(−b r) eventually for every 0 < b < m/2.
The stress charge acts on the actual common field domain. The
spatial cutoff is a sum of (2n)³ translates, so the cost of taking
a larger region does not remove the exponential rate.

The final four checks through `CheckGapWall` passed 26 new reports.
`Charge.transfer` converts the energy-density exclusion on (0,m)
to a gap on (0,m/2) in the entire physical spectrum. It uses the
two edges of a complex boost strip and a positive midpoint integral.
`Charge.energy_threshold` gives m ≤ 2Δ where Δ is the infimum of
positive energies of this refinement. This replaces the denominator
8,000,000 by 2. In particular, U24 with width bound D and fraction
ε would exclude the interval (0,5P(ε)/(54D)) with
P(ε) = 2(1−√(1−ε²)). Neither the existence of the detector nor
strict positivity of m has been proved.

Two more checks through `CheckGapHeavy` passed 12 new reports.
`Charge.sample_iff` gives an exact countable test of energy-density
exclusion by shrinking real smears in the selected sector.
`Charge.heavy_interval` transfers U29's common exponent δ to the
same sector's physical interval (0,δ/2). The explicit link needed
here is convergence of successive differences on arbitrarily narrow
selected T₄₄ smears at arbitrarily late integer times for each smear.
There is no requirement of uniformity in the smearing radius.
`Charge.delay_interval` also improves the earlier phase-average
result of `CheckMassTransfer` to (0,δ/2). Both are conditional.
There is no construction of a massive adjoint theory here.

**Stronger spectral restrictions on U26.** Six checks through
`CheckTraceWardSpectrum` passed 38 new reports. The joint distribution
B of the smoothed energy-density state dominates
(E²−x²)^(5/2) exp(−E) dρ(x) dE /(9 x⁴) on 0 < x < E, where ρ is
the trace mass measure. A positive trace atom at x requires stress
weight at x in every energy interval reaching above x. In particular
ρ has no mass below the phase-averaged energy rate m. Any model with
Δ < m cannot witness U26. See `docs/WilsonTraceThreshold.md`.

**An exact U18 test on the selected phase.** Three checks through
`CheckGapThree` passed 32 new reports. Let dₙ be the real T₄₄
correlation at n+1 minus its value at n+2 in the selected phase.
Every dₙ is strictly positive. The ratios log(dₙ/dₙ₊₁) decrease
to s = `Charge.selectedRate`, with max(m,Δ) ≤ s ≤ 2Δ. Thus U18
is equivalent to finding one matched refinement per group and
a positive integer k such that k dₙ₊₁ ≤ (k−1)dₙ for arbitrarily
large n. This is `Charge.countable_gap`. No finite sweep suffices.

Three checks through `CheckTraceWardEdge` passed 18 new reports.
`Charge.mixture_limit` recovers m by the same ratios in the phase
average. `Charge.phase_test` identifies the rates valid in all phases.
Every trace mass is at least s. A particle at Δ requires s = Δ,
and if the phase space is a singleton it requires m = s = Δ.

Five checks through `CheckGapParticle` passed 31 new reports. If
p is the probability of the selected phase and m > 0 then
p ρ({m}) ≤ 9 m⁴ ν({m}), for the trace and Wilson energy mass
measures respectively. If there is just one phase and it has a
visible lightest scalar, ν has an atom at m = Δ. The wall tests
with a pure exponential are then equivalent to U24 for that
model and axis. The probability p can vanish in a mixture.

**U24 and every vacuum phase.** Five checks through `CheckSectorTransfer`
passed 30 new reports. `Sector.uniform_iff` identifies m > 0 with
one common positive Hamiltonian gap for every phase of the given
matched model, including phases of zero singleton probability. The
interval (0,m/2) is empty in every phase. For every a > m some phase
has an energy in (0,a). Re-selecting a phase preserves reconstruction
and the phase family. The proof does not require or assert that the
new selection preserves the full perturbative matching. Neither a
positive common bound nor a counterexample has been found.

Three further checks through `CheckSectorRates` passed 18 new
reports. The short-distance energy divergence holds in every phase.
Thus the phase rates sᵢ are all finite, nonnegative and upper
semicontinuous. The unselected rate m is their infimum. Each phase
has an energy in (0,a) whenever a > sᵢ. Compactness alone does
not give a minimum for an upper semicontinuous function.

**Finite-rank paper results.** The earlier eight benchmarks and
`DropletDichotomy` replayed successfully with all 18 axiom reports.
Eight additional checks through `CheckDropletFourNoise` and
`CheckDropletStrictOrder` passed 43 reports. The four transitions
(6,2), (2,2), (6,3), (3,3) rule out a common moment law at every
N ≥ 7 even allowing 7/10000 relative error on each power and one
arbitrary positive gain per order. For N ≥ 8 the bound is 1/1000.
The general moment inequality in `DropletMomentCubic` works at any
starting exponent and step. The older seven-reading result still
holds. This concerns a reduced model, with no effect on the status
of U23. The user asked to generalize this argument for publication
and mentioned an arXiv endorsement in quant-ph.

**Exact sample count.** Five checks through `CheckDropletMinimal`
passed 16 new reports. In `Theory.Droplet.MomentFit`, `interpolate`
fits any three strictly increasing positive values at any three
distinct increasing nonnegative starting exponents and a single
positive integral gap. It constructs two positive atoms and a gain.
`minimum` classifies whether a test of at most n readings can fail
for every N ≥ 2. No test fails at N ≤ 6. The minimum is four at
N = 7 through 25, two at N ≥ 26. See `docs/HolographyBenchmarks.md`.

**General result.** In `Theory.SymmetricMoments` seven checks through
`CheckSymmetricMomentsRegion` passed 44 reports. For any law of the real
variable X put A = √(E exp(aX) E exp(−aX)) and B the corresponding
quantity at b, with 0 < a < b. The exact range is A = B = 1 or A > 1
and B ≥ cosh((b/a) arcosh A). Every pair comes from at most two
atoms. `SymmetricMomentsReadings.classification` (namespace
`Theory.SymmetricMoments`) applies this to four powers with a free
gain at each of the two orders. For 0 < a < b < m, divide the two
powers of order b−a to get x and of order b to get y. Test
A = √(x/y), B = 1/√y. This is necessary and sufficient.

**Error bars and optics.** The two radial checks passed 15 reports.
Three checks through `CheckPhotonStatisticsCriterion` passed 23.
For counts pⱼ from a mixture of Poisson laws, the effective moments
are j! pⱼ. Undoing the exponential weight and normalizing a two-atom
law proves the converse for these four readings. Five further checks
through `CheckPhotonStatisticsIntervals` passed 26 reports. From four
independent positive closed intervals form the two quotient intervals
[L,U] and [l,u]. They fit exactly if both contain 1 or if L < 1,
l < 1, l < U, and L ≤ C(min(u,1)), where C(y) =
y cosh²((a/b) arcosh(1/√y)). This is a test of the supplied readings.
It cannot establish classicality of a state from partial data.

**Rényi range.** Five checks through `CheckRenyiRealization` passed
52 reports. For a normalized pair of positive laws at fixed affinity
f, set s = |2α−1| and v to the geometric mean of the two directed
power sums. For 0 < f < 1, s > 0, s ≠ 1, let H = f cosh(s arcosh(1/f)).
The range is f < v ≤ H for s < 1 and H ≤ v for s > 1. Every value
has a strictly positive binary realization. `Theory.RenyiRange`
uses weighted pairs to allow transition probabilities of eigenbases.
The symmetric divergence is log(v)/(α−1), with natural logs.

Three more checks through `CheckRenyiQuantum` passed 20 reports.
The spectral reduction uses actual finite complex density matrices
and continuous functional calculus. `compress_quantum` matches both
numbers with a commuting pair of faithful qubits at the chosen order.
`CheckRenyiSymmetrization` checks the distinction between averaging
before and after taking the log.

**Dimension witnesses.** Eight checks through `CheckOverlapRobust`
passed 48 reports. With f the affinity, u = Tr(ρ^(3/4) σ^(1/4))
and v the reverse overlap, every qubit pair, including singular
and noncommuting pairs, satisfies f ≤ u² + (6/5)v. In
`Theory.OverlapDimension`, commuting qutrit states with weights
(r,1−r,0) and (r^5,0,1−r^5) give (f,u,v) = (r³,r²,r⁴).
`relative` excludes qubits for any prescribed relative error δ < 1
by choosing r=(1−δ)/7. The overlaps shrink as δ increases.
`half_error` gives the more useful choice r=1/9 at 50 percent.
A different bound `floor` excludes the triple (1/4,1/3,3/16)
at 1.5 percent. This is a mathematical test assuming those overlaps
are supplied with known errors. No measurements or experiments ran.

Five checks through `CheckOverlapRange` passed 21 reports.
At orders 1/4, 1/2 and 3/4 the unrestricted range is exactly
0 ≤ f ≤ 1, u,v ≥ 0, u² ≤ f, uv ≥ f², (v−uf)² ≤ (f−u²)(1−f²).
Theorems `qutrit_iff` and `compress_three` realize every allowed
triple by a pair of commuting qutrits. Three further checks through
`CheckOverlapMinimal` passed 13 reports. Any two readings can be
matched by commuting qubits, with the pair depending on the omission.
All these results apply to finite matrices including singular states.
The paper proof in `output/pdf/overlap-dimension.tex` treats independent
directed orders above one half and gives the full qubit test.
Those extensions are separate from the Lean results above.

**Arbitrarily many overlaps.** For a pair of states use the numbers
F(s) = Tr ρ^(1−s) σ^s. Four checks through `CheckOverlapBandTest`
passed 17 reports. If σ in dimension at most d has no eigenvalue in
(t,H), then for 0 < a < b < c < 1 and θ = (1−b)/(1−a) one has
F(b) ≤ θ X^(a−b) F(a) + (1−θ) X^(1−b) d t + H^(b−c) F(c) for
every X > 0. Strict violations force distinct eigenvalues in
disjoint intervals. This also works below zero with the stated
support convention. Eight checks through `CheckOverlapSharp` passed
51 reports. Theorem `Theory.OverlapDimension.Bands.Orders.sharp`:
any 2n+1 distinct orders inside (0,1), n ≥ 1, can require n+2 levels,
even allowing independent relative errors δ < 1. The witnesses are
positive definite commuting matrices in n+2 levels. Alternatives can
be singular and noncommuting. The examples use increasingly small
readings. The matching upper bound of 1+ceil(k/2) for k readings via
generalized Gaussian quadrature is in the manuscript. The paper
also covers k orders all above one and contains the exact three-order
classification with affinity and two directed orders above one half.

The user explicitly requested `brett@conductor`, process name `jepa`
and low CPU priority. Use private links named `jepa` to the compiler,
make, flock and shell so the Linux process name as well as argv[0]
is set. The live worker was checked for nice 19, SCHED_IDLE, idle I/O,
one Lean thread and one OpenMP thread.

The current build keeps warnings as errors. The existing unchanged
`EvaporationDynamics` dependency of `UnsolvedTargets` requires
`-Dlinter.dupNamespace=false` for that module alone. Its nested
`Theory` name already caused the problem described under 7u. The untouched
`Wilson*.lean` dependencies have further old style warnings. The build
turns off individual failing linters only on those preexisting sources.
New proofs keep all the default linters.

**Previous checkpoint.** The user stopped the previous session for a restart. The research request is to work
toward **U23 through U32**, including the U18 Yang–Mills gap. **All ten
current targets and U18 are still open.** The eight solved benchmarks now
live in `lean/math/HolographyBenchmarks.lean` without U numbers. The user
reused U24–U32 for harder problems. Read `todo.txt` together with the
predicates in `lean/math/UnsolvedTargets.lean` and the progress under
“Active targets” below. Several predicates take physical data as parameters.
A proof for a chosen example does not settle the physical question.
For U32 the regularity in `Evolution.smooth` was corrected to
`ContDiff ℝ (⊤ : ℕ∞) f` so it means C∞. The untyped top required analyticity.

**Last completed work.** `lean/checks/CheckSparseVolume.lean` proves
`WilsonPublicCheck.Sparse.countable_criterion`. U25 is equivalent to
existence of matched runs for the stated groups and convergence of a countable
set of explicit period sequences per run. At time j ± 1/(4k+4) use raw basis
labels, a fixed countable dense spatial set and ordered gaps ≥ 1/3. If a run
fails, `sparse_failure` gives one such sequence with two different limits.
`phase_criterion` gives the equivalent comparison of phase spaces. These are
phase averages. The match need not take one distinguished vacuum to the other.
The actual sparse convergence or an admissible counterexample is still missing.

**Next proof options from the previous session.**

1. For U25, attack the missing estimates on `Sparse.sequence` using the
   pinned family, starting with `MatchedRun.admissible`, `Family.Makes`
   and the fixed-period limits. Keep the same raw coordinates for every
   period. A period-dependent change of labels needs a proof of admissibility.
2. A concrete extension toward U18 is to turn `Sparse.Aligned.wightman` into
   a unitary equivalence for corresponding phases. Pull field words back to
   tokens using `WilsonData.AdjointOn`, `Reconstructed.covers` and
   `PhaseSource.commonAdjoint`. Use `adjointWord_eq` in `CheckPhases` for
   the Gram entries, W1 cyclicity for totality and `CyclicIsometry.extension`
   for the Hilbert spaces. Prove domain preservation on spans. Intertwine
   translations via `translation_word` and the common spacetime pullback.
   W0, `Measure.ext_of_charFun` and polarization should then transport the
   energy–momentum projections. This would transfer an existing gap across
   matched phases. It would still need a positive lower bound in one phase.
3. For U23 start with `CheckQuadraticDistributed`, `CheckGalerkinCriterion`
   and `CheckQuadraticCylinder`. The free cylinder now handles continuous
   distributions of time-dependent packet pairs, unitary evolution,
   essentially self-adjoint frozen fields and rank recovery from pulses.
   One next step is to recover the pulse measurements from localized
   continuous sources with a fixed non-atomic spatial measure, with bounds
   uniform as their supports shrink. The interacting theories remain open.

**Verification and cleanup.** The 279 math files and 116 check files in
the session staging area matched their workspace copies. All staged math
imports were present in `lean/math/All.lean`. The final comparison matched
1,196 source files with conductor. Its logs contained 2,267 axiom reports
including the axiom-free declarations. All used only the permitted set.
This was a check of the relevant import closures, not a rebuild of the whole
repository. The private conductor build directory was removed after checking
its lock and running processes. Start with a fresh directory. No commit or
publication was made by this session. Preserve the shared working tree.

## The goal, honestly

U23 in `docs/U23Roadmap.md` is full AdS/CFT. Proving it as stated needs rigorous constructions of four-dimensional
𝒩=4 super-Yang–Mills and of type IIB string theory on AdS₅×S⁵. The pure Wilson theory in the sibling
`../yang-mills-existence` checkout is a different theory. The construction there supplies no
mass gap or interacting superconformal matter. The user's standing instructions are "keep going until AdS/CFT is proved,
U23" and "persist". So keep climbing the roadmap's ladder of provable rungs. Work continuously and stop only at
genuine decision points. Say plainly what each rung proves and what it does not.

## Rules from the user (keep them)

- Pure mathematics first. Make testable predictions, but don't run experiments.
- Use plain language in docs and exact hypotheses in theorems.
- Keep a reduced model separate from the physical theory, and say which is which.
- Lean proofs may use only `propext`, `Classical.choice` and `Quot.sound`. No new axioms, no `sorry`, no
  `native_decide`. Inspect the definitions as well as `#print axioms`, because a definition can smuggle in the claim.
- Compile with `autoImplicit=false` and warnings as errors. Axiom checks go in `lean/checks/Check<Name>.lean`.
- Keep the ten axioms (`axioms.txt`) minimal. Extra inputs become named assumptions, and there should be few of them.
- No commits unless the user asks. Check the shared tree for changes by other sessions.
- Ask before creating plan files in the repo. This handoff is the one the user asked for.

## Shared working tree

Several sessions edit `~/quantum` at once.

- Never use a blanket `git add`, `git reset`, `git clean` or checkout. Preserve other sessions' edits and deletions.
- Other sessions own these areas:
  - Yang–Mills: `lean/math/yang-mills/` and the `Wilson*.lean` files. Import them, never edit them.
  - The Event files and relational clocks (stage 9). On 2026-12-20 the user asked to merge efforts.
    Use these results by import, adding new modules for joint proofs. The combined research table is
    `docs/HolographyAndClocks.md`. Keep the physical meanings of the two models separate.
  - Stage 8, quantum matter and gravity. Don't work on stage 8.
- `lean/math/All.lean` and `refactor-plan.md` are shared. Make small insertions only.
- Another session edits `lean/results.tsv` and `map/data-*.js`. Their codes are sequential, so coordinate before
  adding to them.

## Compiling Lean on conductor

Compile on `brett@conductor`, not locally, because it is faster. The rules there:

- Name processes `jepa`.
- The user has training on conductor. Run each build with `nice -n 19 ionice -c 3` (on 2026-12-22
  the user asked for plain `nice` in place of the idle scheduling class),
  `LEAN_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, Lean `-j1`, make `-j1` and a serial flock in the private
  directory. These settings supersede the historical parallel settings below.
- On 2026-12-21 the user agreed to up to three compiles at once when a round is slow (three slot
  locks instead of one flock). Each compile keeps `nice -n 19` and one thread.
- On 2026-12-21 the user raised the scratch allowance for this work
  on conductor to 8 GB on `/var`. Keep the private directory below
  that limit and delete it after verification.
- Work in your own directory, made with `mktemp -d /var/tmp/brett-jepa-u23.XXXXXXXX`.
- Reuse the prebuilt dependencies read-only:
  - packages: `/home/brett/orchestra.6TceeNbfHyDT/lean/.lake/packages/*/.lake/build/lib/lean`
  - Lean 4.33.0: `/home/brett/orchestra.6TceeNbfHyDT/lean-4.33.0-linux/bin/lean`
- Leave other sessions' jobs alone. Never kill processes by name, because other sessions also use `jepa`. Stop only
  your own PIDs.
- Delete your directory when you finish.

Claude’s build scripts were in the session scratch folder
`/private/tmp/claude-501/s/134286445038/scratchpad/u23/`, which may vanish.

- `mkmake.py` writes a Makefile for the import closure of the given modules (project modules only).
  - `LEAN_PATH` is `build/` plus the package libraries above.
  - `OPTS` is `-DautoImplicit=false -DwarningAsError=true`.
  - Each module is built with `lean -o build/math/X.olean src/math/X.lean`, run under `exec -a jepa`, and logs to
    `logs/math.X.log`.
- `init.sh` copies the closure's sources and the Makefile into a fresh remote directory. The last one,
  `/var/tmp/brett-jepa-u23.XfpjbgkV`, was deleted at the end of the session on 2026-12-20, and no processes were
  left running. The next session must make a new directory and copy the closure again.
- `sync.sh Mod…` pushes every file in `new/` (work in progress) and regenerates the Makefile. It then runs
  make on the targets. Use `make -k -j1` and the `nice` settings above. Read `$D/logs/math.Mod.log` afterwards.
  It copies with `cp -p`, so unchanged files keep their times and are not rebuilt. Before that fix every push
  rebuilt the whole `new/` chain, about 7.5 minutes; now a small change takes under a minute. Files outside `new/`
  (for example `ThermalEta.lean`) must be copied to `$D/src/math/` by hand.
- Before installing a module into `lean/math`, md5-compare its closure sources between local and remote.
- At the end, remove only the private directory created in your own session. Check that no process
  still uses it. Never reuse a directory name from this handoff.
- For rows 7p–7s Codex generated the Makefile with `mkmake.py` from the repository sources, using targets
  `checks.CheckEuclideanWordConnected`, `checks.CheckEuclideanWordSublattices`, `checks.CheckEuclideanWordCovers`,
  `checks.CheckEuclideanWordGenus` and `checks.CheckEuclideanWordGenusFirst`. Stage both src/math and src/checks.
  The 190-module build used about 78 MB. The first build included an extended sequential dependency chain.
  After that only the changed files and their dependents needed rebuilding. The private conductor directory
  for rows 7p–7s was removed on 2026-12-20 after verification. No jobs are using it.

## Done

The row numbers are section 7 of `docs/U23Roadmap.md`. All of these proofs use only the three standard axioms.

- **7c: smooth sources survive the limit.** Pointwise convergence of the separated tables implies convergence of
  every smooth source response.
  - Files: `lean/math/SmoothedLimit*.lean`.
  - Main theorems: `Theory.EuclideanWord.sources_converge` and `sources_tendsto`.
  - Check file: `lean/checks/CheckSmoothedLimit.lean`.
- **7d: two theories agree.** If the tables of two families agree asymptotically, their smooth predictions agree.
  - File: `SmoothedLimitAgree.lean`, with `sources_agree` and `agree_iff_sources`.
- **7e: lattice gauge theory supplies tables.** Wilson's lattice gauge theory gives an admissible, regular table at
  every spacing, and that table equals the transfer-matrix correlator.
  - Files: `EuclideanWordKernel.lean` and `EuclideanWordLattice.lean`.
  - Main theorems: `wilson`, `wilson_table`, `lattice_converge` and `lattice_agree`.
  - Check file: `lean/checks/CheckEuclideanWordLattice.lean`.
- **7f: the continuum limit of 2D lattice gauge theory.** This covers U(1) and SU(2) on a spatial circle, in the
  electric-flux basis.
  - Every separated table converges as the spacing goes to zero, to the continuum theory. Its energies are τm²/2
    for U(1) and τ·j(j+2)/2 for SU(2), where τ = lim n/β = g²·(area of one transfer step).
  - Smooth predictions converge too, through 7c.
  - Files:
    - `lean/math/EuclideanWordBessel.lean`: Bessel ratios `r β m = I_m/I_0` and `s β j = I_{j+1}/I_1`, their
      positivity, the recurrence, `D_tendsto` (β(1 − r_m) → m²/2), `u1_limit` and `su2_limit`.
    - `lean/math/EuclideanWordFlux.lean`: ℓ² flux space, `diag`, `shift`/`back`, `probe`, `tables_tendsto`,
      `model_tendsto`, `u1_tendsto`, `u1_smooth`, `su2_tendsto`, `su2_smooth`.
    - `lean/math/EuclideanWordFluxArea.lean`: the area law. `u1Limit_pair` gives the two-probe table
      1/4 + e^{−τ}cos(x−y)/8, and `su2Limit_pair` gives 1/4 + e^{−3τ}cos x cos y/16.
  - Check file: `lean/checks/CheckEuclideanWordFlux.lean`, with 22 theorems on the three standard axioms.
  - Caveat: for SU(2) the flux form of the lattice transfer matrix is used as stated. For U(1) it is derived in 7g.
- **7g: Wilson's U(1) theory is the flux model.** This uses one spatial link and one vertex, with the link written
  as an angle on `AddCircle (2π)` and Haar measure `haarAddCircle`.
  - File: `lean/math/EuclideanWordAbelian.lean`, namespace `Theory.EuclideanWord.Abelian`. The name
    `EuclideanWordDuality` was already taken by Codex's 7a module, so don't reuse it.
  - The kernel is Wilson's own `Colour.kernel` for a U(1) `Colour Circle Unit` (`u1Colour`). `transfer_eq` shows
    it equals row 7e's `Colour.transfer`: the temporal link cancels when there is one vertex. Reflection
    positivity comes from Wilson's `Colour.reflection`.
  - `T_fourier`: the normalized transfer step multiplies `e^{imθ}` by `r β |m|`. `A_fourier`: the probes shift
    the mode by ±1.
  - `fourierU := fourierBasis.repr.symm`. `dictionary` is a `CyclicDictionary.Dictionary`, giving vacua, letters
    and a unitary.
  - `tables_agree`: `(wilson β hb).table = (u1 β hb 1).table`.
  - `spread n w` writes n transfer steps per letter as single steps. `table_spread` is a general Sample lemma.
    `wilson_spread`, `wilson_tendsto` and `wilson_area` then give Wilson's own continuum limit and area law.
  - Check file: `lean/checks/CheckEuclideanWordAbelian.lean`, with 20 theorems on the three standard axioms.
- **7h: the same on a spatial circle of L links, with no gauge fixing.** File: `lean/math/EuclideanWordLinks.lean`,
  namespace `Theory.EuclideanWord.Links`.
  - It uses row 7e's own `Kernel.wilson` with G = `Circle`, E = V = `Fin L`, s = `id` and t = `finRotate L`.
    The Haar measure is `links L = Measure.pi (fun _ => haarC)`, where `haarC` is the pushforward of
    `haarAddCircle`. Its left invariance is proved as an instance.
  - `Circle` has no Mathlib `MeasurableSpace`. The file declares `scoped instance`s (borel). Use
    `open Theory.EuclideanWord.Links` to get the same instances elsewhere, as the check file does.
  - Key steps:
    - `hol_gauge`: the holonomy ∏ y_e is gauge invariant.
    - `kernel_prod`: the kernel factors.
    - `site`: the one-link Bessel average.
    - `transfer_mode`: Fubini plus left invariance remove the temporal links, for any probability law ν.
    - `ground_eq` (general): two positive ground states agree up to a positive factor. So `ground_const` holds:
      7e's `Classical.choice` ground state is constant.
    - `mode_orthonormal` and `holU`: an isometry built with `Orthonormal.orthogonalFamily.linearIsometry`.
    - `iso_responses` (general): an isometric intertwiner preserves responses.
    - `tables_agree`: `(lattice L ν hb).table = (u1 β hb L).table` for 0 < L.
    - `lattice_spread`, `lattice_tendsto` (L n/β → τ) and `lattice_area`.
  - Check file: `lean/checks/CheckEuclideanWordLinks.lean`, with 20 theorems on the three standard axioms. It also
    checks the physical-scaling example L = n = k+1, β = (k+1)², and that L = 0 makes every mode constant.
  - Not proved: that the image of `holU` is all gauge-invariant functions. It isn't needed.
- **7i: winding paths give the continuum U(1) theory.** File: `lean/math/EuclideanWordWinding.lean`, namespace
  `Theory.EuclideanWord.Winding`. It imports Links and opens Kernel, Flux and CyclicDictionary, but not Abelian
  (to avoid name clashes); Abelian names are written qualified.
  - `windSum τ θ = Σ_n exp(−(θ−2πn)²/(2τ))`, lifted to `windCircle τ` on `AddCircle (2π)`. Positivity and the lower
    bound `windSum_lower` come from the positive terms alone.
  - `fluxSum_coe` (Poisson, from `Complex.tsum_exp_neg_quadratic`): `fluxSum τ θ = √(2π/τ) · windSum τ θ`.
    From it: `windSum_le` (largest at 0), `windCircle_cont`, `windCircle_coeff` (Fourier coefficients) and
    `flux_instanton` (torus duality Σ e^{−τm²/2} = √(2π/τ) Σ e^{−2π²n²/τ}).
  - `windStep`, `kfun_fourier` (eigenvalues e^{−τm²/2}), `windRP` (reflection positivity through the diagonal
    form), `windingTheory τ hτ : Data ℝ` with 7g's `wprobe` probes.
  - `dictionary` and `tables_agree : (windingTheory τ hτ).table = (u1Limit τ hτ.le).table`.
  - `windingTheory_pair` (area law), `wilson_winding` (one link, n/β → τ) and `lattice_winding` (L links, Ln/β → τ)
    send Wilson's own tables to the winding theory.
  - Check file: `lean/checks/CheckEuclideanWordWinding.lean`, 20 theorems on the three standard axioms. The 176-file
    import closure was compared on conductor by md5: all match.
  - Honest limit: this is the U(1) case. Gross–Taylor strings for U(N) at large N are not proved.
- **7j: SU(2) from Wilson's integral (done 2026-12-20).** Two files, both installed and imported in `All.lean`
  after `EuclideanWordWinding`.
  - `lean/math/EuclideanWordSU2Haar.lean`, namespace `Theory.EuclideanWord.SU2Haar`: the invariant measure and the
    one-link integrals, about 880 lines.
    - `abbrev SU2 := ↥(sphere (0:ℍ) 1)`, with scoped `MeasurableSpace ℍ := borel ℍ` and `BorelSpace` instances.
      Open the namespace (or `open scoped`) to get them.
    - `haarS := ENNReal.ofReal (2/π²) • (volume.restrict (ball 0 1)).map nrm`: a probability measure.
      `haarS_map L` shows every `L : ℍ ≃ₗᵢ[ℝ] ℍ` preserves it, which gives the instances `IsMulLeftInvariant`
      and `IsMulRightInvariant`.
    - `disk`: `∫ G (zc x) ∂haarS = (1/π) ∫_{ball 0 1} G` (Archimedes one dimension up). `disk_slices`,
      `cos_subst` and `odd_part` are the one-dimensional reductions.
    - `cheb j t = (Chebyshev.U ℝ j).eval t`, `wt β x = exp(β(Re x − 1))` and `lam β j = c β (j+1)/(πβ)`.
    - `weight_char hβ j X : ∫ wt β (X x⁻¹) · cheb j (Re x) ∂haarS = lam β j · cheb j (Re X)`, through
      `torus_char` (X = cos θ + i sin θ) and a reflection fixing 1.
    - `char_orth j k`: orthonormality. `lam_ratio hβ j : lam β j / lam β 0 = Bessel.s β j` links to row 7f.
  - `lean/math/EuclideanWordSU2Links.lean`, namespace `Theory.EuclideanWord.SU2Links`: Wilson's theory on L links,
    following the template of 7h's `EuclideanWordLinks.lean`.
    - `hol y = (List.ofFn y).prod`. `tele` is the telescoping product. `hol_gauge` shows a gauge transformation
      conjugates `hol`, and `hol_re_gauge` that it fixes `Re hol`.
    - `repM q = !![zc q, zd q; −conj zd q, conj zc q]`, with `rep`, `su2Colour : Colour SU2 (Fin 2)` and
      `trace_eq : su2Colour.trace x = Re x`.
    - `links L = Measure.pi fun _ => haarS`. The instances `links_left` and `links_right` are declared by hand,
      because automatic search for `Measure.pi.isMulLeftInvariant` fails for SU2: the `SigmaFinite` search wanders
      into `AddGroup SU2`.
    - `one_link`, then `chain` (induction over links), `hol_integral`, `gauge_integral`, `free_mode` and
      `transfer_mode` (any law ν of the temporal links).
    - `wloop L x = (1 + cos x · Re hol)/2`. `wloop_mode_zero` and `wloop_mode_succ` encode the Chebyshev
      recursion.
    - `rground`, `ground_const` (via `Links.ground_eq`), `mode_orthonormal` (0 < L), and the isometry
      `chiU : L2 ℕ →ₗᵢ Lp`.
    - `T_mode`, `A_mode_zero`, `A_mode_succ`, `U_vac`, `U_T`, `U_A` and `letters_map`.
    - **`tables_agree hL w : (lattice L ν hβ).table w = (Flux.su2 β hβ L).table w`** for every left-invariant
      probability ν.
    - `lattice_spread`, `lattice_tendsto` (Ln/β → τ, limit `su2Limit τ hτ`) and `lattice_area`
      (`1/4 + e^{−3τ} cos x cos y/16`).
  - Check file: `lean/checks/CheckEuclideanWordSU2.lean`, with 35 theorems on the three standard axioms (`tele`
    uses only `propext` and `Quot.sound`).
    - It computes `∫ (Re x)² ∂haarS = 1/4` and the trivial-character integral, restates the dictionary for L = 3
      and for L = 4 with n = 3, and checks the physical scaling L = n = k+1, β = (k+1)² (τ = 1).
    - The 176-file closure matches between the repo and conductor by md5.
  - Lean lessons from 7j:
    - Write `(x : ℍ).re` with care. `rw` with `integral_ofReal` fails, because its RCLike coercion doesn't match
      `Complex.ofReal`. Use `integral_complex_ofReal` instead, ideally as a term inside a `calc`.
    - The anonymous constructor `⟨a,b,c,d⟩ : ℍ` has the wrong type, so use the `qmk` helper.
    - `simp` on `C(Fin L → SU2, ℂ)` goals can time out on instance search, so rewrite by hand.
  - Honest limit: this is SU(2) only. SU(N) for N ≥ 3 has conjugacy classes with several angles.
- **7k: SU(2) as a free fermion (done 2026-12-20).** One file, installed and imported in `All.lean` after
  `math.EuclideanWordSU2Links`.
  - `lean/physics/EuclideanWordSU2Fermion.lean`, namespace `Theory.EuclideanWord.Fermion`, imports
    `math.EuclideanWordWinding` and `math.EuclideanWordSU2Links`. Everything lives on row 7i's space
    `Lp ℂ 2 (windStep τ hτ).μ` and is parametrized by `hτ : 0 < τ` (τ implicit) so the types match 7i's.
    - `haar_regular` (local instance: `(μ𝕋).Regular`, via `show (addHaarMeasure ⊤).Regular`), which makes
      `Measure.measurePreserving_neg` and `integral_neg_eq_self` available. `neg_preserving`, `fourier_comp_neg`.
    - `mirror hτ := (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg neg_preserving).toContinuousLinearMap`, with
      `mirror_vec`, `mirror_fourier`, `mirror_mirror` and `mirror_symm`. `ext_fourier`: operators agreeing on all
      `ℓ (fourier m)` are equal (from `Abelian.ext_single` through `windU`).
    - `oddPart hτ = (1/2)(1 − mirror)`, with `oddPart_fourier`, `oddPart_symm`, `oddPart_adjoint` and
      `oddPart_norm`. `oddFactor τ m = if m = 0 then 0 else e^{τ/2}·fluxWeight τ m` (≤ 1). `oddStep` is
      `windU ∘ diag oddFactor ∘ windU.symm`, and `step_odd : e^{τ/2}•(T_wind ∘ oddPart) = oddStep ∘ oddPart`.
    - `fermionStep hτ := e^{τ/2} • (oddPart ∘ T_wind ∘ oddPart)`. It is positive by
      `IsPositive.conj_adjoint` and `oddPart_adjoint`. `fermionStep_norm` follows from `fermionStep_eq`
      (= oddPart ∘ oddStep ∘ oddPart).
    - `cF = −i/√2`, `sineFun a = cF•(fourier a − fourier (−a))`, `sineFun_coe : sineFun a t = √2 sin(a t)`, and
      `sineFun_weyl : sineFun (j+1) t = √2 sin t · cheb j (cos t)` (Weyl's formula, using 7j's `cheb_cos`).
    - `sine hτ a = ℓ (sineFun a)`, `sF hτ j = sine hτ (j+1)`, `sF_orthonormal`, and `fermionStep_sF :
      e^{−τ j(j+2)/2}`. The isometry is `VF hτ : L2 ℕ →ₗᵢ Lp`. The probes are
      `fprobe x θ = (1 + cos x · Re(toCircle θ))/2`, with `A_sine`, `A_sF_zero` and `A_sF_succ`.
    - `fermion τ hτ : Sample ℝ (Lp ℂ 2 (windStep τ hτ).μ)`, with `V_vac`, `V_T`, `V_A` and `V_letters`.
      **`fermion_tables hτ w : (fermion τ hτ).table w = (su2Limit τ hτ.le).table w`**. `fermion_pair` is the area
      law, and **`lattice_fermion`** says Wilson's SU(2) lattice tables converge to the fermion's tables.
    - The method of images: `oddPart_step` (oddPart commutes with T_wind), `oddPart_oddPart`,
      `fermionStep_images : fermionStep = e^{τ/2}•(T_wind ∘ oddPart)`, `fermionStep_vec` and **`kfun_odd`**
      (kernel (K(θ,θ′) − K(θ,−θ′))/2).
  - Check file: `lean/checks/CheckEuclideanWordSU2Fermion.lean`, with 33 theorems on the three standard axioms.
    - It checks `sineFun 1 (π/2) = √2`, the zeros of the vacuum at 0 and π, Weyl's formula for spin one, the energy
      3τ/2 of `sF 1`, the dictionary at τ = 1, the area law at τ = 2, and the physical scaling to the fermion.
    - The 178-file closure matches between the repo and conductor by md5.
  - Lean lessons from 7k:
    - `ContinuousLinearMap.smul_apply` is deprecated; use `_root_.smul_apply`.
    - `simp` can leave `(starRingEnd ℂ) 2 = 2`. Prove `conj (1/2 : ℂ) = 1/2` from `Complex.conj_ofReal` with
      `push_cast at h`.
    - A section variable used only in a proof needs `include hτ in`.
    - `rw [lemma (by tac)]` runs `tac` before the implicit arguments are known, so give them explicitly, e.g.
      `inner_sine hτ (a := …) (b := …) (by omega) (by omega)` and `if_pos (show … by …)`.
    - `congr 1` can close `↑(k+2) + 1 = ↑(k+1) + 1 + 1` in ℤ by defeq. The linters reject tactics that are never
      run and `<;>` where `;` suffices.
  - Honest limit: SU(2) only, on a spatial circle, and a restatement of the known continuum theory. U(N) as N free
    fermions (Karlin–McGregor determinants of winding kernels) and the large-N droplet are open.
- **7l: U(N) on a torus at large N is free strings (done 2026-12-20).** Gross and Taylor's leading order, for all
  t > 0. One file, installed and imported in `All.lean` after `physics.EuclideanWordSU2Fermion`.
  - `lean/math/EuclideanWordStrings.lean`, namespace `Theory.EuclideanWord.Strings`, imports only
    `math.EuclideanWordWinding`.
    - Definitions: `Weight N` (antitone `Fin N → ℤ`), `casimir N w = Σ_i w_i(w_i + N − 1 − 2i)` and
      `torusZ N t = Σ' w, exp(−t/(2N)·casimir N w)`. Migdal's formula and Weyl's classification are the inputs.
    - `casimir_fermions` (4C₂ = Σ(k_i² − k_i⁽⁰⁾²) with doubled momenta) and `momenta_distinct`.
      `torusZ_one` (= Σ fluxWeight, row 7i) and `torusZ_one_instanton`.
    - `Diagram := ℕ →₀ ℕ` (δ j columns of height j+1), `size`, `Fits K δ`, `row K δ i = Σ_{j∈[i,K)} δ j`.
      `Sector := ℤ × Diagram × Diagram`. `assemble A B g i` builds the weight. `sectorOf` and `diffs` invert it
      (`assemble_sectorOf`, `sectorOf_assemble`).
    - `casimir_assemble_norm`: C₂ = N(m² + |λ| + |μ|) + rem A δ m + rem B δ′ (−m). `rem_stable`: the remainder
      does not depend on N once the diagrams fit.
    - `cheb_sum` (Chebyshev) gives `casimir_lower`: C₂ ≥ (1 + min A B)(m² + |λ| + |μ|).
    - `up N = (N−1)/2` and `down N = N/2`. `summand N t g` (classical `if`), `torusZ_eq` (reindexing via
      `Function.Injective.tsum_eq`), `majorant t g = e^{−t(m²+|λ|+|μ|)/4}`, `diagram_summable` (bound
      exp(x/(1−x)²) through a finite box and `Finset.prod_univ_sum`), `summand_le`, `summand_tendsto`,
      `torusZ_tendsto_sectors` (Tannery) and `torusZ_summable`.
    - `limit_tsum`, `size_eq`, `fiberEquiv n : size⁻¹'{n} ≃ Nat.Partition n` and `diagram_tsum`.
      `card_conjClasses` (cycle type, through `Equiv.Perm.partition`), `commuting_pairs` (c_n = p(n)·n!) and
      `strings_tsum`.
    - **`torusZ_tendsto`** (limit θ(t)·(Σ p(n) e^{−nt/2})²) and **`gross_taylor`** (limit θ(t)·(Σ c_n/n!·e^{−nt/2})²,
      where c_n is the number of commuting pairs in S_n).
  - Check file: `lean/checks/CheckEuclideanWordStrings.lean`, with 15 theorems on the three standard axioms.
    - It checks the Casimir of the U(3) fundamental (3), determinant (3) and adjoint (6), and the fermion energy
      of the adjoint (24). It also checks U(1) against 7i with the instanton form, `torusZ_summable` at N = 3, and
      `gross_taylor` at t = 1.
    - The closure matches between the repo and conductor by md5.
  - Lean lessons from 7l:
    - `Real.exp_lt_one` is now `Real.exp_lt_one_iff`. `Summable.sum_le_tsum s hs` takes the Finset first.
    - `Finsupp.sum_mapDomain_index` needs `(h := fun a n => n • a)` explicitly, or unification picks a wrong `h`.
    - `exact_mod_cast` does not beta-reduce an expected type like `(fun i => ↑(row i)) b ≤ …`. Use
      `Nat.cast_le.mpr`.
    - `norm_num` cannot evaluate `![a, b, c] 2`. Use `simp [def, Fin.sum_univ_succ]`.
    - Rename local defs that clash with opened namespaces: `Filter.lift` and `Finset.val` exist. Here they became
      `assemble` and `entry`.
  - Honest limit: leading order on the torus only. Branch points and the 1/N corrections, other surfaces, SU(N),
    and deriving Migdal's formula from Wilson's lattice theory for N ≥ 2 are open.
- **7m: the torus limit is two free bosons (done 2026-12-20).** One file, imported in `All.lean` after
  `math.EuclideanWordStrings`.
  - `lean/math/EuclideanWordBosons.lean`, same namespace, imports `math.EuclideanWordStrings` and `math.ThermalEta`
    (another session's file, namespace `Theory.ThermalCircle`, which imports `math.ModularSpectrum` and all of
    Mathlib).
    - `size_zero`, `size_add`, `size_single`, `diagram_erase_add`.
    - `trunc x s δ` keeps `x^size δ` only when `δ.support ⊆ s`. `trunc_hasSum`: the truncated sum is
      `∏_{k∈s}(1 − x^{k+1})⁻¹`, by Finset induction, one geometric series per inserted height, through
      `hasSum_iff_hasSum_of_ne_zero_bij` on `(n, δ') ↦ δ' + single a n`.
    - **`euler_diagrams`** (Euler's product as a `HasProd`, by Tannery along finsets) and **`diagrams_euler`**
      (Σ_δ e^{−b·size δ} = (ThermalCircle.euler b)⁻¹). Mathlib's `Nat.Partition.genFun` lives in formal power series
      and was not needed.
    - `stringZ t = θ(t)/euler(t/2)²`. **`torusZ_tendsto_bosons`**, `stringZ_dedekind` (η form, factor e^{−t/24}).
    - **`stringZ_modular`**: stringZ t = √(t/(8π))·e^{2π²/(3t) − t/24}·(Σ_n e^{−2π²n²/t})/euler(8π²/t)², from
      `Winding.flux_instanton` and `ThermalCircle.exchange` (whose dual variable is `ModularSpectrum.dual b = 4π²/b`).
    - `flux_tendsto_one`, `diagrams_tendsto_one` (dual sums → 1 as the dual variable → ∞, by Tannery) and
      **`stringZ_small_area`**: stringZ t / (√(t/(8π)) e^{2π²/(3t)}) → 1 as t → 0⁺, Cardy growth with c = 2.
  - Check file: `lean/checks/CheckEuclideanWordBosons.lean`, 10 theorems on the three standard axioms. It checks a box
    count, Euler at x = 1/2, the Dedekind form at b = 1, that the Casimir factor is one at the self-dual t = 4π,
    and restates the limit, the modular form and the Cardy growth.
  - Honest limit: partition functions only. Cardy's formula is not proved in general, and no field theory of the
    two bosons is constructed.
- **7n: SU(N) on a torus at large N (done 2026-12-20).** Gross and Taylor's own setting. One file, imported after
  `math.EuclideanWordBosons`.
  - `lean/math/EuclideanWordSUStrings.lean`, same namespace, imports `math.EuclideanWordBosons`.
    - `casimirSU N w = casimir N w − (Σw)²/N` (real), `torusZSU N t` sums over weights with `entry w (N−1) = 0`.
      `casimirSUseq`, `sum_entry`, `casimirSU_entry`, `casimirN_shift`, **`casimirSUseq_shift`** (shift invariance),
      `casimirSUseq_congr`.
    - `assemble_charge`, `sum_assemble` and **`casimirSU_lower`** (ℤ): N(1 + min A B)(|λ| + |μ|) ≤ N·C₂ − (Σw)², by
      Chebyshev (`cheb_sum`) plus Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`).
    - `summandSU` (classical `if` on fitting), `diagMap` (the diagrams of `sectorMap`), `diagMap_injective`,
      `summandSU_support`, `summandSU_diagMap`, `torusZSU_eq`, `majorantSU` (e^{−t/4} per box), `summandSU_le`,
      `summandSU_tendsto` (the subtracted square is (|λ| − |μ|)²/N, so it vanishes like 1/N), `limitSU_tsum`.
    - **`torusZSU_summable`**, **`torusZSU_tendsto`** (limit euler(t/2)⁻²) and **`gross_taylor_SU`** (limit
      (Σ c_n/n!·e^{−nt/2})²). **`torusZSU_two`**: N = 2 gives Σ_j e^{−(t/4)·j(j+2)/2}, the SU(2) energies of rows
      7f, 7j and 7k at τ = t/4, through `spinEquiv : ℕ ≃ {w // entry w 1 = 0}`.
  - Check file: `lean/checks/CheckEuclideanWordSUStrings.lean`, 12 theorems on the three standard axioms. It checks
    the SU(3) fundamental (8/3), adjoint `![2,1,0]` (6), determinant (0), the SU(2) fundamental (3/2), N = 2, and
    the limits at t = 1.
  - Lean lessons from 7m and 7n:
    - `hd.mul_of_nonneg hd …` against an expected type `Summable (majorantSU t)` timed out at `whnf`. Passing
      `(f := …) (g := …)` explicitly and then `exact h` fixed it.
    - `field_simp` is unpredictable here; prefer `linear_combination (…) * hNN` with `hNN : (N:ℝ) * (N:ℝ)⁻¹ = 1`.
    - Generalize big subterms (`generalize ∑ i ∈ range N, v i = S`) before `linear_combination`.
    - The closure of ThermalEta (import Mathlib) takes about 4.5 minutes on conductor. It had to be copied to the
      remote directory by hand, because `sync.sh` pushes only `new/`.
- **7o: the free energy counts connected worldsheets (done 2026-12-20).** One file, imported after
  `math.EuclideanWordSUStrings`.
  - `lean/math/EuclideanWordConnected.lean`, same namespace, imports `math.EuclideanWordSUStrings`.
    - `coverWeight r (d, c) = r^{dc}/c` on `ℕ+ × ℕ+`, `coverWeight_summable` (bounded by Mathlib's
      `summable_prod_mul_pow 1`), `coverWeight_fiber` (Σ_c = −log(1 − r^d), from
      `Real.hasSum_pow_div_log_of_abs_lt_one` and `hasSum_pnat_iff_hasSum_succ`), `coverWeight_divisors` (the
      divisor pairs of n give σ(n)/n·r^n, through Mathlib's `sigmaAntidiagonalEquivProd`).
    - **`log_euler`**: HasSum (n ↦ σ(n)/n·e^{−bn}) (−log euler b), by `HasSum.prod_fiberwise`, `HasSum.sigma`,
      `HasSum.rexp` and uniqueness against `ThermalCircle.euler_product`. `diagrams_exp`: Σ_δ e^{−b|δ|} =
      exp(Σ σ(n)/n·e^{−bn}).
    - **`torusZSU_free_energy`** (log torusZSU N t → 2Σ σ(n)/n·e^{−nt/2}) and **`torusZ_free_energy`** (adds
      log θ(t)).
  - Check file: `lean/checks/CheckEuclideanWordConnected.lean`, 7 theorems on the three standard axioms; `decide`
    evaluates σ(1), σ(2), σ(4), σ(6).
  - Lean lessons: `tsum_pos` is now `Summable.tsum_pos`. `HasSum.congr_fun` exists and avoids `convert`.
  - Rows 7p and 7q now supply the count and the topological classification.
- **Docs for 7c–7o:**
  - `docs/EuclideanWord.md` has the sections "Smooth sources survive the limit", "Lattice gauge theory supplies
    tables", "Two-dimensional gauge theory has a continuum limit", "Winding paths give the continuum theory",
    "SU(2) from Wilson's integral", "SU(2) as a free fermion" and "U(N) on a torus at large N is a theory of free
    strings", "The string limit is two free bosons" and "SU(N) on a torus at large N keeps only the strings" and "The free energy counts connected
    worldsheets".
  - `docs/U23Roadmap.md` has rows 7c–7o and the next tests. Row 7f now says the SU(2) flux form is derived in 7j.
    Rows 7i and 7k now point to 7l.
  - `refactor-plan.md` has the stage 7 row, now with an SU(2) sentence, a fermion sentence, a strings sentence, a bosons/SU(N) sentence and a free-energy sentence.

- **7p. Sublattices of the torus (done 2026-12-20).** `lean/math/EuclideanWordSublattices.lean` imports
  `math.EuclideanWordConnected` in namespace `Theory.EuclideanWord.Strings`.
  - `index_axes` splits the index using `index_map`, `index_comap` and `relIndex_mul_index`. A subgroup of ℤ is
    generated by its index by cyclicity and `Int.index_zmultiples`. This avoids a least-positive-element search.
  - `hermite_bijective` classifies all positive-index subgroups by divisor pairs (a,d) and b : Fin d, using the
    generators (a,b), (0,d). `card_sublattices` gives σ₁(n). `torusZSU_sublattices` and `torusZ_sublattices`
    restate row 7o with that actual cardinality.
  - `lean/checks/CheckEuclideanWordSublattices.lean` checks indices 1, 4, 5, 6 and two different offsets.
    All 11 axiom reports use the three standard axioms.
- **7q. Connected covers and their symmetries (done 2026-12-20).** `lean/math/EuclideanWordCovers.lean` imports
  `math.EuclideanWordSublattices` in namespace `Theory.EuclideanWord.Strings.Torus`.
  - `Base` is ℝ² modulo the embedded ℤ². `Cover n` has an arbitrary connected topological domain in Type, an
    `IsCoveringMap` to Base and a fiber of cardinality n over zero. `Classes n` is the quotient by homeomorphisms
    over Base. All counting theorems take n > 0 since Nat.card is zero for infinite fibers.
  - `project_cover` constructs the models ℝ²/H → Base. `lift_surjective`, `lift_eq_iff` and `lift_quotient` factor
    a lift from the plane through its integer periods. `project_unique` and `model_bijective` classify unmarked
    covers. `card_fiber` holds at every point, `card_classes` gives σ₁(n) and `card_deck_cover` gives n.
  - `weight_hasSum` proves absolute convergence over individual connected covers of all positive degrees with
    inverse deck-group weights. `torusZSU_covers` and `torusZ_covers` give the two free-energy limits.
  - `lean/checks/CheckEuclideanWordCovers.lean` includes inequivalent degree-six covers and the total degree-six
    weight at t = 2. All 20 axiom reports use the three standard axioms. The 186-module closure including
    both new check files and the previous connected check matched conductor by MD5.
  - Both modules are in `All.lean`. The arguments and links are in `docs/EuclideanWord.md`, `docs/U23Roadmap.md`
    and the stage 7 row of `refactor-plan.md`. Only unbranched connected covers of the torus are classified here.

- **7r. Higher genus (done 2026-12-20).** `lean/math/EuclideanWordGenus.lean` imports
  `math.EuclideanWordSUStrings` in namespace `Theory.EuclideanWord.Strings`. Here h counts extra handles, g = 1+h.
  - `surfaceZ` and `surfaceZSU` use the heat-kernel representation sum with the Weyl dimension product
    `weylDim` as inputs. They recover the torus at h = 0. `weylDim_gap` proves D ≥ N on every nonconstant
    weight by induction on prefixes. At the first drop a product telescopes. Each later step needs just the
    factor from the first and last entries.
  - `flat_sum` and `flat_sum_SU` identify the unchanged part B as θ(t) and 1 respectively.
    `surfaceZ_bounds`, `surfaceZSU_bounds`, `surfaceZ_lower` and `surfaceZSU_lower` prove
    e^(−t/2) ≤ N^(2h) (Z_g − B) ≤ Z_1 − B for N ≥ 2 and t > 0. The lower term comes from the fundamental
    representation. `surfaceZ_tendsto` and `surfaceZSU_tendsto` give the limits B for h > 0.
  - `lean/checks/CheckEuclideanWordGenus.lean` tests dimensions 3, 8, 6, a determinant charge and the genus-two
    SU(3) bounds at t = 2. All 20 axiom reports use the three standard axioms. The 188 modules, including
    the checks for rows 7o–7r, matched conductor by MD5. The three new modules also imported together cleanly.

- **7s. First SU(N) correction for g ≥ 2 (done 2026-12-20).** `lean/math/EuclideanWordGenusFirst.lean`
  imports `math.EuclideanWordGenus`, in the same namespace. Row 7r’s `weyl_telescopes` is public for reuse.
  - `LargeWeight` tests for total drop ≥ 2 or a strict drop among the interior entries.
    `weylDim_quadratic` proves D ≥ N(N+1)/6 in that case by induction. For N ≥ 3, `dimension_other` applies
    this to every SU(N) representative outside the vacuum, the fundamental and its dual.
  - Each of the defining pair has D = N and C₂ = N − 1/N. With h = g−1, `surfaceZSU_remainder` bounds
    N^(2h)(Z_g − 1) − 2 exp(−(t/2)(1−1/N²)) between zero and (6/(N+1))^(2h) Z_1, for N ≥ 3 and t > 0.
  - `surfaceZSU_first` and `surfaceZSU_log_first` give the common limit 2 exp(−t/2) of N^(2h)(Z_g − 1)
    and N^(2h) log Z_g for every fixed h > 0 and t > 0. This estimate gives no torus correction at h = 0.
  - `lean/checks/CheckEuclideanWordGenusFirst.lean` checks the coincidence at N = 2, the dual at N = 3 and
    4, the error bound at N = 3, and the genus-two and genus-three limits. All 8 reports use the three
    standard axioms. Supply `(h := 2)` for the genus-three test to avoid unification timeouts.
  - All four modules 7p–7s import together and are listed in `lean/math/All.lean`. The 59 new reports involve
    only the three standard axioms. The 190 source files for these checks match conductor by MD5. This
    checked their import closure, not the entire repository. Both roadmaps and `docs/EuclideanWord.md` link
    the arguments. The physical U23 construction remains open.

- **7t. Radial norms and boundary weights (done 2026-12-20).** In `AdSJacobiMass` differentiate the
  polynomial, integrate by parts with `AdSNormal.green` and reduce all norms to `Giant.beta_choose`.
  In `CylinderSeries`, resolve the two independent binomial factors by telescoping along an antidiagonal.
  In `AdSKleinGordon`, `Theory.AdSFive.match_level` proves (l+1)/kg = level p n l for p = Δ−2.
  This fixes relative weights. The boundary two-point function still has an overall operator normalization.
  The 13 source files for `CheckAdSKleinGordon` matched conductor by MD5. All 15 reports use a subset
  of the three standard axioms. The argument is in `docs/AdSCylinder.md`.

- **7u. Complete scalar kernel sum (done 2026-12-20).** `CylinderKernel` proves absolute convergence by
  a bijection between terms with indices (n,l,i) and monomials with a finite radial fiber. `CylinderZonal`
  turns the finite characters into Chebyshev U at the angular cosine. `AdSCylinderSum` proves
  `cylinder_equality` for all complex time ratios inside the unit disk, even at angular coincidence
  and antipodes. All 16 sources for `CheckAdSCylinderSum` matched conductor, and the 14 reports use
  only the allowed axioms. This is a linear scalar two-point result. The broad initial build also
  pulled in an unrelated duplicate-namespace lint error in `EvaporationDynamics` through
  `UnsolvedTargets`. No evaporation source was edited. The new proofs use their own import closure.

- **7v. Scalar packet spaces (done 2026-12-20).** The harmonic addition formula on unit quaternions
  follows from polynomial density and the Haar convolution theorem. `CylinderPackets` builds bulk
  vectors from the radial norms, and independent free constituent vectors from angular momenta.
  `CylinderPowers` proves the exchange law and Gram equality for the boundary tensor power with
  vacuum. All 201 files for `CheckCylinderPowers` matched conductor. Its 19 axiom reports passed.

- **7w. Time evolution and bounded sources (done 2026-12-20).** The independent actions multiply z by exp(−it)
  with the overall phase exp(−iΔt). `PacketFamily` builds strongly continuous flows on each closed
  preparation span. `CylinderDictionary.scalar_dictionary` supplies an actual vacuum-preserving unitary,
  Hamiltonian graph equality, all rank-one packet transitions and finite lists of smooth compact time
  profiles. The latter are bounded probes. Local spacetime sources remain open. All 205 sources for
  `CheckCylinderDictionary` matched conductor and the 26 axiom reports passed.

- **7x. Relational clocks inside scalar sectors (done 2026-12-20).** Use energy gaps 3 and 4 at a common
  time scale of one quarter. `CylinderClock` embeds a spin and proves the Stone graph and return law.
  `CylinderStress` uses the actual generator expectation to compute a cell energy and its volume
  derivative. `CylinderForecast` uses the separate calibrated response and phase windows from
  `EventFeedbackReadout` and `EventFeedbackTolerance`. Three boundary readings force a bulk return
  601/625. A history exists. Input deviations of 1/1000 keep a gap ≥ 16/625 from fixed scale. All
  229 sources for `CheckCylinderForecast` matched conductor. The 24 axiom reports passed. The
  expanding homogeneous history is an auxiliary clock model, not a solution for the AdS geometry.

- **7y. The real slice from probabilities (done 2026-12-20).** The normalized packet return gives every
  distance on the future unit hyperboloid with four spatial dimensions. `AdSRapidity` proves the
  metric axioms. `CylinderSlice` embeds the sheet at time zero on the AdS₅ quadric and covers it.
  `AdSFrameRigidity` and `CylinderGeometry` give complete geodesic lines and equivalence of equal
  probability tables with a single global isometry at fixed dimension. The 234 sources matched
  conductor and all 27 reports for `CheckCylinderGeometry` passed. This only recovers spatial
  geometry with the unit of length given.

- **7z. Torus corrections for SU(N) (done 2026-12-21).** For fixed area the SU(N) torus partition
  function has no 1/N term: content sums cancel under transposing a diagram. `torusZSU_second_order`
  shows that N²(Z_N − Z_∞) tends to the positive coefficient `torusCorrection`.
  `torusCorrection_closed` writes it as t²P∑c(λ)²q^|λ| + tP²∑nσ(n)qⁿ, with q = e^(−t/2) and
  P = ∑q^|λ|. The exact summand holds when 8(|λ| + |μ|) ≤ N, and a Tannery argument controls the
  rest. The sphere and higher genus remain open.

- **7aa. Every order on the torus (done 2026-12-21).** `torusZSU_orders` expands the
  SU(N) torus partition function to every order in 1/N with coefficients `coefSU j t` and a remainder
  at most K/N^h. Odd coefficients vanish (`coefSU_odd`), so `torusZSU_evenExpansion` gives the
  predicate `Infrared.evenExpansion`. The expansion is asymptotic.

- **7ab. Branched covers without characters (done 2026-12-21).** `coverCount_eq`:
  the number of (a, b, τ₁…τ_k) in S_n, each τᵢ a transposition, with a b a⁻¹ b⁻¹ τ₁⋯τ_k = 1 is n!·∑ content^k over the
  diagrams with n boxes. The proof uses a trace on class functions, the cut-and-join identity with
  the Vandermonde product and the independence of power-sum products. `torusCorrection_eq_covers`
  reads the content term of row 7z as covers with two branch points. Tuples are counted, not maps.

- **7ac. Gross–Taylor form (done 2026-12-21).** `coefSU_eq_covers`: every `coefSU j t`
  is a convergent sum over pairs of sheet numbers of products of weighted cover counts
  (`sheetCoef`), with insertions weighted by t(n−m)²/2. Connected covers and U(N) remain open.

## Completed benchmarks and the new open problems

The U numbers are identifiers. U23 has no later U as a premise. Its Lean predicate checks
equivalence for supplied data. A full solution still requires both interacting constructions.
The user requested reuse of U24 onward for harder open problems on 2026-12-20.
The eight earlier questions and their proofs now carry no U numbers. Their statements
are unchanged in `HolographyBenchmarks.lean` under their original declaration names.
`CheckHolographySolutions.lean` checks all eight proofs against their target types and
reports only the three standard axioms. Individual audits cover the supporting results.

- **Singlet four-point correction for U23.** `SingletFourPoint` counts the 24 Wick bijections. The connected term
  is four times the product of the four propagators divided by D, with D = N²−1.
  `DictionaryDefect` telescopes the difference of two word responses against successive
  prefixes and suffixes. This gives a quantitative obstruction to replacing a coloured
  free singlet by an uncorrected free bulk scalar. The exact obstruction needs the stated
  response laws. There is no assumption that interacting Yang–Mills obeys Wick's rule.
  `BosonPermanent` constructs the symmetric vectors and proves the permanent formula
  in arbitrary degree. `SingletPackets` derives the free colour contractions from actual
  vectors. In `SingletCorrection` the two orthogonal channels have squared weights
  1−1/D and 1/(4D) with the indicated unnormalized symmetrization. `SingletSector`
  gives a vacuum-preserving unitary, generator conjugacy, preparation transitions and
  driven amplitudes on the closed sector through two singlets. Its inputs are a
  stationary constituent family and scalar packets with the squared constituent kernel.
  `CylinderSinglet` checks this directly on the free and scalar mode sums at arbitrary
  real times and sites. The correction is nonzero for every such quadruple at N ≥ 2.
- **Finite-colour relations at all orders.** `BosonFibres` factorizes the bosonic
  permanent for orthogonal species, including empty fibres. `ColourSupport` counts
  pairs of assignments with common occupied colours. `SingletClusters` applies both
  results to any finite list of bilocal singlets. Its independent uncoloured vectors
  are sums over onto assignments to r slots. Each slot holds the symmetrization of
  all constituents in that cluster. In the Gram matrix the coefficient of
  D choose r is exactly the Gram matrix of the r-slot vectors. `SingletTransfer`
  constructs the superposition with square-root weights. In degree k a linear
  combination vanishes at D colours precisely when every coefficient vector for
  r ≤ D vanishes. The relations stabilize for D ≥ k. The results use free bosons
  and the specified quadratic singlets. They do not identify the full invariant
  sector for SU(N).
  `SingletFamilies` constructs the unitary on the generated closed spaces in
  all degrees at once. It carries the vacuum, time generators, preparation
  transitions and their driven amplitudes. `CheckSingletFamilies` instantiates it
  on the cylinder. `SingletMinor` cancels each repeated colour assignment in the
  alternating sum on the second legs. `SingletMinorNorm` computes its squared
  norm on 2k orthonormal modes as k! D(D−1)…(D−k+1). Thus the stabilization
  threshold really is sharp. Orthonormal examples exist at every k.
  `SingletLeading` identifies the k-slot layer as √(k!) times the ordinary
  boson state of k pairs. `ColourPolynomial` computes the inverse-colour
  polynomial P for distinct assignments, with derivative −k(k−1)/2 at zero.
  `SingletLimit` divides the collective word by D^(k/2). Its leading vector has
  coefficient √P(1/D). The remaining vector is orthogonal to every leading vector
  of that degree, and its norm is at most the sum of lower layer norms divided
  by √D. This proves strong convergence in a fixed Hilbert space, at fixed k.
  The normalization in `SingletFamilies` includes an extra factor 2^(−k/2).
  `ScalarPacking`, `ScalarFamily` and `CylinderPacking` realize the leading
  summand for coincident legs using the dimension-two AdS modes. The other
  summand contains the lower colour layers. This gives a single finite-N
  dictionary for words of all degrees, including their preparation
  transitions and time dependence. The corrected vector tends in norm to
  the ordinary AdS scalar boson state. This is a free constituent model.
  `SingletLoops` and `SingletDiagrams` give a second, direct formula.
  Join both legs of each quadratic insertion after the Wick pairing. Each
  closed line carries one independent colour. A pairing with r lines on
  k pairs contributes its propagator product times D^(r−k) in the
  D^(−k/2) normalization. `RankPowers` and `SingletRank` prove the
  expansion at every order with the scaled remainder tending to zero.
  For deficit d = k−r > 0 the coefficient at N^(−2j), j ≥ 1, is
  binomial(j−1,d−1) times the product. Only d = 1 contributes at N⁻².
  The leading coefficient is the permanent of the one-pair kernels.
  `ScalarRank` and `CylinderRank` specialize these results to the normalized
  cylinder correlations. The weights include 2^(−k), the leading term uses
  dimension-two AdS modes and the correction is an explicit sum over the
  dimension-one propagators at arbitrary packet positions and times.
  `PairRemoval`, `PairColours`, `PairCount` and `PairRecursion` enumerate
  contractions by the targets of the first two legs. A common target
  vertex closes a colour line. With distinct targets the two unused legs
  become a new pair, with a factor 1/D. The recurrence keeps the full
  bilocal arguments, including the order of the legs.
  `WordOperators` and `WordGraphs` prove that the matrix adjoint identity
  on a total family defines two closable operators on its algebraic span,
  respecting all linear relations. A unitary transporting the two actions
  transports the closures too. `PairKernels`, `BilocalLadder`,
  `BilocalOperators` and `BilocalDynamics` apply this at every D > 0.
  Creation prepends any bilocal. Annihilation removes a pair or reconnects
  the legs with the coefficient above. The same unitary matches the vacuum,
  Hamiltonian, packet time evolution, both graphs and their closures. The
  smooth drives here still use finite sums of preparation transitions.
  The proof gives formal adjoints on a common dense domain. Equality of
  maximal adjoints and self-adjointness of their sum need separate arguments.
  `BilocalTower` computes the k-pair matrix element of one repeated mode
  against another as k! times ∏_{j<k}(1+2j/D) times their one-leg inner
  product raised to 2k. The lowering coefficient for a unit packet at
  level k is k(1+2(k−1)/D). `WordSummation`, `BilocalBinomial` and
  `BilocalCoherent` sum the actual Hilbert vectors with weights z^k/k!
  when 2|z|² ‖x‖⁴ < D. The resulting inner product for (x,z) and (y,w)
  is (1−2 conj(z) w ⟨x,y⟩² / D)^(−D/2), with the branch fixed by the
  binomial series at zero. The unitary matches these superpositions.
  `WordClosure`, `BilocalSource`, `BilocalModes` and `BilocalDrive`
  construct the closed graphs of a quadratic drive from the full word
  span on each side. The raising and lowering amplitudes here carry a
  factor √(2D) relative to the normalized pair. A unit mode of energy
  one gives an exact ladder of energies 2k in both spaces.
  `BilocalPulses`, `BilocalComparison` and `CylinderPulses` prove the
  dictionary predicate using vacuum amplitudes defined by strong
  Schrödinger evolution with this drive and the full free Hamiltonian.
  On the free cylinder this works at every N ≥ 2 for any smooth compact
  time profile of the lowest mode. A resonant pulse of strength u has
  survival probability cosh(u)^(−(N²−1)). The observables in the
  predicate are preparation transitions. This calculation does not
  give local spacetime sources or a self-adjointness theorem for the sum.
  `GraphDeficiency`, `AnalyticOrbit`, `AnalyticGraph` and
  `AnalyticCriterion` prove a general criterion for essential
  self-adjointness. At a fixed positive radius the local power series
  preserves norm. A deficiency pairing would grow as exp(t). Iterating
  this bound on the closed span of the analytic vectors makes the pairing
  vanish. The radius can be chosen separately for each initial vector.
  `WordPowers`, `WordWeights`, `WordFactorial`, `WordBounds` and
  `WordRadius` control arbitrary initial words by the product of their
  leg norms. In `QuadraticWords` and `QuadraticIteration`, take any
  finite sum Q of bilocal creations with coefficients a and removals
  with conjugate coefficients. Put C = 2 Σ |a| ‖v‖ ‖w‖ for the legs
  (v,w). Applying Q n times to a k-pair word costs at most
  2^(k+n) (k+n)! C^n times the initial leg norms, uniformly at D ≥ 1.
  The operator is essentially self-adjoint on the algebraic word span.
  `QuadraticRotations` proves existence, uniqueness and intertwining
  for all the resulting unitary groups. `QuadraticCyclic` proves the
  vacuum is cyclic for these exponentials alone. Differentiating the
  choices 1 and i separates out the creation term. These results apply
  to Q without the free Hamiltonian.
  `QuadraticDictionary` removes preparation transitions from the list
  of observables in the dictionary. The vacuum and bilocal unitary
  groups fix the matching unitary uniquely. It also intertwines free
  time evolution and preserves the one-mode pulse functional above.
  `CheckQuadraticDictionary` specializes both assertions to the free
  cylinder at D = N²−1.
  `GalerkinFinite`, `GalerkinLimit`, `GalerkinTrace` and
  `GalerkinExistence` construct global weak solutions for a time-dependent
  skew generator on a common dense invariant test domain. The generator
  must act continuously in time on each test vector. Compress to finite
  spans, take weak limits and recover scalar derivatives from local
  bounds on the test equations. `GalerkinUniqueness` gives uniqueness
  among bounded weak solutions when products at arbitrary times satisfy
  a common positive-radius factorial estimate on a total family.
  `GalerkinUnitary` then proves reversibility, unitarity, composition
  and strong continuity in time.
  `GalerkinConvergence` shows the entire family of approximations
  converges in norm uniformly on compact time intervals. The result
  applies to any net obeying the norm bound that eventually retains
  each fixed scalar equation and the corresponding initial pairing.
  `QuadraticContinuity`, `QuadraticPath`, `QuadraticPropagator` and
  `QuadraticTransport` apply this construction to finitely many
  bilocals whose legs vary continuously in one-particle norm and whose
  coefficients vary continuously with bounded total size C above.
  The estimate works for every ordered product at unrelated times.
  The weak equation has a unique bounded solution for every initial
  state. One may test it on individual words. Any unitary matching all
  preparations transports every such solution at every pair of times.
  `QuadraticPulse`, `QuadraticCovariance`, `QuadraticScattering` and
  `QuadraticSources` take any finite family of bilocal packet pairs
  with independent smooth compact time profiles. The interaction
  picture moves the two legs by the inverse free flow. This gives
  the conjugated insertion on every word, including reconnections.
  The scattering operator stabilizes exactly once the time window
  covers the pulse. `driven_dictionary` uses its vacuum matrix element.
  One unitary matches the free Hamiltonian, all rotations and these
  time-dependent experiments on the entire two sectors.
  `CheckQuadraticSources` applies the result to the free cylinder at
  D = N²−1. These are packet sources. The equations are weak on the
  common test domain and the propagators are strongly continuous.
  `GalerkinPerturbation` and `GalerkinStability` allow the generators
  to vary as well. It suffices that on every fixed test their values
  converge in norm jointly as the parameter tends to its limit and
  the time approaches any given time. Then the unitary evolution
  converges strongly at each fixed pair of times. Only the limiting
  equation needs uniqueness for this convergence theorem.
  `QuadraticRescale`, `QuadraticSpeed` and `QuadraticKick` compress
  a pulse to J(t/ε)/ε for ε > 0. The strong limit freezes the packet
  trajectories. A common smooth step derivative on every coefficient
  gives exactly the corresponding field rotation in this limit.
  `QuadraticDelay` compensates shifts in the support by shifting the
  packet labels. `QuadraticSuperposition` and `QuadraticSerial`
  realize any two successive experiments with one smooth source.
  `QuadraticImpulse` approximates every finite rotation word by a
  sequence of such single experiments. Their vacuum outputs are total.
  `QuadraticReadout`, `QuadraticTomography`, `QuadraticReconstruction`
  and `QuadraticIdentification` give the converse in the free model.
  With common labels and time shifts, equality of complex vacuum
  amplitudes for every smooth pulse fixes the one-particle Gram matrix
  and the inverse colour parameter if any leg is nonzero. The converse
  holds too. The matching unitary is unique, even using only the vacuum
  and the scattering operators. `QuadraticComplete` resolves the
  degenerate case. If every leg vanishes, colour is invisible.
  `QuadraticSamples`, `QuadraticFour` and `QuadraticFourPulse` recover
  these data from sources of at most four components. The phases can
  be 1 or i, with signed strengths ±1/(n+1). For some such sequence of
  pulses any discrepancy persists by a positive amount at all sufficiently
  short durations. This bounds the component count per experiment.
  It uses limits of many amplitudes.
  `QuadraticSecant` and `QuadraticAcceleration` lower that count.
  Subtract the value and tangent from the rotated vacuum for a doubled
  leg, divide by the square of the angle and subtract the known vacuum
  contribution after rescaling by −2. The limit in norm is the state
  with that pair repeated twice. `QuadraticTwo` shows that the squared
  norm of the difference at each sampled angle needs only inner products
  of the vacuum, the one-pair state and the rotated vacuum.
  `QuadraticTwoPulse` thus reduces the four-component result to two
  components, retaining the two phases and reciprocal strengths.
  `QuadraticRank` proves the equivalence across arbitrary collective
  and boundary ranks N, M ≥ 2, even with different one-particle maps.
  `QuadraticPhase` and `QuadraticBlind` show that changing the phase of
  each packet by a function fixed by time translations leaves every
  one-component experiment unchanged. A common phase per created pair
  cancels the two leg phases. `QuadraticCylinder` gives the sharp example
  with exp(2πi Re z) at radial label z. This reverses the overlap of the
  central packet with the packet at z = 1/2. Some two-component pulse
  detects it. This compares fixed label conventions, not different
  physical theories. With unchanged labels on the free cylinder, equality
  of all amplitudes with at most two components is equivalent to N = M.
  `GalerkinProducts`, `GalerkinPairLimit`, `GalerkinCompletion`,
  `GalerkinStrongLimit` and `GalerkinWindows` allow the limiting
  generator on a common dense test domain to take values in the
  ambient space. Products need only be controlled for the approximants,
  with arbitrary parameter and time at each factor. Joint strong
  convergence on tests then gives existence and uniqueness of bounded
  weak solutions, a unitary evolution, and norm convergence on vectors
  uniform on compact sets of both times and the initial vector.
  `PacketQuadrature`, `QuadraticMixture`, `QuadraticDistribution`,
  `QuadraticIntegral` and `QuadraticEvolution` give a continuum of pairs
  on any compact metric probability space. `QuadraticContinuity` now
  handles arbitrary parameter spaces. Integrate the action on each
  vector of the word span in Hilbert norm. The legs after the packet
  map and the coefficients must be jointly continuous, with bounded
  pointwise size. The resulting weak equation has a unique bounded
  solution, carried by the preparation unitary between models.
  Measurable simple maps converging to the identity almost everywhere
  supply finite approximants with each weight equal to the mass of
  its fibre. The propagators converge as above.
  `GalerkinSplice` proves uniqueness on each interval where a weak
  solution is bounded, by continuing with the evolution at both ends.
  `GalerkinDefect`, `GalerkinStationary` and `GalerkinCore` identify
  the Hamiltonian for an autonomous weak law with test map B on D.
  Each deficiency vector would give a weak exponential solution.
  Even on [0,1] its norm must be constant, killing both defects.
  The graph of the full Stone generator is precisely the closed
  linear span of (y,−i B y) for y in D. `GalerkinWeakTests`,
  `GalerkinClosedTests` and `GalerkinCriterion` prove the converse.
  Thus the graph condition is equivalent to existence of contractive
  weak solutions for every datum and uniqueness among bounded ones
  on a dense domain. `QuadraticFrozen` applies this to each time slice
  of a continuous distribution. The Hermitian field on the word
  span is essentially self-adjoint. The preparation unitary matches
  the entire closed graphs.
  `QuadraticProfiles`, `QuadraticRegions`, `QuadraticContinuum`,
  `QuadraticSignal` and `QuadraticDistributed` complete the reduced
  dictionary for these observables. A continuous current on time
  and the space of packet pairs may have any common compact time
  support. Free rotation of both legs gives the conjugated integrated
  action. The scattering operator stabilizes outside the support and
  finite quadratures converge to the vacuum signal. Rotations of
  integrated fields alone are cyclic on the vacuum. The dictionary
  is unique and matches the free Hamiltonian and every field closure.
  `CheckQuadraticDistributed` specializes the statements to the free
  cylinder for every N ≥ 2. Here space labels pairs of packets, with
  no limit to unsmeared spacetime points or interacting theory.
- **Scalar resolution.** `ScalarSeparation` proves the sharp error threshold with an exact reference.
  `ScalarOptimum` proves existence and uniqueness of the best separation.
- **Three returns and six states.** `FractionalGram` proves strict conditional negative type for fractional
  powers by descending from a sufficiently high derivative. `ShellRigidity` forces a fit
  with a larger exponent to have affinely independent positions. `ShellSimplex` proves the
  sharp sample threshold m + 2 in every positive ambient dimension m. `ThreeReturnClock`
  recovers all clock parameters or exhibits a two-lag ambiguity. `SixStateGeometry`
  recovers the dimension and distances, with a five-state ambiguity. These proofs are for
  the common-shell signal with distinct directions. The clock additionally needs its
  stated branch and no collision at the third lag.
  `CylinderReturns` and `CylinderInference` apply these tests to actual normalized
  cylinder packets. The two experiments can use different realizations. Six or
  more distinct points on a common shell determine the dimension and geometry
  up to a slice isometry. The five-point ambiguity has distances arcosh 7 and
  arcosh 3 at dimensions 2 and 4. The time test recovers every later reading
  from the first three and transfers the sharp error threshold for a second
  observation given an exact reference at π.
- **Droplet moment obstruction.** `DropletThreshold` proves the two first obstructions. `DropletDichotomy`
  proves the stronger classification for all N ≥ 2. Every allowed set fits a positive
  radial measure with one gain per order exactly through rank 6. Every pair fits exactly
  through rank 25. A fixed set of seven readings fails at every rank ≥ 7 and a fixed pair
  fails at every rank ≥ 26. The seven-reading witness uses a sum of squares on the
  half-line with zero coefficient at the unavailable sixth moment, followed by a shift
  and dilation. The small-rank laws are explicit. Integer checks use the Lean kernel.
- **Finite-height resolution.** `RadialEnvelope` and `RadialProducts` control the exact gamma integrals and
  signed products. `Theory.RadialEnvelope.effective` in `RadialResolution`
  improves the requested remainder to 2M²/h⁴ as soon as h² ≥ M. It includes the
  decision and overlap tests for absolute error.
- **Moving clocks.** `JacobiDecoder` bounds the two-channel error by 1200h + 20ε/h².
  `JacobiChange` and `JacobiWarp` construct indistinguishable curved and flat probes
  via an explicit change of time and its Schwarzian derivative. `JacobiAmbiguity`
  gives the matching lower order, including zero noise.
- **Recovery of three constants.** `ExpandingHistory` constructs a solution for every allowed triple by inverting
  elapsed conformal time. `ExpandingComparison` and `ExpandingRows` compare histories
  with an integrating factor. A determinant bound for three ordered integrals gives
  uniform linear stability in `ThreeConstantRecovery` even at different unknown event
  times. The constant is conservative. The result assumes the specified expansion
  model and observation windows.

## Active targets

The full statements are in `todo.txt` and `lean/math/UnsolvedTargets.lean`. The user
requested work toward all of U23–U32, including the U18 gap. The latter has its own
ongoing work in `lean/math/Wilson*.lean` and `lean/math/yang-mills`. Use those by
import. Keep new results in separate files. Leave the map and site to their owners.

The applications to the public Wilson definitions live in `lean/checks`.
Run `python3 lean/checks/check_wilson_frontier.py ../yang-mills-existence`
from the repository root. It uses the November digest and compatibility
edits from `matching.py`, then the required bridge checks and the application
files. The `--prepared` option is for a LEAN_PATH with those dependencies
already checked. The original 11 application files were replayed with
prepared dependencies. The seven additional sparse checks were built
on the same dependencies. The current wrapper's discovery and audit
verified 150 reports across all 18 application logs. No solution theorem
from the sibling serves as an axiom here.

- U24 asks for an actual Wilson odd wall estimate sufficient for U18. Its periods,
  cutoffs and times are ordered as in `CheckOddProjection`. U25 asks whether every
  fixed matched run has unique infinite-volume separated correlations.
  `DetectorPacking` groups translation differences by residue before applying
  the quadratic estimate. The loss scales as the square of the total span.
  `WallVisibility` uses this to allow a captured fraction proportional to width
  divided by the square root of time. It still needs a lower bound for actual wall
  detectors. `WallProjection` proves the normal equations and the exact
  two-stage prediction loss for the Wilson score. `VolumeSelection` and
  `VolumeConvergence` turn failure of convergence
  into different interlaced limits with prescribed gaps under the stated compactness
  hypotheses. With compact-uniform continuous sublimits, dense tests suffice.
  `lean/checks/CheckWilsonVolume.lean` now proves this for every matched
  run of the sibling interface. Reconstruction supplies the continuity
  and the volume limit supplies all the required sublimits. The test is
  equality of the phase-averaged hierarchies on a common countable dense
  set of sites per arity for each token list and interlaced pair. It
  retains the existence clause for matched runs. The equality is open.
  `PhaseMoments`, `PhaseSupport` and `PhaseAlignment` show that
  matching mixed moments of continuous separating readings on compact
  metric spaces with full-support probabilities determines a unique
  measure-preserving homeomorphism preserving those readings.
  `SparseTube` and `SparseIdentity` prove a complementary uniqueness
  theorem on the ordered complex time tube. Take purely imaginary
  times with heights i + δ(kᵢ) in slots i = 0,…,n−1. Any one sequence
  of nonzero offsets with |δ| < 1/3 tending to zero works. Independent
  choices of the kᵢ determine the holomorphic function everywhere.
  The seven Wilson applications from `CheckSparseSites` through
  `CheckSparseVolume` turn these into a countable test per run. Each
  slot uses a raw coordinate vector, a point of a fixed countable dense
  spatial set, and a time j ± 1/(4k+4), j integral, k natural. Adjacent
  times have gaps at least 1/3. Linear quotients out of the same raw
  coordinates give all token averages at those sites. Long trains of
  translated and reflected words still fit the sampling rule. Their
  limits give mixed moments of the readings. Continuation in each
  phase, permutation and smoothness at equal times recover its entire
  separated table. The unique measure-preserving match between phase
  spaces then identifies the tubes, the joint Schwartz boundaries and
  all Wightman vacuum expectations on corresponding tokens. This leaves
  the selected characters free. `countable_criterion` includes the
  existence clause. `sparse_failure` gives two distinct subsequential
  limits of a single allowed sample on any failing run. The actual
  sparse convergence remains to be proved.
  `lean/checks/CheckOddLoss.lean` identifies both lost scores for the
  Wilson wall as nonnegative squared errors. The first restricts the link
  predictor to the common slab. The second discards its even part.
  `CheckWallPacking` proves the quadratic estimate for actual Wilson
  pairings, and `CheckWallFrontier` proves U24 in the registry agrees
  with the public capture test. The weaker width-dependent fraction
  2w/(C√t) at 2w ≤ C√t implies energyRate ≥ 1/(135 C²) and excludes
  (0, 1/(1080000000 C²)) from the same matched Hamiltonian. Consequently
  U24 implies U18. The lower bound on the odd score remains open.
  `WallFamily` and `lean/checks/CheckOddFamily.lean` combine any finite
  family of odd detectors on a common slab. If the absolute Gram row
  sums are ≤ K, then the sum of the squared target overlaps divided
  by K is a lower bound on the optimal score. For nonnegative overlaps
  only the positive Gram entries are needed. Approximate coefficients
  incur a sum of squared errors. `CheckWallMoments` proves the absolute
  row version equivalent to U24, with precisely its late-box quantifiers.
  An optimal single detector witnesses the converse at every positive
  threshold. No uniform lower bound follows from this equivalence alone.
  `MatrixTests` proves density for countably many finite expressions
  in separating complex coordinates and their conjugates, with rational
  real and imaginary constants. `TestLoss` proves a score loss ≤ δ² for
  sup error δ after masking. In `CheckWallPolynomial`, use actual link
  entries and set the inaccessible links to identity. Every strict
  threshold below the odd score is passed by a polynomial on those
  links, tested against the odd part of the target. Conversely such
  a polynomial certifies that strict inequality. `CheckPolynomialCapture`
  gives the equivalence for U24, passing from ε to ε/2 if needed.
  Degree, coefficients and placement can all depend on the box.
- U26 asks for a lightest scalar glueball in pure SU(3). U27 asks for positive
  asymptotic force and its first string correction. U28 asks for all orders of the
  large-rank expansion of connected Wilson observables in the continuum.
  `MassLaplace` and `MassIsolation` prove an exact criterion for the spectral
  condition in U26. Use the invariant-mass transform at t = 1,2,… with finite
  integrals. An error at most C exp(−ηt) from a positive constant after weighting
  by exp(μt), even just at arbitrarily late samples, is equivalent to the
  required atom and gaps. It determines the weight. The proof allows measures
  of infinite total mass. The existence of such data for the trace in a matched
  SU(3) sector and the Hamiltonian minimum are still open.
  `MassProfile`, `MassKernel`, `MassThreshold`, `MassPole`, `MassRatio`
  and `MassPoint` remove the need for rest-frame transforms. Suppose the
  trace two-point function is a positive mixture of the four-dimensional
  kernels K(t,x) = ∫_{E>x} √(E²−x²) exp(−tE) dE with finite integrals at
  integer separations. Then use its ratio to K(t,μ) in the same test.
  The exact gap exponent η survives. A square-root lower bound detects
  any weight below μ, including massless weight. The resulting constant
  is the invariant-mass atom in this normalization. All 55 checks pass.
  `lean/checks/CheckTracePole.lean` gives that criterion with the centered
  trace pair and Hamiltonian taken from the same matched Wilson hierarchy.
  Its short-distance coefficient is proved positive from the public
  matching interface. `CheckTraceMass` now proves its representation
  hypothesis for every matched refinement.
  The ultraviolet limit is now sharp as well. For a positive mixture
  with convergent kernels at all t > 0 and
  t⁸ log²(1/t) F(t) → a > 0 as t decreases to zero, `MassAsymptotic`
  proves log²(R) μ((−∞,R]) / R⁶ → a/2304. The law assumes support on
  nonnegative mass. `MassMoments`, `MassAverage`, `MassReader` and
  `MassScaling` pass from multiples of t to continuous tests of exp(−tE)
  by polynomial approximation. `MassAbel`, `MassBeta` and `MassProbe`
  integrate a compact test exactly, using a moment ratio of 7/32.
  `MassCut` and `MassCount` squeeze the sharp count by finite differences
  of quadratic moments. Local finiteness is proved and atoms are allowed
  at the cutoff. The numerical coefficient uses the K above, absorbing
  any prefactor into μ.
  `lean/checks/CheckTraceUV.lean` gives the coefficient
  dim(𝔤)/(768 π⁴) on the actual matched trace by applying it to
  `Trace.mass_law`.
  `MassTail`, `MassIntervals` and `MassUnique` also give exact
  identification of this entire measure. For any fixed spacing t > 0,
  equality of F(nt) for all sufficiently large integers n forces equality
  of the measures and of F at every positive separation. The compact
  test cuts off a neighborhood of z = 0, so it can be divided by a
  power of z to skip any finite prefix of the moments. This argument
  uses exact data on an infinite set.
  For U27, `ForceTauberian` proves the force correction from a supporting
  slope and a potential expansion, using secants to proportional integer
  distances. `ForcePotential` proves the converse for the discrete primitive.
  If the limiting force is eventually nonincreasing, summing it to R−1 gives
  σR + b − π/(12R) + o(1/R) precisely when the two target asymptotics hold.
  This keeps all three Wilson limits in the required order.
  `CreutzCells` sums the d² local logarithms exactly to the four-corner
  logarithm at physical unit separation. `CreutzLimit` derives the support
  inequalities from finite rectangle comparisons and convergence of the
  macroscopic square to V(R+1)−V(R). The comparison places the interior
  forces between the smaller right and larger left corner values. These
  comparisons, the limits and the potential expansion are still inputs.
  For U28, `HaarTwirl` and `HaarTrace` derive matrix entry orthogonality from
  the scalar commutant condition. A normalized real trace has mean zero, and
  second moment 1/(2N²) for a central phase with square different from one.
  Appending the commutator of two independent Haar matrices multiplies the
  mean character by 1/N². These are compact group integrals, before any
  four-dimensional continuum limit.
  `SpecialHaar`, `SpecialIrrep` and `SpecialColour` construct this example
  on the actual determinant-one unitary matrices. The scalar commutant
  follows from two-coordinate phase rotations and signed transpositions.
  `HaarChain`, `FaceCumulant` and `HaarRibbon` evaluate the entire joint
  cumulant of k+1 faces joined along k links with a product of h commutators
  at the end. Every nonempty proper subfamily has zero moment. At N ≥ 3
  the cumulant is (1/(2N²))^k N^(−2h). `SurfaceExpansion` proves the
  all-orders expansion at the exact normalization of U28 with coefficients
  1/2, 1 and 1/4 for the three nonvanishing tests. These examples use the
  product Haar law. Matched Wilson loops at positive flow time are still open.
  Independently of that example, `PlanarRates` and `PlanarAlgebra` prove
  uniqueness of the coefficients and closure under sums and products without
  convergence of the formal series. `PlanarCancellation` and `PlanarCumulants`
  show that when every ordinary moment has an even expansion, an upper bound
  on the absolute value of N^(2k−2) times the joint cumulant forces its full
  expansion. This bound forces the requisite first k−1 coefficients to vanish.
  `PlanarVolume`, `GenusDetection` and `PlanarCriterion` pass both ordered
  limits through the cumulant and prove an equivalence for the registered
  statement under these ordinary moment hypotheses. The remaining tests
  use bounded scaled cumulants and three lower bounds at arbitrarily large
  ranks. For the genus-one mean the test is on N² times the difference
  between rank N and rank 2N. Its limit is 3/4 of the desired coefficient.
- U29 connects the two gauge theories through a heavy matter limit with uniform
  clustering. This requires a separate nonconformal deformation.
  `MassDecay` and `AdjointLimit` show that, with positive spectral
  representations and a common continuous readout of the correlations,
  uniform decay is equivalent to a common lower edge in each heavy probe,
  eventually in the mass. The bound passes to the corresponding pure
  probes. `SmearedTail` shows that averaging future translations of a
  decreasing correlation preserves an exponential upper rate, even for
  a probability distribution of delays with unbounded support.
  `lean/checks/CheckMassTransfer.lean` applies this directly to the
  matched Wilson spectrum. Suppose one limiting adjoint readout, up to
  a constant, is a probability average of forward delays of the same
  refinement's energy pair. The limit fixes that constant to the
  plateau, implies energyRate ≥ δ, and excludes the open spectral
  interval (0, δ/8000000). This is conditional on U29, the calibrated
  readout and its identification, for each group so represented.
- U30 asks for an extremum of the lowest unprotected scalar dimension of the
  interacting SU(2) theory. U31 asks for an unsigned 1/16-BPS count at fixed charge
  densities. U32 specifies the nonlinear five-dimensional Einstein–scalar equations
  and a near-trapping test. Only U23 asks for the full unitary dictionary.
  U32 uses the typed top of ℕ∞ for C-infinity fields. The untyped top of
  the differentiability order in this Mathlib would require analyticity.
  For U30, `SelfDualCorner` proves that τ ↦ 1−1/τ is rotation by −ρ in the
  disk coordinate (τ−ρ)/(τ−conj ρ) centered at ρ = (1+i√3)/2.
  `CornerSlope` gives the sharp factor 1/2 for the least of three rotated
  first variations. `CornerMixing` proves that a differentiable invariant
  level is stationary. If just one differentiable observable branch through
  the lowest level has nonzero gradient in that coordinate, the spectrum
  splits on both sides of its value and nearby minima drop strictly at any
  rate below half the gradient length. This assumes the order-three symmetry.
  It leaves the actual spectrum, the branch hypotheses and the global comparison open.
  `CornerQuadratic`, `CornerTaylor`, `CornerHessian`, `CornerSharp` and
  `CornerOrbit` settle the analogous local estimate at second order.
  Write the quadratic Taylor term as a|z|² + L(z²), with L real linear.
  For zero gradient, the minimum over the three rotations has a uniform
  quadratic drop with some positive coefficient exactly when a < ‖L‖/2.
  The supremal coefficient is ‖L‖/2 − a. One direction attains the
  limiting obstruction. For an invariant smooth level the quadratic
  variation is radial. `CornerSpectral` transfers the sufficient bound to
  the full spectrum even with extra branches. Negative trace alone suffices.
  `CornerChamber` and `CornerGrid` round both coordinates up on a mesh
  of spacing 1/(2m), preserving the curved boundary. Outside distance r
  of the corner, up to integer height Y, keep nodes above distance r/2.
  `CornerCertificate` and `CornerGlobal` give an exact finite comparison
  once local and cusp estimates and a Lipschitz bound K on this enlarged
  band are available. A single sufficiently fine grid with a scalar
  more than K/m below the corner value at each retained node suffices.
  Conversely a strict maximum passes every sufficiently fine mesh.
  `CornerObstruction` proves that the Hessian trace of a smooth lowest
  branch through the corner cannot be positive if U30 holds. It uses
  the vertical ray in the chamber. These results still need data on the
  interacting SU(2) theory.
  For U31, `ChargeWindows` and `ChargeSectors` show that the number of
  candidate joint charges in a window of radius at most one is bounded by
  (10N²+1)⁵. Its logarithm is negligible on the N² scale. Given local
  finiteness, the entropy test is equivalent to a matching exponential lower
  bound for one exact charge sector per rank and an upper bound for every
  sector in the window. The maximizing charges may change with N and radius.
  `ChargePenalty` and `ChargeEquilibrium` prove a second equivalence.
  Inside one fixed window, sum the positive weights exp(−t N² b) over
  states, where b is the sum of the five absolute density errors. Ask for
  entropy π√7/2 first at large rank and then at large penalty t. This avoids
  assumptions on differentiability of the pressure or ensemble equivalence.
  Local finiteness and the actual unsigned rate for the BPS basis remain open.
  `ChargeTilts`, `ChargeTails`, `ChargeSaddle` and `ChargeEnvelope` also
  suffice with a signed lower bound. Weight a state by exp(N² a·e)
  where e is its vector of density errors. Require summability at a
  for every N ≥ 2 and exponential rate at least π√7/2 for the absolute
  value of a sum with arbitrary additional factors of norm ≤ 1. Along
  each coordinate line through a, a differentiable upper bound on the
  exponential rate of the **positive** sums must have value π√7/2 and
  zero slope at the center. Ten displacements then control the tails.
  This proves local finiteness and the full window law under those
  hypotheses. A signed index estimate alone does not supply the upper
  bounds.
  `ChargeFourier`, `ChargeSamples`, `ChargeParseval` and `ChargeSignal`
  give an exact sampling alternative. For a fixed window of radius
  at most one, assign an arbitrary unit phase to each charge sector,
  constant within that sector. Evaluate its weighted count with all
  five fugacities ranging independently over (10N²+1)-st roots of
  unity. Fourier inversion recovers each phased multiplicity. The
  sum of the squared sample norms is the grid size times the sum of
  squared multiplicities. Its square root lies between the unsigned
  count and that count times the square root of the grid size.
  This gives an equivalence at the U31 rate. No access to such
  independent fugacities or windowed readings in the physical index
  is assumed or proved.
  For U32, `AdSAnalyticEvolution` (2026-12-21) constructs an exact solution other than the vacuum,
  proves the statement for ε ≥ 1 and shows U32 equivalent to its restriction to 0 < ε < 1.
  Everything below is about that open range. `AdSPartial`, `AdSScalarMass` and `AdSConstraintFlow` derive the
  radial mass and the time constraint from the four equations. The mass is
  m = (1−A) sin² x / cos⁴ x. Its radial derivative is nonnegative and the
  integrating factor exp(−δ) makes the time-constraint defect constant in x.
  Regularity fixes this constant at the center. `AdSLocalConservation` and
  `AdSTotalMass` prove the local flux law, the vanishing boundary flux,
  finiteness and conservation of total mass, including both time endpoints.
  These are consequences of the stated smoothness and falloff. No conservation
  law or existence theorem is assumed in addition to the U32 equations.
  `AdSInitialBounds` and `AdSInitialMass` use two radial derivatives of the
  initial scalar data, the boundary velocity jet, and a comparison function
  to give m(0,x) ≤ 8 ε² sin⁴ x. `AdSFocusing` shows that A < 1/2 requires
  x < 4 ε and scalar energy above 1/(8 ε²) somewhere at smaller radius.
  `AdSInflow` proves log A(0,x) − log A(T,x) is exactly sin x cos x times
  the integral of 2 φₜ φₓ at that radius. Requiring arbitrarily large values
  of this weighted signed integral at arbitrarily small initial scalar sizes
  is equivalent to U32. Even the 0.99 bound on the initial A follows from
  the equations for scalar sizes at most 1/30 through two derivatives.
  `AdSMinimum` improves the energy bound at the minimum of A. If this
  minimum is below ε ≤ 1/2 with the same initial size, the energy there
  exceeds 1/(16 ε³). `AdSAnnulus`, `AdSScale` and `AdSShellTest` give a
  second equivalence. For 0 < θ ≤ 1/2 and 0 < x ≤ 1 put
  R = x ∫ from (1−θ)x to x of ((∂ₓφ)² + Π²) dy. Then
  (θ/32) exp(−R) ≤ A(t,x) ≤ exp(−R/8) + 128 θ.
  It suffices and is necessary to achieve arbitrarily large R at arbitrarily
  small radii for each fixed θ, with arbitrarily small initial scalar data
  of every prescribed finite order. Constructing these solutions remains open.
  `AdSCausalFlux`, `AdSConeOrder`, `AdSCone` and `AdSConeBound`
  express the fluxes along the two radial characteristic directions as
  signed squares. Let B(t) be the integral of the boundary speed from
  zero to t. The comparison cones in this clock give
  m(t,x) ≤ 8 ε² (x+B(t))⁴ for data small through two derivatives.
  This remains valid when the cone reaches the boundary. For ε ≤ 1/8,
  a sphere with A < 1/2 must have x < B(t) and x < 16 ε B(t)².
  `AdSSpeedRatio`, `AdSFrozenContrast` and `AdSContrastTest` read
  A from variations of the radial speed v. At fixed time the logarithmic
  slope of v against sin² x / cos⁴ x is (1−A)/A. Also
  v(2x)/v(x) ≥ 3/(4A(x)) whenever both radii are interior. U32 is
  equivalent to unbounded doubling ratios of v at arbitrarily small
  radii with arbitrarily small initial data. `AdSOptical` proves the
  same equivalence for the ratio of mean inverse speeds on [x,2x] and
  [2x,4x]. These averages use one time slice. They are not measured
  travel times through the evolving geometry.
  `AdSDelayScale`, `AdSDelayOrder`, `AdSDelayTransport`, `AdSDelayRadius`
  and `AdSDelayCone` compare a fixed mass level along a moving sphere
  in either time direction. With c = A(t,x) and D the absolute
  difference in boundary clocks, use the radius
  r = x + xc(exp(KD/x)−1)/K. At any y ≥ r with (K+2)y² ≤ K−2
  and K > 0, the mass is at least its value at (t,x) and
  A ≤ c+K(y−x)/x. `AdSDelayEstimate` implies
  x log(0.99/A(t,x)) ≤ 4B(t) for 4x ≤ 1. `AdSDelayBand` and
  `AdSPersistence` give an equivalence for U32. For each small
  threshold η ≤ 1/2 and R > 0, require A < η on the fixed annulus
  [x+ηx/16,x+ηx/8] throughout the last 2Rx units of boundary time
  at arbitrarily small x with arbitrarily small smooth initial data.
  A single event with 4x ≤ 1 and A < η exp(−8R)/4 supplies this
  whole rectangle. Constructing the concentrating solution is open.
  `AdSLightPath` and `AdSIncoming` solve the inward radial light ODE
  by Picard–Lindelöf on a bounded extension. If A(T,x) < 1/4 at
  2x ≤ 1, the ray has to cross 2x after time zero by the initial
  mass bound. `AdSObserver`, `AdSInfall` and `AdSTransit` use the
  clock at fixed 4x with rate √A exp(−δ)/cos(4x), radius units one.
  If 4x ≤ 1 and c = A(T,x), this observer's time between the two
  crossing slices is at least (3x/16) log((c+4)/c). Conversely a
  delay greater than 2x exp(log(256)/ε)/√ε forces A < ε somewhere
  between x and 4x during the crossing. `AdSLightCriterion` proves
  U32 equivalent to these inward crossing delays divided by x being
  arbitrarily large as both x and initial size go to zero. These
  are null curves in the evolving geometry. The clock is compared
  on the two coordinate-time slices, without a signal-reception rule.

## Bookkeeping not done yet

- Rows 7c–7ac, the 21 December witnesses and the exact U32 solution have no `lean/results.tsv` code and no proof-map box, because another session edits those files. The
  proposed box for 7c is "Stable smooth responses", next to `euclidean-reconstruction` in `map/data-4.js`.
- The two public artifacts (the proof map and the essay) are up to date with `main` as of 24 December 2026.

## Candidate next rungs

Each comes with an honest assessment.

- **Earlier suggestions for U23, 2026-12-20.** The user asked for the full physical comparison in pure Lean
  mathematics with the same three allowed axioms. The packet dictionary and joint clock example are
  complete. The finite inverse theorems now include the unknown dimension, failure examples and
  a sharp tolerance with an exact reference. See `docs/HolographyAndClocks.md`. Pursue
  the ten-dimensional current normalization, finite-rank connected correlators, and spacetime sources.
  The linearized equations alone cannot supply the full interacting dictionary.
- **Beyond 7l in 2D Yang–Mills.** In order of feasibility:
  - **Deferred.** Find the higher-genus U(N) coefficient. The expected answer for
    N^(2g−2)(Z_g − θ(t)) is 2θ(t) exp(−t/2). Shift by the last entry to get the SU(N) representative.
    Weyl’s product is shift invariant. Use row 7s to bound the remaining dimensions and row 7l for the
    torus majorant. For each exceptional family, sum over determinant twists with a Gaussian majorant.
    The normalized U(N) logarithm should have the SU(N) coefficient after subtracting log θ(t).
  - Done as row 7z on 2026-12-21: the 1/N term on the torus vanishes and the 1/N² coefficient is explicit.
  - Done as rows 7aa–7ac on 2026-12-21: every order on the torus, and branch points counted without S_n
    characters (cut-and-join instead). Still open here: connected covers (the free energy), U(N), and covering
    maps with branch points instead of tuples of permutations. The sphere (the Douglas–Kazakov transition at
    area π²) needs an equilibrium-measure analysis and is hard.
  - The U(N) fermion dictionary (Slater determinants of winding kernels) needs the Weyl integration formula for
    U(N), which is not in Mathlib.
  - A torus partition function from the lattice needs uniform tail bounds on the Bessel ratios: 1 − r_m ≥ c m²/β
    for m² ≤ β, monotonicity in m, then geometric decay from `rec`.
- **Lattice fermions.** Lüscher's reflection-positive transfer matrix for Wilson fermions is needed to approach the
  matter content of 𝒩=4. It is heavy but plausible in finite volume.
- **Lattice scalars.** These need Jentzsch- or Perron-type positivity of an integral kernel. Moderate difficulty.
- **Planar integrability checks.** One example is the four-loop BMN master integral, which equals 6ζ(3). Heavy.
- **The continuum limit in 3D or 4D.** This is open, and the 4D case is the Millennium problem. Don't promise it.
