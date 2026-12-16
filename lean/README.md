# Checking a proof and publishing its dependencies

The library consists of the modules imported by [FromAxioms.lean](FromAxioms.lean).
The [physics list](../todo.txt) tracks outstanding physical results. The [audit report](AUDIT.md) records the scope of the checks. Each map entry names the declarations supporting
its claims and describes the physical hypotheses in ordinary language.

[UnsolvedTargets.lean](UnsolvedTargets.lean) numbers the open research statements in todo.txt order.
It also retains the statements of questions moved to Other Solved.
They are propositions to investigate. Where a model is an input, constructing it
from the conditions in todo.txt is part of the problem. The file is separate from
the proved library. Check it from this directory with `lake build FromAxioms`
followed by `lake env lean UnsolvedTargets.lean`.

For a new result, add its import and table row to FromAxioms.lean and its module
to [mksources.py](../tools/mksources.py). Update the relevant map data, essay
and [proof list](../tools/checked.html). Run these commands from the repository root.

```sh
python3 map/tools/leanindex.py
(cd lean && lake env lean Audit.lean && lake env lean CheckCitedLinks.lean && lake env lean CheckCitedNodes.lean)
node map/tools/check.js --strict
node map/tools/audit.js --all
node map/tools/status.js
node --test map/tools/*.test.js
python3 tools/mksources.py
python3 tools/insert_checked.py THEOREMS FILES LINES
```

The first command builds the library. Substitute the counts printed by mksources.py
in the last command. Commit the generated map, status and essay data with their sources.
GitHub Pages serves the [map](https://kuprel.github.io/physics-lean/),
[status](https://kuprel.github.io/physics-lean/status/) and
[essay](https://kuprel.github.io/physics-lean/info/) from main.

## Reading the checks

* Audit.lean reports declared axioms and the logical dependencies of theorems.
  Expect no project axioms and only propext, Classical.choice and Quot.sound.
  Physical premises appear in theorem arguments and structures.
* [CheckCitedLinks.lean](CheckCitedLinks.lean) follows the proof terms for the
  original 13 links involving the three former citations. Each link names a pair
  of theorems in `via`, with the source first and the destination second.
  The map checks the pair against the Lean index.
* [CheckCitedNodes.lean](CheckCitedNodes.lean) checks the conclusions and
  proof dependencies for spin and statistics, anomaly cancellation and the
  leading action. Each theorem states the hypotheses of its model.
* A checked arrow identifies a particular path between declarations. Open the
  theorem to check its hypotheses, direction and scope. Different statements in
  the same box can have different inputs. The per-theorem matches appear under
  each Lean statement and in the output of audit.js.
* The map displays every direct input by default. Each listed Lean declaration
  gives its source, elaborated type including section parameters, and the
  project definitions named in its inputs. Green requires a checked path to
  the named sources with no extra inputs on any mapped branch.
* [axioms.txt](../axioms.txt) gives the numbered predicates, A1 through A26.
  [SourceNode](FromAxioms/SourceNode.lean) defines the operational sources,
  and [PhysicalSources](FromAxioms/PhysicalSources.lean) defines the other eight.
  These are predicates. Their scope is the experiment supplied to a theorem.
* [SourceReconstruction](FromAxioms/SourceReconstruction.lean) proves
  `Reconstruction.quantum_theory` with explicit hypotheses for the sector,
  control paths, test closure, calibration and laboratory model. The lower
  reconstruction lemmas also apply to models that supply exact data.
  [MeasurementMixtures](FromAxioms/MeasurementMixtures.lean) and
  [TestExtension](FromAxioms/TestExtension.lean) derive the two test operations.
* Each map assumption has an entry in [todo.txt](../todo.txt). Status uses
  one column per distinct input, even if several tasks share it.
  [PhysicalConsequences](FromAxioms/PhysicalConsequences.lean) distinguishes
  the static signal from the assumptions used to infer universal coupling.

## Updating the map and research list

Give each new physical claim a stable MapID in the relevant map data file.
Use a descriptive ID with hyphens. The `given-` prefix identifies an assumption.
The [ID changes](../map/ID-changes.md) list the former and current IDs.
Use the current ID in todo.txt, dependencies, and links. [ids.js](../map/ids.js)
keeps supported bookmarks working. The status generator reads prior ID changes
from Git to preserve the dates of first proofs when a redirect is retired.
Place each result, assumption or citation once in [branches.js](../map/branches.js).
Each subject has five landmarks and a list of further results. Use `d` for
proof dependencies and `related` for useful reading links. The theorem explorer
includes every indexed theorem and lemma, even those outside the map.

List the physical premises of each proof, including alternative proofs.
For a matched premise, `via` can pin both the input definition and the
theorem that takes it as a hypothesis. The dependency check rejects uses of
a mapped assumption missing from the result's ancestry. Inspect the Lean
type and any bundled model fields when deciding whether a newly introduced
physical input needs a separate box.

[todo.txt](../todo.txt) has four sections.

* **Critical Path** selects established results from Other Solved in
  prerequisite order. End each task with an indented `→` followed by
  comma-separated IDs from Unsolved. These links identify research
  goals and carry no claim that solving the task resolves them.
* **Assumptions** groups work under each `given-` ID. Rank inputs by the
  number of distinct Critical Path results they affect, including alternate
  routes. Break ties by the number of results requiring them on every
  route across the map, then by reach on other routes. Keep prerequisites
  first within each group.
* **Other Solved** ranks established results by their expected usefulness
  for the open questions. Prioritize direct connections, especially finite
  quantum systems and AdS/CFT. For close calls, favor tasks with more of the
  proof already in Lean.
* **Unsolved** lists research questions. Each question has its own map box.

Keep these four section headings, with no subject headings. Put the
MapID on its own line and indent the description by two spaces. Proof tasks
may share a MapID. When moving a question into Other Solved, preserve its ID
and register its related result, Lean target and bookmarks in `proofTargets`
in [ids.js](../map/ids.js).
For each research question use its permanent ID in todo.txt and define the same
ID once in [research.js](../map/research.js). Specify the title, map labels,
related results and the definition name in [UnsolvedTargets.lean](UnsolvedTargets.lean).
The map reads the full problem from todo.txt. Keep older topic bookmarks in
`MAP_TOPICS`. Research links never supply a premise to a proof.

After editing todo.txt, regenerate both `map/status-data.js` and
`map/catalogue-data.js` with `node map/tools/status.js`. Run the catalogue
and ledger tests to compare the generated entries with the source.
