# Assumption proofs

This branch adds standalone Lean modules. The main branch owns the shared imports, TODO and generated map. Rows follow the proposed order of difficulty. A checked result proves the stated implication. Its remaining physical inputs are listed separately. Nothing in this table changes the nine axioms.

| Rank | MapID | Progress | Result | Remaining input or question |
|---:|---|---|---|---|
| 1 | `given-rays` | Checked | [MetricMotion.free_deviation](FromAxioms/MetricMotion.lean) gives the screen equation from stationary motion. [RayScreens.focusing_from_family](FromAxioms/RayScreens.lean) gives the initial focusing rate. [GeodesicVariation.jacobi](FromAxioms/GeodesicVariation.lean) handles arbitrary smooth charts. | A metric, a smooth family, the free action principle and a transported transverse screen. Identifying physical signals with these rays still needs dynamics. |
| 2 | `given-field` | On main | Free-field work is coordinated on the other branch. | Field content and mode construction. |
| 3 | `given-horizon-fields` | Partial | [VacuumModes](FromAxioms/VacuumModes.lean) proves convergence, the regulated two-point formula, its off-cone limit, strip analyticity and reversed order at finite regulator. [ThermalCriterion](FromAxioms/ThermalCriterion.lean) proves finite operator KMS iff Gibbs and the full mode distribution from pair weights. | Free scalar shell, mode normalization, the pair recurrence and identification of physical modes. Singular boundary distributions require further work. |
| 4 | `given-action` | Checked | [VariationalResponse](FromAxioms/VariationalResponse.lean) proves reciprocity iff an action generates the response, fixes the normalized action, derives shear momentum and energy, and excludes a conserved counterexample. | The physical response must have a scalar action with the specified source and time conventions. Conservation alone is insufficient. |
| 5 | `given-vertex` | On main | QED work is coordinated on the other branch. | Interaction and perturbation theory. |
| 6 | `given-slab` | Checked | [IsolatedSlab.width](FromAxioms/IsolatedSlab.lean) derives equal entropy from a conserved stream current and impermeable walls, and a common reversed bound from two independent focusing budgets. | A slab with unit null speed and regular sheets. The larger cost includes shear. Equality to rest mass requires additional physics. |
| 7 | `given-two-derivatives` | Model checked | [MassiveResponse](FromAxioms/MassiveResponse.lean) derives the series, coefficient bound and all finite remainders for Maxwell and gravity symbols coupled to a single massive pole. A conserved gauge-invariant example violates two-derivative scaling. | Choice of massive sector and scale. An exact cutoff does not follow from the spin-one tests. |
| 8 | `given-entropy-flow` | Model checked | [RadiationFlow](FromAxioms/RadiationFlow.lean) proves the gradient inequality for radiation, verifies a contracting beam with positive initial flux and proves the initial condition equivalent to the bound on short sheets. | Separate thermal and frequency gradient bounds. Example matches the null projection of stress. The short-sheet converse uses continuous flux times area. |
| 9 | `given-horizon-state` | Partial | [HorizonScaling](FromAxioms/HorizonScaling.lean) uses the geometric redshift, proves regular corrections disappear in the normalized limit, and derives the least imaginary period and temperature away from poles. | Accelerated scalar singular part, finite remainder and thermal reading. No derivation of the state from collapse. |
| 10 | `given-cardy` | In progress |  |  |
| 11 | `given-crossing` | Scratch | An abstract one-bit register fails both routes at one Planck area. | Tie the record to the physical sheet. |
| 12 | `given-capture` | Scratch | The same register satisfies the differential heat law. | Justify available transfers and area from the dynamics. |
| 13 | `given-local-heat` | Queued |  |  |
| 14 | `given-rt` | Queued |  |  |
| 15 | `given-ads-gravity` | Model choice |  | Selecting dimension and the sign of the cosmological constant. |
| 16 | `given-cast` | Empirical input |  | Which species and parameters occur. |
