import FromAxioms.TwoQubitPPT
import FromAxioms.SchmidtProtocol
import FromAxioms.SpinCHSH
import FromAxioms.PointerDilation
import FromAxioms.OrbitalFilling
import FromAxioms.CoulombStability
import FromAxioms.HartreeFock
import FromAxioms.BCSPairing
import FromAxioms.GrandCanonical
import FromAxioms.ContinuumGas
import FromAxioms.TimelikeFocusing
import FromAxioms.NormalDeviation
import FromAxioms.TrappedFront
import FromAxioms.HomologyCuts
import FromAxioms.BTZInterval
import FromAxioms.IslandTransition
import FromAxioms.ConfinedFilling
import FromAxioms.ContinuumSlater
import FromAxioms.SchrodingerTrap
import FromAxioms.PhotonModes
import FromAxioms.BoseCondensate
import FromAxioms.PenroseSplitting
import FromAxioms.RegularHorizon
import FromAxioms.NullEntropy
import FromAxioms.IntervalReplica
import FromAxioms.ContinuumCuts
import FromAxioms.GroundFilter
import FromAxioms.SpinClustering
import FromAxioms.AchronalRay
import FromAxioms.PenroseFlow
import FromAxioms.GeometricCuts
import FromAxioms.HorizonArea
import FromAxioms.NormalizedReplica
import FromAxioms.CauchyDiamonds
import FromAxioms.FrontGenerators
import FromAxioms.NormalCoordinates
import FromAxioms.PenroseVariation
import FromAxioms.AnnulusDuality
import FromAxioms.AnnulusInterval
import FromAxioms.ModularCut
import FromAxioms.LocalNullEntropy
import FromAxioms.NullKernelSum
import FromAxioms.ReplicaRemainder
import FromAxioms.OperatorSmearing
import FromAxioms.CutBalance
import FromAxioms.MidpointNullCut
import FromAxioms.NullCutApproximation
import FromAxioms.NullAlgebraGraphs
import FromAxioms.BoundedCutApproximation
import FromAxioms.FiniteCutReduction

/-!
# Critical Path proof audit

The open derivations are listed in todo.txt. Each declaration below can
be inspected independently of the other theorem groups.

## null-geodesic-focusing

* NormalDeviation and TimelikeFocusing give the timelike Raychaudhuri
  equation and the focusing deadline in a parallel frame.
* HorizonCuts.area_theorem constructs the transported cut maps and area
  measures for a smooth complete generator flow. It uses local inverse
  flows, a parallel orthonormal screen, the connection identities and
  null convergence. It includes entering generators and infinite areas.
  This argument does not need an index bound or a metric expansion.
* Tube.index derives the nonnegative index from achronality and the
  adapted metric expansion. The Wronskian and index arguments exclude
  earlier focal points. horizon_area includes entering generators.
* CausalPatches.Section.diamond derives compact causal diamonds from
  the two crossing properties of an acausal Cauchy surface, continuous
  causal paths and compact local links. Section.closed proves that the
  full causal relation is closed, even for paths that leave a chart.
* NullVariation.Atlas.steps derives the normal and corner properties
  from the first variation in causally convex normal coordinates.
  The frame supplies the local logarithm, geodesic uniqueness on
  the normal axes and differentiable families with fixed endpoint.
* NullVariation.Atlas.penrose gives a future normal whose affine
  lifetime is at most 2/|θ₀|. It uses maximal affine domains, the
  local atlas above and smooth two-parameter variations on existing
  compact segments, with the metric and connection identities of a
  parallel null frame. It derives the timelike perturbation and
  deadline without assuming a rescaled metric expansion, Jacobi
  equation, Cauchy time or complete flow.
* Steps.penrose uses the given Cauchy section directly. If the front
  were compact, the causal future of the source and the causal past
  of the front would cover spacetime. Their intersections with the
  section are contained in compact sets. This route avoids any global
  time function or timelike flow.
* TimedFlow.incomplete starts with compact causal diamonds, a Cauchy
  time function, a complete timelike flow, local normal and corner
  properties, adapted charts and the screen equations. It derives the
  closed causal relation, splitting, generation of the boundary and
  Penrose contradiction.
* CutEntropy.Energy.add gives the energy identity for commuting
  unitaries that still commute after a positive translation on one
  side. Energy.spectral uses only an absolute first moment.
  Motion.balance derives the entropy sum rule from affine covariance
  and the two complementary cocycles, through weak scalar derivatives.
* Motion.Regular.midpoint uses locality, data processing and
  complementary cocycles with finite first moments on each side.
  CutEntropy.approximated_qnec passes this bound to the local density
  without entropy derivatives on approximating states. It suffices to
  approximate from above at the earliest cut and from below at the
  middle cut and for the total entropy drop. The limiting state must
  have the local vacuum boost and the regular second variation below.
* CutEntropy.Graphs.approximate derives the two lower estimates
  from convergence in state, an integral representation and dense
  continuous sections in both the scaled graph and its orthogonal
  complement. Only the earliest entropy needs separate control from
  above. The proof uses positivity of the integrand of the drop.
* RelativeGraph.system constructs these graph data from nested
  complementary star algebras and a vacuum cyclic on both sides.
  Orthogonality of the two operator families follows from commutation.
  A projection on the two-vector orbit shows that their spans together
  are dense. Cyclicity of the varying state is unnecessary.
* RelativeGraph.bounded proves entropy recovery from convergence of
  vectors prepared by uniformly bounded operators in the earliest
  complementary algebra. A single graph test gives a C/(1+r)² bound.
  The proof includes integrability for all three cuts and the limit,
  using Lebesgue measure on positive spectral parameters.
* RelativeGraph.finite_recovery removes the uniform bound for nested
  von Neumann algebras. Starting from finite relative entropy at a
  single cut, truncation in the algebra gives a sequence converging
  in norm and in entropy at that cut and every later cut. A second
  test at √r bounds all spectral integrands by an integrable function
  of the original state. RelativeGraph.finite_reduction reduces the
  midpoint argument to vectors prepared by individual bounded
  operators. Regular cocycles for those vectors still need proof.
* CutEntropy.Cut.bound proves the finite-patch entropy bound from
  regular modular data. These include the resolvent representation
  and its two spectral identities, complementary modular logarithms,
  affine covariance, data processing, cocycle purifications and the
  local vacuum boost. The proof derives a supporting line for the
  relative entropy at the cut.
* CutEntropy.qnec passes to the area density for continuous local
  stress and entropy densities. An integrable function of transverse
  separation must dominate the off-diagonal kernel. The kernel can
  be unbounded and the patches can have arbitrary shrinking shapes.
  Constructing this modular and variation data for the free scalar
  remains open.
* NullEntropy.summable_kernel proves absolute convergence for a
  trace-class auxiliary density with reflection and an integrable
  radial bound on the Fourier-mode row norms.
* NullEntropy.operator_bound handles operator-valued smearings
  integrable in norm over radius and angle. Adjoint reflection gives
  the entry symmetry and Bessel's inequality controls every finite
  row. The resulting bound allows an infinite auxiliary space.
* NullEntropy.amplitude_bound derives the o(A) estimate from an
  even response in the one-particle amplitude with the specified
  Hessian at zero. Identifying that Hessian is a field-theory input.
* NullEntropy proves the replica kernel sign and null entropy inequality
  given the free scalar expansion with a subleading remainder.

## ads-interval-entropy

* HomologyCuts proves strong subadditivity and monogamy for arbitrary
  boundary regions in finite cells and with a two-point area regulator.
  SurfaceCuts proves both for geometric interface area. It uses a common
  surface measure, local volume fractions zero, one half or one almost
  everywhere, and admissible homology regions closed under regrouping.
  The sampling formula for area follows from those density conditions.
* Annulus.Spectrum.replica identifies the limit of the trace powers
  with the von Neumann entropy of the open-channel spectrum.
  Channels.scaling uses open/closed annulus duality, the cylinder
  stress transformation and convergent spectral sums. The excitation
  correction and its width-weighted derivative vanish, leaving the
  log of the vacuum boundary overlap.
* Annulus.Channels.interval_replica uses the annulus spectrum for
  the regulated interval. The two cutoff circles pass through the
  points at physical distance ε from the ends. The plane and thermal
  widths include the finite-cutoff displacement. The subtracted
  entropies agree with the AdS and BTZ lengths divided by 4G up to
  errors tending to zero.
* The twist-field argument uses integer replica input, the Ward identity and
  endpoint covariance. It includes the continuation, the thermal and
  vacuum limits and the regulated geodesic comparison. IntegerData
  concerns the normalized universal factor. ReplicaCutoff.no_trace
  rules out its exact realization by trace powers at fixed cutoff for
  positive central charge and span greater than the cutoff. The slope
  of a log normalization shifts entropy and cancels in differences
  when it is common to both intervals.
* IslandTransition proves the turnover of entropy in the two-saddle
  evaporating model defined there.
* SpinSpectral.clustering proves exponential decay for a gapped finite
  interaction graph in an energy basis. Uniform decay across chain sizes
  uses a common bound on the interaction strengths and neighbor counts.
  SchmidtArea.area gives the interval bound given a suitable filter.
* SpinInterval.area_law in the separate area-law/IntervalArea.lean
  audit proves a uniform interval bound directly from a finite range,
  a common upper bound on local dimensions, a uniform interaction
  norm bound per support, uniqueness and a positive gap. The proof
  uses QICLean's nested filter estimate. Its pinned Lean toolchain
  and check command are in area-law/README.md.
-/
#print axioms FromAxioms.WernerPair.separable_ppt
#print axioms FromAxioms.WernerPair.separable_iff
#print axioms FromAxioms.WernerPair.ppt_iff_separable
#print axioms FromAxioms.PPT.iff_separable
#print axioms FromAxioms.SchmidtProtocol.nielsen
#print axioms FromAxioms.SchmidtProtocol.two_level
#print axioms FromAxioms.SpinCHSH.sharp
#print axioms FromAxioms.SpinCHSH.maximum
#print axioms FromAxioms.SpinCHSH.no_violation
#print axioms FromAxioms.PointerDilation.instrument
#print axioms FromAxioms.PointerDilation.naimark
#print axioms FromAxioms.OrbitalFilling.multiplicity
#print axioms FromAxioms.OrbitalFilling.expectation
#print axioms FromAxioms.OrbitalFilling.ground
#print axioms FromAxioms.CoulombStability.stability
#print axioms FromAxioms.SlaterEnergy.direct_exchange
#print axioms FromAxioms.SlaterEnergy.hartree_fock
#print axioms FromAxioms.SlaterEnergy.equations
#print axioms FromAxioms.Pairing.zero_equation
#print axioms FromAxioms.Pairing.correction_integral
#print axioms FromAxioms.Pairing.euler
#print axioms FromAxioms.Pairing.thermal_limit
#print axioms FromAxioms.Pairing.solve
#print axioms FromAxioms.Pairing.critical_equation
#print axioms FromAxioms.Pairing.positive_solutions
#print axioms FromAxioms.Pairing.weak_coupling
#print axioms FromAxioms.GrandCanonical.ground_mode
#print axioms FromAxioms.GrandCanonical.boson
#print axioms FromAxioms.GrandCanonical.fermion
#print axioms FromAxioms.BoseIntegral.integral
#print axioms FromAxioms.BoseIntegral.integrable_iff
#print axioms FromAxioms.ContinuumGas.planck
#print axioms FromAxioms.ContinuumGas.density
#print axioms FromAxioms.ContinuumGas.angular
#print axioms FromAxioms.ContinuumGas.critical
#print axioms FromAxioms.ContinuumGas.dimension
#print axioms FromAxioms.ContinuumGas.condensate
#print axioms FromAxioms.TimelikeFocusing.focal_point
#print axioms FromAxioms.NormalDeviation.trace_ricci
#print axioms FromAxioms.NormalDeviation.deviation
#print axioms FromAxioms.HorizonCuts.focus
#print axioms FromAxioms.HorizonCuts.cuts
#print axioms FromAxioms.HorizonCuts.incomplete
#print axioms FromAxioms.HomologyCuts.finiteModel
#print axioms FromAxioms.HomologyCuts.strong_subadditivity
#print axioms FromAxioms.HomologyCuts.monogamy
#print axioms FromAxioms.ThermalInterval.replica
#print axioms FromAxioms.ThermalInterval.vacuum
#print axioms FromAxioms.ThermalInterval.metric
#print axioms FromAxioms.ThermalInterval.shortest
#print axioms FromAxioms.ThermalInterval.regulator
#print axioms FromAxioms.ThermalInterval.btz
#print axioms FromAxioms.IslandTransition.switch
#print axioms FromAxioms.IslandTransition.page_curve
#print axioms FromAxioms.ConfinedOrbitals.Trap.eigen
#print axioms FromAxioms.ConfinedOrbitals.Trap.spin_eigen
#print axioms FromAxioms.SlaterSector.complete
#print axioms FromAxioms.SlaterSector.parseval
#print axioms FromAxioms.SlaterSector.norm_complete
#print axioms FromAxioms.SlaterSector.disjoint
#print axioms FromAxioms.ConfinedOrbitals.Trap.determinant
#print axioms FromAxioms.ConfinedOrbitals.Trap.diagonalization
#print axioms FromAxioms.ConfinedOrbitals.Trap.minimum
#print axioms FromAxioms.CoulombKernel.direct
#print axioms FromAxioms.CoulombKernel.Orbitals.four_point
#print axioms FromAxioms.CoulombKernel.Orbitals.interaction
#print axioms FromAxioms.OrbitalVariation.variation
#print axioms FromAxioms.OrbitalVariation.equations
#print axioms FromAxioms.CoulombKernel.Orbitals.energy_eq
#print axioms FromAxioms.CoulombKernel.Orbitals.stationary_equations
#print axioms FromAxioms.LocalAverages.compare
#print axioms FromAxioms.LocalAverages.translation
#print axioms FromAxioms.LocalAverages.translate_average
#print axioms FromAxioms.LocalAverages.compact
#print axioms FromAxioms.LocalAverages.SchrodingerForm.equation
#print axioms FromAxioms.LocalAverages.SchrodingerForm.spin_spectrum
#print axioms FromAxioms.ModeLattice.cell_volume
#print axioms FromAxioms.ModeLattice.sum_eq
#print axioms FromAxioms.ModeLattice.limit
#print axioms FromAxioms.ModeLattice.Photon.continuum
#print axioms FromAxioms.ModeLattice.Photon.spectrum
#print axioms FromAxioms.ModeLattice.Photon.total
#print axioms FromAxioms.ModeLattice.Bose.dimension
#print axioms FromAxioms.ModeLattice.Bose.capacity
#print axioms FromAxioms.ModeLattice.Bose.saturation
#print axioms FromAxioms.ModeLattice.Bose.box_integral
#print axioms FromAxioms.ModeLattice.Bose.infrared
#print axioms FromAxioms.ModeLattice.Bose.condensate
#print axioms FromAxioms.ModeLattice.Bose.no_condensate
#print axioms FromAxioms.CauchyFront.Causality.closed_front
#print axioms FromAxioms.CauchyFront.Causality.present
#print axioms FromAxioms.CauchyFront.Causality.achronal
#print axioms FromAxioms.CauchyFront.Causality.projection
#print axioms FromAxioms.HorizonCuts.wronskian
#print axioms FromAxioms.HorizonCuts.twist_free
#print axioms FromAxioms.HorizonCuts.NormalRay.no_focal
#print axioms FromAxioms.CauchyFront.penrose
#print axioms FromAxioms.HorizonCuts.graph_area
#print axioms FromAxioms.HorizonCuts.FutureRegular.orientation
#print axioms FromAxioms.HorizonCuts.FutureRegular.compare
#print axioms FromAxioms.HorizonCuts.area_gain
#print axioms FromAxioms.NullEntropy.removable
#print axioms FromAxioms.NullEntropy.reflected
#print axioms FromAxioms.NullEntropy.square
#print axioms FromAxioms.NullEntropy.sign
#print axioms FromAxioms.NullEntropy.small_area
#print axioms FromAxioms.ReplicaAverages.mixture
#print axioms FromAxioms.ReplicaAverages.continuation
#print axioms FromAxioms.TwistWeights.uniformize
#print axioms FromAxioms.TwistWeights.Ward.weight
#print axioms FromAxioms.TwistWeights.Ward.plane
#print axioms FromAxioms.TwistWeights.Ward.cylinder
#print axioms FromAxioms.TwistWeights.spectral
#print axioms FromAxioms.TwistWeights.entropy_limit
#print axioms FromAxioms.HomologyCuts.aggregate
#print axioms FromAxioms.HomologyCuts.interfaces_of_limit
#print axioms FromAxioms.HomologyCuts.Regulated.interfaces
#print axioms FromAxioms.HomologyCuts.Regulated.strong_subadditivity
#print axioms FromAxioms.HomologyCuts.Regulated.monogamy
#print axioms FromAxioms.SchmidtArea.test_product
#print axioms FromAxioms.SchmidtArea.test_rank
#print axioms FromAxioms.SchmidtArea.ent_bound
#print axioms FromAxioms.SchmidtArea.image
#print axioms FromAxioms.SchmidtArea.area
#print axioms FromAxioms.LocalCommutator.Network.propagation
#print axioms FromAxioms.LocalCommutator.Network.cone
#print axioms FromAxioms.GaussianGap.derivative
#print axioms FromAxioms.GaussianGap.tail
#print axioms FromAxioms.GaussianGap.cluster
#print axioms FromAxioms.SpinSpectral.evolution
#print axioms FromAxioms.SpinSpectral.variation
#print axioms FromAxioms.SpinSpectral.signal_odd
#print axioms FromAxioms.SpinSpectral.clustering
#print axioms FromAxioms.HorizonCuts.primitive
#print axioms FromAxioms.HorizonCuts.negative_index
#print axioms FromAxioms.HorizonCuts.Tube.perturb
#print axioms FromAxioms.HorizonCuts.Tube.index
#print axioms FromAxioms.HorizonCuts.horizon_area
#print axioms FromAxioms.CauchyFront.penrose_of_charts
#print axioms FromAxioms.CauchyFront.Diamonds.closed
#print axioms FromAxioms.CauchyFront.TimedFlow.parameter_cont
#print axioms FromAxioms.CauchyFront.TimedFlow.twice
#print axioms FromAxioms.CauchyFront.TimedFlow.split
#print axioms FromAxioms.CauchyFront.LocalRays.generate
#print axioms FromAxioms.CauchyFront.TimedFlow.slice_preconnected
#print axioms FromAxioms.CauchyFront.TimedFlow.incomplete
#print axioms FromAxioms.HomologyCuts.pair_probability
#print axioms FromAxioms.HomologyCuts.surface_limit
#print axioms FromAxioms.HomologyCuts.surface_interfaces
#print axioms FromAxioms.HomologyCuts.SurfaceCuts.area_limit
#print axioms FromAxioms.HomologyCuts.SurfaceCuts.strong_subadditivity
#print axioms FromAxioms.HomologyCuts.SurfaceCuts.monogamy
#print axioms FromAxioms.HorizonCuts.SmoothFlow.transport
#print axioms FromAxioms.HorizonCuts.SmoothFlow.nonsingular
#print axioms FromAxioms.HorizonCuts.SmoothFlow.chart_diff
#print axioms FromAxioms.HorizonCuts.SmoothFlow.area_element
#print axioms FromAxioms.HorizonCuts.OpticalData.normal
#print axioms FromAxioms.HorizonCuts.OpticalData.deviation
#print axioms FromAxioms.HorizonCuts.OpticalData.compare
#print axioms FromAxioms.HorizonCuts.reference_area
#print axioms FromAxioms.HorizonCuts.area_theorem
#print axioms FromAxioms.HorizonCuts.nondecrease
#print axioms FromAxioms.ReplicaCutoff.gap
#print axioms FromAxioms.ReplicaCutoff.spacing
#print axioms FromAxioms.ReplicaCutoff.obstruction
#print axioms FromAxioms.ReplicaCutoff.no_trace
#print axioms FromAxioms.ReplicaCutoff.normalized
#print axioms FromAxioms.ReplicaCutoff.differences
#print axioms FromAxioms.ReplicaCutoff.scaling
#print axioms FromAxioms.CausalPatches.Patch.escape
#print axioms FromAxioms.CausalPatches.compact_past
#print axioms FromAxioms.CausalPatches.LocalLink.last_entry
#print axioms FromAxioms.CausalPatches.interpolate
#print axioms FromAxioms.CausalPatches.Crossing.ends
#print axioms FromAxioms.CausalPatches.Section.through
#print axioms FromAxioms.CausalPatches.Section.closed
#print axioms FromAxioms.CausalPatches.Section.diamond
#print axioms FromAxioms.CausalPatches.Section.cross_front
#print axioms FromAxioms.CausalPatches.Section.identity
#print axioms FromAxioms.CausalPatches.Section.compact_of_front
#print axioms FromAxioms.CausalPatches.incomplete_of_bound
#print axioms FromAxioms.CausalPatches.incomplete_of_rays
#print axioms FromAxioms.CausalPatches.Steps.generate
#print axioms FromAxioms.CausalPatches.Steps.penrose
#print axioms FromAxioms.NullVariation.Family.first
#print axioms FromAxioms.NullVariation.Frame.normal
#print axioms FromAxioms.NullVariation.Frame.corner
#print axioms FromAxioms.NullVariation.Atlas.steps
#print axioms FromAxioms.NullVariation.Coefficients.perturb
#print axioms FromAxioms.NullVariation.Variation.second
#print axioms FromAxioms.NullVariation.Variation.shortcut
#print axioms FromAxioms.NullVariation.deadline
#print axioms FromAxioms.NullVariation.Atlas.penrose
#print axioms FromAxioms.Annulus.Series.diff
#print axioms FromAxioms.Annulus.Series.decay_rate
#print axioms FromAxioms.Annulus.Spectrum.normalized
#print axioms FromAxioms.Annulus.Spectrum.trace_powers
#print axioms FromAxioms.Annulus.Spectrum.replica
#print axioms FromAxioms.Annulus.Channels.anomaly
#print axioms FromAxioms.Annulus.Channels.powers
#print axioms FromAxioms.Annulus.Channels.entropy
#print axioms FromAxioms.Annulus.Channels.scaling
#print axioms FromAxioms.Annulus.Endpoints.exact_width
#print axioms FromAxioms.Annulus.Endpoints.error
#print axioms FromAxioms.Annulus.Channels.interval_replica
#print axioms FromAxioms.Annulus.Channels.interval_powers
#print axioms FromAxioms.Annulus.Channels.thermal_entropy
#print axioms FromAxioms.Annulus.Channels.vacuum_entropy
#print axioms FromAxioms.Annulus.Channels.match_BTZ
#print axioms FromAxioms.Annulus.Channels.match_AdS
#print axioms FromAxioms.CutEntropy.slope
#print axioms FromAxioms.CutEntropy.Resolvent.estimate
#print axioms FromAxioms.CutEntropy.Purification.balance
#print axioms FromAxioms.CutEntropy.Purification.commutator
#print axioms FromAxioms.CutEntropy.Purification.upper
#print axioms FromAxioms.CutEntropy.support
#print axioms FromAxioms.CutEntropy.Cut.bound
#print axioms FromAxioms.CutEntropy.Patches.mean
#print axioms FromAxioms.CutEntropy.off_diagonal
#print axioms FromAxioms.CutEntropy.kernel_integrable
#print axioms FromAxioms.CutEntropy.variation_limit
#print axioms FromAxioms.CutEntropy.qnec
#print axioms FromAxioms.NullEntropy.kernel_bound
#print axioms FromAxioms.NullEntropy.row
#print axioms FromAxioms.NullEntropy.bounded_term
#print axioms FromAxioms.NullEntropy.summable_kernel
#print axioms FromAxioms.NullEntropy.even_zero
#print axioms FromAxioms.NullEntropy.remainder
#print axioms FromAxioms.NullEntropy.amplitude_bound
#print axioms FromAxioms.NullEntropy.entry_reflect
#print axioms FromAxioms.NullEntropy.mode_integrable
#print axioms FromAxioms.NullEntropy.mode_row
#print axioms FromAxioms.NullEntropy.operator_sum
#print axioms FromAxioms.NullEntropy.operator_bound
#print axioms FromAxioms.CutEntropy.Energy.square
#print axioms FromAxioms.CutEntropy.Energy.add
#print axioms FromAxioms.CutEntropy.Energy.product
#print axioms FromAxioms.CutEntropy.Energy.spectral
#print axioms FromAxioms.CutEntropy.Motion.scale_energy
#print axioms FromAxioms.CutEntropy.Motion.Cocycles.moment
#print axioms FromAxioms.CutEntropy.Motion.balance
#print axioms FromAxioms.CutEntropy.Motion.Pair.total
#print axioms FromAxioms.CutEntropy.Motion.Pair.compare
#print axioms FromAxioms.CutEntropy.Motion.Regular.midpoint
#print axioms FromAxioms.CutEntropy.midpoint_second
#print axioms FromAxioms.CutEntropy.Approximable.midpoint
#print axioms FromAxioms.CutEntropy.smooth_bound
#print axioms FromAxioms.CutEntropy.approximated_qnec
#print axioms FromAxioms.CutEntropy.Core.fixed
#print axioms FromAxioms.CutEntropy.Core.projection
#print axioms FromAxioms.CutEntropy.Core.evaluate
#print axioms FromAxioms.CutEntropy.projected_max
#print axioms FromAxioms.CutEntropy.Graphs.nonneg
#print axioms FromAxioms.CutEntropy.Graphs.decreasing
#print axioms FromAxioms.CutEntropy.Graphs.continuous
#print axioms FromAxioms.CutEntropy.Graphs.lower_drop
#print axioms FromAxioms.CutEntropy.Graphs.approximate
#print axioms FromAxioms.CutEntropy.generated_core
#print axioms FromAxioms.CutEntropy.complementary
#print axioms FromAxioms.RelativeGraph.block_commutes
#print axioms FromAxioms.RelativeGraph.block_sign
#print axioms FromAxioms.RelativeGraph.separate
#print axioms FromAxioms.RelativeGraph.total
#print axioms FromAxioms.RelativeGraph.cores
#print axioms FromAxioms.RelativeGraph.Cyclic.scaled
#print axioms FromAxioms.RelativeGraph.graph_mono
#print axioms FromAxioms.RelativeGraph.system
#print axioms FromAxioms.RelativeGraph.test_floor
#print axioms FromAxioms.RelativeGraph.deficit_le
#print axioms FromAxioms.RelativeGraph.integral_bound
#print axioms FromAxioms.RelativeGraph.spectral_continuity
#print axioms FromAxioms.RelativeGraph.recover
#print axioms FromAxioms.RelativeGraph.bounded
#print axioms FromAxioms.RelativeGraph.truncate_mem
#print axioms FromAxioms.RelativeGraph.truncate_norm
#print axioms FromAxioms.RelativeGraph.truncate_error
#print axioms FromAxioms.RelativeGraph.minimal
#print axioms FromAxioms.RelativeGraph.approx_loss
#print axioms FromAxioms.RelativeGraph.bounded_prep
#print axioms FromAxioms.RelativeGraph.res_identity
#print axioms FromAxioms.RelativeGraph.res_vanish
#print axioms FromAxioms.RelativeGraph.prepare_sequence
#print axioms FromAxioms.RelativeGraph.two_scales
#print axioms FromAxioms.RelativeGraph.domination
#print axioms FromAxioms.RelativeGraph.envelope_integrable
#print axioms FromAxioms.RelativeGraph.finite_recovery
#print axioms FromAxioms.RelativeGraph.finite_reduction
#print axioms FromAxioms.CutEntropy.Approximable.limit
