#!/usr/bin/env python3
"""Bundle the Lean sources into one JSON file for the page's viewer, and print the counts."""
import json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, 'lean')
OUT = os.path.join(os.environ.get('SITE', ROOT), 'info', 'lean-sources.json')

# (file key, tab label, path relative to the Lean project)
ORDER = [
    ('Setting', 'Stage · Setting', 'FromAxioms/Setting.lean'),
    ('Symmetries', 'Stage · Symmetries', 'FromAxioms/Symmetries.lean'),
    ('Reversible', '1 · Reversible', 'FromAxioms/Reversible.lean'),
    ('Averaging', '2 · Averaging', 'FromAxioms/Averaging.lean'),
    ('Ball', '2 · Ball', 'FromAxioms/Ball.lean'),
    ('BallFromSymmetry', '2 · BallFromSymmetry', 'FromAxioms/BallFromSymmetry.lean'),
    ('BitAxioms', '2 · BitAxioms', 'FromAxioms/BitAxioms.lean'),
    ('Counting', '3 · Counting', 'FromAxioms/Counting.lean'),
    ('Composite', '3, 5 · Composite', 'FromAxioms/Composite.lean'),
    ('AffineBit', '2, 3 · AffineBit', 'FromAxioms/AffineBit.lean'),
    ('StateCount', '3 · StateCount', 'FromAxioms/StateCount.lean'),
    ('ThreeDimensions', '3 · ThreeDimensions', 'FromAxioms/ThreeDimensions.lean'),
    ('TwoBits', '3 · TwoBits', 'FromAxioms/TwoBits.lean'),
    ('Turns', '3 · Turns', 'FromAxioms/Turns.lean'),
    ('SphereThree', '3 · SphereThree', 'FromAxioms/SphereThree.lean'),
    ('G2Form', '3 · G2Form', 'FromAxioms/G2Form.lean'),
    ('SphereGroups', '3 · SphereGroups', 'FromAxioms/SphereGroups.lean'),
    ('Exceptional', '3 · Exceptional', 'FromAxioms/Exceptional.lean'),
    ('SphereCases', '3 · SphereCases', 'FromAxioms/SphereCases.lean'),
    ('SphereWeights', '3 · SphereWeights', 'FromAxioms/SphereWeights.lean'),
    ('SphereFrame', '3 · SphereFrame', 'FromAxioms/SphereFrame.lean'),
    ('SphereLie', '3 · SphereLie', 'FromAxioms/SphereLie.lean'),
    ('SphereCartan', '3 · SphereCartan', 'FromAxioms/SphereCartan.lean'),
    ('SphereEigen', '3 · SphereEigen', 'FromAxioms/SphereEigen.lean'),
    ('SphereStrings', '3 · SphereStrings', 'FromAxioms/SphereStrings.lean'),
    ('SphereSpectrum', '3 · SphereSpectrum', 'FromAxioms/SphereSpectrum.lean'),
    ('SphereHexagon', '3 · SphereHexagon', 'FromAxioms/SphereHexagon.lean'),
    ('SphereRecovery', '3 · SphereRecovery', 'FromAxioms/SphereRecovery.lean'),
    ('CountedTurns', '3 · CountedTurns', 'FromAxioms/CountedTurns.lean'),
    ('Spread', '3 · Spread', 'FromAxioms/Spread.lean'),
    ('BitChart', '3, 4 · BitChart', 'FromAxioms/BitChart.lean'),
    ('SharedBall', '3 · SharedBall', 'FromAxioms/SharedBall.lean'),
    ('BitCoords', '3, 4 · BitCoords', 'FromAxioms/BitCoords.lean'),
    ('CountFaces', '3, 4 · CountFaces', 'FromAxioms/CountFaces.lean'),
    ('PairTables', '3, 4 · PairTables', 'FromAxioms/PairTables.lean'),
    ('QubitFromModel', '3, 4 · QubitFromModel', 'FromAxioms/QubitFromModel.lean'),
    ('QuantumReadings', '3, 4 · QuantumReadings', 'FromAxioms/QuantumReadings.lean'),
    ('QuantumSystems', '3, 4 · QuantumSystems', 'FromAxioms/QuantumSystems.lean'),
    ('QubitFromPairs', '3, 4 · QubitFromPairs', 'FromAxioms/QubitFromPairs.lean'),
    ('Qubit', '4 · Qubit', 'FromAxioms/Qubit.lean'),
    ('Continuity', '4 · Continuity', 'FromAxioms/Continuity.lean'),
    ('Evolution', '4 · Evolution', 'FromAxioms/Evolution.lean'),
    ('Capacity', '4, 5 · Capacity', 'FromAxioms/Capacity.lean'),
    ('Shannon', '4 · Shannon', 'FromAxioms/Shannon.lean'),
    ('Bell', '5 · Bell', 'FromAxioms/Bell.lean'),
    ('Locc', '5 · Locc', 'FromAxioms/Locc.lean'),
    ('Universal', '4, 5 · Universal', 'FromAxioms/Universal.lean'),
    ('QuantumCone', '3 · QuantumCone', 'FromAxioms/QuantumCone.lean'),
    ('Products', '3 · Products', 'FromAxioms/Products.lean'),
    ('TestCones', '3 · TestCones', 'FromAxioms/TestCones.lean'),
    ('NoisyTests', '3 · NoisyTests', 'FromAxioms/NoisyTests.lean'),
    ('FiniteMixtures', '3 · FiniteMixtures', 'FromAxioms/FiniteMixtures.lean'),
    ('Apart', '3 · Apart', 'FromAxioms/Apart.lean'),
    ('PairPauli', '5 · PairPauli', 'FromAxioms/PairPauli.lean'),
    ('PairLocal', '5 · PairLocal', 'FromAxioms/PairLocal.lean'),
    ('PairLength', '5 · PairLength', 'FromAxioms/PairLength.lean'),
    ('PairStates', '5 · PairStates', 'FromAxioms/PairStates.lean'),
    ('PairCenter', '5 · PairCenter', 'FromAxioms/PairCenter.lean'),
    ('SwapCnot', '5 · SwapCnot', 'FromAxioms/SwapCnot.lean'),
    ('PairFromModel', '5 · PairFromModel', 'FromAxioms/PairFromModel.lean'),
    ('QuantumChanges', '5 · QuantumChanges', 'FromAxioms/QuantumChanges.lean'),
    ('TwoQubitGroup', '4, 5 · TwoQubitGroup', 'FromAxioms/TwoQubitGroup.lean'),
    ('StateAutomorphisms', '4, 5 · StateAutomorphisms', 'FromAxioms/StateAutomorphisms.lean'),
    ('KadisonWigner', '4, 5 · KadisonWigner', 'FromAxioms/KadisonWigner.lean'),
    ('PairWigner', '4, 5 · PairWigner', 'FromAxioms/PairWigner.lean'),
    ('UnitaryActions', '4, 5 · UnitaryActions', 'FromAxioms/UnitaryActions.lean'),
    ('PairGates', '4, 5 · PairGates', 'FromAxioms/PairGates.lean'),
    ('PairGroup', '4, 5 · PairGroup', 'FromAxioms/PairGroup.lean'),
    ('ManyBitPauli', '4, 5 · ManyBitPauli', 'FromAxioms/ManyBitPauli.lean'),
    ('GroupFromGenerators', '4, 5 · GroupFromGenerators', 'FromAxioms/GroupFromGenerators.lean'),
    ('ManyQubitGroup', '4, 5 · ManyQubitGroup', 'FromAxioms/ManyQubitGroup.lean'),
    ('RegisterPair', '4, 5 · RegisterPair', 'FromAxioms/RegisterPair.lean'),
    ('ManyBits', '4, 5 · ManyBits', 'FromAxioms/ManyBits.lean'),
    ('StateEffects', '4, 5 · StateEffects', 'FromAxioms/StateEffects.lean'),
    ('LevelFace', '4, 5 · LevelFace', 'FromAxioms/LevelFace.lean'),
    ('AnyLevels', '4, 5 · AnyLevels', 'FromAxioms/AnyLevels.lean'),
    ('ManyTables', '4, 5 · ManyTables', 'FromAxioms/ManyTables.lean'),
    ('ChartOrientation', '4, 5 · ChartOrientation', 'FromAxioms/ChartOrientation.lean'),
    ('TableLocality', '4, 5 · TableLocality', 'FromAxioms/TableLocality.lean'),
    ('ModelOperations', '4, 5 · ModelOperations', 'FromAxioms/ModelOperations.lean'),
    ('LevelIdentification', '4, 5 · LevelIdentification', 'FromAxioms/LevelIdentification.lean'),
    ('RegisterModel', '4, 5 · RegisterModel', 'FromAxioms/RegisterModel.lean'),
    ('QuantumTheory', '4, 5 · QuantumTheory', 'FromAxioms/QuantumTheory.lean'),
    ('QuantumOperations', '4, 5 · QuantumOperations', 'FromAxioms/QuantumOperations.lean'),
    ('QuantumFaces', '4, 5 · QuantumFaces', 'FromAxioms/QuantumFaces.lean'),
    ('QuantumPairExample', '4, 5 · QuantumPairExample', 'FromAxioms/QuantumPairExample.lean'),
    ('RegisterLocality', '4, 5 · RegisterLocality', 'FromAxioms/RegisterLocality.lean'),
    ('QuantumExample', '4, 5 · QuantumExample', 'FromAxioms/QuantumExample.lean'),
    ('QuantumConsequences', '4, 5 · QuantumConsequences', 'FromAxioms/QuantumConsequences.lean'),
    ('Entanglement', '5 · Entanglement', 'FromAxioms/Entanglement.lean'),
    ('StrongSubadditivity', '5 · Strong subadditivity', 'FromAxioms/StrongSubadditivity.lean'),
    ('Measurement', '5 · Measurement', 'FromAxioms/Measurement.lean'),
    ('PartOnePremises', '1 to 4 · PartOnePremises', 'FromAxioms/PartOnePremises.lean'),
    ('Relativity', '6 · Relativity', 'FromAxioms/Relativity.lean'),
    ('FrameLines', '6 · FrameLines', 'FromAxioms/FrameLines.lean'),
    ('SignalFrames', '6 · SignalFrames', 'FromAxioms/SignalFrames.lean'),
    ('CausalCone', '6 · CausalCone', 'FromAxioms/CausalCone.lean'),
    ('CausalAffine', '6 · CausalAffine', 'FromAxioms/CausalAffine.lean'),
    ('CausalLorentz', '6 · CausalLorentz', 'FromAxioms/CausalLorentz.lean'),
    ('Causality', '6 · Causality', 'FromAxioms/Causality.lean'),
    ('CausalFrames', '6 · CausalFrames', 'FromAxioms/CausalFrames.lean'),
    ('Spin', '7 · Spin', 'FromAxioms/Spin.lean'),
    ('Wigner', '7 · Wigner', 'FromAxioms/Wigner.lean'),
    ('Helicity', '7 · Helicity', 'FromAxioms/Helicity.lean'),
    ('Exchange', '8 · Exchange', 'FromAxioms/Exchange.lean'),
    ('SpinStatistics', '8 · SpinStatistics', 'FromAxioms/SpinStatistics.lean'),
    ('Forces', '9 · Forces', 'FromAxioms/Forces.lean'),
    ('HigherSpin', '9 · HigherSpin', 'FromAxioms/HigherSpin.lean'),
    ('Gauge', '9 · Gauge', 'FromAxioms/Gauge.lean'),
    ('Soft', '9 · Soft', 'FromAxioms/Soft.lean'),
    ('Reciprocity', '9 · Reciprocity', 'FromAxioms/Reciprocity.lean'),
    ('Curvature', '9 · Curvature', 'FromAxioms/Curvature.lean'),
    ('Maxwell', '9 · Maxwell', 'FromAxioms/Maxwell.lean'),
    ('Charges', '10 · Charges', 'FromAxioms/Charges.lean'),
    ('Scales', '11 · Scales', 'FromAxioms/Scales.lean'),
    ('DerivativeExpansion', '11 · DerivativeExpansion', 'FromAxioms/DerivativeExpansion.lean'),
    ('Uncertainty', 'Edge · Uncertainty', 'FromAxioms/Uncertainty.lean'),
    ('CanonicalPair', 'Edge · CanonicalPair', 'FromAxioms/CanonicalPair.lean'),
    ('Edge', 'Edge · Edge', 'FromAxioms/Edge.lean'),
    ('SmallestLength', 'Edge · SmallestLength', 'FromAxioms/SmallestLength.lean'),
    ('Horizon', 'Edge · Horizon', 'FromAxioms/Horizon.lean'),
    ('Raychaudhuri', 'Edge · Raychaudhuri', 'FromAxioms/Raychaudhuri.lean'),
    ('Unruh', 'Edge · Unruh', 'FromAxioms/Unruh.lean'),
    ('Schwarzschild', 'Edge · Schwarzschild', 'FromAxioms/Schwarzschild.lean'),
    ('Thermal', 'Edge · Thermal', 'FromAxioms/Thermal.lean'),
    ('Landauer', 'Edge · Landauer', 'FromAxioms/Landauer.lean'),
    ('QED', '8, 9 · QED', 'FromAxioms/QED.lean'),
    ('Holography', 'Edge · Holography', 'FromAxioms/Holography.lean'),
    ('LightSheets', 'Edge · LightSheets', 'FromAxioms/LightSheets.lean'),
    ('Bekenstein', 'Edge · Bekenstein', 'FromAxioms/Bekenstein.lean'),
    ('AreaCapacity', 'Edge · AreaCapacity', 'FromAxioms/AreaCapacity.lean'),
    ('Connections', 'Across steps · Connections', 'FromAxioms/Connections.lean'),
    ('Links', 'Across steps · Links', 'FromAxioms/Links.lean'),
    ('GravityLinks', 'Across steps · GravityLinks', 'FromAxioms/GravityLinks.lean'),
    ('FieldLinks', 'Across steps · FieldLinks', 'FromAxioms/FieldLinks.lean'),
    ('PremiseLinks', 'Across steps · PremiseLinks', 'FromAxioms/PremiseLinks.lean'),
    ('AntiDeSitter', 'Edge · AntiDeSitter', 'FromAxioms/AntiDeSitter.lean'),
    ('AdSScalar', 'Edge · AdSScalar', 'FromAxioms/AdSScalar.lean'),
    ('BTZ', 'Edge · BTZ', 'FromAxioms/BTZ.lean'),
    ('AdSGravity', 'Edge · AdSGravity', 'FromAxioms/AdSGravity.lean'),
    ('AdSBoundary', 'Edge · AdSBoundary', 'FromAxioms/AdSBoundary.lean'),
    ('AdSStress', 'Edge · AdSStress', 'FromAxioms/AdSStress.lean'),
    ('AdSSymmetry', 'Edge · AdSSymmetry', 'FromAxioms/AdSSymmetry.lean'),
    ('AdSKilling', 'Edge · AdSKilling', 'FromAxioms/AdSKilling.lean'),
    ('QuantumField', '8 · QuantumField', 'FromAxioms/QuantumField.lean'),
    ('Schrodinger3', '4, 8 · Schrodinger3', 'FromAxioms/Schrodinger3.lean'),
    ('WavePackets', '4, 8 · WavePackets', 'FromAxioms/WavePackets.lean'),
    ('ModeCount', '8 · ModeCount', 'FromAxioms/ModeCount.lean'),
    ('QEDGauge', '9 · QEDGauge', 'FromAxioms/QEDGauge.lean'),
    ('QEDScattering', '9 · QEDScattering', 'FromAxioms/QEDScattering.lean'),
    ('QEDCoulomb', '9 · QEDCoulomb', 'FromAxioms/QEDCoulomb.lean'),
    ('QEDMagnetic', '9 · QEDMagnetic', 'FromAxioms/QEDMagnetic.lean'),
    ('Root', 'FromAxioms.lean', 'FromAxioms.lean'),
    ('Audit', 'Audit.lean', 'Audit.lean'),
    ('Lakefile', 'lakefile.toml', 'lakefile.toml'),
    ('Toolchain', 'lean-toolchain', 'lean-toolchain'),
]

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma)\s+(\S+)', re.M)
recs, n_thm, n_lines, n_files, missing = [], 0, 0, 0, []
for key, label, rel in ORDER:
    path = os.path.join(LEAN, rel)
    if not os.path.exists(path):
        missing.append(rel)
        continue
    text = open(path, encoding='utf-8').read().rstrip('\n')
    lines = text.count('\n') + 1
    if rel.startswith('FromAxioms/'):
        n_files += 1
        n_lines += lines
        n_thm += len(DECL.findall(re.sub(r'/-.*?-/', '', text, flags=re.S)))   # comments do not count
    recs.append({'file': key, 'label': label, 'path': rel, 'lines': lines, 'text': text})

with open(OUT, 'w', encoding='utf-8') as f:
    f.write('[\n' + ',\n'.join(json.dumps(r, ensure_ascii=False) for r in recs) + '\n]\n')

print(f'files {n_files}  lines {n_lines}  theorems+lemmas {n_thm}  bundle {os.path.getsize(OUT)} bytes')
if missing:
    print('missing:', ', '.join(missing))
# names available to the page's reference buttons
if len(sys.argv) > 1 and sys.argv[1] == '--names':
    for r in recs:
        names = re.findall(r'^(?:private |protected |noncomputable )*(?:theorem|lemma|def|structure|abbrev)\s+(\S+)', r['text'], re.M)
        print(r['file'], ' '.join(names))
