"""Check the assumption guide against a TSV export from ProofIndex.lean.

Use the full graph or a complete import closure of the listed results.
Count dependencies through types and proof terms, including generated
helpers. These are upper bounds on the laws needed by the argument.
"""
import argparse
from pathlib import Path

from results import read_graph, records, source_references


REDUCTIONS = {
    "OperationalRegisters.gates_of_pure_readings": set(),
    "PairOmissions.extension_of_readout": {"A16", "A18", "A19"},
    "Axioms.A25.samples_nonnegative_of_tail": {"A25"},
    "SignalCalibration.causal_iff_certain": set(),
    "FieldCalibration.static_iff_light_general": set(),
    "FrameDetector.family_of_two_shifts": set(),
    "FrameDetector.sums_of_two_shifts": set(),
    "StateFromTests.separation_at_extreme": {"A10", "A11"},
    "StateFromTests.deterministic_reference": set(),
    "StateFromTests.cell_interval": set(),
    "StateFromTests.cell_width": set(),
    "StateFromTests.product_iff": set(),
    "StateFromTests.endpoints_injective": set(),
}

# These laws occur in the statement being proved, not as assumptions.
WITNESSES = {
    "independent_test_laws": {"A1", "A2", "A3", "A7", "A8"},
    "independent_binary_laws": {"A4", "A5", "A6", "A9", "A10", "A11"},
    "independent_control_laws": {"A12", "A13"},
    "independent_register_laws": {"A14"},
    "independent_omission_laws": {"A15", "A16", "A17", "A18", "A19"},
    "independent_local_laws": {"A20", "A21", "A22", "A23", "A24", "A25"},
}

# Each pair records references in argument types, then all references.
# Separate placement, exchange and routing to check each implication.
IDLE = {"A14"}
FACES = {"A15", "A16", "A17", "A18", "A19"}
APPARATUS = {f"A{i}" for i in [*range(3, 9), *range(12, 20)]}
REGISTERS = {
    "LocalExperiments.local_use_iff_pure": (set(), set()),
    "RegisterExchange.exchange_of_request": (set(), set()),
    "RegisterExtension.extendable_eq": (set(), set()),
    "RegisterExtension.access_iff_pure": (set(), set()),
    "RegisterExtension.idle_iff_of_swap_request": (set(), IDLE),
    "RegisterExtension.second_of_access": (IDLE, IDLE),
    "RegisterExtension.register_laws_iff": (set(), IDLE),
    "RegisterExtension.one_missing_width": (set(), set()),
    "RegisterWidths.one_missing_pair_width": (set(), IDLE),
    "Axioms.register_laws_with_tests": (set(), {"A1", "A2", "A3", "A7", "A8", "A14"}),
    "IdlePlacement.lift_to": (set(), set()),
    "IdlePlacement.partner_iff": (set(), set()),
    "IdlePlacement.lift_along": (set(), set()),
    "IdlePlacement.lift_pair": (set(), set()),
    "IdlePlacement.only_last_missing": (set(), set()),
    "IdlePlacement.routing_iff": (set(), set()),
    "PairCoordinates.base": (set(), set()),
    "Axioms.IdlePair.second": (IDLE, IDLE),
    "Reconstruction.local_representation": (IDLE, IDLE),
    "Axioms.idle_slots_iff": (set(), IDLE),
    "Axioms.WiderIdle.pair_access": (IDLE, IDLE),
    "Axioms.WiderIdle.implemented": (IDLE, IDLE),
    "Reconstruction.Apparatus.routed": (APPARATUS, APPARATUS),
    "Reconstruction.Apparatus.slots_iff": (APPARATUS, APPARATUS),
    "RegisterExtension.slots_iff": (set(), IDLE),
    "RegisterExtension.slots_access_iff": (set(), IDLE),
    "RegisterExtension.standard_slots": (set(), IDLE),
    "RegisterExtension.exact_iff_pair": ({"A16", "A19"}, {"A14", "A16", "A19"}),
    "RegisterExtension.missing_previous": (set(), IDLE),
    "RegisterExtension.identity_example": (set(), IDLE),
    "RegisterTransport.transport_iff": (set(), {"A13", "A14"}),
    "ControlDescent.exact_of_idle": (set(), set()),
    "RegisterDescent.exact_iff_registers": ({"A16", "A19"}, {"A14", "A16", "A19"}),
    "RegisterDescent.two_families": ({"A16", "A18", "A19"}, {"A16", "A18", "A19"}),
    "RegisterOmissions.bit_obstruction": ({"A16"}, FACES),
    "RegisterOmissions.no_finite": (set(), FACES),
    "RegisterOmissions.no_subspaces": (set(), FACES),
    "NestedOmissions.finite_of_exact": (set(), FACES - {"A17"}),
    "NestedOmissions.finite_of_maximal": (set(), FACES - {"A17"}),
    "NestedOmissions.finite_of_selected": ({"A16", "A18", "A19"}, FACES - {"A17"}),
    "ControlOrientation.motion": (set(), set()),
    "BitTurns.generate": (set(), set()),
    "UnitaryLifts.lift": (set(), set()),
    "BlockGeneration.generate": (set(), set()),
    "FaceGeneration.on_face": (set(), set()),
    "FaceGeneration.request": (set(), set()),
    "RayFactorization.factor": (set(), set()),
    "TwoOmissions.all_iff_swap": (set(), set()),
    "TwoOmissions.generate": (set(), set()),
    "ControlAscent.one_face": (set(), set()),
    "ControlAscent.FacesAt.step": (set(), set()),
    "ControlAscent.turns_to": (set(), set()),
    "ControlAscent.turns": (set(), set()),
    "RegisterAscent.bit_motion": ({"A13"}, {"A13"}),
    "RegisterAscent.of_exact": (set(), {"A18"}),
    "RegisterAscent.access": ({"A13", "A18"}, {"A13", "A18"}),
    "RegisterAscent.access_of_readout": ({"A13", "A16", "A18"}, {"A13", "A16", "A18"}),
    "RegisterAscent.exact_iff_append": (set(), {"A13", "A14", "A18"}),
    "RegisterAscent.exact_iff_cofinal": (set(), {"A13", "A14", "A18"}),
    "RegisterAscent.second": ({"A13", "A14", "A18"}, {"A13", "A14", "A18"}),
    "RegisterAscent.slots": ({"A13", "A14", "A18"}, {"A13", "A14", "A18"}),
    "RegisterAscent.restrictions": ({"A13", "A14", "A18"}, {"A13", "A14", "A15", "A16", "A18", "A19"}),
    "RegisterAscent.of_subspaces": (FACES, FACES),
}

RECONSTRUCTION = {
    "P1": "WiderIdle", "P3": "WiderIdle", "P5": "IdleSlots",
    "P6": "IdlePair", "P8": "IdlePair", "P9": "IdlePair", "P11": "IdleSlots",
}


# The selected theorem must actually use the indicated mathematical results.
EXTRACTED = {
    "P31": ({"A11"}, {"StateFromTests.deterministic_reference", "StateFromTests.product_iff",
                      "StateFromTests.cell_width", "StateFromTests.cell_interval"}),
    "P32": ({"A14"}, {"IdlePlacement.lift_to", "IdlePlacement.step_at", "IdlePlacement.along",
                      "IdlePlacement.partner_iff"}),
    "P33": ({"A13", "A18"}, {"ControlAscent.turns_to", "BitTurns.generate",
                             "TwoOmissions.generate", "TwoOmissions.all_iff_swap",
                             "FaceGeneration.request", "RayFactorization.factor"}),
}


def reachable(refs, start, stop=()):
    seen = set()
    pending = list(start)
    while pending:
        node = pending.pop()
        if node not in seen:
            seen.add(node)
            if node not in stop:
                pending.extend(refs[node])
    return seen


def check_routing(rows, refs, domains):
    forbidden = {"Theory.IdlePlacement.PairAccess", "Theory.Reconstruction.Apparatus.Routed",
                 "Theory.LocalTableActions.RightIdle"}
    local_action = "Theory.Reconstruction.local_representation"
    second = "Theory.Axioms.IdlePair.second"
    if forbidden & reachable(refs, domains[local_action]) or second not in reachable(refs, [local_action]):
        raise ValueError("Local controls must derive the second port from IdlePair")
    # Check the independent derivation on density matrices too. The
    # argument types must not smuggle in any of the register conclusions.
    requests = forbidden | {"Theory.LocalExperiments.PurePairUse", "Theory.LocalExperiments.LocalUse",
                            "Theory.ControlDescent.AllTurns", "Theory.ControlDescent.Exact",
                            "Theory.ControlDescent.CofinalIdle", "Theory.ControlDescent.CofinalPairs"}
    for proof in ("access", "access_of_readout"):
        theorem = "Theory.RegisterAscent." + proof
        inputs = reachable(refs, domains[theorem])
        needed = {"Theory.TwoOmissions.generate", "Theory.RayFactorization.factor"}
        missing = needed - reachable(refs, [theorem])
        if missing:
            raise ValueError(f"{proof} bypassed {sorted(missing)}")
        if requests & inputs:
            raise ValueError(f"{proof} still assumes {sorted(requests & inputs)}")
    proofs = {tag: name for tag, name, *_ in rows}
    for tag, slot in RECONSTRUCTION.items():
        name = proofs[tag]
        inputs = domains.get(name, set())
        if "Theory.Axioms." + slot not in inputs:
            raise ValueError(f"{tag} must take {slot} as a direct input")
        # The coordinate model in PairTransport includes the proof of
        # local_action. Its inputs and second-port derivation are checked above.
        assumptions = reachable(refs, inputs, {local_action})
        if forbidden & assumptions:
            raise ValueError(f"{tag} still requires {sorted(forbidden & assumptions)}")
        used = reachable(refs, [name])
        required = set()
        if slot != "IdlePair":
            required.add("Theory.IdlePlacement.lift_pair")
        if slot != "WiderIdle":
            required.add("Theory.Axioms.IdlePair.second")
        if slot == "IdleSlots":
            required.update({"Theory.PairCoordinates.base", "Theory.Axioms.WiderIdle.implemented",
                             proofs["P1"]})
        if required - used:
            raise ValueError(f"{tag} bypassed {sorted(required - used)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, help="ProofIndex.lean output")
    args = parser.parse_args()
    domains = {}
    public, refs, local = read_graph(args.graph, domains)
    rows = list(records())
    missing = [tag for tag, name, *_ in rows if tag.startswith("A") and name not in local]
    if missing:
        raise ValueError(f"Graph is missing registered laws {', '.join(missing)}")
    registry = [row for row in rows if row[1] in local]
    found = source_references(refs, local, registry)
    groups = set().union(*WITNESSES.values())
    if groups != {row[0] for row in rows if row[0].startswith("A")}:
        raise ValueError("Witness groups do not cover the registered laws")
    expected = {name: (laws, laws) for name, laws in REDUCTIONS.items()}
    expected["StateFromTests.mixed_counterexample"] = (set(), {"A9", "A11"})
    expected.update({"Axioms." + name: (set(), laws) for name, laws in WITNESSES.items()})
    expected.update(REGISTERS)
    for name, (inputs, laws) in expected.items():
        theorem = "Theory." + name
        if theorem not in public:
            raise ValueError(f"Missing compiled proof {theorem}")
        actual = found[theorem]
        if actual != laws:
            raise ValueError(f"{theorem} references {sorted(actual)}, expected {sorted(laws)}")
        arguments = set().union(*(found[arg] for arg in domains[theorem]))
        if arguments != inputs:
            raise ValueError(f"{theorem} arguments reference {sorted(arguments)}, expected {sorted(inputs)}")
    check_routing(rows, refs, domains)
    proofs = {tag: name for tag, name, *_ in rows}
    for tag, (laws, core) in EXTRACTED.items():
        proof = proofs[tag]
        if proof not in public:
            raise ValueError(f"Missing selected proof {tag} {proof}")
        inputs = set().union(*(found[arg] for arg in domains[proof]))
        if inputs != laws or found[proof] != laws:
            raise ValueError(f"{tag} arguments {sorted(inputs)}, total {sorted(found[proof])}, expected {sorted(laws)}")
        uses = reachable(refs, [proof])
        for helper in core:
            name = "Theory." + helper
            if name not in public or name not in uses or found[name] or not public[name].startswith("math/"):
                raise ValueError(f"{tag} needs the pure mathematical proof {name}")
    print(f"Verified {len(EXTRACTED)} selected proofs against their mathematical dependencies.")
    print(f"Verified routing in {len(RECONSTRUCTION)} P nodes, {len(REDUCTIONS)} reductions, {len(REGISTERS)} register results and "
          f"{len(WITNESSES)} witness groups covering {len(groups)} laws.")


if __name__ == "__main__":
    main()
