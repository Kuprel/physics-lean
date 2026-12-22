import math.CylinderDictionary

set_option autoImplicit false
open Theory Theory.Cylinder Theory.PacketFamily

example (J : Pulse Preparation) :
    amplitude (inside_stationary 1) none J = amplitude (outside_stationary 1) none J :=
  send_source 1 J

#print axioms PacketFamily.total
#print axioms PacketFamily.realization
#print axioms PacketFamily.flow_state
#print axioms PacketFamily.unitary
#print axioms PacketFamily.time
#print axioms PacketFamily.generators
#print axioms PacketFamily.observables
#print axioms PacketFamily.sources
#print axioms PacketFamily.duality
#print axioms denominator_ne
#print axioms kernel_cont
#print axioms evolve_gram
#print axioms invariant
#print axioms regular
#print axioms inside_stationary
#print axioms outside_stationary
#print axioms timed_match
#print axioms fixed_vacuum
#print axioms norm_vacuum
#print axioms send_state
#print axioms send_time
#print axioms send_generator
#print axioms send_transition
#print axioms unforced
#print axioms send_source
#print axioms scalar_dictionary
