import physics.MomentVisibility

/-! Two series for projective Werner visibility. The first group audits the
scalar and algebraic steps in the spherical construction. Its geometric
hypotheses are stated in the note. The second group includes the grid
and all estimates needed for a separate rational determinant formula. -/
#print axioms Theory.VisibilitySeries.det_min
#print axioms Theory.VisibilitySeries.loss_bound
#print axioms Theory.VisibilitySeries.enclose_det
#print axioms Theory.VisibilitySeries.increasing
#print axioms Theory.VisibilitySeries.remainder
#print axioms Theory.VisibilitySeries.series

/-! The rational-grid determinant series does not require the geometric hypotheses. -/
#print axioms Theory.BellMoments.dets_positive
#print axioms Theory.BellMoments.quotient_eq
#print axioms Theory.MomentVisibility.enclosure
#print axioms Theory.MomentVisibility.exact_series
#print axioms Theory.MomentVisibility.positive_increment
#print axioms Theory.MomentVisibility.truncation
#print axioms Theory.MomentVisibility.locality
#print axioms Theory.MomentVisibility.endpoint
#print axioms Theory.MomentVisibility.povm_upper
