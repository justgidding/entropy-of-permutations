import EntropyPerm.Theorem3

/-! # Axiom checks for the geometric part of Theorem 3 -/

namespace EntropyPerm.Theorem3Proof

theorem theorem3_of_differenceData (h : DifferenceData) : Theorem3 :=
  theorem3_of_geometry patternCoupling h

#print axioms distance_classes
#print axioms rankDistanceBound_of_geometry
#print axioms theorem3_of_geometry
#print axioms difference_level_null
#print axioms orderPolytope_volume
#print axioms patternCoupling
#print axioms ae_difference_ne
#print axioms difference_moments
#print axioms small_ball_bound_of_secant
#print axioms theorem3_of_differenceData
#print axioms difference_derivative_of_cutLogConcavity
#print axioms theorem3_of_cutLogConcavity
#print axioms cutLogConcavity_of_brunn_minkowski
#print axioms theorem3_of_brunn_minkowski

#print axioms EntropyPerm.Ho.prekopa_leindler
#print axioms EntropyPerm.Ho.prekopa_leindler_indicator
#print axioms compactBrunnMinkowski
#print axioms EntropyPerm.theorem3

example : EntropyPerm.Theorem3 := EntropyPerm.theorem3

end EntropyPerm.Theorem3Proof
