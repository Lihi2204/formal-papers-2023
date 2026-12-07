module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.SignTreeSoundness

/-!
# Eight-Point Spanning Cycles: Clockwise `(1, 2, 3)` and Positive `(5, 6, 7)` Regime

Establishes spanning cycles in `segmentDisjointnessGraph P` for general-position planar point sets
$P \subset \mathbb{R}^2$ with $|P| = 8$ in the outer-turn regime where radial triple `(1, 2, 3)`
makes a negative (clockwise) turn and `(5, 6, 7)` makes a positive (counterclockwise) turn (under
either positive or radially reflected orientation), via the $837$-node `PlanarSignTree` certificate
`tree8A1`, adapted from Section 2.3 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
*Disjointness graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian*
(`arXiv:2303.16700v2`).

Also provides shared orientation-sign trichotomy and context-extension helpers used across the
eight-point certificate pipeline.

## Main declarations

- `orientDet_equiv_lt_or_gt`, `signCtxHolds_pos_cons`, `signCtxHolds_neg_cons`,
  `hasSpanningCycle_eight_of_turn123_neg_h567_pos`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450): orientation-sign
  decision-tree verification of spanning cycles of $D(P)$ for $|P| = 8$ in the clockwise `(1, 2, 3)`
  and positive `(5, 6, 7)` regime (`hasSpanningCycle_eight_of_turn123_neg_h567_pos`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Shared Sign-Context Helpers and `tree8A1` Certificate -/

section EightPointOuterA1

private def tree8A1 : PlanarSignTree :=
  (.branch 1 4 7 (.branch 1 4 6 (.branch 1 3 4 (.branch 1 3 6 (.branch 1 3 7 (.branch 2 3 4
  (.branch 2 3 6 (.branch 2 3 7 (.branch 3 4 5 (.branch 1 3 5 (.branch 2 3 5 (.branch 1 4 5
  (.branch 2 4 5 (.branch 3 4 6 (.branch 2 4 6 (.branch 1 2 6 (.branch 1 2 4 (.branch 1 2 5
  (.branch 1 2 7 (.branch 1 5 6 (.branch 1 5 7 (.branch 1 6 7
  (.cycle [0,17,8,16,12,20,1,21,7,24,2,23,6,19,11,15,18,4,14,10,5,22,13,25,3,26,9,27])
  (.plucker 6 0 1 5 7)) (.plucker 5 0 1 6 7))
  (.cycle [0,17,8,15,5,19,1,21,7,20,10,16,18,12,14,11,4,27,3,26,9,25,2,24,13,22,6,23]))
  (.plucker 1 0 2 4 7)) (.plucker 1 0 2 4 5)) (.branch 2 4 7 (.branch 3 6 7 (.branch 3 4 7
  (.branch 1 6 7
  (.cycle [0,21,23,12,20,17,9,16,6,10,5,15,18,11,14,4,7,19,27,2,22,1,24,8,25,3,13,26])
  (.plucker 6 0 1 3 7)) (.plucker 3 0 4 6 7)) (.branch 4 6 7 (.plucker 6 0 3 4 7)
  (.branch 3 5 6 (.plucker 6 0 3 5 7) (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 4 5 6
  (.plucker 5 0 3 4 6) (.branch 4 5 7 (.plucker 4 0 5 6 7) (.branch 3 4 7 (.branch 1 5 6
  (.cycle [0,17,9,16,21,10,20,15,11,14,4,18,12,25,3,26,2,27,1,8,22,5,13,24,7,6,19,23])
  (.branch 1 2 5 (.branch 2 5 6 (.plucker 5 0 1 2 6) (.branch 1 5 7
  (.cycle [0,17,9,16,21,11,14,10,20,15,5,19,12,18,4,24,1,26,2,23,7,3,25,6,8,22,13,27])
  (.cycle [0,17,9,16,21,11,14,10,20,15,5,19,6,22,2,7,3,25,24,13,23,26,1,8,27,4,12,18])))
  (.plucker 1 0 2 5 6))) (.branch 1 5 6
  (.cycle [0,17,9,16,18,12,25,2,26,3,27,14,4,13,11,19,1,20,10,24,5,7,21,22,6,8,15,23])
  (.branch 1 2 5 (.branch 2 5 6 (.plucker 5 0 1 2 6) (.branch 1 5 7
  (.cycle [0,17,9,16,10,20,15,5,19,12,18,11,6,14,26,2,22,27,1,8,3,13,23,4,21,7,24,25])
  (.cycle [0,17,9,16,10,20,15,5,19,24,2,22,1,27,3,7,21,23,8,25,6,13,26,14,11,4,12,18])))
  (.plucker 1 0 2 5 6)))))))))) (.plucker 4 0 1 2 7))) (.branch 1 2 4 (.plucker 1 0 2 4 6)
  (.branch 2 4 7 (.branch 2 5 6 (.branch 1 2 5 (.plucker 2 0 1 5 6) (.branch 2 5 7
  (.branch 2 6 7 (.branch 1 5 6
  (.cycle [0,21,7,20,17,19,11,22,2,24,1,23,13,3,26,14,4,27,8,5,10,16,9,15,6,18,12,25])
  (.branch 3 5 6 (.plucker 5 0 1 3 6) (.branch 4 5 6 (.plucker 5 0 1 4 6) (.branch 3 6 7
  (.cycle [0,21,7,24,2,22,16,10,5,19,17,20,12,18,11,15,23,1,9,4,27,3,13,26,8,6,14,25])
  (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 4 5 7 (.plucker 5 0 3 4 7) (.branch 4 6 7
  (.plucker 6 0 3 4 7) (.branch 1 5 7
  (.cycle [0,14,26,3,13,27,2,22,12,19,16,9,17,20,4,11,21,1,10,23,6,7,18,25,8,5,15,24])
  (.cycle [0,14,26,3,13,22,2,27,9,17,19,16,8,5,10,23,1,20,6,15,11,21,25,24,7,4,12,18])))))))))
  (.plucker 6 0 2 5 7)) (.plucker 5 0 2 6 7))) (.branch 3 5 6 (.plucker 5 0 2 3 6)
  (.branch 4 5 6 (.plucker 5 0 2 4 6) (.branch 1 5 6 (.plucker 6 0 1 2 5) (.branch 1 5 7
  (.cycle [0,21,1,11,15,20,10,23,19,12,22,2,24,7,3,26,13,5,14,27,4,8,17,9,16,6,18,25])
  (.cycle [0,17,9,16,4,12,18,11,15,20,10,21,1,19,5,14,26,3,27,2,24,7,22,8,23,6,13,25]))))))
  (.plucker 4 0 1 2 7)))) (.plucker 4 0 2 3 6)) (.branch 3 5 6 (.plucker 3 0 4 5 6)
  (.branch 4 5 6 (.plucker 4 0 3 5 6) (.branch 3 6 7
  (.cycle [0,16,6,11,18,12,20,17,8,15,5,10,23,19,7,21,1,22,2,24,13,25,3,26,9,27,4,14])
  (.branch 3 4 7 (.plucker 3 0 4 6 7) (.branch 3 5 7 (.plucker 3 0 4 5 7) (.branch 4 5 7
  (.plucker 4 0 3 5 7) (.branch 4 6 7
  (.cycle [0,17,8,16,6,11,18,12,23,10,24,19,1,25,2,26,3,13,27,9,4,14,20,15,5,7,21,22])
  (.branch 1 5 7
  (.cycle [0,17,8,16,6,11,24,10,23,2,25,3,13,26,9,27,19,12,18,1,22,5,15,20,7,4,14,21])
  (.cycle [0,17,8,16,6,11,24,10,23,19,1,25,2,26,3,13,27,9,20,14,4,12,18,15,5,7,21,22])))))))))
  ) (.plucker 4 0 2 3 5)) (.plucker 4 0 1 3 5)) (.plucker 3 0 1 2 5)) (.plucker 3 0 1 4 5))
  (.branch 1 2 4 (.branch 1 2 6 (.branch 1 2 7 (.branch 4 5 6 (.branch 4 5 7 (.branch 1 5 6
  (.branch 1 5 7
  (.cycle [0,17,8,16,6,10,5,15,11,14,4,18,12,19,3,26,9,25,24,13,23,2,22,27,1,20,7,21])
  (.plucker 5 0 1 6 7)) (.plucker 6 0 1 4 5)) (.plucker 5 0 4 6 7)) (.branch 1 4 5
  (.branch 1 2 5 (.branch 1 3 5
  (.cycle [0,17,8,16,6,15,5,19,3,25,9,26,2,22,20,1,21,7,24,13,11,14,12,18,10,23,4,27])
  (.plucker 1 0 2 3 5)) (.plucker 1 0 2 4 5)) (.plucker 4 0 1 5 6))) (.plucker 1 0 2 4 7))
  (.plucker 1 0 2 4 6)) (.branch 2 4 6 (.branch 2 4 7 (.branch 3 5 7 (.branch 4 5 7
  (.branch 1 5 7 (.branch 1 6 7 (.branch 2 5 7 (.branch 2 6 7
  (.cycle [0,21,1,20,12,22,2,25,17,19,24,13,23,7,3,26,9,16,18,11,6,10,5,15,27,4,8,14])
  (.plucker 7 0 2 5 6)) (.plucker 7 0 2 3 5)) (.plucker 7 0 1 5 6)) (.plucker 7 0 1 3 5))
  (.plucker 5 0 3 4 7)) (.branch 1 3 5 (.branch 2 3 5 (.branch 3 4 7 (.plucker 3 0 4 5 7)
  (.branch 3 5 6 (.plucker 5 0 3 6 7) (.branch 3 4 6 (.plucker 3 0 4 5 6) (.branch 2 5 6
  (.branch 2 5 7 (.branch 2 6 7 (.branch 3 6 7
  (.cycle [0,15,21,10,5,14,4,9,16,19,17,22,2,23,7,24,13,27,3,8,25,6,11,18,12,20,1,26])
  (.branch 4 5 7 (.branch 1 5 7
  (.cycle [0,15,5,10,20,14,4,9,16,21,11,6,22,12,18,17,19,7,23,2,24,1,25,8,26,3,13,27])
  (.plucker 7 0 1 4 5)) (.branch 1 4 5 (.branch 2 4 5 (.branch 4 5 6 (.plucker 5 0 4 6 7)
  (.branch 1 2 7
  (.cycle [0,16,19,17,9,5,10,24,2,7,3,20,15,21,11,6,22,1,23,26,8,25,13,12,14,4,18,27])
  (.cycle [0,16,19,3,13,24,2,26,14,25,17,11,6,10,20,7,22,5,8,23,4,21,9,15,27,1,12,18])))
  (.plucker 4 0 1 2 5)) (.plucker 4 0 1 5 7)))) (.plucker 6 0 2 5 7)) (.plucker 5 0 2 6 7))
  (.branch 2 4 5 (.branch 4 5 6 (.plucker 5 0 2 4 6) (.branch 1 4 5 (.branch 2 5 7
  (.branch 2 6 7 (.branch 1 2 5
  (.cycle [0,24,2,22,17,19,3,7,21,10,5,13,23,1,25,14,20,26,8,4,16,9,6,11,18,12,15,27])
  (.branch 1 2 6 (.plucker 2 0 1 5 6) (.branch 1 5 6 (.plucker 5 0 1 2 6) (.branch 1 2 7
  (.cycle [0,24,2,22,17,19,3,21,10,5,7,23,13,12,14,25,1,11,4,20,26,8,16,6,9,15,18,27])
  (.cycle [0,24,2,22,13,3,21,10,5,19,14,25,17,11,15,23,6,7,20,4,8,16,9,26,1,12,18,27])))))
  (.plucker 2 0 5 6 7)) (.branch 4 5 7 (.plucker 5 0 2 4 7) (.branch 1 2 6 (.branch 1 2 5
  (.branch 1 5 7
  (.cycle [0,17,4,16,10,24,2,23,13,11,14,21,3,26,20,7,25,1,8,22,12,18,5,15,6,9,19,27])
  (.cycle [0,17,10,16,9,19,5,15,21,3,20,14,11,6,22,2,24,7,25,13,23,26,1,8,27,4,12,18]))
  (.plucker 2 0 1 5 6)) (.branch 1 5 6 (.plucker 6 0 1 2 5) (.branch 4 6 7
  (.cycle [0,17,23,12,18,11,15,5,10,21,3,19,7,2,24,13,22,27,1,25,6,8,14,4,16,9,20,26])
  (.branch 3 6 7 (.plucker 6 0 3 4 7) (.branch 1 6 7
  (.cycle [0,17,11,15,24,2,22,13,3,19,5,10,27,14,8,16,26,1,9,20,12,18,4,21,23,6,7,25])
  (.cycle [0,17,9,16,26,2,22,13,3,19,27,14,20,10,5,12,18,1,11,4,21,7,23,6,15,8,24,25]))))))))
  (.plucker 4 0 1 5 6))) (.plucker 2 0 4 5 6)))))) (.plucker 3 0 1 2 5))
  (.plucker 3 0 1 5 7))) (.plucker 4 0 1 2 7)) (.plucker 4 0 1 2 6)))) (.plucker 3 0 1 2 7))
  (.plucker 3 0 1 2 6)) (.plucker 3 0 1 2 4)) (.plucker 1 0 3 4 7)) (.plucker 1 0 3 4 6))
  (.branch 1 2 4 (.plucker 1 0 2 3 4) (.branch 2 4 6 (.branch 2 4 7 (.branch 3 4 6
  (.branch 3 4 7 (.branch 2 5 6 (.branch 2 5 7 (.branch 2 6 7 (.branch 1 3 6 (.branch 2 3 6
  (.branch 2 3 7 (.branch 3 5 6 (.branch 3 5 7 (.branch 1 5 6 (.branch 1 5 7
  (.cycle [0,15,5,10,27,14,4,18,11,19,16,8,3,26,13,24,2,7,23,6,9,17,20,1,21,22,12,25])
  (.plucker 5 0 1 6 7)) (.plucker 6 0 1 3 5)) (.plucker 5 0 3 6 7)) (.branch 1 3 5
  (.branch 1 4 5 (.branch 2 3 5 (.branch 3 4 5 (.branch 2 4 5 (.branch 4 5 6
  (.plucker 5 0 3 4 6) (.branch 2 3 4 (.branch 4 6 7 (.branch 1 6 7 (.branch 1 3 7
  (.cycle [0,21,1,24,2,26,3,25,14,4,13,22,16,8,17,19,5,9,27,7,20,12,23,10,6,11,18,15])
  (.plucker 1 0 3 6 7)) (.plucker 6 0 1 4 7)) (.branch 4 5 7 (.plucker 4 0 5 6 7)
  (.branch 1 2 7 (.branch 1 3 7
  (.cycle [0,21,1,19,16,22,17,20,10,5,7,3,26,2,23,15,9,27,4,8,14,12,13,24,11,6,18,25])
  (.plucker 1 0 2 3 7)) (.branch 1 2 5 (.plucker 2 0 1 5 7) (.branch 1 2 6
  (.plucker 2 0 1 6 7) (.branch 3 6 7
  (.cycle [0,21,23,2,26,3,13,4,14,27,15,5,22,7,19,9,16,8,6,11,17,18,25,24,10,1,12,20])
  (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 1 5 7
  (.cycle [0,14,26,3,13,4,21,16,10,20,15,5,8,23,2,24,11,17,9,19,6,25,7,18,27,1,12,22])
  (.cycle [0,14,4,12,15,21,16,10,20,17,11,18,5,19,24,1,8,3,25,6,9,13,22,27,2,7,23,26])))))))))
  (.branch 4 6 7 (.branch 1 6 7 (.branch 1 3 7
  (.cycle [0,21,14,2,24,1,26,3,25,13,4,20,12,23,10,27,7,19,17,9,5,15,8,22,16,6,11,18])
  (.plucker 1 0 3 6 7)) (.plucker 6 0 1 4 7)) (.branch 4 5 7 (.plucker 4 0 5 6 7)
  (.branch 1 2 7 (.branch 1 3 7
  (.cycle [0,21,14,12,13,3,26,2,25,17,22,16,19,1,27,9,4,8,23,7,5,10,18,11,6,15,20,24])
  (.plucker 1 0 2 3 7)) (.branch 1 2 5 (.plucker 2 0 1 5 7) (.branch 1 2 6
  (.plucker 2 0 1 6 7) (.branch 3 6 7
  (.cycle [0,21,14,2,26,3,13,4,27,22,16,8,5,15,9,19,23,7,6,11,17,18,25,24,10,1,12,20])
  (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 1 5 7
  (.cycle [0,16,10,17,11,18,15,21,5,8,3,25,14,2,22,12,1,24,19,27,4,7,20,6,9,13,23,26])
  (.cycle [0,16,10,21,14,2,22,5,19,17,11,18,27,3,7,25,6,13,9,26,20,1,12,4,23,8,15,24])))))))))
  )) (.plucker 4 0 1 2 5)) (.plucker 3 0 1 4 5)) (.plucker 3 0 1 2 5)) (.plucker 1 0 3 4 5))
  (.plucker 3 0 1 5 6))) (.plucker 2 0 3 6 7)) (.plucker 3 0 1 2 6)) (.branch 1 2 6
  (.plucker 1 0 2 3 6) (.branch 1 2 5 (.plucker 2 0 1 5 6) (.branch 1 3 7 (.branch 1 6 7
  (.cycle [0,15,5,14,4,18,12,20,9,21,11,13,24,8,17,23,2,26,3,25,1,19,7,27,10,6,16,22])
  (.plucker 1 0 3 6 7)) (.branch 1 2 7 (.plucker 1 0 2 3 7) (.branch 2 3 5 (.branch 2 3 6
  (.branch 2 3 7 (.branch 4 6 7
  (.cycle [0,14,4,18,16,10,5,15,8,24,2,12,23,21,9,20,17,11,1,19,6,22,27,7,25,3,13,26])
  (.cycle [0,21,9,20,17,10,16,19,5,14,4,18,27,15,8,3,26,1,12,13,11,24,2,22,6,23,7,25]))
  (.plucker 2 0 3 5 7)) (.plucker 2 0 3 5 6))
  (.cycle [0,14,4,18,27,3,26,2,12,13,11,17,25,7,24,8,23,1,19,5,10,16,22,6,9,20,15,21])))))))
  (.plucker 6 0 2 5 7)) (.plucker 5 0 2 6 7)) (.branch 2 4 5 (.branch 4 5 6
  (.plucker 5 0 2 4 6) (.branch 1 4 5 (.branch 3 4 5 (.branch 1 5 7 (.branch 1 6 7
  (.branch 4 6 7 (.branch 2 6 7 (.branch 3 6 7 (.branch 1 2 7 (.branch 1 3 7 (.branch 2 3 7
  (.branch 1 3 6
  (.cycle [0,21,7,24,2,22,5,10,23,15,12,19,1,20,17,8,3,13,27,4,14,25,9,16,6,11,18,26])
  (.cycle [0,16,26,3,25,14,4,18,17,20,12,15,5,10,6,11,21,7,24,2,9,13,22,8,23,1,19,27]))
  (.plucker 2 0 1 3 7)) (.plucker 1 0 2 3 7))
  (.cycle [0,17,11,6,20,1,12,25,14,26,16,4,18,5,10,23,15,9,19,27,2,22,8,3,13,24,7,21]))
  (.plucker 6 0 3 4 7)) (.plucker 6 0 2 4 7))
  (.cycle [0,17,9,21,1,20,24,11,6,16,4,8,3,13,22,12,25,14,26,2,7,18,27,10,5,15,23,19]))
  (.plucker 7 0 1 5 6)) (.branch 4 5 7 (.plucker 5 0 1 4 7) (.branch 1 5 6
  (.plucker 5 0 1 6 7) (.branch 1 6 7 (.branch 1 3 7
  (.cycle [0,17,8,3,13,22,2,24,10,27,14,5,15,23,12,20,1,21,9,19,6,16,4,11,26,18,7,25])
  (.cycle [0,17,9,21,1,20,6,16,4,11,26,14,25,18,27,3,8,22,13,5,10,24,15,23,7,2,12,19]))
  (.cycle [0,17,9,21,1,20,6,16,4,11,26,14,25,12,5,15,23,19,24,10,27,18,7,2,22,8,3,13])))))
  (.plucker 4 0 1 3 5)) (.plucker 4 0 1 5 6))) (.plucker 2 0 4 5 6))) (.plucker 4 0 1 3 7))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 7)) (.plucker 4 0 1 2 6)))) (.branch 1 6 7
  (.branch 4 6 7 (.branch 1 4 5 (.branch 1 5 6 (.plucker 1 0 4 5 6) (.branch 4 5 6
  (.plucker 4 0 1 5 6) (.branch 1 2 7 (.branch 1 3 7 (.branch 2 3 7 (.branch 3 4 7
  (.branch 2 4 7 (.branch 2 6 7
  (.cycle [0,16,12,20,17,18,4,14,5,15,27,10,23,2,22,11,26,9,25,3,13,6,19,1,8,24,7,21])
  (.plucker 7 0 2 4 6)) (.plucker 7 0 2 3 4))
  (.cycle [0,17,8,3,13,12,16,6,15,5,19,1,18,4,14,21,7,2,25,9,26,23,10,27,22,11,24,20]))
  (.plucker 2 0 1 3 7)) (.plucker 1 0 2 3 7)) (.branch 1 2 4 (.plucker 1 0 2 4 7)
  (.branch 1 2 6 (.plucker 1 0 2 4 6) (.branch 2 4 5 (.branch 2 4 7 (.branch 2 6 7
  (.branch 1 5 7 (.branch 1 2 5 (.plucker 1 0 2 5 7) (.branch 2 5 7 (.branch 1 3 5
  (.cycle [0,16,6,13,3,8,15,5,19,7,21,1,20,10,18,4,14,27,9,25,12,22,17,11,24,2,23,26])
  (.cycle [0,16,6,20,7,19,5,18,4,8,3,13,10,21,1,24,2,23,12,25,17,22,11,14,26,9,15,27]))
  (.plucker 5 0 1 2 7))) (.branch 4 5 7 (.plucker 5 0 1 4 7) (.branch 1 3 7
  (.cycle [0,16,6,19,5,13,3,8,17,9,25,2,22,11,14,26,23,10,24,15,27,4,7,21,1,18,12,20])
  (.cycle [0,16,6,20,7,21,1,18,5,19,12,13,3,8,4,14,26,23,10,24,2,25,9,17,11,15,27,22]))))
  (.plucker 6 0 1 2 7)) (.plucker 4 0 1 2 7)) (.plucker 4 0 1 2 5))))))) (.branch 1 5 7
  (.branch 4 5 7 (.branch 2 5 6 (.branch 2 5 7 (.branch 2 6 7 (.branch 1 2 7 (.branch 1 3 7
  (.branch 2 3 7 (.branch 3 4 7 (.branch 2 4 7 (.branch 3 5 7 (.branch 3 6 7 (.branch 1 3 4
  (.cycle [0,16,12,15,5,10,3,11,24,13,4,14,8,26,7,2,23,21,22,17,18,27,1,19,6,20,9,25])
  (.branch 1 2 4 (.plucker 1 0 2 3 4)
  (.cycle [0,16,12,15,5,10,3,11,24,13,4,14,26,8,17,20,6,19,27,18,7,2,22,1,23,21,9,25])))
  (.plucker 7 0 3 4 6)) (.plucker 7 0 3 4 5)) (.plucker 7 0 2 3 4)) (.branch 1 3 4
  (.cycle [0,16,12,15,5,13,4,18,1,23,2,22,27,10,24,11,3,8,14,21,7,26,9,19,6,20,17,25])
  (.plucker 3 0 1 4 7))) (.plucker 2 0 1 3 7)) (.plucker 1 0 2 3 7)) (.branch 1 2 4
  (.plucker 1 0 2 4 7) (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.branch 2 4 7 (.branch 1 3 4 (.branch 1 3 7
  (.cycle [0,16,10,17,11,24,2,23,12,20,9,19,1,21,7,25,3,26,14,8,4,13,5,18,6,15,27,22])
  (.plucker 1 0 3 4 7)) (.branch 1 3 5 (.plucker 1 0 3 4 5)
  (.cycle [0,16,10,21,9,13,4,18,5,15,27,14,26,3,8,22,12,23,17,11,1,19,6,20,7,2,24,25])))
  (.plucker 4 0 1 2 7)))))) (.plucker 6 0 2 5 7)) (.plucker 5 0 2 6 7)) (.branch 3 4 7
  (.branch 3 5 7 (.branch 3 6 7 (.branch 1 2 7 (.branch 1 3 7 (.branch 2 3 7 (.branch 2 4 7
  (.branch 2 5 7 (.branch 2 6 7 (.branch 2 3 6 (.branch 2 3 5
  (.cycle [0,16,4,9,26,14,5,10,3,11,24,7,2,23,21,22,17,8,1,18,27,19,6,13,25,12,15,20])
  (.plucker 2 0 3 5 6))
  (.cycle [0,15,5,10,3,11,13,24,7,21,23,2,16,4,9,25,12,14,26,8,6,20,17,18,1,19,27,22]))
  (.plucker 2 0 5 6 7)) (.plucker 7 0 2 3 5)) (.plucker 7 0 2 3 4)) (.plucker 2 0 1 3 7))
  (.plucker 1 0 2 3 7)) (.branch 1 2 4 (.plucker 1 0 2 4 7) (.branch 1 2 5
  (.plucker 1 0 2 4 5)
  (.cycle [0,16,4,13,3,11,15,5,14,10,17,9,26,8,24,2,23,12,25,21,7,18,6,20,1,19,27,22]))))
  (.plucker 7 0 3 4 6)) (.plucker 7 0 3 4 5)) (.branch 1 3 4 (.branch 1 3 7 (.branch 2 3 4
  (.branch 2 3 7 (.branch 3 4 5 (.plucker 4 0 1 3 5) (.branch 3 4 6 (.plucker 4 0 1 3 6)
  (.cycle [0,17,8,14,21,7,4,16,6,15,5,13,3,11,24,10,27,22,2,23,12,19,9,20,1,25,18,26])))
  (.plucker 3 0 1 2 7)) (.plucker 3 0 1 2 4)) (.plucker 1 0 3 4 7)) (.plucker 4 0 1 3 7))))
  (.plucker 4 0 1 5 7)) (.plucker 1 0 4 5 7))) (.plucker 4 0 1 6 7)) (.plucker 1 0 4 6 7)))
  (.branch 2 4 7 (.branch 1 2 4 (.plucker 4 0 1 2 7) (.branch 1 2 7 (.plucker 1 0 2 4 7)
  (.branch 3 4 7 (.branch 1 3 4 (.plucker 4 0 1 3 7) (.branch 1 3 7 (.plucker 1 0 3 4 7)
  (.branch 2 3 6 (.branch 1 4 5 (.branch 1 5 7 (.plucker 1 0 4 5 7) (.branch 2 4 5
  (.branch 3 4 5 (.branch 4 5 7 (.plucker 4 0 1 5 7) (.branch 1 5 6 (.plucker 5 0 1 6 7)
  (.branch 4 5 6 (.plucker 5 0 1 4 6)
  (.cycle [0,16,6,20,1,21,7,18,26,11,4,14,12,15,24,19,5,8,3,13,22,27,10,23,2,25,9,17]))))
  (.plucker 4 0 1 3 5)) (.plucker 4 0 1 2 5))) (.branch 1 2 5 (.plucker 1 0 2 4 5)
  (.branch 1 3 5 (.plucker 1 0 3 4 5) (.branch 1 6 7 (.branch 1 2 6 (.plucker 1 0 2 6 7)
  (.branch 1 3 6 (.plucker 1 0 3 6 7) (.branch 1 4 6 (.plucker 1 0 4 6 7) (.branch 2 6 7
  (.cycle [0,16,8,22,5,15,27,4,14,12,18,10,3,13,24,11,17,23,2,26,9,21,1,19,6,20,7,25])
  (.plucker 6 0 1 2 7))))) (.branch 1 5 6 (.plucker 6 0 1 5 7) (.branch 1 2 6
  (.plucker 1 0 2 5 6) (.branch 1 3 6 (.plucker 1 0 3 5 6) (.branch 1 4 6 (.plucker 1 0 4 5 6)
  (.branch 1 5 7 (.plucker 1 0 5 6 7) (.branch 2 5 6
  (.cycle [0,17,25,3,26,9,21,1,20,7,24,2,23,8,27,4,13,10,16,19,5,14,12,15,6,18,11,22])
  (.branch 2 3 5
  (.cycle [0,17,9,21,1,20,15,5,19,11,14,10,18,4,16,6,13,24,8,22,12,23,2,25,3,26,7,27])
  (.plucker 2 0 3 5 6)))))))))))) (.branch 1 2 6 (.plucker 2 0 1 3 6) (.branch 1 3 6
  (.plucker 3 0 1 2 6) (.branch 1 6 7 (.branch 1 4 6 (.plucker 1 0 4 6 7) (.branch 2 6 7
  (.branch 3 6 7 (.branch 4 6 7 (.branch 4 5 7
  (.cycle [0,15,5,10,24,25,3,26,2,16,21,23,17,9,13,12,14,11,18,4,7,20,6,8,1,19,27,22])
  (.branch 2 4 5
  (.cycle [0,16,21,23,17,9,4,8,3,25,2,26,14,12,13,11,24,15,5,10,6,19,1,20,7,18,27,22])
  (.plucker 4 0 2 5 7))) (.plucker 6 0 1 4 7)) (.plucker 6 0 1 3 7)) (.plucker 6 0 1 2 7)))
  (.branch 1 5 6 (.plucker 6 0 1 5 7) (.branch 1 5 7 (.plucker 1 0 5 6 7) (.branch 1 4 5
  (.branch 2 4 5
  (.cycle [0,17,9,21,7,20,1,18,4,14,26,3,25,2,16,12,22,5,15,11,19,6,13,24,8,23,10,27])
  (.plucker 4 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 3 5
  (.plucker 1 0 3 4 5) (.branch 1 4 6 (.plucker 1 0 4 5 6) (.branch 4 5 7 (.branch 2 5 7
  (.cycle [0,16,2,23,8,24,13,3,25,9,17,10,27,4,14,26,11,15,5,18,6,19,7,21,1,20,12,22])
  (.plucker 7 0 2 4 5))
  (.cycle [0,17,9,21,1,20,6,16,2,23,26,8,25,3,27,10,14,4,13,24,15,11,18,7,19,5,12,22])))))))))
  ))))) (.branch 2 3 4 (.branch 2 3 7 (.branch 1 6 7 (.branch 1 2 6 (.plucker 1 0 2 6 7)
  (.branch 1 4 6 (.plucker 1 0 4 6 7) (.branch 2 6 7 (.branch 4 6 7 (.branch 3 4 6
  (.plucker 4 0 3 6 7) (.branch 1 3 7 (.branch 1 3 4 (.branch 1 5 7
  (.cycle [0,16,6,10,5,15,27,22,2,26,3,13,4,18,7,21,9,17,23,8,14,11,24,20,1,19,12,25])
  (.cycle [0,16,6,10,5,19,1,25,2,22,12,15,27,18,4,13,24,7,23,8,14,21,9,17,20,3,11,26]))
  (.plucker 1 0 3 4 7)) (.branch 1 3 6 (.plucker 1 0 3 6 7) (.branch 3 6 7 (.branch 3 5 7
  (.cycle [0,16,6,15,5,10,21,25,2,22,27,19,1,26,3,12,13,11,14,4,9,17,18,7,20,24,8,23])
  (.cycle [0,16,6,10,5,15,21,22,2,25,3,26,20,7,23,17,9,4,8,14,12,13,24,11,18,1,19,27]))
  (.plucker 6 0 1 3 7))))) (.plucker 6 0 1 4 7)) (.plucker 6 0 1 2 7)))) (.branch 1 5 6
  (.plucker 6 0 1 5 7) (.branch 1 5 7 (.plucker 1 0 5 6 7) (.branch 1 4 5 (.branch 2 4 5
  (.branch 2 3 5
  (.cycle [0,16,12,15,9,17,18,4,11,26,14,21,3,25,2,27,10,23,1,20,6,19,5,8,24,7,22,13])
  (.plucker 2 0 3 4 5)) (.plucker 4 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 4 5)
  (.branch 1 2 6 (.plucker 1 0 2 5 6) (.branch 1 4 6 (.plucker 1 0 4 5 6)
  (.cycle [0,16,12,15,11,22,2,23,6,20,1,19,5,10,14,21,3,13,24,8,17,18,4,27,7,25,9,26]))))))))
  (.plucker 2 0 3 4 7)) (.plucker 4 0 2 3 7))))) (.branch 4 5 7 (.branch 1 4 5
  (.plucker 4 0 1 5 7) (.branch 2 4 5 (.plucker 4 0 2 5 7) (.branch 4 6 7 (.branch 1 4 6
  (.plucker 4 0 1 6 7) (.branch 2 4 6 (.plucker 4 0 2 6 7) (.branch 2 3 6 (.branch 2 3 4
  (.branch 3 4 5 (.plucker 4 0 2 3 5) (.branch 3 4 6 (.plucker 4 0 2 3 6) (.branch 3 4 7
  (.plucker 4 0 2 3 7) (.branch 1 3 7 (.branch 1 3 4 (.branch 2 3 7 (.branch 1 2 7
  (.cycle [0,16,24,11,3,12,13,23,2,26,18,25,1,20,9,17,8,4,27,22,7,21,14,19,5,10,6,15])
  (.branch 1 5 7 (.branch 1 2 5 (.plucker 1 0 2 5 7)
  (.cycle [0,16,24,11,3,15,5,10,17,8,23,13,4,18,25,2,22,27,1,12,19,7,21,9,26,14,6,20]))
  (.cycle [0,17,8,23,2,26,11,24,16,3,10,5,15,12,22,13,4,7,21,1,18,27,9,19,6,20,14,25])))
  (.plucker 3 0 1 2 7)) (.plucker 1 0 3 4 7)) (.branch 1 2 7 (.plucker 1 0 2 3 7)
  (.branch 1 2 4
  (.cycle [0,17,9,16,24,11,3,10,5,15,6,19,14,20,1,21,7,23,8,4,27,22,13,12,2,25,18,26])
  (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.cycle [0,17,3,15,5,10,24,16,8,23,13,12,2,22,27,4,9,26,18,25,1,11,6,19,7,20,14,21])))))))))
  (.plucker 2 0 3 4 6)) (.branch 1 2 6 (.plucker 2 0 1 3 6) (.branch 1 3 6
  (.plucker 3 0 1 2 6) (.branch 2 5 7 (.branch 2 6 7 (.branch 3 6 7 (.branch 1 5 7
  (.branch 1 6 7
  (.cycle [0,17,25,12,3,10,24,15,5,19,1,20,7,23,2,22,27,8,4,9,26,14,6,13,11,18,16,21])
  (.plucker 7 0 1 5 6))
  (.cycle [0,17,25,9,26,14,4,12,22,2,23,7,20,1,21,16,24,10,3,8,5,15,27,19,6,13,11,18]))
  (.plucker 6 0 2 3 7)) (.plucker 7 0 2 5 6)) (.branch 2 5 6 (.plucker 5 0 2 6 7)
  (.branch 1 5 6 (.plucker 6 0 1 2 5) (.branch 2 3 5 (.branch 2 3 4 (.branch 3 4 6
  (.plucker 3 0 2 4 6) (.branch 3 5 6 (.plucker 3 0 2 5 6) (.branch 3 4 5 (.plucker 4 0 2 3 5)
  (.branch 3 4 7 (.plucker 4 0 2 3 7) (.branch 3 5 7 (.plucker 5 0 2 3 7) (.branch 4 5 6
  (.branch 1 2 4 (.branch 1 3 4 (.branch 1 6 7 (.branch 2 6 7 (.branch 3 6 7 (.branch 1 2 5
  (.branch 1 3 5 (.branch 1 2 7
  (.cycle [0,17,10,23,2,24,15,5,8,25,1,18,7,19,27,14,4,20,6,9,13,22,11,21,3,12,16,26])
  (.cycle [0,17,4,18,5,10,23,2,16,26,9,13,25,24,7,19,6,20,14,12,1,8,22,27,3,11,15,21]))
  (.plucker 1 0 2 3 5))
  (.cycle [0,17,4,21,16,2,23,10,5,18,26,9,13,22,1,11,14,19,27,7,6,20,24,25,8,3,12,15]))
  (.plucker 6 0 1 3 7)) (.plucker 6 0 1 2 7))
  (.cycle [0,17,4,21,14,8,5,12,23,10,3,15,27,19,9,13,26,16,2,11,18,1,22,6,20,7,24,25]))
  (.plucker 1 0 2 3 4))
  (.cycle [0,17,4,21,15,20,26,9,27,2,16,18,1,22,5,7,23,10,24,8,25,13,3,12,14,6,11,19]))
  (.branch 1 2 4 (.branch 1 3 4 (.branch 1 6 7 (.branch 2 6 7 (.branch 3 6 7 (.branch 1 2 5
  (.branch 1 3 5 (.branch 1 2 7
  (.cycle [0,17,10,5,15,21,9,19,14,20,4,23,8,1,24,25,2,27,7,18,6,22,11,13,26,3,12,16])
  (.cycle [0,17,4,23,2,26,18,16,10,5,9,13,25,24,7,19,6,20,14,12,1,8,22,27,3,11,15,21]))
  (.plucker 1 0 2 3 5))
  (.cycle [0,17,4,23,2,16,21,9,26,18,5,10,14,19,1,11,13,22,27,7,6,20,24,25,8,3,12,15]))
  (.plucker 6 0 1 3 7)) (.plucker 6 0 1 2 7))
  (.cycle [0,17,4,21,15,27,2,23,12,5,10,3,7,18,16,26,9,13,22,20,1,8,24,25,6,11,14,19]))
  (.plucker 1 0 2 3 4))
  (.cycle [0,17,4,21,15,20,7,23,2,16,26,9,27,18,1,22,5,10,24,8,25,13,3,12,14,6,11,19]))))))))
  (.plucker 2 0 3 4 5)) (.branch 1 2 5 (.plucker 2 0 1 3 5)
  (.cycle [0,21,1,20,7,23,2,26,9,25,24,10,13,5,8,3,12,15,27,14,4,17,22,11,18,6,16,19])))))))))
  )) (.plucker 7 0 4 5 6)))) (.branch 4 5 6 (.plucker 5 0 4 6 7) (.branch 1 5 7
  (.plucker 7 0 1 4 5) (.branch 1 5 6 (.plucker 5 0 1 6 7) (.branch 2 5 7 (.plucker 7 0 2 4 5)
  (.branch 2 5 6 (.plucker 5 0 2 6 7) (.branch 3 4 5 (.branch 4 6 7 (.branch 1 4 6
  (.plucker 4 0 1 6 7) (.branch 2 4 6 (.plucker 4 0 2 6 7) (.branch 1 3 5 (.branch 2 3 5
  (.cycle [0,17,22,12,3,13,5,18,1,19,7,23,2,24,11,26,16,4,8,15,21,10,20,6,9,25,14,27])
  (.plucker 3 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 3 5)
  (.cycle [0,21,1,20,6,18,5,8,3,13,10,27,15,12,22,17,4,11,24,16,26,14,25,9,19,7,2,23])))))
  (.branch 1 6 7 (.plucker 7 0 1 4 6) (.branch 2 6 7 (.plucker 7 0 2 4 6) (.branch 2 3 4
  (.branch 2 3 5 (.branch 2 4 5 (.branch 3 4 7 (.plucker 4 0 2 3 7)
  (.cycle [0,16,26,11,4,9,27,10,5,19,1,18,15,20,6,8,24,13,22,2,7,3,21,14,25,12,23,17]))
  (.plucker 4 0 2 3 5)) (.plucker 3 0 2 4 5)) (.branch 1 2 4 (.plucker 2 0 1 3 4)
  (.branch 1 2 7 (.plucker 1 0 2 4 7) (.branch 2 3 7 (.plucker 2 0 3 4 7) (.branch 1 3 4
  (.plucker 3 0 1 2 4) (.branch 1 3 7 (.plucker 1 0 3 4 7)
  (.cycle [0,21,7,18,17,20,1,19,5,10,27,15,6,11,26,16,4,23,2,22,12,14,25,9,13,3,8,24])))))))))
  ) (.branch 3 4 6 (.plucker 4 0 3 5 6) (.branch 3 4 7 (.plucker 4 0 3 5 7) (.branch 3 5 6
  (.plucker 5 0 3 4 6) (.branch 3 5 7 (.plucker 5 0 3 4 7) (.branch 2 4 5 (.branch 2 3 4
  (.branch 2 3 5
  (.cycle [0,16,26,11,4,12,3,17,22,20,15,21,14,19,27,10,5,9,6,13,24,7,2,23,1,8,25,18])
  (.plucker 2 0 3 4 5)) (.plucker 4 0 2 3 5)) (.branch 2 4 6 (.plucker 2 0 4 5 6)
  (.branch 2 6 7 (.branch 4 6 7 (.branch 1 4 6 (.plucker 4 0 1 6 7) (.branch 2 3 6
  (.branch 2 3 4
  (.cycle [0,17,22,12,3,21,14,19,5,10,27,15,20,1,18,25,9,6,11,4,16,24,8,23,2,7,26,13])
  (.plucker 2 0 3 4 6))
  (.cycle [0,17,22,12,3,15,5,10,27,19,16,21,1,18,25,9,6,14,4,20,24,8,23,2,7,26,11,13])))
  (.plucker 6 0 2 4 7)) (.branch 4 6 7 (.branch 1 4 6 (.plucker 4 0 1 6 7) (.branch 1 2 5
  (.branch 1 3 5
  (.cycle [0,21,10,16,24,11,22,12,3,17,5,15,8,1,19,9,27,2,7,23,4,20,26,13,6,14,25,18])
  (.plucker 1 0 2 3 5)) (.branch 1 2 6 (.plucker 1 0 2 5 6)
  (.cycle [0,21,22,12,15,11,14,5,10,27,9,4,17,23,2,24,16,3,13,25,8,1,18,26,20,6,7,19]))))
  (.branch 3 6 7 (.plucker 6 0 3 4 7) (.branch 1 6 7 (.plucker 7 0 1 4 6) (.branch 1 2 5
  (.branch 1 3 5
  (.cycle [0,14,26,11,4,16,10,20,1,18,6,19,9,15,8,24,2,7,27,3,12,23,13,25,17,5,21,22])
  (.plucker 1 0 2 3 5)) (.branch 1 2 6 (.plucker 1 0 2 5 6)
  (.cycle [0,14,26,11,15,12,16,3,17,23,2,22,20,7,19,6,10,1,21,5,9,25,18,27,8,4,13,24])))))))))
  )))))))))))))

private lemma eval_tree8A1 :
    evalPlanarSignTree 8 (allIndexPairs 8) [(5, 6, 7, true), (1, 2, 3, false)] tree8A1 = true :=
  rfl

/-- Any strictly increasing triple of indices under a bijection `p : Fin n ≃ ↥P` into a
general-position point set `P` has strictly negative or strictly positive orientation determinant.
-/
theorem orientDet_equiv_lt_or_gt {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (p : Fin n ≃ ↥P) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    orientDet (p a).1 (p b).1 (p c).1 < 0 ∨ 0 < orientDet (p a).1 (p b).1 (p c).1 := by
  have hne : ∀ {u v : Fin n}, u < v → (p u).1 ≠ (p v).1 :=
    fun huv h ↦ huv.ne (p.injective (Subtype.ext h))
  exact lt_or_gt_of_ne (isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    (p a).2 (p b).2 (p c).2 (hne hab) (hne hbc) (hne (lt_trans hab hbc)))

/-- Prepends a positive orientation-sign constraint `(a, b, c, true)` to a valid `SignCtxHolds`
context. -/
theorem signCtxHolds_pos_cons {n : ℕ} {sgn : ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {a b c : ℕ}
    (han : a < n) (hbn : b < n) (hcn : c < n)
    (h : 0 < sgn * orientDet (q ⟨a, han⟩) (q ⟨b, hbn⟩) (q ⟨c, hcn⟩))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds sgn q ctx) :
    SignCtxHolds sgn q ((a, b, c, true) :: ctx) :=
  (signCtxHolds_cons sgn q a b c true ctx).mpr ⟨fun _ _ _ ↦ h, hctx⟩

/-- Prepends a negative orientation-sign constraint `(a, b, c, false)` to a valid `SignCtxHolds`
context. -/
theorem signCtxHolds_neg_cons {n : ℕ} {sgn : ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} {a b c : ℕ}
    (han : a < n) (hbn : b < n) (hcn : c < n)
    (h : sgn * orientDet (q ⟨a, han⟩) (q ⟨b, hbn⟩) (q ⟨c, hcn⟩) < 0)
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds sgn q ctx) :
    SignCtxHolds sgn q ((a, b, c, false) :: ctx) :=
  (signCtxHolds_cons sgn q a b c false ctx).mpr ⟨fun _ _ _ ↦ h, hctx⟩

/-- For any general-position `8`-point set `P` and radial bijection `p : Fin 8 ≃ ↥P` in positive
(`sgn = 1`) or reflected negative (`sgn = -1`) radial orientation around `p 0`, if
`sgn * orientDet (p 1) (p 2) (p 3) < 0` and `0 < sgn * orientDet (p 5) (p 6) (p 7)`, then
`segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_eight_of_turn123_neg_h567_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (p : Fin 8 ≃ ↥P) {sgn : ℝ}
    (hsgn :
      (sgn = 1 ∧ ∀ ⦃i j : Fin 8⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j)) ∨
      (sgn = -1 ∧ ∀ ⦃i j : Fin 8⦄, 0 < i → i < j → orientDet (p 0) (p i) (p j) < 0))
    (h123 : sgn * orientDet (p 1).1 (p 2).1 (p 3).1 < 0)
    (h567 : 0 < sgn * orientDet (p 5).1 (p 6).1 (p 7).1) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  let q : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))
  have hctx1 : SignCtxHolds sgn q [(1, 2, 3, false)] :=
    signCtxHolds_neg_cons (q := q) (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) h123 (signCtxHolds_nil sgn q)
  exact hasSpanningCycle_of_evalPlanarSignTree hP p hsgn
    (signCtxHolds_pos_cons (q := q) (a := 5) (b := 6) (c := 7)
      (by decide) (by decide) (by decide) h567 hctx1)
    eval_tree8A1

end EightPointOuterA1

end Papers.arxiv_2303_16700
