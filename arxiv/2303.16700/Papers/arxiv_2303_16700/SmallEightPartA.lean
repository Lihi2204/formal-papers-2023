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

public import Papers.arxiv_2303_16700.SmallEightOuterA1

/-!
# Eight-Point Spanning Cycles: Clockwise Outer-Turn Regimes

Establishes spanning cycles in `segmentDisjointnessGraph P` for general-position planar point sets
$P \subset \mathbb{R}^2$ with $|P| = 8$ whenever either outer consecutive non-pivot triple
`(1, 2, 3)` or `(5, 6, 7)` of `radialOrderEquiv` makes a strict clockwise turn (`orientDet < 0`),
adapted from Section 2.3 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness
graphs of segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v2`).

The `(1, 2, 3)` clockwise regime combines the positive `(5, 6, 7)` outer-turn certificate from
`SmallEightOuterA1` (`hasSpanningCycle_eight_of_turn123_neg_h567_pos`) with two `PlanarSignTree`
certificates (`713` and `325` nodes) for clockwise `(5, 6, 7)`, and the symmetric `(5, 6, 7)`
clockwise regime follows via `radialReflect` without duplicating certificate evaluation.

## Main declarations

- `hasSpanningCycle_eight_of_turn123_neg`: existence of a spanning cycle in
  `segmentDisjointnessGraph P` when `P.card = 8` and the radial triple `(1, 2, 3)` has negative
  orientation determinant.
- `hasSpanningCycle_eight_of_turn567_neg`: existence of a spanning cycle in
  `segmentDisjointnessGraph P` when `P.card = 8` and the radial triple `(5, 6, 7)` has negative
  orientation determinant.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450): orientation-sign
  decision-tree verification of spanning cycles of $D(P)$ for $|P| = 8$ in the outer-turn
  clockwise regimes (`hasSpanningCycle_eight_of_turn123_neg`,
  `hasSpanningCycle_eight_of_turn567_neg`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

section EightPointOuterTurns

private def tree8A2Pos : PlanarSignTree :=
  (.branch 1 3 7 (.branch 2 3 7 (.branch 2 4 5 (.branch 2 3 5 (.branch 1 2 7 (.branch 3 4 5
  (.branch 1 6 7 (.branch 1 5 6 (.branch 1 5 7 (.branch 1 2 5 (.branch 1 3 5 (.branch 1 2 6
  (.branch 1 3 6 (.branch 2 3 6 (.branch 1 4 5 (.branch 1 4 6
  (.cycle [0,17,8,16,12,20,1,21,7,19,11,15,18,4,9,25,3,26,2,24,13,23,6,22,5,14,10,27])
  (.plucker 1 0 4 5 6)) (.plucker 5 0 1 2 4)) (.plucker 2 0 1 3 6)) (.plucker 1 0 2 3 6))
  (.plucker 1 0 2 5 6)) (.plucker 1 0 2 3 5)) (.branch 1 2 4 (.plucker 2 0 1 4 5)
  (.branch 1 4 7 (.branch 2 4 7 (.branch 2 5 7
  (.cycle [0,21,7,24,2,23,12,20,1,25,3,27,10,16,26,11,6,19,17,22,13,4,9,15,18,5,8,14])
  (.plucker 2 0 1 5 7)) (.plucker 2 0 1 4 7)) (.plucker 1 0 2 4 7)))) (.plucker 1 0 5 6 7))
  (.plucker 6 0 1 5 7)) (.branch 1 2 6 (.branch 1 3 6 (.branch 2 3 6 (.branch 2 6 7
  (.plucker 6 0 1 2 7) (.branch 3 6 7 (.plucker 6 0 1 3 7) (.branch 1 2 4 (.branch 1 3 4
  (.branch 1 2 5 (.branch 1 3 5
  (.cycle [0,16,21,11,17,5,12,13,9,4,14,10,18,15,27,19,6,20,1,22,2,23,7,24,8,25,3,26])
  (.plucker 1 0 2 3 5)) (.plucker 2 0 1 4 5)) (.plucker 1 0 2 3 4)) (.branch 1 4 6
  (.branch 1 4 7
  (.cycle [0,20,7,21,16,9,17,11,24,2,23,1,19,27,10,6,15,18,4,8,14,12,5,22,13,25,3,26])
  (.plucker 1 0 2 4 7)) (.plucker 1 0 2 4 6))))) (.plucker 2 0 1 3 6)) (.plucker 1 0 2 3 6))
  (.plucker 1 0 2 6 7))) (.branch 1 2 5 (.branch 1 3 5 (.branch 1 3 4 (.branch 1 4 5
  (.branch 1 6 7 (.branch 1 5 6 (.branch 1 2 6 (.branch 1 3 6 (.branch 1 4 6 (.branch 1 4 7
  (.cycle [0,17,8,16,12,20,1,21,7,25,3,27,2,23,6,15,18,4,9,26,5,10,14,19,11,22,13,24])
  (.plucker 1 0 4 6 7)) (.plucker 1 0 4 5 6)) (.plucker 1 0 2 3 6)) (.plucker 1 0 2 5 6))
  (.plucker 6 0 1 5 7)) (.branch 1 2 6 (.branch 1 3 6 (.branch 2 3 6 (.branch 2 6 7
  (.plucker 6 0 1 2 7)
  (.cycle [0,16,21,11,17,5,12,13,24,2,23,1,20,7,22,6,9,19,14,10,18,4,27,15,8,25,3,26]))
  (.plucker 2 0 1 3 6)) (.plucker 1 0 2 3 6)) (.plucker 1 0 2 6 7))) (.plucker 5 0 1 2 4))
  (.plucker 3 0 1 4 5)) (.plucker 1 0 2 3 5)) (.branch 1 5 7 (.branch 1 2 4
  (.plucker 2 0 1 4 5) (.branch 1 4 7 (.branch 2 4 7 (.branch 2 5 7 (.branch 1 5 6
  (.cycle [0,20,1,21,7,24,2,23,6,11,26,16,10,27,4,9,15,18,17,8,14,5,19,12,22,13,3,25])
  (.plucker 5 0 1 6 7)) (.plucker 2 0 1 5 7)) (.plucker 2 0 1 4 7)) (.plucker 1 0 2 4 7)))
  (.plucker 1 0 2 5 7)))) (.branch 3 4 6 (.branch 2 3 6 (.branch 2 4 6 (.branch 1 5 7
  (.branch 1 2 5 (.plucker 1 0 2 5 7) (.branch 1 2 4 (.plucker 2 0 1 4 5) (.branch 2 5 7
  (.branch 2 4 7
  (.cycle [0,20,1,12,19,17,10,5,9,15,8,3,25,14,27,4,18,16,26,11,6,23,13,22,2,24,7,21])
  (.plucker 2 0 4 5 7)) (.plucker 5 0 1 2 7)))) (.branch 1 3 5 (.branch 3 5 7
  (.plucker 5 0 1 3 7) (.branch 1 6 7 (.plucker 7 0 1 5 6) (.branch 1 3 6 (.branch 1 4 6
  (.cycle [0,17,8,16,12,15,18,11,24,2,22,1,20,7,19,5,9,4,21,10,27,3,26,13,23,6,14,25])
  (.plucker 6 0 1 3 4)) (.plucker 1 0 3 6 7)))) (.plucker 1 0 3 5 7))) (.plucker 4 0 2 3 6))
  (.plucker 3 0 2 4 6)) (.branch 2 5 7 (.branch 1 2 5 (.plucker 2 0 1 5 7) (.branch 1 2 4
  (.plucker 2 0 1 4 5) (.branch 2 4 7 (.branch 2 5 6 (.branch 2 3 6 (.branch 2 4 6
  (.branch 1 4 7 (.branch 3 5 6 (.branch 3 4 5 (.plucker 3 0 4 5 6) (.branch 4 5 6
  (.branch 1 6 7 (.branch 1 2 6 (.plucker 1 0 2 6 7)
  (.cycle [0,21,1,11,17,10,16,9,15,8,4,18,12,20,3,27,14,19,5,26,2,24,7,22,6,23,13,25]))
  (.branch 1 3 6
  (.cycle [0,21,11,6,10,17,9,15,8,4,27,14,20,3,25,2,23,13,24,1,12,18,16,19,5,22,7,26])
  (.plucker 1 0 3 6 7))) (.plucker 5 0 3 4 6))) (.branch 3 5 7 (.plucker 5 0 3 6 7)
  (.branch 1 3 5 (.branch 3 6 7 (.plucker 6 0 3 5 7)
  (.cycle [0,23,2,24,13,25,3,27,14,20,4,9,15,8,17,10,21,11,6,16,19,1,12,18,5,22,7,26]))
  (.plucker 3 0 1 5 7)))) (.branch 1 3 4 (.branch 3 4 7 (.plucker 4 0 1 3 7) (.branch 1 4 6
  (.branch 1 3 6
  (.cycle [0,21,3,12,14,20,9,4,27,15,8,17,10,5,19,16,18,11,6,25,1,22,13,23,2,24,7,26])
  (.plucker 1 0 3 4 6)) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.cycle [0,21,3,12,14,11,1,20,9,4,27,15,18,17,10,16,19,5,8,24,2,26,7,22,6,23,13,25]))))
  (.plucker 1 0 3 4 7))) (.plucker 2 0 4 5 6)) (.plucker 2 0 3 5 6)) (.plucker 5 0 2 6 7))
  (.plucker 2 0 4 5 7)))) (.branch 3 5 7 (.plucker 5 0 2 3 7) (.branch 1 3 5 (.branch 4 5 7
  (.plucker 5 0 2 4 7) (.branch 1 5 7 (.plucker 7 0 1 2 5) (.branch 1 6 7 (.plucker 7 0 1 5 6)
  (.branch 1 3 6 (.branch 2 3 6
  (.cycle [0,17,4,9,20,14,26,18,15,24,2,23,13,22,5,10,21,11,6,7,19,1,12,16,8,25,3,27])
  (.plucker 3 0 1 2 6)) (.plucker 1 0 3 6 7))))) (.plucker 3 0 1 5 7))))))
  (.plucker 2 0 3 4 5)) (.branch 3 4 5 (.plucker 4 0 2 3 5) (.branch 2 4 7 (.branch 2 5 7
  (.branch 4 5 7 (.branch 2 5 6 (.branch 4 5 6 (.branch 1 3 5 (.branch 2 3 5 (.branch 2 3 6
  (.branch 1 3 4 (.branch 3 5 7 (.branch 1 5 7 (.branch 1 5 6 (.branch 1 3 6 (.branch 3 5 6
  (.branch 1 2 4
  (.cycle [0,21,1,20,7,2,24,15,23,13,3,25,9,4,18,17,22,27,10,5,8,16,26,11,6,14,12,19])
  (.branch 1 2 5 (.plucker 2 0 1 4 5) (.branch 1 4 5 (.plucker 4 0 1 2 5) (.branch 4 6 7
  (.branch 2 6 7 (.branch 1 2 7
  (.cycle [0,21,7,20,17,18,4,9,5,22,2,24,15,12,13,25,3,27,1,10,14,8,16,26,11,6,19,23])
  (.cycle [0,21,7,20,17,11,19,12,1,9,4,18,5,22,2,24,15,23,10,16,6,13,25,3,26,8,14,27]))
  (.plucker 7 0 2 4 6)) (.branch 2 4 6 (.branch 2 6 7 (.branch 1 2 7
  (.cycle [0,21,7,20,17,18,4,9,25,2,22,16,24,1,10,3,27,13,12,15,5,8,14,26,11,6,19,23])
  (.cycle [0,21,7,20,17,11,19,12,1,9,4,18,16,22,2,24,5,10,14,25,6,13,23,26,3,8,15,27]))
  (.branch 3 6 7 (.plucker 6 0 2 3 7) (.branch 3 4 6 (.branch 1 4 6 (.branch 1 2 7
  (.cycle [0,21,11,17,10,3,15,12,13,4,9,16,24,20,22,2,27,1,18,25,6,7,19,23,8,5,14,26])
  (.cycle [0,21,11,18,4,9,17,10,16,22,20,1,12,19,14,27,2,24,5,15,3,7,25,6,8,23,13,26]))
  (.plucker 4 0 1 3 6)) (.branch 3 4 7 (.plucker 3 0 4 6 7) (.branch 1 2 6 (.branch 1 4 6
  (.branch 1 2 7
  (.cycle [0,17,10,24,2,22,16,21,11,15,12,13,4,9,5,18,25,1,20,3,26,7,23,6,8,14,19,27])
  (.cycle [0,17,10,16,21,9,4,18,11,15,24,2,22,5,13,27,3,20,7,25,6,14,8,26,23,1,12,19]))
  (.plucker 1 0 2 4 6))
  (.cycle [0,17,10,24,2,22,13,4,27,15,3,20,14,25,8,5,18,7,6,11,21,23,1,26,9,16,12,19]))))))
  (.plucker 4 0 2 6 7)))))) (.plucker 5 0 3 6 7)) (.plucker 1 0 3 5 6)) (.plucker 5 0 1 6 7))
  (.plucker 5 0 1 3 7)) (.branch 3 4 7 (.plucker 3 0 4 5 7) (.branch 3 6 7
  (.plucker 7 0 3 5 6) (.branch 1 3 6 (.branch 1 2 6 (.branch 1 5 6 (.branch 2 6 7
  (.branch 1 2 7
  (.cycle [0,20,17,18,4,9,25,2,24,1,22,27,7,3,19,11,13,12,16,26,14,5,10,21,15,6,8,23])
  (.plucker 2 0 1 6 7)) (.branch 2 4 6 (.branch 1 4 6 (.branch 4 6 7 (.plucker 6 0 2 4 7)
  (.branch 1 2 4 (.branch 1 2 7
  (.cycle [0,20,1,23,2,24,15,3,26,16,18,17,11,19,7,27,4,8,22,5,10,21,9,6,13,12,14,25])
  (.plucker 2 0 1 4 7)) (.branch 1 2 5 (.plucker 2 0 1 4 5) (.branch 1 4 5
  (.plucker 4 0 1 2 5) (.branch 1 2 7 (.branch 1 4 7
  (.cycle [0,20,1,10,23,2,26,3,15,24,16,8,17,9,25,21,4,7,5,18,12,13,22,27,14,6,11,19])
  (.plucker 1 0 2 4 7)) (.branch 1 6 7 (.plucker 1 0 2 6 7)
  (.cycle [0,20,1,12,16,9,4,18,17,10,23,2,24,15,11,19,6,13,22,27,3,7,21,25,8,5,14,26])))))))
  (.plucker 6 0 1 2 4)) (.plucker 2 0 4 6 7))) (.plucker 6 0 1 2 5)) (.branch 1 2 5
  (.plucker 2 0 1 5 6) (.branch 1 4 5 (.plucker 5 0 1 2 4) (.branch 3 5 6 (.branch 1 5 6
  (.branch 1 4 6 (.branch 1 2 4 (.plucker 1 0 2 4 6) (.branch 2 4 6 (.branch 1 4 7
  (.branch 1 5 7
  (.cycle [0,20,1,11,18,12,22,17,9,4,13,24,2,25,7,26,16,6,19,23,8,3,15,27,10,5,14,21])
  (.plucker 1 0 4 5 7)) (.branch 1 2 7 (.plucker 1 0 2 4 7)
  (.cycle [0,20,26,2,24,15,23,13,4,27,3,12,14,10,17,8,5,7,18,25,1,9,19,6,11,21,16,22])))
  (.plucker 4 0 1 2 6))) (.branch 3 4 6 (.plucker 4 0 1 3 6) (.branch 1 6 7 (.branch 1 5 7
  (.cycle [0,16,10,17,11,24,2,22,13,4,27,15,23,1,18,5,8,26,3,21,7,19,12,20,9,6,14,25])
  (.plucker 1 0 5 6 7)) (.branch 1 2 7 (.plucker 1 0 2 6 7)
  (.cycle [0,17,9,20,14,4,18,25,2,24,13,22,7,27,15,3,11,6,19,5,12,16,8,26,1,10,21,23])))))
  (.plucker 5 0 1 3 6)) (.branch 3 4 6 (.plucker 3 0 4 5 6) (.branch 4 6 7 (.branch 2 6 7
  (.branch 1 4 7 (.branch 1 5 7
  (.cycle [0,16,10,17,18,12,19,9,4,14,5,13,27,2,22,20,24,7,3,15,6,11,21,25,1,8,23,26])
  (.plucker 1 0 4 5 7)) (.branch 1 2 4 (.plucker 4 0 1 2 7) (.branch 1 2 7
  (.plucker 1 0 2 4 7)
  (.cycle [0,16,10,17,11,24,2,22,13,4,9,20,15,5,18,6,19,23,7,21,25,1,12,3,26,8,14,27]))))
  (.plucker 7 0 2 4 6)) (.branch 2 4 6 (.branch 1 2 4 (.plucker 2 0 1 4 6) (.branch 1 4 6
  (.branch 1 5 6 (.branch 1 4 7 (.branch 1 5 7
  (.cycle [0,17,9,4,20,15,3,13,25,2,27,14,10,21,23,1,8,24,5,26,7,18,12,19,11,6,16,22])
  (.plucker 1 0 4 5 7)) (.branch 1 2 7 (.plucker 1 0 2 4 7)
  (.cycle [0,17,9,4,20,15,24,2,23,10,16,18,11,6,13,22,5,19,7,21,25,1,12,3,26,8,14,27])))
  (.plucker 1 0 4 5 6)) (.branch 1 4 7 (.plucker 4 0 1 6 7)
  (.cycle [0,17,18,4,13,24,2,25,7,20,15,27,22,5,9,16,19,6,11,14,8,26,1,10,3,12,23,21]))))
  (.plucker 4 0 2 6 7)))))))) (.plucker 3 0 1 6 7))))) (.plucker 3 0 1 4 5))
  (.plucker 2 0 3 5 6)) (.plucker 3 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 3 5)
  (.branch 1 5 7 (.branch 3 5 7 (.branch 1 4 5 (.plucker 5 0 1 2 4) (.branch 1 5 6
  (.branch 3 5 6 (.branch 3 6 7 (.branch 1 6 7
  (.cycle [0,16,26,11,6,9,4,14,5,15,23,2,24,13,22,7,21,25,12,20,1,18,10,17,8,3,19,27])
  (.plucker 7 0 1 3 6)) (.branch 1 3 6 (.branch 2 3 6 (.branch 2 3 5 (.branch 1 2 6
  (.branch 1 6 7
  (.cycle [0,17,18,4,9,25,12,20,7,21,11,15,24,2,22,1,23,6,14,19,16,8,5,26,3,10,13,27])
  (.cycle [0,20,7,21,16,8,4,9,25,14,5,12,19,17,11,15,3,26,18,6,22,1,23,2,24,10,13,27]))
  (.branch 1 6 7
  (.cycle [0,16,21,11,17,18,4,9,5,14,19,12,20,7,22,2,24,15,6,23,10,1,25,8,26,3,13,27])
  (.cycle [0,17,18,4,9,25,14,5,12,19,11,21,16,8,15,24,1,20,6,7,22,2,23,26,3,10,13,27])))
  (.branch 1 2 6 (.branch 1 6 7
  (.cycle [0,17,18,4,9,25,12,20,7,21,11,15,24,2,22,1,23,6,14,19,16,8,5,26,3,10,13,27])
  (.cycle [0,16,21,11,17,18,4,9,25,14,5,12,19,24,15,20,7,2,22,6,8,1,23,26,3,10,13,27]))
  (.branch 1 6 7
  (.cycle [0,16,21,11,17,18,4,9,5,14,19,12,20,7,22,6,8,25,1,24,15,2,23,26,3,10,13,27])
  (.cycle [0,17,18,4,9,25,14,5,12,19,11,21,16,8,3,7,20,26,1,22,6,13,23,10,24,2,15,27]))))
  (.plucker 3 0 1 2 6)) (.plucker 3 0 1 6 7))) (.plucker 5 0 1 3 6)) (.plucker 5 0 1 6 7)))
  (.plucker 3 0 1 5 7)) (.plucker 1 0 3 5 7)))) (.plucker 5 0 2 4 6)) (.plucker 5 0 2 6 7))
  (.plucker 4 0 2 5 7)) (.plucker 2 0 4 5 7)) (.branch 3 4 7 (.plucker 4 0 2 3 7)
  (.branch 1 3 4 (.branch 1 4 6 (.branch 1 3 6 (.branch 2 3 6 (.branch 1 4 7 (.branch 1 2 4
  (.branch 1 2 6 (.branch 1 2 7 (.branch 1 4 5 (.branch 1 2 5 (.branch 1 3 5 (.branch 2 3 5
  (.branch 1 6 7 (.branch 1 5 6
  (.cycle [0,16,12,20,1,21,14,10,18,4,27,2,24,7,23,6,11,19,3,17,8,15,5,22,13,25,9,26])
  (.plucker 6 0 1 5 7))
  (.cycle [0,16,6,20,1,23,2,22,7,24,11,17,3,21,14,19,9,15,8,25,13,4,27,10,5,12,18,26]))
  (.plucker 2 0 1 3 5)) (.plucker 1 0 2 3 5)) (.plucker 1 0 2 4 5)) (.branch 1 5 6
  (.branch 1 5 7
  (.cycle [0,16,8,17,9,21,14,4,27,10,24,2,25,3,15,12,19,1,20,7,23,6,13,22,5,18,11,26])
  (.plucker 1 0 4 5 7)) (.plucker 1 0 4 5 6))) (.plucker 1 0 2 4 7)) (.plucker 1 0 2 4 6))
  (.plucker 4 0 1 2 7)) (.branch 1 6 7 (.plucker 1 0 4 6 7)
  (.cycle [0,16,8,17,3,12,23,2,25,1,20,7,24,11,21,9,4,18,26,14,19,5,15,6,10,27,13,22])))
  (.plucker 3 0 1 2 6)) (.plucker 1 0 3 4 6)) (.branch 3 4 6 (.plucker 4 0 1 3 6)
  (.branch 1 2 6 (.branch 1 3 6 (.branch 1 2 4 (.branch 2 3 6 (.branch 2 4 6
  (.plucker 4 0 1 2 6) (.branch 1 2 5 (.branch 1 3 5 (.branch 2 3 5 (.branch 1 5 7
  (.branch 1 2 7
  (.cycle [0,17,9,16,3,11,26,2,24,1,21,14,20,7,19,12,15,5,10,6,22,8,23,13,25,18,4,27])
  (.plucker 1 0 2 5 7)) (.branch 2 5 7 (.plucker 5 0 1 2 7) (.branch 3 5 7
  (.plucker 5 0 1 3 7) (.branch 1 6 7 (.plucker 7 0 1 5 6)
  (.cycle [0,16,9,15,21,11,17,10,27,2,24,1,20,3,19,14,4,12,25,18,26,5,7,22,8,6,13,23])))))
  (.plucker 2 0 1 3 5)) (.plucker 1 0 2 3 5)) (.branch 1 4 5 (.plucker 1 0 2 4 5)
  (.branch 1 5 6 (.branch 2 5 6 (.branch 4 5 6 (.branch 1 6 7 (.branch 1 2 7
  (.cycle [0,17,9,21,14,4,18,26,2,25,1,20,12,16,10,5,15,11,24,8,22,6,13,23,19,3,7,27])
  (.plucker 1 0 2 6 7)) (.branch 1 4 7 (.plucker 1 0 4 6 7)
  (.cycle [0,17,11,15,23,12,5,10,16,19,3,21,9,20,14,26,2,24,13,4,27,8,1,22,6,7,18,25])))
  (.plucker 5 0 1 4 6)) (.plucker 2 0 1 5 6)) (.plucker 1 0 2 5 6))))) (.plucker 2 0 1 3 6))
  (.plucker 1 0 2 4 6)) (.plucker 1 0 2 3 6)) (.branch 1 2 4 (.branch 2 4 6
  (.plucker 2 0 1 4 6) (.branch 3 5 7 (.branch 4 5 7 (.branch 3 5 6 (.branch 4 5 6
  (.branch 1 4 5 (.plucker 4 0 1 5 6) (.branch 1 5 7 (.branch 1 5 6 (.branch 1 2 5
  (.plucker 1 0 2 5 6) (.branch 2 5 6 (.branch 2 5 7 (.branch 1 2 7
  (.cycle [0,16,10,17,9,21,3,11,14,20,26,2,24,15,12,13,4,27,18,5,19,1,22,7,23,6,8,25])
  (.cycle [0,17,10,16,9,21,3,11,14,20,26,2,24,15,5,13,4,8,22,27,18,25,1,12,19,6,7,23]))
  (.plucker 5 0 1 2 7)) (.plucker 5 0 1 2 6))) (.plucker 5 0 1 6 7)) (.plucker 7 0 1 3 5)))
  (.plucker 5 0 3 4 6)) (.plucker 5 0 3 6 7)) (.plucker 5 0 3 4 7)) (.branch 1 3 5
  (.branch 2 3 5 (.branch 3 6 7 (.plucker 7 0 3 5 6) (.branch 1 3 6 (.branch 2 3 6
  (.branch 2 5 7 (.branch 4 5 7 (.branch 2 5 6 (.branch 1 2 5 (.plucker 2 0 1 5 6)
  (.branch 1 4 5 (.plucker 1 0 2 4 5) (.branch 4 5 6 (.branch 2 6 7 (.branch 4 6 7
  (.branch 1 6 7 (.branch 1 5 6 (.branch 1 5 7
  (.cycle [0,17,11,24,2,22,13,4,18,1,20,12,25,7,23,26,3,8,15,27,9,5,19,6,14,10,16,21])
  (.plucker 1 0 5 6 7)) (.plucker 6 0 1 5 7)) (.branch 1 2 7 (.plucker 1 0 2 6 7)
  (.cycle [0,17,11,14,20,24,2,22,13,4,9,15,27,18,25,6,7,19,3,8,5,12,16,26,1,10,21,23])))
  (.plucker 6 0 2 4 7)) (.branch 1 2 7 (.plucker 2 0 1 6 7)
  (.cycle [0,17,10,16,12,1,11,3,20,9,4,18,25,2,24,13,26,14,19,27,7,5,21,22,6,8,15,23])))
  (.plucker 5 0 2 4 6)))) (.plucker 5 0 2 6 7)) (.plucker 5 0 2 4 7)) (.branch 2 6 7
  (.plucker 7 0 2 5 6) (.branch 1 2 7 (.plucker 2 0 1 6 7)
  (.cycle [0,24,2,22,17,23,13,26,18,4,9,16,12,1,11,21,10,5,15,8,25,3,20,6,7,19,14,27]))))
  (.plucker 3 0 1 2 6)) (.plucker 3 0 1 6 7))) (.plucker 3 0 1 2 5)) (.plucker 3 0 1 5 7))))
  (.branch 1 2 5 (.plucker 2 0 1 4 5) (.branch 1 2 7 (.plucker 2 0 1 4 7) (.branch 1 4 5
  (.plucker 4 0 1 2 5) (.branch 1 4 7 (.plucker 4 0 1 2 7) (.branch 1 5 7
  (.cycle [0,16,6,15,5,13,22,2,23,8,17,10,24,7,20,3,11,26,14,12,19,1,21,9,25,18,4,27])
  (.branch 1 3 5
  (.cycle [0,16,6,11,14,10,21,9,20,1,19,5,15,12,22,13,24,2,23,8,17,3,25,7,26,18,4,27])
  (.plucker 1 0 3 5 7))))))))))) (.plucker 3 0 1 4 7)))))) (.plucker 3 0 1 2 7))
  (.branch 1 2 7 (.plucker 1 0 2 3 7) (.branch 2 5 7 (.branch 1 2 5 (.plucker 2 0 1 5 7)
  (.branch 2 5 6 (.branch 2 6 7 (.branch 1 2 6 (.plucker 2 0 1 6 7) (.branch 4 6 7
  (.branch 4 5 6 (.branch 4 5 7 (.branch 1 3 4 (.branch 1 4 7 (.plucker 1 0 3 4 7)
  (.cycle [0,15,27,22,2,23,26,16,10,17,11,24,25,3,12,13,4,9,21,1,20,7,18,5,19,6,8,14]))
  (.branch 1 2 4 (.plucker 1 0 2 3 4) (.branch 1 5 7 (.branch 1 3 5 (.plucker 1 0 3 5 7)
  (.branch 3 5 7 (.branch 1 5 6 (.branch 3 5 6 (.branch 2 3 5
  (.cycle [0,21,10,16,19,17,11,1,12,2,23,26,20,6,15,27,3,13,9,4,14,5,18,7,22,8,24,25])
  (.cycle [0,16,10,17,11,6,19,27,15,21,1,12,13,3,8,22,5,14,4,9,25,18,26,20,7,23,2,24]))
  (.plucker 5 0 1 3 6)) (.plucker 5 0 1 6 7)) (.plucker 5 0 1 3 7)))
  (.cycle [0,21,1,11,17,10,16,26,23,2,24,25,3,8,14,27,15,12,19,5,22,7,20,6,18,4,9,13]))))
  (.plucker 4 0 5 6 7)) (.plucker 6 0 4 5 7)) (.branch 2 4 6 (.branch 1 2 4
  (.plucker 2 0 1 4 6) (.branch 2 3 6 (.branch 2 3 7 (.branch 2 4 7 (.branch 3 4 7
  (.branch 1 3 4 (.plucker 3 0 1 4 7) (.branch 3 4 6 (.branch 4 5 7 (.branch 4 5 6
  (.branch 3 5 6
  (.cycle [0,15,27,3,26,14,4,8,16,10,5,19,17,11,6,18,25,13,12,2,9,21,1,23,7,22,20,24])
  (.plucker 6 0 3 4 5)) (.plucker 4 0 5 6 7)) (.branch 2 4 5
  (.cycle [0,21,9,15,27,3,13,12,2,23,17,11,1,10,16,22,5,26,14,8,4,18,6,19,7,20,24,25])
  (.plucker 4 0 2 5 7))) (.plucker 4 0 3 6 7))) (.branch 1 4 7 (.plucker 7 0 1 3 4)
  (.branch 1 6 7 (.plucker 7 0 1 4 6)
  (.cycle [0,15,27,10,16,9,4,14,21,3,26,2,25,17,11,1,8,24,13,23,12,20,6,18,5,19,7,22]))))
  (.plucker 2 0 4 6 7)) (.plucker 2 0 3 6 7)) (.plucker 2 0 3 4 6))) (.plucker 6 0 2 4 7))))
  (.branch 1 6 7 (.plucker 7 0 1 2 6) (.branch 1 4 6 (.branch 4 6 7 (.plucker 6 0 1 4 7)
  (.branch 2 4 5 (.branch 1 2 4 (.plucker 2 0 1 4 5) (.branch 2 3 5 (.branch 2 3 6
  (.branch 2 3 7
  (.cycle [0,20,12,16,21,1,23,2,25,3,26,13,24,11,6,10,17,19,7,22,27,9,4,14,8,5,15,18])
  (.plucker 2 0 3 5 7)) (.plucker 2 0 3 5 6)) (.plucker 2 0 3 4 5))) (.branch 3 4 5
  (.plucker 4 0 2 3 5) (.branch 1 4 5 (.plucker 5 0 1 2 4)
  (.cycle [0,17,10,14,19,3,25,2,23,15,24,11,6,16,26,7,21,1,20,12,13,22,8,5,18,4,9,27])))))
  (.branch 1 4 7 (.plucker 1 0 4 6 7) (.branch 2 4 6 (.branch 2 3 6 (.branch 1 2 4
  (.plucker 4 0 1 2 6) (.branch 1 2 6 (.plucker 1 0 2 4 6) (.branch 3 6 7 (.plucker 6 0 2 3 7)
  (.branch 4 6 7 (.plucker 6 0 2 4 7) (.branch 3 5 7
  (.cycle [0,17,10,21,16,24,2,25,3,11,14,8,4,9,27,15,5,19,1,22,6,18,7,20,26,13,12,23])
  (.branch 2 3 5
  (.cycle [0,17,10,16,24,2,26,3,11,14,8,15,5,9,4,21,25,13,12,20,1,23,6,18,7,19,27,22])
  (.plucker 5 0 2 3 7))))))) (.plucker 2 0 3 4 6)) (.branch 2 4 5 (.plucker 2 0 4 5 6)
  (.branch 2 4 7 (.plucker 2 0 4 6 7) (.branch 3 4 5 (.plucker 4 0 2 3 5) (.branch 3 4 6
  (.plucker 4 0 2 3 6)
  (.cycle [0,21,14,20,12,16,26,2,24,15,23,17,10,27,9,4,7,19,1,8,3,11,6,25,18,5,13,22])))))))))
  ) (.plucker 5 0 2 6 7))) (.branch 1 5 7 (.plucker 7 0 1 2 5) (.branch 1 6 7
  (.plucker 7 0 1 5 6) (.branch 2 6 7 (.plucker 7 0 2 5 6) (.branch 2 3 7 (.branch 2 3 5
  (.branch 2 3 6 (.branch 3 5 7 (.plucker 5 0 2 3 7) (.branch 3 6 7 (.plucker 6 0 2 3 7)
  (.branch 1 4 5 (.branch 4 5 7 (.plucker 5 0 1 4 7) (.branch 4 6 7 (.plucker 7 0 4 5 6)
  (.branch 1 5 6
  (.cycle [0,16,21,15,12,20,1,19,5,10,24,25,17,8,3,7,2,23,13,22,6,11,26,9,4,14,27,18])
  (.branch 4 5 6 (.plucker 5 0 1 4 6)
  (.cycle [0,16,21,15,12,20,1,19,5,17,8,3,7,26,14,4,11,6,18,27,9,25,2,22,13,23,10,24])))))
  (.branch 1 4 7 (.plucker 1 0 4 5 7) (.branch 3 5 6 (.branch 2 5 6 (.branch 1 4 6
  (.branch 1 5 6
  (.cycle [0,14,4,9,26,11,24,2,22,13,23,10,3,7,27,15,21,16,19,5,17,8,6,18,1,20,12,25])
  (.plucker 1 0 4 5 6)) (.branch 2 4 6 (.branch 1 2 4 (.plucker 4 0 1 2 6)
  (.cycle [0,17,8,14,4,9,25,21,15,27,10,3,11,6,20,26,7,2,23,13,24,1,18,5,19,12,16,22]))
  (.cycle [0,24,2,22,13,23,7,21,15,27,10,3,11,6,16,19,1,18,4,8,17,25,9,26,5,12,14,20])))
  (.plucker 5 0 2 3 6)) (.branch 1 3 6
  (.cycle [0,24,2,23,13,22,1,18,4,9,26,3,10,20,7,27,19,12,14,5,15,21,11,6,16,8,17,25])
  (.branch 1 2 6 (.plucker 1 0 2 3 6)
  (.cycle [0,24,2,11,13,23,1,22,12,14,4,18,5,9,26,3,10,27,19,6,7,20,15,21,16,8,17,25]))))))))
  (.plucker 2 0 3 6 7)) (.plucker 2 0 3 5 7)) (.branch 2 4 7 (.plucker 2 0 3 4 7)
  (.branch 3 4 7 (.plucker 3 0 2 4 7) (.branch 1 4 7 (.plucker 7 0 1 2 4) (.branch 1 5 6
  (.branch 1 2 6 (.branch 1 3 6
  (.cycle [0,16,8,24,13,11,15,27,10,5,9,4,14,21,7,26,3,25,2,22,6,18,17,19,1,20,12,23])
  (.plucker 1 0 2 3 6)) (.branch 1 2 5 (.plucker 1 0 2 5 6) (.branch 2 5 6 (.branch 1 3 6
  (.cycle [0,15,27,10,16,8,24,13,3,21,11,26,2,23,1,20,7,25,6,9,4,14,12,18,5,19,17,22])
  (.cycle [0,15,27,10,16,26,11,13,24,8,3,21,14,4,9,5,18,1,19,7,20,6,22,12,23,2,17,25]))
  (.plucker 5 0 1 2 6)))) (.branch 1 3 5 (.branch 2 3 5
  (.cycle [0,16,6,11,4,9,5,14,21,10,20,17,18,1,19,7,26,3,25,2,23,12,22,13,24,8,15,27])
  (.plucker 3 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 3 5) (.branch 1 2 6
  (.plucker 1 0 2 5 6)
  (.cycle [0,16,6,9,4,11,15,27,10,13,24,8,26,3,21,14,5,18,1,19,7,20,12,22,2,23,17,25])))))))))
  ))))))

private def tree8A2Neg : PlanarSignTree :=
  (.branch 1 2 4 (.plucker 2 0 1 3 4) (.branch 1 3 4 (.plucker 3 0 1 2 4) (.branch 2 3 7
  (.branch 2 4 7 (.branch 3 4 7 (.branch 1 3 6 (.branch 1 4 6 (.branch 2 3 6 (.branch 2 4 6
  (.branch 3 4 6 (.branch 1 2 6 (.branch 1 3 5 (.branch 1 4 5 (.branch 2 3 5 (.branch 2 4 5
  (.branch 3 4 5 (.branch 1 2 5 (.branch 2 5 7 (.branch 1 2 7 (.branch 1 3 7
  (.cycle [0,21,1,24,2,23,7,20,9,16,26,3,25,8,17,19,5,22,6,15,12,13,10,14,11,18,4,27])
  (.plucker 1 0 2 3 7)) (.plucker 2 0 1 5 7)) (.branch 3 5 7 (.plucker 5 0 2 3 7)
  (.branch 4 5 7 (.plucker 5 0 2 4 7) (.branch 2 6 7 (.plucker 7 0 2 5 6) (.branch 3 6 7
  (.plucker 6 0 2 3 7) (.branch 4 6 7 (.plucker 6 0 2 4 7) (.branch 1 2 7 (.branch 1 3 7
  (.branch 1 4 7
  (.cycle [0,16,21,11,17,10,14,12,18,4,13,3,26,2,23,1,20,9,25,6,15,8,22,27,7,5,19,24])
  (.plucker 1 0 2 4 7)) (.plucker 1 0 2 3 7)) (.branch 1 5 7 (.plucker 1 0 2 5 7)
  (.cycle [0,16,21,10,17,4,12,15,8,3,27,22,2,23,1,20,24,19,7,5,9,26,13,11,14,6,18,25])))))))))
  (.branch 1 5 6 (.branch 2 5 6 (.branch 1 2 7 (.branch 1 3 7 (.branch 1 4 7
  (.cycle [0,17,8,24,2,23,1,21,7,20,14,12,13,3,25,6,10,16,22,11,19,5,15,9,26,18,4,27])
  (.plucker 1 0 2 4 7)) (.plucker 1 0 2 3 7)) (.branch 1 6 7 (.plucker 1 0 2 6 7)
  (.cycle [0,17,8,3,27,4,13,23,2,24,11,21,14,20,7,26,1,12,5,22,16,10,18,15,6,19,9,25])))
  (.plucker 2 0 1 5 6)) (.plucker 1 0 2 5 6))) (.plucker 3 0 1 4 5)) (.plucker 2 0 3 4 5))
  (.plucker 3 0 1 2 5)) (.plucker 1 0 3 4 5)) (.branch 1 2 5 (.plucker 1 0 2 3 5)
  (.branch 1 5 6 (.branch 2 5 6 (.branch 3 5 6 (.branch 1 2 7 (.branch 1 3 7 (.branch 1 4 7
  (.cycle [0,15,11,19,16,10,20,22,5,26,3,25,2,24,1,21,14,12,13,23,6,7,18,17,8,4,9,27])
  (.plucker 1 0 2 4 7)) (.plucker 1 0 2 3 7)) (.branch 1 6 7 (.plucker 1 0 2 6 7)
  (.cycle [0,15,11,17,18,4,14,21,7,24,2,26,3,27,10,20,9,13,23,1,12,5,19,16,22,6,8,25])))
  (.plucker 3 0 1 5 6)) (.plucker 2 0 1 5 6)) (.plucker 1 0 2 5 6)))) (.branch 1 3 7
  (.branch 1 4 7 (.branch 4 5 7 (.branch 4 5 6 (.branch 1 5 6 (.branch 1 2 5
  (.plucker 1 0 2 5 6) (.branch 2 5 6 (.branch 3 5 6 (.branch 1 5 7
  (.cycle [0,15,5,10,17,8,24,13,3,26,23,2,14,21,7,4,27,9,20,1,25,18,12,19,11,6,16,22])
  (.plucker 7 0 1 4 5)) (.plucker 6 0 3 4 5)) (.plucker 5 0 1 2 6))) (.plucker 6 0 1 4 5))
  (.plucker 5 0 4 6 7)) (.branch 1 4 5 (.branch 2 4 5 (.branch 3 4 5 (.branch 4 6 7
  (.plucker 7 0 4 5 6) (.branch 1 6 7
  (.cycle [0,15,5,10,24,11,17,8,16,18,12,20,7,21,1,19,6,23,13,22,2,25,3,26,9,4,14,27])
  (.cycle [0,17,8,16,18,12,5,10,27,3,26,2,22,13,23,7,4,14,21,11,1,19,24,15,6,20,9,25])))
  (.plucker 4 0 1 3 5)) (.plucker 4 0 1 2 5)) (.plucker 4 0 1 5 7))) (.plucker 1 0 3 4 7))
  (.branch 1 2 7 (.plucker 1 0 2 3 7) (.branch 1 6 7 (.plucker 1 0 3 6 7) (.branch 3 6 7
  (.plucker 3 0 1 6 7)
  (.cycle [0,15,5,10,27,19,1,22,2,26,3,25,6,11,18,17,8,23,7,24,13,4,14,20,12,16,9,21]))))))
  (.plucker 3 0 1 4 6)) (.plucker 2 0 3 4 6)) (.plucker 3 0 1 2 6)) (.plucker 1 0 3 4 6))
  (.branch 1 2 6 (.plucker 1 0 2 3 6) (.branch 1 5 7 (.branch 1 5 6 (.branch 1 2 5
  (.plucker 1 0 2 5 6) (.branch 1 3 5 (.plucker 1 0 3 5 6) (.branch 2 5 6 (.branch 2 5 7
  (.branch 3 5 6 (.branch 3 5 7 (.branch 2 4 5 (.branch 2 4 6 (.branch 3 4 5 (.branch 3 4 6
  (.branch 1 4 5 (.branch 1 4 6 (.branch 1 4 7 (.branch 4 5 7 (.branch 4 5 6 (.branch 1 3 7
  (.cycle [0,15,5,19,12,18,17,10,16,6,11,13,24,8,3,25,14,4,27,2,23,7,21,22,1,9,20,26])
  (.cycle [0,15,5,19,17,18,4,14,21,10,16,9,20,6,11,13,24,1,23,26,3,7,25,8,27,2,12,22]))
  (.plucker 5 0 4 6 7)) (.branch 4 6 7 (.plucker 7 0 4 5 6) (.branch 4 5 6 (.branch 1 6 7
  (.cycle [0,15,27,3,8,4,18,17,19,14,21,11,1,23,12,25,2,7,22,5,24,10,13,6,16,9,20,26])
  (.cycle [0,15,27,3,8,4,18,17,19,14,21,10,16,6,23,1,11,2,25,9,13,24,20,26,7,5,12,22]))
  (.branch 1 6 7
  (.cycle [0,15,23,12,25,3,8,4,18,17,11,21,14,27,2,7,19,1,22,5,24,10,13,6,16,9,20,26])
  (.cycle [0,17,18,4,8,3,25,14,21,1,11,26,16,9,15,27,2,23,19,6,7,20,10,24,13,5,12,22])))))
  (.plucker 1 0 4 5 7)) (.plucker 1 0 4 5 6)) (.branch 4 5 6 (.branch 4 5 7 (.branch 1 6 7
  (.branch 2 6 7 (.branch 3 6 7 (.branch 1 3 7
  (.cycle [0,15,5,19,12,20,17,11,21,14,4,9,16,22,2,24,1,8,23,26,3,7,25,6,13,10,18,27])
  (.cycle [0,15,5,19,17,11,21,14,4,18,27,3,7,20,22,16,6,8,24,10,1,23,13,26,9,2,12,25]))
  (.plucker 6 0 1 3 7)) (.plucker 6 0 1 2 7)) (.branch 1 2 7 (.plucker 1 0 2 6 7)
  (.cycle [0,15,27,3,8,4,18,17,19,5,12,16,9,25,14,21,22,20,1,11,6,7,24,2,10,13,23,26])))
  (.plucker 5 0 1 4 7)) (.plucker 5 0 1 4 6))) (.plucker 3 0 4 5 6)) (.plucker 4 0 2 3 5))
  (.plucker 2 0 4 5 6)) (.branch 2 3 5 (.plucker 2 0 3 4 5) (.branch 1 4 5
  (.plucker 4 0 1 2 5) (.branch 4 5 7 (.branch 4 5 6 (.branch 1 4 6 (.branch 2 4 6
  (.branch 3 4 6 (.branch 3 4 5 (.branch 1 3 7 (.branch 1 4 7
  (.cycle [0,16,9,17,19,12,18,4,27,3,15,21,14,5,8,24,10,20,1,25,2,7,22,6,11,13,23,26])
  (.plucker 1 0 3 4 7)) (.branch 1 2 7 (.plucker 1 0 2 3 7)
  (.cycle [0,16,9,17,19,5,14,4,18,25,3,8,24,15,21,7,27,2,12,1,10,20,22,6,11,13,23,26])))
  (.branch 1 3 7 (.branch 1 4 7
  (.cycle [0,16,9,17,19,12,18,4,27,3,15,21,14,5,8,24,10,20,1,25,2,7,22,6,11,13,23,26])
  (.plucker 1 0 3 4 7)) (.branch 1 2 7 (.plucker 1 0 2 3 7)
  (.cycle [0,16,9,17,19,24,15,21,14,4,18,5,8,3,25,6,11,13,12,1,10,20,22,27,2,7,23,26]))))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 4 7 (.branch 1 6 7
  (.cycle [0,16,26,20,15,21,14,4,27,19,17,9,5,18,11,3,13,10,24,1,8,6,22,12,23,2,7,25])
  (.plucker 1 0 4 6 7)) (.branch 1 2 7 (.plucker 1 0 2 4 7)
  (.cycle [0,16,26,20,15,21,14,12,3,11,2,24,13,4,9,17,19,27,10,5,18,1,22,7,23,6,8,25]))))
  (.plucker 5 0 1 4 6)) (.plucker 4 0 2 5 7))))) (.plucker 5 0 1 3 7)) (.plucker 5 0 1 3 6))
  (.plucker 5 0 1 2 7)) (.plucker 5 0 1 2 6)))) (.plucker 5 0 1 6 7)) (.branch 1 6 7
  (.plucker 7 0 1 5 6) (.branch 1 2 7 (.plucker 1 0 2 6 7) (.branch 1 3 7 (.plucker 1 0 3 6 7)
  (.branch 1 4 6 (.branch 2 4 6 (.branch 3 4 6 (.branch 4 6 7 (.plucker 6 0 1 4 7)
  (.cycle [0,15,12,16,24,11,13,3,25,2,26,5,10,27,22,1,19,6,23,8,17,18,4,7,20,9,21,14]))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 4 7 (.plucker 1 0 4 6 7)
  (.branch 4 5 7
  (.cycle [0,16,6,15,5,10,24,13,11,14,21,9,17,18,4,8,27,3,25,2,22,12,19,1,20,7,23,26])
  (.cycle [0,16,6,10,27,3,25,2,22,5,15,24,19,12,20,7,23,8,17,18,4,13,11,14,21,1,9,26])))))))))
  ) (.plucker 3 0 2 4 7)) (.plucker 2 0 3 4 7)) (.branch 1 2 7 (.plucker 2 0 1 3 7)
  (.branch 1 3 7 (.plucker 3 0 1 2 7) (.branch 1 4 6 (.branch 2 4 6 (.branch 3 4 6
  (.branch 3 5 7 (.branch 1 3 5 (.plucker 3 0 1 5 7) (.branch 1 2 5 (.plucker 1 0 2 3 5)
  (.branch 2 3 5 (.plucker 3 0 2 5 7) (.branch 3 5 6 (.branch 2 3 6 (.branch 2 5 6
  (.branch 2 6 7 (.plucker 2 0 3 6 7) (.branch 3 6 7 (.plucker 3 0 2 6 7) (.branch 4 6 7
  (.plucker 6 0 2 4 7) (.branch 1 6 7 (.plucker 7 0 1 2 6)
  (.cycle [0,17,20,12,16,19,1,21,15,2,25,3,26,8,23,7,24,11,6,10,5,14,4,18,27,9,13,22])))))
  (.plucker 2 0 3 5 6)) (.branch 1 2 6 (.plucker 2 0 1 3 6) (.branch 1 3 6
  (.plucker 3 0 1 2 6) (.branch 1 4 5 (.branch 2 4 5
  (.cycle [0,17,2,12,13,11,1,24,8,23,6,16,9,15,21,10,20,22,5,18,4,14,19,27,3,25,7,26])
  (.plucker 4 0 1 2 5)) (.branch 1 5 6
  (.cycle [0,17,2,12,13,11,22,20,15,21,10,16,9,4,14,5,18,6,19,27,3,25,7,23,1,24,8,26])
  (.plucker 1 0 4 5 6)))))) (.plucker 5 0 3 6 7))))) (.branch 1 5 7 (.plucker 7 0 1 3 5)
  (.branch 1 6 7 (.plucker 7 0 1 5 6) (.branch 4 6 7 (.plucker 6 0 1 4 7) (.branch 2 5 7
  (.plucker 7 0 2 3 5)
  (.cycle [0,15,12,16,9,20,14,4,17,19,5,10,27,22,2,25,3,13,26,8,23,1,21,7,18,6,11,24]))))))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.branch 1 3 6 (.plucker 1 0 3 4 6) (.branch 4 5 7 (.branch 4 5 6 (.branch 1 4 5
  (.plucker 4 0 1 5 6) (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 3 5 (.plucker 1 0 3 4 5)
  (.branch 2 4 6
  (.cycle [0,17,2,12,13,24,8,4,27,22,5,15,6,16,9,25,3,26,23,10,18,11,14,20,1,19,7,21])
  (.branch 2 3 6 (.plucker 2 0 3 4 6) (.branch 2 4 5 (.plucker 4 0 2 5 6) (.branch 2 3 5
  (.plucker 2 0 3 4 5) (.branch 1 5 6 (.branch 2 5 6
  (.cycle [0,17,2,12,13,24,8,4,9,25,14,11,3,16,10,20,15,18,5,19,6,22,27,1,21,7,23,26])
  (.plucker 5 0 1 2 6))
  (.cycle [0,17,2,12,25,9,4,14,10,18,16,3,15,11,19,5,26,13,24,8,23,6,20,1,21,7,22,27])))))))))
  (.plucker 5 0 4 6 7)) (.branch 4 6 7 (.plucker 7 0 4 5 6) (.branch 1 4 7
  (.plucker 4 0 1 6 7) (.branch 1 6 7 (.plucker 6 0 1 4 7) (.branch 1 5 7 (.plucker 7 0 1 4 5)
  (.branch 2 5 6 (.branch 1 2 5 (.plucker 2 0 1 5 6) (.branch 2 3 6
  (.cycle [0,17,2,14,11,18,4,9,26,3,13,24,25,7,21,1,20,12,15,5,19,16,10,27,22,6,8,23])
  (.cycle [0,17,2,16,10,27,22,5,15,12,14,11,18,4,9,26,3,13,23,8,24,25,1,21,7,19,6,20])))
  (.branch 2 5 7 (.plucker 5 0 2 6 7)
  (.cycle [0,21,7,20,1,19,17,25,24,8,23,2,22,27,10,5,15,6,16,4,9,26,14,11,18,12,3,13])))))))))
  )))))))

private lemma eval_tree8A2Pos :
    evalPlanarSignTree 8 (allIndexPairs 8)
      [(2, 3, 4, true), (5, 6, 7, false), (1, 2, 3, false)] tree8A2Pos = true :=
  rfl

private lemma eval_tree8A2Neg :
    evalPlanarSignTree 8 (allIndexPairs 8)
      [(2, 3, 4, false), (5, 6, 7, false), (1, 2, 3, false)] tree8A2Neg = true :=
  rfl

private lemma hasSpanningCycle_of_partA_turns {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) (p : Fin 8 ≃ ↥P) {sgn : ℝ}
    (hsgn :
      (sgn = 1 ∧ ∀ ⦃i j : Fin 8⦄, 0 < i → i < j → 0 < orientDet (p 0) (p i) (p j)) ∨
      (sgn = -1 ∧ ∀ ⦃i j : Fin 8⦄, 0 < i → i < j → orientDet (p 0) (p i) (p j) < 0))
    (h123 : sgn * orientDet (p 1).1 (p 2).1 (p 3).1 < 0)
    (h567 : sgn * orientDet (p 5).1 (p 6).1 (p 7).1 < 0 ∨
      0 < sgn * orientDet (p 5).1 (p 6).1 (p 7).1)
    (h234 : sgn * orientDet (p 2).1 (p 3).1 (p 4).1 < 0 ∨
      0 < sgn * orientDet (p 2).1 (p 3).1 (p 4).1) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  let q : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))
  have hctx1 : SignCtxHolds sgn q [(1, 2, 3, false)] :=
    signCtxHolds_neg_cons (q := q) (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) h123 (signCtxHolds_nil sgn q)
  rcases h567 with h567_neg | h567_pos
  · have hctx2 : SignCtxHolds sgn q [(5, 6, 7, false), (1, 2, 3, false)] :=
      signCtxHolds_neg_cons (q := q) (a := 5) (b := 6) (c := 7)
        (by decide) (by decide) (by decide) h567_neg hctx1
    rcases h234 with h234_neg | h234_pos
    · exact hasSpanningCycle_of_evalPlanarSignTree hP p hsgn
        (signCtxHolds_neg_cons (q := q) (a := 2) (b := 3) (c := 4)
          (by decide) (by decide) (by decide) h234_neg hctx2)
        eval_tree8A2Neg
    · exact hasSpanningCycle_of_evalPlanarSignTree hP p hsgn
        (signCtxHolds_pos_cons (q := q) (a := 2) (b := 3) (c := 4)
          (by decide) (by decide) (by decide) h234_pos hctx2)
        eval_tree8A2Pos
  · exact hasSpanningCycle_eight_of_turn123_neg_h567_pos hP p hsgn h123 h567_pos

/-- For every planar point set `P` in general position with `P.card = 8`, if the consecutive radial
triple `(1, 2, 3)` under `radialOrderEquiv` has negative orientation determinant, then
`segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_eight_of_turn123_neg
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 8)
    (h123 : orientDet (radialOrderEquiv hP hcard (by omega) 1)
      (radialOrderEquiv hP hcard (by omega) 2)
      (radialOrderEquiv hP hcard (by omega) 3) < 0) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  let p := radialOrderEquiv hP hcard (by omega)
  refine hasSpanningCycle_of_partA_turns hP p (sgn := 1)
    (Or.inl ⟨rfl, orientDet_radialOrderEquiv_zero_pos hP hcard (by omega)⟩)
    (by simpa only [one_mul] using h123) ?_ ?_
  · simpa only [one_mul] using orientDet_equiv_lt_or_gt hP p (a := 5) (b := 6) (c := 7)
      (by decide) (by decide)
  · simpa only [one_mul] using orientDet_equiv_lt_or_gt hP p (a := 2) (b := 3) (c := 4)
      (by decide) (by decide)

/-- For every planar point set `P` in general position with `P.card = 8`, if the consecutive radial
triple `(5, 6, 7)` under `radialOrderEquiv` has negative orientation determinant, then
`segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_eight_of_turn567_neg
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 8)
    (h567 : orientDet (radialOrderEquiv hP hcard (by omega) 5)
      (radialOrderEquiv hP hcard (by omega) 6)
      (radialOrderEquiv hP hcard (by omega) 7) < 0) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  let p := radialOrderEquiv hP hcard (by omega)
  let pVal : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))
  let pr := radialReflect p
  have hq123 : (-1 : ℝ) * orientDet (pr 1).1 (pr 2).1 (pr 3).1 =
      orientDet (pVal 5) (pVal 6) (pVal 7) :=
    neg_mul_orientDet_radialReflect pVal 1 2 3
  have hq567 : (-1 : ℝ) * orientDet (pr 5).1 (pr 6).1 (pr 7).1 =
      orientDet (pVal 1) (pVal 2) (pVal 3) :=
    neg_mul_orientDet_radialReflect pVal 5 6 7
  have hq234 : (-1 : ℝ) * orientDet (pr 2).1 (pr 3).1 (pr 4).1 =
      orientDet (pVal 4) (pVal 5) (pVal 6) :=
    neg_mul_orientDet_radialReflect pVal 2 3 4
  refine hasSpanningCycle_of_partA_turns hP pr (sgn := -1)
    (Or.inr ⟨rfl, orientDet_radialReflect_zero_neg
      (orientDet_radialOrderEquiv_zero_pos hP hcard (by omega))⟩)
    (hq123.symm ▸ h567) ?_ ?_
  · rw [hq567]
    exact orientDet_equiv_lt_or_gt hP p (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  · rw [hq234]
    exact orientDet_equiv_lt_or_gt hP p (a := 4) (b := 5) (c := 6) (by decide) (by decide)

end EightPointOuterTurns

end Papers.arxiv_2303_16700
