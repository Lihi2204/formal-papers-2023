module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.ConvexOrderType
public import Papers.arxiv_2303_16700.SmallEightPartA

/-!
# Spanning Cycles and Hamiltonicity for Eight-Point Planar Sets

Completes the orientation-sign certificate proof that for every planar point set
$P \subset \mathbb{R}^2$ in general position with $|P| = 8$, the edge disjointness graph $D(P)$
(`segmentDisjointnessGraph P`) contains a spanning cycle and is Hamiltonian, adapted from
Section 2.3 of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of
segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v1`).

Combining the clockwise outer-turn regimes from `SmallEightPartA` with the inner-turn regimes
(`tree8B` covering clockwise `(2, 3, 4)` and reflected `(4, 5, 6)`, and `tree8C` covering clockwise
`(3, 4, 5)`) and the convex $8$-gon explicit cycle (via `orientDet_pos_of_consecutive_turns`), this
module establishes universal Hamiltonicity of $D(P)$ for $|P| = 8$.

## Main declarations

- `hasSpanningCycle_eight_of_isInConvexPosition`: existence of a spanning cycle in
  `segmentDisjointnessGraph P` for every convex-position general-position point set with
  `P.card = 8`.
- `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_eight`: existence of a spanning cycle in
  `segmentDisjointnessGraph P` for every general-position planar point set with `P.card = 8`.
- `isHamiltonian_segmentDisjointnessGraph_of_card_eq_eight`: Hamiltonicity of
  `segmentDisjointnessGraph P` for every general-position planar point set with `P.card = 8`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450): Hamiltonicity of $D(P)$ for
  all general-position planar point sets $P$ with $|P| = 8$, including the explicit convex $8$-gon
  case (`hasSpanningCycle_eight_of_isInConvexPosition`,
  `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_eight`,
  `isHamiltonian_segmentDisjointnessGraph_of_card_eq_eight`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

section EightPointComplete

private def tree8B : PlanarSignTree :=
  (.branch 1 3 7 (.branch 1 2 7 (.branch 2 5 7 (.branch 1 5 7 (.branch 1 6 7 (.branch 2 6 7
  (.branch 2 3 7 (.branch 2 4 7 (.branch 3 4 7 (.branch 1 4 7 (.branch 1 5 6 (.branch 1 3 5
  (.branch 1 2 5 (.branch 1 2 6 (.branch 1 3 6 (.branch 3 5 6
  (.cycle [0,16,12,15,11,19,17,20,1,23,2,22,5,9,4,18,6,14,21,25,7,24,13,10,27,3,8,26])
  (.cycle [0,16,12,15,11,19,17,23,2,22,1,21,14,5,9,4,18,6,20,10,13,24,7,25,3,26,8,27]))
  (.plucker 1 0 3 5 6)) (.plucker 1 0 2 5 6)) (.plucker 1 0 2 3 5)) (.branch 2 3 5
  (.plucker 3 0 1 2 5) (.branch 3 5 7 (.branch 3 5 6 (.branch 3 6 7 (.branch 1 3 6
  (.cycle [0,16,12,20,10,21,14,4,9,5,18,17,23,1,22,13,24,2,15,27,19,11,6,7,26,3,8,25])
  (.branch 2 3 6 (.plucker 3 0 1 2 6)
  (.cycle [0,16,8,24,1,26,3,25,17,18,4,9,5,14,12,19,7,20,10,27,13,22,2,11,6,15,21,23])))
  (.plucker 6 0 3 5 7)) (.plucker 5 0 1 3 6)) (.plucker 3 0 1 5 7)))) (.branch 1 2 6
  (.branch 1 2 5 (.branch 2 5 6 (.plucker 5 0 1 2 6)
  (.cycle [0,21,14,2,23,17,20,1,22,12,15,27,10,16,26,11,4,9,5,18,6,19,7,25,3,8,24,13]))
  (.plucker 1 0 2 5 6)) (.branch 1 3 6 (.plucker 1 0 2 3 6) (.branch 2 3 6
  (.plucker 2 0 1 3 6) (.branch 3 6 7
  (.cycle [0,15,5,9,4,14,21,16,8,24,7,3,26,2,22,12,18,17,20,1,25,6,10,27,19,11,13,23])
  (.plucker 3 0 1 6 7)))))) (.plucker 7 0 1 2 4)) (.plucker 3 0 2 4 7)) (.plucker 2 0 3 4 7))
  (.branch 2 3 5 (.plucker 2 0 3 5 7) (.branch 2 3 6 (.plucker 2 0 3 6 7) (.branch 3 5 7
  (.branch 3 6 7 (.branch 1 4 5 (.branch 1 4 7 (.branch 3 5 6 (.branch 1 3 6 (.branch 1 2 6
  (.branch 1 5 6
  (.cycle [0,17,8,16,21,25,3,26,9,4,14,2,24,1,18,5,10,27,7,20,15,11,19,6,22,12,13,23])
  (.plucker 6 0 1 3 5)) (.plucker 1 0 2 3 6))
  (.cycle [0,17,8,16,21,11,2,24,1,23,12,14,4,18,5,9,26,7,3,25,13,22,6,19,27,10,20,15]))
  (.branch 2 5 6 (.plucker 5 0 2 3 6) (.branch 1 4 6 (.branch 2 4 6 (.branch 2 4 5
  (.branch 2 4 7 (.branch 3 4 5 (.branch 3 4 7 (.branch 3 4 6 (.branch 4 5 6
  (.plucker 5 0 2 4 6) (.branch 1 2 4
  (.cycle [0,17,22,21,15,2,24,1,20,12,16,19,23,10,5,9,25,3,13,26,7,18,4,27,8,6,11,14])
  (.branch 1 3 4 (.plucker 1 0 2 3 4) (.branch 1 2 6
  (.cycle [0,24,1,20,4,18,12,15,21,16,10,5,19,23,17,22,7,2,9,25,3,13,26,8,6,11,14,27])
  (.cycle [0,24,8,3,26,20,4,16,12,18,7,5,10,27,13,22,17,11,1,19,14,2,23,6,15,9,21,25])))))
  (.plucker 4 0 2 3 6)) (.plucker 3 0 4 5 7)) (.plucker 4 0 2 3 5)) (.plucker 2 0 4 5 7))
  (.plucker 2 0 4 5 6)) (.branch 1 2 4 (.branch 1 2 5 (.branch 1 2 6
  (.cycle [0,17,8,3,26,20,4,9,25,21,15,27,10,14,11,6,13,5,18,1,19,12,23,7,22,2,16,24])
  (.plucker 1 0 2 4 6)) (.plucker 1 0 2 4 5)) (.plucker 4 0 1 2 6))) (.branch 1 5 6
  (.plucker 1 0 4 5 6)
  (.cycle [0,17,8,3,11,24,1,18,4,9,26,20,12,14,5,10,23,13,22,2,15,27,19,16,6,7,21,25])))))
  (.plucker 1 0 4 5 7)) (.branch 4 5 7 (.branch 4 6 7 (.branch 1 5 6 (.branch 4 5 6
  (.branch 1 3 4 (.branch 1 2 4 (.branch 2 4 5 (.plucker 4 0 1 2 5) (.branch 3 4 5
  (.plucker 4 0 1 3 5) (.branch 1 4 6
  (.cycle [0,17,8,4,14,26,18,5,10,23,12,20,1,21,16,2,7,22,11,6,15,24,19,3,25,9,13,27])
  (.cycle [0,17,8,4,14,26,18,5,10,23,1,20,12,16,21,7,22,2,15,24,11,3,19,27,9,6,13,25]))))
  (.plucker 1 0 2 3 4)) (.branch 1 3 5 (.plucker 1 0 3 4 5) (.branch 1 4 7 (.branch 3 4 7
  (.branch 3 5 6 (.branch 3 4 5 (.branch 3 4 6 (.branch 1 2 5 (.branch 1 2 4 (.branch 1 2 6
  (.cycle [0,17,2,16,12,23,10,24,1,20,15,11,6,19,9,21,14,4,18,5,22,7,25,8,26,3,13,27])
  (.plucker 1 0 2 5 6)) (.plucker 1 0 2 4 5)) (.branch 2 5 6 (.branch 1 2 4 (.branch 2 4 5
  (.plucker 2 0 1 4 5) (.branch 1 4 6
  (.cycle [0,17,2,16,12,19,5,9,4,14,20,15,21,23,1,24,10,18,26,3,7,25,8,27,13,6,11,22])
  (.cycle [0,17,8,4,9,16,21,23,12,19,5,14,20,15,2,22,1,26,18,27,7,3,11,6,10,13,24,25])))
  (.branch 2 4 7 (.branch 1 2 6
  (.cycle [0,16,12,19,5,15,11,6,20,14,4,18,26,3,8,17,23,10,13,24,1,9,21,25,2,7,22,27])
  (.cycle [0,16,12,20,15,21,23,17,11,1,19,5,22,2,24,10,3,7,18,26,8,4,14,27,9,6,13,25]))
  (.plucker 2 0 1 4 7))) (.plucker 5 0 1 2 6))) (.plucker 3 0 4 5 6)) (.branch 2 4 5
  (.plucker 4 0 2 3 5) (.branch 1 4 6
  (.cycle [0,17,8,4,14,26,3,7,5,9,20,10,18,15,21,16,2,24,25,1,27,19,12,23,13,6,11,22])
  (.cycle [0,17,8,4,9,26,14,5,7,3,11,24,19,1,20,10,18,27,15,2,16,21,22,6,23,12,13,25]))))
  (.plucker 5 0 1 3 6)) (.plucker 3 0 1 4 7)) (.plucker 1 0 3 4 7)))) (.plucker 5 0 1 4 6))
  (.branch 1 4 6 (.plucker 1 0 4 5 6)
  (.cycle [0,17,8,3,10,24,11,4,9,25,21,16,12,20,1,19,5,15,2,23,13,22,6,7,26,14,27,18])))
  (.plucker 7 0 4 5 6)) (.plucker 5 0 1 4 7))) (.plucker 6 0 2 3 7)) (.plucker 5 0 2 3 7)))))
  (.plucker 7 0 2 5 6)) (.plucker 7 0 1 5 6)) (.plucker 7 0 1 2 5)) (.branch 1 2 5
  (.branch 2 5 6 (.plucker 5 0 2 6 7) (.branch 2 6 7 (.branch 1 6 7 (.branch 1 4 6
  (.branch 1 4 7 (.branch 2 4 6 (.branch 2 4 5 (.branch 2 4 7 (.branch 3 4 5 (.branch 3 4 6
  (.branch 3 4 7 (.branch 1 4 5 (.branch 4 5 6 (.plucker 5 0 2 4 6) (.branch 4 5 7
  (.plucker 5 0 2 4 7) (.branch 4 6 7 (.branch 3 6 7 (.branch 2 3 5 (.branch 1 3 5
  (.branch 3 5 6 (.plucker 5 0 2 3 6) (.branch 3 5 7 (.plucker 5 0 2 3 7) (.branch 1 2 4
  (.cycle [0,17,10,21,15,20,12,16,4,9,5,18,25,3,13,24,1,19,23,26,2,7,22,27,8,6,11,14])
  (.branch 1 3 4 (.plucker 1 0 2 3 4) (.branch 1 3 6
  (.cycle [0,17,10,21,15,20,12,16,4,24,1,18,11,6,19,23,7,3,25,2,9,26,13,5,14,8,22,27])
  (.cycle [0,17,10,21,11,2,22,5,15,24,19,1,20,12,16,9,25,3,13,6,14,8,23,26,7,4,18,27]))))))
  (.plucker 3 0 1 2 5)) (.branch 2 3 6 (.plucker 2 0 3 5 6) (.branch 2 3 7
  (.plucker 2 0 3 5 7) (.branch 1 2 4
  (.cycle [0,20,12,16,21,1,18,25,3,26,9,4,17,10,24,13,5,15,2,22,7,23,8,27,19,6,11,14])
  (.branch 1 3 4 (.plucker 1 0 2 3 4) (.branch 1 3 6
  (.cycle [0,20,12,16,21,1,22,5,10,17,19,24,15,8,3,25,14,2,9,26,13,23,4,27,7,6,11,18])
  (.cycle [0,20,12,16,21,11,2,17,10,24,15,5,22,8,3,25,14,4,13,6,9,19,23,1,26,7,18,27])))))))
  (.plucker 6 0 3 4 7))
  (.cycle [0,17,10,5,15,27,9,25,3,8,22,2,26,16,12,18,1,21,14,20,6,11,24,13,4,7,19,23]))))
  (.plucker 5 0 1 2 4)) (.plucker 4 0 2 3 7)) (.plucker 4 0 2 3 6)) (.plucker 4 0 2 3 5))
  (.plucker 2 0 4 6 7)) (.plucker 2 0 4 5 6)) (.branch 2 3 6 (.plucker 2 0 3 4 6)
  (.branch 1 2 4 (.branch 1 2 6 (.branch 3 6 7 (.branch 4 6 7 (.branch 3 5 7 (.branch 2 3 5
  (.plucker 5 0 2 3 7)
  (.cycle [0,17,10,5,9,4,8,15,2,24,16,21,25,3,26,1,19,27,14,11,6,18,7,20,12,23,13,22]))
  (.cycle [0,17,10,21,4,9,5,15,27,8,14,11,6,19,1,18,12,20,26,13,23,2,22,16,24,7,3,25]))
  (.plucker 6 0 2 4 7)) (.plucker 6 0 2 3 7)) (.plucker 1 0 2 4 6)) (.plucker 4 0 1 2 6))))
  (.plucker 1 0 4 6 7)) (.branch 4 6 7 (.branch 2 4 5 (.branch 3 4 5 (.branch 1 4 5
  (.branch 1 5 6 (.plucker 1 0 4 5 6)
  (.cycle [0,17,10,16,12,20,1,21,7,19,14,2,23,15,24,11,26,3,25,6,18,4,8,5,9,27,22,13]))
  (.plucker 5 0 1 2 4)) (.plucker 4 0 2 3 5)) (.branch 1 2 4 (.branch 2 3 5
  (.plucker 2 0 3 4 5)
  (.cycle [0,17,10,5,19,1,21,7,24,11,3,25,2,23,6,20,12,13,22,27,14,8,15,18,4,9,16,26]))
  (.plucker 2 0 1 4 5))) (.plucker 6 0 1 4 7))) (.plucker 7 0 1 2 6)) (.branch 1 2 6
  (.branch 4 6 7 (.branch 2 4 6 (.plucker 6 0 2 4 7) (.branch 1 2 4 (.branch 2 3 6
  (.plucker 2 0 3 4 6) (.branch 2 3 7 (.plucker 2 0 3 6 7) (.branch 2 4 7 (.plucker 2 0 4 6 7)
  (.branch 3 4 7 (.branch 1 4 7 (.branch 1 6 7 (.branch 3 6 7
  (.cycle [0,15,5,10,17,11,6,9,4,8,14,21,23,12,20,1,18,16,19,27,13,24,2,22,7,25,3,26])
  (.plucker 7 0 3 4 6)) (.plucker 7 0 1 4 6)) (.plucker 7 0 1 3 4)) (.branch 1 3 4
  (.branch 3 4 6 (.plucker 4 0 3 6 7) (.branch 4 5 7 (.branch 2 4 5 (.plucker 4 0 2 5 7)
  (.branch 2 3 5 (.plucker 2 0 3 4 5) (.branch 3 4 5 (.plucker 4 0 3 5 7) (.branch 3 5 7
  (.branch 1 5 7
  (.cycle [0,21,9,4,14,8,26,1,20,24,15,12,19,3,16,10,5,13,23,2,27,22,7,6,11,17,18,25])
  (.plucker 7 0 1 3 5)) (.branch 1 3 5 (.branch 3 5 6 (.plucker 5 0 3 6 7) (.branch 4 5 6
  (.branch 1 4 7
  (.cycle [0,21,10,5,9,15,23,1,19,24,20,3,8,16,26,2,14,12,13,4,27,22,7,6,11,17,18,25])
  (.cycle [0,21,10,5,9,15,23,1,19,24,11,17,20,4,8,14,2,16,22,6,18,25,7,26,3,12,13,27]))
  (.branch 1 4 5
  (.cycle [0,21,10,14,5,9,15,8,4,23,1,18,26,16,2,24,19,27,3,7,20,17,11,6,25,13,12,22])
  (.branch 1 4 6 (.plucker 4 0 1 5 6) (.branch 1 5 6 (.plucker 5 0 1 4 6) (.branch 1 5 7
  (.cycle [0,21,10,5,14,2,15,12,19,24,1,27,18,16,9,25,13,26,3,11,4,7,20,6,22,8,17,23])
  (.cycle [0,21,10,5,14,2,15,9,19,24,1,27,18,16,22,11,6,20,7,25,3,17,8,26,23,4,12,13])))))))
  (.plucker 3 0 1 5 7)))))) (.branch 4 5 6 (.plucker 4 0 5 6 7) (.branch 3 5 6
  (.plucker 6 0 3 4 5) (.branch 3 5 7 (.plucker 7 0 3 4 5) (.branch 1 3 5 (.branch 2 4 5
  (.branch 1 4 5 (.branch 3 4 5 (.branch 2 3 5 (.branch 1 5 7
  (.cycle [0,21,9,5,10,14,8,3,25,1,26,2,16,18,15,12,13,24,4,27,19,23,7,6,11,17,20,22])
  (.cycle [0,15,21,9,5,10,14,8,3,25,1,18,27,19,16,24,2,17,11,26,20,22,6,7,23,4,12,13]))
  (.branch 1 5 7
  (.cycle [0,21,9,5,10,14,25,1,18,26,3,20,17,11,6,8,15,12,13,22,16,2,23,4,24,7,19,27])
  (.cycle [0,15,23,1,21,9,5,10,14,19,24,2,25,13,12,4,27,18,7,3,16,26,11,6,8,17,20,22])))
  (.plucker 4 0 2 3 5)) (.plucker 4 0 1 2 5)) (.branch 2 3 5 (.plucker 2 0 3 4 5)
  (.branch 3 4 5 (.branch 1 4 5 (.branch 1 5 7
  (.cycle [0,21,9,15,12,19,1,23,2,24,20,26,3,16,8,4,14,27,7,22,5,13,10,6,11,17,18,25])
  (.cycle [0,21,9,15,3,20,1,25,2,23,26,11,17,8,14,5,10,18,6,16,19,24,7,22,27,4,12,13]))
  (.plucker 4 0 1 3 5)) (.branch 3 6 7 (.branch 1 6 7
  (.cycle [0,14,25,1,21,10,5,15,9,19,3,27,18,17,11,6,8,22,2,16,12,13,23,26,7,4,20,24])
  (.plucker 7 0 1 3 6)) (.branch 1 3 6 (.branch 1 4 7
  (.cycle [0,15,9,19,1,24,10,20,3,16,26,2,14,12,18,27,4,7,5,21,11,13,22,6,23,8,17,25])
  (.cycle [0,14,2,15,9,19,5,10,16,24,11,21,1,18,25,6,20,17,22,7,4,23,8,26,3,12,13,27]))
  (.plucker 3 0 1 6 7)))))) (.plucker 3 0 1 5 7))))))) (.plucker 3 0 1 4 7))))))
  (.plucker 2 0 1 4 6))) (.branch 4 5 6 (.plucker 6 0 4 5 7) (.branch 4 5 7
  (.plucker 4 0 5 6 7) (.branch 1 3 4 (.branch 1 2 4 (.branch 1 5 7
  (.cycle [0,21,1,20,7,18,4,9,13,12,19,5,15,27,22,2,23,26,3,8,24,25,14,6,11,17,10,16])
  (.branch 1 3 5 (.branch 3 5 7 (.plucker 5 0 1 3 7) (.branch 1 5 6 (.plucker 5 0 1 6 7)
  (.branch 3 5 6 (.plucker 5 0 1 3 6) (.branch 2 3 5
  (.cycle [0,16,10,17,11,26,3,13,12,4,9,5,15,21,1,20,6,18,25,14,8,24,2,23,7,19,27,22])
  (.cycle [0,21,10,16,19,17,11,4,12,13,9,5,15,27,3,8,14,2,22,6,20,26,23,1,18,7,24,25])))))
  (.plucker 1 0 3 5 7))) (.plucker 1 0 2 3 4)) (.branch 1 4 7
  (.cycle [0,15,27,22,2,9,21,1,20,7,19,5,18,12,13,3,8,14,26,23,4,16,6,10,17,11,24,25])
  (.plucker 1 0 3 4 7)))))) (.plucker 2 0 1 6 7)))) (.plucker 2 0 1 5 7)))
  (.plucker 1 0 2 3 7)) (.branch 2 3 7 (.plucker 3 0 1 2 7) (.branch 2 4 5 (.branch 3 4 5
  (.branch 2 4 7 (.branch 3 4 7 (.branch 1 3 4 (.plucker 3 0 1 4 7) (.branch 1 4 6
  (.branch 3 4 6 (.branch 1 2 6 (.branch 1 2 4 (.branch 1 2 5 (.branch 1 2 7 (.branch 1 4 5
  (.branch 1 4 7 (.branch 1 5 7 (.branch 1 3 5 (.plucker 1 0 3 5 7)
  (.cycle [0,16,6,11,14,10,21,9,20,1,19,5,15,12,22,13,24,8,17,2,23,7,4,27,3,25,18,26]))
  (.cycle [0,16,6,15,5,10,17,8,23,1,20,9,21,14,11,26,3,13,22,2,24,7,19,12,4,27,18,25]))
  (.plucker 4 0 1 2 7)) (.plucker 4 0 1 2 5)) (.plucker 2 0 1 4 7)) (.plucker 2 0 1 4 5))
  (.branch 2 4 6 (.branch 3 5 7 (.branch 1 3 5 (.plucker 3 0 1 5 7) (.branch 2 3 5
  (.plucker 3 0 1 2 5) (.branch 3 6 7 (.branch 1 3 6 (.plucker 3 0 1 6 7) (.branch 2 3 6
  (.plucker 3 0 1 2 6) (.branch 2 5 7 (.branch 2 6 7
  (.cycle [0,24,1,20,9,16,12,2,10,21,11,14,19,5,15,27,4,7,18,26,3,13,22,6,23,8,17,25])
  (.plucker 7 0 2 5 6)) (.branch 4 5 7 (.plucker 5 0 2 4 7) (.branch 2 5 6
  (.plucker 5 0 2 6 7) (.branch 1 2 5 (.branch 1 4 5 (.branch 4 5 6 (.plucker 5 0 2 4 6)
  (.branch 2 6 7
  (.cycle [0,17,4,24,15,5,10,16,12,2,11,21,9,20,14,19,1,18,26,23,7,3,25,6,8,22,13,27])
  (.branch 4 6 7 (.plucker 6 0 2 4 7) (.branch 1 6 7 (.branch 1 2 7
  (.cycle [0,20,17,11,21,10,14,4,18,1,22,5,9,15,24,19,16,12,2,27,3,7,25,6,8,23,13,26])
  (.plucker 1 0 2 6 7))
  (.cycle [0,17,11,21,10,16,26,3,13,22,1,18,4,23,7,20,12,2,24,25,6,8,14,5,15,9,19,27])))))
  (.plucker 1 0 2 4 5)) (.plucker 2 0 1 5 6))))))) (.plucker 7 0 3 5 6)))) (.branch 4 5 7
  (.plucker 5 0 3 4 7) (.branch 3 5 6 (.plucker 5 0 3 6 7) (.branch 4 5 6 (.plucker 5 0 3 4 6)
  (.branch 1 4 5 (.branch 1 5 7 (.plucker 7 0 1 3 5)
  (.cycle [0,16,9,15,24,10,5,13,3,25,18,27,19,12,2,17,8,22,1,21,4,7,23,6,11,14,20,26]))
  (.plucker 4 0 1 5 6)))))) (.plucker 2 0 1 4 6))) (.branch 1 3 6 (.plucker 1 0 2 3 6)
  (.branch 1 2 4 (.plucker 1 0 2 4 6) (.branch 2 3 6 (.plucker 2 0 1 3 6) (.branch 2 4 6
  (.branch 1 2 5 (.branch 1 4 5 (.branch 1 5 6 (.plucker 1 0 2 5 6) (.branch 2 5 6
  (.plucker 2 0 1 5 6) (.branch 4 5 6 (.plucker 5 0 1 4 6) (.branch 1 6 7 (.branch 1 4 7
  (.cycle [0,17,11,15,5,10,16,19,23,12,2,24,8,22,13,3,26,1,21,7,20,6,9,25,14,4,18,27])
  (.plucker 1 0 4 6 7))
  (.cycle [0,17,8,24,11,15,23,10,16,4,13,3,26,18,27,1,21,9,19,5,12,20,14,2,22,6,7,25])))))
  (.plucker 1 0 2 4 5)) (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 2 3 5
  (.plucker 2 0 1 3 5) (.branch 1 5 7 (.branch 2 5 7 (.branch 3 5 7 (.branch 1 6 7
  (.cycle [0,16,9,20,14,19,5,15,21,11,17,10,1,24,2,12,25,3,26,18,27,4,7,22,8,6,13,23])
  (.plucker 7 0 1 5 6)) (.plucker 5 0 1 3 7)) (.plucker 5 0 1 2 7)) (.branch 1 2 7
  (.plucker 1 0 2 5 7)
  (.cycle [0,17,9,16,2,10,5,15,12,19,14,21,1,20,6,11,26,18,4,27,3,25,7,22,8,23,13,24]))))))
  (.plucker 4 0 1 2 6)))))) (.plucker 4 0 1 3 6)) (.branch 1 3 6 (.plucker 1 0 3 4 6)
  (.branch 2 3 6 (.plucker 3 0 1 2 6) (.branch 1 4 7 (.branch 1 6 7
  (.cycle [0,15,5,10,27,3,25,1,19,14,26,18,4,9,21,11,24,7,20,6,16,8,17,2,12,23,13,22])
  (.plucker 1 0 4 6 7)) (.branch 1 2 4 (.plucker 4 0 1 2 7) (.branch 1 2 6
  (.plucker 1 0 2 4 6) (.branch 1 2 7 (.plucker 1 0 2 4 7) (.branch 1 4 5 (.branch 1 5 6
  (.plucker 1 0 4 5 6)
  (.cycle [0,16,8,17,9,15,5,10,23,13,24,2,25,3,12,14,21,7,20,6,19,11,22,1,26,18,4,27]))
  (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 2 3 5
  (.plucker 2 0 1 3 5) (.branch 1 6 7 (.branch 2 6 7
  (.cycle [0,20,1,12,18,4,27,15,5,19,9,17,23,7,21,16,2,22,6,10,14,11,24,8,25,3,13,26])
  (.plucker 6 0 1 2 7)) (.branch 1 5 6 (.plucker 6 0 1 5 7)
  (.cycle [0,17,9,21,14,19,5,15,11,4,18,10,3,26,1,20,12,16,2,24,7,27,8,22,6,23,13,25])))))))))
  )))))) (.plucker 4 0 2 3 7)) (.branch 2 5 7 (.plucker 2 0 4 5 7) (.branch 4 5 7
  (.plucker 4 0 2 5 7) (.branch 2 5 6 (.plucker 5 0 2 6 7) (.branch 4 5 6 (.plucker 5 0 2 4 6)
  (.branch 1 3 5 (.branch 1 2 5 (.branch 1 5 7 (.plucker 1 0 3 5 7) (.branch 3 5 7
  (.plucker 3 0 1 5 7)
  (.cycle [0,16,4,12,19,24,15,23,1,20,26,11,6,9,5,18,17,8,3,7,21,10,13,22,27,2,14,25])))
  (.plucker 1 0 2 3 5)) (.branch 2 3 5 (.plucker 3 0 1 2 5) (.branch 2 3 6
  (.plucker 2 0 3 5 6) (.branch 1 3 4 (.plucker 3 0 1 4 5) (.branch 3 5 7 (.branch 3 4 7
  (.branch 3 6 7 (.branch 1 3 6 (.plucker 3 0 1 6 7) (.branch 1 2 6 (.branch 1 2 5
  (.branch 1 4 5 (.branch 3 5 6 (.branch 3 4 6 (.branch 4 6 7 (.branch 2 4 6
  (.plucker 4 0 2 6 7) (.branch 1 2 4 (.branch 1 4 6
  (.cycle [0,17,3,26,13,24,1,18,4,27,15,20,9,5,19,7,22,8,16,6,11,14,25,21,10,2,12,23])
  (.branch 1 5 6 (.plucker 1 0 4 5 6) (.branch 1 4 7 (.branch 1 2 7
  (.cycle [0,20,15,5,10,17,3,11,18,1,21,9,25,13,22,6,16,19,24,4,7,23,8,26,2,12,14,27])
  (.plucker 1 0 2 4 7))
  (.cycle [0,17,3,12,18,11,4,13,26,1,24,15,20,10,5,7,23,19,27,2,9,16,21,22,6,8,14,25]))))
  (.plucker 2 0 1 4 6))) (.branch 2 6 7 (.plucker 7 0 2 4 6) (.branch 1 4 7 (.branch 1 2 4
  (.branch 1 2 7
  (.cycle [0,16,10,20,9,21,11,6,15,5,18,1,19,24,4,13,22,17,23,7,3,25,8,26,2,12,14,27])
  (.plucker 1 0 2 4 7)) (.plucker 4 0 1 2 7))
  (.cycle [0,16,10,20,9,21,11,6,15,23,1,19,14,26,2,12,3,27,13,22,5,7,18,4,17,8,24,25]))))
  (.plucker 3 0 4 5 6)) (.branch 1 5 6 (.plucker 5 0 1 3 6) (.branch 1 4 6 (.branch 3 4 6
  (.branch 1 6 7 (.branch 1 2 7
  (.cycle [0,20,9,17,3,13,24,15,5,10,16,12,2,11,4,14,19,23,21,1,26,8,22,27,7,6,18,25])
  (.plucker 1 0 2 6 7))
  (.cycle [0,15,24,11,17,3,13,27,18,1,22,5,12,20,26,8,4,7,19,9,25,2,14,6,16,10,21,23]))
  (.plucker 4 0 1 3 6)) (.branch 1 2 4 (.branch 2 4 6 (.plucker 4 0 1 2 6) (.branch 1 4 7
  (.branch 1 2 7
  (.cycle [0,20,1,24,15,5,10,17,18,11,3,13,4,27,19,9,16,21,22,6,7,23,8,25,2,12,14,26])
  (.plucker 1 0 2 4 7))
  (.cycle [0,20,1,24,15,5,10,21,11,18,12,3,17,9,19,7,25,2,14,26,16,4,23,6,8,22,13,27])))
  (.plucker 1 0 2 4 6))))) (.plucker 5 0 1 2 4)) (.plucker 2 0 1 5 6)) (.branch 1 5 6
  (.plucker 6 0 1 2 5) (.branch 2 6 7 (.branch 2 4 6 (.plucker 2 0 4 6 7) (.branch 1 4 6
  (.plucker 6 0 1 2 4) (.branch 4 6 7 (.branch 1 2 4 (.branch 1 2 5 (.branch 1 4 5
  (.branch 1 2 7 (.branch 1 6 7
  (.cycle [0,20,1,18,5,10,17,3,25,9,19,14,21,15,27,4,7,23,6,8,22,13,11,24,2,12,16,26])
  (.plucker 1 0 2 6 7))
  (.cycle [0,20,1,12,13,24,15,5,10,23,26,3,17,18,4,8,27,7,19,9,16,2,22,6,11,14,21,25]))
  (.plucker 4 0 1 2 5)) (.plucker 2 0 1 4 5))
  (.cycle [0,20,7,3,17,18,26,16,24,4,23,1,19,9,5,10,21,15,8,25,6,13,11,22,27,2,12,14]))
  (.plucker 6 0 2 4 7))))
  (.cycle [0,20,7,3,26,18,1,24,13,11,4,27,15,23,17,19,5,10,21,9,25,14,2,12,16,6,8,22])))))
  (.plucker 7 0 3 5 6)) (.plucker 3 0 4 5 7)) (.branch 1 5 7 (.plucker 5 0 1 3 7)
  (.cycle [0,20,1,21,7,18,17,3,25,14,19,12,4,16,26,11,6,9,5,10,2,23,13,22,27,15,8,24])))))))))
  ))) (.plucker 4 0 2 3 5)) (.branch 2 3 5 (.plucker 2 0 3 4 5) (.branch 1 2 7 (.branch 3 4 6
  (.branch 2 5 7 (.branch 3 5 7 (.branch 1 3 5 (.plucker 3 0 1 5 7) (.branch 4 5 7
  (.branch 1 5 7 (.branch 1 6 7 (.branch 1 3 6 (.plucker 1 0 3 6 7)
  (.cycle [0,17,8,16,12,25,3,27,10,21,11,2,23,1,20,9,4,14,26,7,19,5,18,15,24,13,6,22]))
  (.plucker 7 0 1 5 6)) (.plucker 7 0 1 2 5)) (.plucker 5 0 2 4 7))) (.plucker 5 0 2 3 7))
  (.branch 1 2 5 (.branch 1 2 4 (.branch 2 4 7 (.plucker 2 0 4 5 7) (.branch 2 5 6
  (.plucker 5 0 2 6 7) (.branch 2 3 6 (.plucker 2 0 3 5 6) (.branch 2 4 6 (.plucker 2 0 4 5 6)
  (.branch 1 4 7 (.branch 1 3 4 (.plucker 1 0 3 4 7) (.branch 3 4 7 (.branch 1 4 6
  (.branch 1 2 6
  (.cycle [0,21,1,20,9,15,18,27,4,17,10,5,19,16,22,13,24,8,3,26,7,23,2,12,14,11,6,25])
  (.plucker 1 0 2 4 6))
  (.cycle [0,20,1,21,9,15,27,18,4,8,24,13,23,7,5,10,17,19,6,11,3,25,14,12,2,22,16,26]))
  (.plucker 4 0 1 3 7))) (.branch 3 5 6 (.branch 3 5 7 (.branch 1 3 5 (.plucker 3 0 1 5 7)
  (.branch 3 6 7
  (.cycle [0,23,1,24,13,25,21,11,6,10,5,9,15,20,22,7,19,27,14,2,12,18,4,16,26,3,8,17])
  (.plucker 6 0 3 5 7))) (.plucker 5 0 3 6 7)) (.branch 3 4 5 (.branch 4 5 6
  (.plucker 5 0 3 4 6) (.branch 1 6 7 (.branch 1 3 6 (.plucker 1 0 3 6 7)
  (.cycle [0,21,11,2,12,16,26,3,25,1,24,13,23,19,7,22,17,10,27,4,18,5,8,14,20,6,9,15]))
  (.branch 1 2 6 (.branch 2 6 7 (.plucker 6 0 1 2 7)
  (.cycle [0,21,1,24,13,26,3,12,20,14,27,15,8,4,9,5,10,16,18,25,2,22,7,6,11,17,19,23]))
  (.plucker 1 0 2 6 7)))) (.plucker 3 0 4 5 6)))))))) (.plucker 2 0 1 4 5))
  (.plucker 2 0 1 5 7))) (.branch 2 3 6 (.plucker 3 0 2 4 6) (.branch 2 4 6
  (.plucker 4 0 2 3 6) (.branch 1 5 7 (.branch 1 3 5 (.plucker 1 0 3 5 7) (.branch 3 5 7
  (.branch 1 6 7 (.branch 1 3 6 (.plucker 1 0 3 6 7)
  (.cycle [0,17,8,26,3,20,7,19,1,24,13,23,2,11,21,10,27,4,9,5,22,6,14,25,12,15,18,16]))
  (.plucker 7 0 1 5 6)) (.plucker 5 0 1 3 7))) (.branch 1 2 5 (.branch 1 2 4 (.branch 2 5 7
  (.plucker 5 0 1 2 7)
  (.cycle [0,21,1,20,3,27,4,12,19,17,10,5,9,15,8,14,25,13,23,2,24,7,22,6,11,26,16,18]))
  (.plucker 2 0 1 4 5)) (.plucker 1 0 2 5 7)))))) (.branch 3 4 5 (.branch 1 2 5 (.branch 1 5 7
  (.plucker 1 0 2 5 7) (.branch 1 2 4 (.branch 1 4 7 (.plucker 1 0 2 4 7) (.branch 2 4 7
  (.plucker 2 0 1 4 7) (.branch 2 5 7 (.plucker 2 0 1 5 7)
  (.cycle [0,16,26,11,6,20,1,21,7,24,13,22,5,10,17,9,15,18,12,19,14,8,4,27,3,25,2,23]))))
  (.plucker 2 0 1 4 5))) (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 1 3 4
  (.plucker 3 0 1 4 5) (.branch 1 4 5 (.plucker 5 0 1 2 4) (.branch 1 6 7 (.branch 1 2 6
  (.plucker 1 0 2 6 7) (.branch 1 3 6 (.plucker 1 0 2 3 6) (.branch 2 3 6 (.plucker 2 0 1 3 6)
  (.branch 2 6 7
  (.cycle [0,17,11,21,16,2,12,1,20,7,26,3,25,13,24,8,23,6,22,5,9,19,14,4,18,10,27,15])
  (.plucker 6 0 1 2 7))))) (.branch 1 5 6 (.plucker 6 0 1 5 7) (.branch 1 2 6
  (.plucker 1 0 2 5 6) (.branch 1 3 6 (.plucker 1 0 2 3 6)
  (.cycle [0,17,2,23,1,21,7,25,3,26,13,24,8,27,4,9,19,11,15,18,10,14,5,22,6,16,12,20])))))))))
  (.branch 1 6 7 (.branch 1 2 6 (.plucker 1 0 2 6 7) (.branch 1 3 6 (.plucker 1 0 2 3 6)
  (.branch 2 3 6 (.plucker 2 0 1 3 6) (.branch 2 6 7 (.branch 3 6 7 (.branch 1 2 4
  (.branch 1 4 6 (.plucker 1 0 2 4 6) (.branch 1 4 7 (.plucker 1 0 2 4 7) (.branch 2 4 6
  (.plucker 2 0 1 4 6) (.branch 2 4 7 (.plucker 2 0 1 4 7)
  (.cycle [0,20,7,21,16,24,11,17,9,4,8,3,19,5,10,27,15,18,12,1,22,2,23,6,13,25,14,26])))))
  (.branch 1 3 4 (.plucker 1 0 2 3 4)
  (.cycle [0,17,11,21,16,8,24,7,20,1,12,2,23,6,22,5,9,4,14,10,18,15,27,19,3,25,13,26])))
  (.plucker 6 0 1 3 7)) (.plucker 6 0 1 2 7))))) (.branch 1 5 6 (.plucker 6 0 1 5 7)
  (.branch 1 5 7 (.plucker 1 0 5 6 7) (.branch 1 2 5 (.branch 1 2 4 (.branch 1 4 7
  (.plucker 1 0 2 4 7)
  (.cycle [0,21,7,19,3,25,1,20,12,16,10,27,4,11,26,13,24,2,23,6,22,5,14,8,17,9,15,18]))
  (.plucker 2 0 1 4 5)) (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 1 2 6
  (.plucker 1 0 2 5 6) (.branch 1 3 6 (.plucker 1 0 2 3 6) (.branch 2 3 6 (.plucker 2 0 1 3 6)
  (.branch 1 4 5 (.plucker 5 0 1 2 4) (.branch 1 4 6 (.plucker 1 0 4 5 6)
  (.cycle [0,17,8,16,12,20,1,21,7,19,3,26,11,15,18,4,9,25,6,23,2,24,13,22,5,14,10,27])))))))))
  ))))))))

private def tree8C : PlanarSignTree :=
  (.branch 1 2 4 (.branch 1 3 4 (.branch 4 5 7 (.branch 4 6 7 (.branch 1 5 6 (.branch 1 5 7
  (.branch 1 6 7 (.branch 1 4 6 (.branch 1 2 6 (.branch 1 2 7 (.branch 1 3 6 (.branch 1 3 7
  (.branch 1 4 7 (.branch 2 3 5 (.branch 1 2 5 (.branch 1 3 5 (.branch 2 5 6
  (.cycle [0,17,25,24,2,23,1,21,7,20,12,16,6,15,11,18,4,14,19,3,26,8,22,27,9,5,10,13])
  (.branch 3 5 6 (.plucker 5 0 2 3 6) (.branch 3 4 6 (.plucker 3 0 4 5 6) (.branch 2 4 5
  (.plucker 5 0 2 4 6) (.branch 2 4 6 (.plucker 2 0 4 5 6) (.branch 1 4 5 (.branch 2 3 6
  (.branch 3 6 7
  (.cycle [0,17,20,24,2,26,1,21,7,23,15,3,8,4,16,9,27,10,5,18,25,12,13,22,6,11,14,19])
  (.branch 3 4 7 (.plucker 3 0 4 6 7) (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 2 5 7
  (.branch 2 3 7
  (.cycle [0,17,19,11,14,10,16,12,15,5,18,4,9,21,23,1,20,6,22,2,24,7,25,8,26,3,13,27])
  (.plucker 2 0 3 5 7))
  (.cycle [0,17,10,16,4,14,11,18,12,13,5,15,9,21,23,2,26,1,19,24,20,3,25,6,7,22,8,27])))))
  (.branch 2 5 7 (.branch 2 3 7
  (.cycle [0,17,19,11,14,10,5,15,24,2,23,12,18,1,21,7,26,3,20,4,27,8,16,22,6,9,13,25])
  (.plucker 2 0 3 5 7))
  (.cycle [0,17,10,14,11,18,4,13,5,9,26,2,24,25,1,21,15,27,3,8,16,12,19,23,6,7,20,22])))
  (.branch 2 3 6 (.branch 3 6 7
  (.cycle [0,17,20,24,2,26,1,21,7,4,14,11,18,25,8,27,3,10,16,22,5,9,13,6,15,12,19,23])
  (.branch 3 4 7 (.plucker 3 0 4 6 7) (.branch 3 5 7 (.plucker 3 0 5 6 7) (.branch 2 5 7
  (.branch 2 3 7
  (.cycle [0,17,19,11,14,12,16,4,18,1,26,2,23,8,24,15,5,9,20,6,10,13,22,27,3,7,21,25])
  (.plucker 2 0 3 5 7))
  (.cycle [0,17,4,14,11,18,12,16,26,2,24,1,19,23,8,25,13,3,10,27,7,5,21,22,6,9,15,20])))))
  (.branch 2 5 7 (.branch 2 3 7
  (.cycle [0,17,19,11,14,26,2,24,1,21,7,18,4,27,3,25,8,5,9,15,20,10,16,6,22,12,13,23])
  (.plucker 2 0 3 5 7))
  (.cycle [0,17,4,14,11,18,5,10,24,2,26,1,21,15,27,8,23,7,3,19,16,9,20,6,22,12,13,25])))))))))
  (.plucker 3 0 1 2 5)) (.plucker 2 0 1 3 5)) (.branch 2 4 5 (.plucker 2 0 3 4 5)
  (.branch 2 4 7 (.branch 2 3 7 (.branch 2 5 7
  (.cycle [0,16,12,20,1,21,15,24,25,2,23,8,3,26,7,27,10,5,9,4,13,22,17,18,6,11,14,19])
  (.plucker 2 0 3 5 7)) (.plucker 2 0 3 4 7))
  (.cycle [0,17,9,26,2,23,8,4,27,10,5,13,3,25,24,16,12,15,18,7,20,1,21,14,19,6,11,22]))))
  (.plucker 1 0 4 6 7)) (.plucker 1 0 3 6 7)) (.plucker 1 0 3 4 6)) (.plucker 1 0 2 6 7))
  (.plucker 1 0 2 4 6)) (.branch 1 4 5 (.plucker 1 0 4 5 6) (.branch 2 4 5
  (.plucker 4 0 1 2 5) (.branch 2 4 6 (.plucker 4 0 1 2 6) (.branch 3 4 6 (.plucker 4 0 1 3 6)
  (.branch 2 5 6 (.branch 2 5 7 (.branch 2 6 7 (.branch 2 3 6 (.branch 1 2 6
  (.cycle [0,17,25,12,16,24,11,15,3,10,23,2,26,14,19,5,8,4,13,9,20,6,18,7,22,27,1,21])
  (.plucker 2 0 1 3 6)) (.branch 2 3 5 (.plucker 2 0 3 5 6) (.branch 3 5 6 (.branch 3 5 7
  (.branch 3 6 7 (.branch 1 2 5
  (.cycle [0,17,25,12,15,21,16,2,24,11,3,10,23,1,20,14,19,5,8,22,6,7,18,26,9,4,13,27])
  (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 1 4 7
  (.cycle [0,17,25,12,22,2,16,21,1,24,11,3,20,10,14,26,8,4,13,23,6,7,18,5,15,9,19,27])
  (.cycle [0,17,9,21,16,24,11,3,12,25,2,26,1,20,14,4,8,15,18,5,10,13,22,27,7,6,19,23]))))
  (.plucker 6 0 2 3 7)) (.plucker 5 0 2 3 7)) (.plucker 5 0 2 3 6)))) (.plucker 6 0 2 5 7))
  (.plucker 5 0 2 6 7)) (.branch 1 2 5 (.branch 1 2 6 (.branch 1 2 7 (.branch 2 3 7
  (.branch 1 3 7 (.branch 3 5 7 (.branch 2 5 7
  (.cycle [0,17,19,12,16,10,23,2,27,4,14,20,1,21,7,18,25,24,11,3,15,5,8,22,6,9,13,26])
  (.plucker 7 0 2 3 5)) (.branch 1 3 5 (.branch 1 3 6 (.branch 2 3 5 (.branch 3 4 7
  (.plucker 3 0 4 5 7) (.branch 3 5 6 (.plucker 5 0 2 3 6) (.branch 2 5 7
  (.cycle [0,17,19,11,15,12,16,3,21,14,4,9,5,10,13,23,2,24,8,25,6,18,26,1,20,7,22,27])
  (.cycle [0,17,4,14,21,1,18,5,8,22,2,23,10,16,12,15,27,9,26,20,3,7,19,6,11,13,24,25]))))
  (.plucker 3 0 2 5 7)) (.plucker 1 0 3 5 6)) (.plucker 3 0 1 5 7))) (.plucker 3 0 1 2 7))
  (.cycle [0,17,8,4,14,20,1,21,7,18,5,19,23,13,22,2,26,9,27,10,24,11,3,15,6,16,12,25]))
  (.plucker 1 0 2 5 7)) (.plucker 1 0 2 5 6)) (.plucker 5 0 1 2 6))))))))
  (.plucker 6 0 1 5 7)) (.plucker 5 0 1 6 7)) (.branch 1 4 5 (.plucker 5 0 1 4 6)
  (.branch 1 4 6 (.plucker 1 0 4 5 6) (.branch 2 4 5 (.plucker 4 0 1 2 5) (.branch 2 4 6
  (.plucker 4 0 1 2 6) (.branch 3 4 6 (.plucker 4 0 1 3 6) (.branch 3 5 7 (.branch 3 6 7
  (.branch 1 2 6 (.branch 1 2 5 (.branch 2 5 6 (.plucker 5 0 1 2 6) (.branch 1 4 7
  (.branch 1 2 7 (.branch 1 3 7 (.branch 1 5 7 (.branch 1 6 7 (.branch 2 4 7 (.branch 2 3 7
  (.cycle [0,17,18,26,11,4,14,20,1,21,25,2,24,8,27,10,3,16,9,15,5,7,19,6,22,12,13,23])
  (.plucker 2 0 3 4 7))
  (.cycle [0,17,9,15,5,10,16,4,11,24,2,26,8,3,13,22,27,18,1,21,25,7,20,6,14,12,19,23]))
  (.plucker 1 0 4 6 7)) (.plucker 1 0 4 5 7)) (.plucker 1 0 3 4 7)) (.plucker 1 0 2 4 7))
  (.branch 2 4 7 (.plucker 4 0 1 2 7) (.branch 3 4 7 (.plucker 4 0 1 3 7) (.branch 1 3 7
  (.branch 1 2 7
  (.cycle [0,17,9,15,5,10,16,4,11,22,8,23,13,12,3,21,14,20,6,19,24,1,25,2,26,7,18,27])
  (.plucker 1 0 2 3 7))
  (.cycle [0,17,8,4,11,21,10,16,22,13,5,15,23,2,12,3,26,9,27,14,19,1,18,6,20,7,24,25]))))))
  (.plucker 1 0 2 5 6)) (.branch 1 3 6 (.plucker 1 0 2 3 6) (.branch 2 3 6
  (.plucker 2 0 1 3 6) (.branch 3 5 6 (.branch 1 3 5 (.plucker 3 0 1 5 6) (.branch 2 3 5
  (.plucker 3 0 1 2 5) (.branch 1 3 7 (.branch 1 2 7 (.branch 1 6 7
  (.cycle [0,17,11,21,1,26,2,24,25,14,4,13,12,16,9,20,3,10,27,18,15,5,8,22,6,7,19,23])
  (.plucker 1 0 2 6 7)) (.plucker 1 0 2 3 7)) (.branch 1 4 7 (.plucker 1 0 3 4 7)
  (.cycle [0,17,8,16,2,12,3,26,1,21,10,24,20,14,25,9,27,4,13,22,5,7,18,11,15,6,19,23])))))
  (.branch 2 5 6 (.plucker 6 0 2 3 5) (.branch 1 4 7 (.branch 1 2 7 (.branch 1 6 7
  (.cycle [0,17,11,21,1,26,2,24,20,14,12,23,10,27,19,3,15,5,7,18,4,8,16,22,6,9,13,25])
  (.plucker 1 0 2 6 7)) (.plucker 1 0 2 4 7)) (.branch 2 4 7 (.plucker 4 0 1 2 7)
  (.branch 3 4 7 (.plucker 4 0 1 3 7) (.branch 2 5 7 (.branch 2 6 7 (.branch 1 2 5
  (.cycle [0,17,9,21,14,26,20,4,8,5,10,16,18,1,22,27,2,23,7,19,6,25,13,24,11,3,12,15])
  (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 2 3 5 (.plucker 2 0 1 3 5) (.branch 1 2 7
  (.branch 1 5 7
  (.cycle [0,17,10,21,14,5,8,23,1,19,24,20,4,7,22,2,11,6,16,18,25,9,26,13,27,3,12,15])
  (.plucker 1 0 2 5 7))
  (.cycle [0,17,10,23,2,26,20,1,12,14,21,25,24,8,3,15,5,7,18,4,11,13,22,27,9,6,16,19])))))
  (.plucker 2 0 5 6 7)) (.branch 2 3 5 (.plucker 5 0 2 3 7) (.branch 2 3 7
  (.plucker 2 0 3 5 7) (.branch 1 2 7 (.branch 1 6 7
  (.cycle [0,21,14,5,10,23,15,2,7,20,24,1,25,8,22,6,13,26,9,27,4,18,11,17,19,3,12,16])
  (.plucker 1 0 2 6 7))
  (.cycle [0,17,2,23,10,5,8,22,7,4,20,24,13,26,16,9,21,15,3,12,1,25,18,27,14,6,11,19])))))))))
  )))) (.plucker 7 0 3 5 6)) (.branch 3 4 7 (.plucker 3 0 4 5 7) (.branch 3 5 6
  (.plucker 5 0 3 6 7) (.branch 2 6 7 (.branch 2 3 7 (.branch 1 2 7 (.branch 1 3 7
  (.branch 1 3 5 (.branch 1 2 5 (.branch 2 3 5 (.branch 2 5 6 (.plucker 5 0 1 2 6)
  (.branch 1 6 7
  (.cycle [0,17,20,12,16,10,21,14,4,11,24,2,26,1,18,25,8,3,13,22,5,7,23,6,15,9,19,27])
  (.plucker 7 0 1 2 6))) (.plucker 3 0 2 5 7)) (.plucker 1 0 2 3 5)) (.plucker 3 0 1 5 7))
  (.plucker 3 0 1 2 7)) (.plucker 2 0 1 3 7)) (.branch 2 4 7 (.plucker 2 0 3 4 7)
  (.branch 2 3 6 (.plucker 2 0 3 6 7) (.branch 2 5 6 (.plucker 6 0 2 3 5) (.branch 3 6 7
  (.branch 2 5 7 (.plucker 7 0 2 3 5) (.branch 1 2 6 (.branch 1 2 5 (.branch 1 2 7
  (.branch 1 6 7 (.branch 1 5 7
  (.cycle [0,21,14,5,10,17,2,23,15,12,25,8,3,11,24,1,19,16,18,26,7,4,20,6,9,13,22,27])
  (.cycle [0,15,23,10,5,14,21,1,18,17,2,24,11,26,20,22,7,19,3,25,6,8,16,12,4,9,13,27]))
  (.plucker 6 0 1 2 7)) (.plucker 2 0 1 6 7)) (.plucker 1 0 2 5 6)) (.branch 1 3 6
  (.plucker 1 0 2 3 6) (.branch 1 2 7 (.branch 1 6 7 (.branch 1 2 5 (.branch 1 5 7
  (.cycle [0,21,14,5,10,23,15,12,25,8,17,2,24,1,18,4,11,13,22,27,3,7,19,6,16,9,20,26])
  (.cycle [0,15,23,10,5,8,17,2,24,25,9,13,3,19,27,1,18,26,7,20,6,14,11,22,21,4,12,16]))
  (.plucker 2 0 1 5 7)) (.plucker 1 0 2 6 7)) (.branch 1 3 7 (.plucker 1 0 2 3 7)
  (.cycle [0,15,24,20,9,5,10,23,8,17,19,14,26,1,12,2,25,3,13,27,4,7,18,6,11,21,16,22]))))))
  (.plucker 6 0 2 3 7)))))) (.branch 2 4 7 (.plucker 2 0 4 6 7) (.branch 2 5 6
  (.plucker 6 0 2 5 7) (.branch 2 5 7 (.plucker 2 0 5 6 7) (.branch 1 3 6 (.branch 1 2 6
  (.branch 1 2 5 (.branch 1 3 5 (.branch 1 5 7 (.branch 1 2 7 (.branch 1 3 7
  (.cycle [0,15,12,19,14,21,1,18,27,2,23,8,5,10,24,16,26,3,7,20,4,9,17,25,6,11,13,22])
  (.plucker 1 0 3 5 7)) (.plucker 1 0 2 5 7)) (.branch 1 4 7 (.plucker 1 0 4 5 7)
  (.cycle [0,15,23,2,27,18,1,21,14,19,5,17,10,16,9,4,12,22,8,6,11,13,24,25,3,7,20,26])))
  (.plucker 1 0 3 5 6)) (.plucker 1 0 2 5 6)) (.plucker 1 0 2 3 6)) (.branch 2 3 6
  (.plucker 3 0 1 2 6) (.branch 2 3 7 (.plucker 2 0 3 6 7) (.branch 1 2 7 (.branch 1 2 5
  (.branch 1 2 6 (.branch 1 3 7 (.branch 1 6 7
  (.cycle [0,15,23,10,21,1,24,2,11,26,14,5,8,22,13,12,16,3,19,27,4,7,18,6,20,9,17,25])
  (.plucker 1 0 3 6 7)) (.branch 1 4 7 (.plucker 1 0 3 4 7)
  (.cycle [0,15,23,10,5,14,21,1,26,13,9,20,4,27,8,22,6,16,18,12,2,7,24,25,3,11,17,19])))
  (.plucker 2 0 1 6 7)) (.plucker 2 0 1 5 7)) (.branch 1 3 7 (.plucker 1 0 2 3 7)
  (.cycle [0,21,14,26,1,12,2,11,18,27,15,24,16,4,9,19,5,10,23,13,3,7,20,6,22,8,17,25])))))))))
  )))))))))) (.plucker 6 0 4 5 7)) (.plucker 5 0 4 6 7)) (.plucker 3 0 1 2 4))
  (.plucker 2 0 1 3 4))

private def convexSignCtx (n : ℕ) : List (ℕ × ℕ × ℕ × Bool) :=
  (List.range n).flatMap fun a ↦
    (List.range n).flatMap fun b ↦
      (List.range n).filterMap fun c ↦
        if 1 ≤ a && a < b && b < c then some (a, b, c, true) else none

private def tree8Convex : PlanarSignTree :=
  .cycle [0, 16, 19, 17, 20, 12, 15, 11, 14, 10, 5, 9, 4, 18, 6, 23,
    21, 1, 22, 2, 24, 7, 25, 8, 26, 3, 13, 27]

private lemma eval_tree8B :
    evalPlanarSignTree 8 (allIndexPairs 8)
      [(2, 3, 4, false), (5, 6, 7, true), (1, 2, 3, true)] tree8B = true :=
  rfl

private lemma eval_tree8C :
    evalPlanarSignTree 8 (allIndexPairs 8)
      [(3, 4, 5, false), (4, 5, 6, true), (2, 3, 4, true), (5, 6, 7, true), (1, 2, 3, true)]
      tree8C = true :=
  rfl

private lemma eval_tree8Convex :
    evalPlanarSignTree 8 (allIndexPairs 8) (convexSignCtx 8) tree8Convex = true :=
  rfl

private lemma signCtxHolds_one_pos_cons {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
    {a b c : ℕ} (han : a < n) (hbn : b < n) (hcn : c < n)
    (h : 0 < orientDet (q ⟨a, han⟩) (q ⟨b, hbn⟩) (q ⟨c, hcn⟩))
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds 1 q ctx) :
    SignCtxHolds 1 q ((a, b, c, true) :: ctx) :=
  signCtxHolds_pos_cons han hbn hcn (by rwa [one_mul]) hctx

private lemma signCtxHolds_one_neg_cons {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
    {a b c : ℕ} (han : a < n) (hbn : b < n) (hcn : c < n)
    (h : orientDet (q ⟨a, han⟩) (q ⟨b, hbn⟩) (q ⟨c, hcn⟩) < 0)
    {ctx : List (ℕ × ℕ × ℕ × Bool)} (hctx : SignCtxHolds 1 q ctx) :
    SignCtxHolds 1 q ((a, b, c, false) :: ctx) :=
  signCtxHolds_neg_cons han hbn hcn (by rwa [one_mul]) hctx

private lemma signCtxHolds_convexSignCtx {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
    (hpos : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (q i) (q j) (q k)) :
    SignCtxHolds 1 q (convexSignCtx n) := by
  intro a b c val hmem ha hb hc
  simp only [convexSignCtx, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
  rcases hmem with ⟨a', _, b', _, c', _, hif⟩
  split_ifs at hif
  simp only [Option.some.injEq, Prod.mk.injEq] at hif
  rcases hif with ⟨_, _, _, rfl⟩
  simpa only [↓reduceIte, one_mul] using
    hpos (i := ⟨a, Nat.lt_trans ha (Nat.lt_trans hb hc)⟩)
      (j := ⟨b, Nat.lt_trans hb hc⟩) (k := ⟨c, hc⟩) ha hb

/-- For every planar point set `P` in general and convex position with `P.card = 8`, the edge
disjointness graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_eight_of_isInConvexPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hconv : IsInConvexPosition P) (hcard : P.card = 8) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  have hpos :=
    (isInConvexPosition_iff_forall_orientDet_radial_pos hP hcard (by omega)).mp hconv
  exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard (by omega)
    (signCtxHolds_convexSignCtx _ hpos) eval_tree8Convex

/-- For every planar point set `P` in general position with `P.card = 8`, the edge disjointness
graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_eight
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 8) : HasSpanningCycle (segmentDisjointnessGraph P) := by
  let p := radialOrderEquiv hP hcard (by omega)
  let pVal : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))
  rcases orientDet_equiv_lt_or_gt hP p (a := 1) (b := 2) (c := 3) (by decide) (by decide) with
    h123_neg | h123_pos
  · exact hasSpanningCycle_eight_of_turn123_neg hP hcard h123_neg
  · rcases orientDet_equiv_lt_or_gt hP p (a := 5) (b := 6) (c := 7) (by decide) (by decide) with
      h567_neg | h567_pos
    · exact hasSpanningCycle_eight_of_turn567_neg hP hcard h567_neg
    · have hctx_base : SignCtxHolds 1 pVal [(5, 6, 7, true), (1, 2, 3, true)] :=
        signCtxHolds_one_pos_cons pVal (by decide) (by decide) (by decide) h567_pos
          (signCtxHolds_one_pos_cons pVal (by decide) (by decide) (by decide) h123_pos
            (signCtxHolds_nil 1 pVal))
      rcases orientDet_equiv_lt_or_gt hP p (a := 2) (b := 3) (c := 4) (by decide) (by decide) with
        h234_neg | h234_pos
      · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard (by omega)
          (signCtxHolds_one_neg_cons pVal (by decide) (by decide) (by decide) h234_neg hctx_base)
          eval_tree8B
      · rcases orientDet_equiv_lt_or_gt hP p (a := 4) (b := 5) (c := 6) (by decide) (by decide) with
          h456_neg | h456_pos
        · let q : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
            fun i ↦ (radialReflect p i : EuclideanSpace ℝ (Fin 2))
          have eq123 : (-1 : ℝ) * orientDet (q 1) (q 2) (q 3) =
              orientDet (pVal 5) (pVal 6) (pVal 7) :=
            neg_mul_orientDet_radialReflect pVal 1 2 3
          have eq567 : (-1 : ℝ) * orientDet (q 5) (q 6) (q 7) =
              orientDet (pVal 1) (pVal 2) (pVal 3) :=
            neg_mul_orientDet_radialReflect pVal 5 6 7
          have eq234 : (-1 : ℝ) * orientDet (q 2) (q 3) (q 4) =
              orientDet (pVal 4) (pVal 5) (pVal 6) :=
            neg_mul_orientDet_radialReflect pVal 2 3 4
          exact hasSpanningCycle_of_evalPlanarSignTree_radialReflect hP hcard (by omega)
            (signCtxHolds_neg_cons (by decide) (by decide) (by decide)
              (eq234.symm ▸ h456_neg)
              (signCtxHolds_pos_cons (by decide) (by decide) (by decide)
                (eq567.symm ▸ h123_pos)
                (signCtxHolds_pos_cons (by decide) (by decide) (by decide)
                  (eq123.symm ▸ h567_pos)
                  (signCtxHolds_nil (-1) q))))
            eval_tree8B
        · rcases orientDet_equiv_lt_or_gt hP p (a := 3) (b := 4) (c := 5)
            (by decide) (by decide) with h345_neg | h345_pos
          · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard (by omega)
              (signCtxHolds_one_neg_cons pVal (by decide) (by decide) (by decide) h345_neg
                (signCtxHolds_one_pos_cons pVal (by decide) (by decide) (by decide) h456_pos
                  (signCtxHolds_one_pos_cons pVal (by decide) (by decide) (by decide) h234_pos
                    hctx_base)))
              eval_tree8C
          · have hpos : ∀ ⦃i j k : Fin 8⦄, i < j → j < k →
                0 < orientDet (pVal i) (pVal j) (pVal k) :=
              fun _ _ _ hij hjk ↦ orientDet_pos_of_consecutive_turns (p := pVal)
                (orientDet_radialOrderEquiv_zero_pos hP hcard (by omega))
                (fun i hi hi1 ↦ by
                  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
                    rfl | rfl | rfl | rfl | rfl
                  · exact h123_pos
                  · exact h234_pos
                  · exact h345_pos
                  · exact h456_pos
                  · exact h567_pos)
                hij hjk
            exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard (by omega)
              (signCtxHolds_convexSignCtx pVal hpos) eval_tree8Convex

/-- For every planar point set `P` in general position with `P.card = 8`, the edge disjointness
graph `segmentDisjointnessGraph P` is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_card_eq_eight
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 8) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_eight hP hcard).isHamiltonian

end EightPointComplete

end Papers.arxiv_2303_16700
