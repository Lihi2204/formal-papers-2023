module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceCert

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Coordinatewise AdaGrad Divergence Counterexample (Theorem 5)

Constructs the certified 2D `C²` glide-symmetric exponential objective satisfying
`IsLowerBoundedBy 0` and `IsL0L1Smooth 0 1` on `ℝ²` along the coordinatewise AdaGrad diagonal
trajectory (`r = 29 / 11`, `η₀ = 9 * √5 / 2`), and lifts it to arbitrary dimension `d ≥ 2`,
smoothness parameters `L₀ ≥ 0`, `L₁ > 0`, learning rate `η > 9 * √5 / (2 * L₁)`, and initial
conditioners `ν₀` with `ν₀.ofLp 0 = ν₀.ofLp 1 > 0`.
-/

public section

namespace Papers.arxiv_2305_18471

open Filter
open scoped BigOperators

private def sqrt2Vint : Array (Array ℤ) :=
  #[#[37467, 31500, 26700, 25702, 23695, 17232, 13734, 12440, 12990, 15366, 19694, 27104, 37127],
    #[35338, 27100, 22890, 19952, 18470, 15649, 13516, 13315, 15402, 19850, 25715, 30913, 39301],
    #[34841, 27039, 20502, 17171, 15759, 14819, 14494, 16003, 19895, 26627, 35087, 43121, 42297],
    #[35646, 25222, 18870, 15422, 14081, 14134, 15547, 19294, 26397, 33168, 38800, 41650, 43439],
    #[34297, 25152, 18070, 14358, 12891, 12980, 14831, 19302, 27277, 31173, 34828, 38949, 42459]]

private def sqrt2Spec : GlideCertSpec :=
  { Mh := 5
    Nh := 8
    S_V := 16000
    D_geom := 2916
    k_s := 1566
    k_t := 1944
    k_ss := 841
    k_st := 1044
    k_tt := 1296
    Bht_int := 6600
    cd_int := 174882970
    cd_err := 1000
    v_err := 1
    M2_num := 4761
    M2_den := 10000
    max_depth := 6 }

private def tree_0_0 : CertTree := (.Q .L .L .L .L)
private def tree_0_1 : CertTree :=
  (.Q (.Q .L .L .L .L) .L (.Q .L .L (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L))
  (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_2 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) .L
  .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_3 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
  (.Q (.Q .L .L .L .L) .L (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L)
  (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
  .L)) (.Q .L .L .L .L)))
private def tree_0_4 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L
  .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L
  (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L
  .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_5 : CertTree :=
  (.Q (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q (.Q .L
  .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q
  .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L)
  (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)))) (.Q (.Q .L .L .L .L) (.Q .L (.Q
  .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L
  .L .L .L)) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_0_6 : CertTree :=
  (.Q (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) .L .L) (.Q
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L
  .L .L)) .L (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))) (.Q .L .L (.Q .L .L (.Q .L .L .L .L)
  (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L (.Q
  .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L)))))
private def tree_0_7 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)) (.Q (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L
  .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L
  .L) .L (.Q .L .L .L .L)) (.Q .L .L .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_0_8 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L)))
private def tree_0_9 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L
  .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L)) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_10 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L
  .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_11 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L
  .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_12 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_0_13 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) .L (.Q .L .L .L .L))
private def tree_0_14 : CertTree := (.Q .L .L .L .L)
private def tree_0_15 : CertTree := .L
private def tree_1_0 : CertTree := (.Q .L .L .L .L)
private def tree_1_1 : CertTree :=
  (.Q .L .L (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L))
private def tree_1_2 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L .L)
  (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L))
private def tree_1_3 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L
  .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_1_4 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_1_5 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_1_6 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L))) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L
  .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_1_7 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q
  .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L)
  .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L
  .L)) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_1_8 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_1_9 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_1_10 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L))
private def tree_1_11 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)
  (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L))
private def tree_1_12 : CertTree :=
  (.Q (.Q (.Q .L .L (.Q .L .L .L .L) .L) .L (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) .L) (.Q
  .L .L .L .L) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) .L (.Q .L .L .L .L) .L) (.Q .L .L
  .L .L))
private def tree_1_13 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L))
  (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_1_14 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) .L (.Q .L .L .L
  .L))
private def tree_1_15 : CertTree := (.Q .L .L .L .L)
private def tree_2_0 : CertTree := .L
private def tree_2_1 : CertTree := (.Q .L .L (.Q .L .L .L .L) .L)
private def tree_2_2 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L)
  (.Q .L .L .L .L)))
private def tree_2_3 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L (.Q .L
  .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_2_4 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_2_5 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_2_6 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L))
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) .L) (.Q (.Q .L .L .L .L) .L .L .L)) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L
  .L) .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_2_7 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L
  .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q
  .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L))) (.Q
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L))))
private def tree_2_8 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L
  .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L))))
private def tree_2_9 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L (.Q .L .L .L .L) .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q
  .L .L .L .L) .L) (.Q (.Q .L .L .L .L) .L .L .L))
private def tree_2_10 : CertTree := (.Q (.Q (.Q .L .L .L .L) .L .L .L) .L (.Q .L .L .L .L) .L)
private def tree_2_11 : CertTree := (.Q (.Q .L .L .L .L) .L .L (.Q .L .L .L .L))
private def tree_2_12 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L)) (.Q .L (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))))) (.Q (.Q .L .L (.Q .L .L
  .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q
  .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L
  .L .L))) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L)))
private def tree_2_13 : CertTree :=
  (.Q (.Q (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L
  .L .L .L)) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)) (.Q (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q
  .L .L .L .L) .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L
  .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L
  .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)) (.Q (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L .L
  .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
  (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L)))
private def tree_2_14 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_2_15 : CertTree := (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L .L) .L .L)
private def tree_3_0 : CertTree := (.Q .L .L .L .L)
private def tree_3_1 : CertTree := (.Q .L .L .L .L)
private def tree_3_2 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L))
private def tree_3_3 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L)))
private def tree_3_4 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_3_5 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_3_6 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) .L (.Q .L
  .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L
  (.Q .L .L .L .L) .L))
private def tree_3_7 : CertTree :=
  (.Q (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L)) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L))
  (.Q (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_3_8 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L
  .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L))
  (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L
  .L (.Q .L .L .L .L) .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L)))
private def tree_3_9 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) .L)
private def tree_3_10 : CertTree :=
  (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L)))
private def tree_3_11 : CertTree :=
  (.Q (.Q .L .L .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L)) (.Q .L .L
  .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L
  .L .L)) (.Q .L .L .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L))
private def tree_3_12 : CertTree :=
  (.Q (.Q (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L)) (.Q (.Q .L .L .L .L) .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) .L))
private def tree_3_13 : CertTree :=
  (.Q (.Q (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L
  .L)) (.Q .L (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)))
  (.Q (.Q .L .L (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) .L)
  (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_3_14 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L .L .L)))
private def tree_3_15 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) .L
  .L)
private def tree_4_0 : CertTree := (.Q .L .L .L .L)
private def tree_4_1 : CertTree := (.Q .L .L (.Q .L .L .L .L) .L)
private def tree_4_2 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))
private def tree_4_3 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L .L (.Q
  .L .L .L .L) .L))
private def tree_4_4 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L
  .L .L .L)))
private def tree_4_5 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L
  .L)) (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_4_6 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q
  .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_4_7 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L
  .L)) (.Q .L .L .L .L) (.Q .L .L .L .L)))
private def tree_4_8 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))) (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L (.Q .L .L .L .L) (.Q
  .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L)
  (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_4_9 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q
  .L .L .L .L) .L .L) .L .L) .L (.Q .L .L .L (.Q .L .L .L .L)))
private def tree_4_10 : CertTree :=
  (.Q (.Q .L (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q
  (.Q .L .L .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q .L (.Q .L .L .L .L) .L (.Q
  .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q
  .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))) (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L
  .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q (.Q .L .L .L .L) .L .L
  .L) (.Q .L .L .L .L)))
private def tree_4_11 : CertTree :=
  (.Q (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) .L) (.Q .L .L .L .L) (.Q .L .L .L
  .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L
  .L .L) (.Q .L .L .L .L) .L (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))
  (.Q .L .L .L .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L))))
private def tree_4_12 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L (.Q .L (.Q .L .L .L .L) .L .L) .L .L) .L (.Q .L .L .L .L))
private def tree_4_13 : CertTree :=
  (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q .L (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L (.Q .L .L .L .L))))
private def tree_4_14 : CertTree :=
  (.Q (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L
  .L) (.Q (.Q .L .L .L .L) (.Q .L .L .L .L) .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L
  .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L) (.Q .L .L .L .L)) (.Q (.Q .L .L .L .L) .L .L .L))
private def tree_4_15 : CertTree := (.Q (.Q .L .L .L .L) .L .L .L)

private def sqrt2Row0 : Array CertTree :=
  #[tree_0_0, tree_0_1, tree_0_2, tree_0_3, tree_0_4, tree_0_5, tree_0_6, tree_0_7,
    tree_0_8, tree_0_9, tree_0_10, tree_0_11, tree_0_12, tree_0_13, tree_0_14, tree_0_15]
private def sqrt2Row1 : Array CertTree :=
  #[tree_1_0, tree_1_1, tree_1_2, tree_1_3, tree_1_4, tree_1_5, tree_1_6, tree_1_7,
    tree_1_8, tree_1_9, tree_1_10, tree_1_11, tree_1_12, tree_1_13, tree_1_14, tree_1_15]
private def sqrt2Row2 : Array CertTree :=
  #[tree_2_0, tree_2_1, tree_2_2, tree_2_3, tree_2_4, tree_2_5, tree_2_6, tree_2_7,
    tree_2_8, tree_2_9, tree_2_10, tree_2_11, tree_2_12, tree_2_13, tree_2_14, tree_2_15]
private def sqrt2Row3 : Array CertTree :=
  #[tree_3_0, tree_3_1, tree_3_2, tree_3_3, tree_3_4, tree_3_5, tree_3_6, tree_3_7,
    tree_3_8, tree_3_9, tree_3_10, tree_3_11, tree_3_12, tree_3_13, tree_3_14, tree_3_15]
private def sqrt2Row4 : Array CertTree :=
  #[tree_4_0, tree_4_1, tree_4_2, tree_4_3, tree_4_4, tree_4_5, tree_4_6, tree_4_7,
    tree_4_8, tree_4_9, tree_4_10, tree_4_11, tree_4_12, tree_4_13, tree_4_14, tree_4_15]
private def sqrt2Trees : Array (Array CertTree) :=
  #[sqrt2Row0, sqrt2Row1, sqrt2Row2, sqrt2Row3, sqrt2Row4]

private theorem c_0_0 :
    checkCertCell sqrt2Spec sqrt2Vint 0 0 tree_0_0 = true := rfl
private theorem c_0_1 :
    checkCertCell sqrt2Spec sqrt2Vint 0 1 tree_0_1 = true := rfl
private theorem c_0_2 :
    checkCertCell sqrt2Spec sqrt2Vint 0 2 tree_0_2 = true := rfl
private theorem c_0_3 :
    checkCertCell sqrt2Spec sqrt2Vint 0 3 tree_0_3 = true := rfl
private theorem c_0_4 :
    checkCertCell sqrt2Spec sqrt2Vint 0 4 tree_0_4 = true := rfl
private theorem c_0_5 :
    checkCertCell sqrt2Spec sqrt2Vint 0 5 tree_0_5 = true := rfl
private theorem c_0_6 :
    checkCertCell sqrt2Spec sqrt2Vint 0 6 tree_0_6 = true := rfl
private theorem c_0_7 :
    checkCertCell sqrt2Spec sqrt2Vint 0 7 tree_0_7 = true := rfl
private theorem c_0_8 :
    checkCertCell sqrt2Spec sqrt2Vint 0 8 tree_0_8 = true := rfl
private theorem c_0_9 :
    checkCertCell sqrt2Spec sqrt2Vint 0 9 tree_0_9 = true := rfl
private theorem c_0_10 :
    checkCertCell sqrt2Spec sqrt2Vint 0 10 tree_0_10 = true := rfl
private theorem c_0_11 :
    checkCertCell sqrt2Spec sqrt2Vint 0 11 tree_0_11 = true := rfl
private theorem c_0_12 :
    checkCertCell sqrt2Spec sqrt2Vint 0 12 tree_0_12 = true := rfl
private theorem c_0_13 :
    checkCertCell sqrt2Spec sqrt2Vint 0 13 tree_0_13 = true := rfl
private theorem c_0_14 :
    checkCertCell sqrt2Spec sqrt2Vint 0 14 tree_0_14 = true := rfl
private theorem c_0_15 :
    checkCertCell sqrt2Spec sqrt2Vint 0 15 tree_0_15 = true := rfl
private theorem c_1_0 :
    checkCertCell sqrt2Spec sqrt2Vint 1 0 tree_1_0 = true := rfl
private theorem c_1_1 :
    checkCertCell sqrt2Spec sqrt2Vint 1 1 tree_1_1 = true := rfl
private theorem c_1_2 :
    checkCertCell sqrt2Spec sqrt2Vint 1 2 tree_1_2 = true := rfl
private theorem c_1_3 :
    checkCertCell sqrt2Spec sqrt2Vint 1 3 tree_1_3 = true := rfl
private theorem c_1_4 :
    checkCertCell sqrt2Spec sqrt2Vint 1 4 tree_1_4 = true := rfl
private theorem c_1_5 :
    checkCertCell sqrt2Spec sqrt2Vint 1 5 tree_1_5 = true := rfl
private theorem c_1_6 :
    checkCertCell sqrt2Spec sqrt2Vint 1 6 tree_1_6 = true := rfl
private theorem c_1_7 :
    checkCertCell sqrt2Spec sqrt2Vint 1 7 tree_1_7 = true := rfl
private theorem c_1_8 :
    checkCertCell sqrt2Spec sqrt2Vint 1 8 tree_1_8 = true := rfl
private theorem c_1_9 :
    checkCertCell sqrt2Spec sqrt2Vint 1 9 tree_1_9 = true := rfl
private theorem c_1_10 :
    checkCertCell sqrt2Spec sqrt2Vint 1 10 tree_1_10 = true := rfl
private theorem c_1_11 :
    checkCertCell sqrt2Spec sqrt2Vint 1 11 tree_1_11 = true := rfl
private theorem c_1_12 :
    checkCertCell sqrt2Spec sqrt2Vint 1 12 tree_1_12 = true := rfl
private theorem c_1_13 :
    checkCertCell sqrt2Spec sqrt2Vint 1 13 tree_1_13 = true := rfl
private theorem c_1_14 :
    checkCertCell sqrt2Spec sqrt2Vint 1 14 tree_1_14 = true := rfl
private theorem c_1_15 :
    checkCertCell sqrt2Spec sqrt2Vint 1 15 tree_1_15 = true := rfl
private theorem c_2_0 :
    checkCertCell sqrt2Spec sqrt2Vint 2 0 tree_2_0 = true := rfl
private theorem c_2_1 :
    checkCertCell sqrt2Spec sqrt2Vint 2 1 tree_2_1 = true := rfl
private theorem c_2_2 :
    checkCertCell sqrt2Spec sqrt2Vint 2 2 tree_2_2 = true := rfl
private theorem c_2_3 :
    checkCertCell sqrt2Spec sqrt2Vint 2 3 tree_2_3 = true := rfl
private theorem c_2_4 :
    checkCertCell sqrt2Spec sqrt2Vint 2 4 tree_2_4 = true := rfl
private theorem c_2_5 :
    checkCertCell sqrt2Spec sqrt2Vint 2 5 tree_2_5 = true := rfl
private theorem c_2_6 :
    checkCertCell sqrt2Spec sqrt2Vint 2 6 tree_2_6 = true := rfl
private theorem c_2_7 :
    checkCertCell sqrt2Spec sqrt2Vint 2 7 tree_2_7 = true := rfl
private theorem c_2_8 :
    checkCertCell sqrt2Spec sqrt2Vint 2 8 tree_2_8 = true := rfl
private theorem c_2_9 :
    checkCertCell sqrt2Spec sqrt2Vint 2 9 tree_2_9 = true := rfl
private theorem c_2_10 :
    checkCertCell sqrt2Spec sqrt2Vint 2 10 tree_2_10 = true := rfl
private theorem c_2_11 :
    checkCertCell sqrt2Spec sqrt2Vint 2 11 tree_2_11 = true := rfl
private theorem c_2_12 :
    checkCertCell sqrt2Spec sqrt2Vint 2 12 tree_2_12 = true := rfl
private theorem c_2_13 :
    checkCertCell sqrt2Spec sqrt2Vint 2 13 tree_2_13 = true := rfl
private theorem c_2_14 :
    checkCertCell sqrt2Spec sqrt2Vint 2 14 tree_2_14 = true := rfl
private theorem c_2_15 :
    checkCertCell sqrt2Spec sqrt2Vint 2 15 tree_2_15 = true := rfl
private theorem c_3_0 :
    checkCertCell sqrt2Spec sqrt2Vint 3 0 tree_3_0 = true := rfl
private theorem c_3_1 :
    checkCertCell sqrt2Spec sqrt2Vint 3 1 tree_3_1 = true := rfl
private theorem c_3_2 :
    checkCertCell sqrt2Spec sqrt2Vint 3 2 tree_3_2 = true := rfl
private theorem c_3_3 :
    checkCertCell sqrt2Spec sqrt2Vint 3 3 tree_3_3 = true := rfl
private theorem c_3_4 :
    checkCertCell sqrt2Spec sqrt2Vint 3 4 tree_3_4 = true := rfl
private theorem c_3_5 :
    checkCertCell sqrt2Spec sqrt2Vint 3 5 tree_3_5 = true := rfl
private theorem c_3_6 :
    checkCertCell sqrt2Spec sqrt2Vint 3 6 tree_3_6 = true := rfl
private theorem c_3_7 :
    checkCertCell sqrt2Spec sqrt2Vint 3 7 tree_3_7 = true := rfl
private theorem c_3_8 :
    checkCertCell sqrt2Spec sqrt2Vint 3 8 tree_3_8 = true := rfl
private theorem c_3_9 :
    checkCertCell sqrt2Spec sqrt2Vint 3 9 tree_3_9 = true := rfl
private theorem c_3_10 :
    checkCertCell sqrt2Spec sqrt2Vint 3 10 tree_3_10 = true := rfl
private theorem c_3_11 :
    checkCertCell sqrt2Spec sqrt2Vint 3 11 tree_3_11 = true := rfl
private theorem c_3_12 :
    checkCertCell sqrt2Spec sqrt2Vint 3 12 tree_3_12 = true := rfl
private theorem c_3_13 :
    checkCertCell sqrt2Spec sqrt2Vint 3 13 tree_3_13 = true := rfl
private theorem c_3_14 :
    checkCertCell sqrt2Spec sqrt2Vint 3 14 tree_3_14 = true := rfl
private theorem c_3_15 :
    checkCertCell sqrt2Spec sqrt2Vint 3 15 tree_3_15 = true := rfl
private theorem c_4_0 :
    checkCertCell sqrt2Spec sqrt2Vint 4 0 tree_4_0 = true := rfl
private theorem c_4_1 :
    checkCertCell sqrt2Spec sqrt2Vint 4 1 tree_4_1 = true := rfl
private theorem c_4_2 :
    checkCertCell sqrt2Spec sqrt2Vint 4 2 tree_4_2 = true := rfl
private theorem c_4_3 :
    checkCertCell sqrt2Spec sqrt2Vint 4 3 tree_4_3 = true := rfl
private theorem c_4_4 :
    checkCertCell sqrt2Spec sqrt2Vint 4 4 tree_4_4 = true := rfl
private theorem c_4_5 :
    checkCertCell sqrt2Spec sqrt2Vint 4 5 tree_4_5 = true := rfl
private theorem c_4_6 :
    checkCertCell sqrt2Spec sqrt2Vint 4 6 tree_4_6 = true := rfl
private theorem c_4_7 :
    checkCertCell sqrt2Spec sqrt2Vint 4 7 tree_4_7 = true := rfl
private theorem c_4_8 :
    checkCertCell sqrt2Spec sqrt2Vint 4 8 tree_4_8 = true := rfl
private theorem c_4_9 :
    checkCertCell sqrt2Spec sqrt2Vint 4 9 tree_4_9 = true := rfl
private theorem c_4_10 :
    checkCertCell sqrt2Spec sqrt2Vint 4 10 tree_4_10 = true := rfl
private theorem c_4_11 :
    checkCertCell sqrt2Spec sqrt2Vint 4 11 tree_4_11 = true := rfl
private theorem c_4_12 :
    checkCertCell sqrt2Spec sqrt2Vint 4 12 tree_4_12 = true := rfl
private theorem c_4_13 :
    checkCertCell sqrt2Spec sqrt2Vint 4 13 tree_4_13 = true := rfl
private theorem c_4_14 :
    checkCertCell sqrt2Spec sqrt2Vint 4 14 tree_4_14 = true := rfl
private theorem c_4_15 :
    checkCertCell sqrt2Spec sqrt2Vint 4 15 tree_4_15 = true := rfl

private theorem row_ok {ks : ℕ}
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : CertTree}
    (h0 : checkCertCell sqrt2Spec sqrt2Vint ks 0 t0 = true)
    (h1 : checkCertCell sqrt2Spec sqrt2Vint ks 1 t1 = true)
    (h2 : checkCertCell sqrt2Spec sqrt2Vint ks 2 t2 = true)
    (h3 : checkCertCell sqrt2Spec sqrt2Vint ks 3 t3 = true)
    (h4 : checkCertCell sqrt2Spec sqrt2Vint ks 4 t4 = true)
    (h5 : checkCertCell sqrt2Spec sqrt2Vint ks 5 t5 = true)
    (h6 : checkCertCell sqrt2Spec sqrt2Vint ks 6 t6 = true)
    (h7 : checkCertCell sqrt2Spec sqrt2Vint ks 7 t7 = true)
    (h8 : checkCertCell sqrt2Spec sqrt2Vint ks 8 t8 = true)
    (h9 : checkCertCell sqrt2Spec sqrt2Vint ks 9 t9 = true)
    (h10 : checkCertCell sqrt2Spec sqrt2Vint ks 10 t10 = true)
    (h11 : checkCertCell sqrt2Spec sqrt2Vint ks 11 t11 = true)
    (h12 : checkCertCell sqrt2Spec sqrt2Vint ks 12 t12 = true)
    (h13 : checkCertCell sqrt2Spec sqrt2Vint ks 13 t13 = true)
    (h14 : checkCertCell sqrt2Spec sqrt2Vint ks 14 t14 = true)
    (h15 : checkCertCell sqrt2Spec sqrt2Vint ks 15 t15 = true) :
    (List.range 16).all (fun k ↦
      checkCertCell sqrt2Spec sqrt2Vint ks k
        ((#[t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13,
          t14, t15]).getD k .L)) = true := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem sqrt2_checkCertGrid : checkCertGrid sqrt2Spec sqrt2Vint sqrt2Trees = true := by
  change ((List.range 5).all fun ks ↦
    let row := (#[sqrt2Row0, sqrt2Row1, sqrt2Row2, sqrt2Row3, sqrt2Row4] :
      Array (Array CertTree)).getD ks #[]
    (List.range 16).all fun k ↦ checkCertCell sqrt2Spec sqrt2Vint ks k (row.getD k .L)) = true
  have hr : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨row_ok c_0_0 c_0_1 c_0_2 c_0_3 c_0_4 c_0_5 c_0_6 c_0_7
      c_0_8 c_0_9 c_0_10 c_0_11 c_0_12 c_0_13 c_0_14 c_0_15,
    row_ok c_1_0 c_1_1 c_1_2 c_1_3 c_1_4 c_1_5 c_1_6 c_1_7
      c_1_8 c_1_9 c_1_10 c_1_11 c_1_12 c_1_13 c_1_14 c_1_15,
    row_ok c_2_0 c_2_1 c_2_2 c_2_3 c_2_4 c_2_5 c_2_6 c_2_7
      c_2_8 c_2_9 c_2_10 c_2_11 c_2_12 c_2_13 c_2_14 c_2_15,
    row_ok c_3_0 c_3_1 c_3_2 c_3_3 c_3_4 c_3_5 c_3_6 c_3_7
      c_3_8 c_3_9 c_3_10 c_3_11 c_3_12 c_3_13 c_3_14 c_3_15,
    row_ok c_4_0 c_4_1 c_4_2 c_4_3 c_4_4 c_4_5 c_4_6 c_4_7
      c_4_8 c_4_9 c_4_10 c_4_11 c_4_12 c_4_13 c_4_14 c_4_15⟩

private noncomputable def sqrt2Eta0 : ℝ := 9 * Real.sqrt 5 / 2
private noncomputable def sqrt2R : ℝ := 29 / 11
private noncomputable def sqrt2A : ℝ := 270 / 29
private noncomputable def sqrt2Hs : ℝ := 54 / 29
private noncomputable def sqrt2Ht : ℝ := 3 / 2
private noncomputable def sqrt2B : ℝ := 11 / 40
private noncomputable def sqrt2Cdrift : ℝ := Real.log (29 / 11) / (270 / 29)

private noncomputable def sqrt2Vbase : Fin 5 → Fin 13 → ℝ := fun i j ↦
  (((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 16000

private noncomputable def sqrt2GsConst : ℝ :=
  (1 / sqrt2Hs) * splineSum2D
    (glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase)
    b3d b3 0 (-(sqrt2A / 2) / sqrt2Ht)

private noncomputable def sqrt2GtBase : ℝ :=
  (1 / sqrt2Ht) * splineSum2D
    (glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase)
    b3 b3d 0 (-(sqrt2A / 2) / sqrt2Ht)

private noncomputable def sqrt2Delta : ℝ :=
  (sqrt2Cdrift + sqrt2GsConst - sqrt2GtBase) / (-1976 / 7569 : ℝ)

private noncomputable def sqrt2Vtab : Fin 5 → Fin 13 → ℝ := fun i j ↦
  sqrt2Vbase i j + if i.1 = 0 ∧ j.1 = 2 then sqrt2Delta else 0

private theorem sum4_Icc (a b : ℤ) (h : b = a + 3) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  subst h
  have hset : Finset.Icc a (a + 3) = {a, a + 1, a + 2, a + 3} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private theorem glideCoeff_sqrt2Base (i j : ℤ) (hj : |j| ≤ 6) :
    glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase i j =
      ((gcoeffInt 5 6 6600 sqrt2Vint i j : ℤ) : ℝ) / 16000 := by
  rw [glideCoeff_def, gcoeffInt_eq (by decide : 0 < 5)]
  have hj' : |j| ≤ ((6 : ℕ) : ℤ) := hj
  have h5 : 0 < 5 := by decide
  simp only [hj', h5, ↓reduceDIte, ↓reduceIte]
  by_cases hE : Even (i / ((5 : ℕ) : ℤ))
  · simp [sqrt2Vbase]
  · simp [sqrt2Vbase]

private theorem row_q_sum (p v0 v1 v2 v3 : ℤ)
    (h0 : gcoeffInt 5 6 6600 sqrt2Vint p (-5) = v0)
    (h1 : gcoeffInt 5 6 6600 sqrt2Vint p (-4) = v1)
    (h2 : gcoeffInt 5 6 6600 sqrt2Vint p (-3) = v2)
    (h3 : gcoeffInt 5 6 6600 sqrt2Vint p (-2) = v3)
    (c ψ0 ψ1 ψ2 ψ3 : ℝ) (ψ : ℝ → ℝ)
    (hw0 : ψ (-(sqrt2A / 2) / sqrt2Ht - ((-5 : ℤ) : ℝ)) = ψ0)
    (hw1 : ψ (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) = ψ1)
    (hw2 : ψ (-(sqrt2A / 2) / sqrt2Ht - ((-3 : ℤ) : ℝ)) = ψ2)
    (hw3 : ψ (-(sqrt2A / 2) / sqrt2Ht - ((-2 : ℤ) : ℝ)) = ψ3) :
    ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        ((gcoeffInt 5 6 6600 sqrt2Vint p q : ℤ) : ℝ) / 16000 * c *
          ψ (-(sqrt2A / 2) / sqrt2Ht - q) =
      (((v0 : ℝ) * ψ0 + (v1 : ℝ) * ψ1 + (v2 : ℝ) * ψ2 + (v3 : ℝ) * ψ3) / 16000) * c := by
  rw [sum4_Icc (-5) (-2) rfl]
  have ha0 : (-5 : ℤ) + 1 = -4 := rfl
  have ha1 : (-5 : ℤ) + 2 = -3 := rfl
  have ha2 : (-5 : ℤ) + 3 = -2 := rfl
  rw [ha0, ha1, ha2, h0, h1, h2, h3, hw0, hw1, hw2, hw3]
  ring

private theorem sqrt2_base_vals :
    sqrt2GsConst = (-811509763 / 4359744000 : ℝ) ∧
    sqrt2GtBase = (-165529 / 2018400 : ℝ) := by
  have hb3_0 := b3_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_0 := b3d_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3_t := b3_pieces_of_mem_Icc (ξ := 26 / 29) (by norm_num) (by norm_num)
  have hb3d_t := b3d_pieces_of_mem_Icc (ξ := 26 / 29) (by norm_num) (by norm_num)
  let cB := glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase
  have hIcc1 : Finset.Icc ((0 : ℤ) - 1) (0 + 2) = Finset.Icc (-1 : ℤ) 2 := rfl
  have hIcc2 : Finset.Icc ((-4 : ℤ) - 1) (-4 + 2) = Finset.Icc (-5 : ℤ) (-2) := rfl
  have hgs_sp : splineSum2D cB b3d b3 0 (-(sqrt2A / 2) / sqrt2Ht) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        cB p q * b3d (0 - p) * b3 (-(sqrt2A / 2) / sqrt2Ht - q) := by
    have hs := splineSum2D_eq_cell cB (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
      (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
      (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
    rw [hs, hIcc1]; simp_rw [hIcc2]
  have hgt_sp : splineSum2D cB b3 b3d 0 (-(sqrt2A / 2) / sqrt2Ht) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        cB p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q) := by
    have hs := splineSum2D_eq_cell cB (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
      (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
      (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
    rw [hs, hIcc1]; simp_rw [hIcc2]
  have hcongr1 :
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        cB p q * b3d (0 - p) * b3 (-(sqrt2A / 2) / sqrt2Ht - q) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        ((gcoeffInt 5 6 6600 sqrt2Vint p q : ℤ) : ℝ) / 16000 * b3d (0 - p) *
          b3 (-(sqrt2A / 2) / sqrt2Ht - q) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    dsimp only [cB]
    rw [glideCoeff_sqrt2Base p q (abs_le.mpr ⟨by omega, by omega⟩)]
  have hcongr2 :
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        cB p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q) =
      ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
        ((gcoeffInt 5 6 6600 sqrt2Vint p q : ℤ) : ℝ) / 16000 * b3 (0 - p) *
          b3d (-(sqrt2A / 2) / sqrt2Ht - q) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    dsimp only [cB]
    rw [glideCoeff_sqrt2Base p q (abs_le.mpr ⟨by omega, by omega⟩)]
  have hb3t0 : b3 (-(sqrt2A / 2) / sqrt2Ht - ((-5 : ℤ) : ℝ)) = (1 - 26 / 29) ^ 3 / 6 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-5 : ℤ) : ℝ) = 26 / 29 + 1 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3_t.1
  have hb3t1 : b3 (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) =
      (4 - 6 * (26 / 29) ^ 2 + 3 * (26 / 29) ^ 3) / 6 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ) = 26 / 29 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3_t.2.1
  have hb3t2 : b3 (-(sqrt2A / 2) / sqrt2Ht - ((-3 : ℤ) : ℝ)) =
      (1 + 3 * (26 / 29) + 3 * (26 / 29) ^ 2 - 3 * (26 / 29) ^ 3) / 6 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-3 : ℤ) : ℝ) = 26 / 29 - 1 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3_t.2.2.1
  have hb3t3 : b3 (-(sqrt2A / 2) / sqrt2Ht - ((-2 : ℤ) : ℝ)) = (26 / 29) ^ 3 / 6 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-2 : ℤ) : ℝ) = 26 / 29 - 2 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3_t.2.2.2
  have hb3dt0 : b3d (-(sqrt2A / 2) / sqrt2Ht - ((-5 : ℤ) : ℝ)) = -(1 - 26 / 29) ^ 2 / 2 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-5 : ℤ) : ℝ) = 26 / 29 + 1 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3d_t.1
  have hb3dt1 : b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) =
      (-4 * (26 / 29) + 3 * (26 / 29) ^ 2) / 2 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ) = 26 / 29 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3d_t.2.1
  have hb3dt2 : b3d (-(sqrt2A / 2) / sqrt2Ht - ((-3 : ℤ) : ℝ)) =
      (1 + 2 * (26 / 29) - 3 * (26 / 29) ^ 2) / 2 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-3 : ℤ) : ℝ) = 26 / 29 - 1 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3d_t.2.2.1
  have hb3dt3 : b3d (-(sqrt2A / 2) / sqrt2Ht - ((-2 : ℤ) : ℝ)) = (26 / 29) ^ 2 / 2 := by
    rw [show -(sqrt2A / 2) / sqrt2Ht - ((-2 : ℤ) : ℝ) = 26 / 29 - 2 by
      dsimp [sqrt2A, sqrt2Ht]; norm_num]
    exact hb3d_t.2.2.2
  have hs_m1 : b3d (0 - ((-1 : ℤ) : ℝ)) = -1 / 2 := by
    rw [show (0 : ℝ) - ((-1 : ℤ) : ℝ) = 0 + 1 by norm_num]; linarith [hb3d_0.1]
  have hs_0 : b3d (0 - ((0 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3d_0.2.1]
  have hs_1 : b3d (0 - ((1 : ℤ) : ℝ)) = 1 / 2 := by
    rw [show (0 : ℝ) - ((1 : ℤ) : ℝ) = 0 - 1 by norm_num]; linarith [hb3d_0.2.2.1]
  have hs_2 : b3d (0 - ((2 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((2 : ℤ) : ℝ) = 0 - 2 by norm_num, hb3d_0.2.2.2]; norm_num
  have ht_m1 : b3 (0 - ((-1 : ℤ) : ℝ)) = 1 / 6 := by
    rw [show (0 : ℝ) - ((-1 : ℤ) : ℝ) = 0 + 1 by norm_num]; linarith [hb3_0.1]
  have ht_0 : b3 (0 - ((0 : ℤ) : ℝ)) = 2 / 3 := by
    rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3_0.2.1]
  have ht_1 : b3 (0 - ((1 : ℤ) : ℝ)) = 1 / 6 := by
    rw [show (0 : ℝ) - ((1 : ℤ) : ℝ) = 0 - 1 by norm_num]; linarith [hb3_0.2.2.1]
  have ht_2 : b3 (0 - ((2 : ℤ) : ℝ)) = 0 := by
    rw [show (0 : ℝ) - ((2 : ℤ) : ℝ) = 0 - 2 by norm_num, hb3_0.2.2.2]; norm_num
  constructor
  · dsimp only [sqrt2GsConst]
    change (1 / sqrt2Hs) * splineSum2D cB b3d b3 0 (-(sqrt2A / 2) / sqrt2Ht) = _
    rw [hgs_sp, hcongr1, sum4_Icc (-1) 2 rfl]
    have r_m1 := row_q_sum (-1) 38949 34828 31173 27277 rfl rfl rfl rfl (b3d (0 - ((-1 : ℤ) : ℝ)))
      _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_0 := row_q_sum 0 31500 26700 25702 23695 rfl rfl rfl rfl (b3d (0 - ((0 : ℤ) : ℝ)))
      _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_1 := row_q_sum 1 27100 22890 19952 18470 rfl rfl rfl rfl (b3d (0 - ((1 : ℤ) : ℝ)))
      _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have r_2 := row_q_sum 2 27039 20502 17171 15759 rfl rfl rfl rfl (b3d (0 - ((2 : ℤ) : ℝ)))
      _ _ _ _ b3 hb3t0 hb3t1 hb3t2 hb3t3
    have h0' : (-1 : ℤ) + 1 = 0 := rfl
    have h1' : (-1 : ℤ) + 2 = 1 := rfl
    have h2' : (-1 : ℤ) + 3 = 2 := rfl
    rw [h0', h1', h2', r_m1, r_0, r_1, r_2, hs_m1, hs_0, hs_1, hs_2]
    dsimp [sqrt2Hs]; norm_num
  · dsimp only [sqrt2GtBase]
    change (1 / sqrt2Ht) * splineSum2D cB b3 b3d 0 (-(sqrt2A / 2) / sqrt2Ht) = _
    rw [hgt_sp, hcongr2, sum4_Icc (-1) 2 rfl]
    have r_m1 := row_q_sum (-1) 38949 34828 31173 27277 rfl rfl rfl rfl (b3 (0 - ((-1 : ℤ) : ℝ)))
      _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_0 := row_q_sum 0 31500 26700 25702 23695 rfl rfl rfl rfl (b3 (0 - ((0 : ℤ) : ℝ)))
      _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_1 := row_q_sum 1 27100 22890 19952 18470 rfl rfl rfl rfl (b3 (0 - ((1 : ℤ) : ℝ)))
      _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have r_2 := row_q_sum 2 27039 20502 17171 15759 rfl rfl rfl rfl (b3 (0 - ((2 : ℤ) : ℝ)))
      _ _ _ _ b3d hb3dt0 hb3dt1 hb3dt2 hb3dt3
    have h0' : (-1 : ℤ) + 1 = 0 := rfl
    have h1' : (-1 : ℤ) + 2 = 1 := rfl
    have h2' : (-1 : ℤ) + 3 = 2 := rfl
    rw [h0', h1', h2', r_m1, r_0, r_1, r_2, ht_m1, ht_0, ht_1, ht_2]
    dsimp [sqrt2Ht]; norm_num

private theorem sqrt2_delta_abs_le : |sqrt2Delta * 16000| ≤ 1 := by
  have hlog := abs_le.mp abs_log_29_div_11_sub_le
  have hbase := sqrt2_base_vals
  dsimp only [sqrt2Delta, sqrt2Cdrift]
  rw [hbase.1, hbase.2, abs_le]
  constructor <;> linarith

private theorem sqrt2_init_vals :
    glideUs 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) =
      sqrt2Cdrift + sqrt2GsConst ∧
    glideUt 5 6 sqrt2Hs sqrt2Ht sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) =
      sqrt2Cdrift + sqrt2GsConst ∧
    sqrt2Cdrift + sqrt2GsConst < 0 := by
  have hb3_0 := b3_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_0 := b3d_pieces_of_mem_Icc (ξ := 0) le_rfl zero_le_one
  have hb3d_t := b3d_pieces_of_mem_Icc (ξ := 26 / 29) (by norm_num) (by norm_num)
  have hcoeff : ∀ p ∈ Finset.Icc (-1 : ℤ) 2, ∀ q ∈ Finset.Icc (-5 : ℤ) (-2),
      glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vtab p q =
        glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase p q +
          if p = 0 ∧ q = -4 then sqrt2Delta else 0 := by
    intro p hp q hq
    rw [Finset.mem_Icc] at hp hq
    have hq_le : |q| ≤ ((6 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h5 : 0 < 5 := by decide
    rw [glideCoeff_def, glideCoeff_def]
    simp only [hq_le, h5, ↓reduceDIte]
    dsimp only [sqrt2Vtab]
    have hcond : ((p % ((5 : ℕ) : ℤ)).toNat = 0 ∧
        ((if Even (p / ((5 : ℕ) : ℤ)) then q else -q) + ((6 : ℕ) : ℤ)).toNat = 2) ↔
        (p = 0 ∧ q = -4) := by
      have hp_cases : p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
      · have hE : Even ((0 : ℤ) / ((5 : ℕ) : ℤ)) := by decide
        have hm : ((0 : ℤ) % ((5 : ℕ) : ℤ)).toNat = 0 := by decide
        simp only [hE, ↓reduceIte, hm, true_and]
        constructor <;> intro h <;> omega
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
      · constructor
        · intro ⟨h1, _⟩; exact absurd h1 (by decide)
        · intro ⟨h1, _⟩; omega
    simp only [hcond]
  have hIcc1 : Finset.Icc ((0 : ℤ) - 1) (0 + 2) = Finset.Icc (-1 : ℤ) 2 := rfl
  have hIcc2 : Finset.Icc ((-4 : ℤ) - 1) (-4 + 2) = Finset.Icc (-5 : ℤ) (-2) := rfl
  have hgs : glideUs 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) =
      sqrt2Cdrift + sqrt2GsConst := by
    rw [glideUs_def, sqrt2GsConst, zero_div]
    let cT := glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vtab
    let cB := glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase
    have hsT := splineSum2D_eq_cell cT (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
      (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
      (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
    have hsB := splineSum2D_eq_cell cB (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
      (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
      (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
    change sqrt2Cdrift + 1 / sqrt2Hs * splineSum2D cT b3d b3 0 (-(sqrt2A / 2) / sqrt2Ht) =
      sqrt2Cdrift + 1 / sqrt2Hs * splineSum2D cB b3d b3 0 (-(sqrt2A / 2) / sqrt2Ht)
    rw [hsT, hsB, hIcc1]; simp_rw [hIcc2]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only [cT, cB]
    rw [hcoeff p hp q hq]
    by_cases hp0 : p = 0
    · subst hp0
      have hb0 : b3d (0 - ((0 : ℤ) : ℝ)) = 0 := by
        rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3d_0.2.1]
      rw [hb0, mul_zero, zero_mul, mul_zero, zero_mul]
    · simp [hp0]
  have hgt : glideUt 5 6 sqrt2Hs sqrt2Ht sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) =
      sqrt2Cdrift + sqrt2GsConst := by
    rw [glideUt_def, zero_div]
    let cT := glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vtab
    let cB := glideCoeff 5 6 (sqrt2B * sqrt2Ht) sqrt2Vbase
    have hsT := splineSum2D_eq_cell cT (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
      (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
      (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
      (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
    change 1 / sqrt2Ht * splineSum2D cT b3 b3d 0 (-(sqrt2A / 2) / sqrt2Ht) = _
    rw [hsT, hIcc1]; simp_rw [hIcc2]
    have hsp_split :
        ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
          cT p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q) =
        (∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
          cB p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q)) +
        sqrt2Delta * b3 (0 - ((0 : ℤ) : ℝ)) *
          b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) := by
      have hcon :
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
            cT p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q) =
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
            (cB p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q) +
              (if p = 0 ∧ q = -4 then sqrt2Delta else 0) * b3 (0 - p) *
                b3d (-(sqrt2A / 2) / sqrt2Ht - q)) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        dsimp only [cT, cB]; rw [hcoeff p hp q hq]; ring
      rw [hcon]
      simp_rw [Finset.sum_add_distrib]
      have hzero_p : ∀ p ∈ Finset.Icc (-1 : ℤ) 2, p ≠ 0 →
          ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
            (if p = 0 ∧ q = -4 then sqrt2Delta else 0) * b3 (0 - p) *
              b3d (-(sqrt2A / 2) / sqrt2Ht - q) = 0 := by
        intro p _ hp0
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hp0]
      have hsum_d :
          ∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
            (if p = 0 ∧ q = -4 then sqrt2Delta else 0) * b3 (0 - p) *
              b3d (-(sqrt2A / 2) / sqrt2Ht - q) =
          sqrt2Delta * b3 (0 - ((0 : ℤ) : ℝ)) *
            b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) := by
        rw [Finset.sum_eq_single (0 : ℤ) (fun p hp hp0 ↦ hzero_p p hp hp0)
          (fun h0 ↦ absurd (by decide : (0 : ℤ) ∈ Finset.Icc (-1 : ℤ) 2) h0)]
        rw [Finset.sum_eq_single (-4 : ℤ) (fun q _ hq4 ↦ by simp [hq4])
          (fun h4 ↦ absurd (by decide : (-4 : ℤ) ∈ Finset.Icc (-5 : ℤ) (-2)) h4)]
        simp
      rw [hsum_d]
    have hbase_sp : (1 / sqrt2Ht) *
        (∑ p ∈ Finset.Icc (-1 : ℤ) 2, ∑ q ∈ Finset.Icc (-5 : ℤ) (-2),
          cB p q * b3 (0 - p) * b3d (-(sqrt2A / 2) / sqrt2Ht - q)) = sqrt2GtBase := by
      dsimp only [sqrt2GtBase]
      have hsB := splineSum2D_eq_cell cB (fun _ hx ↦ b3_eq_zero_of_abs_ge_two hx)
        (fun _ hx ↦ b3d_eq_zero_of_abs_ge_two hx) (ks := 0) (lt := -4)
        (x := 0) (y := -(sqrt2A / 2) / sqrt2Ht)
        (by norm_num) (by norm_num) (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
        (by dsimp [sqrt2A, sqrt2Ht]; norm_num)
      change _ = 1 / sqrt2Ht * splineSum2D cB b3 b3d 0 (-(sqrt2A / 2) / sqrt2Ht)
      rw [hsB, hIcc1]; simp_rw [hIcc2]
    have hw02 : (1 / sqrt2Ht) * (b3 (0 - ((0 : ℤ) : ℝ)) *
        b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ))) = (-1976 / 7569 : ℝ) := by
      have hb0 : b3 (0 - ((0 : ℤ) : ℝ)) = 2 / 3 := by
        rw [show (0 : ℝ) - ((0 : ℤ) : ℝ) = 0 by norm_num]; linarith [hb3_0.2.1]
      have hbt : b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ)) =
          (-4 * (26 / 29 : ℝ) + 3 * (26 / 29 : ℝ) ^ 2) / 2 := by
        rw [show -(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ) = 26 / 29 by
          dsimp [sqrt2A, sqrt2Ht]; norm_num]
        exact hb3d_t.2.1
      rw [hb0, hbt]
      dsimp [sqrt2Ht]; norm_num
    rw [hsp_split, mul_add, hbase_sp]
    have hterm : (1 / sqrt2Ht) * (sqrt2Delta * b3 (0 - ((0 : ℤ) : ℝ)) *
        b3d (-(sqrt2A / 2) / sqrt2Ht - ((-4 : ℤ) : ℝ))) =
        sqrt2Delta * ((-1976 / 7569 : ℝ)) := by
      rw [← hw02]; ring
    rw [hterm]
    dsimp [sqrt2Delta]; ring
  have hneg : sqrt2Cdrift + sqrt2GsConst < 0 := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    rw [sqrt2_base_vals.1]
    dsimp [sqrt2Cdrift]
    linarith
  exact ⟨hgs, hgt, hneg⟩

private theorem sqrt2_base_counterexample :
    let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(sqrt2A / 2)]
    let ν₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth 0 1 f ∧
        DivergesGradNorm f (detAdaGradIter f sqrt2Eta0 P₁ ν₀) := by
  intro P₁ ν₀
  obtain ⟨hgs0, hgt0, hneg0⟩ := sqrt2_init_vals
  set a : ℝ := -Real.sqrt 2 * (sqrt2Cdrift + sqrt2GsConst)
  have ha : 0 < a := by nlinarith [Real.sqrt_pos.mpr two_pos]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hinit_g : glideUs 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) =
      -a / Real.sqrt 2 ∧
      glideUt 5 6 sqrt2Hs sqrt2Ht sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2)) = -a / Real.sqrt 2 := by
    rw [hgs0, hgt0]; dsimp [a]
    constructor <;> field_simp [hsq2_ne]
  have hA : sqrt2A = sqrt2Eta0 * Real.sqrt (sqrt2R ^ 2 - 1) / sqrt2R := by
    have hsq : Real.sqrt (sqrt2R ^ 2 - 1) = 12 * Real.sqrt 5 / 11 := by
      have hid : sqrt2R ^ 2 - 1 = (12 * Real.sqrt 5 / 11) ^ 2 := by
        dsimp [sqrt2R]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [hsq]
    calc sqrt2A = (9 * (Real.sqrt 5 ^ 2) * 12) / (2 * 11 * (29 / 11)) := by
          rw [Real.sq_sqrt (by norm_num)]; dsimp [sqrt2A]; norm_num
      _ = sqrt2Eta0 * (12 * Real.sqrt 5 / 11) / sqrt2R := by
          dsimp [sqrt2Eta0, sqrt2R]; ring
  have hglide : ∀ s t, glideU 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab (s + sqrt2A) (-t) =
      glideU 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab s t + Real.log sqrt2R :=
    fun s t ↦ glideU_glide (Mh := 5) (N0 := 6) (by decide) (hs := sqrt2Hs) (ht := sqrt2Ht)
      (by dsimp [sqrt2Hs]; norm_num) (S := sqrt2A)
      (by dsimp [sqrt2A, sqrt2Hs]; norm_num)
      (by dsimp [sqrt2Cdrift, sqrt2A, sqrt2R]; norm_num) sqrt2Vtab s t
  have hdiv := divergesGradNorm_glide_coord (r := sqrt2R) (η₀ := sqrt2Eta0) (A := sqrt2A) (a := a)
    (by dsimp [sqrt2R]; norm_num) (by dsimp [sqrt2Eta0]; positivity) ha hA
    (hasGradientAt_glideU 5 6 (by dsimp [sqrt2Hs]; norm_num) (by dsimp [sqrt2Ht]; norm_num)
      sqrt2Vtab)
    hglide hinit_g
  dsimp only at hdiv
  set C : ℝ := Real.sqrt (2 * (sqrt2R ^ 2 - 1)) /
    (a * Real.exp (glideU 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab 0 (-(sqrt2A / 2))))
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    C * Real.exp (glideU 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab (w.ofLp 0) (w.ofLp 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hr2 : 0 < sqrt2R ^ 2 - 1 := by dsimp [sqrt2R]; norm_num
    positivity
  let g := fun z : EuclideanSpace ℝ (Fin 2) ↦
    (C * Real.exp (glideU 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab (z.ofLp 0) (z.ofLp 1))) •
      WithLp.toLp 2
        ![glideUs 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B sqrt2Vtab (z.ofLp 0) (z.ofLp 1),
          glideUt 5 6 sqrt2Hs sqrt2Ht sqrt2B sqrt2Vtab (z.ofLp 0) (z.ofLp 1)]
  have hderiv : ∀ w, HasGradientAt f (g w) w ∧
      HasFDerivAt g (glideExpHessian 5 6 sqrt2Hs sqrt2Ht sqrt2Cdrift sqrt2B C sqrt2Vtab w) w :=
    fun w ↦ hasFDerivAt_exp_glideGrad 5 6 (by dsimp [sqrt2Hs]; norm_num)
      (by dsimp [sqrt2Ht]; norm_num) sqrt2Vtab w
  have hV_err : ∀ (i : Fin 5) (j : Fin (2 * (sqrt2Spec.Nh - 2) + 1)),
      |sqrt2Vtab i j * (sqrt2Spec.S_V : ℝ) - ((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℝ)| ≤
        (sqrt2Spec.v_err : ℝ) := by
    intro i j
    dsimp only [sqrt2Vtab, sqrt2Vbase, sqrt2Spec]
    split_ifs
    · have hid : ((((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 16000 + sqrt2Delta) *
            ((16000 : ℕ) : ℝ) -
          ((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℝ) = sqrt2Delta * 16000 := by
        push_cast; ring
      rw [hid]
      exact_mod_cast sqrt2_delta_abs_le
    · rw [add_zero]
      have hid : ((((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℤ) : ℝ) / 16000) * ((16000 : ℕ) : ℝ) -
          ((sqrt2Vint.getD i.1 #[]).getD j.1 0 : ℝ) = 0 := by
        push_cast; ring
      rw [hid, abs_zero]
      norm_num
  have hcd_err : |sqrt2Cdrift * (36 * (sqrt2Spec.S_V : ℝ) * (sqrt2Spec.D_geom : ℝ)) -
      (sqrt2Spec.cd_int : ℝ)| ≤ (sqrt2Spec.cd_err : ℝ) := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    dsimp only [sqrt2Cdrift, sqrt2Spec]
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  have htail : sqrt2Cdrift ^ 2 + sqrt2B ^ 2 ≤ (69 / 100 : ℝ) ^ 2 := by
    have hlog := abs_le.mp abs_log_29_div_11_sub_le
    dsimp only [sqrt2Cdrift, sqrt2B]
    have hc_bd : |Real.log (29 / 11) / (270 / 29)| ≤ 11 / 100 := by
      rw [abs_le]; constructor <;> linarith
    have hc2 : (Real.log (29 / 11) / (270 / 29)) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.log (29 / 11) / (270 / 29))]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.log (29 / 11) / (270 / 29))]) hc_bd
    linarith [show (11 / 100 : ℝ) ^ 2 + (11 / 40 : ℝ) ^ 2 ≤ (69 / 100 : ℝ) ^ 2 by norm_num]
  have hbound := norm_glideExpHessian_le_of_checkCertGrid sqrt2Spec (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hs := sqrt2Hs) (ht := sqrt2Ht) (c_drift := sqrt2Cdrift) (B := sqrt2B) (C := C)
    (M := 69 / 100) (by dsimp [sqrt2Hs]; norm_num) (by dsimp [sqrt2Ht]; norm_num) hC
    (by norm_num) (by dsimp [sqrt2Spec, sqrt2Hs]; norm_num)
    (by dsimp [sqrt2Spec, sqrt2Ht]; norm_num) (by dsimp [sqrt2Spec, sqrt2Hs]; norm_num)
    (by dsimp [sqrt2Spec, sqrt2Hs, sqrt2Ht]; norm_num) (by dsimp [sqrt2Spec, sqrt2Ht]; norm_num)
    (by dsimp [sqrt2Spec, sqrt2B, sqrt2Ht]; norm_num) sqrt2Vtab sqrt2Vint hV_err hcd_err
    (by dsimp [sqrt2Spec]; norm_num) htail sqrt2Trees sqrt2_checkCertGrid
  have hM_log2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hsmooth := isL0L1Smooth_of_hasFDerivAt_gradient_le
    (fun w ↦ (hderiv w).1) (fun w ↦ (hderiv w).2) (by norm_num) hM_log2 hbound
  exact ⟨f, hdiv.1, hsmooth, hdiv.2.2⟩

private theorem detAdaGradIter_const_mul {c η : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Differentiable ℝ f)
    (w₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ t : ℕ,
      let ν₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
      let νc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ c)
      detAdaGradIter (fun w ↦ Real.sqrt c * f w) η w₁ νc (t + 1) =
        detAdaGradIter f η w₁ ν₁ (t + 1) ∧
      detAdaGradCond (fun w ↦ Real.sqrt c * f w) η w₁ νc t =
        c • detAdaGradCond f η w₁ ν₁ t := by
  intro t ν₁ νc
  have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
      gradient (fun w ↦ Real.sqrt c * f w) x = Real.sqrt c • gradient f x := by
    have hg : HasGradientAt (fun w ↦ Real.sqrt c * f w) (Real.sqrt c • gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf1 := (hf x).hasGradientAt.hasFDerivAt.const_mul (Real.sqrt c)
      convert hf1 using 1
      ext v
      simp
    exact hg.gradient
  induction t with
  | zero =>
      refine ⟨by simp, ?_⟩
      ext i; simp [ν₁, νc]
  | succ k ih =>
      obtain ⟨ih_it, ih_cd⟩ := ih
      have hg : gradient (fun w ↦ Real.sqrt c * f w)
          (detAdaGradIter (fun w ↦ Real.sqrt c * f w) η w₁ νc (k + 1)) =
          Real.sqrt c • gradient f (detAdaGradIter f η w₁ ν₁ (k + 1)) := by
        rw [ih_it, hgrad_at]
      have hcd : detAdaGradCond (fun w ↦ Real.sqrt c * f w) η w₁ νc (k + 1) =
          c • detAdaGradCond f η w₁ ν₁ (k + 1) := by
        rw [detAdaGradCond_succ, detAdaGradCond_succ, ih_cd, hg]
        ext i
        simp only [PiLp.add_apply, hadamardSq_ofLp, PiLp.smul_apply, smul_eq_mul, mul_pow,
          Real.sq_sqrt hc.le]
        ring
      refine ⟨?_, hcd⟩
      rw [detAdaGradIter_succ_of_pos (t := k + 1) _ _ _ _ (by omega),
        detAdaGradIter_succ_of_pos (t := k + 1) f _ _ _ (by omega), ih_it, hcd, hgrad_at]
      have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamardMul_ofLp,
        hadamardInvSqrt_ofLp, Real.sqrt_mul hc.le]
      field_simp [hsc_ne]

private theorem scale_const_diverges_coord {c η₀ : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {w₁ : EuclideanSpace ℝ (Fin 2)}
    (hlb : IsLowerBoundedBy 0 f) (hsmooth : IsL0L1Smooth 0 1 f)
    (hdiv : DivergesGradNorm f (detAdaGradIter f η₀ w₁ (WithLp.toLp 2 (fun _ ↦ 1)))) :
    let f' : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt c * f w
    IsLowerBoundedBy 0 f' ∧ IsL0L1Smooth 0 1 f' ∧
      DivergesGradNorm f' (detAdaGradIter f' η₀ w₁ (WithLp.toLp 2 (fun _ ↦ c))) := by
  intro f'
  have hsc_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [isLowerBoundedBy_iff] at hlb
  have hflb : IsLowerBoundedBy 0 f' := by
    rw [isLowerBoundedBy_iff]
    intro w; exact mul_nonneg hsc_nn (hlb w)
  rw [isL0L1Smooth_iff] at hsmooth
  rcases hsmooth with ⟨_, _, hf_diff, hf_lip⟩
  have hf'_diff : Differentiable ℝ f' := fun w ↦ (hf_diff w).const_mul (Real.sqrt c)
  have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
      gradient f' x = Real.sqrt c • gradient f x := by
    have hg : HasGradientAt f' (Real.sqrt c • gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf1 := (hf_diff x).hasGradientAt.hasFDerivAt.const_mul (Real.sqrt c)
      convert hf1 using 1
      ext v
      simp
    exact hg.gradient
  have hf'_smooth : IsL0L1Smooth 0 1 f' := by
    rw [isL0L1Smooth_iff]
    refine ⟨le_rfl, one_pos, hf'_diff, fun w₁ w₂ hw ↦ ?_⟩
    rw [hgrad_at w₁, hgrad_at w₂, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hsc_nn]
    have hlip := hf_lip w₁ w₂ hw
    rw [one_mul, add_zero] at hlip ⊢
    calc Real.sqrt c * ‖gradient f w₁ - gradient f w₂‖
        ≤ Real.sqrt c * (‖gradient f w₁‖ * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left hlip hsc_nn
      _ = (Real.sqrt c * ‖gradient f w₁‖) * ‖w₁ - w₂‖ := by ring
  rw [divergesGradNorm_iff] at hdiv ⊢
  have hev : ∀ t ≥ 1, ‖gradient f' (detAdaGradIter f' η₀ w₁ (WithLp.toLp 2 (fun _ ↦ c)) t)‖ =
      Real.sqrt c * ‖gradient f (detAdaGradIter f η₀ w₁ (WithLp.toLp 2 (fun _ ↦ 1)) t)‖ := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [(detAdaGradIter_const_mul hc hf_diff w₁ k).1, hgrad_at, norm_smul,
      Real.norm_of_nonneg hsc_nn]
  have htend : Tendsto
      (fun t ↦ Real.sqrt c *
        ‖gradient f (detAdaGradIter f η₀ w₁ (WithLp.toLp 2 (fun _ ↦ 1)) t)‖) atTop atTop :=
    hdiv.const_mul_atTop hsc_pos
  exact ⟨hflb, hf'_smooth,
    htend.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ (hev t ht).symm)⟩

/-- Coordinatewise AdaGrad divergence for arbitrary dimension `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`,
`η > 9 * √5 / (2 * L₁)`, and any positive initial conditioner `ν₀` with `ν₀.ofLp 0 = ν₀.ofLp 1`. -/
theorem exists_adaGrad_diverges_of_uniform_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η)
    (ν₀ : EuclideanSpace ℝ (Fin d)) (hν₀_pos : ∀ l, 0 < ν₀.ofLp l)
    (hν₀_eq : ν₀.ofLp ⟨0, by omega⟩ = ν₀.ofLp ⟨1, by omega⟩) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradIter f η w₁ ν₀) := by
  obtain ⟨f2, hlb2, hs2, hdiv2⟩ := sqrt2_base_counterexample
  set c : ℝ := ν₀.ofLp ⟨0, by omega⟩
  have hc : 0 < c := hν₀_pos ⟨0, by omega⟩
  obtain ⟨hlb_c, hs_c, hdiv_c⟩ := scale_const_diverges_coord hc hlb2 hs2 hdiv2
  set α : ℝ := η / sqrt2Eta0
  have hη₀_pos : 0 < sqrt2Eta0 := by dsimp [sqrt2Eta0]; positivity
  have hη_div : sqrt2Eta0 / L₁ < η := by
    have heq : sqrt2Eta0 / L₁ = 9 * Real.sqrt 5 / (2 * L₁) := by dsimp [sqrt2Eta0]; ring
    rwa [heq]
  have hη_pos : 0 < η := lt_trans (div_pos hη₀_pos hL₁) hη_div
  have hα_nn : 0 ≤ α := (div_pos hη_pos hη₀_pos).le
  have hf_diff : Differentiable ℝ (fun w ↦ Real.sqrt c * f2 w) := by
    rw [isL0L1Smooth_iff] at hs_c; exact hs_c.2.2.1
  have hν₀_match : ∀ i : Fin 2, ν₀.ofLp ⟨i.1, lt_of_lt_of_le i.2 hd⟩ =
      (WithLp.toLp 2 (fun _ ↦ c) : EuclideanSpace ℝ (Fin 2)).ofLp i := by
    intro i; fin_cases i
    · exact rfl
    · exact hν₀_eq.symm
  refine ⟨scaleLiftObj d hd α (fun w ↦ Real.sqrt c * f2 w),
    α • lift2 d hd (WithLp.toLp 2 ![0, -(sqrt2A / 2)]),
    isLowerBoundedBy_scaleLiftObj hd hα_nn hlb_c,
    isL0L1Smooth_scaleLiftObj hd hL₀ hL₁ hη₀_pos hη_div hs_c,
    divergesGradNorm_scaleLiftObj_coord hd hη₀_pos hη_pos hf_diff ν₀ _ hν₀_match hdiv_c⟩

/-- Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) for fixed unit initial
conditioner `ν₀ = (1, …, 1)`: for any `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`, and `η > 9 * √5 / (2 * L₁)`,
there exists a lower-bounded `(L₀, L₁)`-smooth objective `f` and initialization `w₁` on which
coordinatewise AdaGrad diverges. -/
theorem exists_adaGrad_diverges_one_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradIter f η w₁ (WithLp.toLp 2 (fun _ ↦ 1))) :=
  exists_adaGrad_diverges_of_uniform_gt hd hL₀ hL₁ hη (WithLp.toLp 2 (fun _ ↦ 1))
    (fun _ ↦ zero_lt_one) rfl

/-- Exact Theorem 5 (`Main_Results.tex:422–425`): for every `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`, and
learning rate `η > 9 * √5 / (2 * L₁)`, there exist a lower-bounded `(L₀, L₁)`-smooth objective `f`,
initialization `w₁`, and positive initial conditioner `ν₀` on which coordinatewise AdaGrad diverges.
-/
theorem exists_adaGrad_diverges_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)),
      (∀ l, 0 < ν₀.ofLp l) ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradIter f η w₁ ν₀) := by
  obtain ⟨f, w₁, hlb, hsm, hdiv⟩ := exists_adaGrad_diverges_one_of_gt hd hL₀ hL₁ hη
  exact ⟨f, w₁, WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one, hlb, hsm, hdiv⟩

end Papers.arxiv_2305_18471
