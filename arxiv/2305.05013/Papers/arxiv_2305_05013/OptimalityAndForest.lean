/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Optimality
public import Papers.arxiv_2305_05013.ForestOptimization

/-!
# MISO Optimality of Connected BD-RIS, Minimum Edge Count, and Forest-Connected Optimization

Compatibility re-export module combining:

* `Papers.arxiv_2305_05013.Optimality` — Section III.A and Appendices A–B connected-component upper
  bound, generic MISO optimality characterization, and minimum edge/admittance bounds;
* `Papers.arxiv_2305_05013.ForestOptimization` — Section IV.B
  forest-connected block-diagonal optimization and monotone convergence.
-/
