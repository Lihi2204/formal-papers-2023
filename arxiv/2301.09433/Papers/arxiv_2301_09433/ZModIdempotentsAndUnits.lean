module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.ZModIdempotents
public import Papers.arxiv_2301_09433.ZModUnitsAndDiameter

/-!
# Idempotents, Self-Inverse Units, and Diameter of $Cl_2(\mathbb{Z}_n)$

Re-export module combining the Chinese Remainder Theorem decomposition and idempotent counts in
$\mathbb{Z}_n$ (`Papers.arxiv_2301_09433.ZModIdempotents`, Proposition 2.1 / )
with the self-inverse unit counts and diameter classification for $Cl_2(\mathbb{Z}_n)$
(`Papers.arxiv_2301_09433.ZModUnitsAndDiameter`, Propositions 3.1–3.2 / ,
) from Randhir Singh and S. C. Patekar, *On the Clean Graph of a Ring*
(`arXiv:2301.09433`).
-/
