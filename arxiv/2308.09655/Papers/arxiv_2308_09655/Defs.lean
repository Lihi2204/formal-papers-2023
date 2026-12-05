module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Shared Definitions for arXiv:2308.09655

Defines `CowState` for Section 6.9 (Sun–Bollt–Porter–Dawkins cow-herd coordination model).
-/

@[expose] public section

namespace Papers.arxiv_2308_09655

/-- Observable discrete state $\theta \in \{\mathcal{E}, \mathcal{R}, \mathcal{S}\}$
(line 2105). -/
inductive CowState : Type
  /-- Eating / standing-to-graze state $\mathcal{E}$. -/ | eating : CowState
  /-- Lying down / ruminating state $\mathcal{R}$. -/ | lying : CowState
  /-- Standing (non-eating) state $\mathcal{S}$. -/ | standing : CowState
  deriving DecidableEq

end Papers.arxiv_2308_09655
