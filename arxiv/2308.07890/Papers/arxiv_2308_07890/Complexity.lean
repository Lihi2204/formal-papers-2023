module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# Complexity Foundations of EduSAT: Cook–Levin and Graph Coloring

Formalizes the complexity-theoretic statements in Section 1 (`main.tex:58`) of
`arXiv:2308.07890` (*EduSAT: A Pedagogical Tool for Theory and Applications of Boolean
Satisfiability*): by the Cook–Levin theorem, `SAT` is `NP`-complete, so every problem in `NP`
— and in particular graph `k`-coloring (including `3`-coloring) — reduces to `SAT` in
polynomial time.

All definitions and theorems are instantiated directly on canonical `CslibFrontier` carriers
(`Cslib.Complexity.SAT`, `Cslib.Complexity.KColoring`, `Cslib.Complexity.NPComplete`,
`Cslib.Complexity.PolyTimeReducible`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2308_07890.sat_npComplete`: `SAT` is `NP`-complete (Cook–Levin theorem).
* `Papers.arxiv_2308_07890.sat_npHard`: `SAT` is `NP`-hard (Cook–Levin theorem).
* `Papers.arxiv_2308_07890.np_polyTimeReducible_sat`: every language in `NP` is
  polynomial-time many-one reducible to `SAT`.
* `Papers.arxiv_2308_07890.kColoring_polyTimeReducible_sat`: graph `k`-coloring reduces to
  `SAT` in polynomial time for every `k : ℕ`.
* `Papers.arxiv_2308_07890.threeColoring_polyTimeReducible_sat`: graph `3`-coloring reduces to
  `SAT` in polynomial time.
* `Papers.arxiv_2308_07890.kColoring_npComplete`: graph `k`-coloring is `NP`-complete for
  `k ≥ 3`.
* `Papers.arxiv_2308_07890.threeColoring_npComplete`: graph `3`-coloring is `NP`-complete.
-/

public section

namespace Papers.arxiv_2308_07890

open Cslib.Complexity

/-- By the Cook–Levin theorem (`main.tex:58`), Boolean satisfiability (`SAT`) is `NP`-complete. -/
theorem sat_npComplete : NPComplete encCNF SAT :=
  CookLevin.SAT_npComplete

/-- By the Cook–Levin theorem (`main.tex:58`), `SAT` is `NP`-hard. -/
theorem sat_npHard : NPHard encCNF SAT :=
  CookLevin.SAT_npHard

/-- Every problem in `NP` reduces to `SAT` by a deterministic polynomial-time reduction
(`main.tex:58`). -/
theorem np_polyTimeReducible_sat {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NP enc) : PolyTimeReducible enc encCNF A SAT :=
  CookLevin.SAT_npHard enc A hA

/-- Graph `k`-coloring belongs to `NP` and therefore reduces to `SAT` in polynomial time
(`main.tex:58`). -/
theorem kColoring_polyTimeReducible_sat (k : ℕ) :
    PolyTimeReducible encGraph encCNF (KColoring k) SAT :=
  CookLevin.SAT_npHard encGraph (KColoring k) (KColoring.mem_NP k)

/-- Graph `3`-coloring reduces to `SAT` in polynomial time (`main.tex:58`). -/
theorem threeColoring_polyTimeReducible_sat :
    PolyTimeReducible encGraph encCNF ThreeColoring SAT :=
  kColoring_polyTimeReducible_sat 3

/-- Graph `k`-coloring is `NP`-complete for every `k ≥ 3` (`main.tex:58`). -/
theorem kColoring_npComplete {k : ℕ} (hk : 3 ≤ k) : NPComplete encGraph (KColoring k) :=
  Cslib.Complexity.KColoring_npComplete hk

/-- Graph `3`-coloring is `NP`-complete (`main.tex:58`). -/
theorem threeColoring_npComplete : NPComplete encGraph ThreeColoring :=
  Cslib.Complexity.ThreeColoring_npComplete

end Papers.arxiv_2308_07890
