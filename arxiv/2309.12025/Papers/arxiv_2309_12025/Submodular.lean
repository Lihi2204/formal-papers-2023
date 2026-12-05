module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.KSubmodular
public import Papers.arxiv_2309_12025.Defs

import Mathlib.Tactic.Linarith

/-!
# $k$-Submodular Functions and the Ward–Živný Characterization

This module binds Section I (Definition 1, eq. (1)) and Section III (`\label{sec:pre}`,
lines 254–280, 291, eqs. (2)–(4)) of Dung T. K. Ha, Canh V. Pham, Tan D. Tran, and Huan X. Hoang,
*Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization under a Knapsack
Constraint* (`arXiv:2309.12025v1`) directly to the canonical `PaperLib` theory in
`PaperLib.Optimization.Combinatorial.KSubmodular`:

* `IsKSubmodular`, `marginalGain`, `IsOrthantSubmodular`, `IsPairwiseMonotone`: transparent aliases
  for `Optimization.IsKSubmodular`, `Optimization.kMarginalGain`,
  `Optimization.IsOrthantSubmodular`, and `Optimization.IsPairwiseMonotone`.
* 1-to-1 recalls of the Ward–Živný characterization
  (`isKSubmodular_iff_orthantSubmodular_and_pairwiseMonotone`), the $k = 1$ reduction to
  `TauCeti.IsSubmodular` (`isKSubmodular_one_iff_isSubmodular`), and the polymatroid lift
  (`isKSubmodular_comp_indexedGraph_of_isPolymatroidFn`).
* Paper corollaries `exists_marginalGain_nonneg` (for $k \ge 2$) and `join_le_add_of_disjoint`.
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function Optimization

section KSubmodular

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Transparent alias for $k$-submodularity (`Optimization.IsKSubmodular`, Definition 1,
eqs. (1)–(2)). -/
abbrev IsKSubmodular (f : KSet k V → ℝ) : Prop := Optimization.IsKSubmodular f

/-- Transparent alias for marginal gain $\Delta_{(e, i)} f(\mathbf{x})$
(`Optimization.kMarginalGain`, Section III, lines 263–267). -/
abbrev marginalGain (f : KSet k V → ℝ) (e : V) (i : Fin k) (x : KSet k V) : ℝ :=
  Optimization.kMarginalGain f i e x

/-- Transparent alias for orthant submodularity (`Optimization.IsOrthantSubmodular`, eq. (3)). -/
abbrev IsOrthantSubmodular (f : KSet k V → ℝ) : Prop := Optimization.IsOrthantSubmodular f

/-- Transparent alias for pairwise monotonicity (`Optimization.IsPairwiseMonotone`, eq. (4)). -/
abbrev IsPairwiseMonotone (f : KSet k V → ℝ) : Prop := Optimization.IsPairwiseMonotone f

/-- Definitional unfolding of `marginalGain`. -/
theorem marginalGain_def (f : KSet k V → ℝ) (e : V) (i : Fin k) (x : KSet k V) :
    marginalGain f e i x = f (x.assign i e) - f x :=
  Optimization.kMarginalGain_def f i e x

/-- When $e \notin \mathrm{supp}(\mathbf{x})$,
$\Delta_{(e, i)} f(\mathbf{x}) = f(\mathbf{x} \sqcup (e, i)) - f(\mathbf{x})$. -/
theorem marginalGain_eq_sqcup_kSingleton {f : KSet k V → ℝ} {x : KSet k V} {e : V}
    (he : e ∉ x.supp) (i : Fin k) :
    marginalGain f e i x = f (x.sqcup (kSingleton e i)) - f x := by
  rw [marginalGain_def, assign_eq_sqcup_kSingleton_of_notMem_supp he]

/-- When $f(\mathbf{0}) = 0$, the marginal gain at $\mathbf{0}$ equals the singleton evaluation
$f((e, i))$. -/
@[simp, grind =]
theorem marginalGain_bot_of_map_bot {f : KSet k V → ℝ} (hf0 : f ⊥ = 0) (e : V) (i : Fin k) :
    marginalGain f e i ⊥ = f (kSingleton e i) := by
  rw [marginalGain_def, bot_assign, hf0, sub_zero]

/-- **Ward–Živný characterization** (Section III, lines 270–280): $f : (k+1)^V \to \mathbb{R}$ is
$k$-submodular if and only if $f$ is orthant submodular and pairwise monotone. -/
theorem isKSubmodular_iff_orthantSubmodular_and_pairwiseMonotone (f : KSet k V → ℝ) :
    IsKSubmodular f ↔ IsOrthantSubmodular f ∧ IsPairwiseMonotone f :=
  Optimization.isKSubmodular_iff_isOrthantSubmodular_and_isPairwiseMonotone

/-- For any pairwise monotone function $f$ on $(k+1)^V$ with $k \ge 2$ and any
$e \notin \mathrm{supp}(\mathbf{x})$, there exists $i \in [k]$ such that
$\Delta_{(e, i)} f(\mathbf{x}) \ge 0$. -/
theorem exists_marginalGain_nonneg {f : KSet k V → ℝ} (hpm : IsPairwiseMonotone f)
    (hk : 2 ≤ k) {x : KSet k V} {e : V} (he : e ∉ x.supp) :
    ∃ i : Fin k, 0 ≤ marginalGain f e i x := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hsum := hpm x hne he
  by_cases h0 : 0 ≤ marginalGain f e i₀ x
  · exact ⟨i₀, h0⟩
  · exact ⟨i₁, by linarith⟩

/-- Disjoint-support subadditivity of a normalized $k$-submodular function: if $f(\mathbf{0}) = 0$
and $\mathrm{supp}(\mathbf{x}) \cap \mathrm{supp}(\mathbf{y}) = \emptyset$, then
$f(\mathbf{x} \sqcup \mathbf{y}) \le f(\mathbf{x}) + f(\mathbf{y})$
(used in Lemma 2, line 622, and Theorem 1, line 671). -/
theorem join_le_add_of_disjoint {f : KSet k V → ℝ} (hf : IsKSubmodular f)
    (hf0 : f ⊥ = 0) {x y : KSet k V} (hdisj : Disjoint x.supp y.supp) :
    f (x.sqcup y) ≤ f x + f y := by
  have hsub := hf x y
  rw [inf_eq_bot_of_disjoint_supp hdisj, hf0, zero_add] at hsub
  exact hsub

/-- When $k = 1$, $1$-submodularity of $g \circ \mathrm{finOneOrderIso}$ is equivalent to
`TauCeti.IsSubmodular g` on `Finset V` (Section III, line 291). -/
theorem isKSubmodular_one_iff_isSubmodular (g : Finset V → ℝ) :
    IsKSubmodular (fun x : KSet 1 V ↦ g (KSubpartition.finOneOrderIso x)) ↔
      TauCeti.IsSubmodular g :=
  (Optimization.isSubmodular_iff_isKSubmodular_comp_finOneOrderIso (g := g)).symm

/-- Lifting any polymatroid function `g : Finset (V × Fin k) → ℝ` via `x ↦ g x.indexedGraph`
yields a normalized, nonnegative, $k$-submodular function. -/
theorem isKSubmodular_comp_indexedGraph_of_isPolymatroidFn {g : Finset (V × Fin k) → ℝ}
    (hg : IsPolymatroidFn g) :
    IsKSubmodular (fun x : KSet k V ↦ g x.indexedGraph) ∧
      g (⊥ : KSet k V).indexedGraph = 0 ∧ ∀ x : KSet k V, 0 ≤ g x.indexedGraph :=
  ⟨(Optimization.isKSubmodular_comp_indexedGraph hg.monotone hg.submodular).2,
   by simp [hg.map_empty],
   fun x ↦ Optimization.nonneg_comp_indexedGraph hg.map_empty hg.monotone x⟩

end KSubmodular

end Papers.arxiv_2309_12025
