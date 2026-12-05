module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00589.BilinearSystems
public import Papers.arxiv_2310_00589.PatternGraph
public import Mathlib.Data.List.TFAE

/-!
# Graph-Theoretic Characterizations of Structural Controllability and Accessibility on `SE(n)`

This module proves the main graph-theoretic equivalence theorems for structured driftless and
drift bilinear control systems on the special Euclidean group $\mathrm{SE}(n)$, resolving the first
problem posed in the paper:

* A pattern $\mathcal{B}_\Lambda \subseteq \mathfrak{se}(n)$ is structurally controllable if and
  only if the $n$-th solid/broken transitive closure $\mathcal{G}^{(n)}$ of its pattern graph
  $\mathcal{G}(\mathcal{B}_\Lambda)$ is the complete graph $K_{n+1}$, and (for $1 \le n$) if and
  only if both $\mathcal{G}(\mathcal{B}_\Lambda)$ on $\{1, \dots, n + 1\}$ and the rotation
  subgraph $\mathcal{G}(\mathcal{B}_\Lambda(1:n, 1:n))$ on $\{1, \dots, n\}$ are connected.
* A pattern $\mathcal{B}_\Lambda \subseteq \mathfrak{se}(n)$ is structurally accessible for
  bilinear systems with drift if and only if $\mathcal{G}^{(n)}$ is the complete graph $K_{n+1}$
  (and, for $1 \le n$, if and only if both $\mathcal{G}(\mathcal{B}_\Lambda)$ and
  $\mathcal{G}(\mathcal{B}_\Lambda(1:n, 1:n))$ are connected).

Both characterizations are established under standard Lean axioms and are bridged directly to
continuous piecewise-$C^1$ matrix ordinary differential equation trajectories on
$\mathrm{SE}(n) \le \mathrm{GL}_{n+1}(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2310_00589.isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top`
* `Papers.arxiv_2310_00589.isSEStructurallyControllable_iff_connected`
* `Papers.arxiv_2310_00589.isSEStructurallyControllable_tfae`
* `Papers.arxiv_2310_00589.exists_seMatrixODEControllable_iff_connected`
* `Papers.arxiv_2310_00589.not_connected_patternRotationGraph_zero`
* `Papers.arxiv_2310_00589.isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top`
* `Papers.arxiv_2310_00589.isSEStructurallyAccessible_iff_connected`
* `Papers.arxiv_2310_00589.isSEStructurallyAccessible_tfae`
* `Papers.arxiv_2310_00589.exists_seMatrixODEAccessible_iff_patternTransitiveClosure_eq_top`
* `Papers.arxiv_2310_00589.isSEStructurallyControllable_univ`,
  `Papers.arxiv_2310_00589.not_isSEStructurallyControllable_empty`.

## Source correspondence

Formalized from `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 2.3: `isSEStructurallyControllable_tfae`,
  `isSEStructurallyAccessible_tfae`.
* Section 3:
  `isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top`,
  `isSEStructurallyControllable_iff_connected`, `isSEStructurallyControllable_tfae`,
  `exists_seMatrixODEControllable_iff_connected`.
* Section 3:
  `isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top`,
  `isSEStructurallyAccessible_iff_connected`, `isSEStructurallyAccessible_tfae`,
  `exists_seMatrixODEAccessible_iff_patternTransitiveClosure_eq_top`.

## Formalization Notes

None (in `isSEStructurallyControllable_iff_connected` and `isSEStructurallyControllable_tfae`, the
standing positive-dimension convention $1 \le n$ of Section 1.3 ensures the rotation vertex set
$\mathrm{Fin}\, n$ is nonempty; `not_connected_patternRotationGraph_zero` records why condition
`(iii)` requires $1 \le n$, whereas `(i) ↔ (ii)` and `\label{thm:s-accessibility}` hold for all
$n : \mathbb{N}$).
-/

public section

namespace Papers.arxiv_2310_00589

open Matrix LieAlgebra.SpecialEuclidean PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

/-! ### Structural controllability on `SE(n)` -/

section StructuralControllability

/-- A pattern `Λ : SEPattern n` on `SE(n)` is structurally controllable if and only if the `n`-th
solid/broken transitive closure `patternTransitiveClosure Λ` of `patternGraph Λ` is the complete
graph `⊤` on `Fin (n + 1)`. -/
theorem isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top {n : ℕ}
    (Λ : SEPattern n) :
    IsSEStructurallyControllable Λ ↔ patternTransitiveClosure Λ = ⊤ := by
  rw [isSEStructurallyControllable_iff_lieSpan_eq_top, lieSpan_patternSubspace_eq_top_iff]

/-- For `1 ≤ n`, a pattern `Λ : SEPattern n` on `SE(n)` is structurally controllable if and only if
both `patternGraph Λ` (on `Fin (n + 1)`) and the top-left rotation subgraph
`patternRotationGraph Λ` (on `Fin n`) are connected. -/
theorem isSEStructurallyControllable_iff_connected {n : ℕ} (hn : 1 ≤ n) (Λ : SEPattern n) :
    IsSEStructurallyControllable Λ ↔
      (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected := by
  rw [isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top,
    patternTransitiveClosure_eq_top_iff_connected hn]

/-- Three-way graph-theoretic equivalence for structural controllability on `SE(n)` (`1 ≤ n`):
(1) `Λ` is structurally controllable;
(2) the `n`-th transitive closure `patternTransitiveClosure Λ` is the complete graph `⊤`;
(3) both `patternGraph Λ` and `patternRotationGraph Λ` are connected. -/
theorem isSEStructurallyControllable_tfae {n : ℕ} (hn : 1 ≤ n) (Λ : SEPattern n) :
    List.TFAE
      [IsSEStructurallyControllable Λ,
       patternTransitiveClosure Λ = ⊤,
       (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected] := by
  tfae_have 1 ↔ 2 := isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top Λ
  tfae_have 2 ↔ 3 := patternTransitiveClosure_eq_top_iff_connected hn Λ
  tfae_finish

/-- Matrix-ODE formulation of structural controllability on `SE(n)` (`1 ≤ n`): there exist `1 ≤ m`
and structured generators `B₁, ..., B_m ∈ patternSubspace Λ` whose continuous piecewise-$C^1$
driftless matrix differential equation `X'(t) = (∑ u_i(t) B_i) X(t)` is globally controllable on
`SE(n)` if and only if both `patternGraph Λ` and `patternRotationGraph Λ` are connected. -/
theorem exists_seMatrixODEControllable_iff_connected {n : ℕ} (hn : 1 ≤ n) (Λ : SEPattern n) :
    (∃ m : ℕ, 1 ≤ m ∧ ∃ B : Fin m → se n,
      (∀ i, B i ∈ patternSubspace Λ) ∧
        IsMatrixODEControllable (Matrix.specialEuclideanSubgroup n) 0 (fun i ↦ (B i).1)) ↔
      (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected := by
  rw [← isSEStructurallyControllable_iff_connected hn Λ, isSEStructurallyControllable_def]
  refine exists_congr fun m ↦ ?_
  rw [isSEMStructurallyControllable_def]
  refine and_congr_right fun _ ↦ exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  exact (isSEDriftlessControllable_iff_ode B).symm

/-- In dimension `n = 0`, every pattern `Λ : SEPattern 0` satisfies structural controllability,
`patternTransitiveClosure Λ = ⊤`, and `(patternGraph Λ).Connected`, whereas
`patternRotationGraph Λ` on `Fin 0` is not `SimpleGraph.Connected` because `Fin 0` is empty. -/
theorem not_connected_patternRotationGraph_zero (Λ : SEPattern 0) :
    IsSEStructurallyControllable Λ ∧
      patternTransitiveClosure Λ = ⊤ ∧
      (patternGraph Λ).Connected ∧
      ¬ (patternRotationGraph Λ).Connected := by
  have htop : patternTransitiveClosure Λ = ⊤ := by
    ext u v
    fin_cases u; fin_cases v
    simp
  have hG : (patternGraph Λ).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u; fin_cases v
    exact SimpleGraph.Reachable.rfl
  have hnotR : ¬ (patternRotationGraph Λ).Connected := fun hconn ↦
    Fin.elim0 hconn.nonempty.some
  exact ⟨(isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top Λ).mpr htop,
    htop, hG, hnotR⟩

end StructuralControllability

/-! ### Structural accessibility with drift on `SE(n)` -/

section StructuralAccessibility

/-- A pattern `Λ : SEPattern n` is structurally accessible for bilinear systems with drift on
`SE(n)` if and only if the `n`-th solid/broken transitive closure `patternTransitiveClosure Λ` is
the complete graph `⊤` on `Fin (n + 1)`. -/
theorem isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top {n : ℕ}
    (Λ : SEPattern n) :
    IsSEStructurallyAccessible Λ ↔ patternTransitiveClosure Λ = ⊤ := by
  rw [isSEStructurallyAccessible_iff_isSEStructurallyControllable,
    isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top]

/-- For `1 ≤ n`, a pattern `Λ : SEPattern n` is structurally accessible for bilinear systems with
drift on `SE(n)` if and only if both `patternGraph Λ` and `patternRotationGraph Λ` are
connected. -/
theorem isSEStructurallyAccessible_iff_connected {n : ℕ} (hn : 1 ≤ n) (Λ : SEPattern n) :
    IsSEStructurallyAccessible Λ ↔
      (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected := by
  rw [isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top,
    patternTransitiveClosure_eq_top_iff_connected hn]

/-- Three-way graph-theoretic equivalence for structural accessibility with drift on `SE(n)`
(`1 ≤ n`). -/
theorem isSEStructurallyAccessible_tfae {n : ℕ} (hn : 1 ≤ n) (Λ : SEPattern n) :
    List.TFAE
      [IsSEStructurallyAccessible Λ,
       patternTransitiveClosure Λ = ⊤,
       (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected] := by
  tfae_have 1 ↔ 2 := isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top Λ
  tfae_have 2 ↔ 3 := patternTransitiveClosure_eq_top_iff_connected hn Λ
  tfae_finish

/-- Matrix-ODE formulation of structural accessibility on `SE(n)`: there exist `1 ≤ m` and
structured matrices `B₀, B₁, ..., B_m ∈ patternSubspace Λ` whose continuous piecewise-$C^1$ drift
matrix differential equation `X'(t) = B₀ X(t) + (∑ u_i(t) B_i) X(t)` is globally accessible on
`SE(n)` if and only if `patternTransitiveClosure Λ = ⊤`. -/
theorem exists_seMatrixODEAccessible_iff_patternTransitiveClosure_eq_top {n : ℕ}
    (Λ : SEPattern n) :
    (∃ m : ℕ, 1 ≤ m ∧ ∃ (B₀ : se n) (B : Fin m → se n),
      B₀ ∈ patternSubspace Λ ∧ (∀ i, B i ∈ patternSubspace Λ) ∧
        IsMatrixODEAccessible (Matrix.specialEuclideanSubgroup n) B₀.1 (fun i ↦ (B i).1)) ↔
      patternTransitiveClosure Λ = ⊤ := by
  rw [← isSEStructurallyAccessible_iff_patternTransitiveClosure_eq_top Λ,
    isSEStructurallyAccessible_def]
  refine exists_congr fun m ↦ ?_
  rw [isSEMStructurallyAccessible_def]
  refine and_congr_right fun _ ↦ exists_congr fun B₀ ↦ exists_congr fun B ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact (isSEDriftAccessible_iff_ode B₀ B).symm

end StructuralAccessibility

/-! ### Extremal pattern benchmarks (`Finset.univ` vs `∅`) -/

section ExtremalBenchmarks

/-- The full interconnection pattern `Finset.univ : SEPattern n` has complete associated graph
`⊤ : SimpleGraph (Fin (n + 1))`. -/
@[simp]
theorem patternGraph_univ (n : ℕ) : patternGraph (Finset.univ : SEPattern n) = ⊤ := by
  ext u v
  cases u using Fin.lastCases with
  | last =>
    cases v using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_ne_last j).symm]
  | cast i =>
    cases v using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast j =>
      simp only [patternGraph_adj_castSucc_castSucc, Finset.mem_univ, and_true, SimpleGraph.top_adj,
        ne_eq, Fin.castSucc_inj]
      exact ne_iff_lt_or_gt.symm

/-- The empty interconnection pattern `∅ : SEPattern n` has empty associated graph `⊥`. -/
@[simp]
theorem patternGraph_empty (n : ℕ) : patternGraph (∅ : SEPattern n) = ⊥ := by
  ext u v
  cases u using Fin.lastCases <;> cases v using Fin.lastCases <;> simp

/-- In every dimension `n : ℕ`, the full pattern `Finset.univ : SEPattern n` is structurally
controllable on `SE(n)`. -/
theorem isSEStructurallyControllable_univ (n : ℕ) :
    IsSEStructurallyControllable (Finset.univ : SEPattern n) := by
  rw [isSEStructurallyControllable_iff_patternTransitiveClosure_eq_top,
    patternTransitiveClosure_def, patternTransitiveClosureIter_def]
  refine top_unique ?_
  calc
    (⊤ : SimpleGraph (Fin (n + 1))) = patternGraph (Finset.univ : SEPattern n) :=
      (patternGraph_univ n).symm
    _ = seTransitiveClosureIter (patternGraph (Finset.univ : SEPattern n)) 0 := by simp
    _ ≤ seTransitiveClosureIter (patternGraph (Finset.univ : SEPattern n)) n :=
      seTransitiveClosureIter_mono _ (Nat.zero_le n)

/-- In every dimension `n : ℕ`, the full pattern `Finset.univ : SEPattern n` is structurally
accessible on `SE(n)`. -/
theorem isSEStructurallyAccessible_univ (n : ℕ) :
    IsSEStructurallyAccessible (Finset.univ : SEPattern n) :=
  (isSEStructurallyAccessible_iff_isSEStructurallyControllable _).mpr
    (isSEStructurallyControllable_univ n)

/-- For `1 ≤ n`, the empty pattern `∅ : SEPattern n` is not structurally controllable on `SE(n)`. -/
theorem not_isSEStructurallyControllable_empty {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSEStructurallyControllable (∅ : SEPattern n) := by
  rw [isSEStructurallyControllable_iff_connected hn, patternGraph_empty]
  rintro ⟨hconn, -⟩
  exact Fin.castSucc_ne_last ⟨0, hn⟩
    (SimpleGraph.reachable_bot.mp (hconn.preconnected (⟨0, hn⟩ : Fin n).castSucc (Fin.last n)))

/-- For `1 ≤ n`, the empty pattern `∅ : SEPattern n` is not structurally accessible on `SE(n)`. -/
theorem not_isSEStructurallyAccessible_empty {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSEStructurallyAccessible (∅ : SEPattern n) := by
  rw [isSEStructurallyAccessible_iff_isSEStructurallyControllable]
  exact not_isSEStructurallyControllable_empty hn

end ExtremalBenchmarks

end Papers.arxiv_2310_00589
