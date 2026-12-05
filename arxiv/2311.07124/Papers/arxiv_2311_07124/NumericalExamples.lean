module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, Changxi Li, "Design of
   zero-determinant strategies and its application to networked repeated games",
   arXiv:2311.07124, https://arxiv.org/abs/2311.07124v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_07124/README.md.
-/

public import Papers.arxiv_2311_07124.ZeroDeterminantDesign

import Mathlib.Tactic

/-!
# Numerical Three-Player Pinning and Extortion Zero-Determinant Strategy Examples

This module formalizes under standard Lean axioms the concrete three-player asymmetric repeated
game examples $\mathcal{G}_{[3; 2, 3, 2]}$ ($\kappa = 12$) from Subsection 3.2 (`main.tex`
lines 750–938) of Cheng and Li (`arXiv:2311.07124v1`):

1. **Three-player asymmetric game shape $\mathcal{G}_{[3; 2, 3, 2]}$, action slices, extraction
   vectors, and $12 \times 12$ PEE Laplacian structure**: the action-count profile
   `threePlayerActions = ![2, 3, 2]`, the $12$-state profile bijection `threePlayerProfileFinEquiv`,
   explicit $0$-based `Fin 12` evaluations of all seven action slices $\Phi_{i,j}$ and seven
   extraction vectors $\xi_{i,j}$, the three-factor product expansion of
   `peeLaplacian (peeMatrix L)`, and verification of the row-slice extraction identity on
   $\mathcal{G}_{[3; 2, 3, 2]}$.
2. **Pinning zero-determinant strategy design, sign-typo counterexample, and PEE availability**:
   the $12$-profile payoff structure `pinningExampleGame`, an errata counterexample
   `errata_ex4_1_pinning_sign` proving that the literal sign $+(0.3)\mathbf{1}_{12}^\top$ yields
   first entry $6/5 > 1$ (violating permissibility), verification of the repaired pinning design
   ($E c_1 = 4$, $E c_3 = 3$, $\mu_{2,1} = \mu_{2,2} = 1/10$) against the printed $12$-vectors,
   strict interiority in $(0, 1)$, and full primitive-PEE availability verification against both
   the concrete opponent strategies of the remark ($\mathrm{rank}(L - I_{12}) = 11$,
   $L^t \to u \mathbf{1}_{12}^\top$, $E c_1 = 4$, $E c_3 = 3$) and arbitrary interior opponents.
3. **Extortion zero-determinant strategy design, entry-typo counterexample, and availability**:
   both the literal ($V^c_2[6] = 4$) and repaired ($V^c_2[6] = -4$) extortion games, an errata
   counterexample `errata_ex4_1_extortion_entry` proving non-permissibility under $V^c_2[6] = 4$
   ($351/250 > 1$) or $\xi_{2,3}$ ($32/25 > 1$), exact rational verification of the printed
   $12$-vectors, strict interiority in $(0, 1)$, and unconditional availability enforcing
   $E c_2 - 1 = \frac{11}{10}(E c_1 - 1)$ and $E c_2 - 1 = \frac{6}{5}(E c_3 - 1)$ against any
   strictly interior opponent strategies.

## Main declarations

* `Papers.arxiv_2311_07124.threePlayerActions`,
  `Papers.arxiv_2311_07124.threePlayerProfileFinEquiv`,
  `Papers.arxiv_2311_07124.mkThreePlayerProfile`,
  `Papers.arxiv_2311_07124.threePlayer_actionSlices_eq`,
  `Papers.arxiv_2311_07124.threePlayer_strategyExtractVecs_eq`,
  `Papers.arxiv_2311_07124.threePlayer_peeLaplacian_apply`,
  `Papers.arxiv_2311_07124.threePlayer_lem3vc_verification`.
* `Papers.arxiv_2311_07124.pinningExampleGame`,
  `Papers.arxiv_2311_07124.errata_ex4_1_pinning_sign`,
  `Papers.arxiv_2311_07124.pinningLinear`,
  `Papers.arxiv_2311_07124.pinningPlayer1Strategy`,
  `Papers.arxiv_2311_07124.ex4_1_pinning_design_and_permissible`,
  `Papers.arxiv_2311_07124.pinningRemarkStrategies`,
  `Papers.arxiv_2311_07124.ex4_1_pinning_remark_available`,
  `Papers.arxiv_2311_07124.ex4_1_pinning_available_of_interior_opponents`.
* `Papers.arxiv_2311_07124.extortionLiteralGame`,
  `Papers.arxiv_2311_07124.extortionExampleGame`,
  `Papers.arxiv_2311_07124.extortionLinear`,
  `Papers.arxiv_2311_07124.errata_ex4_1_extortion_entry`,
  `Papers.arxiv_2311_07124.extortionPlayer1Strategy`,
  `Papers.arxiv_2311_07124.ex4_1_extortion_design_and_available`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.07124v1`), Subsection 3.2:
* Example `\label{e4.1}` preamble & Equation `\label{4.2}` (lines 753–777):
  `threePlayerActions`, `threePlayerProfileFinEquiv`, `threePlayer_actionSlices_eq`,
  `threePlayer_strategyExtractVecs_eq`, `threePlayer_linearIndependent_strategyExtractVec`.
* Remark `\label{r4.2}`(ii) & Equation `\label{4.6}` (lines 856–877):
  `threePlayer_peeMatrix_apply`, `threePlayer_peeLaplacian_apply`,
  `threePlayer_lem3vc_verification`.
* Example `\label{e4.1}`(i) & Equation `\label{4.4}` (lines 779–808):
  `pinningExampleGame`, `errata_ex4_1_pinning_sign`, `pinningLinear`, `pinningMuParam`,
  `pinningPlayer1Strategy`, `ex4_1_pinning_design_and_permissible`,
  `ex4_1_pinning_available_of_interior_opponents`.
* Remark `\label{r4.2}`(iii) (lines 878–936):
  `pinningRemarkStrategies`, `pinningRemark_peeMatrix_entries`,
  `ex4_1_pinning_remark_available`.
* Example `\label{e4.1}`(ii) & Equation `\label{4.5}` (lines 809–848):
  `extortionLiteralGame`, `extortionExampleGame`, `extortionLinear`, `extortionMuParam`,
  `errata_ex4_1_extortion_entry`, `extortionPlayer1Strategy`,
  `ex4_1_extortion_design_and_available`.

## Formalization Notes

* Example `\label{e4.1}`(i), lines 793 and 802 (`arXiv:2311.07124v1`, p. 11): writes $E c_2 = r_2
  = -3$ and $p_{2,2} = (0.1) V^c_3 + (0.3)\mathbf{1}_{12}^\top + \xi_{2,2}$, which gives entry $1$
  equal to $1.2 = 6/5 > 1$ (`errata_ex4_1_pinning_sign`); the printed permissible vector $p_{2,2}$
  in `\label{4.4}` corresponds to $E c_3 = 3$, i.e., $(0.1) V^c_3 - (0.3)\mathbf{1}_{12}^\top +
  \xi_{2,2}$ (`ex4_1_pinning_design_and_permissible`).
* Example `\label{e4.1}`(ii), lines 816 and 833 (`arXiv:2311.07124v1`, p. 12): writes $+4$ instead
  of $-4$ at the seventh coordinate of $V^c_2$ and writes $p_{2,3} - \xi_{2,3}$ instead of
  $p_{2,2} - \xi_{2,2}$ (`errata_ex4_1_extortion_entry`); with $V^c_2[7] = -4$ and $\xi_{2,2}$,
  both rows match `\label{4.5}` identically (`ex4_1_extortion_design_and_available`).
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2311_07124

/-! ### 1. Three-player game shape $\mathcal{G}_{[3; 2, 3, 2]}$, slices, extraction vectors, and
PEE Laplacian -/

/-- Action-count tuple $k = (2, 3, 2)$ for three-player asymmetric games
$G \in \mathcal{G}_{[3; 2, 3, 2]}$ with $\kappa = 2 \cdot 3 \cdot 2 = 12$ pure action profiles. -/
def threePlayerActions : Fin 3 → ℕ := ![2, 3, 2]
/-- Definitional expansion of `threePlayerActions`. -/
theorem threePlayerActions_def : threePlayerActions = ![2, 3, 2] := rfl
/-- Player $0$ has $2$ pure actions in `threePlayerActions`. -/
@[simp, grind =] theorem threePlayerActions_zero : threePlayerActions 0 = 2 := rfl
/-- Player $1$ has $3$ pure actions in `threePlayerActions`. -/
@[simp, grind =] theorem threePlayerActions_one : threePlayerActions 1 = 3 := rfl
/-- Player $2$ has $2$ pure actions in `threePlayerActions`. -/
@[simp, grind =] theorem threePlayerActions_two : threePlayerActions 2 = 2 := rfl
/-- Every player in `threePlayerActions` has a nonempty action space. -/
instance instNeZeroThreePlayerActions (m : Fin 3) : NeZero (threePlayerActions m) :=
  match m with
  | ⟨0, _⟩ => inferInstanceAs (NeZero 2)
  | ⟨1, _⟩ => inferInstanceAs (NeZero 3)
  | ⟨2, _⟩ => inferInstanceAs (NeZero 2)
/-- The number of designed rows $k_2 - 1 = 2$ for player $1$ in `threePlayerActions` is nonzero. -/
instance instNeZeroThreePlayerActionsSubOne : NeZero (threePlayerActions 1 - 1) := ⟨by decide⟩
/-- The number of designed rows $k_1 - 1 = 1$ for player $0$ in `threePlayerActions` is nonzero. -/
instance instNeZeroThreePlayerActionsZeroSubOne : NeZero (threePlayerActions 0 - 1) := ⟨by decide⟩
/-- The number of designed rows $k_3 - 1 = 1$ for player $2$ in `threePlayerActions` is nonzero. -/
instance instNeZeroThreePlayerActionsTwoSubOne : NeZero (threePlayerActions 2 - 1) := ⟨by decide⟩
/-- The joint profile count $\prod_m k_m = 12$ of `threePlayerActions` is nonzero. -/
instance instNeZeroProdThreePlayerActions : NeZero (∏ m, threePlayerActions m) := ⟨by decide⟩

/-- Canonical bijection identifying the encoded profile space
`Fin (∏ m : Fin 3, threePlayerActions m)` with `Fin 12` in alphabetic order. -/
def threePlayerProfileFinEquiv : Fin (∏ m : Fin 3, threePlayerActions m) ≃ Fin 12 :=
  finCongr (by decide : (∏ m : Fin 3, threePlayerActions m) = 12)
/-- Definitional expansion of `threePlayerProfileFinEquiv`. -/
theorem threePlayerProfileFinEquiv_def :
    threePlayerProfileFinEquiv =
      finCongr (by decide : (∏ m : Fin 3, threePlayerActions m) = 12) := rfl

/-- Explicit pure action profile constructor $(a_0, a_1, a_2)$ for `threePlayerActions`. -/
def mkThreePlayerProfile (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    (m : Fin 3) → Fin (threePlayerActions m)
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
/-- Definitional expansion of `mkThreePlayerProfile`. -/
theorem mkThreePlayerProfile_def (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    mkThreePlayerProfile a₀ a₁ a₂ = fun m ↦
      match m with | 0 => a₀ | 1 => a₁ | 2 => a₂ := rfl
/-- Player-$0$ coordinate of `mkThreePlayerProfile`. -/
@[simp, grind =] theorem mkThreePlayerProfile_zero (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    mkThreePlayerProfile a₀ a₁ a₂ 0 = a₀ := rfl
/-- Player-$1$ coordinate of `mkThreePlayerProfile`. -/
@[simp, grind =] theorem mkThreePlayerProfile_one (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    mkThreePlayerProfile a₀ a₁ a₂ 1 = a₁ := rfl
/-- Player-$2$ coordinate of `mkThreePlayerProfile`. -/
@[simp, grind =] theorem mkThreePlayerProfile_two (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    mkThreePlayerProfile a₀ a₁ a₂ 2 = a₂ := rfl

/-- Mixed-radix encoding formula mapping $(a_0, a_1, a_2)$ to $6 a_0 + 2 a_1 + a_2 \in
\mathrm{Fin}\,12$. -/
theorem threePlayerProfileFinEquiv_lexMultiIndexEquiv (a₀ : Fin (threePlayerActions 0))
    (a₁ : Fin (threePlayerActions 1)) (a₂ : Fin (threePlayerActions 2)) :
    threePlayerProfileFinEquiv
      (Matrix.lexMultiIndexEquiv threePlayerActions (mkThreePlayerProfile a₀ a₁ a₂)) =
      ⟨6 * a₀.val + 2 * a₁.val + a₂.val, by
        have h0 : a₀.val < 2 := a₀.isLt
        have h1 : a₁.val < 3 := a₁.isLt
        have h2 : a₂.val < 2 := a₂.isLt
        omega⟩ := by
  ext; rw [threePlayerProfileFinEquiv_def, finCongr_apply, Fin.val_cast,
    Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_three]
  have hs0 : Matrix.lexStride threePlayerActions 0 = 6 := by
    rw [Matrix.lexStride_zero, Fin.prod_univ_two]; rfl
  have hs1 : Matrix.lexStride threePlayerActions 1 = 2 := by
    change Matrix.lexStride threePlayerActions (0 : Fin 2).succ = 2
    rw [Matrix.lexStride_succ, Matrix.lexStride_zero, Fin.prod_univ_one]; rfl
  have hs2 : Matrix.lexStride threePlayerActions 2 = 1 :=
    Matrix.lexStride_last threePlayerActions
  rw [hs0, hs1, hs2, mkThreePlayerProfile_zero, mkThreePlayerProfile_one, mkThreePlayerProfile_two]
  ring

/-- Mixed-radix decoding of `u : Fin 12` into the pure action triple
$(\lfloor u / 6 \rfloor,\, \lfloor u / 2 \rfloor \bmod 3,\, u \bmod 2)$. -/
theorem lexMultiIndexEquiv_symm_threePlayerProfileFinEquiv_symm (u : Fin 12) :
    (Matrix.lexMultiIndexEquiv threePlayerActions).symm (threePlayerProfileFinEquiv.symm u) =
      mkThreePlayerProfile
        ⟨u.val / 6, by change u.val / 6 < 2; omega⟩
        ⟨(u.val / 2) % 3, by change (u.val / 2) % 3 < 3; omega⟩
        ⟨u.val % 2, by change u.val % 2 < 2; omega⟩ := by
  rw [Equiv.symm_apply_eq]; apply threePlayerProfileFinEquiv.injective
  rw [Equiv.apply_symm_apply, threePlayerProfileFinEquiv_lexMultiIndexEquiv]; ext; dsimp only; omega

private lemma map_actionSlice_threePlayer_eq (i : Fin 3) (j : Fin (threePlayerActions i))
    (S : Finset (Fin 12))
    (hS : ∀ u : Fin 12,
      ((mkThreePlayerProfile
        ⟨u.val / 6, by change u.val / 6 < 2; omega⟩
        ⟨(u.val / 2) % 3, by change (u.val / 2) % 3 < 3; omega⟩
        ⟨u.val % 2, by change u.val % 2 < 2; omega⟩ i).val = j.val) ↔ u ∈ S) :
    (actionSlice threePlayerActions i j).map threePlayerProfileFinEquiv.toEmbedding = S := by
  ext u; rw [Finset.mem_map_equiv, mem_actionSlice,
    lexMultiIndexEquiv_symm_threePlayerProfileFinEquiv_symm, Fin.ext_iff]; exact hS u

/-- Exact $0$-based `Fin 12` images of all seven action slices $\Phi_{i,j}$ for
$\mathcal{G}_{[3; 2, 3, 2]}$:
$\Phi_{1,1} = \{0,1,2,3,4,5\}$, $\Phi_{1,2} = \{6,7,8,9,10,11\}$,
$\Phi_{2,1} = \{0,1,6,7\}$, $\Phi_{2,2} = \{2,3,8,9\}$, $\Phi_{2,3} = \{4,5,10,11\}$,
$\Phi_{3,1} = \{0,2,4,6,8,10\}$, and $\Phi_{3,2} = \{1,3,5,7,9,11\}$. -/
theorem threePlayer_actionSlices_eq :
    (actionSlice threePlayerActions 0 0).map threePlayerProfileFinEquiv.toEmbedding =
      ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 0 1).map threePlayerProfileFinEquiv.toEmbedding =
      ({6, 7, 8, 9, 10, 11} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 1 0).map threePlayerProfileFinEquiv.toEmbedding =
      ({0, 1, 6, 7} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 1 1).map threePlayerProfileFinEquiv.toEmbedding =
      ({2, 3, 8, 9} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 1 2).map threePlayerProfileFinEquiv.toEmbedding =
      ({4, 5, 10, 11} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 2 0).map threePlayerProfileFinEquiv.toEmbedding =
      ({0, 2, 4, 6, 8, 10} : Finset (Fin 12)) ∧
    (actionSlice threePlayerActions 2 1).map threePlayerProfileFinEquiv.toEmbedding =
      ({1, 3, 5, 7, 9, 11} : Finset (Fin 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine map_actionSlice_threePlayer_eq _ _ _ fun u ↦ ?_ <;>
    fin_cases u <;> decide

private lemma strategyExtractVec_threePlayer_eq (i : Fin 3) (j : Fin (threePlayerActions i))
    (v : Fin 12 → ℝ)
    (hv : ∀ u : Fin 12,
      (if (mkThreePlayerProfile
          ⟨u.val / 6, by change u.val / 6 < 2; omega⟩
          ⟨(u.val / 2) % 3, by change (u.val / 2) % 3 < 3; omega⟩
          ⟨u.val % 2, by change u.val % 2 < 2; omega⟩ i).val = j.val
        then (1 : ℝ) else 0) = v u) :
    strategyExtractVec threePlayerActions i j ∘ threePlayerProfileFinEquiv.symm = v := by
  ext u; rw [Function.comp_apply, strategyExtractVec_apply,
    lexMultiIndexEquiv_symm_threePlayerProfileFinEquiv_symm]
  simp only [Fin.ext_iff]; exact hv u

/-- Exact $12$-dimensional indicator evaluations of all seven strategy extraction vectors
$\xi_{i,j}$ for $\mathcal{G}_{[3; 2, 3, 2]}$. -/
theorem threePlayer_strategyExtractVecs_eq :
    strategyExtractVec threePlayerActions 0 0 ∘ threePlayerProfileFinEquiv.symm =
      ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    strategyExtractVec threePlayerActions 0 1 ∘ threePlayerProfileFinEquiv.symm =
      ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] ∧
    strategyExtractVec threePlayerActions 1 0 ∘ threePlayerProfileFinEquiv.symm =
      ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    strategyExtractVec threePlayerActions 1 1 ∘ threePlayerProfileFinEquiv.symm =
      ![0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] ∧
    strategyExtractVec threePlayerActions 1 2 ∘ threePlayerProfileFinEquiv.symm =
      ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1] ∧
    strategyExtractVec threePlayerActions 2 0 ∘ threePlayerProfileFinEquiv.symm =
      ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] ∧
    strategyExtractVec threePlayerActions 2 1 ∘ threePlayerProfileFinEquiv.symm =
      ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine strategyExtractVec_threePlayer_eq _ _ _ fun u ↦ ?_ <;>
    fin_cases u <;> norm_num [mkThreePlayerProfile]

/-- For each player $i \in \mathrm{Fin}\,3$ in $\mathcal{G}_{[3; 2, 3, 2]}$, the strategy
extraction vectors $\{\xi_{i,j}\}_{j \in \mathrm{Fin}(k_i)}$ are linearly independent over
$\mathbb{R}$. -/
theorem threePlayer_linearIndependent_strategyExtractVec (i : Fin 3) :
    LinearIndependent ℝ (strategyExtractVec threePlayerActions i) :=
  linearIndependent_strategyExtractVec threePlayerActions i

/-- Three-factor transition product formula for `peeMatrix L` on $\mathcal{G}_{[3; 2, 3, 2]}$ at
encoded target profile `r = lex(a₀, a₁, a₂)` and source profile column `c`. -/
theorem threePlayer_peeMatrix_apply
    (L : (i : Fin 3) → Matrix (Fin (threePlayerActions i))
      (Fin (∏ m, threePlayerActions m)) ℝ)
    (a₀ : Fin (threePlayerActions 0)) (a₁ : Fin (threePlayerActions 1))
    (a₂ : Fin (threePlayerActions 2)) (c : Fin (∏ m, threePlayerActions m)) :
    peeMatrix L (Matrix.lexMultiIndexEquiv threePlayerActions (mkThreePlayerProfile a₀ a₁ a₂)) c =
      L 0 a₀ c * L 1 a₁ c * L 2 a₂ c := by
  rw [peeMatrix_lexMultiIndexEquiv, Fin.prod_univ_three, mkThreePlayerProfile_zero,
    mkThreePlayerProfile_one, mkThreePlayerProfile_two]

/-- Explicit $12 \times 12$ entry formula for the shifted transition matrix
$M = L - I_{12}$ (`peeLaplacian (peeMatrix L)`) on $\mathcal{G}_{[3; 2, 3, 2]}$: at row
`r = lex(a₀, a₁, a₂)` and column `c`, the entry equals
$p^c_{1,a_0} p^c_{2,a_1} p^c_{3,a_2} - \delta_{r,c}$. -/
theorem threePlayer_peeLaplacian_apply
    (L : (i : Fin 3) → Matrix (Fin (threePlayerActions i))
      (Fin (∏ m, threePlayerActions m)) ℝ)
    (a₀ : Fin (threePlayerActions 0)) (a₁ : Fin (threePlayerActions 1))
    (a₂ : Fin (threePlayerActions 2)) (c : Fin (∏ m, threePlayerActions m)) :
    let r := Matrix.lexMultiIndexEquiv threePlayerActions (mkThreePlayerProfile a₀ a₁ a₂)
    peeLaplacian (peeMatrix L) r c =
      L 0 a₀ c * L 1 a₁ c * L 2 a₂ c - if r = c then 1 else 0 := by
  intro r; rw [peeLaplacian_apply, threePlayer_peeMatrix_apply, Matrix.one_apply]

/-- Row-slice factor characterization and row-sum extraction verification on
$\mathcal{G}_{[3; 2, 3, 2]}$: every row $r \in \Phi_{i,j}$ of `peeMatrix L` carries $L_i(j, c)$ as
its mode-$i$ factor, and under column-random strategies summing the rows in $\Phi_{i,j}$ of
`peeMatrix L` (respectively `peeLaplacian (peeMatrix L)`) recovers $L_i(j, -)$ (respectively
$L_i(j, -) - \xi_{i,j}$). -/
theorem threePlayer_lem3vc_verification
    {L : (i : Fin 3) → Matrix (Fin (threePlayerActions i))
      (Fin (∏ m, threePlayerActions m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (i : Fin 3) (j : Fin (threePlayerActions i)) :
    (∀ r ∈ actionSlice threePlayerActions i j, ∀ c,
      peeMatrix L r c =
        L i j c * ∏ τ ∈ Finset.univ.erase i,
          L τ ((Matrix.lexMultiIndexEquiv threePlayerActions).symm r τ) c) ∧
    strategyExtractVec threePlayerActions i j ᵥ* peeMatrix L =
      (∑ a ∈ actionSlice threePlayerActions i j, fun c ↦ peeMatrix L a c) ∧
    strategyExtractVec threePlayerActions i j ᵥ* peeMatrix L = (fun c ↦ L i j c) ∧
    (fun c ↦ L i j c) - strategyExtractVec threePlayerActions i j =
      ∑ a ∈ actionSlice threePlayerActions i j, fun c ↦ peeLaplacian (peeMatrix L) a c := by
  refine ⟨fun r hr c ↦ ?_, (lem3vc_strategyExtractVec hL i j).1,
    (lem3vc_strategyExtractVec hL i j).2,
    pressDysonDiff_eq_sum_actionSlice_peeLaplacian hL i j⟩
  rw [mem_actionSlice] at hr
  rw [peeMatrix_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hr]

/-! ### 2. Evaluation helpers for three-player games and strategy completions -/

/-- Constructor building a three-player game in $\mathcal{G}_{[3; 2, 3, 2]}$ from its three
$12$-component payoff row vectors in `Fin 12` alphabetic profile order. -/
def mkThreePlayerGame (v₀ v₁ v₂ : Fin 12 → ℝ) : FiniteGame 3 threePlayerActions where
  payoff i s :=
    let u := threePlayerProfileFinEquiv (Matrix.lexMultiIndexEquiv threePlayerActions s)
    match i with | 0 => v₀ u | 1 => v₁ u | 2 => v₂ u
/-- Definitional expansion of `mkThreePlayerGame`. -/
theorem mkThreePlayerGame_def (v₀ v₁ v₂ : Fin 12 → ℝ) :
    mkThreePlayerGame v₀ v₁ v₂ =
      { payoff := fun i s ↦
          let u := threePlayerProfileFinEquiv (Matrix.lexMultiIndexEquiv threePlayerActions s)
          match i with | 0 => v₀ u | 1 => v₁ u | 2 => v₂ u } := rfl

private lemma mkThreePlayerGame_payoffRowVec_zero (v₀ v₁ v₂ : Fin 12 → ℝ) (u : Fin 12) :
    (mkThreePlayerGame v₀ v₁ v₂).payoffRowVec 0 (threePlayerProfileFinEquiv.symm u) = v₀ u := by
  rw [FiniteGame.payoffRowVec_apply, mkThreePlayerGame_def]; simp

private lemma mkThreePlayerGame_payoffRowVec_one (v₀ v₁ v₂ : Fin 12 → ℝ) (u : Fin 12) :
    (mkThreePlayerGame v₀ v₁ v₂).payoffRowVec 1 (threePlayerProfileFinEquiv.symm u) = v₁ u := by
  rw [FiniteGame.payoffRowVec_apply, mkThreePlayerGame_def]; simp

private lemma mkThreePlayerGame_payoffRowVec_two (v₀ v₁ v₂ : Fin 12 → ℝ) (u : Fin 12) :
    (mkThreePlayerGame v₀ v₁ v₂).payoffRowVec 2 (threePlayerProfileFinEquiv.symm u) = v₂ u := by
  rw [FiniteGame.payoffRowVec_apply, mkThreePlayerGame_def]; simp

private lemma zdSingleRow_mkThreePlayerGame_apply (v₀ v₁ v₂ : Fin 12 → ℝ)
    (i : Fin 3) (j : Fin (threePlayerActions i)) (α : Fin 3 → ℝ) (α₀ μ₀ : ℝ) (u : Fin 12) :
    zdSingleRow (mkThreePlayerGame v₀ v₁ v₂) i j (mkPayoffLinear α α₀) μ₀
      (threePlayerProfileFinEquiv.symm u) =
      μ₀ * (α 0 * v₀ u + α 1 * v₁ u + α 2 * v₂ u + α₀) +
        (strategyExtractVec threePlayerActions i j ∘ threePlayerProfileFinEquiv.symm) u := by
  rw [zdSingleRow_apply, mkPayoffLinear_snoc, Fin.sum_univ_three,
    mkThreePlayerGame_payoffRowVec_zero, mkThreePlayerGame_payoffRowVec_one,
    mkThreePlayerGame_payoffRowVec_two, mul_one, Function.comp_apply, strategyExtractVec_apply]

private lemma sum_threePlayer_one_sub_one (f : Fin (threePlayerActions 1 - 1) → ℝ) :
    ∑ j : Fin (threePlayerActions 1 - 1), f j = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma completeStrategy_one_row0
    (p : Fin (threePlayerActions 1 - 1) → Fin (∏ m, threePlayerActions m) → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix p 0 r = p 0 r :=
  completeStrategyMatrix_apply_lt p 0 r

private lemma completeStrategy_one_row1
    (p : Fin (threePlayerActions 1 - 1) → Fin (∏ m, threePlayerActions m) → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix p 1 r = p 1 r :=
  completeStrategyMatrix_apply_lt p 1 r

private lemma completeStrategy_one_row2
    (p : Fin (threePlayerActions 1 - 1) → Fin (∏ m, threePlayerActions m) → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix p 2 r = 1 - (p 0 r + p 1 r) :=
  (completeStrategyMatrix_apply_last p r).trans (by rw [sum_threePlayer_one_sub_one])

private lemma completeStrategy_zero_row0 (q : Fin 12 → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix (k_i := threePlayerActions 0)
      (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 0 r = q (threePlayerProfileFinEquiv r) :=
  completeStrategyMatrix_apply_lt (k_i := threePlayerActions 0)
    (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 0 r

private lemma completeStrategy_zero_row1 (q : Fin 12 → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix (k_i := threePlayerActions 0)
      (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 1 r = 1 - q (threePlayerProfileFinEquiv r) :=
  (completeStrategyMatrix_apply_last (k_i := threePlayerActions 0)
    (fun _ c ↦ q (threePlayerProfileFinEquiv c)) r).trans
    (congrArg (1 - ·) (Fin.sum_univ_one _))

private lemma completeStrategy_two_row0 (q : Fin 12 → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix (k_i := threePlayerActions 2)
      (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 0 r = q (threePlayerProfileFinEquiv r) :=
  completeStrategyMatrix_apply_lt (k_i := threePlayerActions 2)
    (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 0 r

private lemma completeStrategy_two_row1 (q : Fin 12 → ℝ)
    (r : Fin (∏ m, threePlayerActions m)) :
    completeStrategyMatrix (k_i := threePlayerActions 2)
      (fun _ c ↦ q (threePlayerProfileFinEquiv c)) 1 r = 1 - q (threePlayerProfileFinEquiv r) :=
  (completeStrategyMatrix_apply_last (k_i := threePlayerActions 2)
    (fun _ c ↦ q (threePlayerProfileFinEquiv c)) r).trans
    (congrArg (1 - ·) (Fin.sum_univ_one _))

private lemma permissible_and_mem_Ioo_of_three_rows
    {p : Fin (threePlayerActions 1 - 1) → Fin (∏ m, threePlayerActions m) → ℝ}
    {p₀ p₁ : Fin 12 → ℝ}
    (hp₀ : p 0 ∘ threePlayerProfileFinEquiv.symm = p₀)
    (hp₁ : p 1 ∘ threePlayerProfileFinEquiv.symm = p₁)
    (hbnd : ∀ u : Fin 12, 0 < p₀ u ∧ 0 < p₁ u ∧ p₀ u + p₁ u < 1) :
    IsPermissibleZDDesign p ∧
    IsColRandomMatrix (completeStrategyMatrix p) ∧
    ∀ a r, completeStrategyMatrix p a r ∈ Set.Ioo 0 1 := by
  have h0 : ∀ u, p 0 (threePlayerProfileFinEquiv.symm u) = p₀ u := congr_fun hp₀
  have h1 : ∀ u, p 1 (threePlayerProfileFinEquiv.symm u) = p₁ u := congr_fun hp₁
  have hperm : IsPermissibleZDDesign p := by
    rw [isPermissibleZDDesign_iff]; refine ⟨fun j r ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := threePlayerProfileFinEquiv.symm.surjective r
      have ⟨h0u, h1u, hsu⟩ := hbnd u
      rcases j with ⟨_ | _ | j, hj⟩
      · have hj0 : (⟨0, hj⟩ : Fin (threePlayerActions 1 - 1)) = 0 := rfl
        rw [hj0, h0 u]; exact ⟨h0u.le, by linarith⟩
      · have hj1 : (⟨1, hj⟩ : Fin (threePlayerActions 1 - 1)) = 1 := rfl
        rw [hj1, h1 u]; exact ⟨h1u.le, by linarith⟩
      · have : j + 2 < 2 := hj; omega
    · obtain ⟨u, rfl⟩ := threePlayerProfileFinEquiv.symm.surjective r
      have ⟨h0u, h1u, hsu⟩ := hbnd u
      rw [sum_threePlayer_one_sub_one, h0 u, h1 u]; exact ⟨by linarith, hsu.le⟩
  have hcol : IsColRandomMatrix (completeStrategyMatrix p) :=
    isColRandomMatrix_completeStrategyMatrix_iff.mpr hperm
  refine ⟨hperm, hcol, fun a r ↦ ?_⟩
  obtain ⟨u, rfl⟩ := threePlayerProfileFinEquiv.symm.surjective r
  have ⟨h0u, h1u, hsu⟩ := hbnd u
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · have ha0 : (⟨0, ha⟩ : Fin (threePlayerActions 1)) = 0 := rfl
    rw [ha0, completeStrategy_one_row0, h0 u]; exact ⟨h0u, by linarith⟩
  · have ha1 : (⟨1, ha⟩ : Fin (threePlayerActions 1)) = 1 := rfl
    rw [ha1, completeStrategy_one_row1, h1 u]; exact ⟨h1u, by linarith⟩
  · have ha2 : (⟨2, ha⟩ : Fin (threePlayerActions 1)) = 2 := rfl
    rw [ha2, completeStrategy_one_row2, h0 u, h1 u]; exact ⟨by linarith, by linarith⟩
  · have : a + 3 < 3 := ha; omega

private lemma colRandom_and_mem_Ioo_zero (q : Fin 12 → ℝ)
    (hq : ∀ u : Fin 12, 0 < q u ∧ q u < 1) :
    let M : Matrix (Fin (threePlayerActions 0)) (Fin (∏ m, threePlayerActions m)) ℝ :=
      completeStrategyMatrix (fun _ r ↦ q (threePlayerProfileFinEquiv r))
    IsColRandomMatrix M ∧ ∀ a r, M a r ∈ Set.Ioo 0 1 := by
  intro M
  have hperm : IsPermissibleZDDesign
      (fun _ : Fin (threePlayerActions 0 - 1) ↦ fun r ↦ q (threePlayerProfileFinEquiv r)) := by
    rw [isPermissibleZDDesign_iff]; refine ⟨fun _ r ↦ ?_, fun r ↦ ?_⟩
    · have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r); exact ⟨h0.le, h1.le⟩
    · have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r)
      have hs : (∑ _ : Fin (threePlayerActions 0 - 1), q (threePlayerProfileFinEquiv r)) =
          q (threePlayerProfileFinEquiv r) := Fin.sum_univ_one _
      rw [hs]; exact ⟨h0.le, h1.le⟩
  refine ⟨isColRandomMatrix_completeStrategyMatrix_iff.mpr hperm, fun a r ↦ ?_⟩
  have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r)
  rcases a with ⟨_ | _ | a, ha⟩
  · have ha0 : (⟨0, ha⟩ : Fin (threePlayerActions 0)) = 0 := rfl
    rw [ha0]; dsimp only [M]; rw [completeStrategy_zero_row0]; exact ⟨h0, h1⟩
  · have ha1 : (⟨1, ha⟩ : Fin (threePlayerActions 0)) = 1 := rfl
    rw [ha1]; dsimp only [M]; rw [completeStrategy_zero_row1]; exact ⟨by linarith, by linarith⟩
  · have : a + 2 < 2 := ha; omega

private lemma colRandom_and_mem_Ioo_two (q : Fin 12 → ℝ)
    (hq : ∀ u : Fin 12, 0 < q u ∧ q u < 1) :
    let M : Matrix (Fin (threePlayerActions 2)) (Fin (∏ m, threePlayerActions m)) ℝ :=
      completeStrategyMatrix (fun _ r ↦ q (threePlayerProfileFinEquiv r))
    IsColRandomMatrix M ∧ ∀ a r, M a r ∈ Set.Ioo 0 1 := by
  intro M
  have hperm : IsPermissibleZDDesign
      (fun _ : Fin (threePlayerActions 2 - 1) ↦ fun r ↦ q (threePlayerProfileFinEquiv r)) := by
    rw [isPermissibleZDDesign_iff]; refine ⟨fun _ r ↦ ?_, fun r ↦ ?_⟩
    · have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r); exact ⟨h0.le, h1.le⟩
    · have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r)
      have hs : (∑ _ : Fin (threePlayerActions 2 - 1), q (threePlayerProfileFinEquiv r)) =
          q (threePlayerProfileFinEquiv r) := Fin.sum_univ_one _
      rw [hs]; exact ⟨h0.le, h1.le⟩
  refine ⟨isColRandomMatrix_completeStrategyMatrix_iff.mpr hperm, fun a r ↦ ?_⟩
  have ⟨h0, h1⟩ := hq (threePlayerProfileFinEquiv r)
  rcases a with ⟨_ | _ | a, ha⟩
  · have ha0 : (⟨0, ha⟩ : Fin (threePlayerActions 2)) = 0 := rfl
    rw [ha0]; dsimp only [M]; rw [completeStrategy_two_row0]; exact ⟨h0, h1⟩
  · have ha1 : (⟨1, ha⟩ : Fin (threePlayerActions 2)) = 1 := rfl
    rw [ha1]; dsimp only [M]; rw [completeStrategy_two_row1]; exact ⟨by linarith, by linarith⟩
  · have : a + 2 < 2 := ha; omega

private lemma player1_zd_available_of_interior_opponents
    (G : FiniteGame 3 threePlayerActions)
    (ℓ : Fin (threePlayerActions 1 - 1) → (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (μParam : Fin (threePlayerActions 1 - 1) → ℝ) (hμ_ne : ∀ j, μParam j ≠ 0)
    (L₁ : Matrix (Fin (threePlayerActions 1)) (Fin (∏ m, threePlayerActions m)) ℝ)
    (hL₁_def : L₁ = completeStrategyMatrix (zdDesignRow G 1 ℓ μParam))
    (hL₁_col : IsColRandomMatrix L₁) (hL₁_Ioo : ∀ a r, L₁ a r ∈ Set.Ioo 0 1)
    (L₀ : Matrix (Fin (threePlayerActions 0)) (Fin (∏ m, threePlayerActions m)) ℝ)
    (L₂ : Matrix (Fin (threePlayerActions 2)) (Fin (∏ m, threePlayerActions m)) ℝ)
    (hL₀_col : IsColRandomMatrix L₀) (hL₂_col : IsColRandomMatrix L₂)
    (hL₀_Ioo : ∀ a r, L₀ a r ∈ Set.Ioo 0 1) (hL₂_Ioo : ∀ a r, L₂ a r ∈ Set.Ioo 0 1) :
    let L : (τ : Fin 3) → Matrix (Fin (threePlayerActions τ))
        (Fin (∏ m, threePlayerActions m)) ℝ :=
      fun τ ↦ match τ with | 0 => L₀ | 1 => L₁ | 2 => L₂
    (∀ τ, IsColRandomMatrix (L τ)) ∧ (peeMatrix L).IsPrimitive ∧
    (peeLaplacian (peeMatrix L)).rank = 11 ∧ IsZDAvailable G 1 ℓ L ∧
    ∃ u : Fin (∏ m, threePlayerActions m) → ℝ,
      ProbabilityTheory.IsProbDist u ∧ peeMatrix L *ᵥ u = u ∧
      Tendsto (fun t ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec u 1)) ∧
      ℓ 0 (Fin.snoc (expectedPayoff G u) 1) = 0 ∧
      ℓ 1 (Fin.snoc (expectedPayoff G u) 1) = 0 := by
  intro L
  have hcol : ∀ τ, IsColRandomMatrix (L τ) := fun τ ↦ by
    fin_cases τ; exacts [hL₀_col, hL₁_col, hL₂_col]
  have hpos : ∀ τ a r, 0 < L τ a r := fun τ a r ↦ by
    fin_cases τ; exacts [(hL₀_Ioo a r).1, (hL₁_Ioo a r).1, (hL₂_Ioo a r).1]
  have hprim : (peeMatrix L).IsPrimitive := isPrimitive_peeMatrix_of_pos hpos
  have hsto := peeMatrix_mem_colStochastic hcol
  have hrank : (peeLaplacian (peeMatrix L)).rank = 11 :=
    (rank_peeLaplacian_of_isPrimitive hsto hprim).trans
      (by decide : (∏ m, threePlayerActions m) - 1 = 11)
  have havail : IsZDAvailable G 1 ℓ L :=
    isZDAvailable_completeStrategyMatrix_of_isPrimitive G hcol hprim hL₁_def hμ_ne
  let u := primitiveStationaryVec (peeMatrix L) hsto hprim
  have hu_prob := isProbDist_primitiveStationaryVec (peeMatrix L) hsto hprim
  have hu_stat := mulVec_primitiveStationaryVec (peeMatrix L) hsto hprim
  have hrows : ∀ j : Fin (threePlayerActions 1 - 1),
      (fun r ↦ L 1 (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))) r) =
        zdDesignRow G 1 ℓ μParam j := fun j ↦ by
    ext r; change L₁ _ r = _; rw [hL₁_def, completeStrategyMatrix_apply_lt]
  exact ⟨hcol, hprim, hrank, havail, u, hu_prob, hu_stat,
    tendsto_pow_primitiveStationaryVec hsto hprim,
    zdDesignRow_enforces_payoff_relations G hcol hu_prob hu_stat hrows hμ_ne 0,
    zdDesignRow_enforces_payoff_relations G hcol hu_prob hu_stat hrows hμ_ne 1⟩

/-! ### 3. Pinning zero-determinant strategy, sign-typo counterexample, and PEE availability -/

/-- Player $1$'s $12$-profile payoff row vector $V^c_1$ in the three-player pinning example. -/
noncomputable def pinningPayoffVec0 : Fin 12 → ℝ :=
  ![-3, -1 / 2, 6, 9, 8, 7, -4, -9 / 2, 5, 13 / 2, 5, 7]
/-- Definitional expansion of `pinningPayoffVec0`. -/
theorem pinningPayoffVec0_def :
    pinningPayoffVec0 = ![-3, -1 / 2, 6, 9, 8, 7, -4, -9 / 2, 5, 13 / 2, 5, 7] := rfl

/-- Player $2$'s $12$-profile payoff row vector $V^c_2$ in the three-player pinning example. -/
noncomputable def pinningPayoffVec1 : Fin 12 → ℝ :=
  ![4, -1, -5, 15 / 2, 2, 7 / 2, 8, -4, 5, 8, 9, -2]
/-- Definitional expansion of `pinningPayoffVec1`. -/
theorem pinningPayoffVec1_def :
    pinningPayoffVec1 = ![4, -1, -5, 15 / 2, 2, 7 / 2, 8, -4, 5, 8, 9, -2] := rfl

/-- Player $3$'s $12$-profile payoff row vector $V^c_3$ in the three-player pinning example. -/
noncomputable def pinningPayoffVec2 : Fin 12 → ℝ :=
  ![9, 5, -6, -11 / 2, 11 / 2, 8, 17 / 2, 11 / 2, 0, -7 / 2, 9 / 2, 7]
/-- Definitional expansion of `pinningPayoffVec2`. -/
theorem pinningPayoffVec2_def :
    pinningPayoffVec2 = ![9, 5, -6, -11 / 2, 11 / 2, 8, 17 / 2, 11 / 2, 0, -7 / 2, 9 / 2, 7] :=
  rfl

/-- Concrete three-player asymmetric game $G \in \mathcal{G}_{[3; 2, 3, 2]}$ for the pinning
zero-determinant strategy example. -/
noncomputable def pinningExampleGame : FiniteGame 3 threePlayerActions :=
  mkThreePlayerGame pinningPayoffVec0 pinningPayoffVec1 pinningPayoffVec2
/-- Definitional expansion of `pinningExampleGame`. -/
theorem pinningExampleGame_def :
    pinningExampleGame =
      mkThreePlayerGame pinningPayoffVec0 pinningPayoffVec1 pinningPayoffVec2 := rfl

/-- The vectorized payoff rows `pinningExampleGame.payoffRowVec` match `pinningPayoffVec0`,
`pinningPayoffVec1`, and `pinningPayoffVec2` along `threePlayerProfileFinEquiv`. -/
theorem pinningExampleGame_payoffRowVecs :
    pinningExampleGame.payoffRowVec 0 ∘ threePlayerProfileFinEquiv.symm = pinningPayoffVec0 ∧
    pinningExampleGame.payoffRowVec 1 ∘ threePlayerProfileFinEquiv.symm = pinningPayoffVec1 ∧
    pinningExampleGame.payoffRowVec 2 ∘ threePlayerProfileFinEquiv.symm = pinningPayoffVec2 :=
  ⟨funext (mkThreePlayerGame_payoffRowVec_zero _ _ _),
    funext (mkThreePlayerGame_payoffRowVec_one _ _ _),
    funext (mkThreePlayerGame_payoffRowVec_two _ _ _)⟩

/-- Sign-typo counterexample for the pinning formula: if player $2$ sets row $p_{2,2}$ using the
literal positive constant term $+(3/10)\mathbf{1}_{12}^\top$ (`mkPayoffLinear ![0, 0, 1] 3` with
$\mu_{2,2} = 1/10$, corresponding to $E c_3 = -3$), the first coordinate equals $6/5 > 1$, so the
resulting two-row design violates `IsPermissibleZDDesign` and its completion is not column-random.
-/
theorem errata_ex4_1_pinning_sign :
    let literalLinear : Fin (threePlayerActions 1 - 1) → (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      ![mkPayoffLinear ![1, 0, 0] (-4), mkPayoffLinear ![0, 0, 1] 3]
    let μParam : Fin (threePlayerActions 1 - 1) → ℝ := ![1 / 10, 1 / 10]
    let p := zdDesignRow pinningExampleGame 1 literalLinear μParam
    p 1 (threePlayerProfileFinEquiv.symm 0) = 6 / 5 ∧
    1 < p 1 (threePlayerProfileFinEquiv.symm 0) ∧
    ¬ IsPermissibleZDDesign p ∧
    ¬ IsColRandomMatrix (completeStrategyMatrix p) := by
  intro literalLinear μParam p
  have hval : p 1 (threePlayerProfileFinEquiv.symm 0) = 6 / 5 := by
    change zdSingleRow pinningExampleGame 1 1 (mkPayoffLinear ![0, 0, 1] 3) (1 / 10)
      (threePlayerProfileFinEquiv.symm 0) = 6 / 5
    rw [pinningExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.2.1]
    norm_num [pinningPayoffVec0_def, pinningPayoffVec1_def, pinningPayoffVec2_def]
  have hgt : 1 < p 1 (threePlayerProfileFinEquiv.symm 0) := by linarith
  have hnot_perm : ¬ IsPermissibleZDDesign p := fun hp ↦ by
    have hle := (isPermissibleZDDesign_iff.mp hp).1 1 (threePlayerProfileFinEquiv.symm 0)
    linarith [hle.2]
  exact ⟨hval, hgt, hnot_perm,
    fun hcol ↦ hnot_perm (isColRandomMatrix_completeStrategyMatrix_iff.mp hcol)⟩

/-- Repaired affine-linear payoff functionals $\ell_{2,1}(E c, 1) = E c_1 - 4$ and
$\ell_{2,2}(E c, 1) = E c_3 - 3$ for player $2$'s pinning strategy in `pinningExampleGame`. -/
def pinningLinear : Fin (threePlayerActions 1 - 1) → (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ![mkPayoffLinear ![1, 0, 0] (-4), mkPayoffLinear ![0, 0, 1] (-3)]
/-- Definitional expansion of `pinningLinear`. -/
theorem pinningLinear_def :
    pinningLinear = ![mkPayoffLinear ![1, 0, 0] (-4), mkPayoffLinear ![0, 0, 1] (-3)] := rfl
/-- First component of `pinningLinear`, enforcing $E c_1 - 4 = 0$. -/
@[simp, grind =] theorem pinningLinear_zero :
    pinningLinear 0 = mkPayoffLinear ![1, 0, 0] (-4) := rfl
/-- Second component of `pinningLinear`, enforcing $E c_3 - 3 = 0$. -/
@[simp, grind =] theorem pinningLinear_one :
    pinningLinear 1 = mkPayoffLinear ![0, 0, 1] (-3) := rfl

/-- Scaling parameters $\mu_{2,1} = \mu_{2,2} = 1/10$ for player $2$'s pinning strategy. -/
noncomputable def pinningMuParam : Fin (threePlayerActions 1 - 1) → ℝ := ![1 / 10, 1 / 10]
/-- Definitional expansion of `pinningMuParam`. -/
theorem pinningMuParam_def : pinningMuParam = ![1 / 10, 1 / 10] := rfl

/-- Printed first designed row $p_{2,1}$ of player $2$'s pinning strategy in
`pinningExampleGame`. -/
noncomputable def pinningRow0Vec : Fin 12 → ℝ :=
  ![3 / 10, 11 / 20, 1 / 5, 1 / 2, 2 / 5, 3 / 10, 1 / 5, 3 / 20, 1 / 10, 1 / 4, 1 / 10, 3 / 10]
/-- Definitional expansion of `pinningRow0Vec`. -/
theorem pinningRow0Vec_def :
    pinningRow0Vec = ![3 / 10, 11 / 20, 1 / 5, 1 / 2, 2 / 5, 3 / 10,
      1 / 5, 3 / 20, 1 / 10, 1 / 4, 1 / 10, 3 / 10] := rfl

/-- Printed second designed row $p_{2,2}$ of player $2$'s pinning strategy in
`pinningExampleGame`. -/
noncomputable def pinningRow1Vec : Fin 12 → ℝ :=
  ![3 / 5, 1 / 5, 1 / 10, 3 / 20, 1 / 4, 1 / 2, 11 / 20, 1 / 4, 7 / 10, 7 / 20, 3 / 20, 2 / 5]
/-- Definitional expansion of `pinningRow1Vec`. -/
theorem pinningRow1Vec_def :
    pinningRow1Vec = ![3 / 5, 1 / 5, 1 / 10, 3 / 20, 1 / 4, 1 / 2,
      11 / 20, 1 / 4, 7 / 10, 7 / 20, 3 / 20, 2 / 5] := rfl

/-- Player $2$'s completed $3 \times 12$ memory-one pinning strategy matrix in
`pinningExampleGame`. -/
noncomputable def pinningPlayer1Strategy :
    Matrix (Fin (threePlayerActions 1)) (Fin (∏ m, threePlayerActions m)) ℝ :=
  completeStrategyMatrix (zdDesignRow pinningExampleGame 1 pinningLinear pinningMuParam)
/-- Definitional expansion of `pinningPlayer1Strategy`. -/
theorem pinningPlayer1Strategy_def :
    pinningPlayer1Strategy =
      completeStrategyMatrix (zdDesignRow pinningExampleGame 1 pinningLinear pinningMuParam) := rfl

/-- Verification of the repaired three-player pinning strategy design: `zdDesignRow` with
`pinningLinear` ($E c_1 = 4$, $E c_3 = 3$) and `pinningMuParam` ($\mu = 1/10$) reproduces the exact
printed vectors `pinningRow0Vec` and `pinningRow1Vec`, satisfies `IsPermissibleZDDesign`, yields a
column-random ZD strategy `pinningPlayer1Strategy`, and has all $3 \times 12$ transition
probabilities strictly in $(0, 1)$. -/
theorem ex4_1_pinning_design_and_permissible :
    let p := zdDesignRow pinningExampleGame 1 pinningLinear pinningMuParam
    p 0 ∘ threePlayerProfileFinEquiv.symm = pinningRow0Vec ∧
    p 1 ∘ threePlayerProfileFinEquiv.symm = pinningRow1Vec ∧
    IsPermissibleZDDesign p ∧
    IsColRandomMatrix pinningPlayer1Strategy ∧
    IsZDStrategy pinningExampleGame 1 pinningPlayer1Strategy ∧
    ∀ a r, pinningPlayer1Strategy a r ∈ Set.Ioo 0 1 := by
  intro p
  have hp0 : p 0 ∘ threePlayerProfileFinEquiv.symm = pinningRow0Vec := by
    ext u
    change zdSingleRow pinningExampleGame 1 0 (mkPayoffLinear ![1, 0, 0] (-4)) (1 / 10)
      (threePlayerProfileFinEquiv.symm u) = pinningRow0Vec u
    rw [pinningExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.1]
    fin_cases u <;>
      norm_num [pinningPayoffVec0_def, pinningPayoffVec1_def, pinningPayoffVec2_def,
        pinningRow0Vec_def]
  have hp1 : p 1 ∘ threePlayerProfileFinEquiv.symm = pinningRow1Vec := by
    ext u
    change zdSingleRow pinningExampleGame 1 1 (mkPayoffLinear ![0, 0, 1] (-3)) (1 / 10)
      (threePlayerProfileFinEquiv.symm u) = pinningRow1Vec u
    rw [pinningExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.2.1]
    fin_cases u <;>
      norm_num [pinningPayoffVec0_def, pinningPayoffVec1_def, pinningPayoffVec2_def,
        pinningRow1Vec_def]
  have ⟨hperm, hcol, hIoo⟩ := permissible_and_mem_Ioo_of_three_rows hp0 hp1 fun u ↦ by
    fin_cases u <;> norm_num [pinningRow0Vec_def, pinningRow1Vec_def]
  have hzd : IsZDStrategy pinningExampleGame 1 pinningPlayer1Strategy := by
    refine isZDStrategy_of_zdSingleRow (j := 0) (ℓ₀ := pinningLinear 0) (μ₀ := 1 / 10) ?_
      (by norm_num) ?_
    · ext r; rw [pinningPlayer1Strategy_def]; exact completeStrategy_one_row0 p r
    · intro h0
      have hv := congr_fun h0 (threePlayerProfileFinEquiv.symm 0)
      rw [evalPayoffLinear_apply, pinningLinear_zero, mkPayoffLinear_snoc,
        Fin.sum_univ_three, pinningExampleGame_def, mkThreePlayerGame_payoffRowVec_zero] at hv
      norm_num [pinningPayoffVec0_def] at hv
  rw [pinningPlayer1Strategy_def]
  exact ⟨hp0, hp1, hperm, hcol, hzd, hIoo⟩

/-- Against any column-random strictly interior opponent strategies $L_0, L_2$ in
`pinningExampleGame`, player $2$'s `pinningPlayer1Strategy` makes `peeMatrix L` primitive, ensures
`IsZDAvailable`, and pins the unique stationary expected payoffs of players $1$ and $3$ to
$E c_1 = 4$ and $E c_3 = 3$. -/
theorem ex4_1_pinning_available_of_interior_opponents
    (L₀ : Matrix (Fin (threePlayerActions 0)) (Fin (∏ m, threePlayerActions m)) ℝ)
    (L₂ : Matrix (Fin (threePlayerActions 2)) (Fin (∏ m, threePlayerActions m)) ℝ)
    (hL₀_col : IsColRandomMatrix L₀) (hL₂_col : IsColRandomMatrix L₂)
    (hL₀_Ioo : ∀ a r, L₀ a r ∈ Set.Ioo 0 1) (hL₂_Ioo : ∀ a r, L₂ a r ∈ Set.Ioo 0 1) :
    let L : (τ : Fin 3) → Matrix (Fin (threePlayerActions τ))
        (Fin (∏ m, threePlayerActions m)) ℝ :=
      fun τ ↦ match τ with | 0 => L₀ | 1 => pinningPlayer1Strategy | 2 => L₂
    (∀ τ, IsColRandomMatrix (L τ)) ∧
    (peeMatrix L).IsPrimitive ∧
    (peeLaplacian (peeMatrix L)).rank = 11 ∧
    IsZDAvailable pinningExampleGame 1 pinningLinear L ∧
    ∃ u : Fin (∏ m, threePlayerActions m) → ℝ,
      ProbabilityTheory.IsProbDist u ∧
      peeMatrix L *ᵥ u = u ∧
      Tendsto (fun t ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec u 1)) ∧
      expectedPayoff pinningExampleGame u 0 = 4 ∧
      expectedPayoff pinningExampleGame u 2 = 3 := by
  intro L
  have ⟨_, _, _, hL₁_col, _, hL₁_Ioo⟩ := ex4_1_pinning_design_and_permissible
  have hμ_ne : ∀ j : Fin (threePlayerActions 1 - 1), pinningMuParam j ≠ 0 := fun j ↦ by
    rcases j with ⟨_ | _ | j, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin (threePlayerActions 1 - 1)) = 0 := rfl
      rw [hj0]; change (1 / 10 : ℝ) ≠ 0; norm_num
    · have hj1 : (⟨1, hj⟩ : Fin (threePlayerActions 1 - 1)) = 1 := rfl
      rw [hj1]; change (1 / 10 : ℝ) ≠ 0; norm_num
    · have : j + 2 < 2 := hj; omega
  obtain ⟨hcol, hprim, hrank, havail, u, hu_prob, hu_stat, hpow, rel0, rel1⟩ :=
    player1_zd_available_of_interior_opponents pinningExampleGame pinningLinear pinningMuParam
      hμ_ne pinningPlayer1Strategy pinningPlayer1Strategy_def hL₁_col hL₁_Ioo
      L₀ L₂ hL₀_col hL₂_col hL₀_Ioo hL₂_Ioo
  rw [pinningLinear_zero, mkPayoffLinear_snoc, Fin.sum_univ_three] at rel0
  rw [pinningLinear_one, mkPayoffLinear_snoc, Fin.sum_univ_three] at rel1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at rel0 rel1
  exact ⟨hcol, hprim, hrank, havail, u, hu_prob, hu_stat, hpow, by linarith, by linarith⟩

/-- Player $1$'s first-action probability row $p_{1,1}$ in the concrete availability verification
profile. -/
noncomputable def pinningRemarkPlayer0Row : Fin 12 → ℝ :=
  ![1 / 5, 3 / 10, 4 / 5, 7 / 10, 1 / 2, 2 / 5, 7 / 10, 9 / 10, 1 / 5, 1 / 5, 1 / 10, 9 / 10]
/-- Definitional expansion of `pinningRemarkPlayer0Row`. -/
theorem pinningRemarkPlayer0Row_def :
    pinningRemarkPlayer0Row = ![1 / 5, 3 / 10, 4 / 5, 7 / 10, 1 / 2, 2 / 5,
      7 / 10, 9 / 10, 1 / 5, 1 / 5, 1 / 10, 9 / 10] := rfl

/-- Player $3$'s first-action probability row $p_{3,1}$ in the concrete availability verification
profile. -/
noncomputable def pinningRemarkPlayer2Row : Fin 12 → ℝ :=
  ![3 / 20, 1 / 5, 4 / 5, 17 / 20, 1 / 5, 7 / 20, 7 / 10, 9 / 10, 1 / 5, 3 / 20, 11 / 20, 7 / 20]
/-- Definitional expansion of `pinningRemarkPlayer2Row`. -/
theorem pinningRemarkPlayer2Row_def :
    pinningRemarkPlayer2Row = ![3 / 20, 1 / 5, 4 / 5, 17 / 20, 1 / 5, 7 / 20,
      7 / 10, 9 / 10, 1 / 5, 3 / 20, 11 / 20, 7 / 20] := rfl

/-- Complete three-player strategy profile $(L_1, L_2, L_3)$ combining player $1$'s strategy
`pinningRemarkPlayer0Row`, player $2$'s pinning ZD strategy `pinningPlayer1Strategy`, and player
$3$'s strategy `pinningRemarkPlayer2Row`. -/
noncomputable def pinningRemarkStrategies :
    (τ : Fin 3) → Matrix (Fin (threePlayerActions τ)) (Fin (∏ m, threePlayerActions m)) ℝ
  | 0 => completeStrategyMatrix (fun _ r ↦ pinningRemarkPlayer0Row (threePlayerProfileFinEquiv r))
  | 1 => pinningPlayer1Strategy
  | 2 => completeStrategyMatrix (fun _ r ↦ pinningRemarkPlayer2Row (threePlayerProfileFinEquiv r))
/-- Definitional expansion of `pinningRemarkStrategies`. -/
theorem pinningRemarkStrategies_def :
    pinningRemarkStrategies = fun τ ↦ match τ with
      | 0 => completeStrategyMatrix
          (fun _ r ↦ pinningRemarkPlayer0Row (threePlayerProfileFinEquiv r))
      | 1 => pinningPlayer1Strategy
      | 2 => completeStrategyMatrix
          (fun _ r ↦ pinningRemarkPlayer2Row (threePlayerProfileFinEquiv r)) := rfl

/-- Exact rational verification of representative entries of the $12 \times 12$ PEE transition
matrix $L$ for `pinningRemarkStrategies`: $L_{1,1} = 9/1000$, $L_{1,2} = 33/1000$,
$L_{1,3} = 16/125$, $L_{1,4} = 119/400$, and $L_{12,12} = 39/2000$. -/
theorem pinningRemark_peeMatrix_entries :
    let L12 := (peeMatrix pinningRemarkStrategies).reindex
      threePlayerProfileFinEquiv threePlayerProfileFinEquiv
    L12 0 0 = 9 / 1000 ∧
    L12 0 1 = 33 / 1000 ∧
    L12 0 2 = 16 / 125 ∧
    L12 0 3 = 119 / 400 ∧
    L12 11 11 = 39 / 2000 := by
  intro L12
  have ⟨hp0_eq, hp1_eq, _, _, _, _⟩ := ex4_1_pinning_design_and_permissible
  have hp0_at : ∀ u : Fin 12,
      zdDesignRow pinningExampleGame 1 pinningLinear pinningMuParam 0
        (threePlayerProfileFinEquiv.symm u) = pinningRow0Vec u := congr_fun hp0_eq
  have hp1_at : ∀ u : Fin 12,
      zdDesignRow pinningExampleGame 1 pinningLinear pinningMuParam 1
        (threePlayerProfileFinEquiv.symm u) = pinningRow1Vec u := congr_fun hp1_eq
  have h1_0 : ∀ u : Fin 12,
      pinningPlayer1Strategy 0 (threePlayerProfileFinEquiv.symm u) = pinningRow0Vec u := fun u ↦ by
    rw [pinningPlayer1Strategy_def, completeStrategy_one_row0, hp0_at u]
  have h1_2 : pinningPlayer1Strategy 2 (threePlayerProfileFinEquiv.symm 11) = 3 / 10 := by
    rw [pinningPlayer1Strategy_def, completeStrategy_one_row2, hp0_at 11, hp1_at 11]
    norm_num [pinningRow0Vec_def, pinningRow1Vec_def]
  have h0_enc : threePlayerProfileFinEquiv.symm 0 =
      Matrix.lexMultiIndexEquiv threePlayerActions (mkThreePlayerProfile 0 0 0) := by
    apply threePlayerProfileFinEquiv.injective
    rw [Equiv.apply_symm_apply, threePlayerProfileFinEquiv_lexMultiIndexEquiv]; rfl
  have h11_enc : threePlayerProfileFinEquiv.symm 11 =
      Matrix.lexMultiIndexEquiv threePlayerActions (mkThreePlayerProfile 1 2 1) := by
    apply threePlayerProfileFinEquiv.injective
    rw [Equiv.apply_symm_apply, threePlayerProfileFinEquiv_lexMultiIndexEquiv]; rfl
  have hrow0 : ∀ u : Fin 12, L12 0 u =
      pinningRemarkPlayer0Row u * pinningRow0Vec u * pinningRemarkPlayer2Row u := fun u ↦ by
    change peeMatrix pinningRemarkStrategies (threePlayerProfileFinEquiv.symm 0)
      (threePlayerProfileFinEquiv.symm u) = _
    rw [h0_enc, threePlayer_peeMatrix_apply]
    dsimp only [pinningRemarkStrategies]
    rw [completeStrategy_zero_row0, completeStrategy_two_row0, h1_0 u, Equiv.apply_symm_apply]
  have hrow11 : L12 11 11 = 39 / 2000 := by
    change peeMatrix pinningRemarkStrategies (threePlayerProfileFinEquiv.symm 11)
      (threePlayerProfileFinEquiv.symm 11) = 39 / 2000
    rw [h11_enc, threePlayer_peeMatrix_apply, ← h11_enc]
    dsimp only [pinningRemarkStrategies]
    rw [completeStrategy_zero_row1, completeStrategy_two_row1, h1_2, Equiv.apply_symm_apply]
    norm_num [pinningRemarkPlayer0Row_def, pinningRemarkPlayer2Row_def]
  refine ⟨?_, ?_, ?_, ?_, hrow11⟩ <;>
    rw [hrow0] <;>
    norm_num [pinningRemarkPlayer0Row_def, pinningRow0Vec_def, pinningRemarkPlayer2Row_def]

/-- Full availability verification for the concrete three-player profile `pinningRemarkStrategies`:
all three strategy matrices are column-random and strictly in $(0, 1)$, `peeMatrix` is primitive,
$\mathrm{rank}(L - I_{12}) = 11$, $L^t \to u \mathbf{1}_{12}^\top$ for the unique strictly positive
stationary distribution $u$, `IsZDAvailable` holds, and the stationary expected payoffs are pinned
to $E c_1 = 4$ and $E c_3 = 3$. -/
theorem ex4_1_pinning_remark_available :
    let L := pinningRemarkStrategies
    let hcol_pf : ∀ τ, IsColRandomMatrix (L τ) := fun τ ↦ by
      fin_cases τ
      · exact (colRandom_and_mem_Ioo_zero pinningRemarkPlayer0Row
          (fun u ↦ by fin_cases u <;> norm_num [pinningRemarkPlayer0Row_def])).1
      · exact ex4_1_pinning_design_and_permissible.2.2.2.1
      · exact (colRandom_and_mem_Ioo_two pinningRemarkPlayer2Row
          (fun u ↦ by fin_cases u <;> norm_num [pinningRemarkPlayer2Row_def])).1
    let hIoo_pf : ∀ τ a r, L τ a r ∈ Set.Ioo 0 1 := fun τ a r ↦ by
      fin_cases τ
      · exact (colRandom_and_mem_Ioo_zero pinningRemarkPlayer0Row
          (fun u ↦ by fin_cases u <;> norm_num [pinningRemarkPlayer0Row_def])).2 a r
      · exact ex4_1_pinning_design_and_permissible.2.2.2.2.2 a r
      · exact (colRandom_and_mem_Ioo_two pinningRemarkPlayer2Row
          (fun u ↦ by fin_cases u <;> norm_num [pinningRemarkPlayer2Row_def])).2 a r
    let hprim_pf : (peeMatrix L).IsPrimitive :=
      isPrimitive_peeMatrix_of_pos fun τ a r ↦ (hIoo_pf τ a r).1
    let u := primitiveStationaryVec (peeMatrix L) (peeMatrix_mem_colStochastic hcol_pf) hprim_pf
    (∀ τ, IsColRandomMatrix (L τ)) ∧
    (∀ τ a r, L τ a r ∈ Set.Ioo 0 1) ∧
    (peeMatrix L).IsPrimitive ∧
    (peeLaplacian (peeMatrix L)).rank = 11 ∧
    ProbabilityTheory.IsProbDist u ∧
    (∀ r, 0 < u r) ∧
    peeMatrix L *ᵥ u = u ∧
    Tendsto (fun t ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec u 1)) ∧
    IsZDAvailable pinningExampleGame 1 pinningLinear L ∧
    expectedPayoff pinningExampleGame u 0 = 4 ∧
    expectedPayoff pinningExampleGame u 2 = 3 := by
  intro L hcol_pf hIoo_pf hprim_pf u
  have hgen := ex4_1_pinning_available_of_interior_opponents (L 0) (L 2)
    (hcol_pf 0) (hcol_pf 2) (hIoo_pf 0) (hIoo_pf 2)
  have hL_eq : (fun τ : Fin 3 ↦ match τ with
      | 0 => L 0 | 1 => pinningPlayer1Strategy | 2 => L 2) = L := by
    ext τ a r; fin_cases τ <;> rfl
  rw [hL_eq] at hgen
  obtain ⟨_, _, hrank, havail, u', hu'_prob, hu'_stat, _, hEc0, hEc2⟩ := hgen
  have hsto := peeMatrix_mem_colStochastic hcol_pf
  have hu_eq : u' = u := eq_primitiveStationaryVec_of_isProbDist hsto hprim_pf hu'_prob hu'_stat
  rw [hu_eq] at hEc0 hEc2
  exact ⟨hcol_pf, hIoo_pf, hprim_pf, hrank,
    isProbDist_primitiveStationaryVec (peeMatrix L) hsto hprim_pf,
    primitiveStationaryVec_pos (peeMatrix L) hsto hprim_pf,
    mulVec_primitiveStationaryVec (peeMatrix L) hsto hprim_pf,
    tendsto_pow_primitiveStationaryVec hsto hprim_pf,
    havail, hEc0, hEc2⟩

/-! ### 4. Extortion zero-determinant strategy, entry-typo counterexample, and availability -/

/-- Player $1$'s $12$-profile payoff row vector $V^c_1$ in the three-player extortion example. -/
noncomputable def extortionPayoffVec0 : Fin 12 → ℝ :=
  ![16, 11, -4, -8, -2, -103 / 10, 57 / 5, 37 / 2, 6 / 5, -3, -5 / 2, 3 / 2]
/-- Definitional expansion of `extortionPayoffVec0`. -/
theorem extortionPayoffVec0_def :
    extortionPayoffVec0 =
      ![16, 11, -4, -8, -2, -103 / 10, 57 / 5, 37 / 2, 6 / 5, -3, -5 / 2, 3 / 2] := rfl

/-- Literal $12$-profile payoff row vector $V^c_2$ with seventh coordinate $+4$ (0-based index $6$)
in the extortion example. -/
def extortionLiteralPayoffVec1 : Fin 12 → ℝ :=
  ![3, 2, -1, 0, 5, -6, 4, 3, 3, 1, -1, 7]
/-- Definitional expansion of `extortionLiteralPayoffVec1`. -/
theorem extortionLiteralPayoffVec1_def :
    extortionLiteralPayoffVec1 = ![3, 2, -1, 0, 5, -6, 4, 3, 3, 1, -1, 7] := rfl

/-- Repaired $12$-profile payoff row vector $V^c_2$ with seventh coordinate $-4$ (0-based index $6$)
matching the printed extortion strategy vectors. -/
def extortionPayoffVec1 : Fin 12 → ℝ :=
  ![3, 2, -1, 0, 5, -6, -4, 3, 3, 1, -1, 7]
/-- Definitional expansion of `extortionPayoffVec1`. -/
theorem extortionPayoffVec1_def :
    extortionPayoffVec1 = ![3, 2, -1, 0, 5, -6, -4, 3, 3, 1, -1, 7] := rfl

/-- Player $3$'s $12$-profile payoff row vector $V^c_3$ in the three-player extortion example. -/
noncomputable def extortionPayoffVec2 : Fin 12 → ℝ :=
  ![-29 / 10, 0, 34 / 5, 71 / 10, 2, -47 / 5, -41 / 5, 2 / 5, 23 / 5, 61 / 10, -2, 23 / 10]
/-- Definitional expansion of `extortionPayoffVec2`. -/
theorem extortionPayoffVec2_def :
    extortionPayoffVec2 = ![-29 / 10, 0, 34 / 5, 71 / 10, 2, -47 / 5,
      -41 / 5, 2 / 5, 23 / 5, 61 / 10, -2, 23 / 10] := rfl

/-- Three-player game with the literal seventh coordinate $V^c_2[6] = 4$, used to witness the sign
discrepancy in `errata_ex4_1_extortion_entry`. -/
noncomputable def extortionLiteralGame : FiniteGame 3 threePlayerActions :=
  mkThreePlayerGame extortionPayoffVec0 extortionLiteralPayoffVec1 extortionPayoffVec2
/-- Definitional expansion of `extortionLiteralGame`. -/
theorem extortionLiteralGame_def :
    extortionLiteralGame =
      mkThreePlayerGame extortionPayoffVec0 extortionLiteralPayoffVec1 extortionPayoffVec2 := rfl

/-- Repaired three-player game $G \in \mathcal{G}_{[3; 2, 3, 2]}$ ($V^c_2[6] = -4$) for the
extortion zero-determinant strategy example. -/
noncomputable def extortionExampleGame : FiniteGame 3 threePlayerActions :=
  mkThreePlayerGame extortionPayoffVec0 extortionPayoffVec1 extortionPayoffVec2
/-- Definitional expansion of `extortionExampleGame`. -/
theorem extortionExampleGame_def :
    extortionExampleGame =
      mkThreePlayerGame extortionPayoffVec0 extortionPayoffVec1 extortionPayoffVec2 := rfl

/-- The vectorized payoff rows `extortionExampleGame.payoffRowVec` match `extortionPayoffVec0`,
`extortionPayoffVec1`, and `extortionPayoffVec2` along `threePlayerProfileFinEquiv`. -/
theorem extortionExampleGame_payoffRowVecs :
    extortionExampleGame.payoffRowVec 0 ∘ threePlayerProfileFinEquiv.symm = extortionPayoffVec0 ∧
    extortionExampleGame.payoffRowVec 1 ∘ threePlayerProfileFinEquiv.symm = extortionPayoffVec1 ∧
    extortionExampleGame.payoffRowVec 2 ∘ threePlayerProfileFinEquiv.symm = extortionPayoffVec2 :=
  ⟨funext (mkThreePlayerGame_payoffRowVec_zero _ _ _),
    funext (mkThreePlayerGame_payoffRowVec_one _ _ _),
    funext (mkThreePlayerGame_payoffRowVec_two _ _ _)⟩

/-- Affine-linear payoff functionals $\ell_{2,1}(E c, 1) = (E c_2 - 1) - \frac{11}{10}(E c_1 - 1)$
and $\ell_{2,2}(E c, 1) = (E c_2 - 1) - \frac{6}{5}(E c_3 - 1)$ for player $2$'s extortion strategy
with baseline $r = 1$ and extortion factors $k_1 = 11/10$, $k_2 = 6/5$. -/
noncomputable def extortionLinear : Fin (threePlayerActions 1 - 1) → (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  ![mkPayoffLinear ![-11 / 10, 1, 0] (1 / 10), mkPayoffLinear ![0, 1, -6 / 5] (1 / 5)]
/-- Definitional expansion of `extortionLinear`. -/
theorem extortionLinear_def :
    extortionLinear =
      ![mkPayoffLinear ![-11 / 10, 1, 0] (1 / 10), mkPayoffLinear ![0, 1, -6 / 5] (1 / 5)] := rfl
/-- First component of `extortionLinear`, enforcing $(E c_2 - 1) - \frac{11}{10}(E c_1 - 1) = 0$.
-/
@[simp, grind =] theorem extortionLinear_zero :
    extortionLinear 0 = mkPayoffLinear ![-11 / 10, 1, 0] (1 / 10) := rfl
/-- Second component of `extortionLinear`, enforcing $(E c_2 - 1) - \frac{6}{5}(E c_3 - 1) = 0$. -/
@[simp, grind =] theorem extortionLinear_one :
    extortionLinear 1 = mkPayoffLinear ![0, 1, -6 / 5] (1 / 5) := rfl

/-- Evaluating `extortionLinear` on `(Ec, 1)` recovers the two centered extortion expressions
$(E c_2 - 1) - \frac{11}{10}(E c_1 - 1)$ and $(E c_2 - 1) - \frac{6}{5}(E c_3 - 1)$. -/
theorem extortionLinear_snoc (Ec : Fin 3 → ℝ) :
    extortionLinear 0 (Fin.snoc Ec 1) = (Ec 1 - 1) - (11 / 10) * (Ec 0 - 1) ∧
    extortionLinear 1 (Fin.snoc Ec 1) = (Ec 1 - 1) - (6 / 5) * (Ec 2 - 1) := by
  constructor
  · rw [extortionLinear_zero, mkPayoffLinear_snoc, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  · rw [extortionLinear_one, mkPayoffLinear_snoc, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring

/-- Scaling parameters $\mu_1 = 1/20$ and $\mu_2 = 1/10$ for player $2$'s extortion strategy. -/
noncomputable def extortionMuParam : Fin (threePlayerActions 1 - 1) → ℝ := ![1 / 20, 1 / 10]
/-- Definitional expansion of `extortionMuParam`. -/
theorem extortionMuParam_def : extortionMuParam = ![1 / 20, 1 / 10] := rfl

/-- Entry- and index-typo counterexample for the extortion strategy: with the literal seventh entry
$V^c_2[6] = 4$ (`extortionLiteralGame`), row $p_{2,2}$ at index $6$ equals $351/250 > 1$ (so
`IsPermissibleZDDesign` fails), and if $\xi_{2,3}$ (`j = 2`) is used instead of $\xi_{2,2}$ for the
second extortion relation, coordinate $4$ equals $32/25 > 1$ in both games. -/
theorem errata_ex4_1_extortion_entry :
    let pLit := zdDesignRow extortionLiteralGame 1 extortionLinear extortionMuParam
    let rowXi23 := zdSingleRow extortionExampleGame 1 2 (extortionLinear 1) (extortionMuParam 1)
    pLit 1 (threePlayerProfileFinEquiv.symm 6) = 351 / 250 ∧
    1 < pLit 1 (threePlayerProfileFinEquiv.symm 6) ∧
    ¬ IsPermissibleZDDesign pLit ∧
    rowXi23 (threePlayerProfileFinEquiv.symm 4) = 32 / 25 ∧
    1 < rowXi23 (threePlayerProfileFinEquiv.symm 4) := by
  intro pLit rowXi23
  have hval6 : pLit 1 (threePlayerProfileFinEquiv.symm 6) = 351 / 250 := by
    change zdSingleRow extortionLiteralGame 1 1 (mkPayoffLinear ![0, 1, -6 / 5] (1 / 5)) (1 / 10)
      (threePlayerProfileFinEquiv.symm 6) = 351 / 250
    rw [extortionLiteralGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.2.1]
    norm_num [extortionPayoffVec0_def, extortionLiteralPayoffVec1_def, extortionPayoffVec2_def]
  have hgt6 : 1 < pLit 1 (threePlayerProfileFinEquiv.symm 6) := by linarith
  have hnot_perm : ¬ IsPermissibleZDDesign pLit := fun hp ↦ by
    have hle := (isPermissibleZDDesign_iff.mp hp).1 1 (threePlayerProfileFinEquiv.symm 6)
    linarith [hle.2]
  have hval4 : rowXi23 (threePlayerProfileFinEquiv.symm 4) = 32 / 25 := by
    change zdSingleRow extortionExampleGame 1 2 (mkPayoffLinear ![0, 1, -6 / 5] (1 / 5)) (1 / 10)
      (threePlayerProfileFinEquiv.symm 4) = 32 / 25
    rw [extortionExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.2.2.1]
    norm_num [extortionPayoffVec0_def, extortionPayoffVec1_def, extortionPayoffVec2_def]
  exact ⟨hval6, hgt6, hnot_perm, hval4, by linarith⟩

/-- Printed first designed row $p_{2,1}$ of player $2$'s extortion strategy in
`extortionExampleGame`. -/
noncomputable def extortionRow0Vec : Fin 12 → ℝ :=
  ![11 / 40, 1 / 2, 7 / 40, 89 / 200, 73 / 200, 543 / 2000,
    89 / 500, 11 / 80, 89 / 1000, 11 / 50, 37 / 400, 109 / 400]
/-- Definitional expansion of `extortionRow0Vec`. -/
theorem extortionRow0Vec_def :
    extortionRow0Vec = ![11 / 40, 1 / 2, 7 / 40, 89 / 200, 73 / 200, 543 / 2000,
      89 / 500, 11 / 80, 89 / 1000, 11 / 50, 37 / 400, 109 / 400] := rfl

/-- Printed second designed row $p_{2,2}$ of player $2$'s extortion strategy in
`extortionExampleGame`. -/
noncomputable def extortionRow1Vec : Fin 12 → ℝ :=
  ![167 / 250, 11 / 50, 13 / 125, 21 / 125, 7 / 25, 137 / 250,
    151 / 250, 34 / 125, 192 / 250, 97 / 250, 4 / 25, 111 / 250]
/-- Definitional expansion of `extortionRow1Vec`. -/
theorem extortionRow1Vec_def :
    extortionRow1Vec = ![167 / 250, 11 / 50, 13 / 125, 21 / 125, 7 / 25, 137 / 250,
      151 / 250, 34 / 125, 192 / 250, 97 / 250, 4 / 25, 111 / 250] := rfl

/-- Player $2$'s completed $3 \times 12$ memory-one extortion strategy matrix in
`extortionExampleGame`. -/
noncomputable def extortionPlayer1Strategy :
    Matrix (Fin (threePlayerActions 1)) (Fin (∏ m, threePlayerActions m)) ℝ :=
  completeStrategyMatrix (zdDesignRow extortionExampleGame 1 extortionLinear extortionMuParam)
/-- Definitional expansion of `extortionPlayer1Strategy`. -/
theorem extortionPlayer1Strategy_def :
    extortionPlayer1Strategy =
      completeStrategyMatrix
        (zdDesignRow extortionExampleGame 1 extortionLinear extortionMuParam) := rfl

/-- Verification of the repaired three-player extortion strategy design and unconditional interior
availability: `zdDesignRow` on `extortionExampleGame` reproduces the exact printed $12$-vectors
`extortionRow0Vec` and `extortionRow1Vec`, satisfies `IsPermissibleZDDesign`, completes to a
strictly interior column-random ZD strategy `extortionPlayer1Strategy`, and against any
column-random strictly interior opponent strategies $L_0, L_2$ makes `peeMatrix L` primitive and
enforces $E c_2 - 1 = \frac{11}{10}(E c_1 - 1)$ and $E c_2 - 1 = \frac{6}{5}(E c_3 - 1)$ on the
unique stationary distribution. -/
theorem ex4_1_extortion_design_and_available :
    let p := zdDesignRow extortionExampleGame 1 extortionLinear extortionMuParam
    p 0 ∘ threePlayerProfileFinEquiv.symm = extortionRow0Vec ∧
    p 1 ∘ threePlayerProfileFinEquiv.symm = extortionRow1Vec ∧
    IsPermissibleZDDesign p ∧
    IsColRandomMatrix extortionPlayer1Strategy ∧
    IsZDStrategy extortionExampleGame 1 extortionPlayer1Strategy ∧
    (∀ a r, extortionPlayer1Strategy a r ∈ Set.Ioo 0 1) ∧
    ∀ (L₀ : Matrix (Fin (threePlayerActions 0)) (Fin (∏ m, threePlayerActions m)) ℝ)
      (L₂ : Matrix (Fin (threePlayerActions 2)) (Fin (∏ m, threePlayerActions m)) ℝ),
      IsColRandomMatrix L₀ → IsColRandomMatrix L₂ →
      (∀ a r, L₀ a r ∈ Set.Ioo 0 1) → (∀ a r, L₂ a r ∈ Set.Ioo 0 1) →
      let L : (τ : Fin 3) → Matrix (Fin (threePlayerActions τ))
          (Fin (∏ m, threePlayerActions m)) ℝ :=
        fun τ ↦ match τ with | 0 => L₀ | 1 => extortionPlayer1Strategy | 2 => L₂
      (∀ τ, IsColRandomMatrix (L τ)) ∧
      (peeMatrix L).IsPrimitive ∧
      (peeLaplacian (peeMatrix L)).rank = 11 ∧
      IsZDAvailable extortionExampleGame 1 extortionLinear L ∧
      ∃ u : Fin (∏ m, threePlayerActions m) → ℝ,
        ProbabilityTheory.IsProbDist u ∧
        peeMatrix L *ᵥ u = u ∧
        Tendsto (fun t ↦ peeMatrix L ^ t) atTop (𝓝 (Matrix.vecMulVec u 1)) ∧
        expectedPayoff extortionExampleGame u 1 - 1 =
          (11 / 10) * (expectedPayoff extortionExampleGame u 0 - 1) ∧
        expectedPayoff extortionExampleGame u 1 - 1 =
          (6 / 5) * (expectedPayoff extortionExampleGame u 2 - 1) := by
  intro p
  have hp0 : p 0 ∘ threePlayerProfileFinEquiv.symm = extortionRow0Vec := by
    ext u
    change zdSingleRow extortionExampleGame 1 0 (mkPayoffLinear ![-11 / 10, 1, 0] (1 / 10)) (1 / 20)
      (threePlayerProfileFinEquiv.symm u) = extortionRow0Vec u
    rw [extortionExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.1]
    fin_cases u <;>
      norm_num [extortionPayoffVec0_def, extortionPayoffVec1_def, extortionPayoffVec2_def,
        extortionRow0Vec_def]
  have hp1 : p 1 ∘ threePlayerProfileFinEquiv.symm = extortionRow1Vec := by
    ext u
    change zdSingleRow extortionExampleGame 1 1 (mkPayoffLinear ![0, 1, -6 / 5] (1 / 5)) (1 / 10)
      (threePlayerProfileFinEquiv.symm u) = extortionRow1Vec u
    rw [extortionExampleGame_def, zdSingleRow_mkThreePlayerGame_apply,
      threePlayer_strategyExtractVecs_eq.2.2.2.1]
    fin_cases u <;>
      norm_num [extortionPayoffVec0_def, extortionPayoffVec1_def, extortionPayoffVec2_def,
        extortionRow1Vec_def]
  have ⟨hperm, hcol₁, hIoo₁⟩ := permissible_and_mem_Ioo_of_three_rows hp0 hp1 fun u ↦ by
    fin_cases u <;> norm_num [extortionRow0Vec_def, extortionRow1Vec_def]
  have hzd : IsZDStrategy extortionExampleGame 1 extortionPlayer1Strategy := by
    refine isZDStrategy_of_zdSingleRow (j := 0) (ℓ₀ := extortionLinear 0) (μ₀ := 1 / 20) ?_
      (by norm_num) ?_
    · ext r; rw [extortionPlayer1Strategy_def]; exact completeStrategy_one_row0 p r
    · intro h0
      have hv := congr_fun h0 (threePlayerProfileFinEquiv.symm 0)
      rw [evalPayoffLinear_apply, extortionLinear_zero, mkPayoffLinear_snoc,
        Fin.sum_univ_three, extortionExampleGame_def, mkThreePlayerGame_payoffRowVec_zero,
        mkThreePlayerGame_payoffRowVec_one, mkThreePlayerGame_payoffRowVec_two] at hv
      norm_num [extortionPayoffVec0_def, extortionPayoffVec1_def, extortionPayoffVec2_def] at hv
  refine ⟨hp0, hp1, hperm, ?_, hzd, ?_, fun L₀ L₂ hL₀_col hL₂_col hL₀_Ioo hL₂_Ioo ↦ ?_⟩
  · rwa [extortionPlayer1Strategy_def]
  · intro a r; rw [extortionPlayer1Strategy_def]; exact hIoo₁ a r
  · intro L
    have hL₁_col : IsColRandomMatrix extortionPlayer1Strategy := by
      rwa [extortionPlayer1Strategy_def]
    have hL₁_Ioo : ∀ a r, extortionPlayer1Strategy a r ∈ Set.Ioo 0 1 := fun a r ↦ by
      rw [extortionPlayer1Strategy_def]; exact hIoo₁ a r
    have hμ_ne : ∀ j : Fin (threePlayerActions 1 - 1), extortionMuParam j ≠ 0 := fun j ↦ by
      rcases j with ⟨_ | _ | j, hj⟩
      · have hj0 : (⟨0, hj⟩ : Fin (threePlayerActions 1 - 1)) = 0 := rfl
        rw [hj0]; change (1 / 20 : ℝ) ≠ 0; norm_num
      · have hj1 : (⟨1, hj⟩ : Fin (threePlayerActions 1 - 1)) = 1 := rfl
        rw [hj1]; change (1 / 10 : ℝ) ≠ 0; norm_num
      · have : j + 2 < 2 := hj; omega
    obtain ⟨hcol, hprim, hrank, havail, u, hu_prob, hu_stat, hpow, rel0, rel1⟩ :=
      player1_zd_available_of_interior_opponents extortionExampleGame extortionLinear
        extortionMuParam hμ_ne extortionPlayer1Strategy extortionPlayer1Strategy_def
        hL₁_col hL₁_Ioo L₀ L₂ hL₀_col hL₂_col hL₀_Ioo hL₂_Ioo
    rw [(extortionLinear_snoc (expectedPayoff extortionExampleGame u)).1, sub_eq_zero] at rel0
    rw [(extortionLinear_snoc (expectedPayoff extortionExampleGame u)).2, sub_eq_zero] at rel1
    exact ⟨hcol, hprim, hrank, havail, u, hu_prob, hu_stat, hpow, rel0, rel1⟩

end Papers.arxiv_2311_07124
