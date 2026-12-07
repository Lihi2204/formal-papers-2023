module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v2, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.Defs

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# General Single-Level LP and MIP Approximations (Section 2: Theorems 1 and 2)

This module formalizes the single-level McCormick LP relaxation (`Prob:
McCormick_relaxation_three_level_program`, Eq. (5)), Theorem 1 (`Thm:
linear_single_level_approximation_general`), the single-level mixed-integer relaxation (`Prob:
single_level_MIP_general`, Eq. (8)), and Theorem 2 (`Thm: single_level_MIP_general`) from Section 2
(`math_theory.tex`) of Jan Kronqvist, Boda Li, and Jan Rolfes, *"A mixed-integer approximation of
robust optimization problems with mixed-integer adjustments"* (`arXiv:2302.13962v2`).

## Main results

- `Papers.arxiv_2302_13962.secondLevelMcCormickDualObj`,
  `Papers.arxiv_2302_13962.singleLevelMcCormickObj`,
  `Papers.arxiv_2302_13962.IsSingleLevelMcCormickLPFeasible`,
  `Papers.arxiv_2302_13962.IsSingleLevelMcCormickLPFeasibleUnsummed`,
  `Papers.arxiv_2302_13962.isSingleLevelMcCormickLPFeasibleUnsummed_iff_of_unique`: single-level
  McCormick LP relaxation (`Prob: McCormick_relaxation_three_level_program`, Eq. (5),
  `math_theory.tex:51-65`) and equivalence of the un-summed and summed constraint (5c) when
  $|I| = 1$.
- `Papers.arxiv_2302_13962.secondLevelMcCormick_weak_duality`,
  `Papers.arxiv_2302_13962.thm_linear_single_level_approximation_general`,
  `Papers.arxiv_2302_13962.sSup_sInf_thirdLevel_le_singleLevelMcCormickObj`,
  `Papers.arxiv_2302_13962.iSup_iInf_thirdLevel_le_singleLevelMcCormickObj`,
  `Papers.arxiv_2302_13962.thm_linear_single_level_approximation_general_shifted`: weak duality,
  Theorem 1 (`Thm: linear_single_level_approximation_general`, `math_theory.tex:49-98`) under the
  $h \geq 0$ normalization (`math_theory.tex:77,80`), its unguarded `EReal` counterpart, and its
  coordinate-shifted reduction for arbitrary signed $h \in \Omega$.
- `Papers.arxiv_2302_13962.secondLevelMcCormickPrimalObj_eq_thirdLevelDualObj_of_beta_eq`,
  `Papers.arxiv_2302_13962.secondLevelMcCormickPrimalObj_eq_thirdLevelDualObj_of_h_eq`: exactness
  of the McCormick-relaxed second-level LP when $\beta^- = \beta^+$ or $h^- = h^+$.
- `Papers.arxiv_2302_13962.unsummed_constraint_5c_not_upper_bound_counterexample`,
  `Papers.arxiv_2302_13962.unshifted_eq5_fails_negative_h_counterexample`: counterexamples
  showing that constraint (5c) requires summing over $i \in I$ when $|I| \geq 2$ and that the
  unshifted Eq. (5) can fail to upper-bound the worst-case value when $h$ takes negative values.
- `Papers.arxiv_2302_13962.IsSingleLevelMIPFeasible`,
  `Papers.arxiv_2302_13962.IsSingleLevelFixedBinaryLPFeasible`,
  `Papers.arxiv_2302_13962.isSingleLevelFixedBinaryLPFeasible_iff_fromRows_binaryFixing`,
  `Papers.arxiv_2302_13962.isSingleLevelMIPFeasible_iff_exists_fixedBinary`: single-level MIP (8)
  (`Prob: single_level_MIP_general`, `math_theory.tex:106-121`) and its decomposition into
  fixed-binary LP slices $\mathcal{X}(y')$ (`math_theory.tex:126-137`).
- `Papers.arxiv_2302_13962.thm_single_level_MIP_general`,
  `Papers.arxiv_2302_13962.triLevelWorstCaseValue_le_singleLevelMcCormickObj`,
  `Papers.arxiv_2302_13962.triLevelRobustOptValue_le_singleLevelMcCormickObj`,
  `Papers.arxiv_2302_13962.thm_single_level_MIP_general_shifted`,
  `Papers.arxiv_2302_13962.triLevelRobustOptValue_le_singleLevelMcCormickObj_shifted`,
  `Papers.arxiv_2302_13962.max_min_binarySlice_le_min_max`,
  `Papers.arxiv_2302_13962.iInf_binarySlice_eq_iInf_weaklyConnectedSet`,
  `Papers.arxiv_2302_13962.convexified_binarySlice_minimax_eq`: Theorem 2
  (`Thm: single_level_MIP_general`, `math_theory.tex:104-148`), its unguarded `EReal` tri-level RO
  bounds, and its coordinate-shifted reduction for arbitrary signed $h \in \Omega$.
- `Papers.arxiv_2302_13962.discrete_binary_minimax_gap_counterexample`,
  `Papers.arxiv_2302_13962.weaklyConnected_discrete_minimax_gap_counterexample`:
  counterexamples showing that inequality $(*)$ in the proof of Theorem 2
  (`math_theory.tex:140,147`) can be strict on the discrete non-convex binary set $\{0, 1\}^l$
  and on a genuine `weaklyConnectedSet` / `weaklyConnectedFixedSlice` linear MIP.
- `Papers.arxiv_2302_13962.nonvacuity_generalApproximation`: unconditional non-degenerate joint
  witness inhabiting Assumption 1, McCormick feasibility, and Theorems 1 and 2.

## Source correspondence

- `math_theory.tex:49-98` (`Thm: linear_single_level_approximation_general`,
  `Prob: McCormick_relaxation_three_level_program`, `Prob: second_level_primal_relaxed_general`)
- `math_theory.tex:104-148` (`Thm: single_level_MIP_general`, `Prob: single_level_MIP_general`)
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

/-! ### 1. Single-Level McCormick LP Relaxation (`Prob: McCormick_relaxation_three_level_program`)
-/

section SingleLevelMcCormickLP

variable {ιX I J k ιEta m Y : Type*}

/-- The second-level dual component
$(\beta^+)^\top u_\beta^+ + (\beta^-)^\top u_\beta^- + b_\Omega^\top u_\Omega + c^\top y -
\sum_{i \in I, j \in J} \left(h_i^- \beta_j^- \mathrm{env}_{ij}^1 +
h_i^+ \beta_j^+ \mathrm{env}_{ij}^2 + h_i^+ \beta_j^- \mathrm{env}_{ij}^3 +
h_i^- \beta_j^+ \mathrm{env}_{ij}^4\right)$
of the single-level McCormick LP relaxation objective (`math_theory.tex:53-54`). -/
def secondLevelMcCormickDualObj [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    (βMinus βPlus : J → ℝ) (bΩ : k → ℝ) (c : Y → ℝ) (hMinus hPlus : I → ℝ) (y : Y → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) : ℝ :=
  βPlus ⬝ᵥ uβPlus + βMinus ⬝ᵥ uβMinus + bΩ ⬝ᵥ uΩ + c ⬝ᵥ y -
    ∑ i : I, ∑ j : J, (hMinus i * βMinus j * env1 i j + hPlus i * βPlus j * env2 i j +
      hPlus i * βMinus j * env3 i j + hMinus i * βPlus j * env4 i j)

lemma secondLevelMcCormickDualObj_apply [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    (βMinus βPlus : J → ℝ) (bΩ : k → ℝ) (c : Y → ℝ) (hMinus hPlus : I → ℝ) (y : Y → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) :
    secondLevelMcCormickDualObj βMinus βPlus bΩ c hMinus hPlus
        y uβPlus uβMinus uΩ env1 env2 env3 env4 =
      βPlus ⬝ᵥ uβPlus + βMinus ⬝ᵥ uβMinus + bΩ ⬝ᵥ uΩ + c ⬝ᵥ y -
        ∑ i : I, ∑ j : J, (hMinus i * βMinus j * env1 i j + hPlus i * βPlus j * env2 i j +
          hPlus i * βMinus j * env3 i j + hMinus i * βPlus j * env4 i j) := by rfl

/-- Objective function of the single-level McCormick LP relaxation
(`Prob: McCormick_relaxation_three_level_program`, Eq. (5a), `math_theory.tex:53-54`) and
single-level MIP (`Prob: single_level_MIP_general`, Eq. (8a), `math_theory.tex:108-109`). -/
def singleLevelMcCormickObj [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    (G : (ιX → ℝ) → ℝ) (βMinus βPlus : J → ℝ) (bΩ : k → ℝ) (c : Y → ℝ) (hMinus hPlus : I → ℝ)
    (x : ιX → ℝ) (y : Y → ℝ) (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ)
    (env1 env2 env3 env4 : Matrix I J ℝ) : ℝ :=
  G x + secondLevelMcCormickDualObj βMinus βPlus bΩ c hMinus hPlus
    y uβPlus uβMinus uΩ env1 env2 env3 env4

lemma singleLevelMcCormickObj_apply [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    (G : (ιX → ℝ) → ℝ) (βMinus βPlus : J → ℝ) (bΩ : k → ℝ) (c : Y → ℝ) (hMinus hPlus : I → ℝ)
    (x : ιX → ℝ) (y : Y → ℝ) (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ)
    (env1 env2 env3 env4 : Matrix I J ℝ) :
    singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 =
      G x + secondLevelMcCormickDualObj βMinus βPlus bΩ c hMinus hPlus
        y uβPlus uβMinus uΩ env1 env2 env3 env4 := by rfl

/-- Feasibility predicate for the single-level McCormick LP relaxation
(`Prob: McCormick_relaxation_three_level_program`, Eq. (5b)–(5j), `math_theory.tex:55-64`) with
the dual constraint (5c) of the McCormick-relaxed second-level LP (7) summed over $i \in I$. -/
def IsSingleLevelMcCormickLPFeasible [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    (Xcal : Set (ιX → ℝ)) (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) (x : ιX → ℝ) (y : Y → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) : Prop :=
  (∀ i : m, b i ≤ (A *ᵥ y) i) ∧
    (∀ j : J, (Bx *ᵥ x + b0) j ≤ (B *ᵥ y) j + uβPlus j + uβMinus j -
      ∑ i : I, (hMinus i * env1 i j + hPlus i * env2 i j +
        hPlus i * env3 i j + hMinus i * env4 i j)) ∧
    ((∀ j : J, 0 ≤ uβPlus j) ∧ ∀ j : J, 0 ≤ -uβMinus j) ∧
    (∀ i : I, 0 ≤ (AΩ *ᵥ uΩ) i -
      ∑ j : J, (βMinus j * env1 i j + βPlus j * env2 i j +
        βMinus j * env3 i j + βPlus j * env4 i j)) ∧
    (∀ r : ιEta, 0 ≤ (BΩ *ᵥ uΩ) r) ∧
    (∀ i : I, ∀ j : J, Bh i j ≤ env1 i j + env2 i j + env3 i j + env4 i j) ∧
    (∀ i : I, ∀ j : J, 0 ≤ -env1 i j ∧ 0 ≤ -env2 i j) ∧
    (∀ i : I, ∀ j : J, 0 ≤ env3 i j ∧ 0 ≤ env4 i j) ∧ x ∈ Xcal

lemma isSingleLevelMcCormickLPFeasible_iff
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : Y → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      (∀ i : m, b i ≤ (A *ᵥ y) i) ∧
        (∀ j : J, (Bx *ᵥ x + b0) j ≤ (B *ᵥ y) j + uβPlus j + uβMinus j -
          ∑ i : I, (hMinus i * env1 i j + hPlus i * env2 i j +
            hPlus i * env3 i j + hMinus i * env4 i j)) ∧
        ((∀ j : J, 0 ≤ uβPlus j) ∧ ∀ j : J, 0 ≤ -uβMinus j) ∧
        (∀ i : I, 0 ≤ (AΩ *ᵥ uΩ) i -
          ∑ j : J, (βMinus j * env1 i j + βPlus j * env2 i j +
            βMinus j * env3 i j + βPlus j * env4 i j)) ∧
        (∀ r : ιEta, 0 ≤ (BΩ *ᵥ uΩ) r) ∧
        (∀ i : I, ∀ j : J, Bh i j ≤ env1 i j + env2 i j + env3 i j + env4 i j) ∧
        (∀ i : I, ∀ j : J, 0 ≤ -env1 i j ∧ 0 ≤ -env2 i j) ∧
        (∀ i : I, ∀ j : J, 0 ≤ env3 i j ∧ 0 ≤ env4 i j) ∧ x ∈ Xcal := by rfl

/-- Verbatim un-summed feasibility predicate for Eq. (5) (`math_theory.tex:55-64`), where
constraint (5c) is written pointwise for each $i \in I$ without summing over $i \in I$. -/
def IsSingleLevelMcCormickLPFeasibleUnsummed [Fintype ιX] [Fintype J] [Fintype k] [Fintype Y]
    (Xcal : Set (ιX → ℝ)) (A : Matrix m Y ℝ) (b : m → ℝ) (B : Matrix J Y ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) (x : ιX → ℝ) (y : Y → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) : Prop :=
  (∀ i : m, b i ≤ (A *ᵥ y) i) ∧
    (∀ i : I, ∀ j : J, (Bx *ᵥ x + b0) j ≤ (B *ᵥ y) j + uβPlus j + uβMinus j -
      (hMinus i * env1 i j + hPlus i * env2 i j + hPlus i * env3 i j + hMinus i * env4 i j)) ∧
    ((∀ j : J, 0 ≤ uβPlus j) ∧ ∀ j : J, 0 ≤ -uβMinus j) ∧
    (∀ i : I, 0 ≤ (AΩ *ᵥ uΩ) i -
      ∑ j : J, (βMinus j * env1 i j + βPlus j * env2 i j +
        βMinus j * env3 i j + βPlus j * env4 i j)) ∧
    (∀ r : ιEta, 0 ≤ (BΩ *ᵥ uΩ) r) ∧
    (∀ i : I, ∀ j : J, Bh i j ≤ env1 i j + env2 i j + env3 i j + env4 i j) ∧
    (∀ i : I, ∀ j : J, 0 ≤ -env1 i j ∧ 0 ≤ -env2 i j) ∧
    (∀ i : I, ∀ j : J, 0 ≤ env3 i j ∧ 0 ≤ env4 i j) ∧ x ∈ Xcal

lemma isSingleLevelMcCormickLPFeasibleUnsummed_iff
    [Fintype ιX] [Fintype J] [Fintype k] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : Y → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelMcCormickLPFeasibleUnsummed Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      (∀ i : m, b i ≤ (A *ᵥ y) i) ∧
        (∀ i : I, ∀ j : J, (Bx *ᵥ x + b0) j ≤ (B *ᵥ y) j + uβPlus j + uβMinus j -
          (hMinus i * env1 i j + hPlus i * env2 i j + hPlus i * env3 i j + hMinus i * env4 i j)) ∧
        ((∀ j : J, 0 ≤ uβPlus j) ∧ ∀ j : J, 0 ≤ -uβMinus j) ∧
        (∀ i : I, 0 ≤ (AΩ *ᵥ uΩ) i -
          ∑ j : J, (βMinus j * env1 i j + βPlus j * env2 i j +
            βMinus j * env3 i j + βPlus j * env4 i j)) ∧
        (∀ r : ιEta, 0 ≤ (BΩ *ᵥ uΩ) r) ∧
        (∀ i : I, ∀ j : J, Bh i j ≤ env1 i j + env2 i j + env3 i j + env4 i j) ∧
        (∀ i : I, ∀ j : J, 0 ≤ -env1 i j ∧ 0 ≤ -env2 i j) ∧
        (∀ i : I, ∀ j : J, 0 ≤ env3 i j ∧ 0 ≤ env4 i j) ∧ x ∈ Xcal := by rfl

/-- When $|I| = 1$ (`[Unique I]`), the un-summed constraint (5c) (`math_theory.tex:56`) and the
summed dual constraint (5c) are equivalent. -/
theorem isSingleLevelMcCormickLPFeasibleUnsummed_iff_of_unique
    [Fintype ιX] [Fintype I] [Unique I] [Fintype J] [Fintype k] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : Y → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelMcCormickLPFeasibleUnsummed Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  simp only [isSingleLevelMcCormickLPFeasibleUnsummed_iff,
    isSingleLevelMcCormickLPFeasible_iff, Fintype.sum_unique, Unique.forall_iff]

end SingleLevelMcCormickLP

/-! ### 2. Internal Helpers for `EReal` Bounds, Box Polytopes, and Coordinate Shifts -/

section Helpers

private lemma iInf_coe_le_of_lowerBound_imp {α : Type*} (F : Set α) (f : α → ℝ) (M : ℝ)
    (hImp : ∀ v : ℝ, (∀ a ∈ F, v ≤ f a) → v ≤ M) :
    (⨅ a ∈ F, (f a : EReal)) ≤ (M : EReal) := by
  by_cases hBdd : BddBelow (f '' F)
  · by_cases hNe : F.Nonempty
    · let v : ℝ := sInf (f '' F)
      have hv : ∀ a ∈ F, v ≤ f a := fun a ha ↦ csInf_le hBdd ⟨a, ha, rfl⟩
      have hvM : v ≤ M := hImp v hv
      have hInf : (⨅ a ∈ F, (f a : EReal)) ≤ (v : EReal) := by
        refine le_of_forall_gt_imp_ge_of_dense fun μ hμ ↦ ?_
        rcases EReal.lt_iff_exists_real_btwn.mp hμ with ⟨r, hvr, hrμ⟩
        obtain ⟨_, ⟨a1, ha1, rfl⟩, ha1r⟩ :=
          exists_lt_of_csInf_lt (hNe.image _) (EReal.coe_lt_coe_iff.mp hvr)
        exact le_trans (iInf₂_le a1 ha1)
          (le_of_lt (lt_trans (EReal.coe_lt_coe_iff.mpr ha1r) hrμ))
      exact le_trans hInf (EReal.coe_le_coe_iff.mpr hvM)
    · exfalso
      have hContra : M + 1 ≤ M := hImp (M + 1) fun a ha ↦ False.elim (hNe ⟨a, ha⟩)
      linarith
  · obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := not_bddBelow_iff.mp hBdd M
    exact iInf₂_le_of_le a ha (EReal.coe_le_coe_iff.mpr hlt.le)

private lemma mem_shiftedAmbiguityPolytope_iff {I k ιEta : Type*} [Fintype I] [Fintype ιEta]
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus h' : I → ℝ} :
    h' ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus) ↔
      h' + hMinus ∈ ambiguityPolytope AΩ BΩ bΩ := by
  simp only [mem_ambiguityPolytope_iff, isAmbiguityWitness_iff]
  constructor
  · rintro ⟨η, heq, hη⟩
    refine ⟨η, ?_, hη⟩
    calc AΩᵀ *ᵥ (h' + hMinus) + BΩᵀ *ᵥ η
        = (AΩᵀ *ᵥ h' + BΩᵀ *ᵥ η) + AΩᵀ *ᵥ hMinus := by rw [mulVec_add]; abel
      _ = (bΩ - AΩᵀ *ᵥ hMinus) + AΩᵀ *ᵥ hMinus := by rw [heq]
      _ = bΩ := sub_add_cancel _ _
  · rintro ⟨η, heq, hη⟩
    refine ⟨η, ?_, hη⟩
    calc AΩᵀ *ᵥ h' + BΩᵀ *ᵥ η
        = (AΩᵀ *ᵥ (h' + hMinus) + BΩᵀ *ᵥ η) - AΩᵀ *ᵥ hMinus := by rw [mulVec_add]; abel
      _ = bΩ - AΩᵀ *ᵥ hMinus := by rw [heq]

private lemma thirdLevelRhs_shifted {ιX I J : Type*} [Fintype ιX] [Fintype I]
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (hMinus : I → ℝ)
    (x : ιX → ℝ) (h' : I → ℝ) :
    thirdLevelRhs Bx Bh (b0 + Bhᵀ *ᵥ hMinus) x h' = thirdLevelRhs Bx Bh b0 x (h' + hMinus) := by
  simp only [thirdLevelRhs_def, mulVec_add]
  abel

private lemma satisfiesHAndBetaBounds_shifted
    {ιX I J k ιEta m Y : Type*} [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta]
    [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ}
    {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    (hAss : SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus) :
    SatisfiesHAndBetaBounds Xcal A b B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) c
        AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus) 0 (hPlus - hMinus) βMinus βPlus ∧
      ∀ h' ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus), ∀ i : I, 0 ≤ h' i := by
  rw [satisfiesHAndBetaBounds_iff] at hAss ⊢
  have hhBoxShift : ∀ h' ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus),
      IsBoxBounded (0 : I → ℝ) (hPlus - hMinus) h' := by
    intro h' hh'
    have hhBox := isBoxBounded_iff.mp
      (hAss.1 (h' + hMinus) (mem_shiftedAmbiguityPolytope_iff.mp hh'))
    refine isBoxBounded_iff.mpr fun i ↦ ⟨?_, ?_⟩
    · have h1 : hMinus i ≤ h' i + hMinus i := (hhBox i).1
      change 0 ≤ h' i; linarith
    · have h2 : h' i + hMinus i ≤ hPlus i := (hhBox i).2
      change h' i ≤ hPlus i - hMinus i; linarith
  refine ⟨⟨hhBoxShift, fun x hx h' hh' v hv ↦ ?_⟩, fun h' hh' i ↦ ?_⟩
  · have hv' : ∀ yP : Y → ℝ,
        IsThirdLevelPrimalFeasible A b B Bx Bh b0 x (h' + hMinus) yP → v ≤ c ⬝ᵥ yP := by
      intro yP hyP
      refine hv yP ?_
      rw [isThirdLevelPrimalFeasible_iff, thirdLevelRhs_shifted]
      exact isThirdLevelPrimalFeasible_iff.mp hyP
    obtain ⟨α, β, hDual, hβBox, hvObj⟩ :=
      hAss.2 x hx (h' + hMinus) (mem_shiftedAmbiguityPolytope_iff.mp hh') v hv'
    refine ⟨α, β, hDual, hβBox, ?_⟩
    rw [thirdLevelDualObj_apply, thirdLevelRhs_shifted, ← thirdLevelDualObj_apply]
    exact hvObj
  · exact (isBoxBounded_iff.mp (hhBoxShift h' hh') i).1

private lemma mem_unitIntervalAmbiguityPolytope_iff (lo hi : ℝ) :
    let AΩ : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ r ↦ match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
    let BΩ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let bΩ : Fin 2 → ℝ := fun r ↦ match r with
      | ⟨0, _⟩ => hi
      | ⟨1, _⟩ => -lo
    ∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ lo ≤ h () ∧ h () ≤ hi := by
  intro AΩ BΩ bΩ h
  rw [mem_ambiguityPolytope_iff]
  constructor
  · rintro ⟨η, hWit⟩
    rw [isAmbiguityWitness_iff] at hWit
    have h0 : h () + η ⟨0, by decide⟩ = hi := by
      simpa [AΩ, BΩ, bΩ, mulVec, dotProduct] using congrFun hWit.1 ⟨0, by decide⟩
    have h1 : -h () + η ⟨1, by decide⟩ = -lo := by
      simpa [AΩ, BΩ, bΩ, mulVec, dotProduct] using congrFun hWit.1 ⟨1, by decide⟩
    exact ⟨by linarith [hWit.2 ⟨1, by decide⟩], by linarith [hWit.2 ⟨0, by decide⟩]⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun r ↦ match r with | ⟨0, _⟩ => hi - h () | ⟨1, _⟩ => h () - lo, ?_⟩
    rw [isAmbiguityWitness_iff]
    refine ⟨?_, fun r ↦ by fin_cases r <;> simp <;> linarith⟩
    ext r; fin_cases r
    · simp [AΩ, BΩ, bΩ, mulVec, dotProduct]
    · simp [AΩ, BΩ, bΩ, mulVec, dotProduct]; ring

private lemma weaklyConnectedSet_shifted {ιX I J m' n l : Type*}
    [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (hMinus : I → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) :
    weaklyConnectedSet A' b' B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) x (h - hMinus) =
      weaklyConnectedSet A' b' B Bx Bh b0 x h := by
  ext yP
  simp only [mem_weaklyConnectedSet_iff, isWeaklyConnectedThirdLevel_iff,
    thirdLevelRhs_shifted, sub_add_cancel]

end Helpers

/-! ### 3. Theorem 1 (`Thm: linear_single_level_approximation_general`) and Exactness -/

section Theorem1

variable {ιX I J k ιEta m Y : Type*}

private lemma mcCormick_pointwise_dual_pairing
    {hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4 e1 e2 e3 e4 bh : ℝ}
    (hmc : IsMcCormickSlackWitness hLo hHi βLo βHi hVal βVal κVal ρ1 ρ2 ρ3 ρ4)
    (hκ : 0 ≤ κVal) (heSum : bh ≤ e1 + e2 + e3 + e4)
    (he12 : 0 ≤ -e1 ∧ 0 ≤ -e2) (he34 : 0 ≤ e3 ∧ 0 ≤ e4) :
    bh * κVal ≤ -(hLo * βLo * e1 + hHi * βHi * e2 + hHi * βLo * e3 + hLo * βHi * e4) +
      βVal * (hLo * e1 + hHi * e2 + hHi * e3 + hLo * e4) +
      hVal * (βLo * e1 + βHi * e2 + βLo * e3 + βHi * e4) := by
  rw [isMcCormickSlackWitness_iff] at hmc
  rcases hmc with ⟨h1, h2, h3, h4, hρ1, hρ2, hρ3, hρ4⟩
  have hκ_le : bh * κVal ≤ (e1 + e2 + e3 + e4) * κVal := mul_le_mul_of_nonneg_right heSum hκ
  have hρ1e1 : 0 ≤ ρ1 * (-e1) := mul_nonneg hρ1 he12.1
  have hρ2e2 : 0 ≤ ρ2 * (-e2) := mul_nonneg hρ2 he12.2
  have hρ3e3 : 0 ≤ ρ3 * e3 := mul_nonneg hρ3 he34.1
  have hρ4e4 : 0 ≤ ρ4 * e4 := mul_nonneg hρ4 he34.2
  have hId : (e1 + e2 + e3 + e4) * κVal =
      e1 * (hLo * βVal + hVal * βLo - hLo * βLo + ρ1) +
        e2 * (hHi * βVal + hVal * βHi - hHi * βHi + ρ2) +
        e3 * (hHi * βVal + hVal * βLo - hHi * βLo - ρ3) +
        e4 * (hVal * βHi + hLo * βVal - hLo * βHi - ρ4) := by
    rw [← h1, ← h2, ← h3, ← h4]; ring
  linarith

/-- Weak duality between the McCormick-relaxed second-level primal LP (7)
(`Prob: second_level_primal_relaxed_general`, `math_theory.tex:82-95`) and the dual constraints in
the single-level McCormick LP (5) (`Prob: McCormick_relaxation_three_level_program`,
`math_theory.tex:53-64`). -/
theorem secondLevelMcCormick_weak_duality
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {y : Y → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ}
    {env1 env2 env3 env4 : Matrix I J ℝ}
    {α : m → ℝ} {β γ δ : J → ℝ} {h : I → ℝ} {η : ιEta → ℝ} {κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ}
    (hPrimal : IsSecondLevelMcCormickPrimalFeasible A B c AΩ BΩ bΩ
      hMinus hPlus βMinus βPlus α β γ δ h η κ ρ1 ρ2 ρ3 ρ4)
    (hDual : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4) :
    secondLevelMcCormickPrimalObj b Bx Bh b0 x α β κ ≤
      secondLevelMcCormickDualObj βMinus βPlus bΩ c hMinus hPlus
        y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  rw [isSecondLevelMcCormickPrimalFeasible_iff] at hPrimal
  rw [isSingleLevelMcCormickLPFeasible_iff] at hDual
  rcases hPrimal with ⟨hc, hγeq, hδeq, hΩeq, hmc, hα, hβ, hγ, hδ, hh, hη, hκ⟩
  rcases hDual with ⟨hAy, hBy, ⟨huPlus, huMinus⟩, hAΩu, hBΩu, henvSum, henv12, henv34, -⟩
  have hcy : c ⬝ᵥ y = (A *ᵥ y) ⬝ᵥ α + (B *ᵥ y) ⬝ᵥ β := by
    rw [← hc, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ α), dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm (Bᵀ *ᵥ β), dotProduct_mulVec, vecMul_transpose]
  have hbα : b ⬝ᵥ α ≤ (A *ᵥ y) ⬝ᵥ α :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hAy i) (hα i)
  have huβPlus_le : β ⬝ᵥ uβPlus ≤ βPlus ⬝ᵥ uβPlus := by
    have hγu : 0 ≤ γ ⬝ᵥ uβPlus := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ j) (huPlus j)
    rw [← hγeq, add_dotProduct]; linarith
  have huβMinus_le : β ⬝ᵥ uβMinus ≤ βMinus ⬝ᵥ uβMinus := by
    have hδu : 0 ≤ ∑ j : J, δ j * (-uβMinus j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hδ j) (huMinus j)
    have hδeq' : -(δ ⬝ᵥ uβMinus) = ∑ j : J, δ j * (-uβMinus j) := by
      simp [dotProduct, ← Finset.sum_neg_distrib]
    rw [← hδeq, sub_dotProduct]; linarith
  have hbΩu : (AΩ *ᵥ uΩ) ⬝ᵥ h ≤ bΩ ⬝ᵥ uΩ := by
    have hsplit : bΩ ⬝ᵥ uΩ = (AΩ *ᵥ uΩ) ⬝ᵥ h + (BΩ *ᵥ uΩ) ⬝ᵥ η := by
      rw [← hΩeq, add_dotProduct, dotProduct_comm (AΩᵀ *ᵥ h), dotProduct_mulVec, vecMul_transpose,
        dotProduct_comm (BΩᵀ *ᵥ η), dotProduct_mulVec, vecMul_transpose]
    have hηu : 0 ≤ (BΩ *ᵥ uΩ) ⬝ᵥ η := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hBΩu r) (hη r)
    linarith
  let tH : I → J → ℝ := fun i j ↦
    hMinus i * env1 i j + hPlus i * env2 i j + hPlus i * env3 i j + hMinus i * env4 i j
  let tβ : I → J → ℝ := fun i j ↦
    βMinus j * env1 i j + βPlus j * env2 i j + βMinus j * env3 i j + βPlus j * env4 i j
  have hKappaSum : ∑ i : I, ∑ j : J, Bh i j * κ i j ≤
      -(∑ i : I, ∑ j : J, (hMinus i * βMinus j * env1 i j + hPlus i * βPlus j * env2 i j +
        hPlus i * βMinus j * env3 i j + hMinus i * βPlus j * env4 i j)) +
        (∑ j : J, β j * ∑ i : I, tH i j) + ∑ i : I, h i * ∑ j : J, tβ i j := by
    have hpt : ∑ i : I, ∑ j : J, Bh i j * κ i j ≤ ∑ i : I, ∑ j : J,
        (-(hMinus i * βMinus j * env1 i j + hPlus i * βPlus j * env2 i j +
            hPlus i * βMinus j * env3 i j + hMinus i * βPlus j * env4 i j) +
          β j * tH i j + h i * tβ i j) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mcCormick_pointwise_dual_pairing (hmc i j) (hκ i j)
          (henvSum i j) (henv12 i j) (henv34 i j)
    refine hpt.trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ β j * tH i j)]
    simp only [← Finset.mul_sum]
  have hβBound : (Bx *ᵥ x + b0) ⬝ᵥ β ≤ (B *ᵥ y) ⬝ᵥ β + β ⬝ᵥ uβPlus + β ⬝ᵥ uβMinus -
      ∑ j : J, β j * ∑ i : I, tH i j := by
    have hsum : ∑ j : J, (Bx *ᵥ x + b0) j * β j ≤ ∑ j : J,
        ((B *ᵥ y) j + uβPlus j + uβMinus j - ∑ i : I, tH i j) * β j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBy j) (hβ j)
    refine hsum.trans_eq ?_
    simp only [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hhBound : ∑ i : I, h i * ∑ j : J, tβ i j ≤ (AΩ *ᵥ uΩ) ⬝ᵥ h := by
    have hnonneg : 0 ≤ ∑ i : I, h i * ((AΩ *ᵥ uΩ) i - ∑ j : J, tβ i j) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i) (hAΩu i)
    have hrew : ∑ i : I, h i * ((AΩ *ᵥ uΩ) i - ∑ j : J, tβ i j) =
        (AΩ *ᵥ uΩ) ⬝ᵥ h - ∑ i : I, h i * ∑ j : J, tβ i j := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [secondLevelMcCormickPrimalObj_apply, secondLevelMcCormickDualObj_apply]
  linarith

/-- **Theorem 1 (`Thm: linear_single_level_approximation_general`, `math_theory.tex:49-98`)**:
Under Assumption 1 (`SatisfiesHAndBetaBounds`) and the nonnegativity normalization $h \geq 0$
(`math_theory.tex:77,80`), for every feasible solution
$(x, y, u_\beta^+, u_\beta^-, u_\Omega, \mathrm{env}^1, \mathrm{env}^2, \mathrm{env}^3,
\mathrm{env}^4)$ of the single-level McCormick LP (5), every uncertainty realization
$h \in \Omega = \mathrm{ambiguityPolytope}(A_\Omega, B_\Omega, b_\Omega)$, and every lower bound
$v$ on the third-level primal LP objective, the single-level McCormick LP objective upper-bounds
$G(x) + v$. -/
theorem thm_linear_single_level_approximation_general
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {y : Y → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ}
    {env1 env2 env3 env4 : Matrix I J ℝ}
    (hAss : SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i)
    (hLP : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    {h : I → ℝ} (hh : h ∈ ambiguityPolytope AΩ BΩ bΩ) {v : ℝ}
    (hv : ∀ yPrimal : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal →
      v ≤ c ⬝ᵥ yPrimal) :
    G x + v ≤ singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
      x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  have hx : x ∈ Xcal := (isSingleLevelMcCormickLPFeasible_iff.mp hLP).2.2.2.2.2.2.2.2
  rw [satisfiesHAndBetaBounds_iff] at hAss
  have hhBox := hAss.1 h hh
  obtain ⟨α, β, hαβFeas, hβBox, hvDual⟩ := hAss.2 x hx h hh v hv
  rw [isThirdLevelDualFeasible_iff] at hαβFeas
  obtain ⟨η, hηWit⟩ := mem_ambiguityPolytope_iff.mp hh
  rw [isAmbiguityWitness_iff] at hηWit
  obtain ⟨γ, δ, hγeq, hδeq, hγ, hδ⟩ := exists_slacks_iff_isBoxBounded.mpr hβBox
  have hBddFeas :
      IsBoundedSecondLevelFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus α β γ δ h η := by
    rw [isBoundedSecondLevelFeasible_iff]
    exact ⟨hαβFeas.1, hγeq, hδeq, hηWit.1, hhBox, hαβFeas.2.1, hαβFeas.2.2,
      hγ, hδ, hhNonneg h hh, hηWit.2⟩
  obtain ⟨κ, ρ1, ρ2, ρ3, ρ4, hMcFeas, hObjEq⟩ :=
    exists_isSecondLevelMcCormickPrimalFeasible_of_isBoundedSecondLevelFeasible (x := x)
      (b := b) (Bx := Bx) (Bh := Bh) (b0 := b0) hBddFeas
  have hwd := secondLevelMcCormick_weak_duality hMcFeas hLP
  rw [singleLevelMcCormickObj_apply]; linarith

/-- Value-level (`sSup` / `sInf`) corollary of Theorem 1 under the nonnegativity normalization
$h \geq 0$ (`math_theory.tex:77,80`): for any feasible point of the single-level McCormick LP (5),
its objective value upper-bounds the robust worst-case value
$G(x) + \sup_{h \in \Omega} \inf_{y_{\mathrm{primal}}} c^\top y_{\mathrm{primal}}$. -/
theorem sSup_sInf_thirdLevel_le_singleLevelMcCormickObj
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {y : Y → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ}
    {env1 env2 env3 env4 : Matrix I J ℝ}
    (hAss : SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i)
    (hLP : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hΩ_ne : (ambiguityPolytope AΩ BΩ bΩ).Nonempty)
    (hPrimal_bdd : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ,
      BddBelow ((fun yPrimal : Y → ℝ ↦ c ⬝ᵥ yPrimal) ''
        {yPrimal | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal})) :
    G x + sSup ((fun h : I → ℝ ↦
      sInf ((fun yPrimal : Y → ℝ ↦ c ⬝ᵥ yPrimal) ''
        {yPrimal | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal})) ''
      ambiguityPolytope AΩ BΩ bΩ) ≤
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  have hSup_le : sSup ((fun h : I → ℝ ↦
      sInf ((fun yPrimal : Y → ℝ ↦ c ⬝ᵥ yPrimal) ''
        {yPrimal | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal})) ''
      ambiguityPolytope AΩ BΩ bΩ) ≤
      secondLevelMcCormickDualObj βMinus βPlus bΩ c hMinus hPlus
        y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
    refine csSup_le (hΩ_ne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    have hthm := thm_linear_single_level_approximation_general (G := G) hAss hhNonneg hLP hh
      (fun yPrimal hyPrimal ↦ csInf_le (hPrimal_bdd h hh) ⟨yPrimal, hyPrimal, rfl⟩)
    rw [singleLevelMcCormickObj_apply] at hthm; linarith
  rw [singleLevelMcCormickObj_apply]; linarith

/-- Extended-real (`EReal`) worst-case upper bound for Theorem 1 without extra nonemptiness or
lower-boundedness assumptions, under the nonnegativity normalization $h \geq 0$
(`math_theory.tex:77,80`). -/
theorem iSup_iInf_thirdLevel_le_singleLevelMcCormickObj
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {y : Y → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ}
    {env1 env2 env3 env4 : Matrix I J ℝ}
    (hAss : SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i)
    (hLP : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4) :
    (G x : EReal) +
        ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
          ⨅ yPrimal ∈ {yPrimal : Y → ℝ | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal},
            ((c ⬝ᵥ yPrimal : ℝ) : EReal) ≤
      (singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 : EReal) := by
  let S : ℝ := singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
    x y uβPlus uβMinus uΩ env1 env2 env3 env4
  have hSup :
      (⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
        ⨅ yPrimal ∈ {yPrimal : Y → ℝ | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal},
          ((c ⬝ᵥ yPrimal : ℝ) : EReal)) ≤ ((S - G x : ℝ) : EReal) := by
    refine iSup₂_le fun h hh ↦ iInf_coe_le_of_lowerBound_imp _ _ (S - G x) fun v hv ↦ ?_
    have hthm := thm_linear_single_level_approximation_general (G := G) hAss hhNonneg hLP hh hv
    dsimp only [S]; linarith
  refine (add_le_add le_rfl hSup).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- **Coordinate-shifted Theorem 1 (`math_theory.tex:80`)**: for arbitrary signed $h \in \Omega$
satisfying Assumption 1 (`SatisfiesHAndBetaBounds`) with no $h \geq 0$ hypothesis, shifting
$h \mapsto h - h^-$, $b_0 \mapsto b_0 + B_h^\top h^-$, $b_\Omega \mapsto b_\Omega - A_\Omega^\top
h^-$, $h^- \mapsto 0$, and $h^+ \mapsto h^+ - h^-$ reduces the problem to
`thm_linear_single_level_approximation_general`. -/
theorem thm_linear_single_level_approximation_general_shifted
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m] [Fintype Y]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ}
    {x : ιX → ℝ} {y : Y → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ}
    {env1 env2 env3 env4 : Matrix I J ℝ}
    (hAss : SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hLP : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) AΩ BΩ
      0 (hPlus - hMinus) βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    {h : I → ℝ} (hh : h ∈ ambiguityPolytope AΩ BΩ bΩ) {v : ℝ}
    (hv : ∀ yPrimal : Y → ℝ, IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yPrimal →
      v ≤ c ⬝ᵥ yPrimal) :
    G x + v ≤ singleLevelMcCormickObj G βMinus βPlus (bΩ - AΩᵀ *ᵥ hMinus) c 0 (hPlus - hMinus)
      x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  obtain ⟨hAssShift, hhNonnegShift⟩ := satisfiesHAndBetaBounds_shifted hAss
  have hhShift : h - hMinus ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus) := by
    rw [mem_shiftedAmbiguityPolytope_iff, sub_add_cancel]
    exact hh
  refine thm_linear_single_level_approximation_general hAssShift hhNonnegShift hLP hhShift
    fun yPrimal hyPrimal ↦ hv yPrimal ?_
  rw [isThirdLevelPrimalFeasible_iff, thirdLevelRhs_shifted, sub_add_cancel] at hyPrimal
  exact isThirdLevelPrimalFeasible_iff.mpr hyPrimal

/-- Exactness of the McCormick-relaxed second-level primal LP (7) when the dual bounds collapse
($\beta^- = \beta^+$): every feasible point satisfies $\kappa_{ij} = h_i \beta_j$ and its objective
value equals the exact third-level dual objective `thirdLevelDualObj` (`math_theory.tex:10`,
`powersystems_theory.tex:185-190`). -/
theorem secondLevelMcCormickPrimalObj_eq_thirdLevelDualObj_of_beta_eq
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ}
    {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {α : m → ℝ} {β γ δ : J → ℝ}
    {h : I → ℝ} {η : ιEta → ℝ} {κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ}
    (hFeas : IsSecondLevelMcCormickPrimalFeasible A B c AΩ BΩ bΩ
      hMinus hPlus βMinus βPlus α β γ δ h η κ ρ1 ρ2 ρ3 ρ4) (hβEq : βMinus = βPlus) :
    (∀ i : I, ∀ j : J, κ i j = h i * β j) ∧
      secondLevelMcCormickPrimalObj b Bx Bh b0 x α β κ =
        thirdLevelDualObj b Bx Bh b0 x h α β := by
  rw [isSecondLevelMcCormickPrimalFeasible_iff] at hFeas
  rcases hFeas with ⟨_, hγeq, hδeq, _, hmc, _, _, hγ, hδ, _, _, _⟩
  have hβBox := isBoxBounded_iff.mp (exists_slacks_iff_isBoxBounded.mp ⟨γ, δ, hγeq, hδeq, hγ, hδ⟩)
  have hκEq : ∀ i : I, ∀ j : J, κ i j = h i * β j := fun i j ↦
    (hmc i j).eq_mul_of_beta_eq (hβBox j).1 (hβBox j).2 (congrFun hβEq j)
  refine ⟨hκEq, ?_⟩
  rw [secondLevelMcCormickPrimalObj_apply, thirdLevelDualObj_eq_linear_add_bilinear]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hκEq i j]

/-- Exactness of the McCormick-relaxed second-level primal LP (7) when the uncertainty interval
collapses ($h^- = h^+$): every feasible point with $h \in [h^-, h^+]$ satisfies
$\kappa_{ij} = h_i \beta_j$ and its objective value equals `thirdLevelDualObj`
(`computational_results.tex:88`). -/
theorem secondLevelMcCormickPrimalObj_eq_thirdLevelDualObj_of_h_eq
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype ιEta] [Fintype m]
    {A : Matrix m Y ℝ} {b : m → ℝ} {B : Matrix J Y ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ}
    {b0 : J → ℝ} {c : Y → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {α : m → ℝ} {β γ δ : J → ℝ}
    {h : I → ℝ} {η : ιEta → ℝ} {κ ρ1 ρ2 ρ3 ρ4 : Matrix I J ℝ}
    (hFeas : IsSecondLevelMcCormickPrimalFeasible A B c AΩ BΩ bΩ
      hMinus hPlus βMinus βPlus α β γ δ h η κ ρ1 ρ2 ρ3 ρ4)
    (hhBox : IsBoxBounded hMinus hPlus h) (hhEq : hMinus = hPlus) :
    (∀ i : I, ∀ j : J, κ i j = h i * β j) ∧
      secondLevelMcCormickPrimalObj b Bx Bh b0 x α β κ =
        thirdLevelDualObj b Bx Bh b0 x h α β := by
  rw [isSecondLevelMcCormickPrimalFeasible_iff] at hFeas
  rw [isBoxBounded_iff] at hhBox
  have hκEq : ∀ i : I, ∀ j : J, κ i j = h i * β j := fun i j ↦
    (hFeas.2.2.2.2.1 i j).eq_mul_of_h_eq (hhBox i).1 (hhBox i).2 (congrFun hhEq i)
  refine ⟨hκEq, ?_⟩
  rw [secondLevelMcCormickPrimalObj_apply, thirdLevelDualObj_eq_linear_add_bilinear]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hκEq i j]

/-- Counterexample showing that in constraint (5c) (`math_theory.tex:56`), summing the envelope
terms over $i \in I$ is required when $|I| \geq 2$:
when $I = \mathrm{Fin}\,2$ and $J = \mathrm{Fin}\,1$ with genuinely compact ambiguity polytope
$\Omega = [0, 1]^2$, $B = (1)$, $c = (1)$, $B_h = (1, 1)^\top$, $h^- = (0, 0)$, $h^+ = (1, 1)$,
$\beta^- = (0)$, and $\beta^+ = (1)$, Assumption 1 (`SatisfiesHAndBetaBounds`) holds and the
bounded second-level maximization problem (6) (as well as the third-level primal/dual pair)
attains objective value $2$ at $h = (1, 1) \in \Omega$ and $\beta = (1)$, whereas the
un-summed single-level LP (`IsSingleLevelMcCormickLPFeasibleUnsummed`) admits a feasible point
with objective value $1 < 2$. -/
theorem unsummed_constraint_5c_not_upper_bound_counterexample :
    let Xcal : Set (Fin 1 → ℝ) := {0}; let G : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let b : Fin 1 → ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1; let Bx : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b0 : Fin 1 → ℝ := 0; let c : Fin 1 → ℝ := fun _ ↦ 1
    let Bh : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1)
    let AΩ : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun i r ↦ match r with
      | Sum.inl i' => if i = i' then 1 else 0
      | Sum.inr i' => if i = i' then -1 else 0
    let BΩ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
    let bΩ : (Fin 2 ⊕ Fin 2) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let hMinus : Fin 2 → ℝ := 0; let hPlus : Fin 2 → ℝ := fun _ ↦ 1
    let βMinus : Fin 1 → ℝ := 0; let βPlus : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → ℝ := 0; let β : Fin 1 → ℝ := fun _ ↦ 1
    let γ : Fin 1 → ℝ := 0; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let η : (Fin 2 ⊕ Fin 2) → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let x : Fin 1 → ℝ := 0; let y : Fin 1 → ℝ := 0
    let uβPlus : Fin 1 → ℝ := fun _ ↦ 1; let uβMinus : Fin 1 → ℝ := 0
    let uΩ : (Fin 2 ⊕ Fin 2) → ℝ := 0
    let env1 : Matrix (Fin 2) (Fin 1) ℝ := 0; let env2 : Matrix (Fin 2) (Fin 1) ℝ := 0
    let env3 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1)
    let env4 : Matrix (Fin 2) (Fin 1) ℝ := 0
    (∀ h' : Fin 2 → ℝ, h' ∈ ambiguityPolytope AΩ BΩ bΩ ↔ ∀ i : Fin 2, 0 ≤ h' i ∧ h' i ≤ 1) ∧
      IsCompact (ambiguityPolytope AΩ BΩ bΩ) ∧
      SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus ∧
      IsBoundedSecondLevelFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus α β γ δ h η ∧
      thirdLevelDualObj b Bx Bh b0 x h α β = 2 ∧
      (∀ yP : Fin 1 → ℝ,
        IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yP → 2 ≤ c ⬝ᵥ yP) ∧
      IsSingleLevelMcCormickLPFeasibleUnsummed Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 = 1 ∧
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 <
        thirdLevelDualObj b Bx Bh b0 x h α β := by
  intro Xcal G A b B Bx b0 c Bh AΩ BΩ bΩ hMinus hPlus βMinus βPlus
    α β γ δ h η x y uβPlus uβMinus uΩ env1 env2 env3 env4
  have hAΩ_inl : ∀ (h' : Fin 2 → ℝ) (i' : Fin 2), (AΩᵀ *ᵥ h') (Sum.inl i') = h' i' :=
    fun h' i' ↦ by simp [AΩ, mulVec, dotProduct]
  have hAΩ_inr : ∀ (h' : Fin 2 → ℝ) (i' : Fin 2), (AΩᵀ *ᵥ h') (Sum.inr i') = -h' i' :=
    fun h' i' ↦ by simp [AΩ, mulVec, dotProduct]
  have hBΩ : ∀ η' : (Fin 2 ⊕ Fin 2) → ℝ, BΩᵀ *ᵥ η' = η' := fun η' ↦ by simp [BΩ]
  have hΩ_iff : ∀ h' : Fin 2 → ℝ,
      h' ∈ ambiguityPolytope AΩ BΩ bΩ ↔ ∀ i : Fin 2, 0 ≤ h' i ∧ h' i ≤ 1 := by
    intro h'; rw [mem_ambiguityPolytope_iff]; constructor
    · rintro ⟨η', hWit⟩; rw [isAmbiguityWitness_iff, hBΩ] at hWit; intro i
      have h1 : h' i + η' (Sum.inl i) = 1 := by
        simpa [hAΩ_inl, bΩ] using congrFun hWit.1 (Sum.inl i)
      have h2 : -h' i + η' (Sum.inr i) = 0 := by
        simpa [hAΩ_inr, bΩ] using congrFun hWit.1 (Sum.inr i)
      exact ⟨by linarith [hWit.2 (Sum.inr i)], by linarith [hWit.2 (Sum.inl i)]⟩
    · intro hBox; refine ⟨Sum.elim (fun i ↦ 1 - h' i) (fun i ↦ h' i), ?_⟩
      rw [isAmbiguityWitness_iff, hBΩ]
      exact ⟨by ext (i | i) <;> simp [hAΩ_inl, hAΩ_inr, bΩ],
        fun r ↦ by rcases r with i | i <;> [exact sub_nonneg.mpr (hBox i).2; exact (hBox i).1]⟩
  have hΩ_comp : IsCompact (ambiguityPolytope AΩ BΩ bΩ) := by
    have hEq : ambiguityPolytope AΩ BΩ bΩ = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
      ext h'; rw [hΩ_iff, Set.mem_univ_pi]; simp only [Set.mem_Icc]
    exact hEq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAss :
      SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus := by
    rw [satisfiesHAndBetaBounds_iff]
    refine ⟨fun h' hh' ↦ isBoxBounded_iff.mpr ((hΩ_iff h').mp hh'), fun x0 _ h' _ v hv ↦ ?_⟩
    refine ⟨0, fun _ ↦ 1, isThirdLevelDualFeasible_iff.mpr
      ⟨by ext j; simp [B, c], fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩,
      isBoxBounded_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    let yP : Fin 1 → ℝ := fun _ ↦ h' 0 + h' 1
    have hyP : IsThirdLevelPrimalFeasible A b B Bx Bh b0 x0 h' yP :=
      isThirdLevelPrimalFeasible_iff.mpr ⟨fun _ ↦ by simp [A, b], fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [thirdLevelRhs_apply]; simp [Bx, Bh, b0, B, yP, mulVec, dotProduct]⟩
    have hvyP := hv yP hyP
    have hcyP : c ⬝ᵥ yP = h' 0 + h' 1 := by simp [c, yP, dotProduct]
    have hDual : thirdLevelDualObj b Bx Bh b0 x0 h' 0 (fun _ ↦ 1) = h' 0 + h' 1 := by
      rw [thirdLevelDualObj_apply, thirdLevelRhs_def]; simp [b, Bx, Bh, b0, dotProduct, mulVec]
    linarith
  have hBdd :
      IsBoundedSecondLevelFeasible A B c AΩ BΩ bΩ hMinus hPlus βMinus βPlus α β γ δ h η := by
    rw [isBoundedSecondLevelFeasible_iff, isBoxBounded_iff]
    refine ⟨by ext j; simp [A, B, β, c], by ext j; simp [β, γ, βPlus],
      by ext j; simp [β, δ, βMinus], ?_, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ le_rfl,
      fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
      fun r ↦ by rcases r with _ | _ <;> simp [η]⟩
    rw [hBΩ]; ext (i | i) <;> simp [hAΩ_inl, hAΩ_inr, h, η, bΩ]
  have hDualVal : thirdLevelDualObj b Bx Bh b0 x h α β = 2 := by
    rw [thirdLevelDualObj_eq_linear_add_bilinear]; simp [b, Bx, b0, Bh, h, β]
  have hPrimalLB : ∀ yP : Fin 1 → ℝ,
      IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yP → 2 ≤ c ⬝ᵥ yP := by
    intro yP hyP; have h0 := (isThirdLevelPrimalFeasible_iff.mp hyP).2 0
    rw [thirdLevelRhs_apply] at h0
    simp only [Bx, Pi.zero_apply, b0, Bh, h, B, c, dotProduct, mulVec, Matrix.zero_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, transpose_apply, of_apply, zero_mul, one_mul,
      zero_add, add_zero, Fin.sum_univ_one, Fin.isValue] at h0 ⊢; linarith
  have hUnsummed :
      IsSingleLevelMcCormickLPFeasibleUnsummed Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 :=
    isSingleLevelMcCormickLPFeasibleUnsummed_iff.mpr ⟨fun _ ↦ by simp [A, b],
      fun _ _ ↦ by simp [Bx, b0, y, uβPlus, uβMinus, hMinus, hPlus, env2, env3],
      ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp [uβMinus]⟩,
      fun _ ↦ by simp [uΩ, βMinus, env2, env4], fun _ ↦ by simp [uΩ],
      fun _ _ ↦ by simp [Bh, env1, env2, env3, env4],
      fun _ _ ↦ by simp [env1, env2], fun _ _ ↦ by simp [env3, env4], rfl⟩
  have hLPVal : singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
      x y uβPlus uβMinus uΩ env1 env2 env3 env4 = 1 := by
    simp [singleLevelMcCormickObj, secondLevelMcCormickDualObj, G, βPlus, uβPlus,
      βMinus, uβMinus, uΩ, y, hMinus, env2, dotProduct]
  exact ⟨hΩ_iff, hΩ_comp, hAss, hBdd, hDualVal, hPrimalLB, hUnsummed, hLPVal, by linarith⟩

/-- Counterexample showing why the $h \geq 0$ normalization (`math_theory.tex:77,80`) is essential
for the unshifted single-level McCormick LP relaxation (5): for $I = J = \mathrm{Unit}$,
$\Omega = [-1, 0]$, $h^- = -1$, $h^+ = 0$, $\beta^- = \beta^+ = 1$, $B = 1$, $B_x = 0$, $b_0 = 0$,
$B_h = -1$, and $c = 1$, Assumption 1 (`SatisfiesHAndBetaBounds`, without $0 \leq h$) holds and
the third-level worst-case value is $1$ (attained at $h = -1$), yet the unshifted LP (5) is
feasible with objective $0 < 1$. -/
theorem unshifted_eq5_fails_negative_h_counterexample :
    let Xcal : Set (Unit → ℝ) := {0}; let G : (Unit → ℝ) → ℝ := fun _ ↦ 0
    let A : Matrix Unit Unit ℝ := 0; let b : Unit → ℝ := 0
    let B : Matrix Unit Unit ℝ := 1; let Bx : Matrix Unit Unit ℝ := 0
    let b0 : Unit → ℝ := 0; let Bh : Matrix Unit Unit ℝ := -1; let c : Unit → ℝ := fun _ ↦ 1
    let AΩ : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ r ↦ match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
    let BΩ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let bΩ : Fin 2 → ℝ := fun r ↦ match r with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
    let hMinus : Unit → ℝ := fun _ ↦ -1; let hPlus : Unit → ℝ := 0
    let βMinus : Unit → ℝ := fun _ ↦ 1; let βPlus : Unit → ℝ := fun _ ↦ 1
    let x : Unit → ℝ := 0; let y : Unit → ℝ := 0; let uΩ : Fin 2 → ℝ := 0
    let uβPlus : Unit → ℝ := 0; let uβMinus : Unit → ℝ := 0
    let env1 : Matrix Unit Unit ℝ := 0; let env2 : Matrix Unit Unit ℝ := 0
    let env3 : Matrix Unit Unit ℝ := 0; let env4 : Matrix Unit Unit ℝ := 0
    (∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ -1 ≤ h () ∧ h () ≤ 0) ∧
      IsCompact (ambiguityPolytope AΩ BΩ bΩ) ∧
      SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus ∧
      (⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
        ⨅ yP ∈ {yP : Unit → ℝ | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yP},
          ((c ⬝ᵥ yP : ℝ) : EReal)) = ((1 : ℝ) : EReal) ∧
      IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 = 0 ∧
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 < 1 := by
  intro Xcal G A b B Bx b0 Bh c AΩ BΩ bΩ hMinus hPlus βMinus βPlus
    x y uΩ uβPlus uβMinus env1 env2 env3 env4
  have hΩ_iff : ∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ -1 ≤ h () ∧ h () ≤ 0 := by
    rw [show bΩ = fun r ↦ match r with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => -(-1 : ℝ) from
      funext fun r ↦ by fin_cases r <;> simp [bΩ]]
    exact mem_unitIntervalAmbiguityPolytope_iff (-1) 0
  have hΩ_comp : IsCompact (ambiguityPolytope AΩ BΩ bΩ) :=
    (show ambiguityPolytope AΩ BΩ bΩ = Set.pi Set.univ fun _ : Unit ↦ Set.Icc (-1 : ℝ) 0 from by
      ext h'; rw [hΩ_iff, Set.mem_univ_pi]; simp only [Set.mem_Icc, Unique.forall_iff]) ▸
      isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hPrimal_iff : ∀ (x0 h' yP : Unit → ℝ),
      IsThirdLevelPrimalFeasible A b B Bx Bh b0 x0 h' yP ↔ -h' () ≤ yP () := fun x0 h' yP ↦ by
    rw [isThirdLevelPrimalFeasible_iff, Unique.forall_iff, Unique.forall_iff]
    simp [A, b, thirdLevelRhs_apply, Bx, Bh, b0, B, neg_mulVec, one_mulVec]
  have hAss :
      SatisfiesHAndBetaBounds Xcal A b B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus := by
    rw [satisfiesHAndBetaBounds_iff]
    refine ⟨fun h' hh' ↦ isBoxBounded_iff.mpr fun _ ↦ (hΩ_iff h').mp hh', fun x0 _ h' _ v hv ↦ ?_⟩
    refine ⟨0, fun _ ↦ 1, isThirdLevelDualFeasible_iff.mpr
      ⟨by ext _; simp [A, B, c], fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩,
      isBoxBounded_iff.mpr fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
    have hvyP := hv (fun _ ↦ -h' ()) ((hPrimal_iff x0 h' _).mpr le_rfl)
    have hcyP : c ⬝ᵥ (fun _ ↦ -h' ()) = -h' () := by simp [c, dotProduct]
    have hDual : thirdLevelDualObj b Bx Bh b0 x0 h' 0 (fun _ ↦ 1) = -h' () := by
      rw [thirdLevelDualObj_apply, thirdLevelRhs_def]
      simp [b, Bx, Bh, b0, dotProduct, neg_mulVec, one_mulVec]
    linarith
  have hWorst : (⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
      ⨅ yP ∈ {yP : Unit → ℝ | IsThirdLevelPrimalFeasible A b B Bx Bh b0 x h yP},
        ((c ⬝ᵥ yP : ℝ) : EReal)) = ((1 : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (le_iSup₂_of_le (fun _ ↦ (-1 : ℝ))
      ((hΩ_iff _).mpr ⟨le_rfl, by norm_num⟩) (le_iInf₂ fun yP hyP ↦ EReal.coe_le_coe_iff.mpr ?_))
    · obtain ⟨hlo, _⟩ := (hΩ_iff h).mp hh
      refine iInf₂_le_of_le (fun _ ↦ -h ()) ((hPrimal_iff x h _).mpr le_rfl)
        (EReal.coe_le_coe_iff.mpr (by simp [c, dotProduct]; linarith))
    · have hle := (hPrimal_iff x (fun _ ↦ -1) yP).mp hyP
      have hcyP : c ⬝ᵥ yP = yP () := by simp [c, dotProduct]
      linarith
  have hLP : IsSingleLevelMcCormickLPFeasible Xcal A b B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 :=
    isSingleLevelMcCormickLPFeasible_iff.mpr ⟨fun _ ↦ by simp [A, b],
      fun _ ↦ by simp [Bx, b0, B, y, uβPlus, uβMinus, hMinus, hPlus, env1, env2, env3, env4],
      ⟨fun _ ↦ le_rfl, fun _ ↦ by simp [uβMinus]⟩,
      fun _ ↦ by simp [AΩ, uΩ, βMinus, βPlus, env1, env2, env3, env4], fun _ ↦ by simp [BΩ, uΩ],
      fun _ _ ↦ by simp [Bh, env1, env2, env3, env4],
      fun _ _ ↦ by simp [env1, env2], fun _ _ ↦ by simp [env3, env4], rfl⟩
  have hObj : singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
      x y uβPlus uβMinus uΩ env1 env2 env3 env4 = 0 := by
    simp [singleLevelMcCormickObj, secondLevelMcCormickDualObj, G, βPlus, uβPlus,
      βMinus, uβMinus, bΩ, uΩ, c, y, hMinus, hPlus, env1, env2, env3, env4]
  exact ⟨hΩ_iff, hΩ_comp, hAss, hWorst, hLP, hObj, by linarith⟩

end Theorem1

/-! ### 4. Single-Level MIP Relaxation (`Prob: single_level_MIP_general`) and Theorem 2 -/

section Theorem2

variable {ιX I J k ιEta m' n l : Type*}

/-- Feasibility predicate for the single-level mixed-integer programming relaxation
(`Prob: single_level_MIP_general`, Eq. (8b)–(8k), `math_theory.tex:110-120`), combining the
single-level McCormick LP constraints on $A' y \geq b'$ with the binary integrality constraint
$(y_{n+1}, \dots, y_{n+l})^\top \in \{0, 1\}^l$ (`Constr: IP_constraint_general`). -/
def IsSingleLevelMIPFeasible [Fintype ιX] [Fintype I] [Fintype J] [Fintype k]
    [Fintype n] [Fintype l]
    (Xcal : Set (ιX → ℝ)) (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) (x : ιX → ℝ) (y : (n ⊕ l) → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) : Prop :=
  IsSingleLevelMcCormickLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
    IsBinaryVec (y ∘ Sum.inr)

lemma isSingleLevelMIPFeasible_iff [Fintype ιX] [Fintype I] [Fintype J] [Fintype k]
    [Fintype n] [Fintype l]
    {Xcal : Set (ιX → ℝ)} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ}
    {y : (n ⊕ l) → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      IsSingleLevelMcCormickLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
          hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
        IsBinaryVec (y ∘ Sum.inr) := by rfl

/-- Feasibility predicate for the fixed-binary single-level LP slice $\mathcal{X}(y')$
(`math_theory.tex:127`) obtained by fixing the binary block $(y_{n+1}, \dots, y_{n+l})^\top = y'$.
-/
def IsSingleLevelFixedBinaryLPFeasible [Fintype ιX] [Fintype I] [Fintype J] [Fintype k]
    [Fintype n] [Fintype l]
    (Xcal : Set (ιX → ℝ)) (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) (y' : l → ℝ) (x : ιX → ℝ) (y : (n ⊕ l) → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) : Prop :=
  IsSingleLevelMcCormickLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
    y ∘ Sum.inr = y'

lemma isSingleLevelFixedBinaryLPFeasible_iff [Fintype ιX] [Fintype I] [Fintype J] [Fintype k]
    [Fintype n] [Fintype l]
    {Xcal : Set (ιX → ℝ)} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {y' : l → ℝ} {x : ιX → ℝ}
    {y : (n ⊕ l) → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelFixedBinaryLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus y' x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      IsSingleLevelMcCormickLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
          hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
        y ∘ Sum.inr = y' := by rfl

/-- Replacing the binary constraint by the linear inequality system $A_f y \geq b_f(y')$ via
`Matrix.fromRows A' (binaryFixingMatrix n l)` and `Sum.elim b' (binaryFixingRhs y')` characterizes
the fixed-binary LP slice $\mathcal{X}(y')$ (`math_theory.tex:21,30,126-127`). -/
theorem isSingleLevelFixedBinaryLPFeasible_iff_fromRows_binaryFixing
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype n] [Fintype l] [DecidableEq l]
    (Xcal : Set (ιX → ℝ)) (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (AΩ : Matrix I k ℝ) (BΩ : Matrix ιEta k ℝ)
    (hMinus hPlus : I → ℝ) (βMinus βPlus : J → ℝ) (y' : l → ℝ) (x : ιX → ℝ) (y : (n ⊕ l) → ℝ)
    (uβPlus uβMinus : J → ℝ) (uΩ : k → ℝ) (env1 env2 env3 env4 : Matrix I J ℝ) :
    IsSingleLevelFixedBinaryLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus y' x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      IsSingleLevelMcCormickLPFeasible Xcal
        (Matrix.fromRows A' (binaryFixingMatrix n l))
        (Sum.elim b' (binaryFixingRhs y')) B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  have hRow :
      (∀ i : m' ⊕ (l ⊕ l), Sum.elim b' (binaryFixingRhs y') i ≤
        (Matrix.fromRows A' (binaryFixingMatrix n l) *ᵥ y) i) ↔
        (∀ i : m', b' i ≤ (A' *ᵥ y) i) ∧ y ∘ Sum.inr = y' := by
    rw [← isUnrestrictedIneqPrimalFeasible_iff, isUnrestrictedIneqPrimalFeasible_fromRows_iff,
      isUnrestrictedIneqPrimalFeasible_binaryFixing_iff, isUnrestrictedIneqPrimalFeasible_iff]
  simp only [isSingleLevelFixedBinaryLPFeasible_iff, isSingleLevelMcCormickLPFeasible_iff]
  rw [hRow]; tauto

/-- The single-level MIP feasible set (8) decomposes as the union of the fixed-binary single-level
LP slices $\mathcal{X}(y')$ over all binary assignments $y' \in \{0, 1\}^l$
(`math_theory.tex:126-137`). -/
theorem isSingleLevelMIPFeasible_iff_exists_fixedBinary
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype n] [Fintype l]
    {Xcal : Set (ιX → ℝ)} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ} {AΩ : Matrix I k ℝ}
    {BΩ : Matrix ιEta k ℝ} {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ}
    {y : (n ⊕ l) → ℝ} {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ} :
    IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ↔
      ∃ y' : l → ℝ, IsBinaryVec y' ∧
        IsSingleLevelFixedBinaryLPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
          hMinus hPlus βMinus βPlus y' x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
  simp only [isSingleLevelMIPFeasible_iff, isSingleLevelFixedBinaryLPFeasible_iff]
  exact ⟨fun ⟨hLP, hbin⟩ ↦ ⟨y ∘ Sum.inr, hbin, hLP, rfl⟩,
    fun ⟨_, hbin, hLP, rfl⟩ ↦ ⟨hLP, hbin⟩⟩

/-- For any binary vector $y' \in \{0, 1\}^l$, membership in the fixed-binary third-level slice
$\mathcal{Y}(x, h, y')$ (`weaklyConnectedFixedSlice`) is equivalent to third-level LP primal
feasibility (`IsThirdLevelPrimalFeasible`) with the block-row matrix
$A^\top = ((A')^\top, A_f^\top)$ and right-hand side $b^\top = ((b')^\top, b_f(y')^\top)$
(`math_theory.tex:21-30,131-133`). -/
theorem mem_weaklyConnectedFixedSlice_iff_isThirdLevelPrimalFeasible
    [Fintype ιX] [Fintype I] [Fintype n] [Fintype l] [DecidableEq l]
    {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ} {B : Matrix J (n ⊕ l) ℝ}
    {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {x : ιX → ℝ} {h : I → ℝ} {y' : l → ℝ} (hy' : IsBinaryVec y') {y : (n ⊕ l) → ℝ} :
    y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y' ↔
      IsThirdLevelPrimalFeasible
        (Matrix.fromRows A' (binaryFixingMatrix n l))
        (Sum.elim b' (binaryFixingRhs y')) B Bx Bh b0 x h y := by
  rw [mem_weaklyConnectedFixedSlice_iff, mem_weaklyConnectedSet_iff,
    isWeaklyConnectedThirdLevel_iff, isThirdLevelPrimalFeasible_iff,
    ← isUnrestrictedIneqPrimalFeasible_iff (A := Matrix.fromRows A' (binaryFixingMatrix n l)),
    isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    isUnrestrictedIneqPrimalFeasible_binaryFixing_iff, isUnrestrictedIneqPrimalFeasible_iff]
  refine ⟨fun ⟨⟨_, hA', hB⟩, heq⟩ ↦ ⟨⟨hA', heq⟩, hB⟩, fun ⟨⟨hA', heq⟩, hB⟩ ↦ ?_⟩
  rw [heq]; exact ⟨⟨hy', hA', hB⟩, rfl⟩

/-- **Theorem 2 (`Thm: single_level_MIP_general`, `math_theory.tex:104-141`)**:
Under the nonnegativity normalization $h \geq 0$ (`math_theory.tex:77,80`), for any feasible
solution $(x, y, u_\beta^+, u_\beta^-, u_\Omega, \mathrm{env}^1, \mathrm{env}^2, \mathrm{env}^3,
\mathrm{env}^4)$ of the single-level MIP (8) whose binary slice $y' = y \circ \mathrm{Sum.inr}$
satisfies Assumption 1 (`SatisfiesHAndBetaBounds`), and for every $h \in \Omega$, the single-level
MIP objective upper-bounds $G(x) + v$ for any lower bound $v$ on the fixed-slice third-level LP
$\min_{y_{\mathrm{primal}} \in \mathcal{Y}(x, h, y')} c^\top y_{\mathrm{primal}}$, and a fortiori
for any lower bound $v$ on the adjustable mixed-integer third-level problem
$\min_{y_{\mathrm{primal}} \in \mathcal{Y}(x, h)} c^\top y_{\mathrm{primal}}$. -/
theorem thm_single_level_MIP_general
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m']
    [Fintype n] [Fintype l] [DecidableEq l]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ}
    {B : Matrix J (n ⊕ l) ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {c : (n ⊕ l) → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : (n ⊕ l) → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ}
    (hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix n l))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i)
    {h : I → ℝ} (hh : h ∈ ambiguityPolytope AΩ BΩ bΩ) {v : ℝ} :
    ((∀ yPrimal ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h (y ∘ Sum.inr),
        v ≤ c ⬝ᵥ yPrimal) →
      G x + v ≤ singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4) ∧
      ((∀ yPrimal ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, v ≤ c ⬝ᵥ yPrimal) →
        G x + v ≤ singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
          x y uβPlus uβMinus uΩ env1 env2 env3 env4) := by
  rw [isSingleLevelMIPFeasible_iff] at hMIP
  have hLP :
      IsSingleLevelMcCormickLPFeasible Xcal
        (Matrix.fromRows A' (binaryFixingMatrix n l))
        (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr))) B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 :=
    (isSingleLevelFixedBinaryLPFeasible_iff_fromRows_binaryFixing
      Xcal A' b' B Bx Bh b0 AΩ BΩ hMinus hPlus βMinus βPlus
      (y ∘ Sum.inr) x y uβPlus uβMinus uΩ env1 env2 env3 env4).mp
      (isSingleLevelFixedBinaryLPFeasible_iff.mpr ⟨hMIP.1, rfl⟩)
  have hSliceBound :
      (∀ yPrimal ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h (y ∘ Sum.inr),
        v ≤ c ⬝ᵥ yPrimal) →
        G x + v ≤ singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
          x y uβPlus uβMinus uΩ env1 env2 env3 env4 := fun hvSlice ↦
    thm_linear_single_level_approximation_general hAss hhNonneg hLP hh fun yPrimal hyPrimal ↦
      hvSlice yPrimal
        ((mem_weaklyConnectedFixedSlice_iff_isThirdLevelPrimalFeasible hMIP.2).mpr hyPrimal)
  exact ⟨hSliceBound, fun hvFull ↦ hSliceBound fun yPrimal hySlice ↦
    hvFull yPrimal (mem_weaklyConnectedFixedSlice_iff.mp hySlice).1⟩

/-- Extended-real worst-case inner value upper bound from Theorem 2 without extra slice
nonemptiness or lower-boundedness assumptions, under the nonnegativity normalization $h \geq 0$
(`math_theory.tex:7-9,77,80,104-141`). -/
theorem triLevelWorstCaseValue_le_singleLevelMcCormickObj
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m']
    [Fintype n] [Fintype l] [DecidableEq l]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ}
    {B : Matrix J (n ⊕ l) ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {c : (n ⊕ l) → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : (n ⊕ l) → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ}
    (hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix n l))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i) :
    (G x : EReal) + triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x ≤
      (singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 : EReal) := by
  let S : ℝ := singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
    x y uβPlus uβMinus uΩ env1 env2 env3 env4
  have hSup : triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x ≤ ((S - G x : ℝ) : EReal) := by
    rw [triLevelWorstCaseValue_apply]
    refine iSup₂_le fun h hh ↦ ?_
    have hSliceLe :
        (⨅ yP ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, ((c ⬝ᵥ yP : ℝ) : EReal)) ≤
          ⨅ yP ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h (y ∘ Sum.inr),
            ((c ⬝ᵥ yP : ℝ) : EReal) :=
      le_iInf₂ fun yP hyP ↦ iInf₂_le yP (mem_weaklyConnectedFixedSlice_iff.mp hyP).1
    refine le_trans hSliceLe (iInf_coe_le_of_lowerBound_imp _ _ (S - G x) fun v hv ↦ ?_)
    have hThm := (thm_single_level_MIP_general (G := G) (v := v) hMIP hAss hhNonneg hh).1 hv
    dsimp only [S]; linarith
  refine (add_le_add le_rfl hSup).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- Tri-level robust optimization upper bound (`Prob: entire_adjustable_RO`, Eq. (2)):
every feasible solution of the single-level MIP (8) whose binary slice satisfies Assumption 1
gives an upper bound on `triLevelRobustOptValue` in `EReal` without extra slice nonemptiness or
boundedness assumptions, under $h \geq 0$ (`math_theory.tex:7-9,77,80,104-141`). -/
theorem triLevelRobustOptValue_le_singleLevelMcCormickObj
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m']
    [Fintype n] [Fintype l] [DecidableEq l]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ}
    {B : Matrix J (n ⊕ l) ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {c : (n ⊕ l) → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : (n ⊕ l) → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ}
    (hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix n l))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    (hhNonneg : ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ i : I, 0 ≤ h i) :
    triLevelRobustOptValue Xcal G A' b' B Bx Bh b0 c AΩ BΩ bΩ ≤
      (singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 : EReal) := by
  have hx : x ∈ Xcal := (isSingleLevelMIPFeasible_iff.mp hMIP).1.2.2.2.2.2.2.2.2
  have hBound := triLevelWorstCaseValue_le_singleLevelMcCormickObj (G := G) hMIP hAss hhNonneg
  rw [triLevelRobustOptValue_apply]
  exact iInf₂_le_of_le x hx hBound

/-- **Coordinate-shifted Theorem 2 (`math_theory.tex:80`)**: for arbitrary signed $h \in \Omega$
with binary slice satisfying Assumption 1 (`SatisfiesHAndBetaBounds`) and no $h \geq 0$ hypothesis,
shifting $h \mapsto h - h^-$, $b_0 \mapsto b_0 + B_h^\top h^-$,
$b_\Omega \mapsto b_\Omega - A_\Omega^\top h^-$, $h^- \mapsto 0$, and $h^+ \mapsto h^+ - h^-$
reduces to `thm_single_level_MIP_general`. -/
theorem thm_single_level_MIP_general_shifted
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m']
    [Fintype n] [Fintype l] [DecidableEq l]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ}
    {B : Matrix J (n ⊕ l) ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {c : (n ⊕ l) → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : (n ⊕ l) → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ}
    (hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) AΩ BΩ
      0 (hPlus - hMinus) βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix n l))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus)
    {h : I → ℝ} (hh : h ∈ ambiguityPolytope AΩ BΩ bΩ) {v : ℝ} :
    ((∀ yPrimal ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h (y ∘ Sum.inr),
        v ≤ c ⬝ᵥ yPrimal) →
      G x + v ≤ singleLevelMcCormickObj G βMinus βPlus (bΩ - AΩᵀ *ᵥ hMinus) c 0 (hPlus - hMinus)
        x y uβPlus uβMinus uΩ env1 env2 env3 env4) ∧
      ((∀ yPrimal ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, v ≤ c ⬝ᵥ yPrimal) →
        G x + v ≤ singleLevelMcCormickObj G βMinus βPlus (bΩ - AΩᵀ *ᵥ hMinus) c
          0 (hPlus - hMinus) x y uβPlus uβMinus uΩ env1 env2 env3 env4) := by
  obtain ⟨hAssShift, hhNonnegShift⟩ := satisfiesHAndBetaBounds_shifted hAss
  have hhShift : h - hMinus ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus) := by
    rw [mem_shiftedAmbiguityPolytope_iff, sub_add_cancel]; exact hh
  have hSetEq := weaklyConnectedSet_shifted A' b' B Bx Bh b0 hMinus x h
  have hSliceEq :
      weaklyConnectedFixedSlice A' b' B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) x (h - hMinus) (y ∘ Sum.inr) =
        weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h (y ∘ Sum.inr) := by
    ext yP; simp only [mem_weaklyConnectedFixedSlice_iff, hSetEq]
  have hThm :=
    thm_single_level_MIP_general (G := G) (v := v) hMIP hAssShift hhNonnegShift hhShift
  rw [hSliceEq, hSetEq] at hThm; exact hThm

/-- **Coordinate-shifted `EReal` tri-level RO bound (`math_theory.tex:80`)**: for arbitrary signed
$h \in \Omega$ with no $h \geq 0$ hypothesis, the shifted single-level MIP (8) upper-bounds the
original `triLevelRobustOptValue` in `EReal`. -/
theorem triLevelRobustOptValue_le_singleLevelMcCormickObj_shifted
    [Fintype ιX] [Fintype I] [Fintype J] [Fintype k] [Fintype ιEta] [Fintype m']
    [Fintype n] [Fintype l] [DecidableEq l]
    {Xcal : Set (ιX → ℝ)} {G : (ιX → ℝ) → ℝ} {A' : Matrix m' (n ⊕ l) ℝ} {b' : m' → ℝ}
    {B : Matrix J (n ⊕ l) ℝ} {Bx : Matrix J ιX ℝ} {Bh : Matrix I J ℝ} {b0 : J → ℝ}
    {c : (n ⊕ l) → ℝ} {AΩ : Matrix I k ℝ} {BΩ : Matrix ιEta k ℝ} {bΩ : k → ℝ}
    {hMinus hPlus : I → ℝ} {βMinus βPlus : J → ℝ} {x : ιX → ℝ} {y : (n ⊕ l) → ℝ}
    {uβPlus uβMinus : J → ℝ} {uΩ : k → ℝ} {env1 env2 env3 env4 : Matrix I J ℝ}
    (hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh (b0 + Bhᵀ *ᵥ hMinus) AΩ BΩ
      0 (hPlus - hMinus) βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix n l))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus) :
    triLevelRobustOptValue Xcal G A' b' B Bx Bh b0 c AΩ BΩ bΩ ≤
      (singleLevelMcCormickObj G βMinus βPlus (bΩ - AΩᵀ *ᵥ hMinus) c 0 (hPlus - hMinus)
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 : EReal) := by
  obtain ⟨hAssShift, hhNonnegShift⟩ := satisfiesHAndBetaBounds_shifted hAss
  have hBound := triLevelRobustOptValue_le_singleLevelMcCormickObj (G := G)
    hMIP hAssShift hhNonnegShift
  refine le_trans ?_ hBound
  rw [triLevelRobustOptValue_apply, triLevelRobustOptValue_apply]
  refine le_iInf₂ fun x0 hx0 ↦ iInf₂_le_of_le x0 hx0 (add_le_add le_rfl ?_)
  rw [triLevelWorstCaseValue_apply, triLevelWorstCaseValue_apply]
  refine iSup₂_le fun h hh ↦ ?_
  have hhShift : h - hMinus ∈ ambiguityPolytope AΩ BΩ (bΩ - AΩᵀ *ᵥ hMinus) := by
    rw [mem_shiftedAmbiguityPolytope_iff, sub_add_cancel]; exact hh
  refine le_iSup₂_of_le (h - hMinus) hhShift ?_
  rw [weaklyConnectedSet_shifted]

/-- The max-min inequality $(*)$ in the proof of Theorem 2 (`math_theory.tex:139-140`):
swapping $\max_{h \in \Omega}$ and $\min_{y' \in \{0, 1\}^l}$ satisfies
$\sup_{h \in \Omega} \inf_{y' \in \{0, 1\}^l} \Phi(h, y') \leq
\inf_{y' \in \{0, 1\}^l} \sup_{h \in \Omega} \Phi(h, y')$. -/
theorem max_min_binarySlice_le_min_max {β : Type*} [CompleteLattice β]
    (Ω : Set (I → ℝ)) (Φ : (I → ℝ) → (l → ℝ) → β) :
    (⨆ h ∈ Ω, ⨅ y' ∈ {y' : l → ℝ | IsBinaryVec y'}, Φ h y') ≤
      ⨅ y' ∈ {y' : l → ℝ | IsBinaryVec y'}, ⨆ h ∈ Ω, Φ h y' :=
  Optimization.iSup_iInf_le_iInf_iSup {y' : l → ℝ | IsBinaryVec y'} Ω (fun y' h ↦ Φ h y')

/-- Infimum decomposition over fixed-binary slices (`math_theory.tex:140`): for any $x$ and $h$,
$\inf_{y' \in \{0, 1\}^l} \inf_{y \in \mathcal{Y}(x, h, y')} c^\top y =
\inf_{y \in \mathcal{Y}(x, h)} c^\top y$ in `EReal`. -/
theorem iInf_binarySlice_eq_iInf_weaklyConnectedSet
    [Fintype ιX] [Fintype I] [Fintype n] [Fintype l]
    (A' : Matrix m' (n ⊕ l) ℝ) (b' : m' → ℝ) (B : Matrix J (n ⊕ l) ℝ)
    (Bx : Matrix J ιX ℝ) (Bh : Matrix I J ℝ) (b0 : J → ℝ) (c : (n ⊕ l) → ℝ)
    (x : ιX → ℝ) (h : I → ℝ) :
    (⨅ y' ∈ {y' : l → ℝ | IsBinaryVec y'},
      ⨅ y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y', ((c ⬝ᵥ y : ℝ) : EReal)) =
      ⨅ y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h, ((c ⬝ᵥ y : ℝ) : EReal) := by
  refine le_antisymm (le_iInf₂ fun y hy ↦ ?_) (le_iInf₂ fun y' _ ↦ le_iInf₂ fun y hySlice ↦ ?_)
  · rw [weaklyConnectedSet_eq_biUnion_fixedSlice] at hy
    simp only [Set.mem_iUnion] at hy
    rcases hy with ⟨y', hy', hySlice⟩
    exact iInf₂_le_of_le y' hy' (iInf₂_le y hySlice)
  · exact iInf₂_le y (mem_weaklyConnectedFixedSlice_iff.mp hySlice).1

/-- Convexified minimax equality (`math_theory.tex:143-147`): when the binary domain is relaxed to
a convex subset $Y' \subseteq \mathbb{R}^l$ (such as $[0, 1]^l$) and $\Omega \subseteq
\mathbb{R}^I$ is nonempty, convex, and compact, any separately continuous kernel $f_x(y', h)$ that
is convex in $y'$ on $Y'$ and concave in $h$ on $\Omega$ satisfies strong minimax equality in
`EReal`. -/
theorem convexified_binarySlice_minimax_eq
    {Y' : Set (l → ℝ)} {Ω : Set (I → ℝ)} {fx : (l → ℝ) → (I → ℝ) → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω) (hΩ_comp : IsCompact Ω)
    (hcont_y' : ∀ h ∈ Ω, ContinuousOn (fun y' ↦ fx y' h) Y')
    (hconv : ∀ h ∈ Ω, ConvexOn ℝ Y' (fun y' ↦ fx y' h))
    (hcont_h : ∀ y' ∈ Y', ContinuousOn (fun h ↦ fx y' h) Ω)
    (hconc : ∀ y' ∈ Y', ConcaveOn ℝ Ω (fun h ↦ fx y' h)) :
    (⨆ h ∈ Ω, ⨅ y' ∈ Y', (fx y' h : EReal)) =
      ⨅ y' ∈ Y', ⨆ h ∈ Ω, (fx y' h : EReal) :=
  Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hΩ_ne hΩ_conv hΩ_comp hcont_y' hconv hcont_h hconc

/-- Counterexample showing that inequality $(*)$ in the proof of Theorem 2
(`math_theory.tex:140,147`) can be strict on the discrete non-convex binary set $\{0, 1\}$:
for $\{0, 1\} = \{y' : \mathbb{R} \mid \mathrm{IsBinary}\,y'\}$ and $\Omega = [0, 1]$, the kernel
$f(h, y') = \max(h - y', (1 - h) - (1 - y'))$ is convex in $y'$ on $\mathbb{R}$ and affine in
$h$ on $[0, 1]$ for each $y' \in \{0, 1\}$, yet
$\max_{h \in [0, 1]} \min_{y' \in \{0, 1\}} f(h, y') = 1/2 < 1 =
\min_{y' \in \{0, 1\}} \max_{h \in [0, 1]} f(h, y')$. -/
theorem discrete_binary_minimax_gap_counterexample :
    let Bset : Set ℝ := {y' : ℝ | IsBinary y'}
    let Ω : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ → ℝ := fun h y' ↦ max (h - y') ((1 - h) - (1 - y'))
    (⨆ h ∈ Ω, ⨅ y' ∈ Bset, (f h y' : EReal)) = ((1 / 2 : ℝ) : EReal) ∧
      (⨅ y' ∈ Bset, ⨆ h ∈ Ω, (f h y' : EReal)) = ((1 : ℝ) : EReal) ∧
      (⨆ h ∈ Ω, ⨅ y' ∈ Bset, (f h y' : EReal)) <
        (⨅ y' ∈ Bset, ⨆ h ∈ Ω, (f h y' : EReal)) := by
  intro Bset Ω f
  have h0 : (0 : ℝ) ∈ Bset := Or.inl rfl; have h1 : (1 : ℝ) ∈ Bset := Or.inr rfl
  have hMaxMin : (⨆ h ∈ Ω, ⨅ y' ∈ Bset, (f h y' : EReal)) = ((1 / 2 : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (le_iSup₂_of_le (1 / 2 : ℝ)
      ⟨by norm_num, by norm_num⟩ (le_iInf₂ fun y' hy' ↦ EReal.coe_le_coe_iff.mpr ?_))
    · by_cases hhalf : h ≤ 1 / 2
      · exact iInf₂_le_of_le 0 h0 (EReal.coe_le_coe_iff.mpr
          (max_le (by linarith [hh.1]) (by linarith [hh.1])))
      · exact iInf₂_le_of_le 1 h1 (EReal.coe_le_coe_iff.mpr
          (max_le (by linarith [hh.2]) (by linarith [hh.2])))
    · rcases hy' with rfl | rfl <;>
        [exact le_max_of_le_left (by norm_num); exact le_max_of_le_right (by norm_num)]
  have hMinMax : (⨅ y' ∈ Bset, ⨆ h ∈ Ω, (f h y' : EReal)) = ((1 : ℝ) : EReal) := by
    refine le_antisymm (iInf₂_le_of_le 0 h0 (iSup₂_le fun h hh ↦ EReal.coe_le_coe_iff.mpr
      (max_le (by linarith [hh.2]) (by linarith [hh.1]))))
      (le_iInf₂ fun y' hy' ↦ ?_)
    rcases hy' with rfl | rfl
    · exact le_iSup₂_of_le (1 : ℝ) ⟨by norm_num, le_rfl⟩
        (EReal.coe_le_coe_iff.mpr (le_max_of_le_left (by norm_num)))
    · exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, by norm_num⟩
        (EReal.coe_le_coe_iff.mpr (le_max_of_le_right (by norm_num)))
  exact ⟨hMaxMin, hMinMax, by rw [hMaxMin, hMinMax]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)⟩

/-- Counterexample realizing the strict $1/2 < 1$ discrete minimax gap in inequality $(*)$
(`math_theory.tex:140,147`) on a genuine weakly connected mixed-integer linear program
(`weaklyConnectedSet`, `weaklyConnectedFixedSlice`) with one continuous variable $y_0$, one
binary variable $y_1 \in \{0, 1\}$, ambiguity polytope $\Omega = [0, 1]$, objective $c = (1, 0)$,
and third-level constraints $y_0 \geq h - y_1$ and $y_0 \geq (1 - h) - (1 - y_1)$:
`triLevelWorstCaseValue` equals $1/2 < 1$, whereas swapping the binary minimum outside the
uncertainty supremum yields $1$. -/
theorem weaklyConnected_discrete_minimax_gap_counterexample :
    let A' : Matrix Empty (Unit ⊕ Unit) ℝ := 0; let b' : Empty → ℝ := 0
    let B : Matrix (Fin 2) (Unit ⊕ Unit) ℝ := Matrix.of fun j col ↦ match j, col with
      | ⟨0, _⟩, _ => 1
      | ⟨1, _⟩, Sum.inl _ => 1
      | ⟨1, _⟩, Sum.inr _ => -1
    let Bx : Matrix (Fin 2) Unit ℝ := 0
    let Bh : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
    let b0 : Fin 2 → ℝ := 0; let x : Unit → ℝ := 0
    let c : (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let AΩ : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ r ↦ match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
    let BΩ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let bΩ : Fin 2 → ℝ := fun r ↦ match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 0
    (∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ 0 ≤ h () ∧ h () ≤ 1) ∧
      triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x = ((1 / 2 : ℝ) : EReal) ∧
      (⨅ y' ∈ {y' : Unit → ℝ | IsBinaryVec y'},
        ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
          ⨅ y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y',
            ((c ⬝ᵥ y : ℝ) : EReal)) = ((1 : ℝ) : EReal) ∧
      triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x <
        ⨅ y' ∈ {y' : Unit → ℝ | IsBinaryVec y'},
          ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
            ⨅ y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y',
              ((c ⬝ᵥ y : ℝ) : EReal) := by
  intro A' b' B Bx Bh b0 x c AΩ BΩ bΩ
  have hΩ_iff : ∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ 0 ≤ h () ∧ h () ≤ 1 := by
    rw [show bΩ = fun r ↦ match r with | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => -(0 : ℝ) from
      funext fun r ↦ by fin_cases r <;> simp [bΩ]]
    exact mem_unitIntervalAmbiguityPolytope_iff 0 1
  have hcy : ∀ y : (Unit ⊕ Unit) → ℝ, c ⬝ᵥ y = y (Sum.inl ()) := fun y ↦ by simp [c, dotProduct]
  have hMemSet : ∀ (h : Unit → ℝ) (y : (Unit ⊕ Unit) → ℝ),
      y ∈ weaklyConnectedSet A' b' B Bx Bh b0 x h ↔
        (y (Sum.inr ()) = 0 ∨ y (Sum.inr ()) = 1) ∧
          h () ≤ y (Sum.inl ()) + y (Sum.inr ()) ∧ -h () ≤ y (Sum.inl ()) - y (Sum.inr ()) := by
    intro h y
    rw [mem_weaklyConnectedSet_iff, isWeaklyConnectedThirdLevel_iff, isBinaryVec_iff,
      Unique.forall_iff, isBinary_iff, IsEmpty.forall_iff, Fin.forall_fin_two]
    simp only [true_and, thirdLevelRhs_apply, Bx, Pi.zero_apply, b0, Bh, B, mulVec,
      dotProduct, Matrix.zero_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, transpose_apply, of_apply, PUnit.default_eq_unit, zero_mul, one_mul,
      neg_mul, zero_add, add_zero]
    exact ⟨fun ⟨hb, h0, h1⟩ ↦ ⟨hb, h0, by linarith [h1]⟩,
      fun ⟨hb, h0, h1⟩ ↦ ⟨hb, h0, by linarith [h1]⟩⟩
  have hMaxMin :
      triLevelWorstCaseValue A' b' B Bx Bh b0 c AΩ BΩ bΩ x = ((1 / 2 : ℝ) : EReal) := by
    rw [triLevelWorstCaseValue_apply]
    refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (le_iSup₂_of_le (fun _ ↦ (1 / 2 : ℝ))
      ((hΩ_iff _).mpr ⟨by norm_num, by norm_num⟩)
      (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_))
    · obtain ⟨hlo, hhi⟩ := (hΩ_iff h).mp hh
      by_cases hhalf : h () ≤ 1 / 2
      · exact iInf₂_le_of_le (Sum.elim (fun _ ↦ h ()) 0)
          ((hMemSet h _).mpr ⟨Or.inl rfl, by simp, by simp; linarith⟩)
          (EReal.coe_le_coe_iff.mpr (by rw [hcy]; simpa using hhalf))
      · exact iInf₂_le_of_le (Sum.elim (fun _ ↦ 1 - h ()) (fun _ ↦ 1))
          ((hMemSet h _).mpr ⟨Or.inr rfl, by simp; linarith, by simp⟩)
          (EReal.coe_le_coe_iff.mpr (by rw [hcy]; simp only [Sum.elim_inl]; linarith))
    · rw [hMemSet] at hy; rw [hcy]
      rcases hy with ⟨hy1 | hy1, h0, h1⟩ <;> [rw [hy1] at h0; rw [hy1] at h1] <;> linarith
  have hMinMax :
      (⨅ y' ∈ {y' : Unit → ℝ | IsBinaryVec y'},
        ⨆ h ∈ ambiguityPolytope AΩ BΩ bΩ,
          ⨅ y ∈ weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h y',
            ((c ⬝ᵥ y : ℝ) : EReal)) = ((1 : ℝ) : EReal) := by
    refine le_antisymm (iInf₂_le_of_le 0 (fun _ ↦ Or.inl rfl) (iSup₂_le fun h hh ↦ ?_))
      (le_iInf₂ fun y' hy' ↦ ?_)
    · obtain ⟨_, hhi⟩ := (hΩ_iff h).mp hh
      have hySlice : Sum.elim (fun _ ↦ h ()) (0 : Unit → ℝ) ∈
          weaklyConnectedFixedSlice A' b' B Bx Bh b0 x h 0 := by
        rw [mem_weaklyConnectedFixedSlice_iff, hMemSet]
        exact ⟨⟨Or.inl rfl, by simp, by simp; linarith⟩, by ext _; simp⟩
      exact iInf₂_le_of_le _ hySlice (EReal.coe_le_coe_iff.mpr (by rw [hcy]; simpa using hhi))
    · rcases hy' () with hy'0 | hy'1
      · refine le_iSup₂_of_le (fun _ ↦ (1 : ℝ)) ((hΩ_iff _).mpr ⟨zero_le_one, le_rfl⟩)
          (le_iInf₂ fun y hySlice ↦ EReal.coe_le_coe_iff.mpr ?_)
        rw [mem_weaklyConnectedFixedSlice_iff, hMemSet] at hySlice
        have hyInr : y (Sum.inr ()) = 0 := (congrFun hySlice.2 ()).trans hy'0
        rw [hcy]; linarith [hySlice.1.2.1, hyInr]
      · refine le_iSup₂_of_le (0 : Unit → ℝ) ((hΩ_iff _).mpr ⟨le_rfl, zero_le_one⟩)
          (le_iInf₂ fun y hySlice ↦ EReal.coe_le_coe_iff.mpr ?_)
        rw [mem_weaklyConnectedFixedSlice_iff, hMemSet] at hySlice
        have hyInr : y (Sum.inr ()) = 1 := (congrFun hySlice.2 ()).trans hy'1
        rw [hcy]; linarith [hySlice.1.2.2, hyInr, show (0 : Unit → ℝ) () = 0 from rfl]
  refine ⟨hΩ_iff, hMaxMin, hMinMax, ?_⟩
  rw [hMaxMin, hMinMax]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Unconditional non-degenerate joint witness for Section 2: a strictly positive-dimensional
instance ($\mathcal{X} = [0, 1]$, $\Omega = [1, 2]$, continuous $y_0 \geq 0$, binary $y_1 \in \{0,
1\}$) simultaneously inhabiting `ambiguityPolytope`, `IsSingleLevelMIPFeasible`,
`SatisfiesHAndBetaBounds`, and the single-level objective evaluation `singleLevelMcCormickObj = 5`
(with feasible primal/dual witnesses constructed inside the proof). -/
theorem nonvacuity_generalApproximation :
    let Xcal : Set (Unit → ℝ) := {x | 0 ≤ x () ∧ x () ≤ 1}
    let G : (Unit → ℝ) → ℝ := fun x ↦ x ()
    let A' : Matrix (Fin 1) (Unit ⊕ Unit) ℝ := Matrix.of fun _ j ↦ match j with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    let b' : Fin 1 → ℝ := 0
    let B : Matrix Unit (Unit ⊕ Unit) ℝ := Matrix.of fun _ j ↦ match j with
      | Sum.inl _ => 1
      | Sum.inr _ => 1
    let Bx : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ -1
    let Bh : Matrix Unit Unit ℝ := 1; let b0 : Unit → ℝ := 0
    let c : (Unit ⊕ Unit) → ℝ := fun j ↦ match j with
      | Sum.inl _ => 2
      | Sum.inr _ => 3
    let AΩ : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ r ↦ match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -1
    let BΩ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let bΩ : Fin 2 → ℝ := fun r ↦ match r with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => -1
    let hMinus : Unit → ℝ := fun _ ↦ 1; let hPlus : Unit → ℝ := fun _ ↦ 2
    let βMinus : Unit → ℝ := fun _ ↦ 2; let βPlus : Unit → ℝ := fun _ ↦ 2
    let x : Unit → ℝ := fun _ ↦ 1
    let y : (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let uβPlus : Unit → ℝ := 0; let uβMinus : Unit → ℝ := 0
    let uΩ : Fin 2 → ℝ := fun r ↦ match r with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 0
    let env1 : Matrix Unit Unit ℝ := 0; let env2 : Matrix Unit Unit ℝ := 0
    let env3 : Matrix Unit Unit ℝ := 0; let env4 : Matrix Unit Unit ℝ := 1
    (∀ h : Unit → ℝ, h ∈ ambiguityPolytope AΩ BΩ bΩ ↔ 1 ≤ h () ∧ h () ≤ 2) ∧
      IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
        hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 ∧
      SatisfiesHAndBetaBounds Xcal
        (Matrix.fromRows A' (binaryFixingMatrix Unit Unit))
        (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
        B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus ∧
      singleLevelMcCormickObj G βMinus βPlus bΩ c hMinus hPlus
        x y uβPlus uβMinus uΩ env1 env2 env3 env4 = 5 := by
  intro Xcal G A' b' B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus
    x y uβPlus uβMinus uΩ env1 env2 env3 env4
  have hΩ_iff := mem_unitIntervalAmbiguityPolytope_iff 1 2
  have hMIP : IsSingleLevelMIPFeasible Xcal A' b' B Bx Bh b0 AΩ BΩ
      hMinus hPlus βMinus βPlus x y uβPlus uβMinus uΩ env1 env2 env3 env4 := by
    rw [isSingleLevelMIPFeasible_iff, isSingleLevelMcCormickLPFeasible_iff]
    refine ⟨⟨fun _ ↦ by simp [A', b', y, mulVec, dotProduct],
      fun _ ↦ by simp [Bx, b0, B, x, y, uβPlus, uβMinus, hMinus, hPlus, env1, env2, env3, env4,
        mulVec, dotProduct],
      ⟨fun _ ↦ le_rfl, fun _ ↦ by simp [uβMinus]⟩,
      fun _ ↦ by simp [AΩ, uΩ, βMinus, βPlus, env1, env2, env3, env4, mulVec, dotProduct],
      fun r ↦ by fin_cases r <;> simp [BΩ, uΩ, mulVec, dotProduct],
      fun _ _ ↦ by simp [Bh, env1, env2, env3, env4],
      fun _ _ ↦ by simp [env1, env2], fun _ _ ↦ by simp [env3, env4],
      ⟨zero_le_one, le_rfl⟩⟩, fun _ ↦ Or.inl rfl⟩
  have hAss : SatisfiesHAndBetaBounds Xcal
      (Matrix.fromRows A' (binaryFixingMatrix Unit Unit))
      (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
      B Bx Bh b0 c AΩ BΩ bΩ hMinus hPlus βMinus βPlus := by
    rw [satisfiesHAndBetaBounds_iff]
    refine ⟨fun h hh ↦ isBoxBounded_iff.mpr fun _ ↦ (hΩ_iff h).mp hh, fun x0 hx0 h hh v hv ↦ ?_⟩
    let α0 : (Fin 1 ⊕ (Unit ⊕ Unit)) → ℝ :=
      Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    let β0 : Unit → ℝ := fun _ ↦ 2
    refine ⟨α0, β0, ?_, isBoxBounded_iff.mpr fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
    · rw [isThirdLevelDualFeasible_iff]
      refine ⟨?_, by rintro (_ | (_ | _)) <;> simp [α0], fun _ ↦ by simp [β0]⟩
      have hBf : (binaryFixingMatrix Unit Unit)ᵀ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) (0 : Unit → ℝ) =
          Sum.elim (0 : Unit → ℝ) (fun _ ↦ (1 : ℝ)) := by
        ext j; rcases j with j | j <;> simp [binaryFixingMatrix_def, mulVec, dotProduct]
      rw [show α0 = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (0 : Unit → ℝ)) from rfl,
        fromRows_transpose_mulVec, hBf]
      ext j; rcases j with j | j <;> simp [A', B, β0, c, mulVec, dotProduct]; norm_num
    · obtain ⟨hlo, _⟩ := (hΩ_iff h).mp hh
      let yP : (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ max 0 (-x0 () + h ())) 0
      have hyP : IsThirdLevelPrimalFeasible (Matrix.fromRows A' (binaryFixingMatrix Unit Unit))
          (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr))) B Bx Bh b0 x0 h yP := by
        rw [isThirdLevelPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible,
          isUnrestrictedIneqPrimalFeasible_fromRows_iff,
          isUnrestrictedIneqPrimalFeasible_fromRows_iff,
          isUnrestrictedIneqPrimalFeasible_binaryFixing_iff,
          isUnrestrictedIneqPrimalFeasible_iff, isUnrestrictedIneqPrimalFeasible_iff]
        refine ⟨⟨fun _ ↦ by simp [A', b', yP, mulVec, dotProduct], by ext _; simp [yP, y]⟩,
          fun _ ↦ ?_⟩
        rw [thirdLevelRhs_apply]
        simp only [Bx, Bh, b0, B, yP, mulVec, dotProduct, transpose_apply, of_apply,
          Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul, neg_mul,
          one_apply_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
        exact le_max_right _ _
      have hvyP := hv yP hyP
      have hcyP : c ⬝ᵥ yP = 2 * max 0 (-x0 () + h ()) := by simp [c, yP, dotProduct]
      have hDualVal : thirdLevelDualObj (Sum.elim b' (binaryFixingRhs (y ∘ Sum.inr)))
          Bx Bh b0 x0 h α0 β0 = 2 * (-x0 () + h ()) := by
        rw [thirdLevelDualObj_apply]
        simp only [thirdLevelRhs_def, Bx, Bh, b0, α0, β0, b', y, dotProduct, mulVec,
          Function.comp_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, binaryFixingRhs_inl,
          binaryFixingRhs_inr, of_apply, transpose_apply, one_apply_eq, Pi.zero_apply, Pi.add_apply]
        ring
      rw [hcyP, max_eq_right (by linarith [hx0.2, hlo])] at hvyP; linarith
  refine ⟨hΩ_iff, hMIP, hAss, ?_⟩
  simp [singleLevelMcCormickObj, secondLevelMcCormickDualObj, G, βPlus, uβPlus,
    βMinus, uβMinus, bΩ, uΩ, c, x, y, hMinus, hPlus, env1, env2, env3, env4, dotProduct]
  norm_num

end Theorem2

end Papers.arxiv_2302_13962
