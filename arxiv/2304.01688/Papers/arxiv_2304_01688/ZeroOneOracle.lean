module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.ObjectiveReformulation

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FinCases

/-!
# $\Gamma$-Counterparts for $0/1$ Indicator Functions, Approximation Transfer, and Lee--Kwon Pruning

Pseudo-linear threshold oracle reductions, $\alpha$-approximation preservation, and Lee--Kwon
subproblem-count reductions for `Papers.arxiv_2304_01688.gammaCounterpart`:

1. **Pseudo-linear $0/1$-function $\Gamma$-counterpart**: `pseudoLinCounterpart`,
   `gammaCounterpart_pseudoLin_eq`, and `sInf_gammaCounterpart_pseudoLin_eq`.
2. **Preservation of $\alpha$-approximability**: `IsAlphaApproxOn`, `pseudoLinSubObj`,
   `pseudoLinRobustObj`, `approxGammaCandidate`,
   `isAlphaApproxOn_gammaCounterpart_of_subproblems`,
   `pseudoLinRobustObj_approxGammaCandidate_le_mul_sInf`, and
   `isAlphaApproxOn_gammaCounterpart_pos`.
3. **Lee--Kwon subproblem-count reduction and pruning**:
   `gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices`, `card_leeKwonIndices_eq`,
   `gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices_gt_of_lt`,
   `erratum_redNumber_inner_pruning_counterexample`, and
   `erratum_redNumber_distinct_indices_counterexample`.
4. **Non-vacuity witness on `Fin 2`**: `fin2_approxGammaCandidate_witness`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`
(lines 1532--1602): `\label{Ass:GeneralLinear01}`, and `\label{Theo:RedNumber}`.

## Formalization Notes

- `\label{Theo:RedNumber}` (`Non_Linear_Objective_Functions_OR.tex`, line 1596 in
  `arXiv:2304.01688v1`): the pruning criterion omits `+ Γ Δu_k` when comparing the $k$-th subproblem
  against `Γ Δu_l` (`erratum_redNumber_inner_pruning_counterexample`, and with distinct indices
  `k < l₀` in `erratum_redNumber_distinct_indices_counterexample`), whereas comparing the full
  `Optimization.leeKwonSubproblem` preserves the infimum and nonemptiness
  (`gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices_gt_of_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma finite_image_of_forall_isBinary {ι α : Type*} [Finite ι] {X : Set α}
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i))
    (F : (ι → ℝ) → ℝ) : ((fun x ↦ F (l x)) '' X).Finite := by
  have h01 : ({(0 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  have hB : {y : ι → ℝ | ∀ i, Optimization.IsBinary (y i)}.Finite := by
    refine (Set.Finite.pi fun _ : ι ↦ h01).subset fun y hy i _ ↦ ?_
    rcases (Optimization.isBinary_iff (y i)).mp (hy i) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  refine (hB.image F).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨l x, hl x hx, rfl⟩

private lemma gammaCounterpart_interval_mul_eq_discreteBudgetMax {ι α : Type*} [Fintype ι]
    {X : Set α} (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      ⨅ x ∈ X, (((∑ i : ι, uBar i * l x i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i) : ℝ) : EReal) := by
  let B : ι → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  have hatt : ∀ x ∈ X, ∀ i : ι,
      IsGreatest ((fun u : ℝ ↦ B i u (l x i)) '' Set.Icc (uBar i) (uBar i + Δu i))
        (B i (uBar i + Δu i) (l x i)) := fun x hx i ↦ by
    refine ⟨⟨uBar i + Δu i, ⟨le_add_of_nonneg_right (hΔu i), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_right hu.2 (hl x hx i)
  have hlin := gammaCounterpart_linear_attained_eq B (fun i x ↦ l x i)
    (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar hatt Γ
  dsimp only [B, LinearMap.mul_apply'] at hlin
  simp_rw [add_sub_cancel_left] at hlin
  exact hlin

end Helpers

/-! ### Section 3: Pseudo-linear $0/1$-function $\Gamma$-counterpart -/

section PseudoLinear

/-- Threshold $\Gamma$-counterpart
$\inf_{k \in \mathrm{Option}\,\iota} \left\{ \Gamma \Delta u_k +
\inf_{x \in \mathcal{X}} \left( \overline{u}^\top l(x) +
\sum_{j \in \iota} \max\{0, \Delta u_j - \Delta u_k\} l_j(x) \right) \right\}$ in `EReal` for
objectives linear in 1-dimensional interval uncertainties with $0/1$ indicator maps
`l : α → ι → ℝ`. -/
noncomputable def pseudoLinCounterpart {ι α : Type*} [Fintype ι]
    (X : Set α) (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δu : ℝ) : EReal) +
    ⨅ x ∈ X, (((∑ j : ι, uBar j * l x j) +
      ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j : ℝ) : EReal))

lemma pseudoLinCounterpart_def {ι α : Type*} [Fintype ι]
    (X : Set α) (uBar Δu : ι → ℝ) (l : α → ι → ℝ) :
    pseudoLinCounterpart X uBar Δu l = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δu : ℝ) : EReal) +
        ⨅ x ∈ X, (((∑ j : ι, uBar j * l x j) +
          ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j : ℝ) : EReal)) := rfl

@[grind =]
lemma pseudoLinCounterpart_apply {ι α : Type*} [Fintype ι]
    (X : Set α) (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) :
    pseudoLinCounterpart X uBar Δu l Γ =
      ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δu : ℝ) : EReal) +
        ⨅ x ∈ X, (((∑ j : ι, uBar j * l x j) +
          ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j : ℝ) : EReal)) := rfl

@[simp, grind =]
lemma pseudoLinCounterpart_empty {ι α : Type*} [Fintype ι]
    (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) :
    pseudoLinCounterpart (∅ : Set α) uBar Δu l Γ = ⊤ := by
  rw [pseudoLinCounterpart_apply]
  refine top_unique (le_iInf fun k ↦ ?_)
  rw [iInf_emptyset, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_add_top]

/-- **Pseudo-linear $0/1$-function $\Gamma$-counterpart reformulation**: when `0 ≤ Δu i` and
`l x i ∈ {0, 1}` on `X`, `gammaCounterpart` with terms `f i x u = u * l x i` over intervals
`[uBar i, uBar i + Δu i]` equals `pseudoLinCounterpart X uBar Δu l Γ` in `EReal`. -/
theorem gammaCounterpart_pseudoLin_eq {ι α : Type*} [Fintype ι]
    {X : Set α} (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      pseudoLinCounterpart X uBar Δu l Γ := by
  rw [gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu
    (fun x hx i ↦ (hl x hx i).nonneg) Γ, pseudoLinCounterpart_apply]
  exact Optimization.iInf_add_discreteBudgetMax_eq_iInf X
    (fun x ↦ ∑ i : ι, uBar i * l x i) hΔu l hl Γ

/-- Real-valued `sInf` corollary of `gammaCounterpart_pseudoLin_eq` on a nonempty feasible set `X`:
because `l x ∈ {0, 1}^ι` takes finitely many values on `X`, lower boundedness holds
automatically. -/
theorem sInf_gammaCounterpart_pseudoLin_eq {ι α : Type*} [Fintype ι]
    {X : Set α} (hXne : X.Nonempty) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ) :
    sInf ((fun x ↦ (∑ i : ι, uBar i * l x i) +
      Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i)) '' X) =
      ⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 Δu +
        sInf ((fun x ↦ (∑ j : ι, uBar j * l x j) +
          ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j) '' X)) :=
  Optimization.sInf_add_discreteBudgetMax_eq_iInf hXne (fun x ↦ ∑ i : ι, uBar i * l x i) hΔu l hl Γ
    (finite_image_of_forall_isBinary hl
      (fun y ↦ (∑ i : ι, uBar i * y i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * y i))).bddBelow

end PseudoLinear

/-! ### Section 4: Preservation of $\alpha$-approximability -/

section Approximation

/-- A feasible point `x_alg` is an `α_ratio`-approximate minimizer of `obj : α → ℝ` on `X : Set α`
if `x_alg ∈ X` and `obj x_alg ≤ α_ratio * obj x` for every `x ∈ X`. -/
def IsAlphaApproxOn {α : Type*} (X : Set α) (obj : α → ℝ) (α_ratio : ℝ) (x_alg : α) : Prop :=
  x_alg ∈ X ∧ ∀ x ∈ X, obj x_alg ≤ α_ratio * obj x

lemma isAlphaApproxOn_def {α : Type*} (X : Set α) (obj : α → ℝ) (α_ratio : ℝ) (x_alg : α) :
    IsAlphaApproxOn X obj α_ratio x_alg = (x_alg ∈ X ∧ ∀ x ∈ X, obj x_alg ≤ α_ratio * obj x) := rfl

@[simp, grind =]
lemma isAlphaApproxOn_iff {α : Type*} {X : Set α} {obj : α → ℝ} {α_ratio : ℝ} {x_alg : α} :
    IsAlphaApproxOn X obj α_ratio x_alg ↔ x_alg ∈ X ∧ ∀ x ∈ X, obj x_alg ≤ α_ratio * obj x :=
  Iff.rfl

/-- Any `IsAlphaApproxOn` solution achieves objective value at most `α_ratio * sInf (obj '' X)`
whenever `obj '' X` is bounded below. -/
theorem isAlphaApproxOn_le_mul_sInf {α : Type*} {X : Set α} {obj : α → ℝ} {α_ratio : ℝ}
    {x_alg : α} (h : IsAlphaApproxOn X obj α_ratio x_alg) (hbdd : BddBelow (obj '' X)) :
    obj x_alg ≤ α_ratio * sInf (obj '' X) := by
  rcases lt_or_ge 0 α_ratio with hpos | hnonpos
  · have hdiv : obj x_alg / α_ratio ≤ sInf (obj '' X) := by
      refine le_csInf ⟨obj x_alg, x_alg, h.1, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (div_le_iff₀ hpos).mpr (mul_comm α_ratio (obj x) ▸ h.2 x hx)
    linarith [(div_le_iff₀ hpos).mp hdiv]
  · have hle_self : sInf (obj '' X) ≤ obj x_alg := csInf_le hbdd ⟨x_alg, h.1, rfl⟩
    exact (h.2 x_alg h.1).trans (mul_le_mul_of_nonpos_left hle_self hnonpos)

/-- Shifted nominal-type subproblem objective
$G^k(x) = \sum_{j \in \iota} (\overline{u}_j + \max\{0, \Delta u_j - \Delta u_k\}) l_j(x)$ at
threshold index `k : Option ι`. -/
def pseudoLinSubObj {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ) (l : α → ι → ℝ)
    (k : Option ι) (x : α) : ℝ :=
  ∑ j : ι, (uBar j + max 0 (Δu j - Option.elim k 0 Δu)) * l x j

lemma pseudoLinSubObj_def {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ) (l : α → ι → ℝ)
    (k : Option ι) :
    pseudoLinSubObj uBar Δu l k =
      fun x ↦ ∑ j : ι, (uBar j + max 0 (Δu j - Option.elim k 0 Δu)) * l x j := rfl

@[simp, grind =]
lemma pseudoLinSubObj_apply {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ) (l : α → ι → ℝ)
    (k : Option ι) (x : α) :
    pseudoLinSubObj uBar Δu l k x =
      ∑ j : ι, (uBar j + max 0 (Δu j - Option.elim k 0 Δu)) * l x j := rfl

/-- Real-valued robust objective
$\sum_{i \in \iota} \overline{u}_i l_i(x) + \max_{|\mathcal{S}| \le \Gamma} \sum_{i \in \mathcal{S}}
\Delta u_i l_i(x)$ of the pseudo-linear $0/1$ $\Gamma$-counterpart at decision `x : α`. -/
noncomputable def pseudoLinRobustObj {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ)
    (l : α → ι → ℝ) (Γ : ℕ) (x : α) : ℝ :=
  (∑ i : ι, uBar i * l x i) + Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i)

lemma pseudoLinRobustObj_def {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ)
    (l : α → ι → ℝ) (Γ : ℕ) :
    pseudoLinRobustObj uBar Δu l Γ = fun x ↦
      (∑ i : ι, uBar i * l x i) + Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i) := rfl

@[simp, grind =]
lemma pseudoLinRobustObj_apply {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ)
    (l : α → ι → ℝ) (Γ : ℕ) (x : α) :
    pseudoLinRobustObj uBar Δu l Γ x =
      (∑ i : ι, uBar i * l x i) + Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i) := rfl

/-- Constructive candidate selector picking a candidate `x_cand k₀` (`k₀ : Option ι`) that minimizes
`pseudoLinRobustObj uBar Δu l Γ` across the `|ι| + 1` subproblem candidate solutions `x_cand`. -/
noncomputable def approxGammaCandidate {ι α : Type*} [Fintype ι]
    (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) (x_cand : Option ι → α) : α :=
  x_cand (Classical.choose (Finset.exists_min_image Finset.univ
    (fun k : Option ι ↦ pseudoLinRobustObj uBar Δu l Γ (x_cand k)) Finset.univ_nonempty))

lemma approxGammaCandidate_def {ι α : Type*} [Fintype ι]
    (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) (x_cand : Option ι → α) :
    approxGammaCandidate uBar Δu l Γ x_cand =
      x_cand (Classical.choose (Finset.exists_min_image Finset.univ
        (fun k : Option ι ↦ pseudoLinRobustObj uBar Δu l Γ (x_cand k)) Finset.univ_nonempty)) := rfl

/-- `approxGammaCandidate` belongs to `X` whenever every subproblem candidate `x_cand k` belongs to
`X`. -/
theorem approxGammaCandidate_mem_of_forall_mem {ι α : Type*} [Fintype ι] {X : Set α}
    (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) {x_cand : Option ι → α}
    (hmem : ∀ k : Option ι, x_cand k ∈ X) :
    approxGammaCandidate uBar Δu l Γ x_cand ∈ X :=
  hmem _

/-- `approxGammaCandidate` achieves `pseudoLinRobustObj` no larger than any individual candidate
`x_cand k`. -/
theorem pseudoLinRobustObj_approxGammaCandidate_le {ι α : Type*} [Fintype ι]
    (uBar Δu : ι → ℝ) (l : α → ι → ℝ) (Γ : ℕ) (x_cand : Option ι → α) (k : Option ι) :
    pseudoLinRobustObj uBar Δu l Γ (approxGammaCandidate uBar Δu l Γ x_cand) ≤
      pseudoLinRobustObj uBar Δu l Γ (x_cand k) := by
  rw [approxGammaCandidate_def]
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun t : Option ι ↦ pseudoLinRobustObj uBar Δu l Γ (x_cand t)) Finset.univ_nonempty)).2 k
    (Finset.mem_univ k)

private lemma add_pseudoLinSubObj_eq {ι α : Type*} [Fintype ι] (uBar Δu : ι → ℝ)
    (l : α → ι → ℝ) (Γ : ℕ) (k : Option ι) (x : α) :
    (Γ : ℝ) * Option.elim k 0 Δu + pseudoLinSubObj uBar Δu l k x =
      (∑ i : ι, uBar i * l x i) +
        ((Γ : ℝ) * Option.elim k 0 Δu + ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j) := by
  rw [pseudoLinSubObj_apply]
  have hsplit : (∑ j : ι, (uBar j + max 0 (Δu j - Option.elim k 0 Δu)) * l x j) =
      (∑ j : ι, uBar j * l x j) + ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
  linarith

/-- **Preservation of $\alpha$-approximability for $0/1$ $\Gamma$-counterparts**: if `1 ≤ α_ratio`,
`0 ≤ Δu i`, `l x i ∈ {0, 1}` on `X`, and each `x_cand k` (`k : Option ι`) is an
`α_ratio`-approximation for the shifted subproblem `pseudoLinSubObj uBar Δu l k` on `X`, then
`approxGammaCandidate uBar Δu l Γ x_cand` is an `α_ratio`-approximation for the robust objective
`pseudoLinRobustObj uBar Δu l Γ` on `X`. -/
theorem isAlphaApproxOn_gammaCounterpart_of_subproblems {ι α : Type*} [Fintype ι]
    {X : Set α} (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ)
    {α_ratio : ℝ} (hα : 1 ≤ α_ratio) {x_cand : Option ι → α}
    (hcand : ∀ k : Option ι, IsAlphaApproxOn X (pseudoLinSubObj uBar Δu l k) α_ratio (x_cand k)) :
    IsAlphaApproxOn X (pseudoLinRobustObj uBar Δu l Γ) α_ratio
      (approxGammaCandidate uBar Δu l Γ x_cand) := by
  refine ⟨approxGammaCandidate_mem_of_forall_mem uBar Δu l Γ fun k ↦ (hcand k).1, fun x hx ↦ ?_⟩
  let g_x : Option ι → ℝ := fun k ↦
    (Γ : ℝ) * Option.elim k 0 Δu + ∑ j : ι, max 0 (Δu j - Option.elim k 0 Δu) * l x j
  obtain ⟨kStar, _, hkStar_min⟩ := Finset.exists_min_image Finset.univ g_x Finset.univ_nonempty
  have hleast : IsLeast (Set.range g_x) (g_x kStar) :=
    ⟨⟨kStar, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hkStar_min k (Finset.mem_univ k)⟩
  have hdisc_x : Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i) = g_x kStar := by
    rw [Optimization.discreteBudgetMax_mul_eq_iInf_threshold Γ hΔu (hl x hx)]
    exact hleast.csInf_eq
  have hrob_x : pseudoLinRobustObj uBar Δu l Γ x =
      (Γ : ℝ) * Option.elim kStar 0 Δu + pseudoLinSubObj uBar Δu l kStar x := by
    rw [add_pseudoLinSubObj_eq, pseudoLinRobustObj_apply, hdisc_x]
  have hcand_le : pseudoLinRobustObj uBar Δu l Γ (x_cand kStar) ≤
      (Γ : ℝ) * Option.elim kStar 0 Δu + pseudoLinSubObj uBar Δu l kStar (x_cand kStar) := by
    rw [add_pseudoLinSubObj_eq, pseudoLinRobustObj_apply,
      Optimization.discreteBudgetMax_mul_eq_iInf_threshold Γ hΔu
        (hl (x_cand kStar) (hcand kStar).1)]
    exact add_le_add_right (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) kStar) _
  have hthresh_nonneg : 0 ≤ (Γ : ℝ) * Option.elim kStar 0 Δu := by
    refine mul_nonneg (Nat.cast_nonneg Γ) ?_
    cases kStar with
    | none => exact le_rfl
    | some j => exact hΔu j
  have hsub_approx := (hcand kStar).2 x hx
  have hmin_le := pseudoLinRobustObj_approxGammaCandidate_le uBar Δu l Γ x_cand kStar
  rw [hrob_x]
  nlinarith

/-- Real-valued `sInf` approximation guarantee for `approxGammaCandidate` against the optimal robust
value `sInf (pseudoLinRobustObj uBar Δu l Γ '' X)`. -/
theorem pseudoLinRobustObj_approxGammaCandidate_le_mul_sInf {ι α : Type*} [Fintype ι]
    {X : Set α} (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ)
    {α_ratio : ℝ} (hα : 1 ≤ α_ratio) {x_cand : Option ι → α}
    (hcand : ∀ k : Option ι, IsAlphaApproxOn X (pseudoLinSubObj uBar Δu l k) α_ratio (x_cand k)) :
    pseudoLinRobustObj uBar Δu l Γ (approxGammaCandidate uBar Δu l Γ x_cand) ≤
      α_ratio * sInf (pseudoLinRobustObj uBar Δu l Γ '' X) :=
  isAlphaApproxOn_le_mul_sInf
    (isAlphaApproxOn_gammaCounterpart_of_subproblems uBar hΔu hl Γ hα hcand)
    (finite_image_of_forall_isBinary hl
      (fun y ↦ (∑ i : ι, uBar i * y i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * y i))).bddBelow

/-- **Positive-weight nominal oracle $\alpha$-approximation transfer**: under positive nominal
weights `0 < uBar i` and positive deviations `0 < Δu i`, every shifted subproblem weight vector
`j ↦ uBar j + max 0 (Δu j - Option.elim k 0 Δu)` remains strictly positive, so any
`α_ratio`-approximation oracle `alg` for positive-weight nominal problems yields an
`α_ratio`-approximation for `pseudoLinRobustObj uBar Δu l Γ` via `approxGammaCandidate`. -/
theorem isAlphaApproxOn_gammaCounterpart_pos {ι α : Type*} [Fintype ι]
    {X : Set α} {uBar : ι → ℝ} (huBar : ∀ i, 0 < uBar i) {Δu : ι → ℝ} (hΔu : ∀ i, 0 < Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ)
    {α_ratio : ℝ} (hα : 1 ≤ α_ratio) {alg : (ι → ℝ) → α}
    (halg : ∀ w : ι → ℝ, (∀ i, 0 < w i) →
      IsAlphaApproxOn X (fun x ↦ ∑ i : ι, w i * l x i) α_ratio (alg w)) :
    IsAlphaApproxOn X (pseudoLinRobustObj uBar Δu l Γ) α_ratio
      (approxGammaCandidate uBar Δu l Γ
        (fun k ↦ alg (fun j ↦ uBar j + max 0 (Δu j - Option.elim k 0 Δu)))) :=
  isAlphaApproxOn_gammaCounterpart_of_subproblems uBar (fun i ↦ (hΔu i).le) hl Γ hα fun k ↦
    halg (fun j ↦ uBar j + max 0 (Δu j - Option.elim k 0 Δu)) fun j ↦
      add_pos_of_pos_of_nonneg (huBar j) (le_max_left 0 _)

end Approximation

/-! ### Section 5: Lee--Kwon subproblem-count reduction and subproblem pruning -/

section LeeKwonRedNumber

/-- **Lee--Kwon subproblem-count reduction for $0/1$ $\Gamma$-counterparts**: on `Fin m` with
antitone perturbations `Δu : Fin (m + 1) → ℝ` satisfying `Δu ⟨m, ...⟩ = 0` and binary indicator maps
`l : α → Fin m → ℝ` on `X`, `gammaCounterpart` equals the infimum of
`Optimization.leeKwonSubproblem` over the reduced index set `Optimization.leeKwonIndices m Γ` (whose
cardinality is `(m - Γ + 1) / 2 + 1` whenever `Γ ≤ m` by `Optimization.card_leeKwonIndices`). -/
theorem gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices {α : Type*} (m : ℕ)
    (X : Set α) (uBar : Fin m → ℝ) {Δu : Fin (m + 1) → ℝ} (hΔu : Antitone Δu)
    (hΔu_last : Δu ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i)) (Γ : ℕ) :
    gammaCounterpart X (fun (i : Fin m) x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar Γ =
      ⨅ k ∈ Optimization.leeKwonIndices m Γ,
        Optimization.leeKwonSubproblem m X (fun x ↦ ∑ i : Fin m, uBar i * l x i) Δu l Γ k := by
  have hΔu_nonneg : ∀ i : Fin m, 0 ≤ Δu i.castSucc := fun i ↦ by
    simpa [hΔu_last] using hΔu (show i.castSucc ≤ ⟨m, Nat.lt_succ_self m⟩ by
      simp [Fin.le_def, Fin.val_castSucc, i.isLt.le])
  rw [gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu_nonneg
    (fun x hx i ↦ (hl x hx i).nonneg) Γ]
  exact (Optimization.iInf_leeKwonSubproblem_eq m X
    (fun x ↦ ∑ i : Fin m, uBar i * l x i) hΔu hΔu_last hl Γ).symm

/-- Exact Lee--Kwon reduced subproblem count: for `Γ ≤ m`, the reduced threshold index set
`Optimization.leeKwonIndices m Γ` has cardinality `(m - Γ + 1) / 2 + 1` (equivalently
$\lceil (m - \Gamma) / 2 \rceil + 1$). -/
theorem card_leeKwonIndices_eq {m Γ : ℕ} (hΓm : Γ ≤ m) :
    (Optimization.leeKwonIndices m Γ).card = (m - Γ + 1) / 2 + 1 :=
  Optimization.card_leeKwonIndices hΓm

/-- **Repaired Lee--Kwon subproblem pruning for $0/1$ $\Gamma$-counterparts**: when `0 ≤ uBar i`,
`Antitone Δu`, `Δu ⟨m, ...⟩ = 0`, `l` is binary on `X`, and the full $k$-th subproblem value
`Optimization.leeKwonSubproblem ... k` (including `(Γ : EReal) * (Δu k : EReal)`) is strictly below
`((Γ : ℝ) * Δu l₀ : EReal)`, pruning `Optimization.leeKwonIndices m Γ` to `{j | l₀ < j}` remains
nonempty and preserves `gammaCounterpart`. -/
theorem gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices_gt_of_lt {α : Type*} (m : ℕ)
    {X : Set α} {uBar : Fin m → ℝ} (huBar : ∀ i, 0 ≤ uBar i)
    {Δu : Fin (m + 1) → ℝ} (hΔu : Antitone Δu) (hΔu_last : Δu ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, Optimization.IsBinary (l x i))
    {Γ : ℕ} {k l₀ : Fin (m + 1)}
    (hlt : Optimization.leeKwonSubproblem m X (fun x ↦ ∑ i : Fin m, uBar i * l x i) Δu l Γ k <
      ((Γ : ℝ) * Δu l₀ : EReal)) :
    ((Optimization.leeKwonIndices m Γ).filter fun j ↦ l₀ < j).Nonempty ∧
      gammaCounterpart X (fun (i : Fin m) x u ↦ u * l x i)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar Γ =
        ⨅ j ∈ (Optimization.leeKwonIndices m Γ).filter fun j ↦ l₀ < j,
          Optimization.leeKwonSubproblem m X (fun x ↦ ∑ i : Fin m, uBar i * l x i) Δu l Γ j := by
  have hf₀ : ∀ x ∈ X, 0 ≤ ∑ i : Fin m, uBar i * l x i :=
    fun x hx ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (huBar i) (hl x hx i).nonneg
  obtain ⟨hne, heq⟩ := Optimization.iInf_leeKwonSubproblem_gt_eq_of_lt m hf₀ hΔu hl hlt
  exact ⟨hne, (gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices m X uBar hΔu hΔu_last hl Γ).trans
    heq.symm⟩

/-- **Sharpness counterexample against inner-program-only Lee--Kwon pruning**: on `m = 2`, `Γ = 1`,
`uBar = ![1/2, 1/2] > 0`, `Δu = ![5, 4, 0]` (antitone and strictly positive on `Fin 2`), and binary
singleton feasible set `X = {![1, 1]}` with `l x i = x i`, at `l₀ = 1 ∈ leeKwonIndices 2 1` the
*inner* infimum (omitting `+ Γ * Δu 1`) equals `2 < 4 = 1 * Δu 1`, yet pruning `leeKwonIndices 2 1`
to `{j | 1 < j}` strictly raises the infimum from the true `gammaCounterpart` value `6` to `10`. -/
theorem erratum_redNumber_inner_pruning_counterexample :
    let X : Set (Fin 2 → ℝ) := {![1, 1]}
    let uBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Δu : Fin 3 → ℝ := ![5, 4, 0]
    let l : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i ↦ x i
    let f₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ ∑ i : Fin 2, uBar i * l x i
    let l₀ : Fin 3 := 1
    (1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2) ∧
      (∀ i : Fin 2, 0 < uBar i ∧ 0 < Δu i.castSucc) ∧
      Antitone Δu ∧ Δu ⟨2, Nat.lt_succ_self 2⟩ = 0 ∧
      (∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (l x i)) ∧
      l₀ ∈ Optimization.leeKwonIndices 2 1 ∧
      (⨅ x ∈ X, ((f₀ x + ∑ i : Fin 2,
        (if i.val < l₀.val then Δu i.castSucc - Δu l₀ else 0) * l x i : ℝ) : EReal)) = 2 ∧
      (2 : EReal) < ((1 : ℝ) * Δu l₀ : EReal) ∧
      gammaCounterpart X (fun (i : Fin 2) x u ↦ u * l x i)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar 1 = 6 ∧
      (⨅ j ∈ (Optimization.leeKwonIndices 2 1).filter (l₀ < ·),
        Optimization.leeKwonSubproblem 2 X f₀ Δu l 1 j) = 10 := by
  intro X uBar Δu l f₀ l₀
  have hpos : ∀ i : Fin 2, 0 < uBar i ∧ 0 < Δu i.castSucc :=
    fun i ↦ by fin_cases i <;> norm_num [uBar, Δu]
  have hΔu : Antitone Δu :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [Δu]
  have hΔu_last : Δu ⟨2, Nat.lt_succ_self 2⟩ = 0 := by norm_num [Δu]
  have hl : ∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (l x i) := by
    rintro x rfl i; fin_cases i <;> simp [l, Optimization.isBinary_iff]
  have hl₀ : l₀ ∈ Optimization.leeKwonIndices 2 1 := by
    simp [l₀, Optimization.mem_leeKwonIndices_iff]
  have hinner : (⨅ x ∈ X, ((f₀ x + ∑ i : Fin 2,
      (if i.val < l₀.val then Δu i.castSucc - Δu l₀ else 0) * l x i : ℝ) : EReal)) = 2 :=
    iInf_singleton.trans (congrArg Real.toEReal
      (by simp [Fin.sum_univ_two, f₀, uBar, Δu, l, l₀]; norm_num))
  have hlt : (2 : EReal) < ((1 : ℝ) * Δu l₀ : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by norm_num [Δu, l₀])
  have hz1 : Optimization.leeKwonSubproblem 2 X f₀ Δu l 1 1 = 6 :=
    (Optimization.leeKwonSubproblem_eq_iInf 2 X f₀ Δu l 1 1).trans (iInf_singleton.trans
      (congrArg Real.toEReal (by simp [Fin.sum_univ_two, f₀, uBar, Δu, l]; norm_num)))
  have hz2 : Optimization.leeKwonSubproblem 2 X f₀ Δu l 1 2 = 10 :=
    (Optimization.leeKwonSubproblem_eq_iInf 2 X f₀ Δu l 1 2).trans (iInf_singleton.trans
      (congrArg Real.toEReal (by simp [Fin.sum_univ_two, f₀, uBar, Δu, l]; norm_num)))
  have hgamma : gammaCounterpart X (fun (i : Fin 2) x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar 1 = 6 := by
    rw [gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices 2 X uBar hΔu hΔu_last hl 1]
    refine le_antisymm ((iInf₂_le (1 : Fin 3) hl₀).trans hz1.le) (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j <;> [simp [Optimization.mem_leeKwonIndices_iff] at hj; exact hz1.symm.le;
      exact hz2.symm.le.trans' (EReal.coe_le_coe_iff.mpr (by norm_num))]
  have hpruned : (⨅ j ∈ (Optimization.leeKwonIndices 2 1).filter (l₀ < ·),
      Optimization.leeKwonSubproblem 2 X f₀ Δu l 1 j) = 10 := by
    have hmem2 : (2 : Fin 3) ∈ (Optimization.leeKwonIndices 2 1).filter (l₀ < ·) :=
      Finset.mem_filter.mpr ⟨by simp [Optimization.mem_leeKwonIndices_iff], by simp [l₀]⟩
    refine le_antisymm ((iInf₂_le (2 : Fin 3) hmem2).trans hz2.le) (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j <;> [simp [l₀] at hj; simp [l₀] at hj; exact hz2.symm.le]
  exact ⟨⟨le_rfl, by decide⟩, hpos, hΔu, hΔu_last, hl, hl₀, hinner, hlt, hgamma, hpruned⟩

/-- **Distinct-index sharpness counterexample against inner-program-only Lee--Kwon pruning**: on
`m = 4`, `Γ = 1`, `uBar = ![1/4, 1/4, 1/4, 1/4] > 0`, `Δu = ![5, 4, 4, 7/2, 0]` (antitone,
nonnegative on `Fin 5`, strictly positive on `Fin 4`, and `Δu 4 = 0`), and binary singleton
feasible set `X = {![1, 1, 1, 1]}` with `l x i = x i`, the distinct indices `k = ⟨1, _⟩` and
`l₀ = ⟨3, _⟩` (`k < l₀`, `k ≠ l₀`) both lie in `Optimization.leeKwonIndices 4 1`, the *inner*
subproblem infimum at `k` equals `2 < 7/2 = 1 * Δu l₀`, and yet pruning
`Optimization.leeKwonIndices 4 1` to `{j | l₀ < j}` strictly raises the infimum from the true
`gammaCounterpart` value `6` to `35 / 2` (`17.5`). -/
theorem erratum_redNumber_distinct_indices_counterexample :
    let X : Set (Fin 4 → ℝ) := {![1, 1, 1, 1]}
    let uBar : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let Δu : Fin 5 → ℝ := ![5, 4, 4, 7 / 2, 0]
    let l : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x i ↦ x i
    let f₀ : (Fin 4 → ℝ) → ℝ := fun x ↦ ∑ i : Fin 4, uBar i * l x i
    let k : Fin 5 := ⟨1, by decide⟩
    let l₀ : Fin 5 := ⟨3, by decide⟩
    (1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 4) ∧
      (∀ i : Fin 4, 0 < uBar i ∧ 0 < Δu i.castSucc) ∧
      (∀ i : Fin 5, 0 ≤ Δu i) ∧
      Antitone Δu ∧ Δu ⟨4, Nat.lt_succ_self 4⟩ = 0 ∧
      (∀ x ∈ X, ∀ i : Fin 4, Optimization.IsBinary (l x i)) ∧
      k ∈ Optimization.leeKwonIndices 4 1 ∧ l₀ ∈ Optimization.leeKwonIndices 4 1 ∧
      k < l₀ ∧ k ≠ l₀ ∧
      (⨅ x ∈ X, ((f₀ x + ∑ i : Fin 4,
        (if i.val < k.val then Δu i.castSucc - Δu k else 0) * l x i : ℝ) : EReal)) = 2 ∧
      (2 : EReal) < ((1 : ℝ) * Δu l₀ : EReal) ∧
      gammaCounterpart X (fun (i : Fin 4) x u ↦ u * l x i)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar 1 = 6 ∧
      (⨅ j ∈ (Optimization.leeKwonIndices 4 1).filter (l₀ < ·),
        Optimization.leeKwonSubproblem 4 X f₀ Δu l 1 j) = ((35 / 2 : ℝ) : EReal) ∧
      (6 : EReal) < ((35 / 2 : ℝ) : EReal) := by
  intro X uBar Δu l f₀ k l₀
  have hpos : ∀ i : Fin 4, 0 < uBar i ∧ 0 < Δu i.castSucc :=
    fun i ↦ by fin_cases i <;> norm_num [uBar, Δu]
  have hΔu_nonneg : ∀ i : Fin 5, 0 ≤ Δu i :=
    fun i ↦ by fin_cases i <;> norm_num [Δu]
  have hΔu : Antitone Δu :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [Δu]
  have hΔu_last : Δu ⟨4, Nat.lt_succ_self 4⟩ = 0 := by norm_num [Δu]
  have hl : ∀ x ∈ X, ∀ i : Fin 4, Optimization.IsBinary (l x i) := by
    rintro x rfl i; fin_cases i <;> simp [l, Optimization.isBinary_iff]
  have hk_mem : k ∈ Optimization.leeKwonIndices 4 1 := by
    simp [k, Optimization.mem_leeKwonIndices_iff]
  have hl₀_mem : l₀ ∈ Optimization.leeKwonIndices 4 1 := by
    simp [l₀, Optimization.mem_leeKwonIndices_iff]
  have hk_lt : k < l₀ := by decide
  have hk_ne : k ≠ l₀ := hk_lt.ne
  have hinner : (⨅ x ∈ X, ((f₀ x + ∑ i : Fin 4,
      (if i.val < k.val then Δu i.castSucc - Δu k else 0) * l x i : ℝ) : EReal)) = 2 :=
    iInf_singleton.trans (congrArg Real.toEReal
      (by simp [Fin.sum_univ_four, f₀, uBar, Δu, l, k]; norm_num))
  have hlt : (2 : EReal) < ((1 : ℝ) * Δu l₀ : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by norm_num [Δu, l₀])
  have hz1 : Optimization.leeKwonSubproblem 4 X f₀ Δu l 1 k = 6 :=
    (Optimization.leeKwonSubproblem_eq_iInf 4 X f₀ Δu l 1 k).trans (iInf_singleton.trans
      (congrArg Real.toEReal (by simp [Fin.sum_univ_four, f₀, uBar, Δu, l, k]; norm_num)))
  have hz3 : Optimization.leeKwonSubproblem 4 X f₀ Δu l 1 l₀ = 7 :=
    (Optimization.leeKwonSubproblem_eq_iInf 4 X f₀ Δu l 1 l₀).trans (iInf_singleton.trans
      (congrArg Real.toEReal (by simp [Fin.sum_univ_four, f₀, uBar, Δu, l, l₀]; norm_num)))
  have hz4 : Optimization.leeKwonSubproblem 4 X f₀ Δu l 1 ⟨4, by decide⟩ =
      ((35 / 2 : ℝ) : EReal) :=
    (Optimization.leeKwonSubproblem_eq_iInf 4 X f₀ Δu l 1 ⟨4, by decide⟩).trans
      (iInf_singleton.trans
        (congrArg Real.toEReal (by simp [Fin.sum_univ_four, f₀, uBar, Δu, l]; norm_num)))
  have hgamma : gammaCounterpart X (fun (i : Fin 4) x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i.castSucc)) uBar 1 = 6 := by
    rw [gammaCounterpart_pseudoLin_eq_iInf_leeKwonIndices 4 X uBar hΔu hΔu_last hl 1]
    refine le_antisymm ((iInf₂_le k hk_mem).trans hz1.le) (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j
    · simp [Optimization.mem_leeKwonIndices_iff] at hj
    · exact hz1.symm.le
    · simp [Optimization.mem_leeKwonIndices_iff] at hj
    · exact hz3.symm.le.trans' (EReal.coe_le_coe_iff.mpr (by norm_num))
    · exact hz4.symm.le.trans' (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hpruned : (⨅ j ∈ (Optimization.leeKwonIndices 4 1).filter (l₀ < ·),
      Optimization.leeKwonSubproblem 4 X f₀ Δu l 1 j) = ((35 / 2 : ℝ) : EReal) := by
    have hmem4 : (⟨4, by decide⟩ : Fin 5) ∈ (Optimization.leeKwonIndices 4 1).filter (l₀ < ·) :=
      Finset.mem_filter.mpr ⟨by simp [Optimization.mem_leeKwonIndices_iff], by decide⟩
    refine le_antisymm ((iInf₂_le (⟨4, by decide⟩ : Fin 5) hmem4).trans hz4.le)
      (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j
    · simp [l₀] at hj
    · simp [l₀] at hj
    · simp [l₀] at hj
    · simp [l₀] at hj
    · exact hz4.symm.le
  have hstrict : (6 : EReal) < ((35 / 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact ⟨⟨le_rfl, by decide⟩, hpos, hΔu_nonneg, hΔu, hΔu_last, hl, hk_mem, hl₀_mem, hk_lt, hk_ne,
    hinner, hlt, hgamma, hpruned, hstrict⟩

end LeeKwonRedNumber

/-! ### Concrete `Fin 2` non-vacuity witness -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` and strictly suboptimal approximation ratio
`α_ratio = 5 / 3`: every candidate `x_cand k` (`k : Option (Fin 2)`) is strictly suboptimal for its
own shifted subproblem `pseudoLinSubObj uBar Δu l k` yet satisfies `IsAlphaApproxOn` with ratio
`5 / 3`, and `approxGammaCandidate` transfers the `5 / 3`-approximation guarantee to
`pseudoLinRobustObj`. -/
theorem fin2_approxGammaCandidate_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let uBar : Fin 2 → ℝ := ![2, 3]
    let Δu : Fin 2 → ℝ := ![4, 1]
    let l : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x i ↦ x i
    let x_cand : Option (Fin 2) → Fin 2 → ℝ :=
      fun k ↦ match k with | none => ![1, 0] | some 0 => ![0, 1] | some 1 => ![1, 0]
    (∀ k : Option (Fin 2), IsAlphaApproxOn X (pseudoLinSubObj uBar Δu l k) (5 / 3) (x_cand k)) ∧
      IsAlphaApproxOn X (pseudoLinRobustObj uBar Δu l 1) (5 / 3)
        (approxGammaCandidate uBar Δu l 1 x_cand) ∧
      pseudoLinRobustObj uBar Δu l 1 (approxGammaCandidate uBar Δu l 1 x_cand) ≤
        (5 / 3) * sInf (pseudoLinRobustObj uBar Δu l 1 '' X) := by
  intro X uBar Δu l x_cand
  have hΔu : ∀ i : Fin 2, 0 ≤ Δu i := fun i ↦ by fin_cases i <;> norm_num [Δu]
  have hl : ∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (l x i) := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> simp [l, Optimization.isBinary_iff]
  have hcand : ∀ k : Option (Fin 2),
      IsAlphaApproxOn X (pseudoLinSubObj uBar Δu l k) (5 / 3) (x_cand k) := fun k ↦ by
    rw [isAlphaApproxOn_iff]
    cases k with
    | none =>
      refine ⟨Or.inl rfl, fun x hx ↦ ?_⟩
      rcases hx with rfl | rfl <;>
        (simp only [pseudoLinSubObj_apply, Fin.sum_univ_two]; norm_num [uBar, Δu, l, x_cand])
    | some j =>
      fin_cases j <;>
        [refine ⟨Or.inr rfl, fun x hx ↦ ?_⟩; refine ⟨Or.inl rfl, fun x hx ↦ ?_⟩] <;>
        (rcases hx with rfl | rfl <;>
          (simp only [pseudoLinSubObj_apply, Fin.sum_univ_two]; norm_num [uBar, Δu, l, x_cand]))
  have hα : (1 : ℝ) ≤ 5 / 3 := by norm_num
  exact ⟨hcand, isAlphaApproxOn_gammaCounterpart_of_subproblems uBar hΔu hl 1 hα hcand,
    pseudoLinRobustObj_approxGammaCandidate_le_mul_sInf uBar hΔu hl 1 hα hcand⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
