module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.FirstOrderDynamics

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Critical-Line Counting, Zig-Zag Dynamics, and Convex-Combination Acceleration

This module formalizes Theorem 3(iv), Figure 2's `2 × 2` diagonal dynamics, and Remark 2 of Section
3.4 of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel Class of Linear System Solvers
and Comparison with State-of-The-Art Algorithms"* (`arXiv:2304.12168v1`), under standard Lean
axioms:

1. **Critical-line counting (`ctaCritCond`, `ctaCritRate`, `ctaCritCancelCoeff`,
   `ctaCritLineFinset`)**: upper bound `(ctaCritLineFinset lam u).card ≤ m (m - 1)` with exact
   equality `m (m - 1)` when `H` has distinct positive eigenvalues.
2. **Zig-zag dynamics, Kantorovich attainment, and exact two-step cancellation**: sign-flipping
   iterates `F_1(α r⁺) = α ρ_{ij} r⁻` and `F_1(α r⁻) = α ρ_{ij} r⁺`, exact `k`-step residual norm
   `ρ_{ij}^k ‖r₀‖`, attainment of `((κ - 1) / (κ + 1))^k ‖r₀‖` on extreme critical lines, and
   one-step vanishing `F_1(α_* r_k + (1 - α_*) r_{k+1}) = 0` at `α_* = ρ_{ij} / (ρ_{ij} + 1)`.
3. **Quadratic `[0, 1]` convex-combination minimization and `2 × 2` benchmark
   (`ctaFirstOrderOptComboCoeff`, `ctaFirstOrderOptCombo`, `ctaCritLine_diagonal_one_five`)**:
   global minimization of `‖α F_t(r) + (1 - α) F_t(F_t(r))‖` over `α ∈ [0, 1]` and complete
   verification on `diagonal ![1, 5]`.

## Main declarations

- `Papers.arxiv_2304_12168.ctaCritCond`, `Papers.arxiv_2304_12168.ctaCritRate`,
  `Papers.arxiv_2304_12168.ctaCritCancelCoeff`, `Papers.arxiv_2304_12168.ctaCritLineFinset`,
  `Papers.arxiv_2304_12168.card_ctaCritLineFinset_le`,
  `Papers.arxiv_2304_12168.card_ctaCritLineFinset_eq_of_injective`.
- `Papers.arxiv_2304_12168.ctaResidualStep_one_smul_ctaCritVecPlus`,
  `Papers.arxiv_2304_12168.ctaResidualStep_one_smul_ctaCritVecMinus`,
  `Papers.arxiv_2304_12168.norm_ctaResidualSeq_one_of_mem_ctaCritLine`,
  `Papers.arxiv_2304_12168.exists_mem_ctaCritLine_norm_ctaResidualSeq_one_eq_kantorovich`,
  `Papers.arxiv_2304_12168.ctaResidualStep_one_convexCombo_eq_zero_of_mem_ctaCritLine`.
- `Papers.arxiv_2304_12168.ctaFirstOrderOptComboCoeff`,
  `Papers.arxiv_2304_12168.ctaFirstOrderOptCombo`,
  `Papers.arxiv_2304_12168.norm_ctaFirstOrderOptComboCoeff_le_of_mem_Icc`,
  `Papers.arxiv_2304_12168.ctaCritLine_diagonal_one_five`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec3xx}`:
  - Theorem 3(iv) (`\label{c-two}`, lines 475–492, 525–544):
    `ctaCritRate_eq_ctaCritCond`, `card_ctaCritLineFinset_le`,
    `card_ctaCritLineFinset_eq_of_injective`, `ctaResidualStep_one_smul_ctaCritVecPlus`,
    `ctaResidualStep_one_smul_ctaCritVecMinus`, `norm_ctaResidualSeq_one_of_mem_ctaCritLine`,
    `exists_mem_ctaCritLine_norm_ctaResidualSeq_one_eq_kantorovich`,
    `ctaResidualStep_one_convexCombo_eq_zero_of_mem_ctaCritLine`.
  - Figure 2 (`\label{tfig}`, lines 445–453): `ctaCritLine_diagonal_one_five`.
  - Remark 2 (lines 546–550): `ctaFirstOrderOptComboCoeff`, `ctaFirstOrderOptCombo`,
    `norm_ctaFirstOrderOptComboCoeff_le_of_mem_Icc`, `norm_ctaFirstOrderOptComboCoeff_le_min`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

private lemma isSymm_of_posDef_real' {k : Type*} {M : Matrix k k ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hM.posSemidef.isHermitian.eq]

/-! ### Critical-Line Counting, Zig-Zag Dynamics, and Kantorovich Attainment -/

section CriticalLineDynamics

/-- Pairwise spectral condition ratio $\kappa_{ij} = \lambda_j / \lambda_i$. -/
noncomputable def ctaCritCond (li lj : ℝ) : ℝ := lj / li
/-- Definitional expansion of `ctaCritCond`. -/
theorem ctaCritCond_def (li lj : ℝ) : ctaCritCond li lj = lj / li := rfl

/-- Pairwise Kantorovich contraction rate
$\rho_{ij} = (\lambda_j - \lambda_i) / (\lambda_j + \lambda_i)$. -/
noncomputable def ctaCritRate (li lj : ℝ) : ℝ := (lj - li) / (lj + li)
/-- Definitional expansion of `ctaCritRate`. -/
theorem ctaCritRate_def (li lj : ℝ) : ctaCritRate li lj = (lj - li) / (lj + li) := rfl

/-- Two-step critical-line cancellation weight $\alpha_* = \rho_{ij} / (\rho_{ij} + 1)$. -/
noncomputable def ctaCritCancelCoeff (li lj : ℝ) : ℝ :=
  ctaCritRate li lj / (ctaCritRate li lj + 1)
/-- Definitional expansion of `ctaCritCancelCoeff`. -/
theorem ctaCritCancelCoeff_def (li lj : ℝ) :
    ctaCritCancelCoeff li lj = ctaCritRate li lj / (ctaCritRate li lj + 1) := rfl

/-- Expressing `ctaCritRate` via `ctaCritCond`:
$\rho_{ij} = (\kappa_{ij} - 1) / (\kappa_{ij} + 1)$. -/
theorem ctaCritRate_eq_ctaCritCond {li lj : ℝ} (hli : li ≠ 0) (hsum : li + lj ≠ 0) :
    ctaCritRate li lj = (ctaCritCond li lj - 1) / (ctaCritCond li lj + 1) := by
  rw [ctaCritRate_def, ctaCritCond_def]
  have hsum' : lj + li ≠ 0 := by rwa [add_comm]
  have hcond_add : lj / li + 1 ≠ 0 := fun h0 ↦ hsum' <| by
    have hmul := congrArg (· * li) h0
    rwa [add_mul, div_mul_cancel₀ _ hli, one_mul, zero_mul] at hmul
  field_simp [hli, hsum', hcond_add]

/-- For `0 < li` and `li < lj`, `ctaCritRate li lj ∈ Set.Ioo 0 1`. -/
theorem ctaCritRate_mem_Ioo {li lj : ℝ} (hli : 0 < li) (hlij : li < lj) :
    ctaCritRate li lj ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ctaCritRate_def]; have hlj : 0 < lj := hli.trans hlij
  exact ⟨div_pos (sub_pos.mpr hlij) (add_pos hlj hli),
    (div_lt_one (add_pos hlj hli)).mpr (by linarith)⟩

/-- Closed-form eigenvalue expression for `ctaCritCancelCoeff`. -/
theorem ctaCritCancelCoeff_eq_div {li lj : ℝ} (hli : 0 < li) (hlij : li < lj) :
    ctaCritCancelCoeff li lj = (lj - li) / (2 * lj) := by
  have hlj : 0 < lj := hli.trans hlij
  have hsum : lj + li ≠ 0 := (add_pos hlj hli).ne'
  have hden : (lj - li) / (lj + li) + 1 ≠ 0 :=
    (add_pos (ctaCritRate_mem_Ioo hli hlij).1 zero_lt_one).ne'
  rw [ctaCritCancelCoeff_def, ctaCritRate_def]
  field_simp [hsum, (by positivity : 2 * lj ≠ 0), hden]; ring

/-- Critical unit vectors satisfy
`⟪ctaCritVecPlus li lj ui uj, ctaCritVecMinus li lj ui uj⟫_ℝ = ctaCritRate li lj`. -/
theorem inner_ctaCritVecPlus_ctaCritVecMinus {m : Type*} [Fintype m]
    {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) :
    ⟪ctaCritVecPlus li lj ui uj, ctaCritVecMinus li lj ui uj⟫_ℝ = ctaCritRate li lj :=
  inner_ctaCritVecPlus_ctaCritVecMinus_eq_div hli hlj hui_norm huj_norm horth

section LineCounting
variable {m : Type*} [Fintype m]

/-- The finite set of all `ij`-critical lines associated with eigenvalues `lam` and vectors `u`
over all pairs `(i, j)` with `lam i < lam j`. -/
noncomputable def ctaCritLineFinset (lam : m → ℝ) (u : m → EuclideanSpace ℝ m) :
    Finset (Set (EuclideanSpace ℝ m)) := by
  classical
  exact ((Finset.univ : Finset (m × m)).filter (fun p ↦ lam p.1 < lam p.2)).biUnion fun p ↦
    ({ctaCritLinePlus (lam p.1) (lam p.2) (u p.1) (u p.2),
      ctaCritLineMinus (lam p.1) (lam p.2) (u p.1) (u p.2)} : Finset (Set (EuclideanSpace ℝ m)))

/-- Membership characterization for `ctaCritLineFinset`. -/
theorem mem_ctaCritLineFinset_iff {lam : m → ℝ} {u : m → EuclideanSpace ℝ m}
    {L : Set (EuclideanSpace ℝ m)} :
    L ∈ ctaCritLineFinset lam u ↔
      ∃ i j : m, lam i < lam j ∧
        (L = ctaCritLinePlus (lam i) (lam j) (u i) (u j) ∨
          L = ctaCritLineMinus (lam i) (lam j) (u i) (u j)) := by
  classical
  simp only [ctaCritLineFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.exists]

private lemma card_offDiag_pairs [DecidableEq m] :
    ((Finset.univ : Finset (m × m)).filter (fun p ↦ p.1 ≠ p.2)).card =
      Fintype.card m * (Fintype.card m - 1) := by
  set Off := (Finset.univ : Finset (m × m)).filter (fun p ↦ p.1 ≠ p.2)
  set Diag := (Finset.univ : Finset (m × m)).filter (fun p ↦ p.1 = p.2)
  have hOff_eq : Off = Finset.univ \ Diag := by ext p; simp [Off, Diag]
  have hDiag_card : Diag.card = Fintype.card m := by
    let diagEmb : m ↪ m × m := ⟨fun i ↦ (i, i), fun _ _ h ↦ congrArg Prod.fst h⟩
    have hbij : Diag = Finset.univ.map diagEmb := by
      ext ⟨a, b⟩; simp only [Diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun h ↦ ⟨a, by change (a, a) = (a, b); rw [h]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
      change (c, c) = (a, b) at hc
      exact (congrArg Prod.fst hc).symm.trans (congrArg Prod.snd hc)
    rw [hbij, Finset.card_map, Finset.card_univ]
  rw [hOff_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_prod, hDiag_card]
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | _
  · simp [h0]
  · rw [Nat.mul_sub_left_distrib, Nat.mul_one]

private lemma card_filter_lt_le (lam : m → ℝ)
    [DecidablePred fun p : m × m ↦ lam p.1 < lam p.2] :
    (((Finset.univ : Finset (m × m)).filter (fun p ↦ lam p.1 < lam p.2)).card) * 2 ≤
      Fintype.card m * (Fintype.card m - 1) := by
  set S := (Finset.univ : Finset (m × m)).filter (fun p ↦ lam p.1 < lam p.2)
  classical
  set Off := (Finset.univ : Finset (m × m)).filter (fun p ↦ p.1 ≠ p.2)
  let swapMap : m × m ↪ m × m := ⟨Prod.swap, Prod.swap_injective⟩
  have hS_sub : S ⊆ Off := fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, fun h ↦ (h ▸ hp.2).false⟩
  have hSwap_sub : S.map swapMap ⊆ Off := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨⟨q1, q2⟩, hq, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    change q2 = q1 at h; exact (h ▸ (Finset.mem_filter.mp hq).2).false
  have hDisj : Disjoint S (S.map swapMap) := Finset.disjoint_left.mpr fun ⟨p1, p2⟩ hp1 hp2 ↦ by
    rcases Finset.mem_map.mp hp2 with ⟨⟨q1, q2⟩, hq, hswap⟩
    have hq_lt : lam q1 < lam q2 := (Finset.mem_filter.mp hq).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
    exact lt_asymm (Finset.mem_filter.mp hp1).2 hq_lt
  calc S.card * 2 = (S ∪ S.map swapMap).card := by
          rw [Finset.card_union_of_disjoint hDisj, Finset.card_map, mul_two]
    _ ≤ Off.card := Finset.card_le_card (Finset.union_subset hS_sub hSwap_sub)
    _ = Fintype.card m * (Fintype.card m - 1) := card_offDiag_pairs

/-- **Upper bound on the number of critical lines (`≤ m (m - 1)`).** -/
theorem card_ctaCritLineFinset_le (lam : m → ℝ) (u : m → EuclideanSpace ℝ m) :
    (ctaCritLineFinset lam u).card ≤ Fintype.card m * (Fintype.card m - 1) := by
  classical
  set S := (Finset.univ : Finset (m × m)).filter (fun p ↦ lam p.1 < lam p.2)
  calc (ctaCritLineFinset lam u).card
      ≤ ∑ p ∈ S,
          ({ctaCritLinePlus (lam p.1) (lam p.2) (u p.1) (u p.2),
            ctaCritLineMinus (lam p.1) (lam p.2) (u p.1) (u p.2)} :
              Finset (Set (EuclideanSpace ℝ m))).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_insert_le _ _
    _ = S.card * 2 := by simp
    _ ≤ Fintype.card m * (Fintype.card m - 1) := card_filter_lt_le lam

/-- **Exact critical-line count `m (m - 1)` for distinct positive eigenvalues.** -/
theorem card_ctaCritLineFinset_eq_of_injective {lam : m → ℝ} {u : m → EuclideanSpace ℝ m}
    (hinj : Function.Injective lam) (hpos : ∀ i : m, 0 < lam i) (hu : Orthonormal ℝ u) :
    (ctaCritLineFinset lam u).card = Fintype.card m * (Fintype.card m - 1) := by
  classical
  set S := (Finset.univ : Finset (m × m)).filter (fun p ↦ lam p.1 < lam p.2)
  let f : m × m → Finset (Set (EuclideanSpace ℝ m)) := fun p ↦
    {ctaCritLinePlus (lam p.1) (lam p.2) (u p.1) (u p.2),
      ctaCritLineMinus (lam p.1) (lam p.2) (u p.1) (u p.2)}
  have hu_ite (i k : m) : ⟪u i, u k⟫_ℝ = if i = k then 1 else 0 :=
    orthonormal_iff_ite.mp hu i k
  have hcoord (a b : ℝ) (i j k : m) :
      ⟪a • u i + b • u j, u k⟫_ℝ =
        a * (if i = k then 1 else 0) + b * (if j = k then 1 else 0) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu_ite, hu_ite]
  have hsupport (p : m × m) (hp : p ∈ S) (L : Set (EuclideanSpace ℝ m)) (hL : L ∈ f p) (k : m) :
      (∃ r ∈ L, ⟪r, u k⟫_ℝ ≠ 0) ↔ (k = p.1 ∨ k = p.2) := by
    have hne_ij : p.1 ≠ p.2 := fun h ↦ (h ▸ (Finset.mem_filter.mp hp).2).false
    have hwL := (ctaCritWeightLeft_pos (hpos p.1) (hpos p.2)).ne'
    have hwR := (ctaCritWeightRight_pos (hpos p.1) (hpos p.2)).ne'
    rcases Finset.mem_insert.mp hL with rfl | hL_minus
    · refine ⟨fun ⟨_, ⟨α, rfl⟩, hne⟩ ↦ ?_, ?_⟩
      · rw [ctaCritVecPlus_def, real_inner_smul_left, hcoord] at hne
        by_contra hk; push Not at hk
        rw [ite_eq_right_iff.mpr fun h ↦ (hk.1 h.symm).elim,
          ite_eq_right_iff.mpr fun h ↦ (hk.2 h.symm).elim, mul_zero, mul_zero, add_zero,
          mul_zero] at hne
        exact hne rfl
      · rintro (rfl | rfl)
        · refine ⟨_, ctaCritVecPlus_mem_ctaCritLinePlus _ _ _ _, ?_⟩
          rw [ctaCritVecPlus_def, hcoord, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne_ij h.symm).elim, mul_one, mul_zero, add_zero]
          exact hwL
        · refine ⟨_, ctaCritVecPlus_mem_ctaCritLinePlus _ _ _ _, ?_⟩
          rw [ctaCritVecPlus_def, hcoord, ite_eq_right_iff.mpr fun h ↦ (hne_ij h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_zero, mul_one, zero_add]
          exact hwR
    · rw [Finset.mem_singleton.mp hL_minus]; refine ⟨fun ⟨_, ⟨α, rfl⟩, hne⟩ ↦ ?_, ?_⟩
      · rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul, real_inner_smul_left, hcoord] at hne
        by_contra hk; push Not at hk
        rw [ite_eq_right_iff.mpr fun h ↦ (hk.1 h.symm).elim,
          ite_eq_right_iff.mpr fun h ↦ (hk.2 h.symm).elim, mul_zero, mul_zero, add_zero,
          mul_zero] at hne
        exact hne rfl
      · rintro (rfl | rfl)
        · refine ⟨_, ctaCritVecMinus_mem_ctaCritLineMinus _ _ _ _, ?_⟩
          rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul, hcoord,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ (hne_ij h.symm).elim, mul_one, mul_zero, add_zero]
          exact hwL
        · refine ⟨_, ctaCritVecMinus_mem_ctaCritLineMinus _ _ _ _, ?_⟩
          rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul, hcoord,
            ite_eq_right_iff.mpr fun h ↦ (hne_ij h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_zero, mul_one, zero_add]
          exact neg_ne_zero.mpr hwR
  have hPairDisj : (S : Set (m × m)).PairwiseDisjoint f := by
    intro p hp q hq hpq
    change Disjoint (f p) (f q)
    refine Finset.disjoint_left.mpr fun L hLp hLq ↦ ?_
    have hp_lt := (Finset.mem_filter.mp hp).2; have hq_lt := (Finset.mem_filter.mp hq).2
    have h1 := (hsupport q hq L hLq p.1).mp ((hsupport p hp L hLp p.1).mpr (Or.inl rfl))
    have h2 := (hsupport q hq L hLq p.2).mp ((hsupport p hp L hLp p.2).mpr (Or.inr rfl))
    rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
    · exact (hp_lt.ne (by rw [h11, h21])).elim
    · exact hpq (Prod.ext h11 h22)
    · rw [h12, h21] at hp_lt; exact lt_asymm hp_lt hq_lt
    · exact (hp_lt.ne (by rw [h12, h22])).elim
  have hf_card (p : m × m) (hp : p ∈ S) : (f p).card = 2 := Finset.card_pair fun heq ↦ by
    have hne_ij : p.1 ≠ p.2 := fun h ↦ (h ▸ (Finset.mem_filter.mp hp).2).false
    have hmem : ctaCritVecPlus (lam p.1) (lam p.2) (u p.1) (u p.2) ∈
        ctaCritLineMinus (lam p.1) (lam p.2) (u p.1) (u p.2) :=
      heq ▸ ctaCritVecPlus_mem_ctaCritLinePlus _ _ _ _
    rcases hmem with ⟨α, hα⟩
    have hi := congrArg (fun v ↦ ⟪v, u p.1⟫_ℝ) hα
    have hj := congrArg (fun v ↦ ⟪v, u p.2⟫_ℝ) hα
    dsimp only at hi hj
    rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul, real_inner_smul_left, hcoord,
      ctaCritVecPlus_def, hcoord, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne_ij h.symm).elim] at hi
    rw [ctaCritVecMinus_def, sub_eq_add_neg, ← neg_smul, real_inner_smul_left, hcoord,
      ctaCritVecPlus_def, hcoord, ite_eq_right_iff.mpr fun h ↦ (hne_ij h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hj
    have hwL_pos := ctaCritWeightLeft_pos (hpos p.1) (hpos p.2)
    have hwR_pos := ctaCritWeightRight_pos (hpos p.1) (hpos p.2)
    have hα1 : α = 1 := mul_right_cancel₀ hwL_pos.ne' (by linarith)
    rw [hα1] at hj; linarith
  have hS_card : S.card * 2 = Fintype.card m * (Fintype.card m - 1) := by
    refine le_antisymm (card_filter_lt_le lam) ?_
    let Off := (Finset.univ : Finset (m × m)).filter (fun p ↦ p.1 ≠ p.2)
    let swapMap : m × m ↪ m × m := ⟨Prod.swap, Prod.swap_injective⟩
    have hOff_sub : Off ⊆ S ∪ S.map swapMap := fun ⟨i, j⟩ hij ↦ by
      rcases lt_or_gt_of_ne (hinj.ne (Finset.mem_filter.mp hij).2) with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩)
    calc Fintype.card m * (Fintype.card m - 1) = Off.card := card_offDiag_pairs.symm
      _ ≤ (S ∪ S.map swapMap).card := Finset.card_le_card hOff_sub
      _ ≤ S.card + (S.map swapMap).card := Finset.card_union_le _ _
      _ = S.card * 2 := by rw [Finset.card_map, mul_two]
  change (S.biUnion f).card = _
  rw [Finset.card_biUnion hPairDisj, Finset.sum_congr rfl hf_card, Finset.sum_const, smul_eq_mul,
    hS_card]

end LineCounting

section ZigZagAndAttainment
variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private lemma norm_linCombo_orthonormal_sq {ui uj : EuclideanSpace ℝ m}
    (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (horth : ⟪ui, uj⟫_ℝ = 0) (a b : ℝ) :
    ‖a • ui + b • uj‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have horth_smul : ⟪a • ui, b • uj⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth_smul, ← sq, ← sq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, hui, huj, mul_one, mul_one, sq_abs, sq_abs]

private lemma ctaResidualStep_one_crit_combo {H : Matrix m m ℝ} (hH : H.IsSymm)
    {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) (hui_eig : H.toEuclideanLin ui = li • ui)
    (huj_eig : H.toEuclideanLin uj = lj • uj) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let v := ctaCritWeightLeft li lj • ui + (sgn * ctaCritWeightRight li lj) • uj
    let v_flip := ctaCritWeightLeft li lj • ui - (sgn * ctaCritWeightRight li lj) • uj
    ctaResidualStep H 1 v = ctaCritRate li lj • v_flip := by
  intro v v_flip
  set αi := ctaCritWeightLeft li lj; set αj := ctaCritWeightRight li lj
  have hsum_pos : 0 < li + lj := add_pos hli hlj
  have hHv : H.toEuclideanLin v = (αi * li) • ui + (sgn * αj * lj) • uj := by
    rw [show v = αi • ui + (sgn * αj) • uj from rfl, map_add, map_smul, map_smul, hui_eig,
      huj_eig, smul_smul, smul_smul, mul_assoc]
  have hsq_i : αi ^ 2 = lj / (li + lj) := ctaCritWeightLeft_sq hli.le hlj.le
  have hsq_j : αj ^ 2 = li / (li + lj) := ctaCritWeightRight_sq hli.le hlj.le
  have hφ1 : ctaMoment H v 1 = 2 * li * lj / (li + lj) := by
    rw [ctaMoment_one_eq_inner, hHv]
    change ⟪αi • ui + (sgn * αj) • uj, (αi * li) • ui + (sgn * αj * lj) • uj⟫_ℝ = _
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hui_norm, huj_norm, horth, real_inner_comm ui uj, one_pow, mul_one, mul_zero]
    rw [show αi * li * αi = αi ^ 2 * li by ring,
      show sgn * αj * lj * (sgn * αj) = αj ^ 2 * lj by linear_combination (αj ^ 2 * lj) * hsgn,
      hsq_i, hsq_j]
    field_simp [hsum_pos.ne']
    ring
  have hφ2 : ctaMoment H v 2 = li * lj := by
    rw [ctaMoment_two_eq_norm_sq hH, hHv, norm_linCombo_orthonormal_sq hui_norm huj_norm horth,
      mul_pow αi li,
      show (sgn * αj * lj) ^ 2 = αj ^ 2 * lj ^ 2 by linear_combination (αj ^ 2 * lj ^ 2) * hsgn,
      hsq_i, hsq_j]
    field_simp [hsum_pos.ne']
  have hcoeff : ctaStep1Coeff H v = 2 / (li + lj) := by
    rw [ctaStep1Coeff_def, hφ1, hφ2]; field_simp [hsum_pos.ne', (mul_pos hli hlj).ne']
  rw [ctaResidualStep_one hH v, hcoeff, hHv]
  change (αi • ui + (sgn * αj) • uj) - (2 / (li + lj)) • ((αi * li) • ui + (sgn * αj * lj) • uj) =
    ctaCritRate li lj • (αi • ui - (sgn * αj) • uj)
  rw [smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
  have hsum' : lj + li ≠ 0 := by linarith
  have hc1 : αi - 2 / (li + lj) * (αi * li) = ctaCritRate li lj * αi := by
    rw [ctaCritRate_def]; field_simp [hsum_pos.ne', hsum']; ring
  have hc2 : sgn * αj - 2 / (li + lj) * (sgn * αj * lj) = -(ctaCritRate li lj * (sgn * αj)) := by
    rw [ctaCritRate_def]; field_simp [hsum_pos.ne', hsum']; ring
  apply WithLp.ofLp_injective 2; ext k
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (ui.ofLp k) * hc1 + (uj.ofLp k) * hc2

/-- **Zig-zag step from `ctaCritVecPlus` to `ctaCritVecMinus`.** -/
theorem ctaResidualStep_one_smul_ctaCritVecPlus {H : Matrix m m ℝ} (hH : H.IsSymm)
    {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) (hui_eig : H.toEuclideanLin ui = li • ui)
    (huj_eig : H.toEuclideanLin uj = lj • uj) (α : ℝ) :
    ctaResidualStep H 1 (α • ctaCritVecPlus li lj ui uj) =
      (α * ctaCritRate li lj) • ctaCritVecMinus li lj ui uj := by
  have h1 := ctaResidualStep_one_crit_combo hH hli hlj hui_norm huj_norm horth hui_eig huj_eig 1
    (one_pow 2)
  dsimp only at h1; simp only [one_mul, ← ctaCritVecPlus_def, ← ctaCritVecMinus_def] at h1
  rw [ctaResidualStep_one_smul, h1, smul_smul]

/-- **Zig-zag step from `ctaCritVecMinus` to `ctaCritVecPlus`.** -/
theorem ctaResidualStep_one_smul_ctaCritVecMinus {H : Matrix m m ℝ} (hH : H.IsSymm)
    {li lj : ℝ} (hli : 0 < li) (hlj : 0 < lj)
    {ui uj : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) (hui_eig : H.toEuclideanLin ui = li • ui)
    (huj_eig : H.toEuclideanLin uj = lj • uj) (α : ℝ) :
    ctaResidualStep H 1 (α • ctaCritVecMinus li lj ui uj) =
      (α * ctaCritRate li lj) • ctaCritVecPlus li lj ui uj := by
  have h1 := ctaResidualStep_one_crit_combo hH hli hlj hui_norm huj_norm horth hui_eig huj_eig (-1)
    (by norm_num)
  dsimp only at h1
  have hv1 : ctaCritWeightLeft li lj • ui + (-1 * ctaCritWeightRight li lj) • uj =
      ctaCritVecMinus li lj ui uj := by
    rw [ctaCritVecMinus_def, sub_eq_add_neg, neg_one_mul, neg_smul]
  have hv2 : ctaCritWeightLeft li lj • ui - (-1 * ctaCritWeightRight li lj) • uj =
      ctaCritVecPlus li lj ui uj := by
    rw [ctaCritVecPlus_def, neg_one_mul, neg_smul, sub_neg_eq_add]
  rw [hv1, hv2] at h1
  rw [ctaResidualStep_one_smul, h1, smul_smul]

/-- **Exact `k`-step residual norm decay on `ij`-critical lines.** -/
theorem norm_ctaResidualSeq_one_of_mem_ctaCritLine {H : Matrix m m ℝ} (hH : H.IsSymm)
    {li lj : ℝ} (hli : 0 < li) (hlij : li < lj)
    {ui uj r₀ : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) (hui_eig : H.toEuclideanLin ui = li • ui)
    (huj_eig : H.toEuclideanLin uj = lj • uj)
    (hr₀ : r₀ ∈ ctaCritLinePlus li lj ui uj ∪ ctaCritLineMinus li lj ui uj) (k : ℕ) :
    ‖ctaResidualSeq H 1 r₀ k‖ = (ctaCritRate li lj) ^ k * ‖r₀‖ := by
  have hlj : 0 < lj := hli.trans hlij
  have hρ_pos : 0 < ctaCritRate li lj := (ctaCritRate_mem_Ioo hli hlij).1
  have hnorm_p := norm_ctaCritVecPlus hli hlj hui_norm huj_norm horth
  have hnorm_m := norm_ctaCritVecMinus hli hlj hui_norm huj_norm horth
  have hzig : ∀ n : ℕ, ∀ α : ℝ,
      (ctaResidualSeq H 1 (α • ctaCritVecPlus li lj ui uj) n =
          (α * (ctaCritRate li lj) ^ n) •
            (if Even n then ctaCritVecPlus li lj ui uj else ctaCritVecMinus li lj ui uj)) ∧
      (ctaResidualSeq H 1 (α • ctaCritVecMinus li lj ui uj) n =
          (α * (ctaCritRate li lj) ^ n) •
            (if Even n then ctaCritVecMinus li lj ui uj else ctaCritVecPlus li lj ui uj)) := by
    intro n; induction n with
    | zero => intro α; simp
    | succ n ih =>
      intro α; obtain ⟨ih_p, ih_m⟩ := ih α; have hpar := Nat.even_add_one (n := n)
      refine ⟨?_, ?_⟩
      · rw [ctaResidualSeq_succ, ih_p]
        by_cases hn : Even n
        · simp only [hn, ↓reduceIte, hpar, not_true_eq_false]
          rw [ctaResidualStep_one_smul_ctaCritVecPlus hH hli hlj hui_norm huj_norm horth hui_eig
            huj_eig, mul_assoc, ← pow_succ]
        · simp only [hn, ↓reduceIte, hpar, not_false_eq_true]
          rw [ctaResidualStep_one_smul_ctaCritVecMinus hH hli hlj hui_norm huj_norm horth hui_eig
            huj_eig, mul_assoc, ← pow_succ]
      · rw [ctaResidualSeq_succ, ih_m]
        by_cases hn : Even n
        · simp only [hn, ↓reduceIte, hpar, not_true_eq_false]
          rw [ctaResidualStep_one_smul_ctaCritVecMinus hH hli hlj hui_norm huj_norm horth hui_eig
            huj_eig, mul_assoc, ← pow_succ]
        · simp only [hn, ↓reduceIte, hpar, not_false_eq_true]
          rw [ctaResidualStep_one_smul_ctaCritVecPlus hH hli hlj hui_norm huj_norm horth hui_eig
            huj_eig, mul_assoc, ← pow_succ]
  have hu1 : ‖if Even k then ctaCritVecPlus li lj ui uj else ctaCritVecMinus li lj ui uj‖ = 1 := by
    split_ifs <;> assumption
  have hu2 : ‖if Even k then ctaCritVecMinus li lj ui uj else ctaCritVecPlus li lj ui uj‖ = 1 := by
    split_ifs <;> assumption
  rcases hr₀ with ⟨α, rfl⟩ | ⟨α, rfl⟩
  · rw [(hzig k α).1, norm_smul, norm_smul, hu1, hnorm_p, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ_pos k), mul_comm]
  · rw [(hzig k α).2, norm_smul, norm_smul, hu2, hnorm_m, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ_pos k), mul_comm]

/-- **Worst-case Kantorovich rate attainment on extreme critical lines.** -/
theorem exists_mem_ctaCritLine_norm_ctaResidualSeq_one_eq_kantorovich [Nonempty m]
    {H : Matrix m m ℝ} (hH : H.PosDef) (hκ : 1 < H.l2CondNumber) :
    let lam := hH.isHermitian.eigenvalues
    let u := hH.isHermitian.eigenvectorBasis
    ∃ i_min i_max : m,
      lam i_min = sInf (Set.range lam) ∧
      lam i_max = sSup (Set.range lam) ∧
      lam i_min < lam i_max ∧
      ctaCritLinePlus (lam i_min) (lam i_max) (u i_min) (u i_max) ∈ ctaCritLineFinset lam u ∧
      ctaCritLineMinus (lam i_min) (lam i_max) (u i_min) (u i_max) ∈ ctaCritLineFinset lam u ∧
      ∀ r₀ ∈ ctaCritLinePlus (lam i_min) (lam i_max) (u i_min) (u i_max) ∪
          ctaCritLineMinus (lam i_min) (lam i_max) (u i_min) (u i_max),
        ∀ k : ℕ,
          ‖ctaResidualSeq H 1 r₀ k‖ =
            ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ k * ‖r₀‖ := by
  intro lam u
  obtain ⟨hμ_pos, ⟨i_min, hi_min⟩, ⟨i_max, hi_max⟩, -, -, -, hcond⟩ :=
    posDef_opNorm_inv_and_cond_eq_eigenvalues hH
  have hSymm : H.IsSymm := isSymm_of_posDef_real' hH
  have hlt : lam i_min < lam i_max := by
    change hH.isHermitian.eigenvalues i_min < hH.isHermitian.eigenvalues i_max
    rw [hi_min, hi_max]
    exact (one_lt_div hμ_pos).mp (hcond ▸ hκ)
  have horth_u : Orthonormal ℝ u := hH.isHermitian.eigenvectorBasis.orthonormal
  have heig_u (j : m) : H.toEuclideanLin (u j) = (lam j) • u j :=
    WithLp.ofLp_injective 2 (by simpa [u, lam] using hH.isHermitian.mulVec_eigenvectorBasis j)
  have hrate : ctaCritRate (lam i_min) (lam i_max) =
      (H.l2CondNumber - 1) / (H.l2CondNumber + 1) := by
    change ctaCritRate (hH.isHermitian.eigenvalues i_min) (hH.isHermitian.eigenvalues i_max) = _
    rw [ctaCritRate_eq_ctaCritCond (hH.eigenvalues_pos i_min).ne'
      (add_pos (hH.eigenvalues_pos i_min) (hH.eigenvalues_pos i_max)).ne',
      ctaCritCond_def, hi_min, hi_max, ← hcond]
  refine ⟨i_min, i_max, hi_min, hi_max, hlt,
    mem_ctaCritLineFinset_iff.mpr ⟨i_min, i_max, hlt, Or.inl rfl⟩,
    mem_ctaCritLineFinset_iff.mpr ⟨i_min, i_max, hlt, Or.inr rfl⟩, fun r₀ hr₀ k ↦ ?_⟩
  rw [← hrate]
  exact norm_ctaResidualSeq_one_of_mem_ctaCritLine hSymm (hH.eigenvalues_pos i_min) hlt
    (horth_u.1 i_min) (horth_u.1 i_max) (horth_u.2 fun h ↦ (h ▸ hlt).false)
    (heig_u i_min) (heig_u i_max) hr₀ k

/-- **Two-step convex-combination exact cancellation on `ij`-critical lines.** -/
theorem ctaResidualStep_one_convexCombo_eq_zero_of_mem_ctaCritLine {H : Matrix m m ℝ}
    (hH : H.IsSymm) {li lj : ℝ} (hli : 0 < li) (hlij : li < lj)
    {ui uj rk : EuclideanSpace ℝ m} (hui_norm : ‖ui‖ = 1) (huj_norm : ‖uj‖ = 1)
    (horth : ⟪ui, uj⟫_ℝ = 0) (hui_eig : H.toEuclideanLin ui = li • ui)
    (huj_eig : H.toEuclideanLin uj = lj • uj)
    (hrk : rk ∈ ctaCritLinePlus li lj ui uj ∪ ctaCritLineMinus li lj ui uj) :
    let α_star := ctaCritCancelCoeff li lj
    ctaResidualStep H 1 (α_star • rk + (1 - α_star) • ctaResidualStep H 1 rk) = 0 := by
  intro α_star; have hlj : 0 < lj := hli.trans hlij; set ρ := ctaCritRate li lj
  have hden_ne : ρ + 1 ≠ 0 := by linarith [(ctaCritRate_mem_Ioo hli hlij).1]
  have hc1 : α_star + (1 - α_star) * ρ = 2 * ρ / (ρ + 1) := by
    change ρ / (ρ + 1) + (1 - ρ / (ρ + 1)) * ρ = 2 * ρ / (ρ + 1); field_simp [hden_ne]; ring
  have hc2 : α_star - (1 - α_star) * ρ = 0 := by
    change ρ / (ρ + 1) - (1 - ρ / (ρ + 1)) * ρ = 0; field_simp [hden_ne]; ring
  have hvan (c : ℝ) : ctaResidualStep H 1 (c • ui) = 0 := by
    rw [ctaResidualStep_one_smul, ctaResidualStep_one_of_eigenvector_ne_zero hli.ne' hui_eig,
      smul_zero]
  rcases hrk with ⟨α, rfl⟩ | ⟨α, rfl⟩
  · convert hvan (α * (2 * ρ / (ρ + 1)) * ctaCritWeightLeft li lj) using 2
    rw [ctaResidualStep_one_smul_ctaCritVecPlus hH hli hlj hui_norm huj_norm horth hui_eig
      huj_eig α, ctaCritVecPlus_def, ctaCritVecMinus_def]
    apply WithLp.ofLp_injective 2; ext l
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (α * ctaCritWeightLeft li lj * ui.ofLp l) * hc1 +
      (α * ctaCritWeightRight li lj * uj.ofLp l) * hc2
  · convert hvan (α * (2 * ρ / (ρ + 1)) * ctaCritWeightLeft li lj) using 2
    rw [ctaResidualStep_one_smul_ctaCritVecMinus hH hli hlj hui_norm huj_norm horth hui_eig
      huj_eig α, ctaCritVecMinus_def, ctaCritVecPlus_def]
    apply WithLp.ofLp_injective 2; ext l
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (α * ctaCritWeightLeft li lj * ui.ofLp l) * hc1 -
      (α * ctaCritWeightRight li lj * uj.ofLp l) * hc2

end ZigZagAndAttainment

/-! ### Quadratic Convex-Combination Step Optimization and `Fin 2` Benchmark -/

section QuadraticConvexComboAndBenchmark
section QuadraticMin
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Clamped quadratic minimizer coefficient $\alpha_* \in [0, 1]$ minimizing
$\|\alpha F_t(r) + (1 - \alpha) F_t(r')\|_2$ over $\alpha \in [0, 1]$ where $r' = F_t(r)$. -/
noncomputable def ctaFirstOrderOptComboCoeff (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) : ℝ :=
  let u := ctaResidualStep H t r; let v := ctaResidualStep H t u
  if u = v then 0 else max 0 (min 1 (⟪v, v - u⟫_ℝ / ‖u - v‖ ^ 2))
/-- Definitional expansion of `ctaFirstOrderOptComboCoeff`. -/
theorem ctaFirstOrderOptComboCoeff_def (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaFirstOrderOptComboCoeff H t r =
      let u := ctaResidualStep H t r; let v := ctaResidualStep H t u
      if u = v then 0 else max 0 (min 1 (⟪v, v - u⟫_ℝ / ‖u - v‖ ^ 2)) := rfl

/-- `ctaFirstOrderOptComboCoeff` always lies in `[0, 1]`. -/
theorem ctaFirstOrderOptComboCoeff_mem_Icc (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaFirstOrderOptComboCoeff H t r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ctaFirstOrderOptComboCoeff_def]; dsimp only
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Convex combination iterate $\overline{r} = \alpha_* r + (1 - \alpha_*) F_t(r)$ using the
optimal `[0, 1]` quadratic weight `ctaFirstOrderOptComboCoeff`. -/
noncomputable def ctaFirstOrderOptCombo (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  let α := ctaFirstOrderOptComboCoeff H t r
  α • r + (1 - α) • ctaResidualStep H t r
/-- Definitional expansion of `ctaFirstOrderOptCombo`. -/
theorem ctaFirstOrderOptCombo_def (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaFirstOrderOptCombo H t r =
      ctaFirstOrderOptComboCoeff H t r • r +
        (1 - ctaFirstOrderOptComboCoeff H t r) • ctaResidualStep H t r := rfl

/-- **Global minimization of $\|\alpha F_t(r) + (1 - \alpha) F_t(F_t(r))\|$ over `[0, 1]`.** -/
theorem norm_ctaFirstOrderOptComboCoeff_le_of_mem_Icc (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let α_star := ctaFirstOrderOptComboCoeff H t r
    let u := ctaResidualStep H t r
    let v := ctaResidualStep H t u
    ‖α_star • u + (1 - α_star) • v‖ ≤ ‖α • u + (1 - α) • v‖ := by
  intro α_star u v
  have hlin (β : ℝ) : β • u + (1 - β) • v = v + β • (u - v) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  by_cases huv : u = v
  · rw [hlin, hlin, huv, sub_self, smul_zero, smul_zero]
  · have hα_star : α_star = max 0 (min 1 (⟪v, v - u⟫_ℝ / ‖u - v‖ ^ 2)) := by
      rw [show α_star = ctaFirstOrderOptComboCoeff H t r from rfl, ctaFirstOrderOptComboCoeff_def]
      exact ite_eq_right_iff.mpr fun h ↦ (huv h).elim
    set d := u - v
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    set c := ⟪v, v - u⟫_ℝ / ‖d‖ ^ 2
    have hquad (β : ℝ) : ‖v + β • d‖ ^ 2 =
        ‖v‖ ^ 2 - c ^ 2 * ‖d‖ ^ 2 + ‖d‖ ^ 2 * (β - c) ^ 2 := by
      have hexp : ‖v + β • d‖ ^ 2 = ‖v‖ ^ 2 + 2 * β * ⟪v, d⟫_ℝ + β ^ 2 * ‖d‖ ^ 2 := by
        rw [@norm_add_sq_real (EuclideanSpace ℝ m), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]; ring
      rw [hexp, show ⟪v, d⟫_ℝ = -⟪v, v - u⟫_ℝ by
        rw [show d = -(v - u) by simp [d], inner_neg_right],
        ← div_mul_cancel₀ ⟪v, v - u⟫_ℝ hd_pos.ne']; ring
    have habs_le : |α_star - c| ≤ |α - c| := by
      rw [hα_star]
      rcases le_total c 0 with hc0 | hc0
      · rw [min_eq_right (hc0.trans zero_le_one), max_eq_left hc0, zero_sub, abs_neg,
          abs_of_nonpos hc0, abs_of_nonneg (by linarith [hα.1])]; linarith [hα.1]
      · rcases le_total c 1 with hc1 | hc1
        · rw [min_eq_right hc1, max_eq_right hc0, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left hc1, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith [hα.2])]; linarith [hα.2]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hlin, hlin, hquad, hquad]
    have hpow : (α_star - c) ^ 2 ≤ (α - c) ^ 2 := by
      rw [← sq_abs (α_star - c), ← sq_abs (α - c)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    nlinarith

/-- Endpoint bound `‖α_* F_t(r) + (1 - α_*) F_t(F_t(r))‖ ≤ min ‖F_t(r)‖ ‖F_t(F_t(r))‖`. -/
theorem norm_ctaFirstOrderOptComboCoeff_le_min (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) :
    let α_star := ctaFirstOrderOptComboCoeff H t r
    let u := ctaResidualStep H t r
    let v := ctaResidualStep H t u
    ‖α_star • u + (1 - α_star) • v‖ ≤ min ‖u‖ ‖v‖ := by
  intro α_star u v; refine le_min ?_ ?_
  · have h1 := norm_ctaFirstOrderOptComboCoeff_le_of_mem_Icc H t r (α := 1) ⟨zero_le_one, le_rfl⟩
    dsimp only at h1; simpa [α_star, u, v] using h1
  · have h0 := norm_ctaFirstOrderOptComboCoeff_le_of_mem_Icc H t r (α := 0) ⟨le_rfl, zero_le_one⟩
    dsimp only at h0; simpa [α_star, u, v] using h0

end QuadraticMin

section FinTwoBenchmark

/-- **Concrete `2 × 2` critical-line benchmark on `diagonal ![1, 5]`.** -/
theorem ctaCritLine_diagonal_one_five :
    let lam : Fin 2 → ℝ := ![(1 : ℝ), 5]
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal lam
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let rPlus := ctaCritVecPlus 1 5 (u 0) (u 1)
    let rMinus := ctaCritVecMinus 1 5 (u 0) (u 1)
    H.PosDef ∧ H.l2CondNumber = 5 ∧ ctaCritWeightLeft 1 5 = Real.sqrt (5 / 6) ∧
      ctaCritWeightRight 1 5 = Real.sqrt (1 / 6) ∧ ctaCritRate 1 5 = 2 / 3 ∧
      ctaCritCancelCoeff 1 5 = 2 / 5 ∧ ‖rPlus‖ = 1 ∧ ‖rMinus‖ = 1 ∧
      (ctaCritLineFinset lam u).card = 2 ∧
      ctaResidualStep H 1 rPlus = (2 / 3 : ℝ) • rMinus ∧
      ctaResidualStep H 1 rMinus = (2 / 3 : ℝ) • rPlus ∧
      (∀ k : ℕ, ‖ctaResidualSeq H 1 rPlus k‖ = (2 / 3 : ℝ) ^ k) ∧
      ctaResidualStep H 1 ((2 / 5 : ℝ) • rPlus + (3 / 5 : ℝ) • ctaResidualStep H 1 rPlus) = 0 := by
  dsimp only
  set lam : Fin 2 → ℝ := ![(1 : ℝ), 5]; set H : Matrix (Fin 2) (Fin 2) ℝ := diagonal lam
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  set rPlus := ctaCritVecPlus 1 5 (u 0) (u 1); set rMinus := ctaCritVecMinus 1 5 (u 0) (u 1)
  have hPosDef : H.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [lam]
  have hSymm : H.IsSymm := isSymm_diagonal lam
  have hHinv : H⁻¹ = diagonal ![(1 : ℝ), 1 / 5] := Matrix.inv_eq_right_inv <| by
    rw [show H = diagonal ![(1 : ℝ), 5] from rfl, diagonal_mul_diagonal]
    rw [show (fun i : Fin 2 ↦ (![(1 : ℝ), 5] i) * (![(1 : ℝ), 1 / 5] i)) = 1 by
      funext i; fin_cases i <;> norm_num]; rfl
  have hnormH : ‖H‖ = 5 := by
    rw [show H = diagonal ![(1 : ℝ), 5] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(1 : ℝ), 5] 1)
    fin_cases i <;> norm_num
  have hnormHinv : ‖H⁻¹‖ = 1 := by
    rw [hHinv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(1 : ℝ), 1 / 5] 0)
    fin_cases i <;> norm_num
  have hcond : H.l2CondNumber = 5 := by rw [l2CondNumber_def, hnormH, hnormHinv, mul_one]
  have horth_u : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [show u j = EuclideanSpace.single j 1 from rfl, EuclideanSpace.inner_single_right]
    fin_cases i <;> fin_cases j <;> simp [u, EuclideanSpace.single]
  have hu0 : ‖u 0‖ = 1 := horth_u.1 0; have hu1 : ‖u 1‖ = 1 := horth_u.1 1
  have hu01 : ⟪u 0, u 1⟫_ℝ = 0 := horth_u.2 (by decide)
  have heig0 : H.toEuclideanLin (u 0) = (1 : ℝ) • u 0 := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;> simp [H, lam, u, EuclideanSpace.single, mulVec_diagonal]
  have heig1 : H.toEuclideanLin (u 1) = (5 : ℝ) • u 1 := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;> simp [H, lam, u, EuclideanSpace.single, mulVec_diagonal]
  have hinj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpos_lam : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hcard : (ctaCritLineFinset lam u).card = 2 := by
    simpa using card_ctaCritLineFinset_eq_of_injective hinj hpos_lam horth_u
  have hrate : ctaCritRate 1 5 = 2 / 3 := by rw [ctaCritRate_def]; norm_num
  have hcancel : ctaCritCancelCoeff 1 5 = 2 / 5 := by
    rw [ctaCritCancelCoeff_eq_div zero_lt_one (by norm_num)]; norm_num
  have hnorm_p : ‖rPlus‖ = 1 := norm_ctaCritVecPlus zero_lt_one (by norm_num) hu0 hu1 hu01
  have hnorm_m : ‖rMinus‖ = 1 := norm_ctaCritVecMinus zero_lt_one (by norm_num) hu0 hu1 hu01
  have hstep_p : ctaResidualStep H 1 rPlus = (2 / 3 : ℝ) • rMinus := by
    simpa [rPlus, rMinus, hrate] using ctaResidualStep_one_smul_ctaCritVecPlus hSymm
      zero_lt_one (by norm_num) hu0 hu1 hu01 heig0 heig1 1
  have hstep_m : ctaResidualStep H 1 rMinus = (2 / 3 : ℝ) • rPlus := by
    simpa [rPlus, rMinus, hrate] using ctaResidualStep_one_smul_ctaCritVecMinus hSymm
      zero_lt_one (by norm_num) hu0 hu1 hu01 heig0 heig1 1
  have hseq_p : ∀ k : ℕ, ‖ctaResidualSeq H 1 rPlus k‖ = (2 / 3 : ℝ) ^ k := fun k ↦ by
    simpa [rPlus, hrate, hnorm_p] using norm_ctaResidualSeq_one_of_mem_ctaCritLine hSymm
      zero_lt_one (by norm_num) hu0 hu1 hu01 heig0 heig1
      (Or.inl (ctaCritVecPlus_mem_ctaCritLinePlus 1 5 (u 0) (u 1))) k
  have hcombo0 :
      ctaResidualStep H 1 ((2 / 5 : ℝ) • rPlus + (3 / 5 : ℝ) • ctaResidualStep H 1 rPlus) = 0 := by
    have hc := ctaResidualStep_one_convexCombo_eq_zero_of_mem_ctaCritLine hSymm zero_lt_one
      (by norm_num) hu0 hu1 hu01 heig0 heig1
      (Or.inl (ctaCritVecPlus_mem_ctaCritLinePlus 1 5 (u 0) (u 1)))
    dsimp only at hc; rwa [hcancel, show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num] at hc
  exact ⟨hPosDef, hcond, by rw [ctaCritWeightLeft_def]; norm_num,
    by rw [ctaCritWeightRight_def]; norm_num, hrate, hcancel, hnorm_p, hnorm_m, hcard,
    hstep_p, hstep_m, hseq_p, hcombo0⟩

end FinTwoBenchmark
end QuadraticConvexComboAndBenchmark
end CriticalLineDynamics

end Papers.arxiv_2304_12168
