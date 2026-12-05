module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LogDetConjugate
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2306_04084.DagProblem

import Mathlib.Data.EReal.BigOperators
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Fenchel Dual Problem, Weak Duality, and Rockafellar Qualification (`arXiv:2306.04084v1`)

This module formalizes the Fenchel dual problem `(6)`, KKT sufficiency and primal recovery `(7)`,
and the Fenchel–Rockafellar formulation of `(5)` with Slater/Rockafellar qualification from
Sections 3.1 and 3.2 of Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, *Modelling the
discretization error of initial value problems using the Wishart distribution*
(`arXiv:2306.04084v1`):

1. **Dual feasibility (, equation `(8)`, lines 442–450)**:
   `dagDualFeasible`, characterizing arc families $Y \in (\mathbb{S}_+^p)^E$ with
   $\sum_{e \in E} b_{ie} Y_e \prec k_i S_i$ for all non-root $i$.
2. **Fenchel dual problem (, equation `(6)`, lines 398–417)**:
   `dagDualPenaltyEReal` and `dagDualObj`, proving finiteness on PSD arc families iff
   `dagDualFeasible` holds (`dagDualPenaltyEReal_lt_top_iff`).
3. **Primal recovery `(7)`, weak duality, and KKT sufficiency (lines 419–435)**:
   `dagPrimalRecovery`, `posDef_dagPrimalRecovery`, `dagDualObj_le_dagPrimalObj`, and
   `dagPrimalRecovery_isMinOn_of_complementarySlackness`.
4. **Fenchel–Rockafellar formulation and Slater qualification**:
   formulates `(5)` on `Fin n → Matrix.SymmFrobenius (Fin p)` via `dagIncidenceCLM`,
   `dagPrimalF`, and `dagPrimalG`; establishes equivalence with `(4)`
   (`fenchelPrimalVal_dagPrimalF_dagPrimalG`), convexity of epigraphs (`convex_epigraph_dagPrimalF`,
   `convex_epigraph_dagPrimalG`), and Rockafellar's continuity qualification
   (`hasFenchelQualification_dagPrimal`) via topological numbering on any rooted DAG.

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **Dual feasibility & objective**: `dagDualFeasible`, `dagDualFeasible_def`,
  `dagDualFeasible_iff`, `dagDualFeasible_iff_scaled`, `dagDualPenaltyEReal`,
  `dagDualPenaltyEReal_def`, `dagDualObj`, `dagDualObj_def`, `dagDualPenaltyEReal_lt_top_iff`,
  `dagDualPenaltyEReal_eq_neg_coe_dagDualObj`.
* **Primal recovery & weak duality**: `dagPrimalRecovery`, `dagPrimalRecovery_def`,
  `dagPrimalRecovery_zero`, `dagPrimalRecovery_succ`, `posDef_dagPrimalRecovery`,
  `dagDualObj_le_dagPrimalObj`, `dagPrimalRecovery_isMinOn_of_complementarySlackness`.
* **Fenchel–Rockafellar formulation & qualification**: `dagIncidenceCLM`,
  `dagIncidenceCLM_apply`, `dagPrimalF`, `dagPrimalF_def`, `dagPrimalG`, `dagPrimalG_def`,
  `fenchelPrimalVal_dagPrimalF_dagPrimalG`, `convex_epigraph_dagPrimalF`,
  `convex_epigraph_dagPrimalG`, `hasFenchelQualification_dagPrimal`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 3.1 & 3.2):
  * Lines 367–394 (, equation `(5)`): `dagIncidenceCLM`, `dagPrimalF`,
    `dagPrimalG`, `fenchelPrimalVal_dagPrimalF_dagPrimalG`, `hasFenchelQualification_dagPrimal`.
  * Lines 398–417 (, equation `(6)`): `dagDualPenaltyEReal`, `dagDualObj`,
    `dagDualPenaltyEReal_lt_top_iff`, `dagDualPenaltyEReal_eq_neg_coe_dagDualObj`.
  * Lines 419–435 (KKT condition and Equation `(7)`): `dagPrimalRecovery`,
    `posDef_dagPrimalRecovery`, `dagDualObj_le_dagPrimalObj`,
    `dagPrimalRecovery_isMinOn_of_complementarySlackness`.
  * Lines 442–450 (, equation `(8)`): `dagDualFeasible`,
    `dagDualFeasible_iff_scaled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open Finset Function Filter Set Topology
open scoped MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Dual Feasibility -/

section DualFeasible

/-- Dual feasibility for the Fenchel dual problem: every arc matrix
`Y e` is positive semidefinite, and for every non-root vertex `i : Fin n`,
`∑ e : G.arcSet, digraphIncidence G i.succ e • Y e ≺ k i • S i` in the strict Loewner order. -/
def dagDualFeasible {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ e : G.arcSet, (Y e).PosSemidef) ∧
    (∀ i : Fin n, (k i • S i - ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).PosDef)

/-- Definitional unfolding of `dagDualFeasible`. -/
theorem dagDualFeasible_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    dagDualFeasible G k S Y =
      ((∀ e : G.arcSet, (Y e).PosSemidef) ∧
        (∀ i : Fin n,
          (k i • S i - ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).PosDef)) :=
  (rfl)

/-- Characterization of `dagDualFeasible`. -/
@[simp, grind =]
theorem dagDualFeasible_iff {p n : ℕ} {G : Digraph (Fin (n + 1))} {k : Fin n → ℝ}
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} :
    dagDualFeasible G k S Y ↔
      (∀ e : G.arcSet, (Y e).PosSemidef) ∧
        (∀ i : Fin n,
          (k i • S i - ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).PosDef) :=
  Iff.rfl

private lemma posDef_smul_sub_iff_scaled {p : ℕ} {c : ℝ} (hc : 0 < c)
    (A B : Matrix (Fin p) (Fin p) ℝ) :
    (c • A - B).PosDef ↔ (A - (1 / c) • B).PosDef := by
  have h1 : c • (A - (1 / c) • B) = c • A - B := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hc.ne', one_smul]
  have h2 : (1 / c) • (c • A - B) = A - (1 / c) • B := by
    rw [smul_sub, smul_smul, one_div_mul_cancel hc.ne', one_smul]
  exact ⟨fun h ↦ h2 ▸ h.smul (one_div_pos.mpr hc), fun h ↦ h1 ▸ h.smul hc⟩

/-- Scaled characterization of `dagDualFeasible` when `∀ i, 0 < k i`, expressing the strict
Loewner constraint at each non-root vertex `i` as
`(S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).PosDef`. -/
theorem dagDualFeasible_iff_scaled {p n : ℕ} {G : Digraph (Fin (n + 1))} {k : Fin n → ℝ}
    (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} :
    dagDualFeasible G k S Y ↔
      (∀ e : G.arcSet, (Y e).PosSemidef) ∧
        (∀ i : Fin n,
          (S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).PosDef) := by
  rw [dagDualFeasible_iff]
  exact and_congr_right' (forall_congr' fun i ↦ posDef_smul_sub_iff_scaled (hk i) (S i) _)

end DualFeasible

/-! ### 2. Fenchel Dual Problem -/

section DualProblem

/-- Extended-real Fenchel dual penalty (the negative of `\eqref{prob:form4}`), defined via the
Legendre–Fenchel conjugate `Matrix.negLogDetConjugateEReal` of the log-determinant barrier. -/
def dagDualPenaltyEReal {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : EReal :=
  ((∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace : ℝ) : EReal) +
    ∑ i : Fin n, (k i : EReal) *
      Matrix.negLogDetConjugateEReal
        ((1 / k i) • (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) - S i)

/-- Definitional unfolding of `dagDualPenaltyEReal`. -/
theorem dagDualPenaltyEReal_def {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    dagDualPenaltyEReal G Γ k S Y =
      ((∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace : ℝ) : EReal) +
        ∑ i : Fin n, (k i : EReal) *
          Matrix.negLogDetConjugateEReal
            ((1 / k i) • (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) - S i) :=
  (rfl)

/-- Real-valued Fenchel dual objective function on the dual-feasible domain:
`-∑ e, tr(b_{0e} Y_e Γ⁻¹) + ∑ i, k_i (log det(S_i - k_i⁻¹ ∑ e, b_{ie} Y_e) + p)`. -/
def dagDualObj {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
    ∑ i : Fin n,
      k i *
        (Real.log (S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det +
          (p : ℝ))

/-- Definitional unfolding of `dagDualObj`. -/
theorem dagDualObj_def {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    dagDualObj G Γ k S Y =
      -(∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
        ∑ i : Fin n,
          k i *
            (Real.log (S i - (1 / k i) •
              ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ)) :=
  (rfl)

private lemma sum_ereal_ne_bot_and_lt_top_iff {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ x ∈ s, f x ≠ ⊥) :
    (∑ x ∈ s, f x ≠ ⊥) ∧ ((∑ x ∈ s, f x < ⊤) ↔ ∀ x ∈ s, f x < ⊤) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha : f a ≠ ⊥ := hne a (Finset.mem_insert_self a t)
    have ht : ∀ x ∈ t, f x ≠ ⊥ := fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)
    obtain ⟨hsum_ne, hsum_lt⟩ := ih ht
    rw [Finset.sum_insert hat]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨ha, hsum_ne⟩, ?_⟩
    rw [lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top₂ ha hsum_ne,
      ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, hsum_lt, Finset.forall_mem_insert]

/-- For positive weights `hk : ∀ i, 0 < k i` and a family of positive-semidefinite arc matrices
`hY : ∀ e, (Y e).PosSemidef`, the extended-real Fenchel dual penalty `dagDualPenaltyEReal` is
finite (`< ⊤`) if and only if `Y` satisfies `dagDualFeasible G k S Y`. -/
theorem dagDualPenaltyEReal_lt_top_iff {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : ∀ e : G.arcSet, (Y e).PosSemidef) :
    dagDualPenaltyEReal G Γ k S Y < ⊤ ↔ dagDualFeasible G k S Y := by
  let X : Fin n → Matrix (Fin p) (Fin p) ℝ :=
    fun i ↦ (1 / k i) • (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) - S i
  let f : Fin n → EReal := fun i ↦ (k i : EReal) * Matrix.negLogDetConjugateEReal (X i)
  have hf_ne_bot : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ≠ ⊥ := fun i _ ↦ by
    have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
    rw [EReal.mul_ne_bot]
    exact ⟨.inl (EReal.coe_ne_bot _), .inr (Matrix.negLogDetConjugateEReal_ne_bot _),
      .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
  obtain ⟨hfsum_ne, hfsum_lt⟩ := sum_ereal_ne_bot_and_lt_top_iff Finset.univ f hf_ne_bot
  rw [dagDualPenaltyEReal_def, lt_top_iff_ne_top,
    EReal.add_ne_top_iff_ne_top₂ (EReal.coe_ne_bot _) hfsum_ne,
    and_iff_right (EReal.coe_ne_top _), ← lt_top_iff_ne_top, hfsum_lt,
    dagDualFeasible_iff_scaled hk, and_iff_right hY]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : f i < ⊤ := h i (Finset.mem_univ i)
    have hconj_lt : Matrix.negLogDetConjugateEReal (X i) < ⊤ := by
      by_contra htop
      have heq_top : Matrix.negLogDetConjugateEReal (X i) = ⊤ := top_le_iff.mp (not_lt.mp htop)
      exact hi.ne (by dsimp only [f]; rw [heq_top, EReal.coe_mul_top_of_pos (hk i)])
    simpa only [X, neg_sub] using (Matrix.negLogDetConjugateEReal_lt_top_iff (X i)).mp hconj_lt
  · have hpd : (-X i).PosDef := by simpa only [X, neg_sub] using h i
    dsimp only [f]
    rw [Matrix.negLogDetConjugateEReal_of_neg_posDef hpd, ← EReal.coe_mul]
    exact EReal.coe_lt_top _

/-- On the dual-feasible domain `dagDualFeasible G k S Y` with `∀ i, 0 < k i`, the extended-real
dual penalty `dagDualPenaltyEReal` equals the coerced negative of `dagDualObj`. -/
theorem dagDualPenaltyEReal_eq_neg_coe_dagDualObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y) :
    dagDualPenaltyEReal G Γ k S Y = ((-dagDualObj G Γ k S Y : ℝ) : EReal) := by
  have hscaled := (dagDualFeasible_iff_scaled hk).mp hY
  rw [dagDualPenaltyEReal_def, dagDualObj_def]
  have hterm : ∀ i : Fin n,
      (k i : EReal) *
        Matrix.negLogDetConjugateEReal
          ((1 / k i) • (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) - S i) =
        ((-(k i * (Real.log (S i - (1 / k i) •
            ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ))) : ℝ) : EReal) :=
    fun i ↦ by
      have hpd :
          (-((1 / k i) • (∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) - S i)).PosDef := by
        simpa only [neg_sub] using hscaled.2 i
      rw [Matrix.negLogDetConjugateEReal_of_neg_posDef hpd, neg_sub, Fintype.card_fin,
        ← EReal.coe_mul]
      congr 1; ring
  simp_rw [hterm]
  rw [← EReal.coe_finsetSum, ← EReal.coe_add]
  congr 1
  rw [Finset.sum_neg_distrib]; ring

end DualProblem

/-! ### 3. Primal Recovery `(7)`, Weak Duality, and KKT Sufficiency -/

section PrimalRecoveryAndWeakDuality

/-- Primal covariance recovery map (Equation `(7)` and Algorithm 1 lines 577–581):
`Q̂ 0 = Γ` and
`Q̂ i.succ = S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e`. -/
def dagPrimalRecovery {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ :=
  Fin.cases Γ (fun i ↦ S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e)

/-- Definitional unfolding of `dagPrimalRecovery`. -/
theorem dagPrimalRecovery_def {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalRecovery G Γ k S Y =
      Fin.cases Γ
        (fun i ↦ S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) :=
  (rfl)

/-- Value of `dagPrimalRecovery` at the root vertex `0`. -/
@[simp]
theorem dagPrimalRecovery_zero {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalRecovery G Γ k S Y 0 = Γ :=
  (rfl)

/-- Value of `dagPrimalRecovery` at a non-root vertex `i.succ`. -/
@[simp]
theorem dagPrimalRecovery_succ {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ) (i : Fin n) :
    dagPrimalRecovery G Γ k S Y i.succ =
      S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e :=
  (rfl)

/-- If `Γ` is positive definite, `∀ i, 0 < k i`, and `Y` is dual-feasible, then the recovered
covariance matrix `dagPrimalRecovery G Γ k S Y v` is positive definite at every vertex `v`. -/
theorem posDef_dagPrimalRecovery {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ} {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ}
    (hY : dagDualFeasible G k S Y) :
    ∀ v : Fin (n + 1), (dagPrimalRecovery G Γ k S Y v).PosDef := by
  have hscaled := (dagDualFeasible_iff_scaled hk).mp hY
  intro v
  cases v using Fin.cases with
  | zero => exact hΓ
  | succ i => exact hscaled.2 i

private lemma sum_trace_incidence_decomp {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ0 : Q 0 = Γ) :
    ∑ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace =
      (∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
        ∑ i : Fin n,
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (Q i.succ)⁻¹).trace := by
  let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q v)⁻¹
  have hLHS : ∑ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace =
      ∑ e : G.arcSet, (Y e * ∑ v : Fin (n + 1), digraphIncidence G v e • P v).trace :=
    Finset.sum_congr rfl fun e _ ↦ by rw [sum_digraphIncidence_smul_eq hG e P]
  rw [hLHS, sum_trace_mul_sum_digraphIncidence Y P, Fin.sum_univ_succ]
  congr 1
  simp only [P, hQ0, Matrix.sum_mul, Matrix.trace_sum]

private lemma vertex_trace_identity {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (B S Z : Matrix (Fin p) (Fin p) ℝ) :
    (B * Z).trace = c * ((Z * ((1 / c) • B - S)).trace + (S * Z).trace) := by
  have hB : B = c • (((1 / c) • B - S) + S) := by
    rw [sub_add_cancel, smul_smul, mul_one_div_cancel hc, one_smul]
  conv_lhs => rw [hB]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_mul_comm ((1 / c) • B - S) Z]

/-- **Fenchel Weak Duality** between the Fenchel dual problem and the DAG
primal problem: for every primal-feasible covariance family `Q` and
dual-feasible arc family `Y`, `dagDualObj G Γ k S Y ≤ dagPrimalObj k S Q`. -/
theorem dagDualObj_le_dagPrimalObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ : dagPrimalFeasible G Γ Q)
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y) :
    dagDualObj G Γ k S Y ≤ dagPrimalObj k S Q := by
  obtain ⟨_, hPpd, hPE, _⟩ := dagPrecision_of_dagPrimalFeasible hG hΓ hQ (k := k) (S := S)
  have hQ0 : Q 0 = Γ := ((dagPrimalFeasible_iff).mp hQ).1
  have hscaled := (dagDualFeasible_iff_scaled hk).mp hY
  have harc_nonneg : 0 ≤ ∑ e : G.arcSet, (Y e * ((Q e.1.1)⁻¹ - (Q e.1.2)⁻¹)).trace :=
    Finset.sum_nonneg fun e _ ↦ (hY.1 e).trace_mul_nonneg
      (by simpa only [sum_digraphIncidence_smul_eq hG.isLoopless e (fun v ↦ (Q v)⁻¹)] using hPE e)
  rw [sum_trace_incidence_decomp hG.isLoopless Y hQ0] at harc_nonneg
  have hvertex : ∀ i : Fin n,
      k i * (Real.log (S i - (1 / k i) •
          ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ)) +
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (Q i.succ)⁻¹).trace ≤
        k i * (-Real.log (Q i.succ)⁻¹.det + (S i * (Q i.succ)⁻¹).trace) := fun i ↦ by
    let B := ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e
    let X := (1 / k i) • B - S i
    have hX_pd : (-X).PosDef := by simpa only [X, neg_sub] using hscaled.2 i
    have hfy := Matrix.trace_mul_le_neg_log_det_add_conjugate (hPpd i.succ) hX_pd
    rw [Fintype.card_fin, show -X = S i - (1 / k i) • B from neg_sub _ _] at hfy
    have htr := vertex_trace_identity (hk i).ne' B (S i) (Q i.succ)⁻¹
    have hki : 0 < k i := hk i
    nlinarith
  have hsum_le :
      (∑ i : Fin n, k i * (Real.log (S i - (1 / k i) •
            ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ))) +
        (∑ i : Fin n,
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (Q i.succ)⁻¹).trace) ≤
        dagPrimalObj k S Q := by
    rw [← Finset.sum_add_distrib, dagPrimalObj_def]
    exact Finset.sum_le_sum fun i _ ↦ hvertex i
  rw [dagDualObj_def]; linarith

/-- **Karush–Kuhn–Tucker (KKT) Sufficiency**: if `Y` is dual-feasible and its recovered covariance
family `Q̂ = dagPrimalRecovery G Γ k S Y` is primal-feasible and satisfies complementary slackness
`∀ e : G.arcSet, (Y e * ((Q̂ e.1.1)⁻¹ - (Q̂ e.1.2)⁻¹)).trace = 0`, then strong duality holds,
`Y` maximizes `dagDualObj`, and `Q̂` minimizes `dagPrimalObj`. -/
theorem dagPrimalRecovery_isMinOn_of_complementarySlackness {p n : ℕ}
    {G : Digraph (Fin (n + 1))} (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ} (hY : dagDualFeasible G k S Y)
    (hQHat : dagPrimalFeasible G Γ (dagPrimalRecovery G Γ k S Y))
    (hcomp : ∀ e : G.arcSet,
      (Y e * ((dagPrimalRecovery G Γ k S Y e.1.1)⁻¹ -
        (dagPrimalRecovery G Γ k S Y e.1.2)⁻¹)).trace = 0) :
    dagDualObj G Γ k S Y = dagPrimalObj k S (dagPrimalRecovery G Γ k S Y) ∧
      IsMaxOn (dagDualObj G Γ k S) {Y' | dagDualFeasible G k S Y'} Y ∧
      IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q}
        (dagPrimalRecovery G Γ k S Y) := by
  let QHat := dagPrimalRecovery G Γ k S Y
  have hQHat0 : QHat 0 = Γ := ((dagPrimalFeasible_iff).mp hQHat).1
  have hscaled := (dagDualFeasible_iff_scaled hk).mp hY
  have harc_zero :
      (∑ e : G.arcSet, (digraphIncidence G 0 e • Y e * Γ⁻¹).trace) +
        ∑ i : Fin n,
          ((∑ e, digraphIncidence G i.succ e • Y e) * (QHat i.succ)⁻¹).trace = 0 := by
    rw [← sum_trace_incidence_decomp hG.isLoopless Y hQHat0]
    exact Finset.sum_eq_zero fun e _ ↦ hcomp e
  have hvertex_eq : ∀ i : Fin n,
      k i * (Real.log (S i - (1 / k i) •
          ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ)) +
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (QHat i.succ)⁻¹).trace =
        k i * (-Real.log (QHat i.succ)⁻¹.det + (S i * (QHat i.succ)⁻¹).trace) := fun i ↦ by
    let B := ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e
    let X := (1 / k i) • B - S i
    have hnegX : -X = QHat i.succ := by
      rw [neg_sub]; exact (dagPrimalRecovery_succ G Γ k S Y i).symm
    have hX_pd : (-X).PosDef := hnegX ▸ hscaled.2 i
    have hfy_eq : ((QHat i.succ)⁻¹ * X).trace =
        -Real.log (QHat i.succ)⁻¹.det + (-Real.log (-X).det - Fintype.card (Fin p)) :=
      (Matrix.trace_mul_eq_neg_log_det_add_conjugate_iff (hscaled.2 i).inv hX_pd).mpr
        (by rw [hnegX]; rfl)
    rw [Fintype.card_fin, hnegX] at hfy_eq
    have htr := vertex_trace_identity (hk i).ne' B (S i) (QHat i.succ)⁻¹
    change (B * (QHat i.succ)⁻¹).trace =
      k i * (((QHat i.succ)⁻¹ * X).trace + (S i * (QHat i.succ)⁻¹).trace) at htr
    rw [hfy_eq] at htr
    have hB : S i - (1 / k i) • ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e = QHat i.succ :=
      (dagPrimalRecovery_succ G Γ k S Y i).symm
    rw [hB]
    change k i * (Real.log (QHat i.succ).det + (p : ℝ)) + (B * (QHat i.succ)⁻¹).trace =
      k i * (-Real.log (QHat i.succ)⁻¹.det + (S i * (QHat i.succ)⁻¹).trace)
    rw [htr]
    ring
  have hsum_eq :
      (∑ i : Fin n, k i * (Real.log (S i - (1 / k i) •
            ∑ e : G.arcSet, digraphIncidence G i.succ e • Y e).det + (p : ℝ))) +
        (∑ i : Fin n,
          ((∑ e : G.arcSet, digraphIncidence G i.succ e • Y e) * (QHat i.succ)⁻¹).trace) =
        dagPrimalObj k S QHat := by
    rw [← Finset.sum_add_distrib, dagPrimalObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ hvertex_eq i
  have hstrong : dagDualObj G Γ k S Y = dagPrimalObj k S QHat := by rw [dagDualObj_def]; linarith
  refine ⟨hstrong, fun Y' hY' ↦ ?_, fun Q hQ ↦ ?_⟩
  · change dagDualObj G Γ k S Y' ≤ dagDualObj G Γ k S Y
    rw [hstrong]; exact dagDualObj_le_dagPrimalObj hG hΓ hk hQHat hY'
  · change dagPrimalObj k S QHat ≤ dagPrimalObj k S Q
    rw [← hstrong]; exact dagDualObj_le_dagPrimalObj hG hΓ hk hQ hY

end PrimalRecoveryAndWeakDuality

/-! ### 4. Fenchel–Rockafellar Formulation and Slater Qualification -/

section FenchelRockafellarFormulation

/-- Continuous linear incidence map from non-root symmetric precision matrices
`Fin n → Matrix.SymmFrobenius (Fin p)` to arc-indexed symmetric matrices
`G.arcSet → Matrix.SymmFrobenius (Fin p)`: `(dagIncidenceCLM G x) e = ∑ i, b_{i.succ, e} x_i`. -/
def dagIncidenceCLM {p n : ℕ} (G : Digraph (Fin (n + 1))) :
    (Fin n → Matrix.SymmFrobenius (Fin p)) →L[ℝ]
      (G.arcSet → Matrix.SymmFrobenius (Fin p)) where
  toFun x e := ∑ i : Fin n, digraphIncidence G i.succ e • x i
  map_add' x y := by
    ext e i j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext e i j
    simp only [RingHom.id_apply, Pi.smul_apply, map_sum, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  cont := by
    rw [continuous_pi_iff]
    intro e
    suffices hs : ∀ s : Finset (Fin n),
        Continuous fun x : Fin n → Matrix.SymmFrobenius (Fin p) ↦
          ∑ i ∈ s, digraphIncidence G i.succ e • x i from hs Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).const_smul (digraphIncidence G a.succ e)).add ih

/-- Entrywise evaluation of `dagIncidenceCLM`. -/
@[simp]
theorem dagIncidenceCLM_apply {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (x : Fin n → Matrix.SymmFrobenius (Fin p)) (e : G.arcSet) :
    dagIncidenceCLM G x e = ∑ i : Fin n, digraphIncidence G i.succ e • x i :=
  (rfl)

/-- Primal vertex objective in Fenchel–Rockafellar form `(5)` on
`Fin n → Matrix.SymmFrobenius (Fin p)`:
`∑ i, k_i * (negLogDetEReal (x i).toMatrix + tr(S_i (x i).toMatrix))`. -/
def dagPrimalF {p n : ℕ} (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Matrix.SymmFrobenius (Fin p)) : EReal :=
  ∑ i : Fin n, (k i : EReal) *
    (Matrix.negLogDetEReal (x i).toMatrix + (((S i * (x i).toMatrix).trace : ℝ) : EReal))

/-- Definitional unfolding of `dagPrimalF`. -/
theorem dagPrimalF_def {p n : ℕ} (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Matrix.SymmFrobenius (Fin p)) :
    dagPrimalF k S x = ∑ i : Fin n, (k i : EReal) *
      (Matrix.negLogDetEReal (x i).toMatrix + (((S i * (x i).toMatrix).trace : ℝ) : EReal)) :=
  (rfl)

/-- Primal arc-cone indicator in Fenchel–Rockafellar form `(5)` on
`G.arcSet → Matrix.SymmFrobenius (Fin p)`:
`∑ e, psdIndicatorEReal ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)`. -/
def dagPrimalG {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (y : G.arcSet → Matrix.SymmFrobenius (Fin p)) : EReal :=
  ∑ e : G.arcSet, psdIndicatorEReal ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹)

/-- Definitional unfolding of `dagPrimalG`. -/
theorem dagPrimalG_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    dagPrimalG G Γ y =
      ∑ e : G.arcSet, psdIndicatorEReal ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹) :=
  (rfl)

private lemma dagPrimalF_ne_bot {p n : ℕ} {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Matrix.SymmFrobenius (Fin p)) :
    dagPrimalF k S x ≠ ⊥ := by
  refine (sum_ereal_ne_bot_and_lt_top_iff Finset.univ _ fun i _ ↦ ?_).1
  have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
  have hadd : Matrix.negLogDetEReal (x i).toMatrix +
      (((S i * (x i).toMatrix).trace : ℝ) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨Matrix.negLogDetEReal_ne_bot _, EReal.coe_ne_bot _⟩
  rw [EReal.mul_ne_bot]
  exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩

private lemma dagPrimalG_ne_bot {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (y : G.arcSet → Matrix.SymmFrobenius (Fin p)) :
    dagPrimalG G Γ y ≠ ⊥ :=
  (sum_ereal_ne_bot_and_lt_top_iff Finset.univ _ fun _ _ ↦ psdIndicatorEReal_ne_bot _).1

private lemma dagPrimalF_add_dagPrimalG_eq_dagPrecisionSymmObj {p n : ℕ}
    (G : Digraph (Fin (n + 1))) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ_sym : Γ⁻¹.IsSymm)
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Matrix.SymmFrobenius (Fin p)) :
    dagPrimalF k S x + dagPrimalG G Γ (dagIncidenceCLM G x) =
      dagPrecisionSymmObj G k S (Fin.cases (Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_sym) x) := by
  let P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p) :=
    Fin.cases (Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_sym) x
  rw [dagPrimalF_def, dagPrimalG_def, dagPrecisionSymmObj_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsum : (∑ v : Fin (n + 1), digraphIncidence G v e • P v).toMatrix =
      (dagIncidenceCLM G x e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ := by
    rw [Fin.sum_univ_succ fun v ↦ digraphIncidence G v e • P v, map_add, map_smul,
      add_comm (digraphIncidence G 0 e • (P 0).toMatrix)]
    simp [P, dagIncidenceCLM_apply]
  rw [hsum]

/-- Exact identification of the Fenchel–Rockafellar primal optimal value of
`(dagPrimalF k S, dagPrimalG G Γ, dagIncidenceCLM G)` with both `dagPrecisionSymmObj` and
`dagPrimalObj` ( ↔ , equations `(5)` ↔ `(4)`). -/
theorem fenchelPrimalVal_dagPrimalF_dagPrimalG {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    TauCeti.fenchelPrimalVal (dagPrimalF k S) (dagPrimalG G Γ) (dagIncidenceCLM G) =
      ⨅ Q ∈ {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ | dagPrimalFeasible G Γ Q},
        (dagPrimalObj k S Q : EReal) := by
  have hΓ_inv_sym : Γ⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian
  rw [TauCeti.fenchelPrimalVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Q ↦ le_iInf fun hQ ↦ ?_
    obtain ⟨_, hPpd, _, hobj⟩ := dagPrecision_of_dagPrimalFeasible hG hΓ hQ (k := k) (S := S)
    have hQ0 : Q 0 = Γ := ((dagPrimalFeasible_iff).mp hQ).1
    let x : Fin n → Matrix.SymmFrobenius (Fin p) := fun i ↦
      Matrix.SymmFrobenius.ofIsSymm (Q i.succ)⁻¹
        (Matrix.isHermitian_iff_isSymm.mp (hPpd i.succ).isHermitian)
    have hP_eq : Fin.cases (Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_inv_sym) x =
        fun v ↦ Matrix.SymmFrobenius.ofIsSymm (Q v)⁻¹
          (Matrix.isHermitian_iff_isSymm.mp (hPpd v).isHermitian) := by
      ext v i j
      cases v using Fin.cases with
      | zero => simp [hQ0]
      | succ m => simp [x]
    calc ⨅ z, (dagPrimalF k S z + dagPrimalG G Γ (dagIncidenceCLM G z))
        ≤ dagPrimalF k S x + dagPrimalG G Γ (dagIncidenceCLM G x) := iInf_le _ x
      _ = dagPrecisionSymmObj G k S
          (Fin.cases (Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_inv_sym) x) :=
        dagPrimalF_add_dagPrimalG_eq_dagPrecisionSymmObj G hΓ_inv_sym k S x
      _ = (dagPrimalObj k S Q : EReal) := by
        rw [hP_eq, dagPrecisionSymmObj_eq_dagPrecisionObj]
        simpa using hobj
  · refine le_iInf fun x ↦ ?_
    by_cases hfin : dagPrimalF k S x + dagPrimalG G Γ (dagIncidenceCLM G x) < ⊤
    · rw [dagPrimalF_add_dagPrimalG_eq_dagPrecisionSymmObj G hΓ_inv_sym k S x,
        dagPrecisionSymmObj_eq_dagPrecisionObj] at hfin ⊢
      let PSymm : Fin (n + 1) → Matrix.SymmFrobenius (Fin p) :=
        Fin.cases (Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_inv_sym) x
      let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (PSymm v).toMatrix
      have hP0 : P 0 = Γ⁻¹ := by simp [P, PSymm]
      change dagPrecisionObj G k S P < ⊤ at hfin
      obtain ⟨_, hQfeas, hobj⟩ :=
        dagPrimalFeasible_of_dagPrecisionObj_lt_top hG hΓ hk (S := S) hP0 hfin
      change dagPrecisionObj G k S P = (dagPrimalObj k S (fun v ↦ (P v)⁻¹) : EReal) at hobj
      change (⨅ Q ∈ {Q | dagPrimalFeasible G Γ Q}, (dagPrimalObj k S Q : EReal)) ≤
        dagPrecisionObj G k S P
      rw [hobj]
      exact iInf₂_le (fun v ↦ (P v)⁻¹) hQfeas
    · rw [top_le_iff.mp (not_lt.mp hfin)]; exact le_top

/-- The real epigraph of `dagPrimalF k S` is convex whenever `∀ i, 0 < k i`. -/
theorem convex_epigraph_dagPrimalF {p n : ℕ} {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    Convex ℝ {q : (Fin n → Matrix.SymmFrobenius (Fin p)) × ℝ |
      dagPrimalF k S q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  have hlt₁ : dagPrimalF k S x₁ < ⊤ := lt_of_le_of_lt hx₁ (EReal.coe_lt_top r₁)
  have hlt₂ : dagPrimalF k S x₂ < ⊤ := lt_of_le_of_lt hx₂ (EReal.coe_lt_top r₂)
  have hterm_lt : ∀ {x}, dagPrimalF k S x < ⊤ →
      ∀ i : Fin n, (x i).toMatrix.PosDef := by
    intro x hlt i
    let f : Fin n → EReal := fun j ↦ (k j : EReal) *
      (Matrix.negLogDetEReal (x j).toMatrix + (((S j * (x j).toMatrix).trace : ℝ) : EReal))
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), f j ≠ ⊥ := fun j _ ↦ by
      have hk_pos : (0 : EReal) < (k j : EReal) := EReal.coe_pos.mpr (hk j)
      have hadd : Matrix.negLogDetEReal (x j).toMatrix +
          (((S j * (x j).toMatrix).trace : ℝ) : EReal) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr
          ⟨Matrix.negLogDetEReal_ne_bot (x j).toMatrix, EReal.coe_ne_bot _⟩
      dsimp only [f]
      rw [EReal.mul_ne_bot]
      exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
    have hi_lt : f i < ⊤ :=
      (sum_ereal_ne_bot_and_lt_top_iff Finset.univ f hne).2.mp hlt i (Finset.mem_univ i)
    by_contra hnpd
    have htop : f i = ⊤ := by
      simp only [f, Matrix.negLogDetEReal_of_not_posDef hnpd, EReal.top_add_coe]
      exact EReal.coe_mul_top_of_pos (hk i)
    exact hi_lt.ne htop
  have hpd₁ : ∀ i, (x₁ i).toMatrix.PosDef := hterm_lt hlt₁
  have hpd₂ : ∀ i, (x₂ i).toMatrix.PosDef := hterm_lt hlt₂
  have hpd_comb : ∀ i, ((a • x₁ + b • x₂) i).toMatrix.PosDef := fun i ↦ by
    have hto : ((a • x₁ + b • x₂) i).toMatrix = a • (x₁ i).toMatrix + b • (x₂ i).toMatrix := by
      simp [map_add, map_smul]
    rw [hto]
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · exact ((hpd₁ i).smul ha_pos).add_posSemidef ((hpd₂ i).posSemidef.smul hb)
    · have hb_one : b = 1 := by linarith
      simpa [hb_one] using hpd₂ i
  have heval : ∀ {x}, (∀ i, (x i).toMatrix.PosDef) →
      dagPrimalF k S x =
        ((∑ i : Fin n, k i * (-Real.log (x i).toMatrix.det +
          (S i * (x i).toMatrix).trace) : ℝ) : EReal) := fun {x} hpd ↦ by
    rw [dagPrimalF_def]
    have hterm : ∀ i : Fin n,
        (k i : EReal) * (Matrix.negLogDetEReal (x i).toMatrix +
            (((S i * (x i).toMatrix).trace : ℝ) : EReal)) =
          ((k i * (-Real.log (x i).toMatrix.det + (S i * (x i).toMatrix).trace) : ℝ) : EReal) :=
      fun i ↦ by rw [Matrix.negLogDetEReal_of_posDef (hpd i), ← EReal.coe_add, ← EReal.coe_mul]
    simp_rw [hterm]
    exact (EReal.coe_finsetSum Finset.univ _).symm
  rw [heval hpd₁, EReal.coe_le_coe_iff] at hx₁
  rw [heval hpd₂, EReal.coe_le_coe_iff] at hx₂
  change dagPrimalF k S (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [heval hpd_comb, EReal.coe_le_coe_iff]
  have hsum_le :
      ∑ i : Fin n, k i * (-Real.log ((a • x₁ + b • x₂) i).toMatrix.det +
          (S i * ((a • x₁ + b • x₂) i).toMatrix).trace) ≤
        a * ∑ i : Fin n, k i * (-Real.log (x₁ i).toMatrix.det +
            (S i * (x₁ i).toMatrix).trace) +
          b * ∑ i : Fin n, k i * (-Real.log (x₂ i).toMatrix.det +
              (S i * (x₂ i).toMatrix).trace) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hto : ((a • x₁ + b • x₂) i).toMatrix = a • (x₁ i).toMatrix + b • (x₂ i).toMatrix := by
      simp [map_add, map_smul]
    have hlog := Matrix.neg_log_det_convex_combination_le (hpd₁ i) (hpd₂ i) ha hb hab
    have htr : (S i * ((a • x₁ + b • x₂) i).toMatrix).trace =
        a * (S i * (x₁ i).toMatrix).trace + b * (S i * (x₂ i).toMatrix).trace := by
      rw [hto, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [hto] at htr ⊢
    have hki : 0 < k i := hk i
    nlinarith
  exact hsum_le.trans (by nlinarith)

/-- The real epigraph of `dagPrimalG G Γ` is convex. -/
theorem convex_epigraph_dagPrimalG {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) :
    Convex ℝ {q : (G.arcSet → Matrix.SymmFrobenius (Fin p)) × ℝ |
      dagPrimalG G Γ q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  have hlt₁ : dagPrimalG G Γ y₁ < ⊤ := lt_of_le_of_lt hy₁ (EReal.coe_lt_top r₁)
  have hlt₂ : dagPrimalG G Γ y₂ < ⊤ := lt_of_le_of_lt hy₂ (EReal.coe_lt_top r₂)
  have hpsd_of : ∀ {y}, dagPrimalG G Γ y < ⊤ →
      ∀ e : G.arcSet, ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹).PosSemidef := fun hlt e ↦ by
    rw [dagPrimalG_def] at hlt
    exact (psdIndicatorEReal_lt_top_iff _).mp <|
      (sum_ereal_ne_bot_and_lt_top_iff Finset.univ _ fun _ _ ↦ psdIndicatorEReal_ne_bot _).2.mp
        hlt e (Finset.mem_univ e)
  have hpsd₁ := hpsd_of hlt₁
  have hpsd₂ := hpsd_of hlt₂
  have hval_of : ∀ {y}, (∀ e : G.arcSet,
      ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹).PosSemidef) →
      dagPrimalG G Γ y = 0 := fun hpsd ↦
    Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef (hpsd e)
  rw [hval_of hpsd₁, EReal.coe_nonneg] at hy₁
  rw [hval_of hpsd₂, EReal.coe_nonneg] at hy₂
  have hpsd_comb : ∀ e : G.arcSet,
      (((a • y₁ + b • y₂) e).toMatrix + digraphIncidence G 0 e • Γ⁻¹).PosSemidef := fun e ↦ by
    have heq : ((a • y₁ + b • y₂) e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ =
        a • ((y₁ e).toMatrix + digraphIncidence G 0 e • Γ⁻¹) +
          b • ((y₂ e).toMatrix + digraphIncidence G 0 e • Γ⁻¹) := by
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add]
      have hΓ_eq : (a + b) • (digraphIncidence G 0 e • Γ⁻¹) = digraphIncidence G 0 e • Γ⁻¹ := by
        rw [hab, one_smul]
      conv_lhs => rw [← hΓ_eq, add_smul]
      abel
    rw [heq]
    exact ((hpsd₁ e).smul ha).add ((hpsd₂ e).smul hb)
  change dagPrimalG G Γ (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [hval_of hpsd_comb, EReal.coe_nonneg]
  nlinarith

/-- **Rockafellar's continuity qualification (Slater condition)** for the rooted DAG precision
problem `(5)`: topological numbering on the rooted DAG `G` produces an interior precision family
`P 0 = Γ⁻¹`, `P i.succ = c_i Γ⁻¹` with `P u - P v ≻ O` along every arc `(u, v)`, giving an open
neighborhood on which `dagPrimalG G Γ` vanishes. -/
theorem hasFenchelQualification_dagPrimal {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (S : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    TauCeti.HasFenchelQualification (dagPrimalF k S) (dagPrimalG G Γ) (dagIncidenceCLM G) := by
  rw [TauCeti.hasFenchelQualification_iff]
  refine ⟨dagPrimalF_ne_bot hk S, dagPrimalG_ne_bot G Γ, ?_⟩
  obtain ⟨hG_acyc, hG_reach⟩ := (isRootedDag_iff).mp hG
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG_acyc
  have hσ_root : ∀ v : Fin (n + 1), σ 0 ≤ σ v := fun v ↦ by
    induction hG_reach v with
    | refl => exact le_rfl
    | @tail u w _ huw ih => exact ih.trans (hσ huw).le
  let c : Fin (n + 1) → ℝ := fun v ↦ 1 / ((σ v : ℝ) - (σ 0 : ℝ) + 1)
  have hc_pos : ∀ v : Fin (n + 1), 0 < c v := fun v ↦ by
    have hle : (σ 0 : ℝ) ≤ (σ v : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp (hσ_root v))
    dsimp only [c]; positivity
  have hc_sub_pos : ∀ e : G.arcSet, 0 < c e.1.1 - c e.1.2 := fun e ↦ by
    have h1 : (σ 0 : ℝ) ≤ (σ e.1.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp (hσ_root e.1.1))
    have hlt : (σ e.1.1 : ℝ) < (σ e.1.2 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp (hσ e.2))
    have hd1 : (0 : ℝ) < (σ e.1.1 : ℝ) - (σ 0 : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) zero_lt_one
    have hlt' : (σ e.1.1 : ℝ) - (σ 0 : ℝ) + 1 < (σ e.1.2 : ℝ) - (σ 0 : ℝ) + 1 :=
      add_lt_add_left (sub_lt_sub_right hlt _) 1
    dsimp only [c]
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hd1 hlt'
  have hΓ_inv_sym : Γ⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian
  let Γinv : Matrix.SymmFrobenius (Fin p) := Matrix.SymmFrobenius.ofIsSymm Γ⁻¹ hΓ_inv_sym
  let x₀ : Fin n → Matrix.SymmFrobenius (Fin p) := fun i ↦ c i.succ • Γinv
  have hF_ne_top : dagPrimalF k S x₀ ≠ ⊤ := by
    refine (lt_top_iff_ne_top.mp ?_)
    refine (sum_ereal_ne_bot_and_lt_top_iff Finset.univ _ fun i _ ↦ ?_).2.mpr fun i _ ↦ ?_
    · have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
      have hadd : Matrix.negLogDetEReal (x₀ i).toMatrix +
          (((S i * (x₀ i).toMatrix).trace : ℝ) : EReal) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr
          ⟨Matrix.negLogDetEReal_ne_bot (x₀ i).toMatrix, EReal.coe_ne_bot _⟩
      rw [EReal.mul_ne_bot]
      exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
    · have hpd : (x₀ i).toMatrix.PosDef := by
        simpa [x₀, Γinv] using hΓ.inv.smul (hc_pos i.succ)
      rw [Matrix.negLogDetEReal_of_posDef hpd, ← EReal.coe_add, ← EReal.coe_mul]
      exact EReal.coe_lt_top _
  let O : Set (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hO_open : IsOpen O := TauCeti.isOpen_posDefMatrix p
  let ψ : G.arcSet → (G.arcSet → Matrix.SymmFrobenius (Fin p)) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun e y ↦ (y e).toSubmodule + digraphIncidence G 0 e • Γinv.toSubmodule
  have htoSub_cont : Continuous (Matrix.SymmFrobenius.toSubmodule (n := Fin p)) :=
    continuous_induced_rng.mpr Matrix.SymmFrobenius.continuous_toMatrix
  have hψ_cont : ∀ e : G.arcSet, Continuous (ψ e) := fun e ↦
    (htoSub_cont.comp (continuous_apply e)).add continuous_const
  let U : Set (G.arcSet → Matrix.SymmFrobenius (Fin p)) := ⋂ e : G.arcSet, ψ e ⁻¹' O
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun e ↦ hO_open.preimage (hψ_cont e)
  have hAx₀_mem : dagIncidenceCLM G x₀ ∈ U := by
    rw [Set.mem_iInter]
    intro e
    change ((ψ e (dagIncidenceCLM G x₀) : Matrix (Fin p) (Fin p) ℝ)).PosDef
    have hval : (ψ e (dagIncidenceCLM G x₀) : Matrix (Fin p) (Fin p) ℝ) =
        (c e.1.1 - c e.1.2) • Γ⁻¹ := by
      let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ c v • Γ⁻¹
      have hLHS : (ψ e (dagIncidenceCLM G x₀) : Matrix (Fin p) (Fin p) ℝ) =
          ∑ v : Fin (n + 1), digraphIncidence G v e • P v := by
        have hsucc : ∑ v : Fin (n + 1), digraphIncidence G v e • P v =
            digraphIncidence G 0 e • P 0 +
              ∑ i : Fin n, digraphIncidence G i.succ e • P i.succ :=
          Fin.sum_univ_succ fun v ↦ digraphIncidence G v e • P v
        rw [hsucc, add_comm (digraphIncidence G 0 e • P 0)]
        change (dagIncidenceCLM G x₀ e).toMatrix + digraphIncidence G 0 e • Γ⁻¹ =
          (∑ i : Fin n, digraphIncidence G i.succ e • (c i.succ • Γ⁻¹)) +
            digraphIncidence G 0 e • (c 0 • Γ⁻¹)
        have hc0 : c 0 = 1 := by simp [c]
        simp only [dagIncidenceCLM_apply, map_sum, map_smul, x₀, Γinv,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, hc0, one_smul]
      rw [hLHS, sum_digraphIncidence_smul_eq hG.isLoopless e P, sub_smul]
    rw [hval]
    exact hΓ.inv.smul (hc_sub_pos e)
  refine ⟨x₀, U, 0, hU_open.mem_nhds hAx₀_mem, hF_ne_top, fun y hy ↦ ?_⟩
  rw [Set.mem_iInter] at hy
  rw [dagPrimalG_def]
  have hzero : ∀ e : G.arcSet,
      psdIndicatorEReal ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹) = 0 := fun e ↦ by
    have hpd : ((y e).toMatrix + digraphIncidence G 0 e • Γ⁻¹).PosDef := hy e
    exact psdIndicatorEReal_of_posSemidef hpd.posSemidef
  simp [hzero]

end FenchelRockafellarFormulation

end

end Papers.arxiv_2306_04084
