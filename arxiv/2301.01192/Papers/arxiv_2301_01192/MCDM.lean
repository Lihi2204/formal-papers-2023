module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lantian Liu, Xinxing Wu, Guanrong Chen,
   "Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and
   Applications to Multi-Criteria Decision Making", arXiv:2301.01192 (v1),
   https://arxiv.org/abs/2301.01192, DOI: https://doi.org/10.1109/TFUZZ.2023.3234589. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01192.WeightedPFIBM
public import PaperLib.Order.Lattice.StrictNormFamilies

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Picture Fuzzy MCDM Model and Illustrative ERP System Selection

This module formalizes the four-step picture fuzzy multi-criteria decision-making (MCDM) model
based on the picture fuzzy interactional normalized weighted Bonferroni mean (`pfinwbm`), the
closed-form parametric Hamacher PFINWBM formula, and the complete illustrative ERP system
selection example with rigorous rational verification of the aggregated degrees, scores, strict
Wu ranking $A_3 \succ_{\mathrm{W}} A_2 \succ_{\mathrm{W}} A_1 \succ_{\mathrm{W}} A_5
\succ_{\mathrm{W}} A_4$, and Table 2 neutral-degree erratum for $r_2$. All results are proved
under standard Lean axioms.

## Main declarations

- `CriterionKind`, `normalizePFN`, `normalizeDecisionMatrix`, `normalizeDecisionMatrix_benefit`:
  benefit/cost criterion classification and decision-matrix normalization.
- `mcdmAggregate`, `mcdmAggregate_idempotent`, `mcdmAggregate_bounded`,
  `mcdmAggregate_mono`, `mcdmPrefers`, `mcdmPrefers_total`, `mcdmBestAlternative_exists`:
  four-step MCDM aggregation, algebraic properties, and existence of a Wu-optimal alternative.
- `pfinwbm_hamacherParam_formula`: closed-form parametric Hamacher PFINWBM formula for
  $\gamma > 0$, $n \ge 2$, $p, q > 0$, positive weights summing to $1$, and interior inputs.
- `erpWeights`, `erpMatrix`, `erpAggregate`, `erpAggregate_formula`, `erpTable2_intervals`,
  `erpTable2_r2_eta_refutes_printed`, `erpTable3_scores`, `erpRanking_exact`,
  `erpBestAlternative`, `erpAggregate_nondegenerate`: concrete ERP decision matrix, verified
  Table 2 and Table 3 intervals, strict optimality of $A_3$, and non-degeneracy witness.

## Source correspondence

From `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`):

- Section 6 (`\label{Sec-6}`, L1509–1584):
  - Step 1–2 (decision matrix and normalization, L1528–1567): `CriterionKind`, `normalizePFN`,
    `normalizeDecisionMatrix`, `normalizeDecisionMatrix_benefit`.
  - Step 3 (PFINWBM aggregation, L1569–1579): `mcdmAggregate`, `mcdmAggregate_idempotent`,
    `mcdmAggregate_bounded`, `mcdmAggregate_mono`.
  - Step 4 (Wu ranking and optimal selection, L1581–1583): `mcdmPrefers`, `mcdmPrefers_total`,
    `mcdmBestAlternative_exists`.
- Section 7 (`\label{Sec-7}`, L1586–1717):
  - Table 1 (`\label{tab1}`, L1596–1616): `erpWeights`, `erpMatrix`.
  - Step 1 Hamacher PFINWBM formula (L1622–1661): `pfinwbm_hamacherParam_formula`,
    `erpAggregate`, `erpAggregate_formula`.
  - Table 2 (`\label{tab2}`, L1664–1684): `erpTable2_intervals`,
    `erpTable2_r2_eta_refutes_printed`.
  - Step 2 & Table 3 (`\label{tab3}`, L1687–1705): `erpTable3_scores`.
  - Step 3 ranking (L1707–1716): `erpRanking_exact`, `erpBestAlternative`.

## Formalization Notes

- Section 6 Steps 1–3 leave $n \ge 2$ (along with $p, q > 0$, $\omega_j > 0$, and
  $\sum_j \omega_j = 1$) implicit.
- Section 7 Table 2 (`\label{tab2}`, L1677) prints $0.4039$ for the neutral membership degree of
  $r_2$; exact evaluation under Table 1 and $\omega = (0.2, 0.1, 0.3, 0.4)^{\mathrm{T}}$ yields
  $\eta_{r_2} \in (0.4092, 0.4094)$ ($\approx 0.4093$), proved by
  `erpTable2_r2_eta_refutes_printed`. The positive degree, negative degree, Table 3 score, and
  overall ranking are unaffected.
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Section 6: Picture Fuzzy MCDM Model -/

/-- Classification of a decision criterion as either a benefit criterion (larger values preferred)
or a cost criterion (smaller values preferred). -/
inductive CriterionKind where
  | benefit : CriterionKind
  | cost : CriterionKind
  deriving DecidableEq

/-- Normalization of a single picture fuzzy number according to its criterion kind: benefit
criteria are left unchanged, while cost criteria are replaced by their complement
$\alpha^{\complement} = \langle \nu_\alpha, \eta_\alpha, \mu_\alpha \rangle$. -/
def normalizePFN (kind : CriterionKind) (α : PFN) : PFN :=
  match kind with
  | .benefit => α
  | .cost => α.compl

/-- Definitional unfolding of `normalizePFN`. -/
lemma normalizePFN_def :
    normalizePFN = fun kind α ↦ match kind with | .benefit => α | .cost => α.compl := by rfl

/-- Evaluation of `normalizePFN` on a benefit criterion. -/
@[simp] lemma normalizePFN_benefit (α : PFN) : normalizePFN .benefit α = α := by rfl

/-- Evaluation of `normalizePFN` on a cost criterion. -/
@[simp] lemma normalizePFN_cost (α : PFN) : normalizePFN .cost α = α.compl := by rfl

/-- Normalization is an involution for every criterion kind. -/
theorem normalizePFN_involutive (kind : CriterionKind) (α : PFN) :
    normalizePFN kind (normalizePFN kind α) = α := by
  cases kind with
  | benefit => rfl
  | cost => exact PFN.compl_compl α

/-- Normalized picture fuzzy decision matrix $R = (r_{ij})_{m \times n}$ obtained from a raw
decision matrix $D = (\alpha_{ij})_{m \times n}$ by applying `normalizePFN` columnwise. -/
def normalizeDecisionMatrix {m n : ℕ} (kind : Fin n → CriterionKind)
    (D : Fin m → Fin n → PFN) : Fin m → Fin n → PFN :=
  fun i j ↦ normalizePFN (kind j) (D i j)

/-- Definitional unfolding of `normalizeDecisionMatrix`. -/
lemma normalizeDecisionMatrix_def {m n : ℕ} :
    normalizeDecisionMatrix (m := m) (n := n) =
      fun kind D i j ↦ normalizePFN (kind j) (D i j) := by rfl

/-- Entrywise evaluation of `normalizeDecisionMatrix`. -/
@[simp] lemma normalizeDecisionMatrix_apply {m n : ℕ} (kind : Fin n → CriterionKind)
    (D : Fin m → Fin n → PFN) (i : Fin m) (j : Fin n) :
    normalizeDecisionMatrix kind D i j = normalizePFN (kind j) (D i j) := by rfl

/-- When all criteria are benefit criteria, the normalized decision matrix coincides with the
original decision matrix $D$. -/
theorem normalizeDecisionMatrix_benefit {m n : ℕ} {kind : Fin n → CriterionKind}
    (hben : ∀ j, kind j = .benefit) (D : Fin m → Fin n → PFN) :
    normalizeDecisionMatrix kind D = D := by
  funext i j
  rw [normalizeDecisionMatrix_apply, hben j, normalizePFN_benefit]

/-- Aggregated collective picture fuzzy value $r_i = \mathrm{PFINWBM}_T^{p,q}(r_{i1}, \dots,
r_{in})$ of alternative $i$ in Step 3 of the picture fuzzy MCDM model. -/
noncomputable def mcdmAggregate (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN) (i : Fin m) :
    PFN :=
  pfinwbm T hT p q ω (normalizeDecisionMatrix kind D i)

/-- Definitional unfolding of `mcdmAggregate`. -/
lemma mcdmAggregate_def (T : TNorm) (hT : T.IsStrict) {m n : ℕ} :
    mcdmAggregate (m := m) (n := n) T hT =
      fun p q ω kind D i ↦ pfinwbm T hT p q ω (normalizeDecisionMatrix kind D i) := by rfl

/-- Evaluation formula for `mcdmAggregate`. -/
@[simp] lemma mcdmAggregate_apply (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN) (i : Fin m) :
    mcdmAggregate T hT p q ω kind D i = pfinwbm T hT p q ω (normalizeDecisionMatrix kind D i) := by
  rfl

/-- Idempotency of `mcdmAggregate`: if all normalized criteria evaluations of alternative $i$ equal
a common picture fuzzy number $\alpha$, then its aggregated value equals $\alpha$. -/
theorem mcdmAggregate_idempotent (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN)
    (i : Fin m) {α : PFN} (hconst : ∀ j, normalizeDecisionMatrix kind D i j = α) :
    mcdmAggregate T hT p q ω kind D i = α := by
  rw [mcdmAggregate_apply, show normalizeDecisionMatrix kind D i = fun _ ↦ α from funext hconst]
  exact pfinwbm_idempotent T hT hn hp hq hω_pos hω_sum α

/-- Boundedness of `mcdmAggregate`: the collective value of alternative $i$ lies in the Wu linear
order between the lower and upper bounds of its normalized criterion evaluations. -/
theorem mcdmAggregate_bounded (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN)
    (i : Fin m) :
    (pfnLowerBound (Nat.zero_lt_of_lt hn) (normalizeDecisionMatrix kind D i)).wuLE
      (mcdmAggregate T hT p q ω kind D i) ∧
    (mcdmAggregate T hT p q ω kind D i).wuLE
      (pfnUpperBound (Nat.zero_lt_of_lt hn) (normalizeDecisionMatrix kind D i)) := by
  rw [mcdmAggregate_apply]
  exact pfinwbm_bounded T hT hn hp hq hω_pos hω_sum (normalizeDecisionMatrix kind D i)

/-- Monotonicity of `mcdmAggregate` in the Wu linear order under componentwise dominance of
normalized evaluations and the minimal $\nu = 0$ boundary condition. -/
theorem mcdmAggregate_mono (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) (kind : Fin n → CriterionKind) (D₁ D₂ : Fin m → Fin n → PFN)
    (i : Fin m)
    (hcomp : ∀ j, (normalizeDecisionMatrix kind D₁ i j).compLE
      (normalizeDecisionMatrix kind D₂ i j))
    (hν : (∃ j k, j ≠ k ∧ (normalizeDecisionMatrix kind D₁ i j).ν = 0 ∧
      (normalizeDecisionMatrix kind D₁ i k).ν = 0) →
      ∀ l, (normalizeDecisionMatrix kind D₁ i l).ν =
        (normalizeDecisionMatrix kind D₂ i l).ν) :
    (mcdmAggregate T hT p q ω kind D₁ i).wuLE (mcdmAggregate T hT p q ω kind D₂ i) := by
  rw [mcdmAggregate_apply, mcdmAggregate_apply]
  exact pfinwbm_mono T hT hn hp hq hω_pos hω_sum hcomp hν

/-- Non-strict preference relation in Step 4 of the MCDM model: alternative $i$ is weakly preferred
to alternative $j$ ($A_i \succeq_{\mathrm{W}} A_j$) iff $r_j \preceq_{\mathrm{W}} r_i$. -/
def mcdmPrefers (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN)
    (i j : Fin m) : Prop :=
  (mcdmAggregate T hT p q ω kind D j).wuLE (mcdmAggregate T hT p q ω kind D i)

/-- Definitional unfolding of `mcdmPrefers`. -/
lemma mcdmPrefers_def (T : TNorm) (hT : T.IsStrict) {m n : ℕ} :
    mcdmPrefers (m := m) (n := n) T hT = fun p q ω kind D i j ↦
      (mcdmAggregate T hT p q ω kind D j).wuLE (mcdmAggregate T hT p q ω kind D i) := by rfl

/-- Unfolding characterization of `mcdmPrefers`. -/
@[simp] lemma mcdmPrefers_iff (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN)
    (i j : Fin m) :
    mcdmPrefers T hT p q ω kind D i j ↔
      (mcdmAggregate T hT p q ω kind D j).wuLE (mcdmAggregate T hT p q ω kind D i) := by rfl

/-- Totality of the MCDM preference relation induced by the Wu linear order. -/
theorem mcdmPrefers_total (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN)
    (i j : Fin m) :
    mcdmPrefers T hT p q ω kind D i j ∨ mcdmPrefers T hT p q ω kind D j i := by
  simpa only [mcdmPrefers_iff] using
    PFN.wuLE_total (mcdmAggregate T hT p q ω kind D j) (mcdmAggregate T hT p q ω kind D i)

/-- Existence of a most desirable alternative in Step 4 whenever there is at least one candidate
alternative ($m > 0$). -/
theorem mcdmBestAlternative_exists (T : TNorm) (hT : T.IsStrict) {m n : ℕ} (hm : 0 < m)
    (p q : ℝ) (ω : Fin n → ℝ) (kind : Fin n → CriterionKind) (D : Fin m → Fin n → PFN) :
    ∃ i₀ : Fin m, ∀ j : Fin m, mcdmPrefers T hT p q ω kind D i₀ j := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun i ↦ (mcdmAggregate T hT p q ω kind D i).toWuOrder) hne
  exact ⟨i₀, fun j ↦ by
    rw [mcdmPrefers_iff, ← PFN.toWuOrder_le_toWuOrder]
    exact hmax j (Finset.mem_univ j)⟩

/-! ### Section 7 Step 1: Closed-Form Parametric Hamacher PFINWBM Formula -/

private lemma pfn_interior_units {α : PFN} (hμ : 0 < α.μ) (hν : 0 < α.ν) :
    (0 : unitInterval) < α.μUnit ∧ α.μUnit < 1 ∧ (0 : unitInterval) < α.ηAddμUnit ∧
    α.ηAddμUnit < 1 ∧ (0 : unitInterval) < α.νUnit ∧ α.νUnit < 1 := by
  refine ⟨Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_zero, PFN.coe_μUnit]; exact hμ),
    Subtype.coe_lt_coe.mp (by
      rw [Set.Icc.coe_one, PFN.coe_μUnit]; linarith [α.η_nonneg, α.sum_le_one]),
    Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_zero, PFN.coe_ηAddμUnit]; linarith [α.η_nonneg]),
    Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_one, PFN.coe_ηAddμUnit]; linarith [α.sum_le_one]),
    Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_zero, PFN.coe_νUnit]; exact hν),
    Subtype.coe_lt_coe.mp (by
      rw [Set.Icc.coe_one, PFN.coe_νUnit]; linarith [α.η_nonneg, α.sum_le_one])⟩

private lemma pairStrictGenInv_int' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {x y : unitInterval} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) :
    0 < strictGenInv hτ (ENNReal.ofReal p * τ x + ENNReal.ofReal q * τ y) ∧
    strictGenInv hτ (ENNReal.ofReal p * τ x + ENNReal.ofReal q * τ y) < 1 :=
  ⟨(strictGenInv_pos_iff hτ).mpr (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ.lt_top_of_pos hx0),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ.lt_top_of_pos hy0)⟩),
    (strictGenInv_lt_one_iff hτ).mpr (lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne' (hτ.pos_of_lt_one hx1).ne') le_self_add)⟩

private lemma pairDualStrictGenInv_int' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {x y : unitInterval} (hx0 : 0 < x) (hx1 : x < 1) (hy1 : y < 1) :
    0 < dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x +
      ENNReal.ofReal q * dualStrictGen τ y) ∧
    dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x +
      ENNReal.ofReal q * dualStrictGen τ y) < 1 := by
  have h0 : 0 < dualStrictGen τ x := by
    rw [← dualStrictGen_zero hτ]; exact (dualStrictGen_strictMono hτ) hx0
  have h1 : dualStrictGen τ x < ⊤ := by
    rw [← dualStrictGen_one hτ]; exact (dualStrictGen_strictMono hτ) hx1
  have h2 : dualStrictGen τ y < ⊤ := by
    rw [← dualStrictGen_one hτ]; exact (dualStrictGen_strictMono hτ) hy1
  constructor
  · rw [← dualStrictGenInv_zero hτ]
    exact (dualStrictGenInv_strictMono hτ) (lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne' h0.ne') le_self_add)
  · rw [← dualStrictGenInv_top hτ]
    exact (dualStrictGenInv_strictMono hτ) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩)

private lemma pairOtimesEtaAddNuUnit_int' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {α₁ α₂ : PFN}
    (hμ₁ : 0 < α₁.μ) (hν₁ : 0 < α₁.ν) (hμ₂ : 0 < α₂.μ) (hν₂ : 0 < α₂.ν) :
    0 < pairOtimesEtaAddNuUnit hτ p q α₁ α₂ ∧ pairOtimesEtaAddNuUnit hτ p q α₁ α₂ < 1 := by
  have u₁ := pfn_interior_units hμ₁ hν₁
  have u₂ := pfn_interior_units hμ₂ hν₂
  have hμ_int := pairStrictGenInv_int' hτ (q := q) hp u₁.1 u₁.2.1 u₂.1
  have hν_int := pairDualStrictGenInv_int' hτ (q := q) hp u₁.2.2.2.2.1 u₁.2.2.2.2.2 u₂.2.2.2.2.2
  have hle1 : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
        ENNReal.ofReal q * τ α₂.μUnit) : ℝ) ≤
      (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) :=
    (strictGenInv_strictAnti hτ).antitone (add_le_add
      (mul_le_mul_right (hτ.strictAnti.antitone α₁.μUnit_le_ηAddμUnit) _)
      (mul_le_mul_right (hτ.strictAnti.antitone α₂.μUnit_le_ηAddμUnit) _))
  have hle2 : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) ≤
      1 - (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := by
    rw [dualStrictGenInv_def, unitInterval.coe_symm_eq, sub_sub_cancel]
    refine (strictGenInv_strictAnti hτ).antitone ?_
    rw [dualStrictGen_def, dualStrictGen_def]
    exact add_le_add (mul_le_mul_right (hτ.strictAnti.antitone α₁.ηAddμUnit_le_symm_νUnit) _)
      (mul_le_mul_right (hτ.strictAnti.antitone α₂.ηAddμUnit_le_symm_νUnit) _)
  have hν0 : (0 : ℝ) < (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
      ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := hν_int.1
  have hμ0 : (0 : ℝ) < (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
      ENNReal.ofReal q * τ α₂.μUnit) : ℝ) := hμ_int.1
  exact ⟨Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_zero, coe_pairOtimesEtaAddNuUnit]; linarith),
    Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_one, coe_pairOtimesEtaAddNuUnit]; linarith)⟩

private lemma pfinwbmInnerGen_int' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) {ω : Fin n → ℝ}
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    0 < (pfinwbmInnerGen hτ p q ω α).μUnit ∧ (pfinwbmInnerGen hτ p q ω α).μUnit < 1 ∧
    0 < (pfinwbmInnerGen hτ p q ω α).ηAddμUnit ∧ (pfinwbmInnerGen hτ p q ω α).ηAddμUnit < 1 ∧
    0 < (pfinwbmInnerGen hτ p q ω α).νUnit ∧ (pfinwbmInnerGen hτ p q ω α).νUnit < 1 := by
  obtain ⟨x₀, hx₀⟩ := offDiagPairs_nonempty hn
  have hw₀ := normPairWeight_pos hn hω_pos hω_sum x₀.1 x₀.2
  have hγμ_pos : 0 < (pfinwbmInnerGen hτ p q ω α).μ := by
    rw [pfinwbmInnerGen_μ, ← Set.Icc.coe_zero, Subtype.coe_lt_coe, ← dualStrictGenInv_zero hτ]
    apply dualStrictGenInv_strictMono hτ
    have u1 := pfn_interior_units (hμ x₀.1) (hν x₀.1)
    have u2 := pfn_interior_units (hμ x₀.2) (hν x₀.2)
    have h0 := (pairStrictGenInv_int' hτ (q := q) hp u1.1 u1.2.1 u2.1).1
    have hd : 0 < dualStrictGen τ (strictGenInv hτ
        (ENNReal.ofReal p * τ (α x₀.1).μUnit + ENNReal.ofReal q * τ (α x₀.2).μUnit)) := by
      rw [← dualStrictGen_zero hτ]; exact (dualStrictGen_strictMono hτ) h0
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw₀).ne' hd.ne')
      (Finset.single_le_sum (f := fun x : Fin n × Fin n ↦
        ENNReal.ofReal (normPairWeight ω x.1 x.2) * dualStrictGen τ (strictGenInv hτ
          (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit)))
        (fun _ _ ↦ bot_le) hx₀)
  have hγν_pos : 0 < (pfinwbmInnerGen hτ p q ω α).ν := by
    rw [pfinwbmInnerGen_ν, ← Set.Icc.coe_zero, Subtype.coe_lt_coe, strictGenInv_pos_iff hτ]
    refine ENNReal.sum_lt_top.mpr fun x _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hτ.lt_top_of_pos ?_)
    have u1 := pfn_interior_units (hμ x.1) (hν x.1)
    have u2 := pfn_interior_units (hμ x.2) (hν x.2)
    exact (pairDualStrictGenInv_int' hτ (q := q) hp u1.2.2.2.2.1 u1.2.2.2.2.2 u2.2.2.2.2.2).1
  exact pfn_interior_units hγμ_pos hγν_pos

private lemma one_le_ham_arg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ γ / x + 1 - γ := by
  linarith [(le_div_iff₀ hx0).mpr (mul_le_of_le_one_right hγ.le hx1)]

private lemma one_lt_ham_arg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x < 1) :
    1 < γ / x + 1 - γ := by
  linarith [(lt_div_iff₀ hx0).mpr (mul_lt_of_lt_one_right hγ hx1)]

private lemma ham_dual_rewrite {γ E : ℝ} (hγ : 0 < γ) (hE : γ < E) :
    γ / (1 - γ / E) + 1 - γ = γ ^ 2 / (E - γ) + 1 := by
  have hE0 : E ≠ 0 := (lt_trans hγ hE).ne'
  have hsub : E - γ ≠ 0 := sub_ne_zero.mpr hE.ne'
  have hden : 1 - γ / E ≠ 0 := by
    rw [sub_ne_zero]; exact ((div_lt_one (lt_trans hγ hE)).mpr hE).ne'
  field_simp; ring

private lemma ham_pair_eval {γ p q : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hq : 0 < q)
    {x y : unitInterval} (hx : 0 < x) (hy : 0 < y) :
    (strictGenInv (isStrictGenerator_hamacherParamGenerator hγ)
        (ENNReal.ofReal p * hamacherParamGenerator γ x +
          ENNReal.ofReal q * hamacherParamGenerator γ y) : ℝ) =
      γ / ((γ / (x : ℝ) + 1 - γ) ^ p * (γ / (y : ℝ) + 1 - γ) ^ q + γ - 1) := by
  have hax := one_le_ham_arg hγ hx x.2.2
  have hay := one_le_ham_arg hγ hy y.2.2
  have hnx : 0 ≤ Real.log (γ / (x : ℝ) + 1 - γ) := Real.log_nonneg hax
  have hny : 0 ≤ Real.log (γ / (y : ℝ) + 1 - γ) := Real.log_nonneg hay
  rw [hamacherParamGenerator_of_pos γ hx, hamacherParamGenerator_of_pos γ hy,
    ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (mul_nonneg hp.le hnx) (mul_nonneg hq.le hny),
    coe_strictGenInv_hamacherParamGenerator_ofReal hγ
      (add_nonneg (mul_nonneg hp.le hnx) (mul_nonneg hq.le hny)),
    Real.exp_add, mul_comm p, mul_comm q,
    ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hax),
    ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hay)]

private lemma ham_wsum_eval {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0 < γ)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) {f : ι → unitInterval} (hf : ∀ i ∈ s, 0 < f i) :
    (strictGenInv (isStrictGenerator_hamacherParamGenerator hγ)
        (∑ i ∈ s, ENNReal.ofReal (w i) * hamacherParamGenerator γ (f i)) : ℝ) =
      γ / ((∏ i ∈ s, (γ / (f i : ℝ) + 1 - γ) ^ w i) + γ - 1) := by
  have hnn : ∀ i ∈ s, 0 ≤ w i * Real.log (γ / (f i : ℝ) + 1 - γ) := fun i hi ↦
    mul_nonneg (hw i hi).le (Real.log_nonneg (one_le_ham_arg hγ (hf i hi) (f i).2.2))
  have hsum : (∑ i ∈ s, ENNReal.ofReal (w i) * hamacherParamGenerator γ (f i)) =
      ENNReal.ofReal (∑ i ∈ s, w i * Real.log (γ / (f i : ℝ) + 1 - γ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hamacherParamGenerator_of_pos γ (hf i hi), ← ENNReal.ofReal_mul (hw i hi).le]
  have hprod : (∏ i ∈ s, Real.exp (w i * Real.log (γ / (f i : ℝ) + 1 - γ))) =
      ∏ i ∈ s, (γ / (f i : ℝ) + 1 - γ) ^ w i :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [mul_comm (w i), ← Real.rpow_def_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_ham_arg hγ (hf i hi) (f i).2.2))]
  rw [hsum, coe_strictGenInv_hamacherParamGenerator_ofReal hγ (Finset.sum_nonneg hnn),
    Real.exp_sum, hprod]

/-- Closed-form formula for the parametric Hamacher PFINWBM operator
$\mathrm{PFINWBM}_{T_\gamma^{\mathrm{H}}}^{p,q}$ ($\gamma > 0$) from Section 7 Step 1, valid
for $n \ge 2$, $p, q > 0$, strictly positive weights $\omega$ summing to $1$, and interior
picture fuzzy inputs ($\mu_{\alpha_j} > 0$, $\nu_{\alpha_j} > 0$). -/
theorem pfinwbm_hamacherParam_formula {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ j, 0 < ω j)
    (hω_sum : ∑ j, ω j = 1) {α : Fin n → PFN}
    (hμ : ∀ j, 0 < (α j).μ) (hν : ∀ j, 0 < (α j).ν) :
    let η₁ : Fin n → Fin n → ℝ := fun j k ↦
      (γ / ((α j).η + (α j).μ) + 1 - γ) ^ p *
        (γ / ((α k).η + (α k).μ) + 1 - γ) ^ q + γ - 1
    let η₂ : Fin n → Fin n → ℝ := fun j k ↦
      (γ / (α j).μ + 1 - γ) ^ p * (γ / (α k).μ + 1 - γ) ^ q + γ - 1
    let η₃ : Fin n → Fin n → ℝ := fun j k ↦
      (γ / (1 - (α j).ν) + 1 - γ) ^ p * (γ / (1 - (α k).ν) + 1 - γ) ^ q + γ - 1
    let μhat : ℝ :=
      1 - γ / ((∏ x ∈ offDiagPairs n,
        (γ ^ 2 / (η₂ x.1 x.2 - γ) + 1) ^ normPairWeight ω x.1 x.2) + γ - 1)
    let νhat : ℝ :=
      γ / ((∏ x ∈ offDiagPairs n,
        (γ ^ 2 / (η₃ x.1 x.2 - γ) + 1) ^ normPairWeight ω x.1 x.2) + γ - 1)
    let ηhat : ℝ :=
      γ / ((∏ x ∈ offDiagPairs n,
        (γ / (γ / η₁ x.1 x.2 - γ / η₂ x.1 x.2 + 1 - γ / η₃ x.1 x.2) + 1 - γ) ^
          normPairWeight ω x.1 x.2) + γ - 1) - νhat
    (pfinwbm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q ω α).μ =
      γ / ((γ / μhat + 1 - γ) ^ (1 / (p + q)) + γ - 1) ∧
    (pfinwbm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q ω α).η =
      γ / ((γ / (ηhat + μhat) + 1 - γ) ^ (1 / (p + q)) + γ - 1) -
        γ / ((γ / μhat + 1 - γ) ^ (1 / (p + q)) + γ - 1) ∧
    (pfinwbm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q ω α).ν =
      1 - γ / ((γ / (1 - νhat) + 1 - γ) ^ (1 / (p + q)) + γ - 1) := by
  intro η₁ η₂ η₃ μhat νhat ηhat
  set τ := hamacherParamGenerator γ
  have hτ := isStrictGenerator_hamacherParamGenerator hγ
  have hg := isAdditiveGenerator_hamacherParam hγ
  have hS := isStrict_hamacherParam hγ
  have hw : ∀ x ∈ offDiagPairs n, 0 < normPairWeight ω x.1 x.2 := fun x _ ↦
    normPairWeight_pos hn hω_pos hω_sum x.1 x.2
  have hη₂_gt : ∀ j k, γ < η₂ j k := fun j k ↦ by
    have h1 := Real.one_lt_rpow (one_lt_ham_arg (x := (α j).μ) hγ (hμ j)
      (by linarith [hν j, (α j).η_nonneg, (α j).sum_le_one])) hp
    have h2 := Real.one_lt_rpow (one_lt_ham_arg (x := (α k).μ) hγ (hμ k)
      (by linarith [hν k, (α k).η_nonneg, (α k).sum_le_one])) hq
    have hmul := one_lt_mul_of_lt_of_le h1 h2.le
    dsimp [η₂]; linarith
  have hη₃_gt : ∀ j k, γ < η₃ j k := fun j k ↦ by
    have h1 := Real.one_lt_rpow (one_lt_ham_arg (x := 1 - (α j).ν) hγ
      (by linarith [hμ j, (α j).η_nonneg, (α j).sum_le_one]) (by linarith [hν j])) hp
    have h2 := Real.one_lt_rpow (one_lt_ham_arg (x := 1 - (α k).ν) hγ
      (by linarith [hμ k, (α k).η_nonneg, (α k).sum_le_one]) (by linarith [hν k])) hq
    have hmul := one_lt_mul_of_lt_of_le h1 h2.le
    dsimp [η₃]; linarith
  have he₁ : ∀ j k, (strictGenInv hτ (ENNReal.ofReal p * τ (α j).ηAddμUnit +
      ENNReal.ofReal q * τ (α k).ηAddμUnit) : ℝ) = γ / η₁ j k := fun j k ↦ by
    rw [ham_pair_eval hγ hp hq (pfn_interior_units (hμ j) (hν j)).2.2.1
      (pfn_interior_units (hμ k) (hν k)).2.2.1, PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit]
  have he₂ : ∀ j k, (strictGenInv hτ (ENNReal.ofReal p * τ (α j).μUnit +
      ENNReal.ofReal q * τ (α k).μUnit) : ℝ) = γ / η₂ j k := fun j k ↦ by
    rw [ham_pair_eval hγ hp hq (pfn_interior_units (hμ j) (hν j)).1
      (pfn_interior_units (hμ k) (hν k)).1, PFN.coe_μUnit, PFN.coe_μUnit]
  have he₃ : ∀ j k, (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (α j).νUnit +
      ENNReal.ofReal q * dualStrictGen τ (α k).νUnit) : ℝ) = 1 - γ / η₃ j k := fun j k ↦ by
    have hσj : 0 < σ (α j).νUnit := Subtype.coe_lt_coe.mp (by
      rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq, PFN.coe_νUnit]
      linarith [hμ j, (α j).η_nonneg, (α j).sum_le_one])
    have hσk : 0 < σ (α k).νUnit := Subtype.coe_lt_coe.mp (by
      rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq, PFN.coe_νUnit]
      linarith [hμ k, (α k).η_nonneg, (α k).sum_le_one])
    rw [dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def, unitInterval.coe_symm_eq,
      ham_pair_eval hγ hp hq hσj hσk, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      PFN.coe_νUnit, PFN.coe_νUnit]
  have hpair : ∀ j k, (pairOtimesEtaAddNuUnit hτ p q (α j) (α k) : ℝ) =
      γ / η₁ j k - γ / η₂ j k + 1 - γ / η₃ j k := fun j k ↦ by
    rw [coe_pairOtimesEtaAddNuUnit, he₁, he₂, he₃]; ring
  have hμhat : (pfinwbmInnerGen hτ p q ω α).μ = μhat := by
    rw [pfinwbmInnerGen_μ, dualStrictGenInv_def, unitInterval.coe_symm_eq]
    simp_rw [dualStrictGen_def]
    rw [ham_wsum_eval (offDiagPairs n) hγ hw (fun x _ ↦ Subtype.coe_lt_coe.mp (by
      rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq]
      exact sub_pos.mpr (pairStrictGenInv_int' hτ (q := q) hp
        (pfn_interior_units (hμ x.1) (hν x.1)).1 (pfn_interior_units (hμ x.1) (hν x.1)).2.1
        (pfn_interior_units (hμ x.2) (hν x.2)).1).2))]
    dsimp only [μhat]
    congr 4
    exact Finset.prod_congr rfl fun x _ ↦ by
      rw [unitInterval.coe_symm_eq, he₂, ham_dual_rewrite hγ (hη₂_gt x.1 x.2)]
  have hνhat : (pfinwbmInnerGen hτ p q ω α).ν = νhat := by
    rw [pfinwbmInnerGen_ν, ham_wsum_eval (offDiagPairs n) hγ hw (fun x _ ↦
      (pairDualStrictGenInv_int' hτ (q := q) hp (pfn_interior_units (hμ x.1) (hν x.1)).2.2.2.2.1
        (pfn_interior_units (hμ x.1) (hν x.1)).2.2.2.2.2
        (pfn_interior_units (hμ x.2) (hν x.2)).2.2.2.2.2).1)]
    dsimp only [νhat]
    congr 3
    exact Finset.prod_congr rfl fun x _ ↦ by rw [he₃, ham_dual_rewrite hγ (hη₃_gt x.1 x.2)]
  have hηhat : (pfinwbmInnerGen hτ p q ω α).η = ηhat := by
    rw [pfinwbmInnerGen_η, ham_wsum_eval (offDiagPairs n) hγ hw (fun x _ ↦
      (pairOtimesEtaAddNuUnit_int' hτ (q := q) hp (hμ x.1) (hν x.1) (hμ x.2) (hν x.2)).1),
      ham_wsum_eval (offDiagPairs n) hγ hw (fun x _ ↦
        (pairDualStrictGenInv_int' hτ (q := q) hp (pfn_interior_units (hμ x.1) (hν x.1)).2.2.2.2.1
          (pfn_interior_units (hμ x.1) (hν x.1)).2.2.2.2.2
          (pfn_interior_units (hμ x.2) (hν x.2)).2.2.2.2.2).1)]
    dsimp only [ηhat, νhat]
    congr 1
    · congr 3; exact Finset.prod_congr rfl fun x _ ↦ by rw [hpair]
    · congr 3; exact Finset.prod_congr rfl fun x _ ↦ by
        rw [he₃, ham_dual_rewrite hγ (hη₃_gt x.1 x.2)]
  have hint := pfinwbmInnerGen_int' hτ hn (q := q) hp hω_pos hω_sum hμ hν
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  have hscale : ∀ {u : unitInterval}, 0 < u →
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ u) : ℝ) =
        γ / ((γ / (u : ℝ) + 1 - γ) ^ (1 / (p + q)) + γ - 1) := fun {u} hu ↦ by
    have ha := one_le_ham_arg hγ hu u.2.2
    rw [show τ u = ENNReal.ofReal (Real.log (γ / (u : ℝ) + 1 - γ)) from
        hamacherParamGenerator_of_pos γ hu,
      ← ENNReal.ofReal_mul hpq.le,
      coe_strictGenInv_hamacherParamGenerator_ofReal hγ
        (mul_nonneg hpq.le (Real.log_nonneg ha)),
      mul_comm (1 / (p + q)), ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one ha)]
  refine ⟨?_, ?_, ?_⟩
  · rw [pfinwbm_μ_eq hS hτ hg hn hp hq hω_pos hω_sum, hscale hint.1, PFN.coe_μUnit, hμhat]
  · rw [pfinwbm_η_eq hS hτ hg hn hp hq hω_pos hω_sum, hscale hint.2.2.1, hscale hint.1,
      PFN.coe_ηAddμUnit, PFN.coe_μUnit, hηhat, hμhat]
  · rw [pfinwbm_ν_eq hS hτ hg hn hp hq hω_pos hω_sum, dualStrictGenInv_def, dualStrictGen_def,
      unitInterval.coe_symm_eq,
      hscale (Subtype.coe_lt_coe.mp (by
        rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq]; exact sub_pos.mpr hint.2.2.2.2.2)),
      unitInterval.coe_symm_eq, PFN.coe_νUnit, hνhat]

/-! ### Section 7: Concrete ERP System Selection Example -/

/-- Criteria weight vector $\omega = (0.2, 0.1, 0.3, 0.4)^{\mathrm{T}}$ from Section 7. -/
noncomputable def erpWeights : Fin 4 → ℝ := ![1 / 5, 1 / 10, 3 / 10, 2 / 5]

/-- Definitional unfolding of `erpWeights`. -/
lemma erpWeights_def : erpWeights = ![1 / 5, 1 / 10, 3 / 10, 2 / 5] := by
  rfl

/-- All entries of `erpWeights` are strictly positive. -/
theorem erpWeights_pos (j : Fin 4) : 0 < erpWeights j := by
  fin_cases j <;> norm_num [erpWeights]

/-- The entries of `erpWeights` sum to $1$. -/
theorem erpWeights_sum_eq_one : ∑ j : Fin 4, erpWeights j = 1 := by
  simp [Fin.sum_univ_four, erpWeights]
  norm_num

private noncomputable def erpEntry (a b c : ℕ) (h : a + b + c ≤ 100) : PFN where
  μ := (a : ℝ) / 100
  η := (b : ℝ) / 100
  ν := (c : ℝ) / 100
  μ_nonneg := by positivity
  η_nonneg := by positivity
  ν_nonneg := by positivity
  sum_le_one := by
    have h' : (a : ℝ) + (b : ℝ) + (c : ℝ) ≤ 100 := by exact_mod_cast h
    linarith

/-- Picture fuzzy decision matrix $D = (\alpha_{ij})_{5 \times 4}$ from Table 1.
Rows correspond to the five candidate ERP systems $A_1, \dots, A_5$ and columns to the four
benefit criteria $G_1, \dots, G_4$. -/
noncomputable def erpMatrix : Fin 5 → Fin 4 → PFN :=
  ![![erpEntry 53 33 9 (by decide), erpEntry 89 8 3 (by decide),
      erpEntry 42 35 18 (by decide), erpEntry 8 89 2 (by decide)],
    ![erpEntry 73 12 8 (by decide), erpEntry 13 64 21 (by decide),
      erpEntry 3 82 13 (by decide), erpEntry 73 15 8 (by decide)],
    ![erpEntry 91 3 2 (by decide), erpEntry 7 9 5 (by decide),
      erpEntry 4 85 10 (by decide), erpEntry 68 26 6 (by decide)],
    ![erpEntry 85 9 5 (by decide), erpEntry 74 16 10 (by decide),
      erpEntry 2 89 5 (by decide), erpEntry 8 84 6 (by decide)],
    ![erpEntry 90 5 2 (by decide), erpEntry 68 8 21 (by decide),
      erpEntry 5 87 6 (by decide), erpEntry 13 75 9 (by decide)]]

/-- Every entry of `erpMatrix` is strictly interior ($\mu_{ij} > 0$ and $\nu_{ij} > 0$). -/
theorem erpMatrix_interior (i : Fin 5) (j : Fin 4) :
    0 < (erpMatrix i j).μ ∧ 0 < (erpMatrix i j).ν := by
  fin_cases i <;> fin_cases j <;> norm_num [erpMatrix, erpEntry]

/-- Aggregated collective picture fuzzy value $r_i$ of ERP system $A_{i+1}$ using the Einstein
(Hamacher $\gamma = 2$) PFINWBM operator with $p = q = 1$ and all benefit criteria. -/
noncomputable def erpAggregate (i : Fin 5) : PFN :=
  mcdmAggregate (TNorm.hamacherParam 2 two_pos) (isStrict_hamacherParam two_pos) 1 1 erpWeights
    (fun _ ↦ .benefit) erpMatrix i

/-- Definitional unfolding of `erpAggregate`. -/
lemma erpAggregate_def :
    erpAggregate = fun i ↦ mcdmAggregate (TNorm.hamacherParam 2 two_pos)
      (isStrict_hamacherParam two_pos) 1 1 erpWeights (fun _ ↦ .benefit) erpMatrix i := by
  rfl

/-- Evaluation of `erpAggregate` directly via `pfinwbm` on the unnormalized row `erpMatrix i`. -/
@[simp] lemma erpAggregate_apply (i : Fin 5) :
    erpAggregate i = pfinwbm (TNorm.hamacherParam 2 two_pos) (isStrict_hamacherParam two_pos)
      1 1 erpWeights (erpMatrix i) := by
  rw [erpAggregate, mcdmAggregate_apply, normalizeDecisionMatrix_benefit (fun _ ↦ rfl)]

/-- Exact Section 7 Step 1 Hamacher closed-form expression for `erpAggregate i` ($\gamma = 2$,
$p = q = 1$). -/
theorem erpAggregate_formula (i : Fin 5) :
    let α := erpMatrix i
    let η₁ : Fin 4 → Fin 4 → ℝ := fun j k ↦
      (2 / ((α j).η + (α j).μ) - 1) * (2 / ((α k).η + (α k).μ) - 1) + 1
    let η₂ : Fin 4 → Fin 4 → ℝ := fun j k ↦
      (2 / (α j).μ - 1) * (2 / (α k).μ - 1) + 1
    let η₃ : Fin 4 → Fin 4 → ℝ := fun j k ↦
      (2 / (1 - (α j).ν) - 1) * (2 / (1 - (α k).ν) - 1) + 1
    let μhat : ℝ :=
      1 - 2 / ((∏ x ∈ offDiagPairs 4,
        (4 / (η₂ x.1 x.2 - 2) + 1) ^ normPairWeight erpWeights x.1 x.2) + 1)
    let νhat : ℝ :=
      2 / ((∏ x ∈ offDiagPairs 4,
        (4 / (η₃ x.1 x.2 - 2) + 1) ^ normPairWeight erpWeights x.1 x.2) + 1)
    let ηhat : ℝ :=
      2 / ((∏ x ∈ offDiagPairs 4,
        (2 / (2 / η₁ x.1 x.2 - 2 / η₂ x.1 x.2 + 1 - 2 / η₃ x.1 x.2) - 1) ^
          normPairWeight erpWeights x.1 x.2) + 1) - νhat
    (erpAggregate i).μ = 2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) ∧
    (erpAggregate i).η =
      2 / ((2 / (ηhat + μhat) - 1) ^ (1 / 2 : ℝ) + 1) -
        2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) ∧
    (erpAggregate i).ν = 1 - 2 / ((2 / (1 - νhat) - 1) ^ (1 / 2 : ℝ) + 1) := by
  have h := pfinwbm_hamacherParam_formula two_pos (by decide : 2 ≤ 4) zero_lt_one zero_lt_one
    erpWeights_pos erpWeights_sum_eq_one (fun j ↦ (erpMatrix_interior i j).1)
    (fun j ↦ (erpMatrix_interior i j).2)
  have hsub : ∀ x : ℝ, x + 1 - 2 = x - 1 := fun x ↦ by ring
  have hadd : ∀ x : ℝ, x + 2 - 1 = x + 1 := fun x ↦ by ring
  have hadd2 : ∀ x : ℝ, x + 2 - 1 - 2 = x - 1 := fun x ↦ by ring
  simpa only [erpAggregate_apply, Real.rpow_one, hsub, hadd, hadd2,
    show (2 : ℝ) ^ 2 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-! ### Rational Logarithm and Square-Root Bracketing for Tables 2 and 3 -/

private lemma atanh_log_bounds {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    2 * (T + T ^ 3 / 3 + T ^ 5 / 5) ≤ Real.log ((1 + T) / (1 - T)) ∧
    Real.log ((1 + T) / (1 - T)) ≤
      2 * (T + T ^ 3 / 3 + T ^ 5 / 5 + T ^ 7 / (7 * (1 - T ^ 2))) := by
  have hT2 : 0 < 1 - T ^ 2 := by nlinarith
  have hd_log : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have d1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1
    have d2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).const_sub 1).log h2
    exact (show 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) by field_simp [h1, h2, h12]; ring) ▸
      d1.sub d2
  have hd_poly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)) (2 * (1 + t ^ 2 + t ^ 4)) t := by
    intro t
    have d3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
      (show (3 : ℕ) * t ^ (3 - 1) / 3 = t ^ 2 by norm_num) ▸ (hasDerivAt_pow 3 t).div_const 3
    have d5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t :=
      (show (5 : ℕ) * t ^ (5 - 1) / 5 = t ^ 4 by norm_num) ▸ (hasDerivAt_pow 5 t).div_const 5
    exact (((hasDerivAt_id t).add d3).add d5).const_mul 2
  rw [Real.log_div (by linarith) (by linarith)]
  constructor
  · let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - Real.log (1 - s) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
    have hd_f : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt f (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)) t := fun t ht ↦
      (hd_log t ht).sub (hd_poly t)
    have h0T := (monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hd_f t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_f t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Set.Icc 0 T := interior_subset ht
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        rw [(hd_f t ht').deriv,
          show 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) by
            field_simp [hden.ne']; ring]
        exact div_nonneg (by positivity) hden.le))
      (Set.left_mem_Icc.mpr hT0) (Set.right_mem_Icc.mpr hT0) hT0
    dsimp only [f] at h0T; norm_num at h0T; linarith
  · let c : ℝ := 2 / (7 * (1 - T ^ 2))
    let g : ℝ → ℝ := fun s ↦
      2 * (s + s ^ 3 / 3 + s ^ 5 / 5) + c * s ^ 7 - (Real.log (1 + s) - Real.log (1 - s))
    have hd_g : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4) + 2 * t ^ 6 / (1 - T ^ 2) - 2 / (1 - t ^ 2)) t := by
      intro t ht
      have d7 : HasDerivAt (fun s : ℝ ↦ c * s ^ 7) (2 * t ^ 6 / (1 - T ^ 2)) t :=
        (show c * ((7 : ℕ) * t ^ (7 - 1)) = 2 * t ^ 6 / (1 - T ^ 2) by
          dsimp only [c]; field_simp [hT2.ne']; norm_num) ▸ (hasDerivAt_pow 7 t).const_mul c
      exact ((hd_poly t).add d7).sub (hd_log t ht)
    have h0T := (monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hd_g t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_g t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Set.Icc 0 T := interior_subset ht
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        rw [(hd_g t ht').deriv,
          show 2 * (1 + t ^ 2 + t ^ 4) + 2 * t ^ 6 / (1 - T ^ 2) - 2 / (1 - t ^ 2) =
            2 * t ^ 6 * (T ^ 2 - t ^ 2) / ((1 - T ^ 2) * (1 - t ^ 2)) by
              field_simp [hden.ne', hT2.ne']; ring]
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [ht'.1, ht'.2]))
          (mul_pos hT2 hden).le))
      (Set.left_mem_Icc.mpr hT0) (Set.right_mem_Icc.mpr hT0) hT0
    dsimp only [g, c] at h0T; norm_num at h0T
    have hrew : 2 * (T + T ^ 3 / 3 + T ^ 5 / 5 + T ^ 7 / (7 * (1 - T ^ 2))) =
        2 * (T + T ^ 3 / 3 + T ^ 5 / 5) + 2 / (7 * (1 - T ^ 2)) * T ^ 7 := by ring
    linarith

private lemma log_two_bounds :
    (693146 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 / 1000000 : ℝ) := by
  have h1 := atanh_log_bounds (T := 1 / 7) (by norm_num) (by norm_num)
  have h2 := atanh_log_bounds (T := 1 / 17) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 by norm_num] at h1
  rw [show (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) = 9 / 8 by norm_num] at h2
  have hlog2 : Real.log (2 : ℝ) = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    conv_lhs => rw [show (2 : ℝ) = (4 / 3) ^ (2 : ℕ) * (9 / 8) by norm_num]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hlog2]; constructor <;> linarith

private noncomputable def logLo (k : ℕ) (x : ℝ) : ℝ :=
  let t := (x / (2 : ℝ) ^ k - 1) / (x / (2 : ℝ) ^ k + 1)
  (k : ℝ) * (693146 / 1000000) + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)

private noncomputable def logHi (k : ℕ) (x : ℝ) : ℝ :=
  let t := (x / (2 : ℝ) ^ k - 1) / (x / (2 : ℝ) ^ k + 1)
  (k : ℝ) * (693148 / 1000000) + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2)))

private lemma log_bounds_dyadic {k : ℕ} {x : ℝ}
    (hx1 : (2 : ℝ) ^ k ≤ x) (hx2 : x ≤ (2 : ℝ) ^ (k + 1)) :
    logLo k x ≤ Real.log x ∧ Real.log x ≤ logHi k x := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set y : ℝ := x / (2 : ℝ) ^ k
  have hy1 : 1 ≤ y := (one_le_div h2k).mpr hx1
  have hy2 : y ≤ 2 := (div_le_iff₀ h2k).mpr (by rw [pow_succ'] at hx2; linarith)
  set t : ℝ := (y - 1) / (y + 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hy_eq : (1 + t) / (1 - t) = y := by
    dsimp only [t]; field_simp [show y + 1 ≠ 0 by linarith]; ring
  have hlog_x : Real.log x = (k : ℝ) * Real.log 2 + Real.log y := by
    conv_lhs => rw [show x = (2 : ℝ) ^ k * y by dsimp only [y]; field_simp [h2k.ne']]
    rw [Real.log_mul h2k.ne' (by linarith), Real.log_pow]
  have hb := atanh_log_bounds ht0 ht1
  rw [hy_eq] at hb
  have hl2 := log_two_bounds
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  dsimp only [logLo, logHi]; rw [hlog_x]; exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def erpPairW : Fin 6 → ℝ :=
  ![17 / 360, 9 / 56, 7 / 30, 8 / 105, 1 / 9, 13 / 35]

private lemma offDiagPairs_four_eq :
    offDiagPairs 4 =
      ({(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0),
        (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)} : Finset (Fin 4 × Fin 4)) := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

private lemma prod_offDiagPairs_four_symm (f : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ j k, f j k = f k j) (hpos : ∀ j k, j ≠ k → 0 < f j k) :
    (∏ x ∈ offDiagPairs 4, (f x.1 x.2) ^ normPairWeight erpWeights x.1 x.2) =
      (f 0 1) ^ erpPairW 0 * (f 0 2) ^ erpPairW 1 * (f 0 3) ^ erpPairW 2 *
      (f 1 2) ^ erpPairW 3 * (f 1 3) ^ erpPairW 4 * (f 2 3) ^ erpPairW 5 := by
  rw [offDiagPairs_four_eq]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  dsimp only
  rw [hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  have hcomb : ∀ (j k : Fin 4) (m : Fin 6), j ≠ k →
      normPairWeight erpWeights j k + normPairWeight erpWeights k j = erpPairW m →
      f j k ^ normPairWeight erpWeights j k * f j k ^ normPairWeight erpWeights k j =
        f j k ^ erpPairW m := fun j k m hjk heq ↦ by rw [← Real.rpow_add (hpos j k hjk), heq]
  have c01 := hcomb 0 1 0 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  have c02 := hcomb 0 2 1 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  have c03 := hcomb 0 3 2 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  have c12 := hcomb 1 2 3 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  have c13 := hcomb 1 3 4 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  have c23 := hcomb 2 3 5 (by decide) (by norm_num [normPairWeight_apply, erpWeights, erpPairW])
  calc _ = ((f 0 1 ^ normPairWeight erpWeights 0 1 * f 0 1 ^ normPairWeight erpWeights 1 0) *
      (f 0 2 ^ normPairWeight erpWeights 0 2 * f 0 2 ^ normPairWeight erpWeights 2 0)) *
      ((f 0 3 ^ normPairWeight erpWeights 0 3 * f 0 3 ^ normPairWeight erpWeights 3 0) *
      (f 1 2 ^ normPairWeight erpWeights 1 2 * f 1 2 ^ normPairWeight erpWeights 2 1)) *
      ((f 1 3 ^ normPairWeight erpWeights 1 3 * f 1 3 ^ normPairWeight erpWeights 3 1) *
      (f 2 3 ^ normPairWeight erpWeights 2 3 * f 2 3 ^ normPairWeight erpWeights 3 2)) := by ring
    _ = _ := by rw [c01, c02, c03, c12, c13, c23]; ring

private lemma erpProd_bounds {a rlo rhi : Fin 6 → ℝ} {k : Fin 6 → ℕ} {kL kU : ℕ} {L U : ℝ}
    (hlo : ∀ i, rlo i ≤ a i) (hhi : ∀ i, a i ≤ rhi i)
    (hkr : ∀ i, (2 : ℝ) ^ k i ≤ rlo i ∧ rhi i ≤ (2 : ℝ) ^ (k i + 1))
    (hkL : (2 : ℝ) ^ kL ≤ L ∧ L ≤ (2 : ℝ) ^ (kL + 1))
    (hkU : (2 : ℝ) ^ kU ≤ U ∧ U ≤ (2 : ℝ) ^ (kU + 1))
    (hsumL : logHi kL L < ∑ i : Fin 6, erpPairW i * logLo (k i) (rlo i))
    (hsumU : ∑ i : Fin 6, erpPairW i * logHi (k i) (rhi i) < logLo kU U) :
    L < a 0 ^ erpPairW 0 * a 1 ^ erpPairW 1 * a 2 ^ erpPairW 2 *
        a 3 ^ erpPairW 3 * a 4 ^ erpPairW 4 * a 5 ^ erpPairW 5 ∧
      a 0 ^ erpPairW 0 * a 1 ^ erpPairW 1 * a 2 ^ erpPairW 2 *
        a 3 ^ erpPairW 3 * a 4 ^ erpPairW 4 * a 5 ^ erpPairW 5 < U := by
  have ha_pos : ∀ i : Fin 6, 0 < a i := fun i ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k i) ((hkr i).1.trans (hlo i))
  have hrlo_pos : ∀ i : Fin 6, 0 < rlo i := fun i ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k i) (hkr i).1
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ kL) hkL.1
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ kU) hkU.1
  have hw_nn : ∀ i : Fin 6, 0 ≤ erpPairW i := fun i ↦ by fin_cases i <;> norm_num [erpPairW]
  have hp : ∀ i : Fin 6, 0 < a i ^ erpPairW i := fun i ↦ Real.rpow_pos_of_pos (ha_pos i) _
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
  have hprod_pos : 0 < a 0 ^ erpPairW 0 * a 1 ^ erpPairW 1 * a 2 ^ erpPairW 2 *
      a 3 ^ erpPairW 3 * a 4 ^ erpPairW 4 * a 5 ^ erpPairW 5 := by positivity
  have hlogP : Real.log (a 0 ^ erpPairW 0 * a 1 ^ erpPairW 1 * a 2 ^ erpPairW 2 *
      a 3 ^ erpPairW 3 * a 4 ^ erpPairW 4 * a 5 ^ erpPairW 5) =
      ∑ i : Fin 6, erpPairW i * Real.log (a i) := by
    rw [Real.log_mul (by positivity) h5.ne', Real.log_mul (by positivity) h4.ne',
      Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) h2.ne',
      Real.log_mul h0.ne' h1.ne']
    simp only [Real.log_rpow (ha_pos _), Fin.sum_univ_six, mul_comm]
  have hSL : Real.log L < ∑ i : Fin 6, erpPairW i * Real.log (a i) :=
    ((log_bounds_dyadic hkL.1 hkL.2).2.trans_lt hsumL).trans_le
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((log_bounds_dyadic (hkr i).1 ((hlo i).trans ((hhi i).trans (hkr i).2))).1.trans
          (Real.log_le_log (hrlo_pos i) (hlo i))) (hw_nn i))
  have hSU : ∑ i : Fin 6, erpPairW i * Real.log (a i) < Real.log U :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((Real.log_le_log (ha_pos i) (hhi i)).trans
        (log_bounds_dyadic ((hkr i).1.trans ((hlo i).trans (hhi i))) (hkr i).2).2)
      (hw_nn i)).trans_lt (hsumU.trans_le (log_bounds_dyadic hkU.1 hkU.2).1)
  rw [← hlogP] at hSL hSU
  exact ⟨(Real.log_lt_log_iff hL_pos hprod_pos).mp hSL,
    (Real.log_lt_log_iff hprod_pos hU_pos).mp hSU⟩

private lemma einstein_rpow_bounds (x : ℝ) {a b : ℝ} (ha0 : 0 < a) (ha2 : a < 2)
    (hb0 : 0 < b) (hb2 : b < 2) (hlo : x < (2 / a - 1) ^ 2) (hhi : (2 / b - 1) ^ 2 < x) :
    a < 2 / (x ^ (1 / 2 : ℝ) + 1) ∧ 2 / (x ^ (1 / 2 : ℝ) + 1) < b := by
  rw [(Real.sqrt_eq_rpow x).symm]
  have hden : 0 < Real.sqrt x + 1 := by linarith [Real.sqrt_nonneg x]
  have h2a : 0 < 2 / a - 1 := by have := (one_lt_div ha0).mpr ha2; linarith
  have h2b : 0 < 2 / b - 1 := by have := (one_lt_div hb0).mpr hb2; linarith
  have hs_lt : Real.sqrt x < 2 / a - 1 := (Real.sqrt_lt' h2a).mpr hlo
  have hs_gt : 2 / b - 1 < Real.sqrt x := (Real.lt_sqrt h2b.le).mpr hhi
  constructor
  · rw [lt_div_iff₀ hden]
    have h2 := mul_lt_mul_of_pos_left (show Real.sqrt x + 1 < 2 / a by linarith) ha0
    rwa [mul_div_cancel₀ _ ha0.ne'] at h2
  · rw [div_lt_iff₀ hden]
    have h2 := mul_lt_mul_of_pos_left (show 2 / b < Real.sqrt x + 1 by linarith) hb0
    rwa [mul_div_cancel₀ _ hb0.ne'] at h2

private noncomputable def erpMuF (i : Fin 5) (j l : Fin 4) : ℝ :=
  4 / ((2 / (erpMatrix i j).μ - 1) * (2 / (erpMatrix i l).μ - 1) - 1) + 1

private noncomputable def erpNuF (i : Fin 5) (j l : Fin 4) : ℝ :=
  4 / ((2 / (1 - (erpMatrix i j).ν) - 1) * (2 / (1 - (erpMatrix i l).ν) - 1) - 1) + 1

private noncomputable def erpEtaF (i : Fin 5) (j l : Fin 4) : ℝ :=
  2 / (2 / ((2 / ((erpMatrix i j).η + (erpMatrix i j).μ) - 1) *
      (2 / ((erpMatrix i l).η + (erpMatrix i l).μ) - 1) + 1) -
    2 / ((2 / (erpMatrix i j).μ - 1) * (2 / (erpMatrix i l).μ - 1) + 1) + 1 -
    2 / ((2 / (1 - (erpMatrix i j).ν) - 1) * (2 / (1 - (erpMatrix i l).ν) - 1) + 1)) - 1

private lemma erp_coords_of_prods_aux {Pμ Pν Pη Lμ Uμ Lν Uν Lη Uη aμ bμ cem dem aν bν : ℝ}
    (hL : 1 < Lμ ∧ 1 < Lν ∧ 1 < Lη)
    (hPμ : Lμ < Pμ ∧ Pμ < Uμ) (hPν : Lν < Pν ∧ Pν < Uν) (hPη : Lη < Pη ∧ Pη < Uη)
    (hchk : 0 < aμ ∧ aμ < 2 ∧ 0 < bμ ∧ bμ < 2 ∧ 0 < cem ∧ cem < 2 ∧ 0 < dem ∧ dem < 2 ∧
      0 < aν ∧ aν < 1 ∧ 0 < bν ∧ bν < 1 ∧
      0 < 1 - 2 / (Lμ + 1) + 2 / (Uη + 1) - 2 / (Lν + 1) ∧
      (Lμ + 3) / (Lμ - 1) < (2 / aμ - 1) ^ 2 ∧ (2 / bμ - 1) ^ 2 < (Uμ + 3) / (Uμ - 1) ∧
      (2 / (1 - aν) - 1) ^ 2 < (Uν + 3) / (Uν - 1) ∧ (Lν + 3) / (Lν - 1) < (2 / (1 - bν) - 1) ^ 2 ∧
      2 / (1 - 2 / (Lμ + 1) + 2 / (Uη + 1) - 2 / (Lν + 1)) - 1 < (2 / cem - 1) ^ 2 ∧
      (2 / dem - 1) ^ 2 < 2 / (1 - 2 / (Uμ + 1) + 2 / (Lη + 1) - 2 / (Uν + 1)) - 1) :
    let μhat := 1 - 2 / (Pμ + 1)
    let νhat := 2 / (Pν + 1)
    let ηhat := 2 / (Pη + 1) - νhat
    aμ < 2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) ∧ 2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) < bμ ∧
    cem - bμ < 2 / ((2 / (ηhat + μhat) - 1) ^ (1 / 2 : ℝ) + 1) -
      2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) ∧
    2 / ((2 / (ηhat + μhat) - 1) ^ (1 / 2 : ℝ) + 1) -
      2 / ((2 / μhat - 1) ^ (1 / 2 : ℝ) + 1) < dem - aμ ∧
    aν < 1 - 2 / ((2 / (1 - νhat) - 1) ^ (1 / 2 : ℝ) + 1) ∧
    1 - 2 / ((2 / (1 - νhat) - 1) ^ (1 / 2 : ℝ) + 1) < bν := by
  intro μhat νhat ηhat
  obtain ⟨hLμ1, hLν1, hLη1⟩ := hL
  obtain ⟨haμ0, haμ2, hbμ0, hbμ2, hcem0, hcem2, hdem0, hdem2, haν0, haν1, hbν0, hbν1,
    hs_lo_pos, hμ_lo, hμ_hi, hν_lo, hν_hi, hem_lo, hem_hi⟩ := hchk
  have hPμ1 : 1 < Pμ := hLμ1.trans hPμ.1
  have hPν1 : 1 < Pν := hLν1.trans hPν.1
  have hPη1 : 1 < Pη := hLη1.trans hPη.1
  have harg : ∀ P : ℝ, 1 < P → 2 / (1 - 2 / (P + 1)) - 1 = (P + 3) / (P - 1) := fun P hP ↦ by
    have h1 : P + 1 ≠ 0 := by linarith
    have h2 : P - 1 ≠ 0 := by linarith
    rw [show 1 - 2 / (P + 1) = (P - 1) / (P + 1) by field_simp [h1]; ring]
    field_simp [h1, h2]; ring
  have hdec : ∀ {x y : ℝ}, 1 < x → x < y → (y + 3) / (y - 1) < (x + 3) / (x - 1) :=
    fun hx hxy ↦ (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hμ_b := einstein_rpow_bounds (2 / μhat - 1) haμ0 haμ2 hbμ0 hbμ2
    (by rw [harg Pμ hPμ1]; exact (hdec hLμ1 hPμ.1).trans hμ_lo)
    (by rw [harg Pμ hPμ1]; exact hμ_hi.trans (hdec hPμ1 hPμ.2))
  have hν_b := einstein_rpow_bounds (2 / (1 - νhat) - 1) (a := 1 - bν) (b := 1 - aν)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [harg Pν hPν1]; exact (hdec hLν1 hPν.1).trans hν_hi)
    (by rw [harg Pν hPν1]; exact hν_lo.trans (hdec hPν1 hPν.2))
  have hdiv : ∀ {x y : ℝ}, 1 < x → x < y → 2 / (y + 1) < 2 / (x + 1) :=
    fun hx hxy ↦ div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  have hs_gt : 1 - 2 / (Lμ + 1) + 2 / (Uη + 1) - 2 / (Lν + 1) < ηhat + μhat := by
    have := hdiv hLμ1 hPμ.1; have := hdiv hPη1 hPη.2; have := hdiv hLν1 hPν.1
    dsimp only [ηhat, μhat, νhat]; linarith
  have hs_lt : ηhat + μhat < 1 - 2 / (Uμ + 1) + 2 / (Lη + 1) - 2 / (Uν + 1) := by
    have := hdiv hPμ1 hPμ.2; have := hdiv hLη1 hPη.1; have := hdiv hPν1 hPν.2
    dsimp only [ηhat, μhat, νhat]; linarith
  have hem_b := einstein_rpow_bounds (2 / (ηhat + μhat) - 1) hcem0 hcem2 hdem0 hdem2
    (by have := div_lt_div_of_pos_left two_pos hs_lo_pos hs_gt; linarith)
    (by have := div_lt_div_of_pos_left two_pos (hs_lo_pos.trans hs_gt) hs_lt; linarith)
  exact ⟨hμ_b.1, hμ_b.2, by linarith [hem_b.1, hμ_b.2], by linarith [hem_b.2, hμ_b.1],
    by linarith [hν_b.2], by linarith [hν_b.1]⟩

private lemma erp_prod_from_pairs {f : Fin 4 → Fin 4 → ℝ} {rlo rhi : Fin 6 → ℝ} {k : Fin 6 → ℕ}
    {kL kU : ℕ} {L U : ℝ} (hsym : ∀ j l, f j l = f l j)
    (hlo : rlo 0 ≤ f 0 1 ∧ rlo 1 ≤ f 0 2 ∧ rlo 2 ≤ f 0 3 ∧
      rlo 3 ≤ f 1 2 ∧ rlo 4 ≤ f 1 3 ∧ rlo 5 ≤ f 2 3)
    (hhi : f 0 1 ≤ rhi 0 ∧ f 0 2 ≤ rhi 1 ∧ f 0 3 ≤ rhi 2 ∧
      f 1 2 ≤ rhi 3 ∧ f 1 3 ≤ rhi 4 ∧ f 2 3 ≤ rhi 5)
    (hkr : ∀ m : Fin 6, (2 : ℝ) ^ k m ≤ rlo m ∧ rhi m ≤ (2 : ℝ) ^ (k m + 1))
    (hkL : (2 : ℝ) ^ kL ≤ L ∧ L ≤ (2 : ℝ) ^ (kL + 1))
    (hkU : (2 : ℝ) ^ kU ≤ U ∧ U ≤ (2 : ℝ) ^ (kU + 1))
    (hsumL : logHi kL L < ∑ m : Fin 6, erpPairW m * logLo (k m) (rlo m))
    (hsumU : ∑ m : Fin 6, erpPairW m * logHi (k m) (rhi m) < logLo kU U) :
    L < (∏ x ∈ offDiagPairs 4, (f x.1 x.2) ^ normPairWeight erpWeights x.1 x.2) ∧
      (∏ x ∈ offDiagPairs 4, (f x.1 x.2) ^ normPairWeight erpWeights x.1 x.2) < U := by
  let a : Fin 6 → ℝ := ![f 0 1, f 0 2, f 0 3, f 1 2, f 1 3, f 2 3]
  have hlo' : ∀ m : Fin 6, rlo m ≤ a m := fun m ↦ by
    fin_cases m <;> simp [a, hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2.1, hlo.2.2.2.2.1, hlo.2.2.2.2.2]
  have hhi' : ∀ m : Fin 6, a m ≤ rhi m := fun m ↦ by
    fin_cases m <;> simp [a, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, hhi.2.2.2.2.1, hhi.2.2.2.2.2]
  have ha_pos : ∀ m : Fin 6, 0 < a m := fun m ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k m) ((hkr m).1.trans (hlo' m))
  have hpos : ∀ j l : Fin 4, j ≠ l → 0 < f j l := fun j l hjl ↦ by
    have h0 := ha_pos 0; have h1 := ha_pos 1; have h2 := ha_pos 2
    have h3 := ha_pos 3; have h4 := ha_pos 4; have h5 := ha_pos 5
    dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
    fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hjl | assumption | rwa [hsym]
  rw [prod_offDiagPairs_four_symm f hsym hpos]
  exact erpProd_bounds hlo' hhi' hkr hkL hkU hsumL hsumU

private def erpPairsIn (f : Fin 4 → Fin 4 → ℝ) (lo hi : Fin 6 → ℝ) : Prop :=
  (lo 0 ≤ f 0 1 ∧ lo 1 ≤ f 0 2 ∧ lo 2 ≤ f 0 3 ∧
    lo 3 ≤ f 1 2 ∧ lo 4 ≤ f 1 3 ∧ lo 5 ≤ f 2 3) ∧
  (f 0 1 ≤ hi 0 ∧ f 0 2 ≤ hi 1 ∧ f 0 3 ≤ hi 2 ∧
    f 1 2 ≤ hi 3 ∧ f 1 3 ≤ hi 4 ∧ f 2 3 ≤ hi 5)

private lemma erp_row_verified {i : Fin 5}
    (rμlo rμhi rνlo rνhi rηlo rηhi : Fin 6 → ℝ) (kμ kν kη : Fin 6 → ℕ)
    (kLμ kUμ kLν kUν kLη kUη : ℕ) (Lμ Uμ Lν Uν Lη Uη : ℝ) {aμ bμ cem dem aν bν : ℝ}
    (hL : 1 < Lμ ∧ 1 < Lν ∧ 1 < Lη := by norm_num)
    (hμ : erpPairsIn (erpMuF i) rμlo rμhi := by norm_num [erpPairsIn, erpMuF, erpMatrix, erpEntry])
    (hν : erpPairsIn (erpNuF i) rνlo rνhi := by norm_num [erpPairsIn, erpNuF, erpMatrix, erpEntry])
    (hη : erpPairsIn (erpEtaF i) rηlo rηhi := by
      norm_num [erpPairsIn, erpEtaF, erpMatrix, erpEntry])
    (hkr : (∀ m : Fin 6, (2 : ℝ) ^ kμ m ≤ rμlo m ∧ rμhi m ≤ (2 : ℝ) ^ (kμ m + 1)) ∧
      (∀ m : Fin 6, (2 : ℝ) ^ kν m ≤ rνlo m ∧ rνhi m ≤ (2 : ℝ) ^ (kν m + 1)) ∧
      (∀ m : Fin 6, (2 : ℝ) ^ kη m ≤ rηlo m ∧ rηhi m ≤ (2 : ℝ) ^ (kη m + 1)) := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro m; fin_cases m <;> norm_num))
    (hkLU : ((2 : ℝ) ^ kLμ ≤ Lμ ∧ Lμ ≤ (2 : ℝ) ^ (kLμ + 1)) ∧
      ((2 : ℝ) ^ kUμ ≤ Uμ ∧ Uμ ≤ (2 : ℝ) ^ (kUμ + 1)) ∧
      ((2 : ℝ) ^ kLν ≤ Lν ∧ Lν ≤ (2 : ℝ) ^ (kLν + 1)) ∧
      ((2 : ℝ) ^ kUν ≤ Uν ∧ Uν ≤ (2 : ℝ) ^ (kUν + 1)) ∧
      ((2 : ℝ) ^ kLη ≤ Lη ∧ Lη ≤ (2 : ℝ) ^ (kLη + 1)) ∧
      ((2 : ℝ) ^ kUη ≤ Uη ∧ Uη ≤ (2 : ℝ) ^ (kUη + 1)) := by norm_num)
    (hsum : logHi kLμ Lμ < ∑ m : Fin 6, erpPairW m * logLo (kμ m) (rμlo m) ∧
      ∑ m : Fin 6, erpPairW m * logHi (kμ m) (rμhi m) < logLo kUμ Uμ ∧
      logHi kLν Lν < ∑ m : Fin 6, erpPairW m * logLo (kν m) (rνlo m) ∧
      ∑ m : Fin 6, erpPairW m * logHi (kν m) (rνhi m) < logLo kUν Uν ∧
      logHi kLη Lη < ∑ m : Fin 6, erpPairW m * logLo (kη m) (rηlo m) ∧
      ∑ m : Fin 6, erpPairW m * logHi (kη m) (rηhi m) < logLo kUη Uη := by
        simp only [Fin.sum_univ_six, erpPairW, logLo, logHi]; norm_num)
    (hchk : 0 < aμ ∧ aμ < 2 ∧ 0 < bμ ∧ bμ < 2 ∧ 0 < cem ∧ cem < 2 ∧ 0 < dem ∧ dem < 2 ∧
      0 < aν ∧ aν < 1 ∧ 0 < bν ∧ bν < 1 ∧
      0 < 1 - 2 / (Lμ + 1) + 2 / (Uη + 1) - 2 / (Lν + 1) ∧
      (Lμ + 3) / (Lμ - 1) < (2 / aμ - 1) ^ 2 ∧ (2 / bμ - 1) ^ 2 < (Uμ + 3) / (Uμ - 1) ∧
      (2 / (1 - aν) - 1) ^ 2 < (Uν + 3) / (Uν - 1) ∧ (Lν + 3) / (Lν - 1) < (2 / (1 - bν) - 1) ^ 2 ∧
      2 / (1 - 2 / (Lμ + 1) + 2 / (Uη + 1) - 2 / (Lν + 1)) - 1 < (2 / cem - 1) ^ 2 ∧
      (2 / dem - 1) ^ 2 < 2 / (1 - 2 / (Uμ + 1) + 2 / (Lη + 1) - 2 / (Uν + 1)) - 1 := by
        norm_num) :
    aμ < (erpAggregate i).μ ∧ (erpAggregate i).μ < bμ ∧
    cem - bμ < (erpAggregate i).η ∧ (erpAggregate i).η < dem - aμ ∧
    aν < (erpAggregate i).ν ∧ (erpAggregate i).ν < bν := by
  have hPμ := erp_prod_from_pairs (fun j l ↦ by dsimp only [erpMuF]; ring) hμ.1 hμ.2 hkr.1
    hkLU.1 hkLU.2.1 hsum.1 hsum.2.1
  have hPν := erp_prod_from_pairs (fun j l ↦ by dsimp only [erpNuF]; ring) hν.1 hν.2 hkr.2.1
    hkLU.2.2.1 hkLU.2.2.2.1 hsum.2.2.1 hsum.2.2.2.1
  have hPη := erp_prod_from_pairs (fun j l ↦ by dsimp only [erpEtaF]; ring_nf) hη.1 hη.2 hkr.2.2
    hkLU.2.2.2.2.1 hkLU.2.2.2.2.2 hsum.2.2.2.2.1 hsum.2.2.2.2.2
  obtain ⟨hfμ, hfη, hfν⟩ := erpAggregate_formula i
  dsimp only at hfμ hfη hfν
  have hPμ_eq : (∏ x ∈ offDiagPairs 4,
      (4 / ((2 / (erpMatrix i x.1).μ - 1) * (2 / (erpMatrix i x.2).μ - 1) + 1 - 2) + 1) ^
        normPairWeight erpWeights x.1 x.2) =
      ∏ x ∈ offDiagPairs 4, (erpMuF i x.1 x.2) ^ normPairWeight erpWeights x.1 x.2 :=
    Finset.prod_congr rfl fun x _ ↦ by dsimp only [erpMuF]; ring_nf
  have hPν_eq : (∏ x ∈ offDiagPairs 4,
      (4 / ((2 / (1 - (erpMatrix i x.1).ν) - 1) * (2 / (1 - (erpMatrix i x.2).ν) - 1) + 1 - 2) +
        1) ^ normPairWeight erpWeights x.1 x.2) =
      ∏ x ∈ offDiagPairs 4, (erpNuF i x.1 x.2) ^ normPairWeight erpWeights x.1 x.2 :=
    Finset.prod_congr rfl fun x _ ↦ by dsimp only [erpNuF]; ring_nf
  rw [hPμ_eq] at hfμ hfη; rw [hPν_eq] at hfν hfη; rw [hfμ, hfη, hfν]
  exact erp_coords_of_prods_aux hL hPμ hPν hPη hchk

private lemma erp_alt0_tight :
    (37489 / 100000 : ℝ) < (erpAggregate 0).μ ∧ (erpAggregate 0).μ < 9373 / 25000 ∧
    11153 / 12500 - 9373 / 25000 < (erpAggregate 0).η ∧
      (erpAggregate 0).η < 44613 / 50000 - 37489 / 100000 ∧
    (242 / 3125 : ℝ) < (erpAggregate 0).ν ∧ (erpAggregate 0).ν < 1549 / 20000 :=
  erp_row_verified
    ![52531 / 20000, 178 / 125, 1061 / 1000, 208347 / 100000, 4553 / 4000, 653 / 625]
    ![8208 / 3125, 178 / 125, 106101 / 100000, 52087 / 25000, 56913 / 50000, 653 / 625]
    ![39279 / 2500, 32637 / 5000, 34429 / 2000, 10719 / 1250, 4878 / 125, 2259 / 250]
    ![157117 / 10000, 2611 / 400, 86073 / 5000, 85753 / 10000, 4878 / 125, 2259 / 250]
    ![37313 / 12500, 10819 / 6250, 2989 / 2500, 116869 / 50000, 11613 / 10000, 117591 / 100000]
    ![59701 / 20000, 34621 / 20000, 119561 / 100000, 233739 / 100000,
      116131 / 100000, 14699 / 12500]
    ![1, 0, 0, 1, 0, 0] ![3, 2, 4, 3, 5, 3] ![1, 0, 0, 1, 0, 0] 0 0 3 3 0 0
    (30621 / 25000) (61243 / 50000) (29973 / 2500) (119897 / 10000)
    (69063 / 50000) (138129 / 100000)

private lemma erp_alt1_tight :
    (1376 / 3125 : ℝ) < (erpAggregate 1).μ ∧ (erpAggregate 1).μ < 8807 / 20000 ∧
    42481 / 50000 - 8807 / 20000 < (erpAggregate 1).η ∧
      (erpAggregate 1).η < 21241 / 25000 - 1376 / 3125 ∧
    (1079 / 10000 : ℝ) < (erpAggregate 1).ν ∧ (erpAggregate 1).ν < 10791 / 100000 :=
  erp_row_verified
    ![116649 / 100000, 25883 / 25000, 29737 / 10000, 100423 / 100000,
      116649 / 100000, 25883 / 25000]
    ![2333 / 2000, 103533 / 100000, 297371 / 100000, 12553 / 12500, 2333 / 2000, 103533 / 100000]
    ![15031 / 2500, 21557 / 2500, 579 / 50, 50429 / 10000, 15031 / 2500, 21557 / 2500]
    ![481 / 80, 86229 / 10000, 579 / 50, 5043 / 1000, 481 / 80, 86229 / 10000]
    ![68901 / 50000, 3842 / 3125, 80739 / 20000, 108003 / 100000, 65239 / 50000, 23231 / 20000]
    ![137803 / 100000, 24589 / 20000, 25231 / 6250, 27001 / 25000, 130479 / 100000, 29039 / 25000]
    ![0, 0, 1, 0, 0, 0] ![2, 3, 3, 2, 2, 3] ![0, 0, 2, 0, 0, 0] 0 0 3 3 0 0
    (134643 / 100000) (67323 / 50000) (83749 / 10000) (10469 / 1250)
    (159201 / 100000) (31841 / 20000)

private lemma erp_alt2_tight :
    (47889 / 100000 : ℝ) < (erpAggregate 2).μ ∧ (erpAggregate 2).μ < 47891 / 100000 ∧
    5091 / 6250 - 47891 / 100000 < (erpAggregate 2).η ∧
      (erpAggregate 2).η < 81459 / 100000 - 47889 / 100000 ∧
    (5979 / 100000 : ℝ) < (erpAggregate 2).ν ∧ (erpAggregate 2).ν < 5981 / 100000 :=
  erp_row_verified
    ![11249 / 10000, 106933 / 100000, 401853 / 100000, 12537 / 12500, 3363 / 3125, 417 / 400]
    ![112491 / 100000, 53467 / 50000, 200927 / 50000, 100297 / 100000, 3363 / 3125, 417 / 400]
    ![138 / 5, 157 / 10, 2403 / 100, 62 / 5, 172363 / 10000, 463 / 40]
    ![138 / 5, 157 / 10, 2403 / 100, 62 / 5, 43091 / 2500, 463 / 40]
    ![597947 / 50000, 59007 / 50000, 114331 / 25000, 619089 / 100000,
      825191 / 100000, 106323 / 100000]
    ![239179 / 20000, 23603 / 20000, 18293 / 4000, 61909 / 10000, 103149 / 12500, 26581 / 25000]
    ![0, 0, 2, 0, 0, 0] ![4, 3, 4, 3, 4, 3] ![3, 0, 2, 2, 3, 0] 0 0 3 3 1 1
    (14401 / 10000) (36003 / 25000) (157803 / 10000) (15783 / 1000)
    (15291 / 6250) (244659 / 100000)

private lemma erp_alt3_tight :
    (29003 / 100000 : ℝ) < (erpAggregate 3).μ ∧ (erpAggregate 3).μ < 1813 / 6250 ∧
    9197 / 10000 - 1813 / 6250 < (erpAggregate 3).η ∧
      (erpAggregate 3).η < 22993 / 25000 - 29003 / 100000 ∧
    (5871 / 100000 : ℝ) < (erpAggregate 3).ν ∧ (erpAggregate 3).ν < 367 / 6250 :=
  erp_row_verified
    ![406829 / 100000, 3219 / 3125, 11271 / 10000, 102387 / 100000, 110033 / 100000, 12521 / 12500]
    ![40683 / 10000, 103009 / 100000, 112711 / 100000, 25597 / 25000,
      55017 / 50000, 100169 / 100000]
    ![62 / 5, 381 / 20, 172363 / 10000, 62 / 5, 463 / 40, 172363 / 10000]
    ![62 / 5, 381 / 20, 43091 / 2500, 62 / 5, 463 / 40, 43091 / 2500]
    ![16789 / 4000, 22747 / 20000, 59819 / 50000, 55357 / 50000, 11443 / 10000, 22551 / 20000]
    ![209863 / 50000, 14217 / 12500, 119639 / 100000, 22143 / 20000, 114431 / 100000, 28189 / 25000]
    ![2, 0, 0, 0, 0, 0] ![3, 4, 4, 3, 3, 4] ![2, 0, 0, 0, 0, 0] 0 0 4 4 0 0
    (111849 / 100000) (27963 / 25000) (160901 / 10000) (32181 / 2000)
    (30461 / 25000) (60923 / 50000)

private lemma erp_alt4_tight :
    (659 / 2000 : ℝ) < (erpAggregate 4).μ ∧ (erpAggregate 4).μ < 32953 / 100000 ∧
    89921 / 100000 - 32953 / 100000 < (erpAggregate 4).η ∧
      (erpAggregate 4).η < 89923 / 100000 - 659 / 2000 ∧
    (7317 / 100000 : ℝ) < (erpAggregate 4).ν ∧ (erpAggregate 4).ν < 3659 / 50000 :=
  erp_row_verified
    ![97857 / 25000, 108571 / 100000, 124123 / 100000, 52677 / 50000,
      114857 / 100000, 50357 / 50000]
    ![391429 / 100000, 27143 / 25000, 31031 / 25000, 21071 / 20000, 57429 / 50000, 20143 / 20000]
    ![77321 / 10000, 2403 / 100, 34429 / 2000, 65007 / 10000, 28963 / 5000, 124053 / 10000]
    ![38661 / 5000, 2403 / 100, 86073 / 5000, 4063 / 625, 57927 / 10000, 62027 / 5000]
    ![236161 / 50000, 119943 / 100000, 35011 / 25000, 28961 / 25000, 32119 / 25000, 111073 / 100000]
    ![472323 / 100000, 14993 / 12500, 28009 / 20000, 23169 / 20000, 128477 / 100000, 55537 / 50000]
    ![1, 0, 0, 0, 0, 0] ![2, 4, 4, 2, 2, 3] ![2, 0, 0, 0, 0, 0] 0 0 3 3 0 0
    (116193 / 100000) (23239 / 20000) (63693 / 5000) (7962 / 625)
    (25917 / 20000) (32397 / 25000)

/-! ### Verified Table 2, Table 3, Step 3 Ranking, and Non-Degeneracy Witness -/

/-- Rigorous four-decimal verification of every entry of Table 2, with the
corrected neutral membership degree of $r_2$ lying in $(0.4092, 0.4094)$. -/
theorem erpTable2_intervals :
    ((3748 / 10000 : ℝ) < (erpAggregate 0).μ ∧ (erpAggregate 0).μ < 3750 / 10000 ∧
      5172 / 10000 < (erpAggregate 0).η ∧ (erpAggregate 0).η < 5174 / 10000 ∧
      773 / 10000 < (erpAggregate 0).ν ∧ (erpAggregate 0).ν < 775 / 10000) ∧
    ((4402 / 10000 : ℝ) < (erpAggregate 1).μ ∧ (erpAggregate 1).μ < 4404 / 10000 ∧
      4092 / 10000 < (erpAggregate 1).η ∧ (erpAggregate 1).η < 4094 / 10000 ∧
      1078 / 10000 < (erpAggregate 1).ν ∧ (erpAggregate 1).ν < 1080 / 10000) ∧
    ((4788 / 10000 : ℝ) < (erpAggregate 2).μ ∧ (erpAggregate 2).μ < 4790 / 10000 ∧
      3356 / 10000 < (erpAggregate 2).η ∧ (erpAggregate 2).η < 3358 / 10000 ∧
      597 / 10000 < (erpAggregate 2).ν ∧ (erpAggregate 2).ν < 599 / 10000) ∧
    ((2900 / 10000 : ℝ) < (erpAggregate 3).μ ∧ (erpAggregate 3).μ < 2902 / 10000 ∧
      6296 / 10000 < (erpAggregate 3).η ∧ (erpAggregate 3).η < 6298 / 10000 ∧
      586 / 10000 < (erpAggregate 3).ν ∧ (erpAggregate 3).ν < 588 / 10000) ∧
    ((3294 / 10000 : ℝ) < (erpAggregate 4).μ ∧ (erpAggregate 4).μ < 3296 / 10000 ∧
      5696 / 10000 < (erpAggregate 4).η ∧ (erpAggregate 4).η < 5698 / 10000 ∧
      731 / 10000 < (erpAggregate 4).ν ∧ (erpAggregate 4).ν < 733 / 10000) := by
  obtain ⟨h01, h02, h03, h04, h05, h06⟩ := erp_alt0_tight
  obtain ⟨h11, h12, h13, h14, h15, h16⟩ := erp_alt1_tight
  obtain ⟨h21, h22, h23, h24, h25, h26⟩ := erp_alt2_tight
  obtain ⟨h31, h32, h33, h34, h35, h36⟩ := erp_alt3_tight
  obtain ⟨h41, h42, h43, h44, h45, h46⟩ := erp_alt4_tight
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Refutation of the printed value $0.4039$ for the neutral membership degree of $r_2$ in
Table 2: the exact value satisfies $0.4092 < \eta_{r_2} < 0.4094$, differing
from $0.4039$ by more than $0.005$. -/
theorem erpTable2_r2_eta_refutes_printed :
    (4092 / 10000 : ℝ) < (erpAggregate 1).η ∧ (erpAggregate 1).η < 4094 / 10000 ∧
    (5 / 1000 : ℝ) < |(erpAggregate 1).η - 4039 / 10000| := by
  have h := erpTable2_intervals.2.1
  exact ⟨h.2.2.1, h.2.2.2.1, by rw [abs_of_pos (by linarith [h.2.2.1])]; linarith [h.2.2.1]⟩

/-- Rigorous four-decimal verification of all five score values in Table 3. -/
theorem erpTable3_scores :
    ((2974 / 10000 : ℝ) < (erpAggregate 0).score ∧ (erpAggregate 0).score < 2976 / 10000) ∧
    ((3323 / 10000 : ℝ) < (erpAggregate 1).score ∧ (erpAggregate 1).score < 3325 / 10000) ∧
    ((4190 / 10000 : ℝ) < (erpAggregate 2).score ∧ (erpAggregate 2).score < 4192 / 10000) ∧
    ((2312 / 10000 : ℝ) < (erpAggregate 3).score ∧ (erpAggregate 3).score < 2314 / 10000) ∧
    ((2562 / 10000 : ℝ) < (erpAggregate 4).score ∧ (erpAggregate 4).score < 2564 / 10000) := by
  have h0 := erp_alt0_tight; have h1 := erp_alt1_tight; have h2 := erp_alt2_tight
  have h3 := erp_alt3_tight; have h4 := erp_alt4_tight
  simp only [PFN.score_apply]
  exact ⟨⟨by linarith [h0.1, h0.2.2.2.2.2], by linarith [h0.2.1, h0.2.2.2.2.1]⟩,
    ⟨by linarith [h1.1, h1.2.2.2.2.2], by linarith [h1.2.1, h1.2.2.2.2.1]⟩,
    ⟨by linarith [h2.1, h2.2.2.2.2.2], by linarith [h2.2.1, h2.2.2.2.2.1]⟩,
    ⟨by linarith [h3.1, h3.2.2.2.2.2], by linarith [h3.2.1, h3.2.2.2.2.1]⟩,
    ⟨by linarith [h4.1, h4.2.2.2.2.2], by linarith [h4.2.1, h4.2.2.2.2.1]⟩⟩

/-- Exact Step 3 score chain and strict Wu ranking
$A_3 \succ_{\mathrm{W}} A_2 \succ_{\mathrm{W}} A_1 \succ_{\mathrm{W}} A_5
\succ_{\mathrm{W}} A_4$. -/
theorem erpRanking_exact :
    (erpAggregate 3).score < (erpAggregate 4).score ∧
    (erpAggregate 4).score < (erpAggregate 0).score ∧
    (erpAggregate 0).score < (erpAggregate 1).score ∧
    (erpAggregate 1).score < (erpAggregate 2).score ∧
    (erpAggregate 3).wuLT (erpAggregate 4) ∧
    (erpAggregate 4).wuLT (erpAggregate 0) ∧
    (erpAggregate 0).wuLT (erpAggregate 1) ∧
    (erpAggregate 1).wuLT (erpAggregate 2) := by
  obtain ⟨⟨hs0l, hs0u⟩, ⟨hs1l, hs1u⟩, ⟨hs2l, _⟩, ⟨_, hs3u⟩, ⟨hs4l, hs4u⟩⟩ := erpTable3_scores
  have h34 : (erpAggregate 3).score < (erpAggregate 4).score := by linarith
  have h40 : (erpAggregate 4).score < (erpAggregate 0).score := by linarith
  have h01 : (erpAggregate 0).score < (erpAggregate 1).score := by linarith
  have h12 : (erpAggregate 1).score < (erpAggregate 2).score := by linarith
  exact ⟨h34, h40, h01, h12, PFN.wuLT_of_score_lt h34, PFN.wuLT_of_score_lt h40,
    PFN.wuLT_of_score_lt h01, PFN.wuLT_of_score_lt h12⟩

/-- Alternative $A_3$ (index `2 : Fin 5`) is the unique strictly optimal ERP system in Step 3. -/
theorem erpBestAlternative :
    (∀ j : Fin 5, mcdmPrefers (TNorm.hamacherParam 2 two_pos) (isStrict_hamacherParam two_pos)
      1 1 erpWeights (fun _ ↦ .benefit) erpMatrix 2 j) ∧
    (∀ j : Fin 5, j ≠ 2 → (erpAggregate j).wuLT (erpAggregate 2)) := by
  obtain ⟨_, _, _, _, h34, h40, h01, h12⟩ := erpRanking_exact
  have hlt : ∀ j : Fin 5, j ≠ 2 → (erpAggregate j).wuLT (erpAggregate 2) := fun j hj ↦ by
    fin_cases j
    · exact PFN.wuLT_trans h01 h12
    · exact h12
    · exact absurd rfl hj
    · exact PFN.wuLT_trans (PFN.wuLT_trans h34 h40) (PFN.wuLT_trans h01 h12)
    · exact PFN.wuLT_trans h40 (PFN.wuLT_trans h01 h12)
  refine ⟨fun j ↦ ?_, hlt⟩
  rw [mcdmPrefers_iff]; change (erpAggregate j).wuLE (erpAggregate 2)
  by_cases hj : j = 2
  · subst hj; exact PFN.wuLE_refl _
  · exact PFN.wuLE_iff.mpr (Or.inl (hlt j hj))

/-- Non-degeneracy sanity witness verifying that the concrete ERP data jointly satisfy the
hypotheses and boundedness conclusions of `pfinwbm_hamacherParam_formula`, `mcdmAggregate_bounded`,
and `pfinwbm_mono_of_nu_pos` on a genuinely interior $5 \times 4$ decision matrix. -/
theorem erpAggregate_nondegenerate (i : Fin 5) :
    (∀ j : Fin 4, 0 < erpWeights j) ∧
    (∑ j : Fin 4, erpWeights j = 1) ∧
    (∀ j : Fin 4, 0 < (erpMatrix i j).μ ∧ 0 < (erpMatrix i j).ν) ∧
    (pfnLowerBound (by decide : 0 < 4) (erpMatrix i)).wuLE (erpAggregate i) ∧
    (erpAggregate i).wuLE (pfnUpperBound (by decide : 0 < 4) (erpMatrix i)) := by
  have hb := mcdmAggregate_bounded (TNorm.hamacherParam 2 two_pos) (isStrict_hamacherParam two_pos)
    (by decide : 2 ≤ 4) zero_lt_one zero_lt_one erpWeights_pos erpWeights_sum_eq_one
    (fun _ ↦ .benefit) erpMatrix i
  rw [normalizeDecisionMatrix_benefit (fun _ ↦ rfl)] at hb
  exact ⟨erpWeights_pos, erpWeights_sum_eq_one, erpMatrix_interior i, hb.1, hb.2⟩

end Papers.arxiv_2301_01192

end
