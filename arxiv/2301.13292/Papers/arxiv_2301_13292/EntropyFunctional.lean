module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.IntervalLogConcavity
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Papers.arxiv_2301_13292.RiemannAnsatz

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Entropy Functional, Coercivity, and Strict Convexity for the Riemann Problem

Formalizes Section 3 of E. Yu. Panov, *On the structure of entropy solutions to the Riemann problem
for a degenerate nonlinear parabolic equation* (arXiv:2301.13292): cone geometry, smoothness,
first-order calculus, coercivity, strict convexity, and unique minimization of `E`, under
standard Lean axioms.

## Main declarations

- `riemannCone`, `riemannOpenCone`, `riemannDiffOpenSet`: cones `Ω`, `Int Ω`, and ambient open
  convex domain enforcing diffusive gaps `ξ_i < ξ_{i+1}` (`0 < a_{i+1}`).
- `riemannEntropyTerm`, `riemannEntropy`, `riemannEntropy_eq_extGaussCDF`,
  `contDiffOn_riemannEntropy`, `hasFDerivAt_riemannEntropy`, `riemannEntropyPartialDeriv`:
  entropy `E(ξ)`, nonnegativity, `C^∞` regularity, and first-order calculus.
- `lem2_strictConvexOn_gaussInterval`, `cor1_strictConvexOn_neg_log_gaussCDF`,
  `cor1_strictConvexOn_neg_log_one_sub_gaussCDF`: Lemma 2 and Corollary 1.
- `lipschitzWith_one_cdf_gaussianReal`, `riemannEntropy_sublevel_fst_ge_min`,
  `riemannEntropy_sublevel_last_le_max`, `isCompact_riemannEntropy_sublevel`: Proposition 1
  coercivity and compactness across all cases (`d = 0` and `∀ k, a_k = 0`).
- `fderiv_fderiv_riemannEntropy_pos`, `strictConvexOn_riemannEntropy`,
  `existsUnique_isMinOn_riemannEntropy`, `riemannEntropyMinimizer`: Proposition 2,
  unique minimizer `ξ₀ ∈ Ω`, and critical-point equivalence on `Int Ω`.

## Source correspondence

`NonltDiff.tex` (Section 3, lines 212–362):
- Cones `Ω`, `Int Ω`: `riemannCone`, `riemannOpenCone`, `riemannOpenCone_eq_interior_riemannCone`.
- Entropy `\label{E}`: `riemannEntropy`, `riemannEntropy_eq_extGaussCDF`,
  `contDiffOn_riemannEntropy`.
- Proposition 1 (`\label{pro1}`, `\label{3a}`–`\label{ub}`): `isCompact_riemannEntropy_sublevel`.
- Lemma 2, Corollary 1: `lem2_strictConvexOn_gaussInterval`,
  `cor1_strictConvexOn_neg_log_gaussCDF`, `cor1_strictConvexOn_neg_log_one_sub_gaussCDF`.
- Proposition 2: `fderiv_fderiv_riemannEntropy_pos`,
  `strictConvexOn_riemannEntropy`, `existsUnique_isMinOn_riemannEntropy`, `riemannEntropyMinimizer`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff NNReal

/-! ### 1. Admissible cones and ambient regularity domain -/

section Cones

/-- Admissible breakpoint cone `Ω ⊂ ℝ^d` (`Monotone ξ` with `ξ_i < ξ_{i+1}` when `0 < a_{i+1}`). -/
def riemannCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Set (Fin (riemannDim hn aVal) → ℝ) := {ξ | IsAdmissibleRiemannVec hn aVal ξ}

/-- Defining formula for `riemannCone`. -/
theorem riemannCone_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannCone hn aVal = {ξ | IsAdmissibleRiemannVec hn aVal ξ} := by rw [riemannCone]

/-- Membership characterization for `riemannCone`. -/
@[simp] theorem mem_riemannCone_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    ξ ∈ riemannCone hn aVal ↔ IsAdmissibleRiemannVec hn aVal ξ := by
  rw [riemannCone_def, Set.mem_ofPred_eq]

/-- Strictly increasing open cone `Int Ω = {ξ ∈ ℝ^d | StrictMono ξ}`. -/
def riemannOpenCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Set (Fin (riemannDim hn aVal) → ℝ) := {ξ | StrictMono ξ}

/-- Defining formula for `riemannOpenCone`. -/
theorem riemannOpenCone_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannOpenCone hn aVal = {ξ | StrictMono ξ} := by rw [riemannOpenCone]

/-- Membership characterization for `riemannOpenCone`. -/
@[simp] theorem mem_riemannOpenCone_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    ξ ∈ riemannOpenCone hn aVal ↔ StrictMono ξ := by rw [riemannOpenCone_def, Set.mem_ofPred_eq]

/-- Ambient open domain enforcing only the strict diffusive gaps `ξ_i < ξ_{i+1}` for
`0 < a_{i+1}` (without requiring `Monotone ξ` on degenerate interfaces). -/
def riemannDiffOpenSet {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Set (Fin (riemannDim hn aVal) → ℝ) :=
  {ξ | ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
    0 < aVal ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ →
      ξ ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ ⟨i + 1, hi⟩}

/-- Defining formula for `riemannDiffOpenSet`. -/
theorem riemannDiffOpenSet_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannDiffOpenSet hn aVal =
      {ξ | ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
        0 < aVal ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ →
          ξ ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ ⟨i + 1, hi⟩} := by rw [riemannDiffOpenSet]

/-- Membership characterization for `riemannDiffOpenSet`. -/
@[simp] theorem mem_riemannDiffOpenSet_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    ξ ∈ riemannDiffOpenSet hn aVal ↔
      ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
        0 < aVal ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ →
          ξ ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ ⟨i + 1, hi⟩ := by
  rw [riemannDiffOpenSet_def, Set.mem_ofPred_eq]

/-- `riemannDiffOpenSet` is open in `Fin d → ℝ`. -/
theorem isOpen_riemannDiffOpenSet {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    IsOpen (riemannDiffOpenSet hn aVal) := by
  rw [show riemannDiffOpenSet hn aVal =
      ⋂ p : {i : Fin (riemannDim hn aVal) // i.val + 1 < riemannDim hn aVal},
        ⋂ _ : 0 < aVal ⟨p.1.val + 1, Nat.lt_of_lt_of_le p.2 (riemannDim_le hn aVal)⟩,
          {ξ | ξ p.1 < ξ ⟨p.1.val + 1, p.2⟩} from by
      ext ξ; simp only [mem_riemannDiffOpenSet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
      exact ⟨fun h i hi ha ↦ h i.val hi ha, fun h i hi ha ↦ h ⟨i, Nat.lt_of_succ_lt hi⟩ hi ha⟩]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_apply p.1) (continuous_apply _)

/-- `riemannOpenCone` is open in `Fin d → ℝ`. -/
theorem isOpen_riemannOpenCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    IsOpen (riemannOpenCone hn aVal) := by
  rw [show riemannOpenCone hn aVal =
      ⋂ p : {p : Fin (riemannDim hn aVal) × Fin (riemannDim hn aVal) // p.1 < p.2},
        {ξ | ξ p.1.1 < ξ p.1.2} from by ext ξ; simp [StrictMono]]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- `riemannDiffOpenSet` is convex. -/
theorem convex_riemannDiffOpenSet {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Convex ℝ (riemannDiffOpenSet hn aVal) := by
  intro ξ hξ η hη a b ha hb hab i hi hpos; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hη i hi hpos
  · linarith [mul_lt_mul_of_pos_left (hξ i hi hpos) ha_pos,
      mul_le_mul_of_nonneg_left (hη i hi hpos).le hb]

/-- `riemannCone` is convex. -/
theorem convex_riemannCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Convex ℝ (riemannCone hn aVal) := by
  intro ξ hξ η hη a b ha hb hab; rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff] at hξ hη ⊢
  exact ⟨(hξ.1.const_smul ha).add (hη.1.const_smul hb),
    convex_riemannDiffOpenSet hn aVal hξ.2 hη.2 ha hb hab⟩

/-- `riemannOpenCone` is convex. -/
theorem convex_riemannOpenCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    Convex ℝ (riemannOpenCone hn aVal) := by
  intro ξ hξ η hη a b ha hb hab i j hij; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hη hij
  · linarith [mul_lt_mul_of_pos_left (hξ hij) ha_pos,
      mul_le_mul_of_nonneg_left (hη.monotone hij.le) hb]

/-- Every admissible vector belongs to `riemannDiffOpenSet`. -/
theorem riemannCone_subset_riemannDiffOpenSet {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannCone hn aVal ⊆ riemannDiffOpenSet hn aVal :=
  fun _ hξ ↦ ((isAdmissibleRiemannVec_iff hn aVal _).mp hξ).2

/-- Every strictly increasing vector belongs to `riemannCone`. -/
theorem riemannOpenCone_subset_riemannCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannOpenCone hn aVal ⊆ riemannCone hn aVal := fun _ hξ ↦
  (isAdmissibleRiemannVec_iff hn aVal _).mpr ⟨hξ.monotone,
    fun i _ _ ↦ hξ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩

/-- Every strictly increasing vector belongs to `riemannDiffOpenSet`. -/
theorem riemannOpenCone_subset_riemannDiffOpenSet {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannOpenCone hn aVal ⊆ riemannDiffOpenSet hn aVal :=
  (riemannOpenCone_subset_riemannCone hn aVal).trans (riemannCone_subset_riemannDiffOpenSet hn aVal)

/-- `riemannOpenCone` equals the topological interior of `riemannCone`. -/
theorem riemannOpenCone_eq_interior_riemannCone {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannOpenCone hn aVal = interior (riemannCone hn aVal) := by
  refine Subset.antisymm (interior_maximal (riemannOpenCone_subset_riemannCone hn aVal)
      (isOpen_riemannOpenCone hn aVal)) fun ξ hξ_int i j hij ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ hξ_int
  have hdist : dist (Function.update ξ i (ξ i + ε / 2)) ξ < ε := by
    rw [dist_pi_lt_iff hε]; intro k; by_cases hki : k = i
    · subst hki; simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε
    · simp [hki, hε]
  linarith [show ξ i + ε / 2 ≤ ξ j by simpa [Function.update_of_ne hij.ne'] using
    (hball hdist |> interior_subset).monotone hij.le]

/-- `riemannOpenCone` is always nonempty (witnessed by `i ↦ (i.val : ℝ)`). -/
theorem riemannOpenCone_nonempty {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    (riemannOpenCone hn aVal).Nonempty := ⟨fun i ↦ (i.val : ℝ), fun _ _ hij ↦ Nat.cast_lt.mpr hij⟩

/-- `riemannCone` is always nonempty. -/
theorem riemannCone_nonempty {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    (riemannCone hn aVal).Nonempty :=
  (riemannOpenCone_nonempty hn aVal).mono (riemannOpenCone_subset_riemannCone hn aVal)

end Cones

/-! ### 2. Index bounds and the entropy functional `E(ξ)` -/

section EntropyDefinition

/-- Every `k : Fin n` satisfies `k.val ≤ riemannDim hn aVal`. -/
theorem fin_le_riemannDim {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) (k : Fin n) :
    k.val ≤ riemannDim hn aVal := by
  by_cases ha : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · rw [riemannDim_of_pos hn ha]; exact Nat.le_pred_of_lt k.isLt
  · rw [riemannDim_of_nonpos hn (not_lt.mp ha)]; exact k.isLt.le

/-- Every nonzero `k : Fin n` satisfies `k.val - 1 < riemannDim hn aVal`. -/
theorem fin_pred_lt_riemannDim {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) {k : Fin n}
    (hk0 : k.val ≠ 0) : k.val - 1 < riemannDim hn aVal :=
  (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one).trans_le (fin_le_riemannDim hn aVal k)

/-- If `aVal k ≤ 0`, then `k.val < riemannDim hn aVal` unconditionally. -/
theorem fin_lt_riemannDim_of_nonpos {n : ℕ} (hn : 0 < n) {aVal : Fin n → ℝ} {k : Fin n}
    (ha : aVal k ≤ 0) : k.val < riemannDim hn aVal := by
  by_cases hlast : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · rw [riemannDim_of_pos hn hlast]; exact lt_of_le_of_ne (Nat.le_pred_of_lt k.isLt) fun heq ↦
      not_lt_of_ge ha ((Fin.ext heq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ▸ hlast)
  · rw [riemannDim_of_nonpos hn (not_lt.mp hlast)]; exact k.isLt

private lemma ereal_sub_div_bot {v a : ℝ} (ha : 0 < a) : ((⊥ : EReal) - v) / a = ⊥ := by
  rw [EReal.bot_sub, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]
private lemma ereal_sub_div_top {v a : ℝ} (ha : 0 < a) : ((⊤ : EReal) - v) / a = ⊤ := by
  rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]
private lemma ereal_sub_div_coe (x v a : ℝ) :
    ((x : EReal) - v) / a = (((x - v) / a : ℝ) : EReal) := by rw [← EReal.coe_sub, ← EReal.coe_div]

private lemma riemannDiffOpenSet_gap {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal)
    {k : Fin n} (hk0 : k.val ≠ 0) (hkd : k.val < riemannDim hn aVal) (ha : 0 < aVal k) :
    ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ < ξ ⟨k.val, hkd⟩ := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  simpa [Fin.ext_iff, hi] using hξ i (by omega) (by convert ha using 2; exact Fin.ext hi.symm)

private lemma riemannBreak_eq_pred {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : Fin n} (hk0 : k.val ≠ 0) :
    riemannBreak hn aVal ξ k.val = (ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ : EReal) :=
  (congrArg (riemannBreak hn aVal ξ) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm).trans
    (riemannBreak_succ hn aVal ξ (fin_pred_lt_riemannDim hn aVal hk0))

private lemma extGaussCDF_riemannBreak_zero {n : ℕ} (hn : 0 < n) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : Fin n} (hk0 : k.val = 0)
    (hd : 0 < riemannDim hn aVal) (ha : 0 < aVal k) :
    extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k) =
      cdf (gaussianReal 0 1) ((ξ ⟨0, hd⟩ - vVal k) / aVal k) := by
  rw [hk0, riemannBreak_zero, zero_add, riemannBreak_succ hn aVal ξ hd, ereal_sub_div_bot ha,
    ereal_sub_div_coe, extGaussCDF_bot, extGaussCDF_coe, sub_zero]

private lemma extGaussCDF_riemannBreak_interior {n : ℕ} (hn : 0 < n) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : Fin n} (hk0 : k.val ≠ 0)
    (hkd : k.val < riemannDim hn aVal) :
    extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k) =
      cdf (gaussianReal 0 1) ((ξ ⟨k.val, hkd⟩ - vVal k) / aVal k) - cdf (gaussianReal 0 1)
        ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k) := by
  rw [riemannBreak_eq_pred hn aVal ξ hk0, riemannBreak_succ hn aVal ξ hkd, ereal_sub_div_coe,
    ereal_sub_div_coe, extGaussCDF_coe, extGaussCDF_coe]

private lemma extGaussCDF_riemannBreak_last {n : ℕ} (hn : 0 < n) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : Fin n} (hk0 : k.val ≠ 0)
    (hkd : ¬ k.val < riemannDim hn aVal) (ha : 0 < aVal k) :
    extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k) = 1 - cdf (gaussianReal 0 1)
        ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k) := by
  rw [riemannBreak_eq_pred hn aVal ξ hk0, show riemannBreak hn aVal ξ (k.val + 1) = ⊤ from by
      rw [le_antisymm (fin_le_riemannDim hn aVal k) (le_of_not_gt hkd), riemannBreak_succ_dim],
    ereal_sub_div_coe, ereal_sub_div_top ha, extGaussCDF_coe, extGaussCDF_top]

/-- Individual `k`-th summand of the entropy functional `E(ξ)`, expressed directly
in terms of smooth standard Gaussian CDF and quadratic pieces on `Fin d → ℝ`. -/
def riemannEntropyTerm {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    (k : Fin n) (ξ : Fin (riemannDim hn aVal) → ℝ) : ℝ :=
  if 0 < aVal k then
    let w : ℝ := aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)
    if hk0 : k.val = 0 then
      if hd : 0 < riemannDim hn aVal then
        w * (-Real.log (cdf (gaussianReal 0 1) ((ξ ⟨0, hd⟩ - vVal k) / aVal k))) else 0
    else if hkd : k.val < riemannDim hn aVal then
      w * (-Real.log (cdf (gaussianReal 0 1) ((ξ ⟨k.val, hkd⟩ - vVal k) / aVal k) -
        cdf (gaussianReal 0 1) ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) /
          aVal k)))
    else w * (-Real.log (1 - cdf (gaussianReal 0 1)
      ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k)))
  else if hkd : k.val < riemannDim hn aVal then
    (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) * (ξ ⟨k.val, hkd⟩ - vVal k) ^ 2 else 0

/-- Defining formula for `riemannEntropyTerm`. -/
theorem riemannEntropyTerm_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (k : Fin n) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      if 0 < aVal k then
        let w : ℝ := aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)
        if hk0 : k.val = 0 then
          if hd : 0 < riemannDim hn aVal then
            w * (-Real.log (cdf (gaussianReal 0 1) ((ξ ⟨0, hd⟩ - vVal k) / aVal k))) else 0
        else if hkd : k.val < riemannDim hn aVal then
          w * (-Real.log (cdf (gaussianReal 0 1) ((ξ ⟨k.val, hkd⟩ - vVal k) / aVal k) -
            cdf (gaussianReal 0 1) ((ξ ⟨k.val - 1,
              fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k)))
        else w * (-Real.log (1 - cdf (gaussianReal 0 1)
          ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k)))
      else if hkd : k.val < riemannDim hn aVal then
        (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) * (ξ ⟨k.val, hkd⟩ - vVal k) ^ 2 else 0 :=
  by rw [riemannEntropyTerm]

/-- Evaluation of `riemannEntropyTerm` when `d = 0` (`n = 1` and `0 < a_0`). -/
@[simp] theorem riemannEntropyTerm_of_dim_zero {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (hd : riemannDim hn aVal = 0) (k : Fin n)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : riemannEntropyTerm hn uNode vVal aVal k ξ = 0 := by
  have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero (hd ▸ fin_le_riemannDim hn aVal k)
  rw [riemannEntropyTerm_def]; split_ifs <;> first | rfl | omega

/-- Evaluation of `riemannEntropyTerm` at `k = 0` when `0 < d` and `0 < a_0`. -/
@[simp] theorem riemannEntropyTerm_of_pos_zero {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val = 0) (hd : 0 < riemannDim hn aVal)
    (ha : 0 < aVal k) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      -(aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
        Real.log (cdf (gaussianReal 0 1) ((ξ ⟨0, hd⟩ - vVal k) / aVal k))) := by
  rw [riemannEntropyTerm_def]; simp [ha, hk0, hd, mul_neg]

/-- Evaluation of `riemannEntropyTerm` at an interior diffusive index `0 < k < d`. -/
@[simp] theorem riemannEntropyTerm_of_pos_interior {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val ≠ 0) (hkd : k.val < riemannDim hn aVal)
    (ha : 0 < aVal k) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      -(aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
        Real.log (cdf (gaussianReal 0 1) ((ξ ⟨k.val, hkd⟩ - vVal k) / aVal k) -
          cdf (gaussianReal 0 1) ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) /
            aVal k))) := by
  rw [riemannEntropyTerm_def]; simp [ha, hk0, hkd, mul_neg]

/-- Evaluation of `riemannEntropyTerm` at the terminal diffusive index `0 < k = d`. -/
@[simp] theorem riemannEntropyTerm_of_pos_last {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val ≠ 0) (hkd : ¬ k.val < riemannDim hn aVal)
    (ha : 0 < aVal k) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      -(aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
        Real.log (1 - cdf (gaussianReal 0 1)
          ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k))) := by
  rw [riemannEntropyTerm_def]; simp [ha, hk0, hkd, mul_neg]

/-- Evaluation of `riemannEntropyTerm` when `aVal k ≤ 0`. -/
@[simp] theorem riemannEntropyTerm_of_nonpos {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (ha : aVal k ≤ 0) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) *
        (ξ ⟨k.val, fin_lt_riemannDim_of_nonpos hn ha⟩ - vVal k) ^ 2 := by
  rw [riemannEntropyTerm_def]; simp [not_lt.mpr ha, fin_lt_riemannDim_of_nonpos hn ha]

/-- Equivalence between `riemannEntropyTerm` and Panov's `extGaussCDF`/`riemannBreak` formula
for all `k : Fin n` and all `ξ : Fin d → ℝ`. -/
theorem riemannEntropyTerm_eq_extGaussCDF {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (k : Fin n) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropyTerm hn uNode vVal aVal k ξ =
      if 0 < aVal k then
        -aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
          Real.log (extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
            extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k))
      else (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) *
        ((riemannBreak hn aVal ξ (k.val + 1)).toReal - vVal k) ^ 2 := by
  by_cases ha : 0 < aVal k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]; by_cases hk0 : k.val = 0
    · by_cases hd : 0 < riemannDim hn aVal
      · rw [riemannEntropyTerm_of_pos_zero hn uNode vVal aVal hk0 hd ha ξ,
          extGaussCDF_riemannBreak_zero hn vVal aVal ξ hk0 hd ha]; ring
      · have hd0 : riemannDim hn aVal = 0 := Nat.eq_zero_of_not_pos hd
        rw [riemannEntropyTerm_of_dim_zero hn uNode vVal aVal hd0 k ξ,
          show riemannBreak hn aVal ξ k.val = ⊥ from hk0 ▸ riemannBreak_zero hn aVal ξ,
          show riemannBreak hn aVal ξ (k.val + 1) = ⊤ from by
            rw [hk0, ← hd0, riemannBreak_succ_dim], ereal_sub_div_bot ha, ereal_sub_div_top ha,
          extGaussCDF_bot, extGaussCDF_top, sub_zero, Real.log_one, mul_zero]
    · by_cases hkd : k.val < riemannDim hn aVal
      · rw [riemannEntropyTerm_of_pos_interior hn uNode vVal aVal hk0 hkd ha ξ,
          extGaussCDF_riemannBreak_interior hn vVal aVal ξ hk0 hkd]; ring
      · rw [riemannEntropyTerm_of_pos_last hn uNode vVal aVal hk0 hkd ha ξ,
          extGaussCDF_riemannBreak_last hn vVal aVal ξ hk0 hkd ha]; ring
  · have ha' : aVal k ≤ 0 := not_lt.mp ha
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, riemannEntropyTerm_of_nonpos hn uNode vVal aVal
      ha' ξ, riemannBreak_succ hn aVal ξ (fin_lt_riemannDim_of_nonpos hn ha'), EReal.toReal_coe]

/-- Entropy functional `E(ξ)` defined on `Fin (riemannDim hn aVal) → ℝ`. -/
def riemannEntropy {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : ℝ :=
  ∑ k : Fin n, riemannEntropyTerm hn uNode vVal aVal k ξ

/-- Defining sum formula for `riemannEntropy`. -/
theorem riemannEntropy_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropy hn uNode vVal aVal ξ =
      ∑ k : Fin n, riemannEntropyTerm hn uNode vVal aVal k ξ := by rw [riemannEntropy]

/-- Exact equivalence between `riemannEntropy` and Panov's `extGaussCDF`/`riemannBreak`
expression. -/
theorem riemannEntropy_eq_extGaussCDF {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropy hn uNode vVal aVal ξ =
      ∑ k : Fin n,
        if 0 < aVal k then
          -aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) *
            Real.log (extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
              extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k))
        else (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) *
          ((riemannBreak hn aVal ξ (k.val + 1)).toReal - vVal k) ^ 2 :=
  (riemannEntropy_def hn uNode vVal aVal ξ).trans
    (Finset.sum_congr rfl fun k _ ↦ riemannEntropyTerm_eq_extGaussCDF hn uNode vVal aVal k ξ)

private lemma cdf_interval_mem_Ioo_of_mem_diffOpenSet {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal)
    {k : Fin n} (ha : 0 < aVal k) (v : ℝ) (hd : 0 < riemannDim hn aVal) :
    extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - v) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - v) / aVal k) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hbr_lt : riemannBreak hn aVal ξ k.val < riemannBreak hn aVal ξ (k.val + 1) := by
    by_cases hk0 : k.val = 0
    · rw [hk0, riemannBreak_zero]; exact bot_lt_riemannBreak hn aVal ξ le_rfl
    · by_cases hkd : k.val < riemannDim hn aVal
      · rw [riemannBreak_eq_pred hn aVal ξ hk0, riemannBreak_succ hn aVal ξ hkd,
          EReal.coe_lt_coe_iff]; exact riemannDiffOpenSet_gap hξ hk0 hkd ha
      · rw [le_antisymm (fin_le_riemannDim hn aVal k) (le_of_not_gt hkd), riemannBreak_succ_dim]
        exact riemannBreak_lt_top hn aVal ξ le_rfl
  refine ⟨cdf_sub_div_pos_of_lt ha hbr_lt, ?_⟩
  by_cases hk0 : k.val = 0
  · rw [extGaussCDF_riemannBreak_zero hn (fun _ ↦ v) aVal ξ hk0 hd ha]
    exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
  · have hpos_l : 0 < extGaussCDF ((riemannBreak hn aVal ξ k.val - v) / aVal k) := by
      rw [riemannBreak_eq_pred hn aVal ξ hk0, ereal_sub_div_coe, extGaussCDF_coe]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    linarith [extGaussCDF_le_one ((riemannBreak hn aVal ξ (k.val + 1) - v) / aVal k)]

/-- Strict positivity of a diffusive summand when `0 < riemannDim` and `0 < aVal k`. -/
theorem riemannEntropyTerm_pos_of_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) {k : Fin n} (ha : 0 < aVal k) :
    0 < riemannEntropyTerm hn uNode vVal aVal k ξ := by
  rw [riemannEntropyTerm_eq_extGaussCDF, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  have hdu := sub_pos.mpr (hu_mono k.castSucc_lt_succ)
  have hmem := cdf_interval_mem_Ioo_of_mem_diffOpenSet hξ ha (vVal k) hd
  rw [show -aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) * Real.log _ =
    aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) * (-Real.log _) by ring]
  exact mul_pos (by positivity) (neg_pos.mpr (Real.log_neg hmem.1 hmem.2))

/-- Each summand of `riemannEntropy` is nonnegative on `riemannDiffOpenSet` (hence on `Ω`). -/
theorem riemannEntropyTerm_nonneg {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (k : Fin n) :
    0 ≤ riemannEntropyTerm hn uNode vVal aVal k ξ := by
  have hdu := sub_pos.mpr (hu_mono k.castSucc_lt_succ)
  by_cases ha : 0 < aVal k
  · by_cases hd : 0 < riemannDim hn aVal
    · exact (riemannEntropyTerm_pos_of_pos hu_mono vVal hd hξ ha).le
    · rw [riemannEntropyTerm_of_dim_zero _ _ _ _ (Nat.eq_zero_of_not_pos hd)]
  · rw [riemannEntropyTerm_of_nonpos hn uNode vVal aVal (not_lt.mp ha) ξ]; positivity

/-- Nonnegativity of `riemannEntropy` on `riemannDiffOpenSet`. -/
theorem riemannEntropy_nonneg_of_mem_diffOpenSet {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal) :
    0 ≤ riemannEntropy hn uNode vVal aVal ξ :=
  Finset.sum_nonneg fun k _ ↦ riemannEntropyTerm_nonneg hu_mono vVal hξ k

/-- Nonnegativity of `riemannEntropy` on `riemannCone` (`Ω`). -/
theorem riemannEntropy_nonneg {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) :
    0 ≤ riemannEntropy hn uNode vVal aVal ξ :=
  riemannEntropy_nonneg_of_mem_diffOpenSet hu_mono vVal
    (riemannCone_subset_riemannDiffOpenSet hn aVal hξ)

/-- When `0 < riemannDim` and at least one diffusive coefficient `aVal k > 0` exists,
`riemannEntropy` is strictly positive throughout `riemannDiffOpenSet`. -/
theorem riemannEntropy_pos_of_exists_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (hex : ∃ k : Fin n, 0 < aVal k)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal) :
    0 < riemannEntropy hn uNode vVal aVal ξ := by
  obtain ⟨k₀, hk₀⟩ := hex; rw [riemannEntropy_def]
  exact Finset.sum_pos' (fun k _ ↦ riemannEntropyTerm_nonneg hu_mono vVal hξ k)
    ⟨k₀, Finset.mem_univ k₀, riemannEntropyTerm_pos_of_pos hu_mono vVal hd hξ hk₀⟩

end EntropyDefinition

/-! ### 3. Smoothness, Fréchet derivative, and partial derivatives -/

section EntropyCalculus

private noncomputable def coordProj {d : ℕ} (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def riemannIntervalCLM {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    {k : Fin n} (hk0 : k.val ≠ 0) (hkd : k.val < riemannDim hn aVal) :
    (Fin (riemannDim hn aVal) → ℝ) →L[ℝ] ℝ × ℝ :=
  ((1 / aVal k) • coordProj ⟨k.val, hkd⟩).prod
    ((1 / aVal k) • coordProj ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩)

private lemma riemannIntervalCLM_add_apply {n : ℕ} (hn : 0 < n) (vVal aVal : Fin n → ℝ)
    {k : Fin n} (hk0 : k.val ≠ 0) (hkd : k.val < riemannDim hn aVal)
    (η : Fin (riemannDim hn aVal) → ℝ) :
    riemannIntervalCLM hn aVal hk0 hkd η + (-vVal k / aVal k, -vVal k / aVal k) =
      ((η ⟨k.val, hkd⟩ - vVal k) / aVal k,
        (η ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k) := by
  ext <;> simp [riemannIntervalCLM, coordProj] <;> ring

private lemma riemannTerm_eq_pos_zero {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val = 0) (hd : 0 < riemannDim hn aVal)
    (ha : 0 < aVal k) : riemannEntropyTerm hn uNode vVal aVal k = fun η ↦
      (aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)) *
        (-Real.log (cdf (gaussianReal 0 1) ((1 / aVal k) * η ⟨0, hd⟩ + (-vVal k / aVal k)))) :=
  funext fun η ↦ by rw [riemannEntropyTerm_of_pos_zero hn uNode vVal aVal hk0 hd ha η]; ring_nf

private lemma riemannTerm_eq_pos_interior {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val ≠ 0) (hkd : k.val < riemannDim hn aVal)
    (ha : 0 < aVal k) : riemannEntropyTerm hn uNode vVal aVal k = fun η ↦
      (aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)) * (-Real.log (cdf (gaussianReal 0 1)
        (riemannIntervalCLM hn aVal hk0 hkd η + (-vVal k / aVal k, -vVal k / aVal k)).1 -
        cdf (gaussianReal 0 1)
          (riemannIntervalCLM hn aVal hk0 hkd η + (-vVal k / aVal k, -vVal k / aVal k)).2)) :=
  funext fun η ↦ by rw [riemannEntropyTerm_of_pos_interior hn uNode vVal aVal hk0 hkd ha η,
    riemannIntervalCLM_add_apply]; ring

private lemma riemannTerm_eq_pos_last {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (hk0 : k.val ≠ 0) (hkd : ¬ k.val < riemannDim hn aVal)
    (ha : 0 < aVal k) : riemannEntropyTerm hn uNode vVal aVal k = fun η ↦
      (aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)) * (-Real.log (gaussianQ ((1 / aVal k) *
        η ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ + (-vVal k / aVal k)))) :=
  funext fun η ↦ by rw [riemannEntropyTerm_of_pos_last hn uNode vVal aVal hk0 hkd ha η,
    gaussianQ_eq_one_sub_cdf]; ring_nf

private lemma riemannTerm_eq_nonpos {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {k : Fin n} (ha : aVal k ≤ 0) :
    riemannEntropyTerm hn uNode vVal aVal k = fun η ↦
      ((1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc)) *
        ((1 : ℝ) * η ⟨k.val, fin_lt_riemannDim_of_nonpos hn ha⟩ + (-vVal k)) ^ 2 :=
  funext fun η ↦ by rw [riemannEntropyTerm_of_nonpos hn uNode vVal aVal ha η]; ring_nf

private lemma contDiff_mul_affine_proj {d : ℕ} {m : ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ m g)
    (c α : ℝ) (i : Fin d) (b : ℝ) : ContDiff ℝ m (fun η : Fin d → ℝ ↦ c * g (α * η i + b)) :=
  contDiff_const.mul (hg.comp ((contDiff_const.mul (coordProj i).contDiff).add contDiff_const))

private lemma hasFDerivAt_mul_affine_proj {d : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    (c α : ℝ) (i : Fin d) (b : ℝ) (ξ : Fin d → ℝ) (hg : HasDerivAt g g' (α * ξ i + b)) :
    HasFDerivAt (fun η : Fin d → ℝ ↦ c * g (α * η i + b)) ((c * g' * α) • coordProj i) ξ := by
  have hA : HasFDerivAt (fun η : Fin d → ℝ ↦ α * η i + b) (α • coordProj i) ξ := by
    simpa [coordProj] using (α • coordProj i).hasFDerivAt.add_const b
  refine ((hg.comp_hasFDerivAt ξ hA).const_mul c).congr_fderiv ?_
  ext v; simp [coordProj, smul_eq_mul]; ring

private lemma contDiff_neg_log_cdf_gaussianReal {m : ℕ∞} :
    ContDiff ℝ m (fun t : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) t)) :=
  ((TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero).log
    fun t ↦ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t).ne').neg

private lemma contDiff_neg_log_gaussianQ {m : ℕ∞} :
    ContDiff ℝ m (fun t : ℝ ↦ -Real.log (gaussianQ t)) := by
  simp_rw [gaussianQ_eq_one_sub_cdf]
  exact ((contDiff_const.sub (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero)).log
    fun t ↦ (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t)).ne').neg

private lemma contDiffOn_riemannEntropyTerm {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (k : Fin n) (m : ℕ∞) :
    ContDiffOn ℝ m (riemannEntropyTerm hn uNode vVal aVal k) (riemannDiffOpenSet hn aVal) := by
  by_cases ha : 0 < aVal k
  · by_cases hk0 : k.val = 0
    · by_cases hd : 0 < riemannDim hn aVal
      · rw [riemannTerm_eq_pos_zero hn uNode vVal aVal hk0 hd ha]
        exact (contDiff_mul_affine_proj contDiff_neg_log_cdf_gaussianReal _ _ ⟨0, hd⟩ _).contDiffOn
      · exact (contDiffOn_const (c := (0 : ℝ))).congr fun ξ _ ↦
          riemannEntropyTerm_of_dim_zero hn uNode vVal aVal (Nat.eq_zero_of_not_pos hd) k ξ
    · by_cases hkd : k.val < riemannDim hn aVal
      · rw [riemannTerm_eq_pos_interior hn uNode vVal aVal hk0 hkd ha]
        refine contDiffOn_const.mul ((ProbabilityTheory.contDiffOn_neg_log_cdf_gaussianReal_sub
          (n := m)).comp ((riemannIntervalCLM hn aVal hk0 hkd).contDiff.add
            contDiff_const).contDiffOn fun ξ hξ ↦ ?_)
        rw [Set.mem_ofPred_eq, riemannIntervalCLM_add_apply]
        exact div_lt_div_of_pos_right (sub_lt_sub_right (riemannDiffOpenSet_gap hξ hk0 hkd ha) _) ha
      · rw [riemannTerm_eq_pos_last hn uNode vVal aVal hk0 hkd ha]
        exact (contDiff_mul_affine_proj contDiff_neg_log_gaussianQ _ _
          ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ _).contDiffOn
  · rw [riemannTerm_eq_nonpos hn uNode vVal aVal (not_lt.mp ha)]
    exact (contDiff_mul_affine_proj (contDiff_id.pow 2) _ _
      ⟨k.val, fin_lt_riemannDim_of_nonpos hn (not_lt.mp ha)⟩ _).contDiffOn

/-- `riemannEntropy` is `C^m` smooth on `riemannDiffOpenSet` for every `m : ℕ∞` (`C^∞`, `C^2`). -/
@[fun_prop] theorem contDiffOn_riemannEntropy {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (m : ℕ∞) :
    ContDiffOn ℝ m (riemannEntropy hn uNode vVal aVal) (riemannDiffOpenSet hn aVal) :=
  ContDiffOn.sum fun k _ ↦ contDiffOn_riemannEntropyTerm hn uNode vVal aVal k m

/-- `riemannEntropy` is continuous on `riemannDiffOpenSet`. -/
theorem continuousOn_riemannEntropy_diffOpenSet {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) :
    ContinuousOn (riemannEntropy hn uNode vVal aVal) (riemannDiffOpenSet hn aVal) :=
  (contDiffOn_riemannEntropy hn uNode vVal aVal 0).continuousOn

/-- `riemannEntropy` is continuous on `riemannCone` (`Ω`). -/
theorem continuousOn_riemannEntropy {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) :
    ContinuousOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) :=
  (continuousOn_riemannEntropy_diffOpenSet hn uNode vVal aVal).mono
    (riemannCone_subset_riemannDiffOpenSet hn aVal)

private noncomputable def riemannIntervalRatio {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : Fin n) : ℝ :=
  aVal k * (uNode k.succ - uNode k.castSucc) /
    (extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
      extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k))

private noncomputable def riemannLeftPartial {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ)
    (i : Fin (riemannDim hn aVal)) : ℝ :=
  let k : Fin n := ⟨i.val, i.isLt.trans_le (riemannDim_le hn aVal)⟩
  if 0 < aVal k then
    -riemannIntervalRatio hn uNode vVal aVal ξ k * gaussianPDFReal 0 1 ((ξ i - vVal k) / aVal k)
  else (uNode k.succ - uNode k.castSucc) * (ξ i - vVal k)

private noncomputable def riemannRightPartial {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ)
    (i : Fin (riemannDim hn aVal)) : ℝ :=
  if hi1 : i.val + 1 < n then
    let k : Fin n := ⟨i.val + 1, hi1⟩
    if 0 < aVal k then
      riemannIntervalRatio hn uNode vVal aVal ξ k * gaussianPDFReal 0 1 ((ξ i - vVal k) / aVal k)
    else 0 else 0

/-- Coordinate partial derivative `∂ E / ∂ ξ_i` (`0`-based `i : Fin d`, representing Panov's
`∂ E / ∂ ξ_{i+1}`). -/
def riemannEntropyPartialDeriv {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ)
    (i : Fin (riemannDim hn aVal)) : ℝ :=
  riemannLeftPartial hn uNode vVal aVal ξ i + riemannRightPartial hn uNode vVal aVal ξ i

/-- Defining formula for `riemannEntropyPartialDeriv`. -/
theorem riemannEntropyPartialDeriv_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ)
    (i : Fin (riemannDim hn aVal)) :
    riemannEntropyPartialDeriv hn uNode vVal aVal ξ i =
      (let hi_n : i.val < n := i.isLt.trans_le (riemannDim_le hn aVal)
       if 0 < aVal ⟨i.val, hi_n⟩ then
         -(aVal ⟨i.val, hi_n⟩ * (uNode ⟨i.val + 1, Nat.succ_lt_succ hi_n⟩ -
           uNode ⟨i.val, Nat.lt_succ_of_lt hi_n⟩) /
           (extGaussCDF ((riemannBreak hn aVal ξ (i.val + 1) - vVal ⟨i.val, hi_n⟩) /
               aVal ⟨i.val, hi_n⟩) -
             extGaussCDF ((riemannBreak hn aVal ξ i.val - vVal ⟨i.val, hi_n⟩) /
               aVal ⟨i.val, hi_n⟩))) *
           gaussianPDFReal 0 1 ((ξ i - vVal ⟨i.val, hi_n⟩) / aVal ⟨i.val, hi_n⟩)
       else (uNode ⟨i.val + 1, Nat.succ_lt_succ hi_n⟩ - uNode ⟨i.val, Nat.lt_succ_of_lt hi_n⟩) *
         (ξ i - vVal ⟨i.val, hi_n⟩)) +
      (if hi1_n : i.val + 1 < n then
         if 0 < aVal ⟨i.val + 1, hi1_n⟩ then
           (aVal ⟨i.val + 1, hi1_n⟩ * (uNode ⟨i.val + 2, Nat.succ_lt_succ hi1_n⟩ -
               uNode ⟨i.val + 1, Nat.lt_succ_of_lt hi1_n⟩) /
             (extGaussCDF ((riemannBreak hn aVal ξ (i.val + 2) - vVal ⟨i.val + 1, hi1_n⟩) /
                 aVal ⟨i.val + 1, hi1_n⟩) -
               extGaussCDF ((riemannBreak hn aVal ξ (i.val + 1) - vVal ⟨i.val + 1, hi1_n⟩) /
                 aVal ⟨i.val + 1, hi1_n⟩))) *
             gaussianPDFReal 0 1 ((ξ i - vVal ⟨i.val + 1, hi1_n⟩) / aVal ⟨i.val + 1, hi1_n⟩)
         else 0 else 0) := by
  dsimp only [riemannEntropyPartialDeriv, riemannLeftPartial, riemannRightPartial,
    riemannIntervalRatio]; rfl

private noncomputable def riemannTermLeftGrad {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : Fin n) :
    (Fin (riemannDim hn aVal) → ℝ) →L[ℝ] ℝ :=
  if hkd : k.val < riemannDim hn aVal then
    riemannLeftPartial hn uNode vVal aVal ξ ⟨k.val, hkd⟩ • coordProj ⟨k.val, hkd⟩ else 0

private noncomputable def riemannTermRightGrad {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : Fin n) :
    (Fin (riemannDim hn aVal) → ℝ) →L[ℝ] ℝ :=
  if hk0 : k.val ≠ 0 then if 0 < aVal k then
    let i : Fin (riemannDim hn aVal) := ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩
    (riemannIntervalRatio hn uNode vVal aVal ξ k *
      gaussianPDFReal 0 1 ((ξ i - vVal k) / aVal k)) • coordProj i else 0 else 0

private lemma hasFDerivAt_riemannEntropyTerm {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (k : Fin n) :
    HasFDerivAt (riemannEntropyTerm hn uNode vVal aVal k)
      (riemannTermLeftGrad hn uNode vVal aVal ξ k + riemannTermRightGrad hn uNode vVal aVal ξ k)
      ξ := by
  by_cases ha : 0 < aVal k
  · by_cases hk0 : k.val = 0
    · by_cases hd : 0 < riemannDim hn aVal
      · rw [riemannTerm_eq_pos_zero hn uNode vVal aVal hk0 hd ha]
        have hd1 := (hasDerivAt_logGaussianCDF ((ξ ⟨0, hd⟩ - vVal k) / aVal k)).fun_neg
        refine (hasFDerivAt_mul_affine_proj _ (1 / aVal k) ⟨0, hd⟩ (-vVal k / aVal k) ξ
          (by simp_rw [logGaussianCDF_def] at hd1; convert hd1 using 2; ring)).congr_fderiv ?_
        ext v; simp only [riemannTermLeftGrad, riemannTermRightGrad, riemannLeftPartial,
          riemannIntervalRatio, dite_eq_left (hk0 ▸ hd), dite_eq_right (not_not.mpr hk0),
          ite_eq_left ha, extGaussCDF_riemannBreak_zero hn vVal aVal ξ hk0 hd ha, add_zero,
          (Fin.ext hk0 : (⟨k.val, hk0 ▸ hd⟩ : Fin _) = ⟨0, hd⟩), coordProj, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.eta]; field_simp [ha.ne']
      · have hd0 : riemannDim hn aVal = 0 := Nat.eq_zero_of_not_pos hd
        exact ((hasFDerivAt_const (0 : ℝ) ξ).congr_of_eventuallyEq (Filter.Eventually.of_forall
          fun η ↦ riemannEntropyTerm_of_dim_zero hn uNode vVal aVal hd0 k η)).congr_fderiv
          (by simp [riemannTermLeftGrad, riemannTermRightGrad, hd0, hk0])
    · by_cases hkd : k.val < riemannDim hn aVal
      · have hlt : (ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k <
            (ξ ⟨k.val, hkd⟩ - vVal k) / aVal k := div_lt_div_of_pos_right
          (sub_lt_sub_right (riemannDiffOpenSet_gap hξ hk0 hkd ha) (vVal k)) ha
        have hD := sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt)
        rw [riemannTerm_eq_pos_interior hn uNode vVal aVal hk0 hkd ha]
        refine (((ProbabilityTheory.hasFDerivAt_neg_log_cdf_gaussianReal_sub (by
          rwa [riemannIntervalCLM_add_apply])).comp ξ ((riemannIntervalCLM hn aVal hk0
          hkd).hasFDerivAt.add_const _)).const_mul _).congr_fderiv ?_
        ext v; rw [riemannIntervalCLM_add_apply]; simp only [riemannTermLeftGrad,
          riemannTermRightGrad, riemannLeftPartial, riemannIntervalRatio, dite_eq_left hkd,
          dite_eq_left hk0, ite_eq_left ha, extGaussCDF_riemannBreak_interior hn vVal aVal ξ hk0
          hkd, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', riemannIntervalCLM, coordProj,
          ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, Fin.eta]; field_simp [ha.ne', hD.ne']
      · rw [riemannTerm_eq_pos_last hn uNode vVal aVal hk0 hkd ha]
        have hd1 := (hasDerivAt_logGaussianQ
          ((ξ ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ - vVal k) / aVal k)).fun_neg
        refine (hasFDerivAt_mul_affine_proj _ (1 / aVal k) ⟨k.val - 1,
          fin_pred_lt_riemannDim hn aVal hk0⟩ (-vVal k / aVal k) ξ (by
          simp_rw [logGaussianQ_def] at hd1; convert hd1 using 2; ring)).congr_fderiv ?_
        ext v; simp only [riemannTermLeftGrad, riemannTermRightGrad, riemannIntervalRatio,
          dite_eq_right hkd, dite_eq_left hk0, ite_eq_left ha, extGaussCDF_riemannBreak_last hn vVal
          aVal ξ hk0 hkd ha, zero_add, coordProj, smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, logGaussianQDeriv_def, gaussianQ_eq_one_sub_cdf]
        field_simp [ha.ne', (sub_pos.mpr
          (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)).ne']
  · have ha' : aVal k ≤ 0 := not_lt.mp ha
    have hkd : k.val < riemannDim hn aVal := fin_lt_riemannDim_of_nonpos hn ha'
    rw [riemannTerm_eq_nonpos hn uNode vVal aVal ha']
    refine (hasFDerivAt_mul_affine_proj _ 1 ⟨k.val, hkd⟩ (-vVal k) ξ (by
      convert hasDerivAt_pow 2 (ξ ⟨k.val, hkd⟩ - vVal k) using 1; ring)).congr_fderiv ?_
    rw [show riemannTermRightGrad hn uNode vVal aVal ξ k = 0 from by
      dsimp only [riemannTermRightGrad]; split_ifs <;> simp_all, add_zero]
    ext v; dsimp only [riemannTermLeftGrad, riemannLeftPartial]
    rw [dite_eq_left_of_eq_true (eq_true hkd), ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    simp only [coordProj, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.eta]; ring

private lemma sum_riemannTermGrad_eq_partialDeriv {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    (∑ k : Fin n, (riemannTermLeftGrad hn uNode vVal aVal ξ k +
      riemannTermRightGrad hn uNode vVal aVal ξ k)) =
      ∑ i : Fin (riemannDim hn aVal),
        riemannEntropyPartialDeriv hn uNode vVal aVal ξ i • coordProj i := by
  let d := riemannDim hn aVal
  have hL : ∀ i : Fin d, riemannTermLeftGrad hn uNode vVal aVal ξ
      ⟨i.val, i.isLt.trans_le (riemannDim_le hn aVal)⟩ =
      riemannLeftPartial hn uNode vVal aVal ξ i • coordProj i := fun i ↦ by
    dsimp only [riemannTermLeftGrad]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  have hR : ∀ (i : Fin d) (hi1 : i.val + 1 < n), riemannTermRightGrad hn uNode vVal aVal ξ
      ⟨i.val + 1, hi1⟩ = riemannRightPartial hn uNode vVal aVal ξ i • coordProj i :=
    fun i hi1 ↦ by
      dsimp only [riemannTermRightGrad, riemannRightPartial]
      rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_ne_zero i.val)),
        dite_eq_left_of_eq_true (eq_true hi1), show (⟨(⟨i.val + 1, hi1⟩ : Fin n).val - 1,
          fin_pred_lt_riemannDim hn aVal (Nat.succ_ne_zero i.val)⟩ : Fin d) = i from Fin.ext rfl]
      by_cases h : 0 < aVal ⟨i.val + 1, hi1⟩ <;> simp [h]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ k : Fin n, riemannTermLeftGrad hn uNode vVal aVal ξ k) =
      (∑ i : Fin d, riemannLeftPartial hn uNode vVal aVal ξ i • coordProj i) ∧
      (∑ k : Fin n, riemannTermRightGrad hn uNode vVal aVal ξ k) =
        ∑ i : Fin d, riemannRightPartial hn uNode vVal aVal ξ i • coordProj i := by
    by_cases hlast : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    · have hd_eq : d = n - 1 := riemannDim_of_pos hn hlast
      let e : Fin (d + 1) ≃ Fin n := finCongr (by omega)
      refine ⟨(e.sum_comp _).symm.trans ?_, (e.sum_comp _).symm.trans ?_⟩
      · rw [Fin.sum_univ_castSucc, show riemannTermLeftGrad hn uNode vVal aVal ξ
            (e (Fin.last d)) = 0 from by simp [riemannTermLeftGrad, e, d], add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ hL i
      · rw [Fin.sum_univ_succ, show riemannTermRightGrad hn uNode vVal aVal ξ (e 0) = 0 from
            by simp [riemannTermRightGrad, e], zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ hR i (by simp only [d] at *; omega)
    · have hd_eq : d = n := riemannDim_of_nonpos hn (not_lt.mp hlast)
      let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
      let ed : Fin ((n - 1) + 1) ≃ Fin d := finCongr (by omega)
      refine ⟨((finCongr hd_eq).sum_comp _).symm.trans (Finset.sum_congr rfl fun i _ ↦ hL i), ?_⟩
      rw [← e.sum_comp, ← ed.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
        show riemannTermRightGrad hn uNode vVal aVal ξ (e 0) = 0 from by
          simp [riemannTermRightGrad, e], zero_add, show riemannRightPartial hn uNode vVal aVal ξ
          (ed (Fin.last (n - 1))) • coordProj (ed (Fin.last (n - 1))) = 0 from by
          simp [riemannRightPartial, show ¬ (ed (Fin.last (n - 1))).val + 1 < n by
            simp [ed]; omega], add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ hR (ed i.castSucc) (by simp [ed]; omega)
  rw [hsum.1, hsum.2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, riemannEntropyPartialDeriv]

/-- Exact Fréchet derivative of `riemannEntropy` at any point `ξ ∈ riemannDiffOpenSet` (in
particular throughout `riemannCone`). -/
theorem hasFDerivAt_riemannEntropy {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) :
    HasFDerivAt (riemannEntropy hn uNode vVal aVal)
      (∑ i : Fin (riemannDim hn aVal), riemannEntropyPartialDeriv hn uNode vVal aVal ξ i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (riemannDim hn aVal) ↦ ℝ) i) ξ := by
  rw [show riemannEntropy hn uNode vVal aVal =
      fun η ↦ ∑ k : Fin n, riemannEntropyTerm hn uNode vVal aVal k η from
    funext fun η ↦ riemannEntropy_def hn uNode vVal aVal η]
  exact (HasFDerivAt.fun_sum fun k _ ↦
    hasFDerivAt_riemannEntropyTerm hn uNode vVal aVal hξ k).congr_fderiv
    (sum_riemannTermGrad_eq_partialDeriv hn uNode vVal aVal ξ)

/-- Evaluation of `fderiv ℝ (riemannEntropy ...)` on `ζ` at `ξ ∈ riemannDiffOpenSet`. -/
theorem fderiv_riemannEntropy_apply {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (ζ : Fin (riemannDim hn aVal) → ℝ) :
    fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ ζ =
      ∑ i : Fin (riemannDim hn aVal), riemannEntropyPartialDeriv hn uNode vVal aVal ξ i * ζ i := by
  rw [(hasFDerivAt_riemannEntropy hn uNode vVal aVal hξ).fderiv]; simp

/-- Partial derivative along the `i`-th basis vector `Pi.single i 1`. -/
@[simp] theorem fderiv_riemannEntropy_single {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (i : Fin (riemannDim hn aVal)) :
    fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ (Pi.single i 1) =
      riemannEntropyPartialDeriv hn uNode vVal aVal ξ i := by
  classical
  rw [fderiv_riemannEntropy_apply hn uNode vVal aVal hξ, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- Coordinatewise `HasDerivAt` of `t ↦ riemannEntropy ... (Function.update ξ i t)` at `ξ i`. -/
theorem hasDerivAt_riemannEntropy_update {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (i : Fin (riemannDim hn aVal)) :
    HasDerivAt (fun t : ℝ ↦ riemannEntropy hn uNode vVal aVal (Function.update ξ i t))
      (riemannEntropyPartialDeriv hn uNode vVal aVal ξ i) (ξ i) := by
  classical
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update ξ i t) (Pi.single i 1) (ξ i) := by
    rw [show (fun t : ℝ ↦ Function.update ξ i t) = fun t ↦ ξ + (t - ξ i) • Pi.single i 1 by
      ext t j; by_cases hji : j = i <;> simp [hji, Function.update_of_ne, Pi.single_eq_of_ne]]
    simpa using (((hasDerivAt_id (ξ i)).sub_const (ξ i)).smul_const (Pi.single i 1)).const_add ξ
  have hupd : Function.update ξ i (ξ i) = ξ := Function.update_eq_self i ξ
  refine ((hupd.symm ▸ (hasFDerivAt_riemannEntropy hn uNode vVal aVal
    hξ).differentiableAt.hasFDerivAt).comp_hasDerivAt (ξ i) hline).congr_deriv
    (by rw [hupd, fderiv_riemannEntropy_single hn uNode vVal aVal hξ i])

/-- Pointwise coordinate `deriv` equals `riemannEntropyPartialDeriv` on `riemannDiffOpenSet`. -/
@[simp] theorem deriv_riemannEntropy_update {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) (i : Fin (riemannDim hn aVal)) :
    deriv (fun t : ℝ ↦ riemannEntropy hn uNode vVal aVal (Function.update ξ i t)) (ξ i) =
      riemannEntropyPartialDeriv hn uNode vVal aVal ξ i :=
  (hasDerivAt_riemannEntropy_update hn uNode vVal aVal hξ i).deriv

/-- Vanishing of the Fréchet derivative is equivalent to vanishing of all partial derivatives. -/
theorem fderiv_riemannEntropy_eq_zero_iff {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannDiffOpenSet hn aVal) :
    fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ = 0 ↔
      ∀ i : Fin (riemannDim hn aVal), riemannEntropyPartialDeriv hn uNode vVal aVal ξ i = 0 :=
  ⟨fun h i ↦ by rw [← fderiv_riemannEntropy_single hn uNode vVal aVal hξ i, h]; simp,
   fun h ↦ by ext ζ; rw [fderiv_riemannEntropy_apply hn uNode vVal aVal hξ ζ]; simp [h]⟩

end EntropyCalculus

/-! ### 4. Lemma 2 and Corollary 1 (strict log-concavity exports) -/

section LogConcavityExports

/-- **Lemma 2**: `P(x, y) = -log (F(x) - F(y))` is strictly convex on the open
half-plane `{p : ℝ × ℝ | p.2 < p.1}`. -/
theorem lem2_strictConvexOn_gaussInterval :
    StrictConvexOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) :=
  ProbabilityTheory.strictConvexOn_neg_log_cdf_gaussianReal_sub

/-- **Corollary 1 (`\label{cor1}`, left tail)**: `x ↦ -log F(x)` is strictly convex on `ℝ`. -/
theorem cor1_strictConvexOn_neg_log_gaussCDF :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) x)) :=
  ProbabilityTheory.strictConvexOn_neg_log_cdf_gaussianReal

/-- **Corollary 1 (`\label{cor1}`, right tail)**: `x ↦ -log (1 - F(x))` is strictly convex on
`ℝ`. -/
theorem cor1_strictConvexOn_neg_log_one_sub_gaussCDF :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -Real.log (1 - cdf (gaussianReal 0 1) x)) :=
  ProbabilityTheory.strictConvexOn_neg_log_one_sub_cdf_gaussianReal

end LogConcavityExports

/-! ### 5. Proposition 1: Coercivity and compactness of sublevel sets -/

section Coercivity

/-- Standard Gaussian density is bounded above by `1` everywhere (since `(2π)^(-1/2) < 1`). -/
theorem gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : (1 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hpi.le)
  have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) zero_le_two))
  nlinarith [Real.exp_pos (-(x ^ 2 / 2)), inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]

/-- The standard Gaussian CDF `F` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_cdf_gaussianReal : LipschitzWith 1 (cdf (gaussianReal 0 1)) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt) fun x ↦ ?_
  rw [(TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv,
    ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact gaussianPDFReal_zero_one_le_one x

/-- Difference bound `F(x) - F(y) ≤ x - y` for `y ≤ x`. -/
theorem cdf_gaussianReal_sub_le {x y : ℝ} (hyx : y ≤ x) :
    cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y ≤ x - y := by
  simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf (gaussianReal 0 1) hyx)),
    abs_of_nonneg (sub_nonneg.mpr hyx)] using lipschitzWith_one_cdf_gaussianReal.dist_le_mul x y

private lemma riemannEntropyTerm_le_of_mem_sublevel {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannDiffOpenSet hn aVal)
    {c : ℝ} (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) (k : Fin n) :
    riemannEntropyTerm hn uNode vVal aVal k ξ ≤ c :=
  (Finset.single_le_sum (fun j _ ↦ riemannEntropyTerm_nonneg hu_mono vVal hξ j)
    (Finset.mem_univ k)).trans (by simpa only [riemannEntropy_def] using hc)

private lemma riemannMinWeight_pos {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    {aVal : Fin n → ℝ} (hex : ∃ k : Fin n, 0 < aVal k) :
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    0 < S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) := by
  intro S hSne; rw [Finset.lt_inf'_iff]; intro j hj
  have := (Finset.mem_filter.mp hj).2; have := sub_pos.mpr (hu_mono j.castSucc_lt_succ); positivity

private lemma exp_neg_div_minWeight_mem_Ioo {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) {aVal : Fin n → ℝ} (hex : ∃ k : Fin n, 0 < aVal k) {c : ℝ}
    (hc_pos : 0 < c) :
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    Real.exp (-c / S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)) ∈
      Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (riemannMinWeight_pos hu_mono hex))⟩

private lemma sublevel_fst_ge_of_nonpos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (ha0 : aVal ⟨0, hn⟩ ≤ 0) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal) {c : ℝ} (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) :
    vVal ⟨0, hn⟩ - Real.sqrt (2 * c / (uNode ⟨1, Nat.succ_lt_succ hn⟩ - uNode 0)) ≤
      ξ ⟨0, hd⟩ := by
  have hterm := riemannEntropyTerm_le_of_mem_sublevel hu_mono vVal
    (riemannCone_subset_riemannDiffOpenSet hn aVal hξ) hc ⟨0, hn⟩
  rw [riemannEntropyTerm_of_nonpos hn uNode vVal aVal ha0 ξ] at hterm
  change (1 / 2 : ℝ) * (uNode ⟨1, Nat.succ_lt_succ hn⟩ - uNode 0) *
    (ξ ⟨0, hd⟩ - vVal ⟨0, hn⟩) ^ 2 ≤ c at hterm
  have hdu : 0 < uNode ⟨1, Nat.succ_lt_succ hn⟩ - uNode 0 :=
    sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr zero_lt_one))
  have hsq : (ξ ⟨0, hd⟩ - vVal ⟨0, hn⟩) ^ 2 ≤
      2 * c / (uNode ⟨1, Nat.succ_lt_succ hn⟩ - uNode 0) := (le_div_iff₀ hdu).mpr (by linarith)
  linarith [(abs_le.mp (Real.abs_le_sqrt hsq)).1]

private lemma sublevel_last_le_of_nonpos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (haL : aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ 0)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {c : ℝ}
    (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) :
    let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    ξ ⟨riemannDim hn aVal - 1, Nat.sub_lt hd zero_lt_one⟩ ≤
      vVal kLast + Real.sqrt (2 * c / (uNode (Fin.last n) - uNode kLast.castSucc)) := by
  intro kLast; have hd_eq : riemannDim hn aVal = n := riemannDim_of_nonpos hn haL
  have hterm := riemannEntropyTerm_le_of_mem_sublevel hu_mono vVal
    (riemannCone_subset_riemannDiffOpenSet hn aVal hξ) hc kLast
  have hsucc : kLast.succ = Fin.last n := Fin.ext (by simp [kLast]; omega)
  rw [riemannEntropyTerm_of_nonpos hn uNode vVal aVal haL ξ, (Fin.ext (by simp [kLast, hd_eq]) :
      (⟨kLast.val, fin_lt_riemannDim_of_nonpos hn haL⟩ : Fin _) = ⟨_, Nat.sub_lt hd zero_lt_one⟩),
    hsucc] at hterm
  have hdu := hsucc ▸ sub_pos.mpr (hu_mono kLast.castSucc_lt_succ)
  have hsq : (ξ ⟨riemannDim hn aVal - 1, Nat.sub_lt hd zero_lt_one⟩ - vVal kLast) ^ 2 ≤
      2 * c / (uNode (Fin.last n) - uNode kLast.castSucc) := (le_div_iff₀ hdu).mpr (by linarith)
  linarith [(abs_le.mp (Real.abs_le_sqrt hsq)).2]

/-- Estimate: for `0 < d`, `∃ k, 0 < a_k`, and `ξ ∈ riemannCone` with `E(ξ) ≤ c`
(`c > 0`), each diffusive interval mass is bounded below by `δ = exp (-c / m)`. -/
theorem cdf_sub_ge_exp_of_riemannEntropy_le {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (hex : ∃ k : Fin n, 0 < aVal k)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {c : ℝ} (hc_pos : 0 < c)
    (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) :
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let m := S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)
    ∀ (k : Fin n), 0 < aVal k → Real.exp (-c / m) ≤
      extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
        extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k) := by
  intro S hSne m k hak; have hξ_open := riemannCone_subset_riemannDiffOpenSet hn aVal hξ
  have hm_pos := riemannMinWeight_pos hu_mono hex
  have hm_le : m ≤ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) :=
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩)
  have hterm := riemannEntropyTerm_le_of_mem_sublevel hu_mono vVal hξ_open hc k
  rw [riemannEntropyTerm_eq_extGaussCDF, ite_eq_left_iff.mpr fun h ↦ absurd hak h] at hterm
  have hneg_log : -Real.log (extGaussCDF ((riemannBreak hn aVal ξ (k.val + 1) - vVal k) / aVal k) -
        extGaussCDF ((riemannBreak hn aVal ξ k.val - vVal k) / aVal k)) ≤ c / m :=
    ((le_div_iff₀ (hm_pos.trans_le hm_le)).mpr (by linarith)).trans
      (div_le_div_of_nonneg_left hc_pos.le hm_pos hm_le)
  exact (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)).trans_eq
    (Real.exp_log (cdf_interval_mem_Ioo_of_mem_diffOpenSet hξ_open hak (vVal k) hd).1)

/-- Lower bound on `ξ 0` for `ξ ∈ Ω` in the sublevel set `{E ≤ c}`. -/
theorem riemannEntropy_sublevel_fst_ge_min {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (hex : ∃ k : Fin n, 0 < aVal k)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {c : ℝ} (hc_pos : 0 < c)
    (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) :
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let m := S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)
    let δ := Real.exp (-c / m)
    vVal ⟨0, hn⟩ + min (aVal ⟨0, hn⟩ * (gaussianReal 0 1).quantile δ)
      (-Real.sqrt (2 * c / (uNode ⟨1, Nat.succ_lt_succ hn⟩ - uNode 0))) ≤ ξ ⟨0, hd⟩ := by
  intro S hSne m δ; by_cases ha0 : 0 < aVal ⟨0, hn⟩
  · have h4 := cdf_sub_ge_exp_of_riemannEntropy_le hu_mono vVal hd hex hξ hc_pos hc ⟨0, hn⟩ ha0
    change δ ≤ extGaussCDF ((riemannBreak hn aVal ξ (0 + 1) - vVal ⟨0, hn⟩) / aVal ⟨0, hn⟩) -
      extGaussCDF ((riemannBreak hn aVal ξ 0 - vVal ⟨0, hn⟩) / aVal ⟨0, hn⟩) at h4
    rw [extGaussCDF_riemannBreak_zero hn vVal aVal ξ rfl hd ha0] at h4
    have hq : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile δ) = δ := by
      rw [← neg_neg ((gaussianReal 0 1).quantile δ), ← ProbabilityTheory.gaussianQ_eq_cdf_neg,
        ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal
          (exp_neg_div_minWeight_mem_Ioo hu_mono hex hc_pos)]
    have hle := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
      (hq.symm ▸ h4)
    exact (add_le_add_right (min_le_left _ _) _).trans (by linarith [(le_div_iff₀ ha0).mp hle])
  · exact (add_le_add_right (min_le_right _ _) _).trans
      (by linarith [sublevel_fst_ge_of_nonpos hu_mono vVal hd (not_lt.mp ha0) hξ hc])

/-- Upper bound on `ξ (d - 1)` for `ξ ∈ Ω` in the sublevel set `{E ≤ c}`. -/
theorem riemannEntropy_sublevel_last_le_max {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (hd : 0 < riemannDim hn aVal) (hex : ∃ k : Fin n, 0 < aVal k)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) {c : ℝ} (hc_pos : 0 < c)
    (hc : riemannEntropy hn uNode vVal aVal ξ ≤ c) :
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let m := S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc)
    let δ := Real.exp (-c / m)
    let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    ξ ⟨riemannDim hn aVal - 1, Nat.sub_lt hd zero_lt_one⟩ ≤
      vVal kLast + max (-aVal kLast * (gaussianReal 0 1).quantile δ)
        (Real.sqrt (2 * c / (uNode (Fin.last n) - uNode kLast.castSucc))) := by
  intro S hSne m δ kLast; by_cases haL : 0 < aVal kLast
  · have h4 := cdf_sub_ge_exp_of_riemannEntropy_le hu_mono vVal hd hex hξ hc_pos hc kLast haL
    change δ ≤ extGaussCDF ((riemannBreak hn aVal ξ (kLast.val + 1) - vVal kLast) / aVal kLast) -
      extGaussCDF ((riemannBreak hn aVal ξ kLast.val - vVal kLast) / aVal kLast) at h4
    have hkd : ¬ kLast.val < riemannDim hn aVal := by simp [kLast, riemannDim_of_pos hn haL]
    have hk0 : kLast.val ≠ 0 := by have := riemannDim_of_pos hn haL; simp only [kLast] at *; omega
    rw [extGaussCDF_riemannBreak_last hn vVal aVal ξ hk0 hkd haL,
      ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf] at h4
    have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := exp_neg_div_minWeight_mem_Ioo hu_mono hex hc_pos
    rw [← ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal hδ_Ioo] at h4
    have hle := ProbabilityTheory.strictAnti_gaussianQ.le_iff_ge.mp h4
    rw [show (⟨kLast.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ : Fin (riemannDim hn aVal)) =
      ⟨riemannDim hn aVal - 1, Nat.sub_lt hd zero_lt_one⟩ from
      Fin.ext (by simp [kLast, riemannDim_of_pos hn haL])] at hle
    refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
    linarith [(div_le_iff₀ haL).mp hle]
  · exact (sublevel_last_le_of_nonpos hu_mono vVal hd (not_lt.mp haL) hξ hc).trans
      (add_le_add_right (le_max_right _ _) _)

private lemma monotone_of_nat_step {d : ℕ} {ξ : Fin d → ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < d), ξ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ ξ ⟨i + 1, hi⟩) :
    Monotone ξ := by rcases d with _ | m; exacts [fun i _ _ ↦ i.elim0,
  Fin.monotone_iff_le_succ.mpr fun i ↦ hstep i.val (by omega)]

private lemma isCompact_sublevel_of_compact_box {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nn : ∀ k, 0 ≤ aVal k)
    (hd : 0 < riemannDim hn aVal) (c r₁ r₂ δ : ℝ) (hδ : 0 ≤ δ) (hδp : 0 < δ ∨ ∀ k, aVal k = 0)
    (h1 : ∀ ξ ∈ riemannCone hn aVal, riemannEntropy hn uNode vVal aVal ξ ≤ c → r₁ ≤ ξ ⟨0, hd⟩)
    (hL : ∀ ξ ∈ riemannCone hn aVal, riemannEntropy hn uNode vVal aVal ξ ≤ c →
      ξ ⟨riemannDim hn aVal - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ r₂)
    (hG : ∀ ξ ∈ riemannCone hn aVal, riemannEntropy hn uNode vVal aVal ξ ≤ c → ∀ (i : ℕ)
      (hi : i + 1 < riemannDim hn aVal),
        aVal ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ * δ ≤
          ξ ⟨i + 1, hi⟩ - ξ ⟨i, Nat.lt_of_succ_lt hi⟩) :
    IsCompact {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} := by
  let K : Set (Fin (riemannDim hn aVal) → ℝ) := Metric.closedBall 0 (max |r₁| |r₂|) ∩
    ⋂ p : {i : ℕ // i + 1 < riemannDim hn aVal}, {ξ | aVal ⟨p.1 + 1, Nat.lt_of_lt_of_le p.2
      (riemannDim_le hn aVal)⟩ * δ ≤ ξ ⟨p.1 + 1, p.2⟩ - ξ ⟨p.1, Nat.lt_of_succ_lt p.2⟩}
  have hKc : IsClosed K := Metric.isClosed_closedBall.inter <| isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuous_apply _).sub (continuous_apply _))
  have hKsub : K ⊆ riemannCone hn aVal := fun ξ ⟨_, hP⟩ ↦ by
    simp only [mem_iInter, mem_ofPred_eq, Subtype.forall] at hP
    rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff]
    refine ⟨monotone_of_nat_step fun i hi ↦
      sub_nonneg.mp ((mul_nonneg (ha_nn _) hδ).trans (hP i hi)), fun i hi hai ↦ ?_⟩
    rcases hδp with hdp | haz
    exacts [sub_pos.mp ((mul_pos hai hdp).trans_le (hP i hi)),
      absurd hai (by rw [haz]; exact lt_irrefl 0)]
  have hsubK : {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} ⊆ K := by
    rintro ξ ⟨hξ, hEc⟩; refine ⟨?_, by simpa [mem_iInter, Subtype.forall] using hG ξ hξ hEc⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |r₁| |r₂|)).trans ((neg_abs_le r₁).trans
        ((h1 ξ hξ hEc).trans (hξ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))),
      ((hξ.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt) : i ≤ ⟨_, Nat.sub_lt hd
        zero_lt_one⟩)).trans (hL ξ hξ hEc)).trans ((le_abs_self r₂).trans (le_max_right _ _))⟩
  rw [show {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} =
      K ∩ riemannEntropy hn uNode vVal aVal ⁻¹' Set.Iic c from Set.ext fun ξ ↦
    ⟨fun h ↦ ⟨hsubK h, h.2⟩, fun h ↦ ⟨hKsub h.1, h.2⟩⟩]
  exact ((isCompact_closedBall (0 : Fin (riemannDim hn aVal) → ℝ) _).of_isClosed_subset
    hKc Set.inter_subset_left).of_isClosed_subset (((continuousOn_riemannEntropy hn uNode vVal
      aVal).mono hKsub).preimage_isClosed_of_isClosed hKc isClosed_Iic) Set.inter_subset_left

/-- **Proposition 1 (`\label{pro1}`, coercivity)**: every sublevel set
`{ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c}` is compact, including the
degenerate cases `d = 0` (`n = 1`, `0 < a_0`) and `∀ k, aVal k = 0`. -/
theorem isCompact_riemannEntropy_sublevel {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) (c : ℝ) :
    IsCompact {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} := by
  by_cases hd : riemannDim hn aVal = 0
  · exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ funext fun i ↦ absurd i.isLt (by omega)
  have hd_pos : 0 < riemannDim hn aVal := Nat.pos_of_ne_zero hd
  by_cases hc_neg : c < 0
  · exact (show {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hξ, hEc⟩ ↦
        (hc_neg.trans_le (riemannEntropy_nonneg hu_mono vVal hξ)).not_ge hEc) ▸ isCompact_empty
  by_cases hex : ∃ k : Fin n, 0 < aVal k
  · by_cases hc_zero : c = 0
    · exact (show {ξ ∈ riemannCone hn aVal | riemannEntropy hn uNode vVal aVal ξ ≤ c} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hξ, hEc⟩ ↦ (hc_zero ▸
          riemannEntropy_pos_of_exists_pos hu_mono vVal hd_pos hex
            (riemannCone_subset_riemannDiffOpenSet hn aVal hξ)).not_ge hEc) ▸ isCompact_empty
    have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc_zero)
    let S := Finset.univ.filter fun k : Fin n ↦ 0 < aVal k
    let hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let δ := Real.exp (-c / S.inf' hSne fun k ↦ aVal k ^ 2 * (uNode k.succ - uNode k.castSucc))
    refine isCompact_sublevel_of_compact_box vVal ha_nonneg hd_pos c _ _ δ
      (Real.exp_pos _).le (Or.inl (Real.exp_pos _))
      (fun _ hξ hEc ↦ riemannEntropy_sublevel_fst_ge_min hu_mono vVal hd_pos hex hξ hc_pos hEc)
      (fun _ hξ hEc ↦ riemannEntropy_sublevel_last_le_max hu_mono vVal hd_pos hex hξ hc_pos hEc)
      fun ξ hξ hEc i hi ↦ ?_
    let k : Fin n := ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩
    have hle : ξ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ ξ ⟨i + 1, hi⟩ :=
      hξ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i))
    by_cases hak : 0 < aVal k
    · have h4 := cdf_sub_ge_exp_of_riemannEntropy_le hu_mono vVal hd_pos hex hξ hc_pos hEc k hak
      rw [riemannBreak_succ hn aVal ξ (Nat.lt_of_succ_lt hi), riemannBreak_succ hn aVal ξ hi,
        ereal_sub_div_coe, ereal_sub_div_coe, extGaussCDF_coe, extGaussCDF_coe] at h4
      rw [mul_comm]; exact (le_div_iff₀ hak).mp (h4.trans ((cdf_gaussianReal_sub_le
        (div_le_div_of_nonneg_right (sub_le_sub_right hle (vVal k)) hak.le)).trans_eq (by ring)))
    · rw [le_antisymm (not_lt.mp hak) (ha_nonneg k), zero_mul]; exact sub_nonneg.mpr hle
  · have ha_zero : ∀ k : Fin n, aVal k = 0 := fun k ↦
      le_antisymm (not_lt.mp fun h ↦ hex ⟨k, h⟩) (ha_nonneg k)
    refine isCompact_sublevel_of_compact_box vVal ha_nonneg hd_pos c _ _ 0 le_rfl (Or.inr ha_zero)
      (fun _ hξ hEc ↦ sublevel_fst_ge_of_nonpos hu_mono vVal hd_pos (ha_zero _).le hξ hEc)
      (fun _ hξ hEc ↦ sublevel_last_le_of_nonpos hu_mono vVal hd_pos (ha_zero _).le hξ hEc)
      fun _ hξ _ i hi ↦ by
        rw [mul_zero]; exact sub_nonneg.mpr (hξ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i)))

end Coercivity

/-! ### 6. Proposition 2: Strict convexity and unique global minimizer -/

section StrictConvexityAndMinimizer

private lemma hasDerivAt_fderiv_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} {U : Set E} (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U) {p v : E} (hp : p ∈ U) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ η (p + s • v) v) (fderiv ℝ (fderiv ℝ η) p v v) 0 := by
  have hd : HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) p) (p + (0 : ℝ) • v) := by simpa using
    (((hη.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
    (p + (0 : ℝ) • v) hd).comp_hasDerivAt (0 : ℝ) hline

private lemma fderiv_fderiv_comp_affine_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (b : F) {g : F → ℝ} {V : Set F}
    (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) {x : E} (hx : A x + b ∈ V) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ g (A y + b))) x v v =
      fderiv ℝ (fderiv ℝ g) (A x + b) (A v) (A v) := by
  let L : E → F := fun y ↦ A y + b
  have hU' : IsOpen (L ⁻¹' V) := hV.preimage (A.continuous.add continuous_const)
  have hev : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ g (L y)) (x + s • v) v) =ᶠ[𝓝 0]
      fun s : ℝ ↦ fderiv ℝ g (L x + s • A v) (A v) := by
    filter_upwards [(hU'.preimage (by fun_prop : Continuous fun s : ℝ ↦ x + s • v)).mem_nhds
      (by simpa [L] using hx)] with s hs
    have hcomp : HasFDerivAt (fun y ↦ g (L y)) ((fderiv ℝ g (L (x + s • v))).comp A)
        (x + s • v) := ((hg.differentiableOn (by decide) _ hs).differentiableAt
      (hV.mem_nhds hs)).hasFDerivAt.comp (x + s • v) (A.hasFDerivAt.add_const b)
    rw [hcomp.fderiv]; simp [L, add_assoc, add_comm b]
  exact (hasDerivAt_fderiv_comp_line hU' (hg.comp (A.contDiff.add contDiff_const).contDiffOn
    fun _ hy ↦ hy) hx).unique ((hasDerivAt_fderiv_comp_line hV hg hx
      (v := A v)).congr_of_eventuallyEq hev)

private lemma fderiv_fderiv_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ∀ k ∈ s,
      ContDiffOn ℝ 2 (f k) U) {z : E} (hz : z ∈ U) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, f k y)) z v v =
      ∑ k ∈ s, fderiv ℝ (fderiv ℝ (f k)) z v v := by
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦
    fderiv_fun_sum fun k hk ↦ ((hf k hk).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by norm_num) : fderiv ℝ (fun y ↦ ∑ k ∈ s, f k y) =ᶠ[𝓝 z] _),
    fderiv_fun_sum fun k hk ↦ (((hf k hk).contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero]; simp

private lemma fderiv_fderiv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (c : ℝ) {z : E}
    (hz : z ∈ U) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ c * g y)) z v v = c * fderiv ℝ (fderiv ℝ g) z v v := by
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦
    fderiv_const_mul ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) c :
      fderiv ℝ (fun y ↦ c * g y) =ᶠ[𝓝 z] (c • fderiv ℝ g)), fderiv_const_smul
    (((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero) c]; simp

private lemma fderiv_fderiv_sq_one_one (t : ℝ) :
    fderiv ℝ (fderiv ℝ (fun u : ℝ ↦ u ^ 2)) t 1 1 = 2 := by
  have hd1 := hasDerivAt_fderiv_comp_line isOpen_univ
    ((contDiff_id.pow 2 : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2)).contDiffOn) (Set.mem_univ t) (v := 1)
  change HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun u : ℝ ↦ u ^ 2) (t + s • 1) 1) _ 0 at hd1
  rw [show (fun s : ℝ ↦ fderiv ℝ (fun u : ℝ ↦ u ^ 2) (t + s • 1) 1) = fun s ↦ 2 * t + 2 * s from
    funext fun s ↦ by rw [(hasDerivAt_pow 2 (t + s • 1)).hasFDerivAt.fderiv]; simp; ring] at hd1
  exact hd1.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 * t))

private lemma fderiv_fderiv_mul_affine_proj {d : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_pos : ∀ t : ℝ, 0 < fderiv ℝ (fderiv ℝ g) t 1 1) {c : ℝ} (hc : 0 < c) {α : ℝ}
    (hα : α ≠ 0) (i : Fin d) (b : ℝ) (z ζ : Fin d → ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun η : Fin d → ℝ ↦ c * g (α * η i + b))) z ζ ζ ∧
      (fderiv ℝ (fderiv ℝ (fun η : Fin d → ℝ ↦ c * g (α * η i + b))) z ζ ζ = 0 → ζ i = 0) := by
  let A : (Fin d → ℝ) →L[ℝ] ℝ := α • coordProj i
  have hgA : ContDiffOn ℝ 2 (fun y : Fin d → ℝ ↦ g (A y + b)) Set.univ :=
    (hg.comp (A.contDiff.add contDiff_const)).contDiffOn
  rw [show (fun η : Fin d → ℝ ↦ c * g (α * η i + b)) = fun η ↦ c * g (A η + b) from
      funext fun η ↦ by simp [A, coordProj, smul_eq_mul],
    fderiv_fderiv_const_mul isOpen_univ hgA c (Set.mem_univ z) ζ,
    fderiv_fderiv_comp_affine_clm A b isOpen_univ hg.contDiffOn (Set.mem_univ _) ζ,
    show fderiv ℝ (fderiv ℝ g) (A z + b) (A ζ) (A ζ) =
      (A ζ) ^ 2 * fderiv ℝ (fderiv ℝ g) (A z + b) 1 1 from by
      have hB1 := map_smul (fderiv ℝ (fderiv ℝ g) (A z + b)) (A ζ) (1 : ℝ)
      have hB2 := map_smul (fderiv ℝ (fderiv ℝ g) (A z + b) 1) (A ζ) (1 : ℝ)
      rw [smul_eq_mul, mul_one] at hB1 hB2; rw [hB1, smul_apply, hB2]; simp [smul_eq_mul]; ring]
  have hpos := hg_pos (A z + b); refine ⟨by positivity, fun hzero ↦ ?_⟩
  rcases mul_eq_zero.mp hzero with hc0 | h1
  · exact absurd hc0 hc.ne'
  · rcases mul_eq_zero.mp h1 with hsq | hp0
    exacts [by simpa [A, coordProj, hα] using sq_eq_zero_iff.mp hsq, absurd hp0 hpos.ne']

private lemma fderiv_fderiv_neg_log_cdf_sub_interval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] ℝ × ℝ) (b : ℝ × ℝ)
    {c : ℝ} (hc : 0 < c) {z : E} (hp_lt : (A z + b).2 < (A z + b).1) (ζ : E) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun η ↦ c * -Real.log (cdf (gaussianReal 0 1) (A η + b).1 -
        cdf (gaussianReal 0 1) (A η + b).2))) z ζ ζ ∧
      (fderiv ℝ (fderiv ℝ (fun η ↦ c * -Real.log (cdf (gaussianReal 0 1) (A η + b).1 -
        cdf (gaussianReal 0 1) (A η + b).2))) z ζ ζ = 0 → A ζ = 0) := by
  have hV : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  let g : ℝ × ℝ → ℝ := fun p ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)
  have hg := ProbabilityTheory.contDiffOn_neg_log_cdf_gaussianReal_sub (n := 2)
  have hgL : ContDiffOn ℝ 2 (fun η ↦ g (A η + b))
      ((fun η ↦ A η + b) ⁻¹' {p : ℝ × ℝ | p.2 < p.1}) :=
    hg.comp (A.contDiff.add contDiff_const).contDiffOn fun _ h ↦ h
  rw [fderiv_fderiv_const_mul (hV.preimage (A.continuous.add continuous_const)) hgL c hp_lt ζ,
    fderiv_fderiv_comp_affine_clm A b hV hg hp_lt ζ]
  have hpos : A ζ ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) (A z + b) (A ζ) (A ζ) := fun h ↦
    ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_sub_pos hp_lt h
  refine ⟨mul_nonneg hc.le (if h0 : A ζ = 0 then by simp [h0] else (hpos h0).le), fun hzero ↦ ?_⟩
  by_contra hAne; exact (hpos hAne).ne' ((mul_eq_zero.mp hzero).resolve_left hc.ne')

private lemma fderiv_fderiv_riemannEntropyTerm_nonneg {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    {z : Fin (riemannDim hn aVal) → ℝ} (hz : z ∈ riemannDiffOpenSet hn aVal)
    (ζ : Fin (riemannDim hn aVal) → ℝ) (k : Fin n) :
    0 ≤ fderiv ℝ (fderiv ℝ (riemannEntropyTerm hn uNode vVal aVal k)) z ζ ζ ∧
      (∀ hkd : k.val < riemannDim hn aVal,
        fderiv ℝ (fderiv ℝ (riemannEntropyTerm hn uNode vVal aVal k)) z ζ ζ = 0 →
          ζ ⟨k.val, hkd⟩ = 0) := by
  have hdu := sub_pos.mpr (hu_mono k.castSucc_lt_succ)
  by_cases ha : 0 < aVal k
  · have hw : 0 < aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) := by positivity
    have hinv : 1 / aVal k ≠ 0 := one_div_ne_zero ha.ne'
    by_cases hk0 : k.val = 0
    · by_cases hd : 0 < riemannDim hn aVal
      · rw [riemannTerm_eq_pos_zero hn uNode vVal aVal hk0 hd ha]
        have h := fderiv_fderiv_mul_affine_proj contDiff_neg_log_cdf_gaussianReal
          ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_pos hw hinv ⟨0, hd⟩
          (-vVal k / aVal k) z ζ
        exact ⟨h.1, fun _ hz0 ↦ by simpa [Fin.ext_iff, hk0] using h.2 hz0⟩
      · rw [show riemannEntropyTerm hn uNode vVal aVal k = fun _ ↦ 0 from funext fun η ↦
          riemannEntropyTerm_of_dim_zero hn uNode vVal aVal (Nat.eq_zero_of_not_pos hd) k η]
        exact ⟨by simp, fun hkd _ ↦ absurd hkd (by omega)⟩
    · by_cases hkd : k.val < riemannDim hn aVal
      · have hp_lt : (riemannIntervalCLM hn aVal hk0 hkd z + (-vVal k / aVal k,
            -vVal k / aVal k)).2 < (riemannIntervalCLM hn aVal hk0 hkd z +
            (-vVal k / aVal k, -vVal k / aVal k)).1 := by
          rw [riemannIntervalCLM_add_apply]; exact div_lt_div_of_pos_right
            (sub_lt_sub_right (riemannDiffOpenSet_gap hz hk0 hkd ha) _) ha
        rw [riemannTerm_eq_pos_interior hn uNode vVal aVal hk0 hkd ha]
        have h := fderiv_fderiv_neg_log_cdf_sub_interval (riemannIntervalCLM hn aVal hk0 hkd)
          (-vVal k / aVal k, -vVal k / aVal k) hw hp_lt ζ
        refine ⟨h.1, fun _ hzero ↦ ?_⟩
        simpa [riemannIntervalCLM, coordProj, ha.ne'] using congrArg Prod.fst (h.2 hzero)
      · rw [riemannTerm_eq_pos_last hn uNode vVal aVal hk0 hkd ha]
        exact ⟨(fderiv_fderiv_mul_affine_proj contDiff_neg_log_gaussianQ
          ProbabilityTheory.fderiv_fderiv_neg_log_gaussianQ_pos hw hinv
          ⟨k.val - 1, fin_pred_lt_riemannDim hn aVal hk0⟩ (-vVal k / aVal k) z ζ).1,
          fun hkd' _ ↦ (hkd hkd').elim⟩
  · have ha' : aVal k ≤ 0 := not_lt.mp ha
    rw [riemannTerm_eq_nonpos hn uNode vVal aVal ha']
    have hcoeff : 0 < (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) := by positivity
    have hres := fderiv_fderiv_mul_affine_proj (g := fun u : ℝ ↦ u ^ 2) (contDiff_id.pow 2)
      (fun t ↦ by rw [fderiv_fderiv_sq_one_one]; norm_num) hcoeff one_ne_zero
      ⟨k.val, fin_lt_riemannDim_of_nonpos hn ha'⟩ (-vVal k) z ζ
    exact ⟨hres.1, fun _ ↦ hres.2⟩

/-- **Proposition 2 (`\label{pro2}`, Hessian positive-definiteness `\label{form}`)**: for every
`z ∈ riemannDiffOpenSet` and every nonzero `ζ : Fin d → ℝ`, the Hessian quadratic form
`D² E(z)(ζ, ζ)` is strictly positive. -/
theorem fderiv_fderiv_riemannEntropy_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {z : Fin (riemannDim hn aVal) → ℝ} (hz : z ∈ riemannDiffOpenSet hn aVal)
    {ζ : Fin (riemannDim hn aVal) → ℝ} (hζ : ζ ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (riemannEntropy hn uNode vVal aVal)) z ζ ζ := by
  rw [show fderiv ℝ (fderiv ℝ (riemannEntropy hn uNode vVal aVal)) z ζ ζ =
      ∑ k : Fin n, fderiv ℝ (fderiv ℝ (riemannEntropyTerm hn uNode vVal aVal k)) z ζ ζ from
    fderiv_fderiv_sum Finset.univ (isOpen_riemannDiffOpenSet hn aVal)
      (fun k _ ↦ contDiffOn_riemannEntropyTerm hn uNode vVal aVal k 2) hz ζ]
  have hnn : ∀ k, 0 ≤ fderiv ℝ (fderiv ℝ (riemannEntropyTerm hn uNode vVal aVal k)) z ζ ζ :=
    fun k ↦ (fderiv_fderiv_riemannEntropyTerm_nonneg hu_mono vVal aVal hz ζ k).1
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hnn k) (fun hzero ↦ hζ ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hzero.symm
  ext i; exact (fderiv_fderiv_riemannEntropyTerm_nonneg hu_mono vVal aVal hz ζ
    ⟨i.val, i.isLt.trans_le (riemannDim_le hn aVal)⟩).2 i.isLt (hall _ (Finset.mem_univ _))

/-- Strict convexity of `riemannEntropy` on `riemannDiffOpenSet`. -/
theorem strictConvexOn_riemannEntropy_diffOpenSet {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} :
    StrictConvexOn ℝ (riemannDiffOpenSet hn aVal) (riemannEntropy hn uNode vVal aVal) :=
  Convex.strictConvexOn_of_hessian_pos (isOpen_riemannDiffOpenSet hn aVal)
    (convex_riemannDiffOpenSet hn aVal) (contDiffOn_riemannEntropy hn uNode vVal aVal 2)
    fun _ hz _ hζ ↦ fderiv_fderiv_riemannEntropy_pos hu_mono vVal hz hζ

/-- **Proposition 2 (`\label{pro2}`, strict convexity)**: `riemannEntropy` is strictly convex on
the admissible cone `riemannCone` (`Ω`). -/
theorem strictConvexOn_riemannEntropy {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ) :
    StrictConvexOn ℝ (riemannCone hn aVal) (riemannEntropy hn uNode vVal aVal) :=
  (strictConvexOn_riemannEntropy_diffOpenSet hu_mono vVal).subset
    (riemannCone_subset_riemannDiffOpenSet hn aVal) (convex_riemannCone hn aVal)

/-- Existence and uniqueness of the global minimum of `riemannEntropy` on `riemannCone` (`Ω`),
combining Proposition 1 (sublevel compactness) and Proposition 2 (strict convexity). -/
theorem existsUnique_isMinOn_riemannEntropy {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) :
    ∃! ξ₀ ∈ riemannCone hn aVal,
      IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ₀ := by
  obtain ⟨ξ_ref, hξ_ref⟩ := riemannCone_nonempty hn aVal
  let c : ℝ := riemannEntropy hn uNode vVal aVal ξ_ref
  obtain ⟨ξ₀, ⟨hξ₀_cone, _⟩, hξ₀_min⟩ :=
    (isCompact_riemannEntropy_sublevel hu_mono vVal ha_nonneg c).exists_isMinOn
      ⟨ξ_ref, hξ_ref, le_rfl⟩ ((continuousOn_riemannEntropy hn uNode vVal aVal).mono fun _ h ↦ h.1)
  have hmin : IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ₀ := fun ξ hξ ↦
    if hEc : riemannEntropy hn uNode vVal aVal ξ ≤ c then hξ₀_min ⟨hξ, hEc⟩
    else (hξ₀_min ⟨hξ_ref, le_rfl⟩).trans (lt_of_not_ge hEc).le
  exact ⟨ξ₀, ⟨hξ₀_cone, hmin⟩, fun η ⟨hη_cone, hη_min⟩ ↦
    (strictConvexOn_riemannEntropy hu_mono vVal aVal).eq_of_isMinOn hη_min hmin hη_cone hξ₀_cone⟩

/-- Unique global minimizer `ξ₀ ∈ riemannCone hn aVal` of `riemannEntropy`. -/
def riemannEntropyMinimizer {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) : Fin (riemannDim hn aVal) → ℝ :=
  Classical.epsilon fun ξ ↦
    ξ ∈ riemannCone hn aVal ∧ IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ

/-- Defining formula for `riemannEntropyMinimizer`. -/
theorem riemannEntropyMinimizer_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) :
    riemannEntropyMinimizer hn uNode vVal aVal =
      Classical.epsilon fun ξ ↦
        ξ ∈ riemannCone hn aVal ∧
          IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ := by
  rw [riemannEntropyMinimizer]

private lemma riemannEntropyMinimizer_spec {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) :
    riemannEntropyMinimizer hn uNode vVal aVal ∈ riemannCone hn aVal ∧
      IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal)
        (riemannEntropyMinimizer hn uNode vVal aVal) := by
  obtain ⟨ξ₀, hξ₀, _⟩ := existsUnique_isMinOn_riemannEntropy hu_mono vVal ha_nonneg
  rw [riemannEntropyMinimizer_def]
  exact Classical.epsilon_spec (p := fun ξ ↦ ξ ∈ riemannCone hn aVal ∧
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ) ⟨ξ₀, hξ₀⟩

/-- The minimizer `riemannEntropyMinimizer` belongs to `riemannCone` (`Ω`). -/
theorem riemannEntropyMinimizer_mem_riemannCone {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) :
    riemannEntropyMinimizer hn uNode vVal aVal ∈ riemannCone hn aVal :=
  (riemannEntropyMinimizer_spec hu_mono vVal ha_nonneg).1

/-- `riemannEntropyMinimizer` is a global minimizer of `riemannEntropy` on `riemannCone` (`Ω`). -/
theorem isMinOn_riemannEntropyMinimizer {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) :
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal)
      (riemannEntropyMinimizer hn uNode vVal aVal) :=
  (riemannEntropyMinimizer_spec hu_mono vVal ha_nonneg).2

/-- Any global minimizer of `riemannEntropy` on `riemannCone` equals `riemannEntropyMinimizer`. -/
theorem riemannEntropyMinimizer_eq_of_isMinOn {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal)
    (hmin : IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ) :
    ξ = riemannEntropyMinimizer hn uNode vVal aVal :=
  (strictConvexOn_riemannEntropy hu_mono vVal aVal).eq_of_isMinOn hmin
    (isMinOn_riemannEntropyMinimizer hu_mono vVal ha_nonneg) hξ
    (riemannEntropyMinimizer_mem_riemannCone hu_mono vVal ha_nonneg)

/-- Convex first-order optimality on `riemannCone`: if `ξ ∈ riemannCone` satisfies
`0 ≤ fderiv ℝ E ξ (η - ξ)` for all `η ∈ riemannCone`, then `ξ` minimizes `E` on `riemannCone`. -/
theorem isMinOn_riemannEntropy_of_fderiv_nonneg {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    (hgrad : ∀ η ∈ riemannCone hn aVal,
      0 ≤ fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ (η - ξ)) :
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ := by
  intro η hη
  have hseg := (convex_riemannDiffOpenSet hn aVal).segment_subset
    (riemannCone_subset_riemannDiffOpenSet hn aVal hξ)
    (riemannCone_subset_riemannDiffOpenSet hn aVal hη)
  have hrem := Convex.quadratic_le_taylorRemainder_of_segment (isOpen_riemannDiffOpenSet hn aVal)
    (contDiffOn_riemannEntropy hn uNode vVal aVal 2) hseg (c := 0) fun z hz ↦ by
    by_cases hne : η - ξ = 0
    exacts [by simp [hne], by simpa only [zero_mul] using
      (fderiv_fderiv_riemannEntropy_pos hu_mono vVal (hseg hz) hne).le]
  rw [Convex.taylorRemainder_def, zero_div, zero_mul] at hrem
  exact sub_nonneg.mp (by simpa only [sub_add_cancel] using add_nonneg hrem (hgrad η hη))

/-- Any critical point `ξ ∈ riemannCone` (`fderiv ℝ E ξ = 0`) equals `riemannEntropyMinimizer`. -/
theorem eq_riemannEntropyMinimizer_of_fderiv_eq_zero {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} (ha_nonneg : ∀ k, 0 ≤ aVal k) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal)
    (hfderiv : fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ = 0) :
    ξ = riemannEntropyMinimizer hn uNode vVal aVal :=
  riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal ha_nonneg hξ
    (isMinOn_riemannEntropy_of_fderiv_nonneg hu_mono vVal hξ fun η _ ↦ by simp [hfderiv])

/-- If `riemannEntropyMinimizer` lies in the interior `riemannOpenCone` (`Int Ω`), then it is a
critical point (`fderiv ℝ E ξ₀ = 0`). -/
theorem fderiv_riemannEntropy_minimizer_eq_zero_of_mem_openCone {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} (ha_nonneg : ∀ k, 0 ≤ aVal k)
    (hopen : riemannEntropyMinimizer hn uNode vVal aVal ∈ riemannOpenCone hn aVal) :
    fderiv ℝ (riemannEntropy hn uNode vVal aVal)
      (riemannEntropyMinimizer hn uNode vVal aVal) = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.eventually_of_mem
    ((isOpen_riemannOpenCone hn aVal).mem_nhds hopen) fun _ hη ↦
      isMinOn_riemannEntropyMinimizer hu_mono vVal ha_nonneg
        (riemannOpenCone_subset_riemannCone hn aVal hη))

/-- On `riemannOpenCone` (`Int Ω`), critical points of `riemannEntropy` coincide with
`riemannEntropyMinimizer`. -/
theorem fderiv_riemannEntropy_eq_zero_iff_eq_minimizer_of_mem_openCone {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} (ha_nonneg : ∀ k, 0 ≤ aVal k) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannOpenCone hn aVal) :
    fderiv ℝ (riemannEntropy hn uNode vVal aVal) ξ = 0 ↔
      ξ = riemannEntropyMinimizer hn uNode vVal aVal :=
  ⟨fun h0 ↦ eq_riemannEntropyMinimizer_of_fderiv_eq_zero hu_mono vVal ha_nonneg
      (riemannOpenCone_subset_riemannCone hn aVal hξ) h0,
   fun heq ↦ heq ▸ fderiv_riemannEntropy_minimizer_eq_zero_of_mem_openCone hu_mono vVal ha_nonneg
     (heq ▸ hξ)⟩

end StrictConvexityAndMinimizer

end Papers.arxiv_2301_13292
