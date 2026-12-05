module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2301_12409.ConjugacyConstruction
public import Papers.arxiv_2301_12409.SkewEntropy

import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.LocalLimitTheorem

/-!
# Counterexample on Polynomial Multiple Convergence Without Commutativity

Formalization of Lemma 2.8, the leading-coefficient sign reduction (Section 2.3), the Main
Theorem (Parts 1 and 2), and Remark 1.1(1)–(2) in Huang, Shao, and Ye (`arXiv:2301.12409`).

## Main declarations

- `Papers.arxiv_2301_12409.measEquivNatPow`, `Papers.arxiv_2301_12409.measEquivZPow`:
  natural and integer iterates of a measurable automorphism, supporting the leading-coefficient
  sign reduction `T ↦ T⁻¹`.
- `Papers.arxiv_2301_12409.targetBaseSet`, `Papers.arxiv_2301_12409.targetZeroCyl`,
  `Papers.arxiv_2301_12409.inter_targetSet_eq_of_mem`,
  `Papers.arxiv_2301_12409.inter_targetSet_eq_of_notMem`,
  `Papers.arxiv_2301_12409.measureReal_inter_targetSet_of_mem`,
  `Papers.arxiv_2301_12409.measureReal_inter_targetSet_of_notMem`:
  Lemma 2.8 (`\label{lem-3}` / `\label{prelastequ}`), computing
  `μ(A₁ ∩ T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂)` as `0` for `n ∈ F` and `(1/2) m(B)` for `n ∉ F`.
- `Papers.arxiv_2301_12409.multipleErgodicTermLp`,
  `Papers.arxiv_2301_12409.multipleErgodicAvgLp`,
  `Papers.arxiv_2301_12409.multipleErgodicAvgLp_ae_eq`:
  `L²(X, μ)` representation of the bilinear multiple ergodic averages
  `(1 / N) ∑_{n = 0}^{N - 1} 1_{A₂}(T^{h₁(n)} x) 1_{A₂}(S^{h₂(n)} x)`.
- `Papers.arxiv_2301_12409.exists_counterexample_measure_pattern_sequences`,
  `Papers.arxiv_2301_12409.exists_counterexample_nonconvergent_sequences`:
  Remark 1.1(1) generalizing the Main Theorem to arbitrary sequences `h₁, h₂ : ℕ → ℤ` with
  reciprocal-square-root difference summability.
- `Papers.arxiv_2301_12409.exists_counterexample_measure_pattern_poly`,
  `Papers.arxiv_2301_12409.exists_counterexample_nonconvergent_poly`:
  Main Theorem (Parts 1 and 2), producing ergodic zero-entropy transformations
  `T, S` on `(𝕋 × Σ, m × ν)` with prescribed triple-intersection correlations and `L²`
  non-convergence for any polynomials `p₁, p₂ ∈ ℤ[t]` of degree `≥ 5`.
- `Papers.arxiv_2301_12409.exists_counterexample_nonconvergent_floor_rpow`:
  Remark 1.1(2) establishing `L²` non-convergence for fractional power sequences
  `⌊n^a⌋, ⌊n^b⌋` (`a, b > 4`).

## Source correspondence

`main.tex`:
- Section 2.3 (`\label{sub-assumption}`, lines 308–340): `measEquivZPow_symm_neg`,
  `exists_counterexample_measure_pattern_poly`.
- Lemma 2.8 (`\label{lem-3}`, lines 866–915):
  `inter_targetSet_eq_of_mem`, `inter_targetSet_eq_of_notMem`,
  `measureReal_inter_targetSet_of_mem`, `measureReal_inter_targetSet_of_notMem`.
- Main Theorem (`\label{abcd}`, lines 200–216 and 917–933):
  `exists_counterexample_measure_pattern_poly`, `exists_counterexample_nonconvergent_poly`.
- Remark 1.1(1)–(2) (`\label{remark11}`, lines 220–234):
  `exists_counterexample_measure_pattern_sequences`,
  `exists_counterexample_nonconvergent_sequences`,
  `exists_counterexample_nonconvergent_floor_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2301_12409

section IntegerIterates

/-- Natural iterate `e^n : α ≃ᵐ α` of a measurable automorphism. -/
def measEquivNatPow {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) : ℕ → α ≃ᵐ α
  | 0 => MeasurableEquiv.refl α
  | n + 1 => e.trans (measEquivNatPow e n)

@[simp, grind =]
lemma measEquivNatPow_coe {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (n : ℕ) :
    (measEquivNatPow e n : α → α) = e^[n] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    ext x
    simp [measEquivNatPow, ih, Function.iterate_succ_apply]

lemma measEquivNatPow_symm {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (n : ℕ) :
    (measEquivNatPow e n).symm = measEquivNatPow e.symm n := by
  ext x
  rw [MeasurableEquiv.symm_apply_eq, measEquivNatPow_coe, measEquivNatPow_coe]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply, ← ih]

lemma MeasurePreserving.measEquivNatPow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) (n : ℕ) :
    MeasurePreserving (measEquivNatPow e n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ k ih => exact he.trans ih

/-- Integer iterate `e^k : α ≃ᵐ α` of a measurable automorphism for `k : ℤ`. -/
def measEquivZPow {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (k : ℤ) : α ≃ᵐ α :=
  if 0 ≤ k then measEquivNatPow e k.toNat else measEquivNatPow e.symm (-k).toNat

lemma measEquivZPow_ofNat {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (n : ℕ) :
    measEquivZPow e (n : ℤ) = measEquivNatPow e n := by
  have h0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp [measEquivZPow, h0]

lemma measEquivZPow_ofNat_coe {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (n : ℕ) :
    (measEquivZPow e (n : ℤ) : α → α) = e^[n] := by
  rw [measEquivZPow_ofNat, measEquivNatPow_coe]

lemma measEquivZPow_neg {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (k : ℤ) :
    measEquivZPow e (-k) = (measEquivZPow e k).symm := by
  dsimp only [measEquivZPow]
  split_ifs with h1 h2 h2
  · have hk0 : k = 0 := by omega
    subst hk0
    rfl
  · rw [← measEquivNatPow_symm, MeasurableEquiv.symm_symm]
  · have hnn : (- -k).toNat = k.toNat := by omega
    rw [hnn, measEquivNatPow_symm]
  · omega

lemma measEquivZPow_symm {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (k : ℤ) :
    measEquivZPow e.symm k = measEquivZPow e (-k) := by
  dsimp only [measEquivZPow]
  split_ifs with h1 h2 h2
  · have hk0 : k = 0 := by omega
    subst hk0
    rfl
  · congr 1
    omega
  · rw [MeasurableEquiv.symm_symm]
  · omega

/-- Section 2.3 sign-reduction identity: `(e⁻¹)^(-k) = e^k`. -/
lemma measEquivZPow_symm_neg {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) (k : ℤ) :
    measEquivZPow e.symm (-k) = measEquivZPow e k := by
  rw [measEquivZPow_symm, neg_neg]

lemma MeasurePreserving.measEquivZPow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) (k : ℤ) :
    MeasurePreserving (measEquivZPow e k) μ μ := by
  rw [Papers.arxiv_2301_12409.measEquivZPow]
  split_ifs
  · exact MeasurePreserving.measEquivNatPow he _
  · exact MeasurePreserving.measEquivNatPow he.symm _

private def applySignAut (ε : Bool) (e : PhaseSpace ≃ᵐ PhaseSpace) :
    PhaseSpace ≃ᵐ PhaseSpace :=
  if ε then e else e.symm

private lemma measEquivZPow_applySignAut (ε : Bool) (e : PhaseSpace ≃ᵐ PhaseSpace) (k : ℤ) :
    measEquivZPow (applySignAut ε e) (if ε then k else -k) = measEquivZPow e k := by
  dsimp only [applySignAut]
  split_ifs
  · rfl
  · rw [measEquivZPow_symm_neg]

end IntegerIterates

section TripleIntersection

/-- First target set `A₁ = B × Σ ⊆ PhaseSpace`. -/
def targetBaseSet (B : Set Circle) : Set PhaseSpace :=
  B ×ˢ (Set.univ : Set ShiftSpace)

/-- Second target set `A₂ = 𝕋 × [0]_0 ⊆ PhaseSpace`. -/
def targetZeroCyl : Set PhaseSpace :=
  (Set.univ : Set Circle) ×ˢ coordZeroSet 0

lemma measurableSet_targetBaseSet {B : Set Circle} (hB : MeasurableSet B) :
    MeasurableSet (targetBaseSet B) :=
  hB.prod MeasurableSet.univ

lemma measurableSet_targetZeroCyl : MeasurableSet targetZeroCyl :=
  MeasurableSet.univ.prod (measurableSet_coordZeroSet 0)

private lemma mem_tripleTarget_iff (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) [DecidablePred (· ∈ F)]
    (M : ℕ) (hpos : ∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n)
    (horb : ∀ y ∈ B, IsDistinctNonzeroTail g α h₁ M y ∧ IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (p : PhaseSpace) :
    p ∈ targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ∩
        measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl ↔
      p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0 ∧
        (if n ∈ F then 1 - p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1)
         else p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1)) = 0 := by
  classical
  rcases p with ⟨y, ω⟩
  obtain ⟨hh₁_pos, hh₂_pos⟩ := hpos n hn
  have hh₁_z : h₁ n = ((h₁ n).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hh₂_z : h₂ n = ((h₂ n).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hT_pre : (y, ω) ∈ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ↔
      ω (birkhoffSum (· + α) g (h₁ n).toNat y) = 0 := by
    rw [Set.mem_preimage]
    conv_lhs => rw [hh₁_z]
    rw [measEquivZPow_ofNat_coe, skewMap_iterate_apply]
    simp only [targetZeroCyl, Set.mem_prod, Set.mem_univ, true_and, mem_coordZeroSet_iff,
      shiftPow_apply, zero_add]
  have hS_pre : (y, ω) ∈
      measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl ↔
      ((perturbedSkewMap B hB hg α h₁ h₂ F M)^[(h₂ n).toNat] (y, ω)).2 0 = 0 := by
    rw [Set.mem_preimage]
    conv_lhs => rw [hh₂_z]
    rw [measEquivZPow_ofNat_coe]
    simp only [targetZeroCyl, Set.mem_prod, Set.mem_univ, true_and, mem_coordZeroSet_iff]
  simp only [Set.mem_inter_iff, targetBaseSet, Set.mem_prod, Set.mem_univ, and_true, hT_pre,
    hS_pre]
  refine ⟨fun ⟨⟨hyB, hT0⟩, hS0⟩ ↦ ?_, fun ⟨hyB, hT0, hS0⟩ ↦ ?_⟩
  · obtain ⟨hy₁, hy₂⟩ := horb y hyB
    rw [perturbedSkewMap_iterate_apply] at hS0
    have hcoord0 : (psiPerm B g α h₁ h₂ F M y ω) (birkhoffSum (· + α) g (h₂ n).toNat y) = 0 := by
      split_ifs at hS0 with hyShift
      · simpa [psiPerm_symm_zero_apply hyShift (horb _ hyShift).1] using hS0
      · simpa using hS0
    rw [psiPerm_apply_orbit hyB hy₁ hy₂ hn] at hcoord0
    exact ⟨hyB, hT0, by convert hcoord0⟩
  · obtain ⟨hy₁, hy₂⟩ := horb y hyB
    refine ⟨⟨hyB, hT0⟩, ?_⟩
    rw [perturbedSkewMap_iterate_apply]
    have hcoord0 : (psiPerm B g α h₁ h₂ F M y ω) (birkhoffSum (· + α) g (h₂ n).toNat y) = 0 := by
      rw [psiPerm_apply_orbit hyB hy₁ hy₂ hn]
      convert hS0
    split_ifs with hyShift
    · simpa [psiPerm_symm_zero_apply hyShift (horb _ hyShift).1] using hcoord0
    · simpa using hcoord0

/-- **Lemma 2.8 (`\label{lem-3}`, case `n ∈ F`)**: for `n ≥ M` with `n ∈ F`, the triple
intersection `A₁ ∩ T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂` is empty. -/
theorem inter_targetSet_eq_of_mem (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    (hpos : ∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n)
    (horb : ∀ y ∈ B, IsDistinctNonzeroTail g α h₁ M y ∧ IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (hnF : n ∈ F) :
    targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ∩
        measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl = ∅ := by
  classical
  ext p
  rw [mem_tripleTarget_iff B hB hg α h₁ h₂ F M hpos horb hn]
  simp only [hnF, ↓reduceIte, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h0 h1
  rcases p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) with ⟨_ | _ | _, hlt⟩ <;>
    simp only [Fin.ext_iff, Fin.val_zero] at h0 h1 <;> omega

/-- **Lemma 2.8 (`\label{lem-3}`, case `n ∉ F`)**: for `n ≥ M` with `n ∉ F`, the triple
intersection equals `⋃ y ∈ B, {y} × [0]_{g_{h₁(n)}(y)}`. -/
theorem inter_targetSet_eq_of_notMem (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    (hpos : ∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n)
    (horb : ∀ y ∈ B, IsDistinctNonzeroTail g α h₁ M y ∧ IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (hnF : n ∉ F) :
    targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ∩
        measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl =
      {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0} := by
  classical
  ext p
  rw [mem_tripleTarget_iff B hB hg α h₁ h₂ F M hpos horb hn]
  simp [hnF]

/-- **Lemma 2.8 (`\label{lem-3}`, measure when `n ∈ F`)**:
`μ(A₁ ∩ T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂) = 0`. -/
theorem measureReal_inter_targetSet_of_mem (B : Set Circle) (hB : MeasurableSet B) {g : Circle → ℤ}
    (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    (hpos : ∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n)
    (horb : ∀ y ∈ B, IsDistinctNonzeroTail g α h₁ M y ∧ IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (hnF : n ∈ F) :
    phaseMeas.real (targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ∩
        measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl) = 0 := by
  rw [inter_targetSet_eq_of_mem B hB hg α h₁ h₂ F M hpos horb hn hnF, measureReal_empty]

/-- **Lemma 2.8 (`\label{lem-3}` / `\label{lastequ}`, measure when `n ∉ F`)**:
`μ(A₁ ∩ T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂) = (1 / 2) m(B)`. -/
theorem measureReal_inter_targetSet_of_notMem (B : Set Circle) (hB : MeasurableSet B)
    {g : Circle → ℤ} (hg : Measurable g) (α : Circle) (h₁ h₂ : ℕ → ℤ) (F : Set ℕ) (M : ℕ)
    (hpos : ∀ n ≥ M, 1 ≤ h₁ n ∧ 1 ≤ h₂ n)
    (horb : ∀ y ∈ B, IsDistinctNonzeroTail g α h₁ M y ∧ IsDistinctNonzeroTail g α h₂ M y)
    {n : ℕ} (hn : M ≤ n) (hnF : n ∉ F) :
    phaseMeas.real (targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl ∩
        measEquivZPow (perturbedSkewMap B hB hg α h₁ h₂ F M) (h₂ n) ⁻¹' targetZeroCyl) =
      (1 / 2 : ℝ) * circleMeas.real B := by
  rw [inter_targetSet_eq_of_notMem B hB hg α h₁ h₂ F M hpos horb hn hnF]
  have hmeas : MeasurableSet
      {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0} := by
    have heq : {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0} =
        targetBaseSet B ∩ measEquivZPow (skewMap α hg) (h₁ n) ⁻¹' targetZeroCyl := by
      ext ⟨y, ω⟩
      obtain ⟨hh₁_pos, _⟩ := hpos n hn
      have hh₁_z : h₁ n = ((h₁ n).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, targetBaseSet, Set.mem_prod, Set.mem_univ,
        and_true, Set.mem_preimage]
      conv_rhs => rw [hh₁_z]
      rw [measEquivZPow_ofNat_coe, skewMap_iterate_apply]
      simp only [targetZeroCyl, Set.mem_prod, Set.mem_univ, true_and, mem_coordZeroSet_iff,
        shiftPow_apply, zero_add]
    rw [heq]
    exact (measurableSet_targetBaseSet hB).inter
      (measurableSet_targetZeroCyl.preimage (measEquivZPow (skewMap α hg) (h₁ n)).measurable)
  rw [phaseMeas_def, Measure.real, Measure.prod_apply hmeas]
  have hfib : ∀ y : Circle,
      shiftMeas (Prod.mk y ⁻¹'
        {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0}) =
        B.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ B
    · have hpre : Prod.mk y ⁻¹'
          {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0} =
          coordZeroSet (birkhoffSum (· + α) g (h₁ n).toNat y) := by
        ext ω; simp [hy, mem_coordZeroSet_iff]
      rw [hpre, shiftMeas_coordZeroSet, Set.indicator_of_mem hy]
    · have hpre : Prod.mk y ⁻¹'
          {p : PhaseSpace | p.1 ∈ B ∧ p.2 (birkhoffSum (· + α) g (h₁ n).toNat p.1) = 0} = ∅ := by
        ext ω; simp [hy]
      rw [hpre, measure_empty, Set.indicator_of_notMem hy]
  simp_rw [hfib]
  rw [lintegral_indicator_const hB, mul_comm, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp [Measure.real, mul_comm]

end TripleIntersection

section NonConvergenceInL2

/-- The `n`-th summand `1_{A₂}(T^{h₁(n)} x) 1_{A₂}(S^{h₂(n)} x)` represented in `L²(PhaseSpace, μ)`
as the indicator of `T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂`. -/
noncomputable def multipleErgodicTermLp (T S : PhaseSpace ≃ᵐ PhaseSpace)
    (h₁ h₂ : ℕ → ℤ) {A₂ : Set PhaseSpace} (hA₂ : MeasurableSet A₂) (n : ℕ) :
    Lp ℝ 2 phaseMeas :=
  indicatorConstLp 2
    ((hA₂.preimage (measEquivZPow T (h₁ n)).measurable).inter
      (hA₂.preimage (measEquivZPow S (h₂ n)).measurable))
    (measure_ne_top phaseMeas _) (1 : ℝ)

lemma multipleErgodicTermLp_ae_eq (T S : PhaseSpace ≃ᵐ PhaseSpace)
    (h₁ h₂ : ℕ → ℤ) {A₂ : Set PhaseSpace} (hA₂ : MeasurableSet A₂) (n : ℕ) :
    (multipleErgodicTermLp T S h₁ h₂ hA₂ n : PhaseSpace → ℝ) =ᵐ[phaseMeas]
      fun x ↦ A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow T (h₁ n) x) *
        A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow S (h₂ n) x) := by
  have hcoe : (multipleErgodicTermLp T S h₁ h₂ hA₂ n : PhaseSpace → ℝ) =ᵐ[phaseMeas]
      (measEquivZPow T (h₁ n) ⁻¹' A₂ ∩ measEquivZPow S (h₂ n) ⁻¹' A₂).indicator
        (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hcoe] with x hx
  rw [hx]
  by_cases h1 : measEquivZPow T (h₁ n) x ∈ A₂ <;> by_cases h2 : measEquivZPow S (h₂ n) x ∈ A₂ <;>
    simp [h1, h2]

/-- Multiple ergodic average `(1 / N) ∑_{n = 0}^{N - 1} 1_{A₂}(T^{h₁(n)} x) 1_{A₂}(S^{h₂(n)} x)`
in `L²(PhaseSpace, μ)`. -/
noncomputable def multipleErgodicAvgLp (T S : PhaseSpace ≃ᵐ PhaseSpace)
    (h₁ h₂ : ℕ → ℤ) {A₂ : Set PhaseSpace} (hA₂ : MeasurableSet A₂) (N : ℕ) :
    Lp ℝ 2 phaseMeas :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, multipleErgodicTermLp T S h₁ h₂ hA₂ n

lemma multipleErgodicAvgLp_ae_eq (T S : PhaseSpace ≃ᵐ PhaseSpace)
    (h₁ h₂ : ℕ → ℤ) {A₂ : Set PhaseSpace} (hA₂ : MeasurableSet A₂) (N : ℕ) :
    (multipleErgodicAvgLp T S h₁ h₂ hA₂ N : PhaseSpace → ℝ) =ᵐ[phaseMeas]
      fun x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow T (h₁ n) x) *
          A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow S (h₂ n) x) := by
  have hsum : (↑(∑ n ∈ Finset.range N, multipleErgodicTermLp T S h₁ h₂ hA₂ n) : PhaseSpace → ℝ)
      =ᵐ[phaseMeas] fun x ↦ ∑ n ∈ Finset.range N,
        A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow T (h₁ n) x) *
          A₂.indicator (1 : PhaseSpace → ℝ) (measEquivZPow S (h₂ n) x) := by
    induction Finset.range N using Finset.induction_on with
    | empty =>
      filter_upwards with x
      simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (multipleErgodicTermLp T S h₁ h₂ hA₂ a)
        (∑ n ∈ s, multipleErgodicTermLp T S h₁ h₂ hA₂ n),
        multipleErgodicTermLp_ae_eq T S h₁ h₂ hA₂ a, ih] with x hadd ha_eq hs_eq
      change ((multipleErgodicTermLp T S h₁ h₂ hA₂ a +
        ∑ n ∈ s, multipleErgodicTermLp T S h₁ h₂ hA₂ n : Lp ℝ 2 phaseMeas) : PhaseSpace → ℝ) x = _
      rw [hadd, Pi.add_apply, ha_eq, hs_eq, Finset.sum_insert ha]
  filter_upwards [Lp.coeFn_smul (N : ℝ)⁻¹
    (∑ n ∈ Finset.range N, multipleErgodicTermLp T S h₁ h₂ hA₂ n), hsum] with x hsmul hsum_x
  change (((N : ℝ)⁻¹ • ∑ n ∈ Finset.range N,
    multipleErgodicTermLp T S h₁ h₂ hA₂ n : Lp ℝ 2 phaseMeas) : PhaseSpace → ℝ) x = _
  rw [hsmul, Pi.smul_apply, hsum_x, smul_eq_mul]

private lemma inner_indicatorConstLp_multipleErgodicTermLp
    {A₁ A₂ : Set PhaseSpace} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (T S : PhaseSpace ≃ᵐ PhaseSpace) (h₁ h₂ : ℕ → ℤ) (n : ℕ) :
    ⟪indicatorConstLp 2 hA₁ (measure_ne_top phaseMeas A₁) (1 : ℝ),
        multipleErgodicTermLp T S h₁ h₂ hA₂ n⟫_ℝ =
      phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
        measEquivZPow S (h₂ n) ⁻¹' A₂) := by
  rw [L2.inner_def]
  have hae : (fun x : PhaseSpace ↦
      ⟪(indicatorConstLp 2 hA₁ (measure_ne_top phaseMeas A₁) (1 : ℝ)) x,
        (multipleErgodicTermLp T S h₁ h₂ hA₂ n) x⟫_ℝ) =ᵐ[phaseMeas]
      (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩ measEquivZPow S (h₂ n) ⁻¹' A₂).indicator
        (fun _ ↦ (1 : ℝ)) := by
    have h1_ae : (indicatorConstLp 2 hA₁ (measure_ne_top phaseMeas A₁) (1 : ℝ) :
        PhaseSpace → ℝ) =ᵐ[phaseMeas] A₁.indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have h2_ae : (multipleErgodicTermLp T S h₁ h₂ hA₂ n : PhaseSpace → ℝ) =ᵐ[phaseMeas]
        (measEquivZPow T (h₁ n) ⁻¹' A₂ ∩ measEquivZPow S (h₂ n) ⁻¹' A₂).indicator
          (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h1_ae, h2_ae] with x hx1 hx2
    rw [hx1, hx2]
    by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ measEquivZPow T (h₁ n) ⁻¹' A₂ <;>
      by_cases h3 : x ∈ measEquivZPow S (h₂ n) ⁻¹' A₂ <;> simp [h1, h2, h3]
  rw [integral_congr_ae hae]
  exact integral_indicator_one ((hA₁.inter (hA₂.preimage (measEquivZPow T (h₁ n)).measurable)).inter
    (hA₂.preimage (measEquivZPow S (h₂ n)).measurable))

/-- Explicit subset `F ⊆ ℕ` with dyadic blocks `[2^(2k), 2^(2k+1))`, whose complement has no
asymptotic density. -/
def oscillatingDensitySet : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 2 ^ (2 * k) ≤ n ∧ n < 2 ^ (2 * k + 1)}

private lemma notMem_oscillatingDensitySet_of_Ico {k n : ℕ}
    (hlo : 2 ^ (2 * k + 1) ≤ n) (hhi : n < 2 ^ (2 * k + 2)) :
    n ∉ oscillatingDensitySet := by
  rintro ⟨j, hj1, hj2⟩
  rcases le_or_gt j k with hjk | hjk
  · have hpow : 2 ^ (2 * j + 1) ≤ 2 ^ (2 * k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hpow : 2 ^ (2 * k + 2) ≤ 2 ^ (2 * j) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma mem_oscillatingDensitySet_of_Ico {k n : ℕ}
    (hlo : 2 ^ (2 * k) ≤ n) (hhi : n < 2 ^ (2 * k + 1)) :
    n ∈ oscillatingDensitySet :=
  ⟨k, hlo, hhi⟩

private lemma not_convergent_cesaro_notMem_oscillatingDensitySet
    [DecidablePred (· ∈ oscillatingDensitySet)] (M : ℕ) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦
      (((Finset.Ico M N).filter (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  classical
  rintro ⟨L, hL⟩
  let r : ℕ → ℝ := fun N ↦
    (((Finset.Ico M N).filter (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) / (N : ℝ)
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ 2 ^ m) atTop atTop :=
    (pow_right_strictMono₀ (by omega : 1 < 2)).tendsto_atTop
  have hsub1 : Tendsto (fun k : ℕ ↦ r (2 ^ (2 * k + 1))) atTop (𝓝 L) :=
    hL.comp (hpow_tendsto.comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩))
  have hsub2 : Tendsto (fun k : ℕ ↦ r (2 ^ (2 * k + 2))) atTop (𝓝 L) :=
    hL.comp (hpow_tendsto.comp
      (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩))
  have hle_half : ∀ k : ℕ, r (2 ^ (2 * k + 1)) ≤ 1 / 2 := by
    intro k
    have hsub : (Finset.Ico M (2 ^ (2 * k + 1))).filter (fun n ↦ n ∉ oscillatingDensitySet) ⊆
        Finset.range (2 ^ (2 * k)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
      by_contra hge
      exact hn.2 (mem_oscillatingDensitySet_of_Ico (not_lt.mp hge) hn.1.2)
    have hcard : ((Finset.Ico M (2 ^ (2 * k + 1))).filter
        (fun n ↦ n ∉ oscillatingDensitySet)).card ≤ 2 ^ (2 * k) :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hcard_r : (((Finset.Ico M (2 ^ (2 * k + 1))).filter
        (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
    calc r (2 ^ (2 * k + 1))
        ≤ ((2 ^ (2 * k) : ℕ) : ℝ) / ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
          dsimp only [r]
          exact div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = ((2 ^ (2 * k) : ℕ) : ℝ) / (2 * ((2 ^ (2 * k) : ℕ) : ℝ)) := by
          rw [pow_succ' 2 (2 * k)]; push_cast; ring
      _ = 1 / 2 := by
          field_simp [hpos.ne']
  have hge_five_eighths : ∀ j : ℕ, M ≤ 2 ^ (2 * j + 1) →
      (5 / 8 : ℝ) ≤ r (2 ^ (2 * (j + 1) + 2)) := by
    intro j hjM
    let I₁ := Finset.Ico (2 ^ (2 * j + 1)) (2 ^ (2 * j + 2))
    let I₂ := Finset.Ico (2 ^ (2 * j + 3)) (2 ^ (2 * j + 4))
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Ico] at hn1 hn2
      have hpow : 2 ^ (2 * j + 2) ≤ 2 ^ (2 * j + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsub : I₁ ∪ I₂ ⊆
        (Finset.Ico M (2 ^ (2 * (j + 1) + 2))).filter (fun n ↦ n ∉ oscillatingDensitySet) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, I₁, I₂] at hn ⊢
      have hexp : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
      rw [hexp]
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpow : 2 ^ (2 * j + 2) ≤ 2 ^ (2 * j + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact ⟨⟨hjM.trans h1, h2.trans_le hpow⟩, notMem_oscillatingDensitySet_of_Ico h1 h2⟩
      · have hpow : 2 ^ (2 * j + 1) ≤ 2 ^ (2 * j + 3) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hnot : n ∉ oscillatingDensitySet := by
          simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 4 by omega] using
            notMem_oscillatingDensitySet_of_Ico (k := j + 1) (by omega) (by omega)
        exact ⟨⟨hjM.trans (hpow.trans h1), h2⟩, hnot⟩
    have hcard : 5 * 2 ^ (2 * j + 1) ≤ ((Finset.Ico M (2 ^ (2 * (j + 1) + 2))).filter
        (fun n ↦ n ∉ oscillatingDensitySet)).card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico] at hc
      have h1 : 2 ^ (2 * j + 2) - 2 ^ (2 * j + 1) = 2 ^ (2 * j + 1) := by
        rw [pow_succ' 2 (2 * j + 1)]; omega
      have h2 : 2 ^ (2 * j + 4) - 2 ^ (2 * j + 3) = 4 * 2 ^ (2 * j + 1) := by
        have : 2 ^ (2 * j + 4) = 8 * 2 ^ (2 * j + 1) := by
          rw [show 2 * j + 4 = (2 * j + 1) + 3 by omega, pow_add]; ring
        have : 2 ^ (2 * j + 3) = 4 * 2 ^ (2 * j + 1) := by
          rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, pow_add]; ring
        omega
      omega
    have hcard_r : 5 * ((2 ^ (2 * j + 1) : ℕ) : ℝ) ≤ (((Finset.Ico M (2 ^ (2 * (j + 1) + 2))).filter
        (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) < ((2 ^ (2 * j + 1) : ℕ) : ℝ) := by positivity
    calc (5 / 8 : ℝ)
        = (5 * ((2 ^ (2 * j + 1) : ℕ) : ℝ)) / (8 * ((2 ^ (2 * j + 1) : ℕ) : ℝ)) := by
          field_simp [hpos.ne']
      _ = (5 * ((2 ^ (2 * j + 1) : ℕ) : ℝ)) / ((2 ^ (2 * (j + 1) + 2) : ℕ) : ℝ) := by
          rw [show 2 * (j + 1) + 2 = (2 * j + 1) + 3 by omega, pow_add]; push_cast; ring
      _ ≤ r (2 ^ (2 * (j + 1) + 2)) := by
          dsimp only [r]
          exact div_le_div_of_nonneg_right hcard_r (by positivity)
  have hL_le : L ≤ 1 / 2 := le_of_tendsto' hsub1 hle_half
  have hL_ge : 5 / 8 ≤ L :=
    ge_of_tendsto' ((hsub2.comp (tendsto_add_atTop_nat 1)).comp (tendsto_add_atTop_nat M))
      fun k ↦ by
        simpa [Nat.add_comm 1] using
          hge_five_eighths (k + M) (le_trans (by omega : M ≤ 2 * (k + M) + 1)
            (Nat.le_of_lt (Nat.lt_two_pow_self)))
  linarith

end NonConvergenceInL2

section MainTheorems

private lemma exists_circle_localCLT_observable :
    ∃ f : Circle → ℤ, Measurable f ∧ Integrable (fun y ↦ (f y : ℝ)) circleMeas ∧
      ∫ y, (f y : ℝ) ∂circleMeas = 0 ∧
      ∃ v : ℝ, SatisfiesLatticeLocalCLTWith circleMeas
        (fun n y ↦ birkhoffSum (· + irrationalCircleElem) f n y) v := by
  have hit : ∀ (n : ℕ) (y : Circle),
      ((MeasurableEquiv.addRight irrationalCircleElem)^[n]) y =
        y + n • irrationalCircleElem := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      dsimp only [MeasurableEquiv.coe_addRight] at ih ⊢
      rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  have haper : IsAperiodic (MeasurableEquiv.addRight irrationalCircleElem) circleMeas := by
    rw [isAperiodic_iff]
    have hemp : {y : Circle | ∃ n : ℕ, 1 ≤ n ∧
        ((MeasurableEquiv.addRight irrationalCircleElem)^[n]) y = y} = ∅ := by
      ext y
      simp only [hit, add_eq_left, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro n hn h0
      exact absurd (addOrderOf_dvd_of_nsmul_eq_zero h0) (by
        rw [addOrderOf_irrationalCircleElem, zero_dvd_iff]; exact Nat.ne_of_gt hn)
    rw [hemp, measure_empty]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight irrationalCircleElem)
      circleMeas circleMeas := by
    change MeasurePreserving (· + irrationalCircleElem) circleMeas circleMeas
    rw [circleMeas_def]
    exact measurePreserving_add_right AddCircle.haarAddCircle irrationalCircleElem
  obtain ⟨f, hf_meas, hf_lp, hf_int, v, _, _, hclt⟩ :=
    PaperLib.Dynamics.exists_int_observable_localCLT_of_standardBorel hmp
  exact ⟨f, hf_meas, hf_lp.integrable one_le_two, hf_int, v, hclt⟩

/-- **Remark 1.1(1) (Part 1)**: for any sequences `h₁, h₂ : ℕ → ℤ` satisfying
`HasSqrtDiffSummability`, any `F : Set ℕ`, and any `c ∈ (0, 1 / 2)`, there exist ergodic
measure-preserving transformations `T, S : PhaseSpace ≃ᵐ PhaseSpace` with zero Kolmogorov–Sinai
entropy, measurable subsets `A₁, A₂ ⊆ PhaseSpace` (`phaseMeas.real A₂ = 1 / 2`), and `M ≥ 1`
such that for all `n ≥ M`, `μ(A₁ ∩ T^{-h₁(n)} A₂ ∩ S^{-h₂(n)} A₂)` equals `0` if `n ∈ F` and
`c` if `n ∉ F`. -/
theorem exists_counterexample_measure_pattern_sequences
    {h₁ h₂ : ℕ → ℤ} (hh₁ : HasSqrtDiffSummability h₁) (hh₂ : HasSqrtDiffSummability h₂)
    (F : Set ℕ) [DecidablePred (· ∈ F)] {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ (T S : PhaseSpace ≃ᵐ PhaseSpace),
      MeasurePreserving T phaseMeas phaseMeas ∧ Ergodic T phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 ∧
      MeasurePreserving S phaseMeas phaseMeas ∧ Ergodic S phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy S phaseMeas = 0 ∧
      ∃ (A₁ A₂ : Set PhaseSpace), MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
        phaseMeas.real A₂ = 1 / 2 ∧
        ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M,
          phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
            measEquivZPow S (h₂ n) ⁻¹' A₂) = if n ∈ F then 0 else c := by
  classical
  obtain ⟨f, hf_meas, hf_int, hf_mean, v, hclt⟩ := exists_circle_localCLT_observable
  obtain ⟨B, hB_meas, hB_vol, M, hM, hpos, horb⟩ :=
    exists_baseSet_measure_eq hf_meas irrationalCircleElem hclt hh₁ hh₂
      (by linarith : 0 < 2 * c) (by linarith : 2 * c < 1)
  have horb' : ∀ y ∈ B,
      IsDistinctNonzeroTail (fun z ↦ 2 * f z) irrationalCircleElem h₁ M y ∧
      IsDistinctNonzeroTail (fun z ↦ 2 * f z) irrationalCircleElem h₂ M y := by
    intro y hy
    obtain ⟨h1, h2⟩ := horb y hy
    refine ⟨⟨fun k ↦ (h1 (M + k) (Nat.le_add_right M k)).1,
        fun i j hij ↦ ?_,
        infinite_complementIdxSet irrationalCircleElem h₁ M y⟩,
      ⟨fun k ↦ (h2 (M + k) (Nat.le_add_right M k)).1,
        fun i j hij ↦ ?_,
        infinite_complementIdxSet irrationalCircleElem h₂ M y⟩⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        exact absurd hij (by
          simpa [Nat.add_assoc] using (h1 (M + i) (Nat.le_add_right M i)).2 (k + 1) (by omega))
      · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        exact absurd hij.symm (by
          simpa [Nat.add_assoc] using (h1 (M + j) (Nat.le_add_right M j)).2 (k + 1) (by omega))
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        exact absurd hij (by
          simpa [Nat.add_assoc] using (h2 (M + i) (Nat.le_add_right M i)).2 (k + 1) (by omega))
      · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        exact absurd hij.symm (by
          simpa [Nat.add_assoc] using (h2 (M + j) (Nat.le_add_right M j)).2 (k + 1) (by omega))
  have hg_meas : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  let T : PhaseSpace ≃ᵐ PhaseSpace := skewMap irrationalCircleElem hg_meas
  let S : PhaseSpace ≃ᵐ PhaseSpace :=
    perturbedSkewMap B hB_meas hg_meas irrationalCircleElem h₁ h₂ F M
  have hT_mp : MeasurePreserving T phaseMeas phaseMeas :=
    measurePreserving_skewMap irrationalCircleElem hg_meas
  have hT_erg : Ergodic T phaseMeas :=
    ergodic_skewMap irrationalCircleElem addOrderOf_irrationalCircleElem hf_meas hclt
  have hT_ent : MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 :=
    kolmogorovSinaiEntropy_skewMap_eq_zero irrationalCircleElem addOrderOf_irrationalCircleElem
      hf_meas hf_int hf_mean
  have hS_mp : MeasurePreserving S phaseMeas phaseMeas :=
    measurePreserving_perturbedSkewMap B hB_meas hg_meas irrationalCircleElem h₁ h₂ F M
  obtain ⟨hS_erg, hS_ent⟩ :=
    perturbedSkewMap_ergodic_and_entropy_zero B hB_meas hg_meas irrationalCircleElem h₁ h₂ F M
      hT_erg hT_ent
  have hA₂_vol : phaseMeas.real targetZeroCyl = 1 / 2 := by
    simp [targetZeroCyl, phaseMeas_def, Measure.real, Measure.prod_prod, shiftMeas_coordZeroSet]
  refine ⟨T, S, hT_mp, hT_erg, hT_ent, hS_mp, hS_erg, hS_ent,
    targetBaseSet B, targetZeroCyl, measurableSet_targetBaseSet hB_meas,
    measurableSet_targetZeroCyl, hA₂_vol, M, hM, fun n hn ↦ ?_⟩
  split_ifs with hnF
  · exact measureReal_inter_targetSet_of_mem B hB_meas hg_meas irrationalCircleElem h₁ h₂ F M
      hpos horb' hn hnF
  · rw [measureReal_inter_targetSet_of_notMem B hB_meas hg_meas irrationalCircleElem h₁ h₂ F M
      hpos horb' hn hnF, hB_vol]
    ring

/-- **Remark 1.1(1) (Part 2)**: for any sequences `h₁, h₂ : ℕ → ℤ` satisfying
`HasSqrtDiffSummability`, there exist ergodic zero-entropy automorphisms `T, S` on
`(𝕋 × Σ, m × ν)` and a measurable set `A₂` with `m × ν (A₂) = 1 / 2 > 0` such that the multiple
ergodic averages `(1 / N) ∑_{n = 0}^{N - 1} 1_{A₂}(T^{h₁(n)} x) 1_{A₂}(S^{h₂(n)} x)` do not
converge in `L²(X, μ)` as `N → ∞`. -/
theorem exists_counterexample_nonconvergent_sequences
    {h₁ h₂ : ℕ → ℤ} (hh₁ : HasSqrtDiffSummability h₁) (hh₂ : HasSqrtDiffSummability h₂) :
    ∃ (T S : PhaseSpace ≃ᵐ PhaseSpace),
      MeasurePreserving T phaseMeas phaseMeas ∧ Ergodic T phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 ∧
      MeasurePreserving S phaseMeas phaseMeas ∧ Ergodic S phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy S phaseMeas = 0 ∧
      ∃ (A₂ : Set PhaseSpace) (hA₂ : MeasurableSet A₂),
        phaseMeas.real A₂ = 1 / 2 ∧
        ¬ ∃ L : Lp ℝ 2 phaseMeas,
          Tendsto (multipleErgodicAvgLp T S h₁ h₂ hA₂) atTop (𝓝 L) := by
  classical
  obtain ⟨T, S, hT_mp, hT_erg, hT_ent, hS_mp, hS_erg, hS_ent,
    A₁, A₂, hA₁, hA₂, hA₂_vol, M, hM, hpat⟩ :=
    exists_counterexample_measure_pattern_sequences hh₁ hh₂ oscillatingDensitySet
      (c := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨T, S, hT_mp, hT_erg, hT_ent, hS_mp, hS_erg, hS_ent, A₂, hA₂, hA₂_vol, ?_⟩
  rintro ⟨L, hL⟩
  let u₁ : Lp ℝ 2 phaseMeas := indicatorConstLp 2 hA₁ (measure_ne_top phaseMeas A₁) (1 : ℝ)
  have hinner : Tendsto (fun N : ℕ ↦ ⟪u₁, multipleErgodicAvgLp T S h₁ h₂ hA₂ N⟫_ℝ)
      atTop (𝓝 ⟪u₁, L⟫_ℝ) :=
    (innerSL ℝ u₁).continuous.continuousAt.tendsto.comp hL
  have hinner_eq : ∀ N : ℕ,
      ⟪u₁, multipleErgodicAvgLp T S h₁ h₂ hA₂ N⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
            measEquivZPow S (h₂ n) ⁻¹' A₂) := by
    intro N
    dsimp only [multipleErgodicAvgLp]
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact inner_indicatorConstLp_multipleErgodicTermLp hA₁ hA₂ T S h₁ h₂ n
  simp_rw [hinner_eq] at hinner
  let d : ℕ → ℝ := fun N ↦
    (((Finset.Ico M N).filter (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) / (N : ℝ)
  have hd_eq : ∀ N ≥ M,
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
          measEquivZPow S (h₂ n) ⁻¹' A₂) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
          measEquivZPow S (h₂ n) ⁻¹' A₂) + (1 / 4 : ℝ) * d N := by
    intro N hNM
    rw [← Finset.sum_range_add_sum_Ico _ hNM, mul_add]
    congr 1
    have htail : ∑ n ∈ Finset.Ico M N,
        phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩
          measEquivZPow S (h₂ n) ⁻¹' A₂) =
        ∑ n ∈ Finset.Ico M N, (if n ∈ oscillatingDensitySet then (0 : ℝ) else 1 / 4) :=
      Finset.sum_congr rfl fun n hn ↦ hpat n (Finset.mem_Ico.mp hn).1
    rw [htail, ← Finset.sum_filter_not_add_sum_filter (Finset.Ico M N)
      (fun n ↦ n ∈ oscillatingDensitySet)]
    have hsum1 : ∑ n ∈ (Finset.Ico M N).filter (fun n ↦ n ∉ oscillatingDensitySet),
        (if n ∈ oscillatingDensitySet then (0 : ℝ) else 1 / 4) =
        (((Finset.Ico M N).filter (fun n ↦ n ∉ oscillatingDensitySet)).card : ℝ) * (1 / 4) := by
      rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
        (Finset.mem_filter.mp hn).2), Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ n ∈ (Finset.Ico M N).filter (fun n ↦ n ∈ oscillatingDensitySet),
        (if n ∈ oscillatingDensitySet then (0 : ℝ) else 1 / 4) = 0 := by
      rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd
        (Finset.mem_filter.mp hn).2 h), Finset.sum_const, nsmul_eq_mul, mul_zero]
    rw [hsum1, hsum2, add_zero]
    dsimp only [d, div_eq_inv_mul]
    ring
  let cM : ℝ := ∑ n ∈ Finset.range M,
    phaseMeas.real (A₁ ∩ measEquivZPow T (h₁ n) ⁻¹' A₂ ∩ measEquivZPow S (h₂ n) ⁻¹' A₂)
  have hhead_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * cM) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h1.mul_const cM
  have hd_tendsto : Tendsto d atTop (𝓝 (4 * ⟪u₁, L⟫_ℝ)) := by
    have hsub := hinner.sub hhead_tendsto
    rw [sub_zero] at hsub
    have hmul := hsub.const_mul (4 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hNM
    rw [hd_eq N hNM]
    dsimp only [cM]
    ring
  exact not_convergent_cesaro_notMem_oscillatingDensitySet M ⟨4 * ⟪u₁, L⟫_ℝ, hd_tendsto⟩

private lemma poly_sign_reduction (p : Polynomial ℤ) (hdeg : 5 ≤ p.natDegree) :
    ∃ (ε : Bool) (q : Polynomial ℤ),
      5 ≤ q.natDegree ∧ 0 < q.leadingCoeff ∧
      ∀ n : ℕ, (if ε then q.eval (n : ℤ) else -q.eval (n : ℤ)) = p.eval (n : ℤ) := by
  have hp_ne : p ≠ 0 := by
    intro hp0
    simp [hp0] at hdeg
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · refine ⟨false, -p, by simpa using hdeg, ?_, fun n ↦ by simp⟩
    rw [Polynomial.leadingCoeff_neg]
    omega
  · exact ⟨true, p, hdeg, hpos, fun _ ↦ rfl⟩

private lemma applySignAut_properties (ε : Bool) {e : PhaseSpace ≃ᵐ PhaseSpace}
    (hmp : MeasurePreserving e phaseMeas phaseMeas) (herg : Ergodic e phaseMeas)
    (hent : MeasureTheory.kolmogorovSinaiEntropy e phaseMeas = 0) :
    MeasurePreserving (applySignAut ε e) phaseMeas phaseMeas ∧
      Ergodic (applySignAut ε e) phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy (applySignAut ε e) phaseMeas = 0 := by
  dsimp only [applySignAut]
  split_ifs
  · exact ⟨hmp, herg, hent⟩
  · exact ⟨hmp.symm, (ergodic_symm_iff hmp).mpr herg,
      (kolmogorovSinaiEntropy_symm_eq hmp).trans hent⟩

/-- **Main Theorem (Part 1)**: for any integer polynomials `p₁, p₂ : Polynomial ℤ`
with `deg p₁, deg p₂ ≥ 5` (with arbitrary nonzero leading coefficients), any `F : Set ℕ`, and any
`c ∈ (0, 1 / 2)`, there exist ergodic zero-entropy automorphisms `T, S` on `(𝕋 × Σ, m × ν)`,
measurable subsets `A₁, A₂`, and `M ≥ 1` such that for all `n ≥ M`,
`μ(A₁ ∩ T^{-p₁(n)} A₂ ∩ S^{-p₂(n)} A₂)` equals `0` if `n ∈ F` and `c` if `n ∉ F`. -/
theorem exists_counterexample_measure_pattern_poly
    {p₁ p₂ : Polynomial ℤ} (hdeg₁ : 5 ≤ p₁.natDegree) (hdeg₂ : 5 ≤ p₂.natDegree)
    (F : Set ℕ) [DecidablePred (· ∈ F)] {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ (T S : PhaseSpace ≃ᵐ PhaseSpace),
      MeasurePreserving T phaseMeas phaseMeas ∧ Ergodic T phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 ∧
      MeasurePreserving S phaseMeas phaseMeas ∧ Ergodic S phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy S phaseMeas = 0 ∧
      ∃ (A₁ A₂ : Set PhaseSpace), MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
        phaseMeas.real A₂ = 1 / 2 ∧
        ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M,
          phaseMeas.real (A₁ ∩ measEquivZPow T (p₁.eval (n : ℤ)) ⁻¹' A₂ ∩
            measEquivZPow S (p₂.eval (n : ℤ)) ⁻¹' A₂) = if n ∈ F then 0 else c := by
  classical
  obtain ⟨ε₁, q₁, hq₁_deg, hq₁_lc, hq₁_eval⟩ := poly_sign_reduction p₁ hdeg₁
  obtain ⟨ε₂, q₂, hq₂_deg, hq₂_lc, hq₂_eval⟩ := poly_sign_reduction p₂ hdeg₂
  obtain ⟨T₀, S₀, hT₀_mp, hT₀_erg, hT₀_ent, hS₀_mp, hS₀_erg, hS₀_ent,
    A₁, A₂, hA₁, hA₂, hA₂_vol, M, hM, hpat⟩ :=
    exists_counterexample_measure_pattern_sequences
      (hasSqrtDiffSummability_poly hq₁_lc hq₁_deg)
      (hasSqrtDiffSummability_poly hq₂_lc hq₂_deg) F hc0 hc1
  obtain ⟨hT_mp, hT_erg, hT_ent⟩ := applySignAut_properties ε₁ hT₀_mp hT₀_erg hT₀_ent
  obtain ⟨hS_mp, hS_erg, hS_ent⟩ := applySignAut_properties ε₂ hS₀_mp hS₀_erg hS₀_ent
  refine ⟨applySignAut ε₁ T₀, applySignAut ε₂ S₀,
    hT_mp, hT_erg, hT_ent, hS_mp, hS_erg, hS_ent, A₁, A₂, hA₁, hA₂, hA₂_vol, M, hM, fun n hn ↦ ?_⟩
  rw [← hq₁_eval n, ← hq₂_eval n,
    measEquivZPow_applySignAut ε₁ T₀ (q₁.eval (n : ℤ)),
    measEquivZPow_applySignAut ε₂ S₀ (q₂.eval (n : ℤ))]
  exact hpat n hn

/-- **Main Theorem (Part 2)**: for any integer polynomials `p₁, p₂ : Polynomial ℤ` with
`deg p₁, deg p₂ ≥ 5`, there exist ergodic zero-entropy automorphisms `T, S` on `(𝕋 × Σ, m × ν)`
and a measurable set `A₂` with `m × ν (A₂) = 1 / 2 > 0` such that the polynomial multiple ergodic
averages `(1 / N) ∑_{n = 0}^{N - 1} 1_{A₂}(T^{p₁(n)} x) 1_{A₂}(S^{p₂(n)} x)` do not converge in
`L²(X, μ)` as `N → ∞`. -/
theorem exists_counterexample_nonconvergent_poly
    {p₁ p₂ : Polynomial ℤ} (hdeg₁ : 5 ≤ p₁.natDegree) (hdeg₂ : 5 ≤ p₂.natDegree) :
    ∃ (T S : PhaseSpace ≃ᵐ PhaseSpace),
      MeasurePreserving T phaseMeas phaseMeas ∧ Ergodic T phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 ∧
      MeasurePreserving S phaseMeas phaseMeas ∧ Ergodic S phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy S phaseMeas = 0 ∧
      ∃ (A₂ : Set PhaseSpace) (hA₂ : MeasurableSet A₂),
        phaseMeas.real A₂ = 1 / 2 ∧
        ¬ ∃ L : Lp ℝ 2 phaseMeas,
          Tendsto (multipleErgodicAvgLp T S (fun n : ℕ ↦ p₁.eval (n : ℤ))
            (fun n : ℕ ↦ p₂.eval (n : ℤ)) hA₂) atTop (𝓝 L) := by
  obtain ⟨ε₁, q₁, hq₁_deg, hq₁_lc, hq₁_eval⟩ := poly_sign_reduction p₁ hdeg₁
  obtain ⟨ε₂, q₂, hq₂_deg, hq₂_lc, hq₂_eval⟩ := poly_sign_reduction p₂ hdeg₂
  obtain ⟨T₀, S₀, hT₀_mp, hT₀_erg, hT₀_ent, hS₀_mp, hS₀_erg, hS₀_ent,
    A₂, hA₂, hA₂_vol, hno⟩ :=
    exists_counterexample_nonconvergent_sequences
      (hasSqrtDiffSummability_poly hq₁_lc hq₁_deg)
      (hasSqrtDiffSummability_poly hq₂_lc hq₂_deg)
  obtain ⟨hT_mp, hT_erg, hT_ent⟩ := applySignAut_properties ε₁ hT₀_mp hT₀_erg hT₀_ent
  obtain ⟨hS_mp, hS_erg, hS_ent⟩ := applySignAut_properties ε₂ hS₀_mp hS₀_erg hS₀_ent
  refine ⟨applySignAut ε₁ T₀, applySignAut ε₂ S₀,
    hT_mp, hT_erg, hT_ent, hS_mp, hS_erg, hS_ent, A₂, hA₂, hA₂_vol, ?_⟩
  have havg_eq : multipleErgodicAvgLp (applySignAut ε₁ T₀) (applySignAut ε₂ S₀)
      (fun n : ℕ ↦ p₁.eval (n : ℤ)) (fun n : ℕ ↦ p₂.eval (n : ℤ)) hA₂ =
      multipleErgodicAvgLp T₀ S₀
        (fun n : ℕ ↦ q₁.eval (n : ℤ)) (fun n : ℕ ↦ q₂.eval (n : ℤ)) hA₂ := by
    ext N : 1
    dsimp only [multipleErgodicAvgLp, multipleErgodicTermLp]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [← hq₁_eval n, ← hq₂_eval n,
      measEquivZPow_applySignAut ε₁ T₀ (q₁.eval (n : ℤ)),
      measEquivZPow_applySignAut ε₂ S₀ (q₂.eval (n : ℤ))]
  rwa [havg_eq]

/-- **Remark 1.1(2)**: for any real exponents `a, b > 4`, there exist ergodic zero-entropy
automorphisms `T, S` on `(𝕋 × Σ, m × ν)` and a measurable set `A₂` with `m × ν (A₂) = 1 / 2 > 0`
such that the multiple ergodic averages
`(1 / N) ∑_{n = 0}^{N - 1} 1_{A₂}(T^{⌊n^a⌋} x) 1_{A₂}(S^{⌊n^b⌋} x)` do not converge in `L²(X, μ)`
as `N → ∞`. -/
theorem exists_counterexample_nonconvergent_floor_rpow
    {a b : ℝ} (ha : 4 < a) (hb : 4 < b) :
    ∃ (T S : PhaseSpace ≃ᵐ PhaseSpace),
      MeasurePreserving T phaseMeas phaseMeas ∧ Ergodic T phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy T phaseMeas = 0 ∧
      MeasurePreserving S phaseMeas phaseMeas ∧ Ergodic S phaseMeas ∧
      MeasureTheory.kolmogorovSinaiEntropy S phaseMeas = 0 ∧
      ∃ (A₂ : Set PhaseSpace) (hA₂ : MeasurableSet A₂),
        phaseMeas.real A₂ = 1 / 2 ∧
        ¬ ∃ L : Lp ℝ 2 phaseMeas,
          Tendsto (multipleErgodicAvgLp T S (fun n : ℕ ↦ ⌊(n : ℝ) ^ a⌋)
            (fun n : ℕ ↦ ⌊(n : ℝ) ^ b⌋) hA₂) atTop (𝓝 L) :=
  exists_counterexample_nonconvergent_sequences
    (hasSqrtDiffSummability_floor_rpow ha)
    (hasSqrtDiffSummability_floor_rpow hb)

end MainTheorems

end Papers.arxiv_2301_12409
