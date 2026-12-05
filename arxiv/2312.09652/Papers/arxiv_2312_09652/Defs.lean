module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for Base-$\beta$ Remainder Distributions at the Golden Ratio

Core definitions and basic API for the base-$\beta$ expansion at the golden ratio
$\varphi = (1 + \sqrt{5}) / 2$, its admissible digit sequences and blocks, the Parry invariant
density $f_\beta$ and measure $P_\beta$, the $n$-th remainder density $f_n$, unit-interval
norms and smooth pdf class $CD([0, 1])$, and total variation distance on $[0, 1)$.

## Main declarations

- **Symbolic sequences and greedy digits**: `goldenSeqSet`, `goldenSeqSet_def`,
  `mem_goldenSeqSet_iff`, `greedyDigit`, `greedyDigit_def`, `greedyDigit_apply`,
  `greedyDigit_zero`, `greedyDigit_succ`.
- **Admissible blocks and intervals**: `IsGoldenBlock`, `isGoldenBlock_def`,
  `isGoldenBlock_iff`, `isGoldenBlock_iff_nat`, `omegaFinset`, `omegaFinset_def`,
  `mem_omegaFinset_iff`, `omegaSubFinset`, `omegaSubFinset_def`, `mem_omegaSubFinset_iff`,
  `omegaSubFinset_subset`, `disjoint_omegaSubFinset_zero_one`, `omegaSubFinset_zero_union_one`,
  `omegaCount`, `omegaCount_def`, `omegaSubCount`, `omegaSubCount_def`, `omegaCount_eq_add`,
  `blockEndpoint`, `blockEndpoint_def`, `blockEndpoint_nonneg`, `blockEndpoint_succ`,
  `maxBlock`, `maxBlock_def`, `maxBlock_apply`, `maxBlock_mem_omegaFinset`, `blockInterval`,
  `blockInterval_def`, `blockInterval_of_pos`, `blockInterval_eq_Ico_of_last_zero`,
  `blockInterval_eq_Ico_of_last_one`, `measurableSet_blockInterval`,
  `volume_real_blockInterval_of_last_zero`, `volume_real_blockInterval_of_last_one`.
- **Parry golden-ratio density and measure**: `goldenDensity`, `goldenDensity_def`,
  `goldenDensity_of_lt_inv`, `goldenDensity_of_inv_le`, `goldenDensity_of_not_mem_Ico`,
  `goldenDensity_nonneg`, `measurable_goldenDensity`, `goldenDensity_eq_parryDensity`,
  `integrableOn_goldenDensity`, `setIntegral_goldenDensity`, `goldenParryMeasure`,
  `goldenParryMeasure_def`, `goldenParryMeasure_eq_withDensity`,
  `isProbabilityMeasure_goldenParryMeasure`, `measurePreserving_betaMap_goldenParryMeasure`.
- **Unit pdfs, remainder density, norms, and total variation**: `IsUnitPdf`, `isUnitPdf_def`,
  `isUnitPdf_iff`, `isUnitPdf_goldenDensity`, `pdfMeasure`, `pdfMeasure_def`,
  `isProbabilityMeasure_pdfMeasure`, `pdfMeasure_goldenDensity`, `pdfMeasure_compl_Ico_eq_zero`,
  `remainderPdf`, `remainderPdf_def`, `remainderPdf_of_lt_inv`, `remainderPdf_of_inv_le`,
  `remainderPdf_of_not_mem_Ico`, `l1NormUnit`, `l1NormUnit_def`, `supNormUnit`,
  `supNormUnit_def`, `supNormUnit_nonneg`, `derivSupNormUnit`, `derivSupNormUnit_def`,
  `IsSmoothUnitPdf`, `isSmoothUnitPdf_def`, `isSmoothUnitPdf_iff`,
  `isSmoothUnitPdf_const_one`, `derivSupNormUnit_nonneg`, `abs_deriv_le_derivSupNormUnit`,
  `abs_sub_le_derivSupNormUnit_mul`, `l1NormUnit_nonneg`, `l1NormUnit_sub_comm`,
  `l1NormUnit_sub_le_add`, `tvDistUnit`, `tvDistUnit_def`, `tvDistUnit_nonneg`,
  `tvDistUnit_comm`, `abs_measureReal_sub_le_tvDistUnit`.

## Source correspondence (`main.tex`)

- `\label{s:intro}`, `\label{e:f}`: `greedyDigit`, `goldenDensity`,
  `goldenDensity_eq_parryDensity`, `goldenParryMeasure`,
  `measurePreserving_betaMap_goldenParryMeasure`.
- `\label{s:lemmas}`: `goldenSeqSet`, `IsGoldenBlock`, `omegaFinset`, `omegaSubFinset`,
  `omegaCount`, `omegaSubCount`, `omegaCount_eq_add`, `blockEndpoint`, `maxBlock`,
  `blockInterval`.
- `\label{s:results-beta}`, `\label{e:newfn}`: `IsUnitPdf`, `pdfMeasure`,
  `remainderPdf`, `l1NormUnit`, `supNormUnit`, `derivSupNormUnit`, `IsSmoothUnitPdf`,
  `tvDistUnit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set
open scoped ENNReal

section SymbolicSequences

/-- The golden-mean subshift $\Omega$ of $\{0, 1\}$-sequences with no adjacent ones. -/
def goldenSeqSet : Set (ℕ → ℕ) :=
  {j | (∀ k, j k = 0 ∨ j k = 1) ∧ ∀ k, j k * j (k + 1) = 0}
lemma goldenSeqSet_def :
    goldenSeqSet = {j | (∀ k, j k = 0 ∨ j k = 1) ∧ ∀ k, j k * j (k + 1) = 0} := rfl
@[simp, grind =] lemma mem_goldenSeqSet_iff {j : ℕ → ℕ} :
    j ∈ goldenSeqSet ↔ (∀ k, j k = 0 ∨ j k = 1) ∧ ∀ k, j k * j (k + 1) = 0 := .rfl

/-- The $(k + 1)$-st greedy base-$\varphi$ digit $X_{k+1}(x) = \lfloor \varphi T_\varphi^k(x)
\rfloor$ of $x \in \mathbb{R}$. -/
noncomputable def greedyDigit (x : ℝ) (k : ℕ) : ℕ :=
  ⌊Real.goldenRatio * (Dynamics.betaMap Real.goldenRatio)^[k] x⌋₊
lemma greedyDigit_def (x : ℝ) :
    greedyDigit x = fun k ↦ ⌊Real.goldenRatio * (Dynamics.betaMap Real.goldenRatio)^[k] x⌋₊ :=
  rfl
@[simp, grind =] lemma greedyDigit_apply (x : ℝ) (k : ℕ) :
    greedyDigit x k = ⌊Real.goldenRatio * (Dynamics.betaMap Real.goldenRatio)^[k] x⌋₊ := rfl
/-- The initial greedy digit (`k = 0`) equals $\lfloor \varphi x \rfloor$. -/
lemma greedyDigit_zero (x : ℝ) : greedyDigit x 0 = ⌊Real.goldenRatio * x⌋₊ := by simp
/-- Shift identity for greedy digits: `greedyDigit x (k + 1)` is the `k`-th digit of
`Dynamics.betaMap Real.goldenRatio x`. -/
lemma greedyDigit_succ (x : ℝ) (k : ℕ) :
    greedyDigit x (k + 1) = greedyDigit (Dynamics.betaMap Real.goldenRatio x) k := by
  simp [Function.iterate_succ_apply]

end SymbolicSequences

section AdmissibleBlocks

/-- Predicate characterizing admissible length-$n$ words in $\Omega_n$: entries lie in
$\{0, 1\}$ with no adjacent ones. -/
def IsGoldenBlock (n : ℕ) (J : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, J i = 0 ∨ J i = 1) ∧ ∀ i j : Fin n, j.1 = i.1 + 1 → J i * J j = 0
lemma isGoldenBlock_def (n : ℕ) (J : Fin n → ℕ) :
    IsGoldenBlock n J =
      ((∀ i : Fin n, J i = 0 ∨ J i = 1) ∧ ∀ i j : Fin n, j.1 = i.1 + 1 → J i * J j = 0) :=
  rfl
@[simp, grind =] lemma isGoldenBlock_iff {n : ℕ} {J : Fin n → ℕ} :
    IsGoldenBlock n J ↔
      (∀ i : Fin n, J i = 0 ∨ J i = 1) ∧ ∀ i j : Fin n, j.1 = i.1 + 1 → J i * J j = 0 :=
  .rfl
/-- Characterization of `IsGoldenBlock n J` using natural-number index bounds `i + 1 < n`. -/
lemma isGoldenBlock_iff_nat {n : ℕ} {J : Fin n → ℕ} :
    IsGoldenBlock n J ↔
      (∀ i : Fin n, J i = 0 ∨ J i = 1) ∧
        ∀ i : ℕ, (hi : i + 1 < n) → J ⟨i, Nat.lt_of_succ_lt hi⟩ * J ⟨i + 1, hi⟩ = 0 := by
  refine ⟨fun ⟨h01, hadj⟩ ↦ ⟨h01, fun i hi ↦ hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ rfl⟩,
    fun ⟨h01, hadj⟩ ↦ ⟨h01, fun i j hij ↦ ?_⟩⟩
  have hj : i.1 + 1 < n := hij ▸ j.2
  exact (Fin.ext hij : j = ⟨i.1 + 1, hj⟩) ▸ hadj i.1 hj

/-- The finite set $\Omega_n$ of admissible length-$n$ binary words with no adjacent ones. -/
def omegaFinset (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℕ)).filter
    (fun J ↦ ∀ i j : Fin n, j.1 = i.1 + 1 → J i * J j = 0)
lemma omegaFinset_def (n : ℕ) :
    omegaFinset n =
      (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℕ)).filter
        (fun J ↦ ∀ i j : Fin n, j.1 = i.1 + 1 → J i * J j = 0) :=
  rfl
@[simp, grind =] lemma mem_omegaFinset_iff {n : ℕ} {J : Fin n → ℕ} :
    J ∈ omegaFinset n ↔ IsGoldenBlock n J := by simp [omegaFinset_def, IsGoldenBlock]

/-- The subset $\Omega_{n, d} \subseteq \Omega_n$ of admissible blocks ending in digit $d$
(empty when $n = 0$). -/
def omegaSubFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (omegaFinset n).filter
    (fun J ↦ if h : 0 < n then J ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = d else False)
lemma omegaSubFinset_def (n d : ℕ) :
    omegaSubFinset n d =
      (omegaFinset n).filter
        (fun J ↦ if h : 0 < n then J ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = d else False) :=
  rfl
lemma mem_omegaSubFinset_iff {n d : ℕ} (hn : 0 < n) {J : Fin n → ℕ} :
    J ∈ omegaSubFinset n d ↔ J ∈ omegaFinset n ∧ J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = d := by
  simp [omegaSubFinset_def, hn]
lemma omegaSubFinset_subset (n d : ℕ) : omegaSubFinset n d ⊆ omegaFinset n :=
  Finset.filter_subset _ _
/-- The subfinsets ending in `0` and `1` are disjoint. -/
lemma disjoint_omegaSubFinset_zero_one (n : ℕ) :
    Disjoint (omegaSubFinset n 0) (omegaSubFinset n 1) := by
  refine Finset.disjoint_left.mpr fun J h0 h1 ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [omegaSubFinset_def] at h0
  · rw [mem_omegaSubFinset_iff hn] at h0 h1; omega
/-- For `1 ≤ n`, `omegaFinset n` is the union of `omegaSubFinset n 0` and
`omegaSubFinset n 1`. -/
lemma omegaSubFinset_zero_union_one {n : ℕ} (hn : 1 ≤ n) :
    omegaSubFinset n 0 ∪ omegaSubFinset n 1 = omegaFinset n := by
  ext J; simp only [Finset.mem_union, mem_omegaSubFinset_iff hn]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hJ ↦ ?_⟩
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · exact .inl ⟨hJ, h0⟩
  · exact .inr ⟨hJ, h1⟩

/-- Total cardinality $N(n) = |\Omega_n|$. -/
def omegaCount (n : ℕ) : ℕ := (omegaFinset n).card
lemma omegaCount_def (n : ℕ) : omegaCount n = (omegaFinset n).card := rfl
/-- Cardinality $N_d(n) = |\Omega_{n, d}|$ of admissible length-$n$ blocks ending in $d$. -/
def omegaSubCount (n d : ℕ) : ℕ := (omegaSubFinset n d).card
lemma omegaSubCount_def (n d : ℕ) : omegaSubCount n d = (omegaSubFinset n d).card := rfl
/-- For `1 ≤ n`, `omegaCount n = omegaSubCount n 0 + omegaSubCount n 1`. -/
lemma omegaCount_eq_add {n : ℕ} (hn : 1 ≤ n) :
    omegaCount n = omegaSubCount n 0 + omegaSubCount n 1 := by
  rw [omegaCount_def, omegaSubCount_def, omegaSubCount_def,
    ← Finset.card_union_of_disjoint (disjoint_omegaSubFinset_zero_one n),
    omegaSubFinset_zero_union_one hn]

/-- The left endpoint $L_{n, J} = \sum_{i=0}^{n-1} J_i \varphi^{-(i+1)}$ of block $J$. -/
noncomputable def blockEndpoint (n : ℕ) (J : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1)
lemma blockEndpoint_def (n : ℕ) (J : Fin n → ℕ) :
    blockEndpoint n J = ∑ i : Fin n, (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := rfl
lemma blockEndpoint_nonneg (n : ℕ) (J : Fin n → ℕ) : 0 ≤ blockEndpoint n J :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) _)
/-- Inductive splitting of `blockEndpoint (n + 1) J` into the prefix endpoint and final term. -/
lemma blockEndpoint_succ (n : ℕ) (J : Fin (n + 1) → ℕ) :
    blockEndpoint (n + 1) J =
      blockEndpoint n (fun i ↦ J i.castSucc) +
        (J (Fin.last n) : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) := by
  simp only [blockEndpoint_def, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- The lexicographically maximal length-$n$ block $\hat{J} = (1, 0, 1, 0, \dots)$. -/
def maxBlock (n : ℕ) : Fin n → ℕ := fun i ↦ if i.1 % 2 = 0 then 1 else 0
lemma maxBlock_def (n : ℕ) : maxBlock n = fun i ↦ if i.1 % 2 = 0 then 1 else 0 := rfl
@[simp] lemma maxBlock_apply (n : ℕ) (i : Fin n) :
    maxBlock n i = if i.1 % 2 = 0 then 1 else 0 := rfl
/-- `maxBlock n` belongs to `omegaFinset n`. -/
lemma maxBlock_mem_omegaFinset (n : ℕ) : maxBlock n ∈ omegaFinset n := by
  rw [mem_omegaFinset_iff, isGoldenBlock_iff]
  refine ⟨fun i ↦ by simp only [maxBlock_apply]; split_ifs <;> simp, fun i j hij ↦ ?_⟩
  simp only [maxBlock_apply, hij]
  by_cases hi : i.1 % 2 = 0 <;> simp [hi, Nat.add_mod]

/-- The half-open partition interval $I_{n, J} \subseteq [0, 1)$ associated to block $J$
(equal to $[0, 1)$ when $n = 0$). -/
noncomputable def blockInterval (n : ℕ) (J : Fin n → ℕ) : Set ℝ :=
  if hn : 0 < n then
    let jn : ℝ := (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)
    Set.Ico (blockEndpoint n J)
      (blockEndpoint n J + jn * Real.goldenRatio⁻¹ ^ (n + 1) +
        (1 - jn) * Real.goldenRatio⁻¹ ^ n)
  else Set.Ico 0 1
lemma blockInterval_def (n : ℕ) (J : Fin n → ℕ) :
    blockInterval n J =
      if hn : 0 < n then
        let jn : ℝ := (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)
        Set.Ico (blockEndpoint n J)
          (blockEndpoint n J + jn * Real.goldenRatio⁻¹ ^ (n + 1) +
            (1 - jn) * Real.goldenRatio⁻¹ ^ n)
      else Set.Ico 0 1 :=
  rfl
lemma blockInterval_of_pos {n : ℕ} (hn : 0 < n) (J : Fin n → ℕ) :
    blockInterval n J =
      Set.Ico (blockEndpoint n J)
        (blockEndpoint n J +
          (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
          (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n) :=
  dite_eq_left hn
/-- When the last digit of `J` is `0` (`0 < n`), `blockInterval n J` has length $\varphi^{-n}$. -/
lemma blockInterval_eq_Ico_of_last_zero {n : ℕ} (hn : 0 < n) {J : Fin n → ℕ}
    (hJ : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    blockInterval n J =
      Set.Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n) := by
  rw [blockInterval_of_pos hn, hJ]; norm_num
/-- When the last digit of `J` is `1` (`0 < n`), `blockInterval n J` has length
$\varphi^{-(n+1)}$. -/
lemma blockInterval_eq_Ico_of_last_one {n : ℕ} (hn : 0 < n) {J : Fin n → ℕ}
    (hJ : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    blockInterval n J =
      Set.Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)) := by
  rw [blockInterval_of_pos hn, hJ]; norm_num
lemma measurableSet_blockInterval (n : ℕ) (J : Fin n → ℕ) : MeasurableSet (blockInterval n J) := by
  rw [blockInterval_def]; split_ifs <;> exact measurableSet_Ico
/-- Lebesgue measure of `blockInterval n J` when `0 < n` and the last digit is `0`. -/
lemma volume_real_blockInterval_of_last_zero {n : ℕ} (hn : 0 < n) {J : Fin n → ℕ}
    (hJ : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    volume.real (blockInterval n J) = Real.goldenRatio⁻¹ ^ n := by
  rw [blockInterval_eq_Ico_of_last_zero hn hJ, Real.volume_real_Ico, add_sub_cancel_left]
  exact max_eq_left (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) n)
/-- Lebesgue measure of `blockInterval n J` when `0 < n` and the last digit is `1`. -/
lemma volume_real_blockInterval_of_last_one {n : ℕ} (hn : 0 < n) {J : Fin n → ℕ}
    (hJ : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    volume.real (blockInterval n J) = Real.goldenRatio⁻¹ ^ (n + 1) := by
  rw [blockInterval_eq_Ico_of_last_one hn hJ, Real.volume_real_Ico, add_sub_cancel_left]
  exact max_eq_left (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (n + 1))

end AdmissibleBlocks

section GoldenParryMeasure

private lemma goldenRatio_inv_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right <| by
    calc
      Real.goldenRatio * (Real.goldenRatio - 1) = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring
private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
private lemma goldenRatio_add_inv_eq_sqrt_five : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
  rw [goldenRatio_inv_eq_sub_one, Real.goldenRatio]; ring

private lemma upperBetaOrbit_goldenRatio (n : ℕ) :
    Dynamics.upperBetaOrbit Real.goldenRatio n =
      if n % 2 = 0 then 1 else Real.goldenRatio⁻¹ := by
  induction n with
  | zero => simp [Dynamics.upperBetaOrbit_zero]
  | succ n ih =>
    rw [Dynamics.upperBetaOrbit_succ, ih]
    by_cases hn : n % 2 = 0
    · have hceil : ⌈Real.goldenRatio⌉₊ = 2 := le_antisymm
        (Nat.ceil_le.mpr (by norm_num; linarith [Real.goldenRatio_lt_two]))
        (Nat.lt_ceil.mpr (by norm_num; linarith [Real.one_lt_goldenRatio]))
      simp only [hn, ↓reduceIte, Nat.add_mod, Nat.one_mod, Nat.zero_add]
      rw [Dynamics.upperBetaMap_apply, mul_one, hceil, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
      exact goldenRatio_inv_eq_sub_one.symm
    · have hsucc : (n + 1) % 2 = 0 := by omega
      simp only [hn, ↓reduceIte, hsucc]
      rw [Dynamics.upperBetaMap_apply, mul_inv_cancel₀ Real.goldenRatio_ne_zero,
        Nat.ceil_one, Nat.sub_self, Nat.cast_zero, sub_zero]

private lemma unnormParryDensity_goldenRatio_of_lt_inv {x : ℝ} (hx : x < Real.goldenRatio⁻¹) :
    Dynamics.unnormParryDensity Real.goldenRatio x = 1 + Real.goldenRatio := by
  rw [Dynamics.unnormParryDensity_def]
  have hterm (n : ℕ) :
      (1 / Real.goldenRatio) ^ n *
        (if x < Dynamics.upperBetaOrbit Real.goldenRatio n then (1 : ℝ) else 0) =
        (Real.goldenRatio⁻¹) ^ n := by
    rw [upperBetaOrbit_goldenRatio]
    have hlt : x < if n % 2 = 0 then 1 else Real.goldenRatio⁻¹ := by
      split_ifs; exacts [hx.trans goldenRatio_inv_lt_one, hx]
    rw [ite_eq_left hlt, mul_one, one_div]
  simp_rw [hterm, tsum_geometric_of_lt_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one]
  refine inv_eq_of_mul_eq_one_right ?_
  calc (1 - Real.goldenRatio⁻¹) * (1 + Real.goldenRatio)
      = 1 + Real.goldenRatio - Real.goldenRatio⁻¹ - Real.goldenRatio⁻¹ * Real.goldenRatio := by ring
    _ = 1 := by
      rw [inv_mul_cancel₀ Real.goldenRatio_ne_zero, goldenRatio_inv_eq_sub_one]; ring

private lemma unnormParryDensity_goldenRatio_of_inv_le {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x)
    (hx1 : x < 1) :
    Dynamics.unnormParryDensity Real.goldenRatio x = Real.goldenRatio := by
  rw [Dynamics.unnormParryDensity_def]
  let f : ℕ → ℝ := fun n ↦ (Real.goldenRatio⁻¹) ^ n * (if n % 2 = 0 then (1 : ℝ) else 0)
  have hterm (n : ℕ) :
      (1 / Real.goldenRatio) ^ n *
        (if x < Dynamics.upperBetaOrbit Real.goldenRatio n then (1 : ℝ) else 0) = f n := by
    rw [upperBetaOrbit_goldenRatio]; dsimp only [f]
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn, ite_eq_left hx1, ite_eq_left hn, mul_one, mul_one, one_div]
    · rw [ite_eq_right hn, ite_eq_right (not_lt.mpr hx0), ite_eq_right hn, mul_zero, mul_zero]
  have heven : Summable (fun k ↦ f (2 * k)) :=
    (summable_geometric_of_lt_one (pow_nonneg goldenRatio_inv_pos.le 2)
      (pow_lt_one₀ goldenRatio_inv_pos.le goldenRatio_inv_lt_one two_ne_zero)).congr
      fun k ↦ by simp [f, pow_mul]
  have hodd : Summable (fun k ↦ f (2 * k + 1)) :=
    (show (fun k : ℕ ↦ f (2 * k + 1)) = 0 by ext k; simp [f, Nat.add_mod]) ▸ summable_zero
  simp_rw [hterm]; rw [← tsum_even_add_odd heven hodd]
  have hodd_sum : (∑' k : ℕ, f (2 * k + 1)) = 0 := by simp [f, Nat.add_mod]
  have heven_sum : (∑' k : ℕ, f (2 * k)) = ∑' k : ℕ, (Real.goldenRatio⁻¹ ^ 2) ^ k := by
    congr 1 with k; simp [f, pow_mul]
  rw [hodd_sum, add_zero, heven_sum,
    tsum_geometric_of_lt_one (pow_nonneg goldenRatio_inv_pos.le 2)
      (pow_lt_one₀ goldenRatio_inv_pos.le goldenRatio_inv_lt_one two_ne_zero)]
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio = Real.goldenRatio⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ Real.goldenRatio_ne_zero, mul_one]
  calc (1 - Real.goldenRatio⁻¹ ^ 2) * Real.goldenRatio
      = Real.goldenRatio - Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio := by ring
    _ = 1 := by rw [hsq, goldenRatio_inv_eq_sub_one]; ring

private lemma parryNormConst_goldenRatio :
    Dynamics.parryNormConst Real.goldenRatio = √5 := by
  rw [Dynamics.parryNormConst_def]
  have hunion : Ico (0 : ℝ) Real.goldenRatio⁻¹ ∪ Ico Real.goldenRatio⁻¹ 1 = Ico 0 1 :=
    Ico_union_Ico_eq_Ico goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
  have hdisj : Disjoint (Ico (0 : ℝ) Real.goldenRatio⁻¹) (Ico Real.goldenRatio⁻¹ 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hint := Dynamics.integrableOn_unnormParryDensity_Ico Real.one_lt_goldenRatio
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico
    (hint.mono_set (Ico_subset_Ico_right goldenRatio_inv_lt_one.le))
    (hint.mono_set (Ico_subset_Ico_left goldenRatio_inv_pos.le))]
  have h1 :
      ∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹, Dynamics.unnormParryDensity Real.goldenRatio x =
        Real.goldenRatio⁻¹ * (1 + Real.goldenRatio) := by
    rw [setIntegral_congr_fun measurableSet_Ico
      (fun x hx ↦ unnormParryDensity_goldenRatio_of_lt_inv hx.2), setIntegral_const,
      Real.volume_real_Ico, sub_zero, max_eq_left goldenRatio_inv_pos.le, smul_eq_mul]
  have h2 :
      ∫ x in Ico Real.goldenRatio⁻¹ 1, Dynamics.unnormParryDensity Real.goldenRatio x =
        (1 - Real.goldenRatio⁻¹) * Real.goldenRatio := by
    rw [setIntegral_congr_fun measurableSet_Ico
      (fun x hx ↦ unnormParryDensity_goldenRatio_of_inv_le hx.1 hx.2), setIntegral_const,
      Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr goldenRatio_inv_lt_one.le), smul_eq_mul]
  rw [h1, h2]
  calc Real.goldenRatio⁻¹ * (1 + Real.goldenRatio) + (1 - Real.goldenRatio⁻¹) * Real.goldenRatio
      = Real.goldenRatio + Real.goldenRatio⁻¹ := by ring
    _ = √5 := goldenRatio_add_inv_eq_sqrt_five

/-- The invariant Parry density $f_\beta$ at the golden ratio $\varphi = (1 + \sqrt{5}) / 2$. -/
noncomputable def goldenDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < Real.goldenRatio⁻¹ then (1 + Real.goldenRatio) / √5
  else if Real.goldenRatio⁻¹ ≤ x ∧ x < 1 then Real.goldenRatio / √5
  else 0
lemma goldenDensity_def (x : ℝ) :
    goldenDensity x =
      if 0 ≤ x ∧ x < Real.goldenRatio⁻¹ then (1 + Real.goldenRatio) / √5
      else if Real.goldenRatio⁻¹ ≤ x ∧ x < 1 then Real.goldenRatio / √5
      else 0 :=
  rfl
lemma goldenDensity_of_lt_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.goldenRatio⁻¹) :
    goldenDensity x = (1 + Real.goldenRatio) / √5 := by
  rw [goldenDensity_def, ite_eq_left ⟨hx0, hx1⟩]
lemma goldenDensity_of_inv_le {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x) (hx1 : x < 1) :
    goldenDensity x = Real.goldenRatio / √5 := by
  rw [goldenDensity_def, ite_eq_right (fun h ↦ not_lt.mpr hx0 h.2), ite_eq_left ⟨hx0, hx1⟩]
lemma goldenDensity_of_not_mem_Ico {x : ℝ} (hx : x ∉ Ico 0 1) : goldenDensity x = 0 := by
  rw [goldenDensity_def,
    ite_eq_right (fun h ↦ hx ⟨h.1, h.2.trans goldenRatio_inv_lt_one⟩),
    ite_eq_right (fun h ↦ hx ⟨goldenRatio_inv_pos.le.trans h.1, h.2⟩)]
lemma goldenDensity_nonneg (x : ℝ) : 0 ≤ goldenDensity x := by
  rw [goldenDensity_def]; split_ifs <;> positivity
lemma measurable_goldenDensity : Measurable goldenDensity := by
  change Measurable (fun x : ℝ ↦
    if x ∈ Ico 0 Real.goldenRatio⁻¹ then (1 + Real.goldenRatio) / √5
    else if x ∈ Ico Real.goldenRatio⁻¹ 1 then Real.goldenRatio / √5 else 0)
  exact Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

/-- On $[0, 1)$, `goldenDensity` agrees identically with
`Dynamics.parryDensity Real.goldenRatio`. -/
theorem goldenDensity_eq_parryDensity :
    ∀ x ∈ Ico 0 1, goldenDensity x = Dynamics.parryDensity Real.goldenRatio x := by
  intro x hx
  rw [Dynamics.parryDensity_def, parryNormConst_goldenRatio]
  rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
  · rw [goldenDensity_of_lt_inv hx.1 hlt, unnormParryDensity_goldenRatio_of_lt_inv hlt]
  · rw [goldenDensity_of_inv_le hge hx.2, unnormParryDensity_goldenRatio_of_inv_le hge hx.2]

lemma integrableOn_goldenDensity : IntegrableOn goldenDensity (Ico 0 1) volume :=
  (Dynamics.integrableOn_parryDensity_Ico Real.one_lt_goldenRatio).congr_fun
    (fun x hx ↦ (goldenDensity_eq_parryDensity x hx).symm) measurableSet_Ico

/-- The integral of `goldenDensity` over $[0, 1)$ equals $1$. -/
theorem setIntegral_goldenDensity : ∫ x in Ico 0 1, goldenDensity x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ico goldenDensity_eq_parryDensity]
  exact Dynamics.setIntegral_parryDensity_Ico Real.one_lt_goldenRatio

/-- The Parry invariant probability measure $P_\beta$ at the golden ratio. -/
noncomputable def goldenParryMeasure : Measure ℝ :=
  Dynamics.parryMeasure Real.goldenRatio
lemma goldenParryMeasure_def : goldenParryMeasure = Dynamics.parryMeasure Real.goldenRatio := rfl

/-- Representation of `goldenParryMeasure` as `volume.restrict (Ico 0 1)` with density
`goldenDensity`. -/
theorem goldenParryMeasure_eq_withDensity :
    goldenParryMeasure =
      (volume.restrict (Ico 0 1)).withDensity (fun x ↦ ENNReal.ofReal (goldenDensity x)) := by
  rw [goldenParryMeasure_def, Dynamics.parryMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [goldenDensity_eq_parryDensity x hx]

lemma isProbabilityMeasure_goldenParryMeasure : IsProbabilityMeasure goldenParryMeasure :=
  Dynamics.isProbabilityMeasure_parryMeasure Real.one_lt_goldenRatio

/-- `Dynamics.betaMap Real.goldenRatio` preserves `goldenParryMeasure`. -/
theorem measurePreserving_betaMap_goldenParryMeasure :
    MeasurePreserving (Dynamics.betaMap Real.goldenRatio) goldenParryMeasure goldenParryMeasure :=
  Dynamics.measurePreserving_betaMap_parryMeasure Real.one_lt_goldenRatio

end GoldenParryMeasure

section RemainderPdfAndNorms

/-- Predicate stating that `f : ℝ → ℝ` is a probability density function on $[0, 1)$:
nonnegative on $[0, 1)$, Lebesgue integrable on $[0, 1)$, and integrating to $1$. -/
def IsUnitPdf (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ico 0 1, 0 ≤ f x) ∧ IntegrableOn f (Ico 0 1) volume ∧ (∫ x in Ico 0 1, f x) = 1
lemma isUnitPdf_def (f : ℝ → ℝ) :
    IsUnitPdf f =
      ((∀ x ∈ Ico 0 1, 0 ≤ f x) ∧ IntegrableOn f (Ico 0 1) volume ∧
        (∫ x in Ico 0 1, f x) = 1) :=
  rfl
@[simp, grind =] lemma isUnitPdf_iff {f : ℝ → ℝ} :
    IsUnitPdf f ↔
      (∀ x ∈ Ico 0 1, 0 ≤ f x) ∧ IntegrableOn f (Ico 0 1) volume ∧
        (∫ x in Ico 0 1, f x) = 1 :=
  .rfl
lemma isUnitPdf_goldenDensity : IsUnitPdf goldenDensity :=
  ⟨fun x _ ↦ goldenDensity_nonneg x, integrableOn_goldenDensity, setIntegral_goldenDensity⟩

/-- The measure on $\mathbb{R}$ supported on $[0, 1)$ with Lebesgue density `ENNReal.ofReal (f x)`.
-/
noncomputable def pdfMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ico 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x))
lemma pdfMeasure_def (f : ℝ → ℝ) :
    pdfMeasure f = (volume.restrict (Ico 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl
/-- If `IsUnitPdf f`, then `pdfMeasure f` is a probability measure on $\mathbb{R}$. -/
lemma isProbabilityMeasure_pdfMeasure {f : ℝ → ℝ} (hf : IsUnitPdf f) :
    IsProbabilityMeasure (pdfMeasure f) := by
  refine ⟨?_⟩
  rw [pdfMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1
      ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ hf.1 x hx),
    hf.2.2, ENNReal.ofReal_one]
lemma pdfMeasure_goldenDensity : pdfMeasure goldenDensity = goldenParryMeasure :=
  goldenParryMeasure_eq_withDensity.symm
lemma pdfMeasure_compl_Ico_eq_zero (f : ℝ → ℝ) : pdfMeasure f (Ico 0 1)ᶜ = 0 := by
  rw [pdfMeasure_def, withDensity_apply _ measurableSet_Ico.compl,
    Measure.restrict_restrict measurableSet_Ico.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The $n$-th remainder density $f_n$ associated to a pdf $f$ on $[0, 1)$. -/
noncomputable def remainderPdf (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < Real.goldenRatio⁻¹ then
    ∑ J ∈ omegaFinset n, Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)
  else if Real.goldenRatio⁻¹ ≤ x ∧ x < 1 then
    ∑ J ∈ omegaSubFinset n 0,
      Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)
  else 0
lemma remainderPdf_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    remainderPdf f n x =
      if 0 ≤ x ∧ x < Real.goldenRatio⁻¹ then
        ∑ J ∈ omegaFinset n,
          Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)
      else if Real.goldenRatio⁻¹ ≤ x ∧ x < 1 then
        ∑ J ∈ omegaSubFinset n 0,
          Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)
      else 0 :=
  rfl
lemma remainderPdf_of_lt_inv (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < Real.goldenRatio⁻¹) :
    remainderPdf f n x =
      ∑ J ∈ omegaFinset n,
        Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) := by
  rw [remainderPdf_def, ite_eq_left ⟨hx0, hx1⟩]
lemma remainderPdf_of_inv_le (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x)
    (hx1 : x < 1) :
    remainderPdf f n x =
      ∑ J ∈ omegaSubFinset n 0,
        Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) := by
  rw [remainderPdf_def, ite_eq_right (fun h ↦ not_lt.mpr hx0 h.2), ite_eq_left ⟨hx0, hx1⟩]
lemma remainderPdf_of_not_mem_Ico (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∉ Ico 0 1) :
    remainderPdf f n x = 0 := by
  rw [remainderPdf_def,
    ite_eq_right (fun h ↦ hx ⟨h.1, h.2.trans goldenRatio_inv_lt_one⟩),
    ite_eq_right (fun h ↦ hx ⟨goldenRatio_inv_pos.le.trans h.1, h.2⟩)]

/-- The $L^1([0, 1))$ norm $\|g\|_1 = \int_{[0, 1)} |g(x)|\,\mathrm{d}x$. -/
noncomputable def l1NormUnit (g : ℝ → ℝ) : ℝ := ∫ x in Ico 0 1, |g x|
lemma l1NormUnit_def (g : ℝ → ℝ) : l1NormUnit g = ∫ x in Ico 0 1, |g x| := rfl
/-- The supremum norm $\|g\|_\infty = \sup_{x \in [0, 1]} |g(x)|$ on $[0, 1]$. -/
noncomputable def supNormUnit (g : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |g x|) '' Icc 0 1)
lemma supNormUnit_def (g : ℝ → ℝ) : supNormUnit g = sSup ((fun x ↦ |g x|) '' Icc 0 1) := rfl
lemma supNormUnit_nonneg (g : ℝ → ℝ) : 0 ≤ supNormUnit g :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
/-- The derivative supremum norm $\|g'\|_\infty = \sup_{x \in (0, 1)} |g'(x)|$ on $(0, 1)$. -/
noncomputable def derivSupNormUnit (g : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |deriv g x|) '' Ioo 0 1)
lemma derivSupNormUnit_def (g : ℝ → ℝ) :
    derivSupNormUnit g = sSup ((fun x ↦ |deriv g x|) '' Ioo 0 1) := rfl

/-- The smooth pdf class $CD([0, 1])$: unit pdfs on $[0, 1)$ that are continuous on $[0, 1]$,
differentiable on $(0, 1)$, and have bounded derivative on $(0, 1)$. -/
def IsSmoothUnitPdf (g : ℝ → ℝ) : Prop :=
  IsUnitPdf g ∧ ContinuousOn g (Icc 0 1) ∧ DifferentiableOn ℝ g (Ioo 0 1) ∧
    BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1)
lemma isSmoothUnitPdf_def (g : ℝ → ℝ) :
    IsSmoothUnitPdf g =
      (IsUnitPdf g ∧ ContinuousOn g (Icc 0 1) ∧ DifferentiableOn ℝ g (Ioo 0 1) ∧
        BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1)) :=
  rfl
@[simp, grind =] lemma isSmoothUnitPdf_iff {g : ℝ → ℝ} :
    IsSmoothUnitPdf g ↔
      IsUnitPdf g ∧ ContinuousOn g (Icc 0 1) ∧ DifferentiableOn ℝ g (Ioo 0 1) ∧
        BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1) :=
  .rfl
/-- The constant function `1` belongs to `IsSmoothUnitPdf`. -/
lemma isSmoothUnitPdf_const_one : IsSmoothUnitPdf (fun _ ↦ 1) := by
  refine ⟨⟨fun _ _ ↦ zero_le_one, integrableOn_const (hs := by simp) (hC := by simp), ?_⟩,
    continuousOn_const, differentiableOn_const _, ⟨0, by rintro _ ⟨x, _, rfl⟩; simp⟩⟩
  simp [Real.volume_real_Ico]
lemma derivSupNormUnit_nonneg (g : ℝ → ℝ) : 0 ≤ derivSupNormUnit g :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
lemma abs_deriv_le_derivSupNormUnit {g : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    |deriv g x| ≤ derivSupNormUnit g :=
  le_csSup hbdd ⟨x, hx, rfl⟩
lemma IsSmoothUnitPdf.abs_deriv_le_derivSupNormUnit {g : ℝ → ℝ} (hg : IsSmoothUnitPdf g)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : |deriv g x| ≤ derivSupNormUnit g :=
  Papers.arxiv_2312_09652.abs_deriv_le_derivSupNormUnit hg.2.2.2 hx

private lemma abs_sub_le_derivSupNormUnit_mul_of_lt {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 1)) (hd : DifferentiableOn ℝ g (Ioo 0 1))
    (hbdd : BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1)) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    |g y - g x| ≤ derivSupNormUnit g * |y - x| := by
  obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hxy
    (hc.mono (Icc_subset_Icc hx.1 hy.2)) fun z hz ↦
      (hd z (Ioo_subset_Ioo hx.1 hy.2 hz)).differentiableAt
        (isOpen_Ioo.mem_nhds (Ioo_subset_Ioo hx.1 hy.2 hz)) |>.hasDerivAt
  rw [show g y - g x = deriv g c * (y - x) by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')], abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_deriv_le_derivSupNormUnit hbdd (Ioo_subset_Ioo hx.1 hy.2 hcI)) (abs_nonneg _)

/-- Mean value inequality on `[0, 1]`: a function continuous on `[0, 1]` and differentiable on
`(0, 1)` with bounded derivative satisfies `|g x - g y| ≤ derivSupNormUnit g * |x - y|`. -/
theorem abs_sub_le_derivSupNormUnit_mul {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hd : DifferentiableOn ℝ g (Ioo 0 1)) (hbdd : BddAbove ((fun x ↦ |deriv g x|) '' Ioo 0 1))
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |g x - g y| ≤ derivSupNormUnit g * |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (g x), abs_sub_comm x y]
    exact abs_sub_le_derivSupNormUnit_mul_of_lt hc hd hbdd hx hy hlt
  · simp
  · exact abs_sub_le_derivSupNormUnit_mul_of_lt hc hd hbdd hy hx hgt

/-- Mean value inequality on `[0, 1]` for functions in `IsSmoothUnitPdf`. -/
theorem IsSmoothUnitPdf.abs_sub_le_derivSupNormUnit_mul {g : ℝ → ℝ} (hg : IsSmoothUnitPdf g)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |g x - g y| ≤ derivSupNormUnit g * |x - y| :=
  Papers.arxiv_2312_09652.abs_sub_le_derivSupNormUnit_mul hg.2.1 hg.2.2.1 hg.2.2.2 hx hy

lemma l1NormUnit_nonneg (g : ℝ → ℝ) : 0 ≤ l1NormUnit g :=
  integral_nonneg fun _ ↦ abs_nonneg _
lemma l1NormUnit_sub_comm (f g : ℝ → ℝ) : l1NormUnit (f - g) = l1NormUnit (g - f) := by
  simp only [l1NormUnit_def, Pi.sub_apply, abs_sub_comm]

private lemma integrableOn_abs_sub {f g : ℝ → ℝ}
    (hfg : IntegrableOn (f - g) (Ico 0 1) volume) :
    IntegrableOn (fun x ↦ |f x - g x|) (Ico 0 1) volume := by
  have hi : Integrable (fun x ↦ |f x - g x|) (volume.restrict (Ico 0 1)) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hfg.integrable.norm
  exact hi

/-- Triangle inequality for `l1NormUnit` under integrability on $[0, 1)$. -/
lemma l1NormUnit_sub_le_add {f g h : ℝ → ℝ}
    (hfg : IntegrableOn (f - g) (Ico 0 1) volume)
    (hgh : IntegrableOn (g - h) (Ico 0 1) volume) :
    l1NormUnit (f - h) ≤ l1NormUnit (f - g) + l1NormUnit (g - h) := by
  have hfh : IntegrableOn (f - h) (Ico 0 1) volume :=
    (show f - h = (f - g) + (g - h) by ext x; simp) ▸ hfg.add hgh
  have ha1 := integrableOn_abs_sub hfg
  have ha2 := integrableOn_abs_sub hgh
  have ha3 := integrableOn_abs_sub hfh
  simp only [l1NormUnit_def, Pi.sub_apply]
  rw [← integral_add ha1 ha2]
  exact setIntegral_mono_on ha3 (ha1.add ha2) measurableSet_Ico
    fun x _ ↦ abs_sub_le (f x) (g x) (h x)

end RemainderPdfAndNorms

section TotalVariation

/-- Total variation distance on Borel subsets of $[0, 1)$. -/
noncomputable def tvDistUnit (μ ν : Measure ℝ) : ℝ :=
  sSup ((fun A : Set ℝ ↦ |μ.real A - ν.real A|) '' {A | MeasurableSet A ∧ A ⊆ Ico 0 1})
lemma tvDistUnit_def (μ ν : Measure ℝ) :
    tvDistUnit μ ν =
      sSup ((fun A : Set ℝ ↦ |μ.real A - ν.real A|) '' {A | MeasurableSet A ∧ A ⊆ Ico 0 1}) :=
  rfl
lemma tvDistUnit_nonneg (μ ν : Measure ℝ) : 0 ≤ tvDistUnit μ ν :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
lemma tvDistUnit_comm (μ ν : Measure ℝ) : tvDistUnit μ ν = tvDistUnit ν μ := by
  simp only [tvDistUnit_def, abs_sub_comm]

/-- For finite measures `μ` and `ν`, `|μ.real A - ν.real A|` is bounded by `tvDistUnit μ ν`
for every measurable `A ⊆ [0, 1)`. -/
theorem abs_measureReal_sub_le_tvDistUnit {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Ico 0 1) :
    |μ.real A - ν.real A| ≤ tvDistUnit μ ν := by
  rw [tvDistUnit_def]
  refine le_csSup ⟨μ.real univ + ν.real univ, ?_⟩ ⟨A, ⟨hA, hAI⟩, rfl⟩
  rintro _ ⟨B, _, rfl⟩
  have h1 : |μ.real B - ν.real B| ≤ μ.real B + ν.real B := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := B),
      measureReal_nonneg (μ := ν) (s := B)]
  exact h1.trans (add_le_add (measureReal_mono (subset_univ B) (measure_ne_top μ univ))
    (measureReal_mono (subset_univ B) (measure_ne_top ν univ)))

end TotalVariation

end Papers.arxiv_2312_09652
