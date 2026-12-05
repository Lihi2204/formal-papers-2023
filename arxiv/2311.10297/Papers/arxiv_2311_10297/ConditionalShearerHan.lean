module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.ConditionalPolymatroid

/-!
# Conditional Shearer's Covering Inequality, Conditional Han's Inequality, and Entropy Helpers

Formalization of Lemmas 4 and 5 (`\Label{LH10}`, `\Label{ZBX}`, `\Label{Lemma-1}`,
`\Label{eq:Lemma-11}`) of Masahito Hayashi, *"Secure network coding with adaptive and active
attack"* (`arXiv:2311.10297v1`), Section 10.2 (`\Label{S8}`), together with reusable conditional
entropy chain-rule, data-processing, and independence lemmas used in the operational capacity
converses for $r$-wiretap networks and multi-layer unicast relay networks.

## Main declarations

- `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_def`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_nonneg`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_empty`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_univ`:
  base-2 wrapper around `InformationTheory.subsetCondEntropyRVReal`.
- `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_mul_univ_le_sum_of_le`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_mul_univ_le_sum`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_mul_full_le_sum`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_mul_univ_le_sum`:
  conditional Shearer's covering inequality (`\Label{Lemma-1}`, `\Label{eq:Lemma-11}`).
- `Papers.arxiv_2311_10297.card_filter_mem_powersetCard_fin`,
  `Papers.arxiv_2311_10297.choose_pred_eq_div_mul_choose_sub`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_han_ineq`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_han_eq`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_han_full`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVBase2_han_full`,
  `Papers.arxiv_2311_10297.avg_residual_subsetCondEntropyRVReal_le`,
  `Papers.arxiv_2311_10297.exists_subset_residual_subsetCondEntropyRVReal_le`:
  conditional Han's inequality (`\Label{LH10}`, `\Label{ZBX}`) and residual entropy contraction.
- `Papers.arxiv_2311_10297.condEntropyRVReal_comp_le_left`,
  `Papers.arxiv_2311_10297.condEntropyRVReal_sub_comp_eq`,
  `Papers.arxiv_2311_10297.condEntropyRVReal_eq_shannonEntropyRVReal_prod_of_indep`,
  `Papers.arxiv_2311_10297.subsetCondEntropyRVReal_sub_subset_eq`,
  `Papers.arxiv_2311_10297.condEntropyRVReal_compl_le_mul_log_general`,
  `Papers.arxiv_2311_10297.condEntropyRVReal_compl_le_mul_log`:
  data-processing, subset chain-rule, cardinality, and independent-side-information lemmas.

## Source correspondence

In `Hayashi2.tex` (`\Label{S8}`, lines 893–942):
- Lemma 5 (`\Label{Lemma-1}`, `\Label{eq:Lemma-11}`):
  `subsetCondEntropyRVReal_mul_univ_le_sum_of_le`, `subsetCondEntropyRVReal_mul_univ_le_sum`,
  `subsetCondEntropyRVReal_mul_full_le_sum`, `subsetCondEntropyRVBase2_mul_univ_le_sum`.
- Lemma 4 (`\Label{LH10}`, `\Label{ZBX}`):
  `card_filter_mem_powersetCard_fin`, `choose_pred_eq_div_mul_choose_sub`,
  `subsetCondEntropyRVReal_han_ineq`, `subsetCondEntropyRVReal_han_eq`,
  `subsetCondEntropyRVReal_han_full`, `subsetCondEntropyRVBase2_han_full`,
  `avg_residual_subsetCondEntropyRVReal_le`, `exists_subset_residual_subsetCondEntropyRVReal_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_10297

/-! ### Base-2 conditional subset joint Shannon entropy -/

section ConditionalSubsetEntropy

variable {Ω I α : Type*} [MeasurableSpace Ω]
  {β : I → Type*} [Fintype α] [MeasurableSpace α]
  [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]

/-- Conditional joint Shannon entropy in base-2 bits
$H_{P,2}(Y_S \mid X) = H_P(Y_S \mid X) / \log 2$ of the coordinate subtuple
$Y_S = (Y_i)_{i \in S}$ given $X$. -/
def subsetCondEntropyRVBase2 (Y : ∀ i : I, Ω → β i) (X : Ω → α) (P : Measure Ω)
    (S : Finset I) : ℝ :=
  InformationTheory.subsetCondEntropyRVReal Y X P S / Real.log 2

/-- Definitional unfolding of `subsetCondEntropyRVBase2`. -/
lemma subsetCondEntropyRVBase2_def (Y : ∀ i : I, Ω → β i) (X : Ω → α) (P : Measure Ω)
    (S : Finset I) :
    subsetCondEntropyRVBase2 Y X P S =
      InformationTheory.subsetCondEntropyRVReal Y X P S / Real.log 2 := by rfl

/-- Base-2 conditional subset joint Shannon entropy is nonnegative on a finite measure space. -/
theorem subsetCondEntropyRVBase2_nonneg [MeasurableSingletonClass α]
    [∀ i, MeasurableSingletonClass (β i)] (Y : ∀ i : I, Ω → β i) (X : Ω → α) (P : Measure Ω)
    [IsFiniteMeasure P] (S : Finset I) :
    0 ≤ subsetCondEntropyRVBase2 Y X P S :=
  div_nonneg (InformationTheory.subsetCondEntropyRVReal_nonneg Y X P S)
    (Real.log_nonneg (by norm_num))

/-- Base-2 conditional subset joint Shannon entropy of the empty subset vanishes. -/
@[simp, grind =]
theorem subsetCondEntropyRVBase2_empty (Y : ∀ i : I, Ω → β i) (X : Ω → α) (P : Measure Ω) :
    subsetCondEntropyRVBase2 Y X P ∅ = 0 := by
  simp [subsetCondEntropyRVBase2_def]

/-- Base-2 version of `InformationTheory.subsetCondEntropyRVReal_univ`. -/
@[simp, grind =]
theorem subsetCondEntropyRVBase2_univ [DecidableEq I] [Fintype I] [MeasurableSingletonClass α]
    [∀ i, MeasurableSingletonClass (β i)] {Y : ∀ i : I, Ω → β i} {X : Ω → α} {P : Measure Ω}
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    subsetCondEntropyRVBase2 Y X P Finset.univ =
      InformationTheory.condEntropyRVReal (fun ω i ↦ Y i ω) X P / Real.log 2 := by
  rw [subsetCondEntropyRVBase2_def, InformationTheory.subsetCondEntropyRVReal_univ hY hX]

end ConditionalSubsetEntropy

/-! ### Conditional Shearer's covering inequality and conditional Han's inequality -/

section ConditionalShearerAndHan

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Conditional Shearer's inequality (lower-bounded degree form)**: for any collection
`𝒮 : Finset (Finset (Fin k))` of subsets of `Fin k` such that every `a : Fin k` is contained in at
least `h` members of `𝒮`,
`h * H_P(Y_{[k]} | X) ≤ ∑ S ∈ 𝒮, H_P(Y_S | X)`. -/
theorem subsetCondEntropyRVReal_mul_univ_le_sum_of_le {k : ℕ} {β : Fin k → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P)
    (𝒮 : Finset (Finset (Fin k))) {h : ℕ}
    (hcov : ∀ a : Fin k, h ≤ (𝒮.filter (fun S ↦ a ∈ S)).card) :
    (h : ℝ) * InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ ≤
      ∑ S ∈ 𝒮, InformationTheory.subsetCondEntropyRVReal Y X P S :=
  (InformationTheory.isPolymatroidRank_subsetCondEntropyRVReal hY hX).natCast_mul_univ_le_sum
    𝒮 id hcov

/-- **Conditional Shearer's inequality (exact degree form)**: for any collection
`𝒮 : Finset (Finset (Fin k))` of subsets of `Fin k` such that every `a : Fin k` is contained in
exactly `h` members of `𝒮`,
`h * H_P(Y_{[k]} | X) ≤ ∑ S ∈ 𝒮, H_P(Y_S | X)`. -/
theorem subsetCondEntropyRVReal_mul_univ_le_sum {k : ℕ} {β : Fin k → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P)
    (𝒮 : Finset (Finset (Fin k))) {h : ℕ}
    (hcov : ∀ a : Fin k, (𝒮.filter (fun S ↦ a ∈ S)).card = h) :
    (h : ℝ) * InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ ≤
      ∑ S ∈ 𝒮, InformationTheory.subsetCondEntropyRVReal Y X P S :=
  (InformationTheory.isPolymatroidRank_subsetCondEntropyRVReal hY hX).natCast_mul_univ_le_sum
    𝒮 id fun a ↦ (hcov a).ge

/-- Full-tuple formulation of conditional Shearer's inequality in nats. -/
theorem subsetCondEntropyRVReal_mul_full_le_sum {k : ℕ} {β : Fin k → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P)
    (𝒮 : Finset (Finset (Fin k))) {h : ℕ}
    (hcov : ∀ a : Fin k, (𝒮.filter (fun S ↦ a ∈ S)).card = h) :
    (h : ℝ) * InformationTheory.condEntropyRVReal (fun ω i ↦ Y i ω) X P ≤
      ∑ S ∈ 𝒮, InformationTheory.subsetCondEntropyRVReal Y X P S := by
  rw [← InformationTheory.subsetCondEntropyRVReal_univ hY hX]
  exact subsetCondEntropyRVReal_mul_univ_le_sum hY hX 𝒮 hcov

/-- Base-2 formulation of conditional Shearer's inequality. -/
theorem subsetCondEntropyRVBase2_mul_univ_le_sum {k : ℕ} {β : Fin k → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P)
    (𝒮 : Finset (Finset (Fin k))) {h : ℕ}
    (hcov : ∀ a : Fin k, (𝒮.filter (fun S ↦ a ∈ S)).card = h) :
    (h : ℝ) * subsetCondEntropyRVBase2 Y X P Finset.univ ≤
      ∑ S ∈ 𝒮, subsetCondEntropyRVBase2 Y X P S := by
  simp only [subsetCondEntropyRVBase2_def, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (subsetCondEntropyRVReal_mul_univ_le_sum hY hX 𝒮 hcov)
    (Real.log_nonneg (by norm_num))

/-- Every element `a : Fin k` is contained in exactly `Nat.choose (k - 1) (r - 1)` members of
`(Finset.univ : Finset (Fin k)).powersetCard r` for `1 ≤ r`. -/
theorem card_filter_mem_powersetCard_fin {k r : ℕ} (hr1 : 1 ≤ r) (a : Fin k) :
    (((Finset.univ : Finset (Fin k)).powersetCard r).filter (fun S ↦ a ∈ S)).card =
      Nat.choose (k - 1) (r - 1) := by
  have hbij : (((Finset.univ : Finset (Fin k)).powersetCard r).filter (fun S ↦ a ∈ S)).card =
      ((Finset.univ.erase a : Finset (Fin k)).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      refine ⟨Finset.erase_subset_erase a (Finset.subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
    · intro T hT
      simp only [Finset.mem_powersetCard, Finset.subset_erase] at hT
      refine ⟨insert a T, ?_, Finset.erase_insert hT.1.2⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hT.1.2, hT.2, Nat.sub_add_cancel hr1]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

/-- Binomial coefficient identity $\binom{k - 1}{r - 1} = \frac{r}{k} \binom{k}{k - r}$ for
$1 \le r \le k$. -/
theorem choose_pred_eq_div_mul_choose_sub {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (Nat.choose (k - 1) (r - 1) : ℝ) =
      ((r : ℝ) / (k : ℝ)) * (Nat.choose k (k - r) : ℝ) := by
  have hk_pos : 0 < k := lt_of_lt_of_le hr1 hrk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hnat : k * Nat.choose (k - 1) (r - 1) = Nat.choose k r * r := by
    have h1 := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
    rwa [Nat.sub_add_cancel hk_pos, Nat.sub_add_cancel hr1] at h1
  have hreal : (k : ℝ) * (Nat.choose (k - 1) (r - 1) : ℝ) =
      (Nat.choose k r : ℝ) * (r : ℝ) := by exact_mod_cast hnat
  rw [Nat.choose_symm hrk, div_mul_eq_mul_div, eq_div_iff hk_ne]
  linarith

/-- **Conditional Han's inequality (binomial form)**: for $1 \le r$,
$\binom{k - 1}{r - 1} H_P(Y_{[k]} \mid X) \le \sum_{S \in \binom{[k]}{r}} H_P(Y_S \mid X)$. -/
theorem subsetCondEntropyRVReal_han_ineq {k r : ℕ} (hr1 : 1 ≤ r)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    (Nat.choose (k - 1) (r - 1) : ℝ) *
        InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ ≤
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        InformationTheory.subsetCondEntropyRVReal Y X P S :=
  subsetCondEntropyRVReal_mul_univ_le_sum hY hX
    ((Finset.univ : Finset (Fin k)).powersetCard r)
    (card_filter_mem_powersetCard_fin hr1)

omit [MeasurableSingletonClass α] in
/-- Exact binomial equality in conditional Han's inequality:
$\binom{k - 1}{r - 1} H_P(Y_{[k]} \mid X) =
\frac{r}{k} \binom{k}{k - r} H_P(Y_{[k]} \mid X)$. -/
theorem subsetCondEntropyRVReal_han_eq {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    (Y : ∀ i : Fin k, Ω → β i) (X : Ω → α) (P : Measure Ω) :
    (Nat.choose (k - 1) (r - 1) : ℝ) *
        InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ =
      ((r : ℝ) / (k : ℝ)) * (Nat.choose k (k - r) : ℝ) *
        InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ := by
  rw [choose_pred_eq_div_mul_choose_sub hr1 hrk]

/-- Combined conditional Han's inequality and binomial identity in nats:
$\sum_{S \in \binom{[k]}{r}} H_P(Y_S \mid X) \ge \binom{k-1}{r-1} H_P(Y_{[k]} \mid X) =
\frac{r}{k} \binom{k}{k-r} H_P(Y_{[k]} \mid X)$. -/
theorem subsetCondEntropyRVReal_han_full {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    (Nat.choose (k - 1) (r - 1) : ℝ) *
          InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ ≤
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          InformationTheory.subsetCondEntropyRVReal Y X P S ∧
      (Nat.choose (k - 1) (r - 1) : ℝ) *
          InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ =
        ((r : ℝ) / (k : ℝ)) * (Nat.choose k (k - r) : ℝ) *
          InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ :=
  ⟨subsetCondEntropyRVReal_han_ineq hr1 hY hX,
    subsetCondEntropyRVReal_han_eq hr1 hrk Y X P⟩

/-- Base-2 combined conditional Han's inequality and binomial identity. -/
theorem subsetCondEntropyRVBase2_han_full {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    (Nat.choose (k - 1) (r - 1) : ℝ) * subsetCondEntropyRVBase2 Y X P Finset.univ ≤
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, subsetCondEntropyRVBase2 Y X P S ∧
      (Nat.choose (k - 1) (r - 1) : ℝ) * subsetCondEntropyRVBase2 Y X P Finset.univ =
        ((r : ℝ) / (k : ℝ)) * (Nat.choose k (k - r) : ℝ) *
          subsetCondEntropyRVBase2 Y X P Finset.univ :=
  ⟨subsetCondEntropyRVBase2_mul_univ_le_sum hY hX
      ((Finset.univ : Finset (Fin k)).powersetCard r)
      (card_filter_mem_powersetCard_fin hr1),
    by rw [choose_pred_eq_div_mul_choose_sub hr1 hrk]⟩

/-- **Single-layer residual conditional entropy contraction**: for any $0 < k$ and $r \le k$,
averaging the residual conditional entropy $H_P(Y_{[k]} \mid X) - H_P(Y_S \mid X)$ over all
$S \in \binom{[k]}{r}$ contracts by at most $\frac{k - r}{k}$:
$\binom{k}{r}^{-1} \sum_{S \in \binom{[k]}{r}} (H_P(Y_{[k]} \mid X) - H_P(Y_S \mid X)) \le
\frac{k - r}{k} H_P(Y_{[k]} \mid X)$. -/
theorem avg_residual_subsetCondEntropyRVReal_le {k r : ℕ} (hk : 0 < k) (hrk : r ≤ k)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        (InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ -
          InformationTheory.subsetCondEntropyRVReal Y X P S)) /
      (Nat.choose k r : ℝ) ≤
      (((k - r : ℕ) : ℝ) / (k : ℝ)) *
        InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ := by
  set f := InformationTheory.subsetCondEntropyRVReal Y X P
  have hch_pos : (0 : ℝ) < (Nat.choose k r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrk)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcard : ((Finset.univ : Finset (Fin k)).powersetCard r).card = Nat.choose k r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hch_pos.ne']
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hps0 : (Finset.univ : Finset (Fin k)).powersetCard 0 = {∅} :=
      Finset.powersetCard_zero _
    have hf0 : f ∅ = 0 := InformationTheory.subsetCondEntropyRVReal_empty Y X P
    rw [hps0, Finset.sum_singleton, hf0, zero_div, sub_zero, Nat.sub_zero, div_self hk_ne, one_mul]
  · have hanti :=
      (InformationTheory.isPolymatroidRank_subsetCondEntropyRVReal hY hX).polymatroidSubsetAvg_anti
        (j := r) (k := Fintype.card (Fin k)) hr_pos (by simpa using hrk) le_rfl
    rw [InformationTheory.polymatroidSubsetAvg_card, InformationTheory.polymatroidSubsetAvg_def,
      Fintype.card_fin, ← Finset.sum_div] at hanti
    change f Finset.univ / (k : ℝ) ≤
      ((∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f S) / (r : ℝ)) /
        (Nat.choose k r : ℝ) at hanti
    have hr_pos' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hmul := mul_le_mul_of_nonneg_left hanti hr_pos'.le
    have hLHS : (r : ℝ) * (f Finset.univ / (k : ℝ)) =
        ((r : ℝ) / (k : ℝ)) * f Finset.univ := by ring
    have hRHS : (r : ℝ) *
        (((∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f S) / (r : ℝ)) /
          (Nat.choose k r : ℝ)) =
        (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, f S) / (Nat.choose k r : ℝ) := by
      field_simp [hr_pos'.ne', hch_pos.ne']
    rw [hLHS, hRHS] at hmul
    have hsub : ((k - r : ℕ) : ℝ) / (k : ℝ) = 1 - (r : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hrk, sub_div, div_self hk_ne]
    rw [hsub]
    linarith

/-- By averaging over $\binom{[k]}{r}$, there exists a wiretapped subset
$S \subseteq \mathrm{Fin}\,k$ of cardinality $r$ whose residual conditional entropy satisfies
$H_P(Y_{[k]} \mid X) - H_P(Y_S \mid X) \le \frac{k - r}{k} H_P(Y_{[k]} \mid X)$. -/
theorem exists_subset_residual_subsetCondEntropyRVReal_le {k r : ℕ} (hk : 0 < k) (hrk : r ≤ k)
    {β : Fin k → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (β i)]
    {Y : ∀ i : Fin k, Ω → β i} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) :
    ∃ S : Finset (Fin k), S.card = r ∧
      InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ -
          InformationTheory.subsetCondEntropyRVReal Y X P S ≤
        (((k - r : ℕ) : ℝ) / (k : ℝ)) *
          InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ := by
  let 𝒮 := (Finset.univ : Finset (Fin k)).powersetCard r
  have hcard : 𝒮.card = Nat.choose k r := by
    dsimp [𝒮]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_pos : 0 < Nat.choose k r := Nat.choose_pos hrk
  have hne : 𝒮.Nonempty := Finset.card_pos.mp (hcard ▸ hch_pos)
  have havg := avg_residual_subsetCondEntropyRVReal_le hk hrk hY hX
  rw [div_le_iff₀ (Nat.cast_pos.mpr hch_pos)] at havg
  have hsum : ∑ S ∈ 𝒮,
      (InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ -
        InformationTheory.subsetCondEntropyRVReal Y X P S) ≤
      ∑ _S ∈ 𝒮, (((k - r : ℕ) : ℝ) / (k : ℝ)) *
        InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm (Nat.choose k r : ℝ)]
    exact havg
  obtain ⟨S, hS_mem, hS_le⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨S, (Finset.mem_powersetCard.mp hS_mem).2, hS_le⟩

end ConditionalShearerAndHan

/-! ### Reusable conditional entropy helpers for operational network converses -/

section EntropyConverseHelpers

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- **Deterministic post-processing reduces conditional entropy**: for any measurable function
`f : α → β`, $H_P(f(U) \mid W) \le H_P(U \mid W)$. -/
theorem condEntropyRVReal_comp_le_left {U : Ω → α} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hW : AEMeasurable W P)
    {f : α → β} (hf : Measurable f) :
    InformationTheory.condEntropyRVReal (f ∘ U) W P ≤
      InformationTheory.condEntropyRVReal U W P := by
  have hfU : AEMeasurable (f ∘ U) P := hf.comp_aemeasurable hU
  have h1 := InformationTheory.condEntropyRVReal_prod_left hfU hU hW
  have h2 := InformationTheory.condEntropyRVReal_prod_left hU hfU hW
  have hswap : InformationTheory.condEntropyRVReal (fun ω ↦ ((f ∘ U) ω, U ω)) W P =
      InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, (f ∘ U) ω)) W P := by
    let e : (β × α) ≃ᵐ (α × β) := MeasurableEquiv.prodComm
    change InformationTheory.condEntropyRVReal (e.symm ∘ fun ω ↦ (U ω, (f ∘ U) ω)) W P = _
    exact InformationTheory.condEntropyRVReal_comp_equiv_left e.symm (hU.prodMk hfU) hW
  have hzero : InformationTheory.condEntropyRVReal (f ∘ U) (fun ω ↦ (U ω, W ω)) P = 0 := by
    have hcomp : (f ∘ U) = (f ∘ Prod.fst) ∘ (fun ω ↦ (U ω, W ω)) := rfl
    rw [hcomp]
    exact InformationTheory.condEntropyRVReal_comp_self (hf.comp measurable_fst) (hU.prodMk hW)
  have hnn : 0 ≤ InformationTheory.condEntropyRVReal U (fun ω ↦ ((f ∘ U) ω, W ω)) P :=
    InformationTheory.condEntropyRVReal_nonneg _ _ P
  linarith

/-- **Conditional chain rule for deterministic projections**: if `g : α → β` is measurable, then
$H_P(U \mid W) - H_P(g(U) \mid W) = H_P(U \mid (g(U), W))$. -/
theorem condEntropyRVReal_sub_comp_eq {U : Ω → α} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hW : AEMeasurable W P)
    {g : α → β} (hg : Measurable g) :
    InformationTheory.condEntropyRVReal U W P -
        InformationTheory.condEntropyRVReal (g ∘ U) W P =
      InformationTheory.condEntropyRVReal U (fun ω ↦ (g (U ω), W ω)) P := by
  have hgU : AEMeasurable (g ∘ U) P := hg.comp_aemeasurable hU
  have h1 := InformationTheory.condEntropyRVReal_prod_left hU hgU hW
  have h2 := InformationTheory.condEntropyRVReal_prod_left hgU hU hW
  have hswap : InformationTheory.condEntropyRVReal (fun ω ↦ (U ω, (g ∘ U) ω)) W P =
      InformationTheory.condEntropyRVReal (fun ω ↦ ((g ∘ U) ω, U ω)) W P := by
    let e : (α × β) ≃ᵐ (β × α) := MeasurableEquiv.prodComm
    change InformationTheory.condEntropyRVReal (e.symm ∘ fun ω ↦ ((g ∘ U) ω, U ω)) W P = _
    exact InformationTheory.condEntropyRVReal_comp_equiv_left e.symm (hgU.prodMk hU) hW
  have hzero : InformationTheory.condEntropyRVReal (g ∘ U) (fun ω ↦ (U ω, W ω)) P = 0 := by
    have hcomp : (g ∘ U) = (g ∘ Prod.fst) ∘ (fun ω ↦ (U ω, W ω)) := rfl
    rw [hcomp]
    exact InformationTheory.condEntropyRVReal_comp_self (hg.comp measurable_fst) (hU.prodMk hW)
  dsimp only [Function.comp_def] at h1 h2 hswap hzero ⊢
  linarith

/-- **Independent side information preserves conditional independence**: if `(M, Z)` is independent
of `R` and `M` is independent of `Z` (i.e. $H_P(M \mid Z) = H_P(M)$), then
$H_P(M \mid (Z, R)) = H_P(M)$. -/
theorem condEntropyRVReal_eq_shannonEntropyRVReal_prod_of_indep {M : Ω → α} {Z : Ω → β}
    {R : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : AEMeasurable M P) (hZ : AEMeasurable Z P) (hR : AEMeasurable R P)
    (hMZ_indep : (fun ω ↦ (M ω, Z ω)) ⟂ᵢ[P] R)
    (hsec : InformationTheory.condEntropyRVReal M Z P =
      InformationTheory.shannonEntropyRVReal M P) :
    InformationTheory.condEntropyRVReal M (fun ω ↦ (Z ω, R ω)) P =
      InformationTheory.shannonEntropyRVReal M P := by
  have hZ_indep : Z ⟂ᵢ[P] R := hMZ_indep.comp measurable_snd measurable_id
  have h1 :=
    (InformationTheory.shannonEntropyRVReal_prod_eq_add_iff (hM.prodMk hZ) hR).mpr hMZ_indep
  have h2 := (InformationTheory.shannonEntropyRVReal_prod_eq_add_iff hZ hR).mpr hZ_indep
  have h3 := InformationTheory.shannonEntropyRVReal_prod_eq_right hM hZ
  have h4 := InformationTheory.shannonEntropyRVReal_prod_eq_right hM (hZ.prodMk hR)
  have hassoc : InformationTheory.shannonEntropyRVReal (fun ω ↦ ((M ω, Z ω), R ω)) P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ (M ω, (Z ω, R ω))) P := by
    let e : ((α × β) × γ) ≃ᵐ (α × (β × γ)) := MeasurableEquiv.prodAssoc
    change InformationTheory.shannonEntropyRVReal
        (e.symm ∘ fun ω ↦ (M ω, (Z ω, R ω))) P = _
    exact InformationTheory.shannonEntropyRVReal_comp_equiv e.symm (hM.prodMk (hZ.prodMk hR))
  linarith

/-- **Residual subset conditional entropy equals conditioning on the subset**: for any finite index
type `Fin k`, subset `S : Finset (Fin k)`, and conditioning variable `X`,
$H_P(Y_{[k]} \mid X) - H_P(Y_S \mid X) = H_P(Y_{[k]} \mid (Y_S, X))$. -/
theorem subsetCondEntropyRVReal_sub_subset_eq {k : ℕ} {δ : Fin k → Type*}
    [∀ i, Fintype (δ i)] [∀ i, MeasurableSpace (δ i)] [∀ i, MeasurableSingletonClass (δ i)]
    {Y : ∀ i : Fin k, Ω → δ i} {X : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i, AEMeasurable (Y i) P) (hX : AEMeasurable X P) (S : Finset (Fin k)) :
    InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ -
        InformationTheory.subsetCondEntropyRVReal Y X P S =
      InformationTheory.condEntropyRVReal (fun ω i ↦ Y i ω)
        (fun ω ↦ (fun i : ↥S ↦ Y i.1 ω, X ω)) P := by
  have huniv : InformationTheory.subsetCondEntropyRVReal Y X P Finset.univ =
      InformationTheory.condEntropyRVReal (fun ω i ↦ Y i ω) X P :=
    InformationTheory.subsetCondEntropyRVReal_univ hY hX
  have hS : InformationTheory.subsetCondEntropyRVReal Y X P S =
      InformationTheory.condEntropyRVReal (fun ω (i : ↥S) ↦ Y i.1 ω) X P :=
    InformationTheory.subsetCondEntropyRVReal_eq_condEntropyRVReal Y X P S
  rw [huniv, hS]
  let g : (∀ i : Fin k, δ i) → (∀ i : ↥S, δ i.1) := fun f i ↦ f i.1
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have h := condEntropyRVReal_sub_comp_eq (α := ∀ i : Fin k, δ i) (β := ∀ i : ↥S, δ i.1)
    (U := fun ω i ↦ Y i ω) (W := X) (P := P) (AEMeasurable.of_eval hY) hX hg
  simpa only [g, Function.comp_def] using h

private def finsetComplProdMeasurableEquiv {I : Type*} [Fintype I] [DecidableEq I] {δ : Type*}
    [MeasurableSpace δ] (S : Finset I) : (I → δ) ≃ᵐ ((↥S → δ) × (↥Sᶜ → δ)) where
  toEquiv :=
    { toFun := fun f ↦ (fun e ↦ f e.1, fun e ↦ f e.1)
      invFun := fun p e ↦ if h : e ∈ S then p.1 ⟨e, h⟩ else p.2 ⟨e, Finset.mem_compl.mpr h⟩
      left_inv := fun f ↦ by ext e; by_cases h : e ∈ S <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ by
        ext1
        · ext ⟨e, he⟩; simp [he]
        · ext ⟨e, he⟩; simp [Finset.mem_compl.mp he] }
  measurable_toFun :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    change Measurable (fun p : (↥S → δ) × (↥Sᶜ → δ) ↦
      if h : e ∈ S then p.1 ⟨e, h⟩ else p.2 ⟨e, Finset.mem_compl.mpr h⟩)
    by_cases h : e ∈ S
    · have heq : (fun p : (↥S → δ) × (↥Sᶜ → δ) ↦
          if h' : e ∈ S then p.1 ⟨e, h'⟩ else p.2 ⟨e, Finset.mem_compl.mpr h'⟩) =
          (fun g : ↥S → δ ↦ g ⟨e, h⟩) ∘ Prod.fst := by funext p; split_ifs; rfl
      rw [heq]; exact (measurable_pi_apply (⟨e, h⟩ : ↥S)).comp measurable_fst
    · have heq : (fun p : (↥S → δ) × (↥Sᶜ → δ) ↦
          if h' : e ∈ S then p.1 ⟨e, h'⟩ else p.2 ⟨e, Finset.mem_compl.mpr h'⟩) =
          (fun g : ↥Sᶜ → δ ↦ g ⟨e, Finset.mem_compl.mpr h⟩) ∘ Prod.snd := by
        funext p; split_ifs; rfl
      rw [heq]; exact (measurable_pi_apply (⟨e, Finset.mem_compl.mpr h⟩ : ↥Sᶜ)).comp measurable_snd

/-- Residual conditional entropy bound on an arbitrary finite index set `I`: for any family
$Y : I \to \Omega \to (\mathrm{Fin}\,n \to A)$ and any subset $S \subseteq I$ of cardinality $r$,
$H_P(Y_I \mid Y_S) \le n (|I| - r) \log |A|$. -/
theorem condEntropyRVReal_compl_le_mul_log_general {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {r n : ℕ}
    {Y : I → Ω → (Fin n → A)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ e, AEMeasurable (Y e) P) (S : Finset I) (hS : S.card = r) :
    InformationTheory.condEntropyRVReal (fun ω e ↦ Y e ω) (fun ω (e : ↥S) ↦ Y e.1 ω) P ≤
      (n : ℝ) * ((Fintype.card I - r : ℕ) : ℝ) * Real.log (Fintype.card A : ℝ) := by
  have hY_all : AEMeasurable (fun ω e ↦ Y e ω) P := AEMeasurable.of_eval hY
  have hY_S : AEMeasurable (fun ω (e : ↥S) ↦ Y e.1 ω) P := AEMeasurable.of_eval fun e ↦ hY e.1
  have hY_Sc : AEMeasurable (fun ω (e : ↥Sᶜ) ↦ Y e.1 ω) P := AEMeasurable.of_eval fun e ↦ hY e.1
  have hjoint_eq : InformationTheory.shannonEntropyRVReal
      (fun ω ↦ (fun e : I ↦ Y e ω, fun e : ↥S ↦ Y e.1 ω)) P =
      InformationTheory.shannonEntropyRVReal (fun ω e ↦ Y e ω) P := by
    rw [InformationTheory.shannonEntropyRVReal_prod_eq_left hY_all hY_S]
    have hdet : InformationTheory.condEntropyRVReal
        (fun ω (e : ↥S) ↦ Y e.1 ω) (fun ω e ↦ Y e ω) P = 0 := by
      change InformationTheory.condEntropyRVReal
        (S.restrict ∘ fun ω e ↦ Y e ω) (fun ω e ↦ Y e ω) P = 0
      exact InformationTheory.condEntropyRVReal_comp_self
        (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1) hY_all
    rw [hdet, add_zero]
  have hsplit : InformationTheory.shannonEntropyRVReal (fun ω e ↦ Y e ω) P =
      InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (fun e : ↥S ↦ Y e.1 ω, fun e : ↥Sᶜ ↦ Y e.1 ω)) P := by
    symm
    change InformationTheory.shannonEntropyRVReal
      (finsetComplProdMeasurableEquiv S ∘ fun ω e ↦ Y e ω) P = _
    exact InformationTheory.shannonEntropyRVReal_comp_equiv
      (finsetComplProdMeasurableEquiv S) hY_all
  have hsubadd := InformationTheory.shannonEntropyRVReal_prod_le_add hY_S hY_Sc
  have hchain := InformationTheory.shannonEntropyRVReal_prod_eq_right hY_all hY_S
  have hle_Sc : InformationTheory.condEntropyRVReal
      (fun ω e ↦ Y e ω) (fun ω (e : ↥S) ↦ Y e.1 ω) P ≤
      InformationTheory.shannonEntropyRVReal (fun ω (e : ↥Sᶜ) ↦ Y e.1 ω) P := by linarith
  have hlog_card : InformationTheory.shannonEntropyRVReal (fun ω (e : ↥Sᶜ) ↦ Y e.1 ω) P ≤
      Real.log (Fintype.card (↥Sᶜ → Fin n → A) : ℝ) :=
    InformationTheory.shannonEntropyReal_le_log_card _
  have hcard_Sc : Sᶜ.card = Fintype.card I - r := by rw [Finset.card_compl, hS]
  have hcard_eq : (Fintype.card (↥Sᶜ → Fin n → A) : ℝ) =
      (Fintype.card A : ℝ) ^ ((Fintype.card I - r) * n) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Fintype.card_fin, hcard_Sc, ← pow_mul, mul_comm n (Fintype.card I - r)]
    exact_mod_cast rfl
  rw [hcard_eq, Real.log_pow, Nat.cast_mul] at hlog_card
  linarith

/-- Residual conditional entropy bound on a single layer: for any $k$-tuple of random variables
$Y : \mathrm{Fin}\,k \to \Omega \to (\mathrm{Fin}\,n \to A)$ with $|A| = q$ and any
subset $S \subseteq \mathrm{Fin}\,k$ of cardinality $r$,
$H_P(Y_{[k]} \mid Y_S) \le n (k - r) \log q$. -/
theorem condEntropyRVReal_compl_le_mul_log {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {k r n : ℕ}
    {Y : Fin k → Ω → (Fin n → A)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ e, AEMeasurable (Y e) P) (S : Finset (Fin k)) (hS : S.card = r) :
    InformationTheory.condEntropyRVReal (fun ω e ↦ Y e ω) (fun ω (e : ↥S) ↦ Y e.1 ω) P ≤
      (n : ℝ) * ((k - r : ℕ) : ℝ) * Real.log (Fintype.card A : ℝ) := by
  simpa [Fintype.card_fin] using condEntropyRVReal_compl_le_mul_log_general hY S hS

end EntropyConverseHelpers

end Papers.arxiv_2311_10297

end
