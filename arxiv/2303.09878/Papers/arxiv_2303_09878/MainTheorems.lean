module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09878.ClaimOne
public import Papers.arxiv_2303_09878.ClaimTwo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Unique Representations of Integers by Linear Forms

Complete proofs of the three main characterization theorems and concrete intended-domain
instantiations for Sándor Z. Kiss and Csaba Sándor, *"Unique representations of integers by linear
forms"* ([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)):

1. Sufficiency and necessity for the unified `IsUniqueFinsuppRep` predicate in both the finite-stage
   regime `(coeffSetFin b u v k, digitSetInfLast b u v k)` and the infinite-stage regime
   `(coeffSetInf b u v, digitSetInf b u v)`, proved via the initial threshold bootstrap at
   `0, 1, b` and alternating iteration of `IsUniqueFinsuppRep.claim_one_iter` and
   `IsUniqueFinsuppRep.claim_two_iter` / `IsUniqueFinsuppRep.claim_two_inf`.
2. `Papers.arxiv_2303_09878.theorem_one_one`: complete characterization of finite linear forms
   $1 \le \lambda_1 < \dots < \lambda_m$ and proper subsets $A \subsetneq \mathbb{N}$ satisfying
   $R_{A, \underline{\lambda}}(n) = 1$ for all $n \in \mathbb{N}$ (Theorem 1.1), together with
   `Papers.arxiv_2303_09878.theorem_one_one_all` covering also the degenerate $A = \mathbb{N}$,
   $\Lambda = \{1\}$ case ($k = 1, u_1 = 1$).
3. `Papers.arxiv_2303_09878.theorem_one_two`: complete characterization of infinite strictly
   increasing sequences $1 \le \lambda_1 < \lambda_2 < \dots$ and $0 \le a_1 < a_2 < \dots$
   admitting unique infinite series representations $n = \sum_{j=1}^\infty \lambda_j a_{i_{n,j}}$
   for every $n \in \mathbb{N}$ (Theorem 1.2).
4. `Papers.arxiv_2303_09878.theorem_one_three`: complete characterization of infinite strictly
   increasing sequences $1 \le \lambda_1 < \lambda_2 < \dots$ and $1 \le a_1 < a_2 < \dots$
   admitting unique finite strictly increasing index-tuple representations
   $n = \sum_{h=1}^{k_n} \lambda_{j_{h,n}} a_{i_{h,n}}$ for every $n \in \mathbb{Z}^+$
   (Theorem 1.3).
5. Non-vacuity benchmarks `benchmark_moser_k1`, `benchmark_two_stage_k2`, and
   `benchmark_infinite_all_twos` instantiating the theorems on concrete sequences.

## Main declarations

* `Papers.arxiv_2303_09878.isUniqueFinsuppRep_coeffSetFin_digitSetInfLast`,
  `Papers.arxiv_2303_09878.isUniqueFinsuppRep_coeffSetInf_digitSetInf`: sufficiency of the
  mixed-radix constructions in the finite and infinite regimes.
* `Papers.arxiv_2303_09878.isUniqueFinsuppRep_fin_iff`,
  `Papers.arxiv_2303_09878.isUniqueFinsuppRep_inf_iff`: unified necessity-and-sufficiency
  characterizations.
* `Papers.arxiv_2303_09878.theorem_one_one`, `Papers.arxiv_2303_09878.theorem_one_one_all`:
  Theorem 1.1 (`main.tex`, lines 144–154).
* `Papers.arxiv_2303_09878.theorem_one_two`: Theorem 1.2 (`main.tex`, lines 158–171).
* `Papers.arxiv_2303_09878.theorem_one_three`: Theorem 1.3 (`main.tex`, lines 173–187).
* `Papers.arxiv_2303_09878.benchmark_moser_k1`,
  `Papers.arxiv_2303_09878.benchmark_two_stage_k2`,
  `Papers.arxiv_2303_09878.benchmark_infinite_all_twos`: intended-domain non-vacuity checks.

## Source correspondence

Corresponds to Section 1 (`main.tex`, lines 144–187) and Section 2 (`main.tex`, lines 261–389 and
429–443) of `arXiv:2303.09878`:
* Sufficiency of Theorem 1.1 (`main.tex`, lines 261–286):
  `isUniqueFinsuppRep_coeffSetFin_digitSetInfLast`.
* Initial threshold bootstrap at `0, 1, b` (`main.tex`, lines 287–303) and alternating induction
  via Claim 1 and Claim 2 (`main.tex`, lines 304–389 and 429–443): `isUniqueFinsuppRep_fin_iff`
  and `isUniqueFinsuppRep_inf_iff`.
* Theorem 1.1 (`main.tex`, lines 144–154): `theorem_one_one` and `theorem_one_one_all`.
* Theorem 1.2 (`main.tex`, lines 158–171): `theorem_one_two`.
* Theorem 1.3 (`main.tex`, lines 173–187): `theorem_one_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_09878

/-! ### 1. Sufficiency in the finite and infinite mixed-radix regimes -/

private lemma partialProd_mono_of_one_le {u : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hu : ∀ r < b, 1 ≤ u r) : partialProd u a ≤ partialProd u b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
    rw [partialProd_succ]
    exact le_trans (ih fun r hr ↦ hu r (Nat.lt_succ_of_lt hr))
      (Nat.le_mul_of_pos_right _ (hu m (Nat.lt_succ_self m)))

/-- Sufficiency for finite stages: for `2 ≤ b`, `1 ≤ k`, `1 ≤ u r` (`r < k`), and `1 ≤ v r`
(`r < k - 1`), the pair `(coeffSetFin b u v k, digitSetInfLast b u v k)` satisfies
`IsUniqueFinsuppRep`. -/
theorem isUniqueFinsuppRep_coeffSetFin_digitSetInfLast {b k : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r) :
    IsUniqueFinsuppRep (coeffSetFin b u v k) (digitSetInfLast b u v k) := by
  classical
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hv
  refine ⟨digitSetInfLast_def b u v (k₀ + 1) ▸ zero_mem_digitSums (by omega),
    fun _ hμ ↦ pos_of_mem_coeffSetFin (by omega) hμ, fun n ↦ ?_⟩
  have hP_pos : 0 < partialProd u (k₀ + 1) * partialProd v k₀ :=
    Nat.mul_pos (partialProd_pos hu) (partialProd_pos hv)
  have hlt_pow : ∀ w : ℕ, 1 ≤ w → n < b ^ (w * (partialProd u (k₀ + 1) * partialProd v k₀)) →
      n < b ^ (partialProd u (k₀ + 1) * partialProd (Function.update v k₀ w) (k₀ + 1)) := by
    intro w _ hn
    rwa [partialProd_update_succ, ← mul_assoc, mul_comm _ w]
  have hv_upd : ∀ w : ℕ, 1 ≤ w → ∀ r < k₀ + 1, 1 ≤ Function.update v k₀ w r := by
    intro w hw r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · simpa only [Function.update_of_ne (Nat.ne_of_lt hlt)] using hv r hlt
    · simpa only [Function.update_self] using hw
  have hcoeff_upd : ∀ w : ℕ,
      coeffSetFin b u (Function.update v k₀ w) (k₀ + 1) = coeffSetFin b u v (k₀ + 1) := fun w ↦
    coeffSetFin_congr (fun _ _ ↦ rfl) fun r hr ↦ by
      simp only [Nat.add_sub_cancel] at hr
      exact Function.update_of_ne (Nat.ne_of_lt hr) w v
  have hdigit_sub : ∀ w : ℕ, 1 ≤ w →
      digitSetFin b u (Function.update v k₀ w) (k₀ + 1) ⊆ digitSetInfLast b u v (k₀ + 1) := by
    intro w hw a ha
    rw [digitSetInfLast_eq_iUnion (Nat.le_add_left 1 k₀)]
    simp only [Nat.add_sub_cancel]
    exact Set.mem_biUnion hw ha
  let w₀ := n + 1
  have hw₀ : 1 ≤ w₀ := Nat.le_add_left 1 n
  have hn_lt₀ : n < b ^ (w₀ * (partialProd u (k₀ + 1) * partialProd v k₀)) :=
    lt_of_lt_of_le (n.lt_pow_self hb) (Nat.pow_le_pow_right (le_trans one_le_two hb)
      (le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right w₀ hP_pos)))
  obtain ⟨f₀, ⟨hf₀_supp, hf₀_val, hf₀_sum⟩, -⟩ :=
    existsUnique_finsupp_coeffSetFin_digitSetFin hb hu (hv_upd w₀ hw₀) (hlt_pow w₀ hw₀ hn_lt₀)
  refine ⟨f₀, ⟨hcoeff_upd w₀ ▸ hf₀_supp, fun μ hμ ↦ hdigit_sub w₀ hw₀ (hf₀_val μ hμ), hf₀_sum⟩, ?_⟩
  rintro f ⟨hf_supp, hf_val, hf_sum⟩
  have hex_w : ∀ μ ∈ f.support, ∃ w, 1 ≤ w ∧
      f μ ∈ digitSetFin b u (Function.update v k₀ w) (k₀ + 1) := fun μ hμ ↦ by
    have hmem := hf_val μ hμ
    rw [digitSetInfLast_eq_iUnion (Nat.le_add_left 1 k₀), Set.mem_iUnion₂] at hmem
    simpa only [Nat.add_sub_cancel, Set.mem_ofPred_eq, exists_prop] using hmem
  let wf : ℕ → ℕ := fun μ ↦ if hμ : μ ∈ f.support then Classical.choose (hex_w μ hμ) else 1
  let W := max w₀ (f.support.sup wf)
  have hW_ge_w₀ : w₀ ≤ W := le_max_left _ _
  have hW : 1 ≤ W := le_trans hw₀ hW_ge_w₀
  have hlt_W : n < b ^ (partialProd u (k₀ + 1) * partialProd (Function.update v k₀ W) (k₀ + 1)) :=
    hlt_pow W hW (lt_of_lt_of_le hn_lt₀
      (Nat.pow_le_pow_right (le_trans one_le_two hb) (Nat.mul_le_mul_right _ hW_ge_w₀)))
  obtain ⟨_, -, huniq_W⟩ := existsUnique_finsupp_coeffSetFin_digitSetFin hb hu
    (fun r hr ↦ hv_upd W hW r (by omega)) hlt_W
  have hf_W : (↑f.support : Set ℕ) ⊆ coeffSetFin b u (Function.update v k₀ W) (k₀ + 1) ∧
      (∀ μ ∈ f.support, f μ ∈ digitSetFin b u (Function.update v k₀ W) (k₀ + 1)) ∧
      f.sum (fun μ c ↦ μ * c) = n := by
    refine ⟨hcoeff_upd W ▸ hf_supp, fun μ hμ ↦ ?_, hf_sum⟩
    have hspec := Classical.choose_spec (hex_w μ hμ)
    have hle : wf μ ≤ W := le_trans (Finset.le_sup hμ) (le_max_right _ _)
    have hwf : Classical.choose (hex_w μ hμ) = wf μ := by simp only [wf, hμ, ↓reduceDIte]
    exact digitSetFin_update_mono (hwf ▸ hle) hspec.2
  have hf₀_W : (↑f₀.support : Set ℕ) ⊆ coeffSetFin b u (Function.update v k₀ W) (k₀ + 1) ∧
      (∀ μ ∈ f₀.support, f₀ μ ∈ digitSetFin b u (Function.update v k₀ W) (k₀ + 1)) ∧
      f₀.sum (fun μ c ↦ μ * c) = n :=
    ⟨hcoeff_upd W ▸ (hcoeff_upd w₀ ▸ hf₀_supp),
      fun μ hμ ↦ digitSetFin_update_mono hW_ge_w₀ (hf₀_val μ hμ), hf₀_sum⟩
  exact (huniq_W f hf_W).trans (huniq_W f₀ hf₀_W).symm

/-- Sufficiency for infinite sequences: for `2 ≤ b`, `2 ≤ u r`, and `2 ≤ v r` for all `r : ℕ`,
the pair `(coeffSetInf b u v, digitSetInf b u v)` satisfies `IsUniqueFinsuppRep`. -/
theorem isUniqueFinsuppRep_coeffSetInf_digitSetInf {b : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hu : ∀ r, 2 ≤ u r) (hv : ∀ r, 2 ≤ v r) :
    IsUniqueFinsuppRep (coeffSetInf b u v) (digitSetInf b u v) := by
  classical
  have hu1 : ∀ r, 1 ≤ u r := fun r ↦ le_trans one_le_two (hu r)
  have hv1 : ∀ r, 1 ≤ v r := fun r ↦ le_trans one_le_two (hv r)
  refine ⟨digitSetInf_def b u v ▸ zero_mem_digitSums (le_trans one_le_two hb),
    fun _ hμ ↦ pos_of_mem_coeffSetInf (le_trans one_le_two hb) hμ, fun n ↦ ?_⟩
  let k₀ := n + 1
  have hk₀ : 1 ≤ k₀ := Nat.le_add_left 1 n
  have hn_le_P₀ : n ≤ partialProd u k₀ * partialProd v k₀ :=
    le_trans (le_trans (Nat.le_succ n) (Nat.lt_two_pow_self (n := k₀)).le)
      (le_trans (two_pow_le_partialProd fun r _ ↦ hu r)
        (Nat.le_mul_of_pos_right _ (partialProd_pos fun r _ ↦ hv1 r)))
  have hn_lt₀ : n < b ^ (partialProd u k₀ * partialProd v k₀) :=
    lt_of_lt_of_le (n.lt_pow_self hb) (Nat.pow_le_pow_right (le_trans one_le_two hb) hn_le_P₀)
  obtain ⟨f₀, ⟨hf₀_supp, hf₀_val, hf₀_sum⟩, -⟩ :=
    existsUnique_finsupp_coeffSetFin_digitSetFin hb (fun r _ ↦ hu1 r) (fun r _ ↦ hv1 r) hn_lt₀
  refine ⟨f₀, ⟨hf₀_supp.trans (coeffSetInf_eq_iUnion b u v ▸ Set.subset_biUnion_of_mem hk₀),
    fun μ hμ ↦ subset_digitSetInf hk₀ (hf₀_val μ hμ), hf₀_sum⟩, ?_⟩
  rintro f ⟨hf_supp, hf_val, hf_sum⟩
  have hex_k₁ : ∀ μ ∈ f.support, ∃ k, 1 ≤ k ∧ μ ∈ coeffSetFin b u v k := fun μ hμ ↦ by
    have hmem := hf_supp hμ
    rw [coeffSetInf_eq_iUnion, Set.mem_iUnion₂] at hmem
    simpa only [Set.mem_ofPred_eq, exists_prop] using hmem
  have hex_k₂ : ∀ μ ∈ f.support, ∃ k, 1 ≤ k ∧ f μ ∈ digitSetFin b u v k := fun μ hμ ↦ by
    have hmem := hf_val μ hμ
    rw [digitSetInf_eq_iUnion, Set.mem_iUnion₂] at hmem
    simpa only [Set.mem_ofPred_eq, exists_prop] using hmem
  let kf₁ : ℕ → ℕ := fun μ ↦ if hμ : μ ∈ f.support then Classical.choose (hex_k₁ μ hμ) else 1
  let kf₂ : ℕ → ℕ := fun μ ↦ if hμ : μ ∈ f.support then Classical.choose (hex_k₂ μ hμ) else 1
  let K := max k₀ (max (f.support.sup kf₁) (f.support.sup kf₂))
  have hK_ge_k₀ : k₀ ≤ K := le_max_left _ _
  have hP_mono : partialProd u k₀ * partialProd v k₀ ≤ partialProd u K * partialProd v K :=
    Nat.mul_le_mul (partialProd_mono_of_one_le hK_ge_k₀ fun r _ ↦ hu1 r)
      (partialProd_mono_of_one_le hK_ge_k₀ fun r _ ↦ hv1 r)
  have hlt_K : n < b ^ (partialProd u K * partialProd v K) :=
    lt_of_lt_of_le hn_lt₀ (Nat.pow_le_pow_right (le_trans one_le_two hb) hP_mono)
  obtain ⟨_, -, huniq_K⟩ :=
    existsUnique_finsupp_coeffSetFin_digitSetFin hb (fun r _ ↦ hu1 r) (fun r _ ↦ hv1 r) hlt_K
  have hf_K : (↑f.support : Set ℕ) ⊆ coeffSetFin b u v K ∧
      (∀ μ ∈ f.support, f μ ∈ digitSetFin b u v K) ∧
      f.sum (fun μ c ↦ μ * c) = n := by
    refine ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_, hf_sum⟩
    · have hμ' : μ ∈ f.support := Finset.mem_coe.mp hμ
      have hspec := Classical.choose_spec (hex_k₁ μ hμ')
      have hle : kf₁ μ ≤ K :=
        le_trans (Finset.le_sup hμ') (le_trans (le_max_left _ _) (le_max_right _ _))
      have hkf : Classical.choose (hex_k₁ μ hμ') = kf₁ μ := by simp only [kf₁, hμ', ↓reduceDIte]
      exact coeffSetFin_mono (hkf ▸ hle) (fun r _ ↦ hu1 r) hspec.2
    · have hspec := Classical.choose_spec (hex_k₂ μ hμ)
      have hle : kf₂ μ ≤ K :=
        le_trans (Finset.le_sup hμ) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hkf : Classical.choose (hex_k₂ μ hμ) = kf₂ μ := by simp only [kf₂, hμ, ↓reduceDIte]
      exact digitSetFin_mono (hkf ▸ hle) (fun r _ ↦ hv1 r) hspec.2
  have hf₀_K : (↑f₀.support : Set ℕ) ⊆ coeffSetFin b u v K ∧
      (∀ μ ∈ f₀.support, f₀ μ ∈ digitSetFin b u v K) ∧
      f₀.sum (fun μ c ↦ μ * c) = n :=
    ⟨hf₀_supp.trans (coeffSetFin_mono hK_ge_k₀ (fun r _ ↦ hu1 r)),
      fun μ hμ ↦ digitSetFin_mono hK_ge_k₀ (fun r _ ↦ hv1 r) (hf₀_val μ hμ), hf₀_sum⟩
  exact (huniq_K f hf_K).trans (huniq_K f₀ hf₀_K).symm

/-! ### 2. Bootstrap necessity and alternating stage induction -/

private def StageInv (b : ℕ) (Λ A : Set ℕ) (u v : ℕ → ℕ) (h : ℕ) : Prop :=
  2 ≤ b ∧ (∀ r < h, 2 ≤ u r) ∧ (∀ r < h, 2 ≤ v r) ∧
    Λ ∩ Set.Iio (b ^ (partialProd u h * partialProd v h)) = coeffSetFin b u v h ∧
    A ∩ Set.Iio (b ^ (partialProd u h * partialProd v h)) = digitSetFin b u v h ∧
    b ^ (partialProd u h * partialProd v h) ∈ Λ ∧
    b ^ (partialProd u h * partialProd v h) ∉ A

private lemma bootstrap_stage_zero {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    (hA_proper : A ≠ Set.univ) (u v : ℕ → ℕ) :
    ∃ b : ℕ, StageInv b Λ A u v 0 := by
  classical
  have hex : ∃ n : ℕ, n ∉ A := by
    by_contra hall; push Not at hall
    exact hA_proper (Set.eq_univ_of_forall hall)
  let b := Nat.find hex
  have hb_not_A : b ∉ A := Nat.find_spec hex
  have hb_lt_A : ∀ x < b, x ∈ A := fun x hx ↦ Decidable.not_not.mp (Nat.find_min hex hx)
  have hb : 2 ≤ b := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hlt) with hb0 | hb1
    · exact hb_not_A (hb0 ▸ hRep.zero_mem)
    · exact hb_not_A (hb1 ▸ hRep.one_mem_right)
  have h1_lt_b : 1 < b := lt_of_lt_of_le one_lt_two hb
  have hb_one_le : 1 ≤ b := le_of_lt h1_lt_b
  have hA₀ : A ∩ Set.Iio b = Set.Iio b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, and_iff_right_iff_imp]
    exact hb_lt_A x
  have hΛ₀ : Λ ∩ Set.Iio b = {1} := by
    ext μ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff]
    refine ⟨fun ⟨hμΛ, hμ_lt⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨hRep.one_mem_left, h1_lt_b⟩⟩
    have hμ_ge := hRep.one_le_of_mem_left hμΛ
    by_contra hne
    have h1_lt_μ : 1 < μ := Nat.lt_of_le_of_ne hμ_ge (Ne.symm hne)
    exact hRep.not_mem_inter_of_one_lt h1_lt_μ ⟨hμΛ, hb_lt_A μ hμ_lt⟩
  have hthresh := hRep.mem_union_and_not_mem_inter_of_threshold h1_lt_b hΛ₀ hA₀
    fun f hf_supp hf_val ↦ by
      rcases eq_or_ne f 0 with rfl | hne
      · simpa using lt_trans zero_lt_one h1_lt_b
      · have hsupp_sub : f.support ⊆ {1} := Finset.coe_subset.mp (by simpa using hf_supp)
        have h1_mem : 1 ∈ f.support := by
          obtain ⟨μ, hμ⟩ := Finsupp.support_nonempty_iff.mpr hne
          exact Finset.mem_singleton.mp (hsupp_sub hμ) ▸ hμ
        rw [Finsupp.sum_of_support_subset f hsupp_sub _ (fun _ _ ↦ by simp),
          Finset.sum_singleton, one_mul]
        exact hf_val 1 h1_mem
  have hb_Λ : b ∈ Λ := hthresh.1.resolve_left hb_not_A
  refine ⟨b, hb, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
    ?_, ?_, ?_, ?_⟩
  · simpa only [partialProd_zero, mul_one, pow_one, coeffSetFin_zero] using hΛ₀
  · simpa only [partialProd_zero, mul_one, pow_one, digitSetFin_zero hb_one_le] using hA₀
  · simpa only [partialProd_zero, mul_one, pow_one] using hb_Λ
  · simpa only [partialProd_zero, mul_one, pow_one] using hb_not_A

private inductive StageOutcome (b : ℕ) (Λ A : Set ℕ) (u v : ℕ → ℕ) (h : ℕ) : Prop
  | infCoeff : A = digitSetFin b u v h →
      (∀ w, 1 ≤ w → b ^ (w * (partialProd u h * partialProd v h)) ∈ Λ) →
      StageOutcome b Λ A u v h
  | infDigit (u' : ℕ → ℕ) : (∀ r < h, u' r = u r) → (∀ r < h + 1, 2 ≤ u' r) →
      Λ = coeffSetFin b u' v (h + 1) → A = digitSetInfLast b u' v (h + 1) →
      StageOutcome b Λ A u v h
  | nextStage (u' v' : ℕ → ℕ) : (∀ r < h, u' r = u r) → (∀ r < h, v' r = v r) →
      StageInv b Λ A u' v' (h + 1) → StageOutcome b Λ A u v h

private lemma stage_advance {b h : ℕ} {Λ A : Set ℕ} {u v : ℕ → ℕ}
    (hRep : IsUniqueFinsuppRep Λ A) (hInv : StageInv b Λ A u v h) :
    StageOutcome b Λ A u v h := by
  classical
  obtain ⟨hb, hu, hv, hΛ_h, hA_h, hpow_Λ, hpow_A⟩ := hInv
  let P := partialProd u h * partialProd v h
  have hΛ_init : Λ ∩ Set.Iio (b ^ (partialProd u h * partialProd v h)) =
      coeffSetFin b (Function.update u h 1) v (h + 1) := by
    rw [coeffSetFin_update_one]; exact hΛ_h
  by_cases hAllΛ : ∀ w, 1 ≤ w → b ^ (w * P) ∈ Λ
  · refine StageOutcome.infCoeff ?_ hAllΛ
    ext n
    have hbound : ∃ w : ℕ, 1 ≤ w ∧ n < b ^ ((w + 1) * P) :=
      ⟨n + 1, Nat.le_add_left 1 n, lt_of_lt_of_le (n.lt_pow_self hb)
        (Nat.pow_le_pow_right (le_trans one_le_two hb) (by
          have hP_pos : 0 < P := Nat.mul_pos
            (partialProd_pos fun r hr ↦ le_trans one_le_two (hu r hr))
            (partialProd_pos fun r hr ↦ le_trans one_le_two (hv r hr))
          exact le_trans (Nat.le_succ n)
            (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hP_pos))))⟩
    obtain ⟨w, hw, hn⟩ := hbound
    obtain ⟨-, hA_w, -, -⟩ :=
      hRep.claim_one_iter hb hu hv hΛ_init hA_h hw (fun q hq _ ↦ hAllΛ q hq)
    have hmem : n ∈ A ↔ n ∈ A ∩ Set.Iio (b ^ ((w + 1) * P)) := ⟨fun h1 ↦ ⟨h1, hn⟩, fun h1 ↦ h1.1⟩
    rw [hmem, hA_w]
  · push Not at hAllΛ
    let wU := Nat.find hAllΛ
    have hwU_spec : 1 ≤ wU ∧ b ^ (wU * P) ∉ Λ := Nat.find_spec hAllΛ
    have hwU_ge2 : 2 ≤ wU := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hlt) with hw0 | hw1
      · exact absurd (hw0 ▸ hwU_spec.1) (by decide)
      · exact hwU_spec.2 (by simpa only [hw1, one_mul] using hpow_Λ)
    let u' := Function.update u h wU
    have hu'_agree : ∀ r < h, u' r = u r := fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) wU u
    have hu' : ∀ r < h + 1, 2 ≤ u' r := fun r hr ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · rw [hu'_agree r hlt]; exact hu r hlt
      · simpa only [u', Function.update_self] using hwU_ge2
    obtain ⟨hΛ_u', hA_u', hunion_u', hinter_u'⟩ :=
      hRep.claim_one_iter hb hu hv hΛ_init hA_h (show 1 ≤ wU - 1 by omega)
        fun q hq1 hq_le ↦ Decidable.not_not.mp fun hnot ↦
          Nat.find_min hAllΛ (show q < wU by omega) ⟨hq1, hnot⟩
    have hwU_sub : (wU - 1) + 1 = wU := Nat.sub_add_cancel (by omega)
    rw [hwU_sub] at hΛ_u' hA_u' hunion_u' hinter_u'
    have hP'_eq : partialProd u' (h + 1) * partialProd v h = wU * P := by
      dsimp only [u', P]; rw [partialProd_update_succ]; ring
    have hΛ_u'_P' : Λ ∩ Set.Iio (b ^ (partialProd u' (h + 1) * partialProd v h)) =
        coeffSetFin b u' v (h + 1) := hP'_eq.symm ▸ hΛ_u'
    have hA_u'_P' : A ∩ Set.Iio (b ^ (partialProd u' (h + 1) * partialProd v h)) =
        digitSetFin b u' v h := by
      rw [hP'_eq, hA_u', digitSetFin_congr hu'_agree (fun _ _ ↦ rfl)]
    have hpow_u'_A : b ^ (partialProd u' (h + 1) * partialProd v h) ∈ A :=
      hP'_eq.symm ▸ (hunion_u'.resolve_right hwU_spec.2)
    let P' := partialProd u' (h + 1) * partialProd v h
    by_cases hAllA : ∀ w, 1 ≤ w → b ^ (w * P') ∈ A
    · obtain ⟨hΛ_inf, hA_inf⟩ := hRep.claim_two_inf hb hu' hv hΛ_u'_P' hA_u'_P' hAllA
      exact StageOutcome.infDigit u' hu'_agree hu' hΛ_inf hA_inf
    · push Not at hAllA
      let wV := Nat.find hAllA
      have hwV_spec : 1 ≤ wV ∧ b ^ (wV * P') ∉ A := Nat.find_spec hAllA
      have hwV_ge2 : 2 ≤ wV := by
        by_contra hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hlt) with hw0 | hw1
        · exact absurd (hw0 ▸ hwV_spec.1) (by decide)
        · exact hwV_spec.2 (by simpa only [hw1, one_mul] using hpow_u'_A)
      let v' := Function.update v h wV
      have hv'_agree : ∀ r < h, v' r = v r :=
        fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) wV v
      have hv' : ∀ r < h + 1, 2 ≤ v' r := fun r hr ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · rw [hv'_agree r hlt]; exact hv r hlt
        · simpa only [v', Function.update_self] using hwV_ge2
      obtain ⟨hΛ_v', hA_v', hunion_v', _⟩ :=
        hRep.claim_two_iter hb hu' hv hΛ_u'_P' hA_u'_P' (show 1 ≤ wV - 1 by omega)
          fun q hq1 hq_le ↦ Decidable.not_not.mp fun hnot ↦
            Nat.find_min hAllA (show q < wV by omega) ⟨hq1, hnot⟩
      have hwV_sub : (wV - 1) + 1 = wV := Nat.sub_add_cancel (by omega)
      rw [hwV_sub] at hΛ_v' hA_v' hunion_v'
      have hP''_eq : partialProd u' (h + 1) * partialProd v' (h + 1) = wV * P' := by
        dsimp only [v', P']; rw [partialProd_update_succ v h wV]; ring
      have hΛ_next : Λ ∩ Set.Iio (b ^ (partialProd u' (h + 1) * partialProd v' (h + 1))) =
          coeffSetFin b u' v' (h + 1) := by
        rw [hP''_eq, hΛ_v']
        exact coeffSetFin_congr (fun _ _ ↦ rfl) fun r hr ↦ by
          simp only [Nat.add_sub_cancel] at hr
          exact (hv'_agree r hr).symm
      have hA_next : A ∩ Set.Iio (b ^ (partialProd u' (h + 1) * partialProd v' (h + 1))) =
          digitSetFin b u' v' (h + 1) := hP''_eq.symm ▸ hA_v'
      have hpow_next_Λ : b ^ (partialProd u' (h + 1) * partialProd v' (h + 1)) ∈ Λ :=
        hP''_eq.symm ▸ (hunion_v'.resolve_left hwV_spec.2)
      have hpow_next_A : b ^ (partialProd u' (h + 1) * partialProd v' (h + 1)) ∉ A :=
        hP''_eq.symm ▸ hwV_spec.2
      exact StageOutcome.nextStage u' v' hu'_agree hv'_agree
        ⟨hb, hu', hv', hΛ_next, hA_next, hpow_next_Λ, hpow_next_A⟩

/-! ### 3. Unified finite and infinite characterization theorems -/

/-- Unified characterization in the finite-`Λ` regime: when `Λ.Finite` and `A ≠ Set.univ`,
`IsUniqueFinsuppRep Λ A` holds iff there exist `2 ≤ b`, `1 ≤ k`, and sequences `u, v : ℕ → ℕ` with
`2 ≤ u r` (`r < k`) and `2 ≤ v r` (`r < k - 1`) such that `Λ = coeffSetFin b u v k` and
`A = digitSetInfLast b u v k`. -/
theorem isUniqueFinsuppRep_fin_iff {Λ A : Set ℕ} (hΛ_fin : Λ.Finite) (hA_proper : A ≠ Set.univ) :
    IsUniqueFinsuppRep Λ A ↔
      ∃ (b k : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ 1 ≤ k ∧ (∀ r < k, 2 ≤ u r) ∧ (∀ r < k - 1, 2 ≤ v r) ∧
        Λ = coeffSetFin b u v k ∧ A = digitSetInfLast b u v k := by
  constructor
  · intro hRep
    obtain ⟨b, hInv0⟩ := bootstrap_stage_zero hRep hA_proper (fun _ ↦ 2) (fun _ ↦ 2)
    by_contra hno
    push Not at hno
    have hex_stage : ∀ h : ℕ, ∃ u v : ℕ → ℕ, StageInv b Λ A u v h := by
      intro h
      induction h with
      | zero => exact ⟨_, _, hInv0⟩
      | succ m ih =>
        obtain ⟨u, v, hInv_m⟩ := ih
        rcases stage_advance hRep hInv_m with ⟨-, hAllΛ⟩ | ⟨u', -, hu', hΛ_eq, hA_eq⟩ |
          ⟨u', v', -, -, hInv_succ⟩
        · obtain ⟨N, hN⟩ := hΛ_fin.bddAbove
          have hP_pos : 0 < partialProd u m * partialProd v m := Nat.mul_pos
            (partialProd_pos fun r hr ↦ le_trans one_le_two (hInv_m.2.1 r hr))
            (partialProd_pos fun r hr ↦ le_trans one_le_two (hInv_m.2.2.1 r hr))
          have hmem := hAllΛ (N + 1) (Nat.le_add_left 1 N)
          have hle := hN hmem
          have hlt : N + 1 < b ^ ((N + 1) * (partialProd u m * partialProd v m)) :=
            lt_of_lt_of_le ((N + 1).lt_pow_self hInv_m.1)
              (Nat.pow_le_pow_right (le_trans one_le_two hInv_m.1)
                (Nat.le_mul_of_pos_right _ hP_pos))
          omega
        · exact absurd hA_eq (hno b (m + 1) u' v hInv_m.1 (Nat.le_add_left 1 m) hu'
            (by simpa only [Nat.add_sub_cancel] using hInv_m.2.2.1) hΛ_eq)
        · exact ⟨u', v', hInv_succ⟩
    obtain ⟨N, hN⟩ := hΛ_fin.bddAbove
    obtain ⟨u, v, hInvN⟩ := hex_stage (N + 1)
    have hle := hN hInvN.2.2.2.2.2.1
    have hP_ge : N + 1 ≤ partialProd u (N + 1) * partialProd v (N + 1) :=
      le_trans (Nat.lt_two_pow_self (n := N + 1)).le
        (le_trans (two_pow_le_partialProd hInvN.2.1)
          (Nat.le_mul_of_pos_right _
            (partialProd_pos fun r hr ↦ le_trans one_le_two (hInvN.2.2.1 r hr))))
    have hlt : N + 1 < b ^ (partialProd u (N + 1) * partialProd v (N + 1)) :=
      lt_of_lt_of_le ((N + 1).lt_pow_self hInvN.1)
        (Nat.pow_le_pow_right (le_trans one_le_two hInvN.1) hP_ge)
    omega
  · rintro ⟨b, k, u, v, hb, hk, hu, hv, rfl, rfl⟩
    exact isUniqueFinsuppRep_coeffSetFin_digitSetInfLast hb hk
      (fun r hr ↦ le_trans one_le_two (hu r hr)) (fun r hr ↦ le_trans one_le_two (hv r hr))

/-- Unified characterization in the infinite-`Λ`, infinite-`A` regime: when `Λ.Infinite` and
`A.Infinite`, `IsUniqueFinsuppRep Λ A` holds iff there exist `2 ≤ b` and sequences `u, v : ℕ → ℕ`
with `2 ≤ u r` and `2 ≤ v r` for all `r : ℕ` such that `Λ = coeffSetInf b u v` and
`A = digitSetInf b u v`. -/
theorem isUniqueFinsuppRep_inf_iff {Λ A : Set ℕ} (hΛ_inf : Λ.Infinite) (hA_inf : A.Infinite) :
    IsUniqueFinsuppRep Λ A ↔
      ∃ (b : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ (∀ r, 2 ≤ u r) ∧ (∀ r, 2 ≤ v r) ∧
        Λ = coeffSetInf b u v ∧ A = digitSetInf b u v := by
  classical
  constructor
  · intro hRep
    have hA_proper : A ≠ Set.univ := fun huniv ↦ by
      rcases Λ.subsingleton_or_nontrivial with hsub | ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩
      · exact absurd hsub.finite hΛ_inf
      · exact hRep.ne_univ_of_exists_ne_left ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩ huniv
    obtain ⟨b, hInv0⟩ := bootstrap_stage_zero hRep hA_proper (fun _ ↦ 2) (fun _ ↦ 2)
    have hadv : ∀ (h : ℕ) (p : (ℕ → ℕ) × (ℕ → ℕ)), StageInv b Λ A p.1 p.2 h →
        ∃ p' : (ℕ → ℕ) × (ℕ → ℕ), (∀ r < h, p'.1 r = p.1 r) ∧ (∀ r < h, p'.2 r = p.2 r) ∧
          StageInv b Λ A p'.1 p'.2 (h + 1) := by
      intro h ⟨u, v⟩ hInv
      rcases stage_advance hRep hInv with ⟨hA_fin, -⟩ | ⟨u', -, -, hΛ_fin, -⟩ |
        ⟨u', v', hu', hv', hInv'⟩
      · exact absurd (hA_fin ▸ digitSetFin_finite b u v h) hA_inf
      · exact absurd (hΛ_fin ▸ coeffSetFin_finite b u' v (h + 1)) hΛ_inf
      · exact ⟨(u', v'), hu', hv', hInv'⟩
    let tower : ℕ → (ℕ → ℕ) × (ℕ → ℕ) := Nat.rec (fun _ ↦ 2, fun _ ↦ 2)
      fun h p ↦ if hInv : StageInv b Λ A p.1 p.2 h then Classical.choose (hadv h p hInv) else p
    have htower_inv : ∀ h : ℕ, StageInv b Λ A (tower h).1 (tower h).2 h := by
      intro h
      induction h with
      | zero => exact hInv0
      | succ m ih =>
        simp only [tower, ih, ↓reduceDIte]
        exact (Classical.choose_spec (hadv m (tower m) ih)).2.2
    have htower_agree_step : ∀ m : ℕ,
        (∀ r < m, (tower (m + 1)).1 r = (tower m).1 r) ∧
        (∀ r < m, (tower (m + 1)).2 r = (tower m).2 r) := by
      intro m
      have ih := htower_inv m
      simp only [tower, ih, ↓reduceDIte]
      exact ⟨(Classical.choose_spec (hadv m (tower m) ih)).1,
        (Classical.choose_spec (hadv m (tower m) ih)).2.1⟩
    have htower_agree : ∀ r h : ℕ, r < h →
        (tower h).1 r = (tower (r + 1)).1 r ∧ (tower h).2 r = (tower (r + 1)).2 r := by
      intro r h hrh
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hrh)
      induction d with
      | zero => simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hstep := htower_agree_step (r + 1 + k)
        exact ⟨(hstep.1 r (by omega)).trans ih'.1, (hstep.2 r (by omega)).trans ih'.2⟩
    let uInf : ℕ → ℕ := fun r ↦ (tower (r + 1)).1 r
    let vInf : ℕ → ℕ := fun r ↦ (tower (r + 1)).2 r
    have hInv_inf : ∀ h : ℕ, StageInv b Λ A uInf vInf h := by
      intro h
      obtain ⟨hb, hu_h, hv_h, hΛ_h, hA_h, hpow_Λ_h, hpow_A_h⟩ := htower_inv h
      have hu_eq : ∀ r < h, uInf r = (tower h).1 r := fun r hr ↦ (htower_agree r h hr).1.symm
      have hv_eq : ∀ r < h, vInf r = (tower h).2 r := fun r hr ↦ (htower_agree r h hr).2.symm
      have hP_eq : partialProd uInf h * partialProd vInf h =
          partialProd (tower h).1 h * partialProd (tower h).2 h := by
        rw [partialProd_congr hu_eq, partialProd_congr hv_eq]
      refine ⟨hb, fun r hr ↦ hu_eq r hr ▸ hu_h r hr, fun r hr ↦ hv_eq r hr ▸ hv_h r hr, ?_, ?_,
        hP_eq.symm ▸ hpow_Λ_h, hP_eq.symm ▸ hpow_A_h⟩
      · rw [hP_eq, hΛ_h]
        exact coeffSetFin_congr (fun r hr ↦ (hu_eq r hr).symm)
          fun r hr ↦ (hv_eq r (by omega)).symm
      · rw [hP_eq, hA_h]
        exact digitSetFin_congr (fun r hr ↦ (hu_eq r hr).symm) fun r hr ↦ (hv_eq r hr).symm
    refine ⟨b, uInf, vInf, (hInv_inf 0).1,
      fun r ↦ (hInv_inf (r + 1)).2.1 r (Nat.lt_succ_self r),
      fun r ↦ (hInv_inf (r + 1)).2.2.1 r (Nat.lt_succ_self r), ?_, ?_⟩
    · ext μ
      rw [coeffSetInf_eq_iUnion, Set.mem_iUnion₂]
      simp only [Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hμ
        let h := μ + 1
        have hInv := hInv_inf h
        have hP_ge : μ ≤ partialProd uInf h * partialProd vInf h :=
          le_trans (le_trans (Nat.le_succ μ) (Nat.lt_two_pow_self (n := h)).le)
            (le_trans (two_pow_le_partialProd hInv.2.1)
              (Nat.le_mul_of_pos_right _
                (partialProd_pos fun r hr ↦ le_trans one_le_two (hInv.2.2.1 r hr))))
        have hμ_lt : μ < b ^ (partialProd uInf h * partialProd vInf h) :=
          lt_of_lt_of_le (μ.lt_pow_self hInv.1)
            (Nat.pow_le_pow_right (le_trans one_le_two hInv.1) hP_ge)
        exact ⟨h, Nat.le_add_left 1 μ, hInv.2.2.2.1 ▸ ⟨hμ, hμ_lt⟩⟩
      · rintro ⟨h, -, hμ⟩
        exact ((hInv_inf h).2.2.2.1 ▸ hμ : μ ∈ Λ ∩ Set.Iio _).1
    · ext a
      rw [digitSetInf_eq_iUnion, Set.mem_iUnion₂]
      simp only [Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro ha
        let h := a + 1
        have hInv := hInv_inf h
        have hP_ge : a ≤ partialProd uInf h * partialProd vInf h :=
          le_trans (le_trans (Nat.le_succ a) (Nat.lt_two_pow_self (n := h)).le)
            (le_trans (two_pow_le_partialProd hInv.2.1)
              (Nat.le_mul_of_pos_right _
                (partialProd_pos fun r hr ↦ le_trans one_le_two (hInv.2.2.1 r hr))))
        have ha_lt : a < b ^ (partialProd uInf h * partialProd vInf h) :=
          lt_of_lt_of_le (a.lt_pow_self hInv.1)
            (Nat.pow_le_pow_right (le_trans one_le_two hInv.1) hP_ge)
        exact ⟨h, Nat.le_add_left 1 a, hInv.2.2.2.2.1 ▸ ⟨ha, ha_lt⟩⟩
      · rintro ⟨h, -, ha⟩
        exact ((hInv_inf h).2.2.2.2.1 ▸ ha : a ∈ A ∩ Set.Iio _).1
  · rintro ⟨b, u, v, hb, hu, hv, rfl, rfl⟩
    exact isUniqueFinsuppRep_coeffSetInf_digitSetInf hb hu hv

/-! ### 4. Main Theorems 1.1, 1.2, and 1.3 -/

/-- **Theorem 1.1** (`main.tex`, lines 144–154): For strictly increasing positive integers
`lam : Fin m → ℕ` (`1 ≤ λ₁ < ... < λ_m`) and a proper subset `A ≠ Set.univ` of `ℕ`,
`linearRepCount A lam n = 1` holds for every `n : ℕ` if and only if there exist `b ≥ 2`, `k ≥ 1`,
and sequences `u, v : ℕ → ℕ` with `2 ≤ u r` (`r < k`) and `2 ≤ v r` (`r < k - 1`) such that
`Set.range lam = coeffSetFin b u v k` and `A = digitSetInfLast b u v k`. -/
theorem theorem_one_one {m : ℕ} {lam : Fin m → ℕ}
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_mono : StrictMono lam)
    {A : Set ℕ} (hA_proper : A ≠ Set.univ) :
    (∀ n : ℕ, linearRepCount A lam n = 1) ↔
      ∃ (b k : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ 1 ≤ k ∧ (∀ r < k, 2 ≤ u r) ∧ (∀ r < k - 1, 2 ≤ v r) ∧
        Set.range lam = coeffSetFin b u v k ∧ A = digitSetInfLast b u v k := by
  rw [forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep hlam_pos hlam_mono]
  exact isUniqueFinsuppRep_fin_iff (Set.finite_range lam) hA_proper

/-- Complete characterization without the proper-subset hypothesis `A ≠ Set.univ`: either
`A = Set.univ` and `Set.range lam = {1}` (corresponding to `k = 1, u 0 = 1`), or `A ≠ Set.univ`
and `(lam, A)` is given by Theorem 1.1 with `2 ≤ u r` (`r < k`) and `2 ≤ v r` (`r < k - 1`). -/
theorem theorem_one_one_all {m : ℕ} {lam : Fin m → ℕ}
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_mono : StrictMono lam) {A : Set ℕ} :
    (∀ n : ℕ, linearRepCount A lam n = 1) ↔
      (A = Set.univ ∧ Set.range lam = {1}) ∨
      (A ≠ Set.univ ∧ ∃ (b k : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ 1 ≤ k ∧ (∀ r < k, 2 ≤ u r) ∧ (∀ r < k - 1, 2 ≤ v r) ∧
        Set.range lam = coeffSetFin b u v k ∧ A = digitSetInfLast b u v k) := by
  rcases eq_or_ne A Set.univ with rfl | hA_proper
  · simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and]
    rw [forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep hlam_pos hlam_mono]
    refine ⟨fun hRep ↦ ?_, fun hrange ↦ ?_⟩
    · ext μ
      refine ⟨fun hμ ↦ ?_, fun h1 ↦ h1 ▸ hRep.one_mem_left⟩
      by_contra hne
      exact hne (hRep.ne_univ_of_exists_ne_left ⟨μ, hμ, 1, hRep.one_mem_left, hne⟩ rfl).elim
    · have heq_fin : coeffSetFin 2 (fun _ ↦ 1) (fun _ ↦ 2) 1 = {1} := by
        ext x
        simp only [mem_coeffSetFin_iff, mem_exponentSFin_iff, Fin.sum_univ_one, Fin.val_zero,
          partialProd_zero, mul_one, Set.mem_singleton_iff]
        constructor
        · rintro ⟨s, ⟨i, hi, rfl⟩, rfl⟩
          have hi0 : i 0 = 0 := Nat.lt_one_iff.mp (hi 0)
          simp [hi0]
        · rintro rfl
          exact ⟨0, ⟨fun _ ↦ 0, fun _ ↦ zero_lt_one, rfl⟩, rfl⟩
      have heq_dig : digitSetInfLast 2 (fun _ ↦ 1) (fun _ ↦ 2) 1 = Set.univ := by
        ext n
        simp only [Set.mem_univ, iff_true, digitSetInfLast_def,
          mem_digitSums_iff_forall_mod_eq_zero (by decide : 2 ≤ 2)]
        intro t ht
        exfalso
        apply ht
        rw [mem_exponentTInfLast_iff]
        refine ⟨fun _ ↦ 0, t, fun r ↦ absurd r.isLt (by omega), by simp⟩
      rw [hrange, ← heq_fin, ← heq_dig]
      exact isUniqueFinsuppRep_coeffSetFin_digitSetInfLast (by decide) le_rfl
        (fun _ _ ↦ le_rfl) (fun _ hr ↦ absurd hr (Nat.not_lt_zero _))
  · simp only [hA_proper, ne_eq, not_false_eq_true, false_and, true_and, false_or]
    exact theorem_one_one hlam_pos hlam_mono hA_proper

/-- **Theorem 1.2** (`main.tex`, lines 158–171): For strictly increasing infinite sequences
`lam, a : ℕ → ℕ` with `1 ≤ lam j` for all `j`, every `n : ℕ` admits a unique sequence
`idx : ℕ → ℕ` with `HasSum (fun j ↦ lam j * a (idx j)) n` if and only if there exist `b ≥ 2` and
sequences `u, v : ℕ → ℕ` with `2 ≤ u r` and `2 ≤ v r` for all `r` such that
`Set.range lam = coeffSetInf b u v` and `Set.range a = digitSetInf b u v`. -/
theorem theorem_one_two {lam a : ℕ → ℕ}
    (hlam_pos : ∀ j, 1 ≤ lam j) (hlam_mono : StrictMono lam) (ha_mono : StrictMono a) :
    (∀ n : ℕ, ∃! idx : ℕ → ℕ, HasSum (fun j ↦ lam j * a (idx j)) n) ↔
      ∃ (b : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ (∀ r, 2 ≤ u r) ∧ (∀ r, 2 ≤ v r) ∧
        Set.range lam = coeffSetInf b u v ∧ Set.range a = digitSetInf b u v := by
  rw [forall_existsUnique_hasSum_iff_isUniqueFinsuppRep hlam_pos hlam_mono ha_mono]
  exact isUniqueFinsuppRep_inf_iff (Set.infinite_range_of_injective hlam_mono.injective)
    (Set.infinite_range_of_injective ha_mono.injective)

/-- **Theorem 1.3** (`main.tex`, lines 173–187): For strictly increasing infinite sequences
`lam, a : ℕ → ℕ` with `1 ≤ lam j` and `1 ≤ a i` for all `j, i`, every `n ≥ 1` admits a unique
length `k_n` and unique `k_n`-tuples `(i, j)` with `StrictMono j` and
`∑ h : Fin k_n, lam (j h) * a (i h) = n` if and only if there exist `b ≥ 2` and sequences
`u, v : ℕ → ℕ` with `2 ≤ u r` and `2 ≤ v r` for all `r` such that
`Set.range lam = coeffSetInf b u v` and `Set.range a = digitSetInf b u v \ {0}`. -/
theorem theorem_one_three {lam a : ℕ → ℕ}
    (hlam_pos : ∀ j, 1 ≤ lam j) (hlam_mono : StrictMono lam)
    (ha_pos : ∀ i, 1 ≤ a i) (ha_mono : StrictMono a) :
    (∀ n : ℕ, 1 ≤ n → ∃! p : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ),
      StrictMono p.2.2 ∧ (∑ h : Fin p.1, lam (p.2.2 h) * a (p.2.1 h)) = n) ↔
      ∃ (b : ℕ) (u v : ℕ → ℕ),
        2 ≤ b ∧ (∀ r, 2 ≤ u r) ∧ (∀ r, 2 ≤ v r) ∧
        Set.range lam = coeffSetInf b u v ∧ Set.range a = digitSetInf b u v \ {0} := by
  rw [forall_existsUnique_finTuple_iff_isUniqueFinsuppRep hlam_pos hlam_mono ha_pos ha_mono,
    isUniqueFinsuppRep_inf_iff (Set.infinite_range_of_injective hlam_mono.injective)
      ((Set.infinite_range_of_injective ha_mono.injective).mono (Set.subset_insert 0 _))]
  refine exists₃_congr fun b u v ↦ and_congr_right fun hb ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h0_not_a : (0 : ℕ) ∉ Set.range a := by
    rintro ⟨i, hi⟩; have := ha_pos i; omega
  have h0_mem_dig : (0 : ℕ) ∈ digitSetInf b u v :=
    digitSetInf_def b u v ▸ zero_mem_digitSums (le_trans one_le_two hb)
  constructor
  · intro heq
    rw [← heq]
    exact (Set.insert_sdiff_self_of_notMem h0_not_a).symm
  · intro heq
    rw [heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0_mem_dig]

/-! ### 5. Intended-domain non-vacuity benchmarks -/

/-- Moser's classical construction (`k = 1, b = 2, u 0 = 2`): with `lam = ![1, 2]` and
`A = digitSetInfLast 2 (fun _ ↦ 2) (fun _ ↦ 2) 1` (integers supported on even binary positions),
`A ≠ Set.univ` and `linearRepCount A lam n = 1` for every `n : ℕ`. -/
theorem benchmark_moser_k1 :
    let u : ℕ → ℕ := fun _ ↦ 2
    let v : ℕ → ℕ := fun _ ↦ 2
    let lam : Fin 2 → ℕ := ![1, 2]
    let A := digitSetInfLast 2 u v 1
    A ≠ Set.univ ∧ ∀ n : ℕ, linearRepCount A lam n = 1 := by
  dsimp only
  have hu : ∀ r < 1, 2 ≤ (fun _ : ℕ ↦ 2) r := fun _ _ ↦ le_rfl
  refine ⟨digitSetInfLast_ne_univ (by decide) le_rfl (hu 0 zero_lt_one), ?_⟩
  rw [forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
  have hrange : Set.range (![1, 2] : Fin 2 → ℕ) = coeffSetFin 2 (fun _ ↦ 2) (fun _ ↦ 2) 1 := by
    ext x
    simp only [Set.mem_range, mem_coeffSetFin_iff, mem_exponentSFin_iff, Fin.sum_univ_one,
      Fin.val_zero, partialProd_zero, mul_one]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, ⟨![0], fun h ↦ by fin_cases h; decide, rfl⟩, rfl⟩
      · exact ⟨1, ⟨![1], fun h ↦ by fin_cases h; decide, rfl⟩, rfl⟩
    · rintro ⟨s, ⟨i, hi, rfl⟩, rfl⟩
      have hi0 : i 0 < 2 := hi 0
      interval_cases h0 : i 0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange]
  exact isUniqueFinsuppRep_coeffSetFin_digitSetInfLast (by decide) le_rfl
    (fun _ _ ↦ by decide) (fun _ hr ↦ absurd hr (Nat.not_lt_zero _))

/-- Two-stage finite non-vacuity check (`k = 2, b = 2, u = 2, v = 2`):
`IsUniqueFinsuppRep (coeffSetFin 2 (fun _ ↦ 2) (fun _ ↦ 2) 2)
(digitSetInfLast 2 (fun _ ↦ 2) (fun _ ↦ 2) 2)` and
`digitSetInfLast 2 (fun _ ↦ 2) (fun _ ↦ 2) 2 ≠ Set.univ`. -/
theorem benchmark_two_stage_k2 :
    let u : ℕ → ℕ := fun _ ↦ 2
    let v : ℕ → ℕ := fun _ ↦ 2
    digitSetInfLast 2 u v 2 ≠ Set.univ ∧
      IsUniqueFinsuppRep (coeffSetFin 2 u v 2) (digitSetInfLast 2 u v 2) :=
  ⟨digitSetInfLast_ne_univ (by decide) (by decide) (by decide),
    isUniqueFinsuppRep_coeffSetFin_digitSetInfLast (by decide) (by decide)
      (fun _ _ ↦ by decide) (fun _ _ ↦ by decide)⟩

/-- Infinite-stage non-vacuity check (`b = 2, u = 2, v = 2`):
`IsUniqueFinsuppRep (coeffSetInf 2 (fun _ ↦ 2) (fun _ ↦ 2))
(digitSetInf 2 (fun _ ↦ 2) (fun _ ↦ 2))`. -/
theorem benchmark_infinite_all_twos :
    IsUniqueFinsuppRep (coeffSetInf 2 (fun _ ↦ 2) (fun _ ↦ 2))
      (digitSetInf 2 (fun _ ↦ 2) (fun _ ↦ 2)) :=
  isUniqueFinsuppRep_coeffSetInf_digitSetInf (by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)

end Papers.arxiv_2303_09878

end
