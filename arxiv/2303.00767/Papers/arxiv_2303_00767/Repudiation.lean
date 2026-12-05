module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Irene García Cid, Laura Ortiz Martín,
   David Domingo Martín, Rodrigo Martín Sánchez-Ledesma, Juan Pedro Brito Méndez, Vicente Martín
   Ayuso, "A Feasible Hybrid Quantum-Assisted Digital Signature for Arbitrary Message Length",
   arXiv:2303.00767, https://arxiv.org/abs/2303.00767. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_00767.Protocol
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repudiation Analysis of the Hybrid Q-DS Protocol

This module formalizes Section II.C (Repudiation, Table III, Eq. (2), `main.tex:248-274`) and the
repudiation threshold examples in `main.tex:323,332` of `arXiv:2303.00767` (García Cid et al.,
2023).

## Main definitions

- `errorBlocks`: the set of block indices in `k_2` where Alice's tampered key `K` differs from
  `k_2` (`main.tex:251`).
- `repudiationProb`: the paper's Eq. (2) product formula
  `P_rep(n, e) = ∏_{i=0}^{e-1} (n - 2i) / (2(n - i))` (`main.tex:269-271`).

## Main results

- `repudiation_bob_mismatchCount_eq`, `repudiation_charlie_mismatchCount_eq`,
  `repudiation_success_iff`, `repudiation_zero_bob_threshold_iff`: exact deterministic
  characterization of Alice's repudiation attack (Table III, `main.tex:250-265`).
- `card_perm_exchangedIndices_eq`, `prob_exchangedIndices_event`: exact uniformity of
  `exchangedIndices γ` over `n / 2`-element subsets when `γ` is uniform in `S_n`.
- `choose_div_choose_eq_repudiationProb`, `prob_disjoint_exchangedIndices_eq_repudiationProb`,
  `protocol_repudiation_prob_eq`: exact derivation of Eq. (2) from the uniform distribution on
  `S_n` (`main.tex:267-271`).
- `prob_repudiation_threshold_eq_hypergeometric`: exact general-threshold repudiation probability
  via `TauCeti.Probability.hypergeometricMeasure`.
- `repudiationProb_one`, `repudiationProb_eq_zero_of_gt_half`, `repudiationProb_le_two_pow_neg`,
  `repudiationProb_strictAnti`, `repudiationProb_32_7`, `repudiationProb_32_4`: properties and
  numerical verifications (`0.5` for `e = 1`, `≈ 0.34%` for `(32, 7)`, `≈ 0.05` for `(32, 4)`).
- `repudiation_prob_one_of_bob_threshold_ge`, `repudiation_line323_threshold_comparison`,
  `repudiationProb_strictMono_n_fixed_e`: formalization-note theorems clarifying threshold ordering
  (`t_B < t_C`) and fixed-`e` vs. proportional-`e` dependence on `n` (`main.tex:323,332`).
-/

public section

namespace Papers.arxiv_2303_00767

open Cslib Cslib.BitString

/-! ### Deterministic Repudiation Analysis (Table III, `main.tex:248-265`) -/

/-- The set of block indices of `k_2` in which Alice introduces errors (`k_2 → K`)
(`main.tex:251`). -/
def errorBlocks {n b : ℕ} (k₂ K : BitString (n * b)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ block K i ≠ block k₂ i

theorem mem_errorBlocks_iff {n b : ℕ} (k₂ K : BitString (n * b)) (i : Fin n) :
    i ∈ errorBlocks k₂ K ↔ block K i ≠ block k₂ i := by
  simp [errorBlocks]

/-- Under injective `h_p`, when Alice replaces `k_2` by `K` in `k_a = k_1 || K`, the number of
mismatches Bob detects equals `|errorBlocks k_2 K ∩ exchangedIndices γ_c|` (`main.tex:251-265`). -/
theorem repudiation_bob_mismatchCount_eq {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    (m : Msg) :
    mismatchCount (bobExpectedSig h hp k₁ k₂ γc m) (sign h hp k₁ K m) =
      (errorBlocks k₂ K ∩ exchangedIndices γc).card := by
  rw [mismatchCount_bobExpectedSig]
  refine Finset.card_bij (fun j _ ↦
      match j with
      | Sum.inl i => i
      | Sum.inr i => i) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj
    cases j with
    | inl i =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj
      exact False.elim hj.2
    | inr i =>
      rw [Finset.mem_inter, mem_errorBlocks_iff]
      refine ⟨?_, (mem_bobKnownBlocks_inr_iff γc i).mp hj.1⟩
      intro heq
      exact hj.2 (by simp [heq])
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj₁ hj₂
    cases j₁ with
    | inl i₁ =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₁
      exact False.elim hj₁.2
    | inr i₁ =>
      cases j₂ with
      | inl i₂ =>
        simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₂
        exact False.elim hj₂.2
      | inr i₂ =>
        exact congrArg Sum.inr heq
  · intro i hi
    rw [Finset.mem_inter, mem_errorBlocks_iff] at hi
    refine ⟨Sum.inr i, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_bobKnownBlocks_inr_iff, hi.2, true_and, sign_apply, ne_eq,
      hhp.eq_iff, splitBlocks_otpEncrypt, splitBlocks_combinedKey_inr, add_right_inj]
    exact hi.1.symm

/-- Under injective `h_p`, when Alice replaces `k_2` by `K`, the number of mismatches Charlie
detects equals the total number of erroneous blocks `|errorBlocks k_2 K|`. -/
theorem repudiation_charlie_mismatchCount_eq {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (m : Msg) :
    mismatchCount (charlieExpectedSig h hp k₁ k₂ γb m) (sign h hp k₁ K m) =
      (errorBlocks k₂ K).card := by
  rw [mismatchCount_charlieExpectedSig]
  refine Finset.card_bij (fun j _ ↦
      match j with
      | Sum.inl i => i
      | Sum.inr i => i) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj
    cases j with
    | inl i =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj
      exact False.elim hj.2
    | inr i =>
      rw [mem_errorBlocks_iff]
      intro heq
      exact hj.2 (by simp [heq])
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, sign_apply, ne_eq, hhp.eq_iff, splitBlocks_otpEncrypt] at hj₁ hj₂
    cases j₁ with
    | inl i₁ =>
      simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₁
      exact False.elim hj₁.2
    | inr i₁ =>
      cases j₂ with
      | inl i₂ =>
        simp only [splitBlocks_combinedKey_inl, not_true_eq_false] at hj₂
        exact False.elim hj₂.2
      | inr i₂ =>
        exact congrArg Sum.inr heq
  · intro i hi
    rw [mem_errorBlocks_iff] at hi
    refine ⟨Sum.inr i, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_charlieKnownBlocks_inr, true_and, sign_apply, ne_eq,
      hhp.eq_iff, splitBlocks_otpEncrypt, splitBlocks_combinedKey_inr, add_right_inj]
    exact hi.symm

/-- Exact repudiation condition (`main.tex:250-251,273`): with injective `h_p`, Alice succeeds
(Bob accepts with threshold `tB` and Charlie rejects with threshold `tC`) iff at most `tB` error
blocks land in Bob's known set `exchangedIndices γ_c` and strictly more than `tC` error blocks
exist in `k_2`. -/
theorem repudiation_success_iff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb γc : Equiv.Perm (Fin n))
    (tB tC : ℕ) (m : Msg) :
    (bobAccepts h hp k₁ k₂ γc tB m (sign h hp k₁ K m) ∧
      ¬ charlieAccepts h hp k₁ k₂ γb tC m (sign h hp k₁ K m)) ↔
        (errorBlocks k₂ K ∩ exchangedIndices γc).card ≤ tB ∧ tC < (errorBlocks k₂ K).card := by
  rw [bobAccepts_iff_mismatchCount, charlieAccepts_iff_mismatchCount,
    repudiation_bob_mismatchCount_eq h hhp, repudiation_charlie_mismatchCount_eq h hhp, not_le]

/-- Under zero-error verification for Bob (`tB = 0`) and injective `h_p`, Bob accepts Alice's
tampered signature iff 100% of the introduced errors lie outside Bob's known blocks
(`main.tex:251`). -/
theorem repudiation_zero_bob_threshold_iff {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γc : Equiv.Perm (Fin n))
    (m : Msg) :
    bobAccepts h hp k₁ k₂ γc 0 m (sign h hp k₁ K m) ↔
      Disjoint (errorBlocks k₂ K) (exchangedIndices γc) := by
  rw [bobAccepts_iff_mismatchCount, repudiation_bob_mismatchCount_eq h hhp, Nat.le_zero,
    Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-! ### Exact Uniformity of Exchanged Block Subsets Under `γ ~ Unif(S_n)` -/

/-- Auxiliary equivalence between permutations `γ ∈ S_n` with `exchangedIndices γ = S` and pairs of
bijections mapping the first `n / 2` indices onto `S` and the remaining indices onto `Sᶜ`. -/
private def permExchangedFiberEquiv {n : ℕ} (S : Finset (Fin n)) :
    {γ : Equiv.Perm (Fin n) // exchangedIndices γ = S} ≃
      ({i : Fin n // i.val < n / 2} ≃ {j : Fin n // j ∈ S}) ×
        ({i : Fin n // ¬ i.val < n / 2} ≃ {j : Fin n // j ∉ S}) where
  toFun := fun ⟨γ, hγ⟩ ↦
    ( { toFun := fun ⟨i, hi⟩ ↦ ⟨γ i,
      hγ ▸ (mem_exchangedIndices_iff γ (γ i)).mpr (by simpa using hi)⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨γ.symm j, (mem_exchangedIndices_iff γ j).mp (hγ.symm ▸ hj)⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (γ.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (γ.apply_symm_apply j) },
      { toFun := fun ⟨i, hi⟩ ↦
          ⟨γ i, by
            rw [← hγ, mem_exchangedIndices_iff]
            simpa using hi⟩
        invFun := fun ⟨j, hj⟩ ↦
          ⟨γ.symm j, by
            intro hlt
            exact hj (hγ ▸ (mem_exchangedIndices_iff γ j).mpr hlt)⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (γ.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (γ.apply_symm_apply j) } )
  invFun := fun ⟨e₁, e₂⟩ ↦
    let γ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (fun i : Fin n ↦ i.val < n / 2)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun j : Fin n ↦ j ∈ S)))
    ⟨γ, by
      ext j
      rw [mem_exchangedIndices_iff]
      by_cases hj : j ∈ S
      · have hsymm : γ.symm j = (e₁.symm ⟨j, hj⟩).val := by
          simp [γ, Equiv.sumCompl_symm_apply_of_pos hj]
        simp [hj, hsymm, (e₁.symm ⟨j, hj⟩).property]
      · have hsymm : γ.symm j = (e₂.symm ⟨j, hj⟩).val := by
          simp [γ, Equiv.sumCompl_symm_apply_of_neg hj]
        simp [hj, hsymm, (e₂.symm ⟨j, hj⟩).property]⟩
  left_inv := by
    rintro ⟨γ, hγ⟩
    apply Subtype.ext
    ext i
    dsimp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    by_cases hi : i.val < n / 2
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n ↦ i.val < n / 2) hi]
      rfl
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n ↦ i.val < n / 2) hi]
      rfl
  right_inv := by
    rintro ⟨e₁, e₂⟩
    ext ⟨i, hi⟩
    · simp
    · simp

/-- Every `(n / 2)`-element subset `S ⊆ Fin n` is realized by exactly `(n / 2)! * (n - n / 2)!`
permutations `γ ∈ S_n`. -/
theorem card_perm_exchangedIndices_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.card = n / 2) :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ exchangedIndices γ = S).card =
      (n / 2).factorial * (n - n / 2).factorial := by
  have hcard_lt : Fintype.card {i : Fin n // i.val < n / 2} = n / 2 := by
    rw [Fintype.card_subtype]
    have hsub : n / 2 ≤ n := Nat.div_le_self n 2
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < n / 2).card =
        (Finset.univ : Finset (Fin (n / 2))).card := by
      refine Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
      intro b _
      exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hsub⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    simpa using hbij
  have hcard_nlt : Fintype.card {i : Fin n // ¬ i.val < n / 2} = n - n / 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_lt]
  have hcard_S : Fintype.card {j : Fin n // j ∈ S} = n / 2 := by
    rw [Fintype.card_coe, hS]
  have hcard_nS : Fintype.card {j : Fin n // j ∉ S} = n - n / 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_S]
  have h1 : Fintype.card ({i : Fin n // i.val < n / 2} ≃ {j : Fin n // j ∈ S}) =
      (n / 2).factorial := by
    have heq := Fintype.equivOfCardEq (hcard_lt.trans hcard_S.symm)
    rw [Fintype.card_equiv heq, hcard_lt]
  have h2 : Fintype.card ({i : Fin n // ¬ i.val < n / 2} ≃ {j : Fin n // j ∉ S}) =
      (n - n / 2).factorial := by
    have heq := Fintype.equivOfCardEq (hcard_nlt.trans hcard_nS.symm)
    rw [Fintype.card_equiv heq, hcard_nlt]
  rw [← Fintype.card_subtype, Fintype.card_congr (permExchangedFiberEquiv S),
    Fintype.card_prod, h1, h2]

/-- Counting permutations satisfying a subset predicate `P (exchangedIndices γ)` factors cleanly
through the `(n / 2)`-element powerset of `Fin n`. -/
theorem card_perm_filter_exchangedIndices {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ P (exchangedIndices γ)).card =
      (((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter P).card *
        ((n / 2).factorial * (n - n / 2).factorial) := by
  have hmaps : ∀ γ ∈ Finset.univ.filter (fun γ : Equiv.Perm (Fin n) ↦ P (exchangedIndices γ)),
      exchangedIndices γ ∈ ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter P := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      card_exchangedIndices]
    exact hγ
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hconst :
      ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter P,
        ((Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ P (exchangedIndices γ)).filter
          fun γ ↦ exchangedIndices γ = S).card = (n / 2).factorial * (n - n / 2).factorial := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    have hfilt :
        ((Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ P (exchangedIndices γ)).filter
          fun γ ↦ exchangedIndices γ = S) =
        (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ exchangedIndices γ = S) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hS.2, h⟩⟩
    rw [hfilt, card_perm_exchangedIndices_eq hS.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Master uniformity theorem: for any predicate `P` on subsets of `Fin n`, the probability that
`P (exchangedIndices γ)` holds under `γ ~ Unif(S_n)` equals the uniform probability over
`Finset.powersetCard (n / 2) Finset.univ`. -/
theorem prob_exchangedIndices_event {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {γ | P (exchangedIndices γ)}).toReal =
      ((((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter P).card : ℝ) /
        (n.choose (n / 2) : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦
      γ ∈ {γ | P (exchangedIndices γ)}).card =
      (((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter P).card *
        ((n / 2).factorial * (n - n / 2).factorial) :=
    card_perm_filter_exchangedIndices P
  rw [hfilt, card_perm_blocks]
  have hfac : n.choose (n / 2) * (n / 2).factorial * (n - n / 2).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
  have hpos : (0 : ℝ) < ((n / 2).factorial : ℝ) * ((n - n / 2).factorial : ℝ) := by
    positivity
  rw [← hfac]
  push_cast
  rw [mul_assoc (n.choose (n / 2) : ℝ), mul_div_mul_right _ _ (ne_of_gt hpos)]

/-! ### Equation (2): Exact Repudiation Probability Formula (`main.tex:267-274`) -/

/-- The paper's Eq. (2) repudiation probability formula (`main.tex:269-271`):
`P_rep(n, e) = ∏_{i=0}^{e-1} (n - 2i) / (2(n - i))`. -/
noncomputable def repudiationProb (n e : ℕ) : ℝ :=
  ∏ i ∈ Finset.range e, (((n : ℝ) - 2 * (i : ℝ)) / (2 * ((n : ℝ) - (i : ℝ))))

@[simp]
theorem repudiationProb_zero (n : ℕ) : repudiationProb n 0 = 1 := by
  simp [repudiationProb]

/-- For `e = 1` error block, `P_rep(n, 1) = 1 / 2`, independent of `n > 0` (`main.tex:267`). -/
theorem repudiationProb_one {n : ℕ} (hn : 0 < n) : repudiationProb n 1 = 1 / 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [repudiationProb]
  field_simp [hnr]

/-- Combinatorial identity connecting the binomial ratio `C(n - e, n / 2) / C(n, n / 2)` to
Eq. (2)'s product formula `repudiationProb n e` for every even `n > 0` and `e ≤ n`. -/
theorem choose_div_choose_eq_repudiationProb {n e : ℕ} (hn : Even n) (hn0 : 0 < n) (he : e ≤ n) :
    (((n - e).choose (n / 2) : ℝ) / (n.choose (n / 2) : ℝ)) = repudiationProb n e := by
  rcases hn with ⟨m, rfl⟩
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  induction e with
  | zero =>
    have hpos : (0 : ℝ) < ((m + m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + m)
    simp [repudiationProb, div_self (ne_of_gt hpos)]
  | succ e ih =>
    have ih' := ih (Nat.le_of_succ_le he)
    rw [repudiationProb, Finset.prod_range_succ, ← repudiationProb, ← ih']
    have hden_ne : (2 * (((m + m : ℕ) : ℝ) - (e : ℝ))) ≠ 0 := by
      have hlt : (e : ℝ) < ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : e < m + m)
      linarith
    have hchoose_pos : (0 : ℝ) < ((m + m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + m)
    have hchoose_ne : ((m + m).choose m : ℝ) ≠ 0 := ne_of_gt hchoose_pos
    rw [div_mul_div_comm, div_eq_div_iff hchoose_ne (mul_ne_zero hchoose_ne hden_ne)]
    have hstep : (((m + m - (e + 1)).choose m : ℝ) * (2 * (((m + m : ℕ) : ℝ) - (e : ℝ)))) =
        (((m + m - e).choose m : ℝ) * (((m + m : ℕ) : ℝ) - 2 * (e : ℝ))) := by
      by_cases hem : e < m
      · have ha : m ≤ m + m - (e + 1) := by omega
        have hsucc : m + m - (e + 1) + 1 = m + m - e := by omega
        have hnat : (m + m - e).choose m * (m + m - e - m) =
            (m + m - e) * (m + m - (e + 1)).choose m := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + m - (e + 1)) (k := m) ha
          have h2 := Nat.choose_mul_factorial_mul_factorial (n := m + m - e) (k := m) (by omega)
          have hsub : m + m - e - m = (m + m - (e + 1) - m) + 1 := by omega
          have hfac1 : (m + m - e).factorial = (m + m - e) * (m + m - (e + 1)).factorial := by
            rw [← hsucc, Nat.factorial_succ]
          have hfac2 : (m + m - e - m).factorial =
              (m + m - e - m) * (m + m - (e + 1) - m).factorial := by
            rw [hsub, Nat.factorial_succ]
          have hposf : 0 < m.factorial * (m + m - (e + 1) - m).factorial := by positivity
          have hmul :
              ((m + m - e).choose m * (m + m - e - m)) *
                (m.factorial * (m + m - (e + 1) - m).factorial) =
              ((m + m - e) * (m + m - (e + 1)).choose m) *
                (m.factorial * (m + m - (e + 1) - m).factorial) := by
            calc
              ((m + m - e).choose m * (m + m - e - m)) *
                  (m.factorial * (m + m - (e + 1) - m).factorial)
                  = (m + m - e).choose m * m.factorial *
                      ((m + m - e - m) * (m + m - (e + 1) - m).factorial) := by ring
              _ = (m + m - e).choose m * m.factorial * (m + m - e - m).factorial := by rw [hfac2]
              _ = (m + m - e).factorial := h2
              _ = (m + m - e) * (m + m - (e + 1)).factorial := hfac1
              _ = (m + m - e) * ((m + m - (e + 1)).choose m * m.factorial *
                    (m + m - (e + 1) - m).factorial) := by rw [h1]
              _ = ((m + m - e) * (m + m - (e + 1)).choose m) *
                    (m.factorial * (m + m - (e + 1) - m).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hposf hmul
        have hnat_r : (((m + m - e).choose m : ℝ) * ((m + m - e - m : ℕ) : ℝ)) =
            ((m + m - e : ℕ) : ℝ) * ((m + m - (e + 1)).choose m : ℝ) := by
          exact_mod_cast hnat
        have hcast1 : ((m + m - e : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) - (e : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have hcast2 : 2 * ((m + m - e - m : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) - 2 * (e : ℝ) := by
          have : 2 * (m + m - e - m) = m + m - 2 * e := by omega
          have hsub : ((m + m - 2 * e : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) - 2 * (e : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [← hsub, ← this]
          push_cast
          ring
        rw [← hcast1, ← hcast2]
        linarith
      · by_cases heq : e = m
        · rw [heq]
          have hz1 : (m + m - (m + 1)).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hz1]
          push_cast
          ring
        · have hz1 : (m + m - (e + 1)).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hz2 : (m + m - e).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hz1, hz2]
    calc
      ((m + m - (e + 1)).choose m : ℝ) * (((m + m).choose m : ℝ) *
          (2 * (((m + m : ℕ) : ℝ) - (e : ℝ))))
          = ((m + m).choose m : ℝ) * (((m + m - (e + 1)).choose m : ℝ) *
              (2 * (((m + m : ℕ) : ℝ) - (e : ℝ)))) := by ring
      _ = ((m + m).choose m : ℝ) * (((m + m - e).choose m : ℝ) *
            (((m + m : ℕ) : ℝ) - 2 * (e : ℝ))) := by rw [hstep]
      _ = ((m + m - e).choose m : ℝ) * (((m + m : ℕ) : ℝ) - 2 * (e : ℝ)) *
            ((m + m).choose m : ℝ) := by ring

/-- Exact Eq. (2) derivation from `γ_c ~ Unif(S_n)` (`main.tex:267-271`): for any even `n > 0`
and any fixed set `E` of `e` error blocks in `k_2`, the probability that all `e` errors fall in
the `n / 2` blocks unknown to Bob equals `repudiationProb n e`. -/
theorem prob_disjoint_exchangedIndices_eq_repudiationProb {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    (E : Finset (Fin n)) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {γ | Disjoint E (exchangedIndices γ)}).toReal = repudiationProb n E.card := by
  rw [prob_exchangedIndices_event (fun S ↦ Disjoint E S)]
  have hcard : (((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
      (Disjoint E)).card = (n - E.card).choose (n / 2) := by
    have h := Cslib.card_filter_disjoint_powersetCard (s := (Finset.univ : Finset (Fin n)))
      (Finset.subset_univ E) (n / 2)
    simpa [Fintype.card_fin] using h
  rw [hcard]
  exact choose_div_choose_eq_repudiationProb hn hn0 (by simpa using E.card_le_univ)

/-- End-to-end Q-DS repudiation probability theorem (`main.tex:250-273`): with even `n > 0`,
injective `h_p`, Bob's zero-error threshold `tB = 0`, and Charlie's threshold `tC < e`, Alice's
repudiation probability over uniform `γ_c ∈ S_n` equals `repudiationProb n e`. -/
theorem protocol_repudiation_prob_eq {Msg Digest : Type*} [DecidableEq Digest] {n b : ℕ}
    (hn : Even n) (hn0 : 0 < n) (h : Msg → BitString (n * b + n * b)) {hp : BitString b → Digest}
    (hhp : Function.Injective hp) (k₁ k₂ K : BitString (n * b)) (γb : Equiv.Perm (Fin n))
    (tC : ℕ) (m : Msg) (htC : tC < (errorBlocks k₂ K).card) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {γc | bobAccepts h hp k₁ k₂ γc 0 m (sign h hp k₁ K m) ∧
        ¬ charlieAccepts h hp k₁ k₂ γb tC m (sign h hp k₁ K m)}).toReal =
      repudiationProb n (errorBlocks k₂ K).card := by
  have hset : {γc : Equiv.Perm (Fin n) |
      bobAccepts h hp k₁ k₂ γc 0 m (sign h hp k₁ K m) ∧
        ¬ charlieAccepts h hp k₁ k₂ γb tC m (sign h hp k₁ K m)} =
      {γc | Disjoint (errorBlocks k₂ K) (exchangedIndices γc)} := by
    ext γc
    simp only [Set.mem_ofPred_eq, repudiation_success_iff h hhp, htC, and_true, Nat.le_zero,
      Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
  rw [hset]
  exact prob_disjoint_exchangedIndices_eq_repudiationProb hn hn0 (errorBlocks k₂ K)

/-! ### General Verification Thresholds via `TauCeti.Probability.hypergeometricMeasure` -/

/-- Exact count of `m`-element subsets of `Fin n` intersecting a fixed set `E` in exactly `k`
elements: `C(|E|, k) * C(n - |E|, m - k)`. -/
private lemma card_powersetCard_filter_inter_eq {n m k : ℕ} (E : Finset (Fin n)) (hkm : k ≤ m) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S ↦ (E ∩ S).card = k).card =
      E.card.choose k * (n - E.card).choose (m - k) := by
  have hprod :
      ((E.powersetCard k) ×ˢ (Eᶜ.powersetCard (m - k))).card =
        E.card.choose k * (n - E.card).choose (m - k) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin]
  rw [← hprod]
  refine Finset.card_bij (fun S _ ↦ (E ∩ S, Eᶜ ∩ S)) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hdisj : Disjoint (E ∩ S) (Eᶜ ∩ S) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left disjoint_compl_right
    have hunion : (E ∩ S) ∪ (Eᶜ ∩ S) = S := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx]
    have hsum : (E ∩ S).card + (Eᶜ ∩ S).card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact ⟨⟨Finset.inter_subset_left, hS.2⟩, ⟨Finset.inter_subset_left, by dsimp only; omega⟩⟩
  · intro S₁ _ S₂ _ heq
    have h1 : E ∩ S₁ = E ∩ S₂ := congrArg Prod.fst heq
    have h2 : Eᶜ ∩ S₁ = Eᶜ ∩ S₂ := congrArg Prod.snd heq
    ext x
    by_cases hx : x ∈ E
    · have := Finset.ext_iff.mp h1 x
      simpa [hx] using this
    · have := Finset.ext_iff.mp h2 x
      simpa [hx] using this
  · rintro ⟨A, B⟩ hAB
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
    rcases hAB with ⟨⟨hAE, hAcard⟩, ⟨hBEc, hBcard⟩⟩
    have hdisj : Disjoint A B := Disjoint.mono hAE hBEc disjoint_compl_right
    have hEA : E ∩ (A ∪ B) = A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxE, hxA | hxB⟩
        · exact hxA
        · exact False.elim ((Finset.mem_compl.mp (hBEc hxB)) hxE)
      · intro hxA
        exact ⟨hAE hxA, Or.inl hxA⟩
    have hEcB : Eᶜ ∩ (A ∪ B) = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxEc, hxA | hxB⟩
        · exact False.elim ((Finset.mem_compl.mp hxEc) (hAE hxA))
        · exact hxB
      · intro hxB
        exact ⟨hBEc hxB, Or.inr hxB⟩
    refine ⟨A ∪ B, ?_, Prod.ext hEA hEcB⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hEA,
      hAcard, and_true]
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    omega

/-- General-threshold repudiation probability (`main.tex:273,323`): for any error set `E ⊆ Fin n`
and Bob's permissible-error threshold `tB`, the probability under `γ_c ~ Unif(S_n)` that Bob sees
at most `tB` errors equals the hypergeometric CDF
`(TauCeti.Probability.hypergeometricMeasure n E.card (n / 2)).real {j | j ≤ tB}`. -/
theorem prob_repudiation_threshold_eq_hypergeometric {n : ℕ} (E : Finset (Fin n)) (tB : ℕ) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {γ | (E ∩ exchangedIndices γ).card ≤ tB}).toReal =
      (TauCeti.Probability.hypergeometricMeasure n E.card (n / 2)).real {j | j ≤ tB} := by
  rw [prob_exchangedIndices_event (fun S ↦ (E ∩ S).card ≤ tB),
    TauCeti.Probability.hypergeometricMeasure_real_Iic_eq_sum (by simpa using E.card_le_univ)]
  have hpart :
      ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
        (fun S ↦ (E ∩ S).card ≤ tB) =
      (Finset.Iic tB).biUnion fun k ↦
        ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
          fun S ↦ (E ∩ S).card = k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Iic]
    constructor
    · rintro ⟨hS, hle⟩
      exact ⟨(E ∩ S).card, hle, hS, rfl⟩
    · rintro ⟨k, hk, hS, hcard⟩
      exact ⟨hS, hcard ▸ hk⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.Iic tB : Set ℕ) fun k ↦
        ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
          fun S ↦ (E ∩ S).card = k := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkm : k ≤ n / 2
  · simp only [hkm, ↓reduceIte, card_powersetCard_filter_inter_eq E hkm]
    push_cast
    rfl
  · have hempty :
        (((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
          fun S ↦ (E ∩ S).card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hcard
      have hScard : S.card = n / 2 := (Finset.mem_powersetCard.mp hS).2
      have hle : (E ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    simp [hkm, hempty]

/-! ### Properties, Bounds, Numerical Examples, and Formalization Notes -/

/-- If Alice introduces strictly more than `n / 2` errors, repudiation with `tB = 0` is impossible
by pigeonhole (`P_rep(n, e) = 0`). -/
theorem repudiationProb_eq_zero_of_gt_half {n e : ℕ} (hn : Even n) (hn0 : 0 < n)
    (hlt : n / 2 < e) (he : e ≤ n) :
    repudiationProb n e = 0 := by
  rw [← choose_div_choose_eq_repudiationProb hn hn0 he]
  have hlt' : n - e < n / 2 := by
    rcases hn with ⟨m, rfl⟩
    omega
  have hz : (n - e).choose (n / 2) = 0 := Nat.choose_eq_zero_of_lt hlt'
  simp [hz]

/-- Exponential upper bound `P_rep(n, e) ≤ (1 / 2)^e` for even `n > 0` and `e ≤ n`. -/
theorem repudiationProb_le_two_pow_neg {n e : ℕ} (hn : Even n) (hn0 : 0 < n) (he : e ≤ n) :
    repudiationProb n e ≤ (1 / 2 : ℝ) ^ e := by
  by_cases hhalf : e ≤ n / 2
  · rw [repudiationProb]
    calc
      ∏ i ∈ Finset.range e, (((n : ℝ) - 2 * (i : ℝ)) / (2 * ((n : ℝ) - (i : ℝ))))
          ≤ ∏ _i ∈ Finset.range e, (1 / 2 : ℝ) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi
          have hnum : (0 : ℝ) ≤ (n : ℝ) - 2 * (i : ℝ) := by
            have : 2 * i ≤ n := by omega
            have : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have hden : (0 : ℝ) < 2 * ((n : ℝ) - (i : ℝ)) := by
            have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
            linarith
          exact div_nonneg hnum (le_of_lt hden)
        · intro i hi
          rw [Finset.mem_range] at hi
          have hden : (0 : ℝ) < 2 * ((n : ℝ) - (i : ℝ)) := by
            have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
            linarith
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          linarith
      _ = (1 / 2 : ℝ) ^ e := by simp
  · rw [repudiationProb_eq_zero_of_gt_half hn hn0 (by omega) he]
    positivity

/-- Strict monotonicity in `e` (`main.tex:273`): introducing more error blocks strictly decreases
`P_rep(n, e)` (for `e₁ < e₂ ≤ n` with `e₁ < n / 2`). -/
theorem repudiationProb_strictAnti {n e₁ e₂ : ℕ} (hn : Even n) (hn0 : 0 < n)
    (hlt : e₁ < e₂) (he₁ : e₁ < n / 2) (he₂ : e₂ ≤ n) :
    repudiationProb n e₂ < repudiationProb n e₁ := by
  have hstep : ∀ k, k < n / 2 → repudiationProb n (k + 1) < repudiationProb n k := by
    intro k hk
    have hk_le : k ≤ n := by omega
    have hpos : 0 < repudiationProb n k := by
      rw [← choose_div_choose_eq_repudiationProb hn hn0 hk_le]
      have hc1 : (0 : ℝ) < ((n - k).choose (n / 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : n / 2 ≤ n - k)
      have hc2 : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
      exact div_pos hc1 hc2
    rw [repudiationProb, Finset.prod_range_succ, ← repudiationProb]
    have hfac_lt : (((n : ℝ) - 2 * (k : ℝ)) / (2 * ((n : ℝ) - (k : ℝ)))) < 1 := by
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - (k : ℝ)) := by
        have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        linarith
      rw [div_lt_one hden]
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      linarith
    nlinarith
  have hmono : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n → repudiationProb n k₂ ≤ repudiationProb n k₁ := by
    intro k₁ k₂ hle hk₂
    rw [← choose_div_choose_eq_repudiationProb hn hn0 (le_trans hle hk₂),
      ← choose_div_choose_eq_repudiationProb hn hn0 hk₂]
    have hc2 : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hc2)
    exact_mod_cast Nat.choose_le_choose (n / 2) (by omega : n - k₂ ≤ n - k₁)
  exact lt_of_le_of_lt (hmono (e₁ + 1) e₂ hlt he₂) (hstep e₁ he₁)

/-- Exact numerical verification for `n = 32, e = 7` (`main.tex:273`):
`P_rep(32, 7) = 55 / 16182 ≈ 0.003399`, matching the paper's `0.34%`. -/
theorem repudiationProb_32_7 :
    repudiationProb 32 7 = 55 / 16182 ∧
      (0.00339 : ℝ) < repudiationProb 32 7 ∧ repudiationProb 32 7 < (0.00340 : ℝ) := by
  have hval : repudiationProb 32 7 = 55 / 16182 := by
    simp [repudiationProb, Finset.prod_range_succ]
    norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Exact numerical verification for `n = 32, e = 4` (`main.tex:323`):
`P_rep(32, 4) = 91 / 1798 ≈ 0.05061`, matching the paper's `0.05`. -/
theorem repudiationProb_32_4 :
    repudiationProb 32 4 = 91 / 1798 ∧
      (0.0506 : ℝ) < repudiationProb 32 4 ∧ repudiationProb 32 4 < (0.0507 : ℝ) := by
  have hval : repudiationProb 32 4 = 91 / 1798 := by
    simp [repudiationProb, Finset.prod_range_succ]
    norm_num
  refine ⟨hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Formalization Note (`main.tex:273,323`): if Bob's permissible-error threshold `tB` is at least
`tC + 1` (i.e. Bob is not strictly stricter than Charlie), then any error set `E` of size
`e = tC + 1` causes Bob to accept with probability `1` while Charlie deterministically rejects. -/
theorem repudiation_prob_one_of_bob_threshold_ge {n tB tC : ℕ} (E : Finset (Fin n))
    (hE : E.card = tC + 1) (ht : tC + 1 ≤ tB) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {γ | (E ∩ exchangedIndices γ).card ≤ tB}).toReal = 1 := by
  rw [prob_exchangedIndices_event (fun S ↦ (E ∩ S).card ≤ tB)]
  have hall :
      ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).filter
        (fun S ↦ (E ∩ S).card ≤ tB) =
      (Finset.univ : Finset (Fin n)).powersetCard (n / 2) := by
    rw [Finset.filter_eq_self]
    intro S _
    have hle : (E ∩ S).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
    omega
  rw [hall, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  exact div_self (ne_of_gt hpos)

/-- Formalization Note witness for `main.tex:323`: for `n = 32` blocks, if Bob genuinely permits
`tB = 4` errors (`25%` of his `16` known blocks of `k_2`), then an attack with `e = 4` errors
passes Bob with probability `1` and an attack with `e = 5` errors passes Bob with probability
`1759 / 1798 > 0.97`, whereas the reported `0.05` equals `repudiationProb 32 4 = 91 / 1798`
(zero-error Bob threshold `tB = 0`, `e = 4`). -/
theorem repudiation_line323_threshold_comparison :
    (TauCeti.Probability.hypergeometricMeasure 32 4 16).real {j | j ≤ 4} = 1 ∧
      (TauCeti.Probability.hypergeometricMeasure 32 5 16).real {j | j ≤ 4} = 1759 / 1798 ∧
      (0.97 : ℝ) < (TauCeti.Probability.hypergeometricMeasure 32 5 16).real {j | j ≤ 4} := by
  have h4 : (TauCeti.Probability.hypergeometricMeasure 32 4 16).real {j | j ≤ 4} = 1 := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_Iic_eq_sum (by decide : 4 ≤ 32)]
    have hIic : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
    rw [hIic]
    norm_num [Nat.choose]
  have h5 : (TauCeti.Probability.hypergeometricMeasure 32 5 16).real {j | j ≤ 4} = 1759 / 1798 := by
    rw [TauCeti.Probability.hypergeometricMeasure_real_Iic_eq_sum (by decide : 5 ≤ 32)]
    have hIic : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
    rw [hIic]
    norm_num [Nat.choose]
  refine ⟨h4, h5, ?_⟩
  rw [h5]
  norm_num

/-- Formalization Note (`main.tex:332`): for a fixed integer number of error blocks `e ≥ 2`,
increasing `n` strictly *increases* `P_rep(n, e)` toward `2^(-e)` (e.g.,
`P_rep(16, 4) = 1 / 26 < 91 / 1798 = P_rep(32, 4)`), whereas increasing `n` reduces `P_rep`
exponentially when `e` scales proportionally with `n` (`repudiationProb_le_two_pow_neg`). -/
theorem repudiationProb_strictMono_n_fixed_e {n₁ n₂ e : ℕ} (he : 2 ≤ e)
    (h1 : 2 * e ≤ n₁) (hlt : n₁ < n₂) :
    repudiationProb n₁ e < repudiationProb n₂ e := by
  have hfac_pos : ∀ i ∈ Finset.range e,
      (0 : ℝ) < (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ)))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hnum : (0 : ℝ) < (n₁ : ℝ) - 2 * (i : ℝ) := by
      have : 2 * (i : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 2 * i < n₁)
      linarith
    have hden : (0 : ℝ) < 2 * ((n₁ : ℝ) - (i : ℝ)) := by
      have : (i : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : i < n₁)
      linarith
    exact div_pos hnum hden
  have hfac_le : ∀ i ∈ Finset.range e,
      (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ)))) ≤
        (((n₂ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₂ : ℝ) - (i : ℝ)))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hden₁ : (0 : ℝ) < 2 * ((n₁ : ℝ) - (i : ℝ)) := by
      have : (i : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : i < n₁)
      linarith
    have hden₂ : (0 : ℝ) < 2 * ((n₂ : ℝ) - (i : ℝ)) := by
      have : (i : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : i < n₂)
      linarith
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hlt_r : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith [hlt_r, hi_nn]
  have hfac_lt_one :
      (((n₁ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₁ : ℝ) - (1 : ℝ)))) <
        (((n₂ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₂ : ℝ) - (1 : ℝ)))) := by
    have hden₁ : (0 : ℝ) < 2 * ((n₁ : ℝ) - 1) := by
      have : (1 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 1 < n₁)
      linarith
    have hden₂ : (0 : ℝ) < 2 * ((n₂ : ℝ) - 1) := by
      have : (1 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 1 < n₂)
      linarith
    rw [div_lt_div_iff₀ hden₁ hden₂]
    have hlt_r : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
    nlinarith
  have h1_mem : 1 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
  rw [repudiationProb, repudiationProb, ← Finset.mul_prod_erase _ _ h1_mem,
    ← Finset.mul_prod_erase _ _ h1_mem]
  simp only [Nat.cast_one]
  have hrest_pos : (0 : ℝ) < ∏ i ∈ (Finset.range e).erase 1,
      (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ)))) :=
    Finset.prod_pos fun i hi ↦ hfac_pos i (Finset.mem_of_mem_erase hi)
  have hrest_le :
      ∏ i ∈ (Finset.range e).erase 1,
          (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ)))) ≤
        ∏ i ∈ (Finset.range e).erase 1,
          (((n₂ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₂ : ℝ) - (i : ℝ)))) :=
    Finset.prod_le_prod₀ (fun i hi ↦ le_of_lt (hfac_pos i (Finset.mem_of_mem_erase hi)))
      (fun i hi ↦ hfac_le i (Finset.mem_of_mem_erase hi))
  have h1_pos : (0 : ℝ) < (((n₂ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₂ : ℝ) - (1 : ℝ)))) :=
    lt_trans (by simpa using hfac_pos 1 h1_mem) hfac_lt_one
  calc
    (((n₁ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₁ : ℝ) - (1 : ℝ)))) *
        ∏ i ∈ (Finset.range e).erase 1,
          (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ))))
        < (((n₂ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₂ : ℝ) - (1 : ℝ)))) *
          ∏ i ∈ (Finset.range e).erase 1,
            (((n₁ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₁ : ℝ) - (i : ℝ)))) :=
      mul_lt_mul_of_pos_right (by simpa using hfac_lt_one) hrest_pos
    _ ≤ (((n₂ : ℝ) - 2 * (1 : ℝ)) / (2 * ((n₂ : ℝ) - (1 : ℝ)))) *
          ∏ i ∈ (Finset.range e).erase 1,
            (((n₂ : ℝ) - 2 * (i : ℝ)) / (2 * ((n₂ : ℝ) - (i : ℝ)))) :=
      mul_le_mul_of_nonneg_left hrest_le (le_of_lt h1_pos)

/-- Concrete instance of `repudiationProb_strictMono_n_fixed_e`:
`P_rep(16, 4) = 1 / 26 < 91 / 1798 = P_rep(32, 4)`. -/
theorem repudiationProb_16_4_lt_32_4 :
    repudiationProb 16 4 = 1 / 26 ∧ repudiationProb 16 4 < repudiationProb 32 4 := by
  have h16 : repudiationProb 16 4 = 1 / 26 := by
    simp [repudiationProb, Finset.prod_range_succ]
    norm_num
  have h32 := repudiationProb_32_4.1
  refine ⟨h16, ?_⟩
  rw [h16, h32]
  norm_num

/-- Unconditional non-degenerate witness for `protocol_repudiation_prob_eq` on `n = 32, b = 1`
with `e = 7` error blocks, `tB = 0`, `tC = 0`, matching `main.tex:273`'s exact `55 / 16182`. -/
theorem repudiation_nondegenerate_witness :
    ∃ (h : List Bool → BitString (32 * 1 + 32 * 1))
      (hp : BitString 1 → BitString 1)
      (k₁ k₂ K : BitString (32 * 1))
      (γb : Equiv.Perm (Fin 32))
      (m : List Bool),
      Function.Injective hp ∧ (errorBlocks k₂ K).card = 7 ∧
      ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 32))).toOuterMeasure
        {γc | bobAccepts h hp k₁ k₂ γc 0 m (sign h hp k₁ K m) ∧
          ¬ charlieAccepts h hp k₁ k₂ γb 0 m (sign h hp k₁ K m)}).toReal = 55 / 16182 := by
  let h : List Bool → BitString (32 * 1 + 32 * 1) := fun msg i ↦ msg.getD i.val false
  let k₁ : BitString (32 * 1) := fun i ↦ decide (i.val % 2 = 0)
  let k₂ : BitString (32 * 1) := fun i ↦ decide (i.val % 2 = 1)
  let K : BitString (32 * 1) := fun i ↦ if i.val < 7 then !(k₂ i) else k₂ i
  have hcard : (errorBlocks (n := 32) (b := 1) k₂ K).card = 7 := by
    have hset : errorBlocks (n := 32) (b := 1) k₂ K =
        Finset.univ.filter fun i : Fin 32 ↦ i.val < 7 := by
      ext i
      simp only [mem_errorBlocks_iff, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      constructor
      · intro hne
        by_contra hge
        apply hne
        ext r
        have hf : (finProdFinEquiv (i, r)).val = i.val := by
          simp [finProdFinEquiv]
        simp [block_apply, K, hf, hge]
      · intro hlt heq
        have h0 := congrFun heq ⟨0, by decide⟩
        have hf : (finProdFinEquiv (i, (⟨0, by decide⟩ : Fin 1))).val = i.val := by
          simp [finProdFinEquiv]
        have hlt' : (finProdFinEquiv (i, (⟨0, by decide⟩ : Fin 1))).val < 7 := hf ▸ hlt
        simp only [block_apply, K, hlt', ↓reduceIte] at h0
        cases k₂ (finProdFinEquiv (i, ⟨0, by decide⟩)) <;> simp at h0
    rw [hset]
    decide
  refine ⟨h, id, k₁, k₂, K, Equiv.swap 0 1, [true, false, true], Function.injective_id, hcard, ?_⟩
  rw [protocol_repudiation_prob_eq ⟨16, rfl⟩ (by decide) _ Function.injective_id _ _ _ _ 0 _
    (by omega), hcard, repudiationProb_32_7.1]

end Papers.arxiv_2303_00767

end
