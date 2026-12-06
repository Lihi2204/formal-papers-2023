module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_03676.RefinedWeightDist
public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# MacWilliams-Type Duality for the Refined Weight Distribution

This module formalizes Sections 3.6–3.10 of Section 3 of Gruica, Jany,
and Ravagnani, *LRCs: Duality, LP Bounds, and Field Size* (`arXiv:2309.03676v1`). Building on the
refined weight distribution $W_i^S(\mathcal{C})$ and shortened subcodes $\mathcal{C}(T)$ in
`Papers.arxiv_2309_03676.RefinedWeightDist`, we prove Claim A, the MacWilliams binomial-moment
identity (Proposition 3.6), upper binomial inversion (Lemma 3.7), the MacWilliams-type duality
theorem expressing $W_i^S(\mathcal{C})$ in terms of $W_j^D(\mathcal{C}^\perp)$ for $D \subseteq S$
(Theorem 3.8), its $S = \emptyset$ reduction to the classical Krawtchouk MacWilliams identity
(Remark 3.9), and the equicardinal dual determination corollary when $|S| \le d(\mathcal{C}^\perp)$
(Corollary 3.10).

## Main declarations

* `Papers.arxiv_2309_03676.sum_compl_refinedWeightDist_eq`,
  `Papers.arxiv_2309_03676.sum_choose_mul_refinedWeightDist_eq`,
  `Papers.arxiv_2309_03676.sum_choose_mul_refinedWeightDist_eq_full`: Claim A and Proposition 3.6,
  the MacWilliams binomial-moment identity for $W_i^S(\mathcal{C})$.
* `Papers.arxiv_2309_03676.binomial_inversion_upper`,
  `Papers.arxiv_2309_03676.binomial_inversion_upper_full`: Lemma 3.7, upper
  binomial inversion.
* `Papers.arxiv_2309_03676.refinedWeightDist_macWilliams`,
  `Papers.arxiv_2309_03676.refinedWeightDist_macWilliams_full`: Theorem 3.8,
  the MacWilliams-type duality identity for the refined weight distribution.
* `Papers.arxiv_2309_03676.sum_Icc_choose_eq_krawtchouk`,
  `Papers.arxiv_2309_03676.refinedWeightDist_macWilliams_empty_rhs`,
  `Papers.arxiv_2309_03676.refinedWeightDist_macWilliams_empty_eq_classical_krawtchouk`,
  `Papers.arxiv_2309_03676.refinedWeightDist_macWilliams_empty_eq_sum_div`: Remark 3.9,
  specializing Theorem 3.8 at $S = \emptyset$ to recover the classical Krawtchouk MacWilliams
  identity.
* `Papers.arxiv_2309_03676.refinedWeightDist_of_card_le_dual_minDist`,
  `Papers.arxiv_2309_03676.refinedWeightDist_of_card_le_dual_minDist_of_card_le`,
  `Papers.arxiv_2309_03676.refinedWeightDist_of_card_le_dual_minDist_of_nonempty`: Corollary 3.10,
  expressing $W_i^S(\mathcal{C})$ purely in terms of $W_j^T(\mathcal{C}^\perp)$ with $|T| = |S|$
  when $|S| \le d(\mathcal{C}^\perp)$.

## Source correspondence

* `GJR.tex`, Section 3 (lines 511–669):
  * Claim A (lines 555–574):
    `sum_compl_refinedWeightDist_eq`.
  * Proposition 3.6 (lines 513–582):
    `sum_choose_mul_refinedWeightDist_eq`, `sum_choose_mul_refinedWeightDist_eq_full`.
  * Lemma 3.7 (lines 588–604): `binomial_inversion_upper`,
    `binomial_inversion_upper_full`.
  * Theorem 3.8 (lines 610–617): `refinedWeightDist_macWilliams`,
    `refinedWeightDist_macWilliams_full`.
  * Remark 3.9 (lines 619–622): `sum_Icc_choose_eq_krawtchouk`,
    `refinedWeightDist_macWilliams_empty_rhs`,
    `refinedWeightDist_macWilliams_empty_eq_classical_krawtchouk`,
    `refinedWeightDist_macWilliams_empty_eq_sum_div`.
  * Corollary 3.10 (lines 631–662):
    `refinedWeightDist_of_card_le_dual_minDist`,
    `refinedWeightDist_of_card_le_dual_minDist_of_card_le`,
    `refinedWeightDist_of_card_le_dual_minDist_of_nonempty`,
    `top_counterexample_refinedWeightDist_of_card_le_dual_minDist`.

## Formalization Notes

* In Corollary 3.10 (lines 631–662), the proof (line 652) splits the sum over
  $0 \le j \le n$ into $j = 0$ and $d^\perp \le j \le n$ using $W_j^D(\mathcal{C}^\perp) = 0$ for
  $1 \le j < d^\perp$. This requires $d^\perp \ge 1$ (equivalently $\mathcal{C}^\perp \ne \{0\}$,
  i.e., $\mathcal{C} \ne \mathbb{F}_q^n$, which holds under the standing non-trivial code
  convention of Section 2, line 274). When $\mathcal{C} = \top$ and $S = \emptyset$, $d^\perp = 0$
  includes $j = 0$ in the second sum and falsifies the formula at $i = 0$
  (`top_counterexample_refinedWeightDist_of_card_le_dual_minDist`); this is made explicit via
  `C ≠ ⊤`.
-/

public section

open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2309_03676

/-! ### 4. Claim A and the MacWilliams Binomial-Moment Identity (Proposition 3.6) -/

section BinomialMomentIdentity

/-- Superset binomial identity (Proposition 3.6 proof, lines 547–552): for $B \subseteq S$ and
$q \notin \{0, 1\}$,
$$\sum_{B \subseteq A \subseteq S} (-1)^{|A|} q^{-|A|} =
  q^{-|S|} (q - 1)^{|S|} (1 - q)^{-|B|}.$$ -/
private lemma sum_superset_neg_one_pow_mul_inv_pow {ι : Type*} [DecidableEq ι] {S B : Finset ι}
    (hBS : B ⊆ S) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (∑ A ∈ S.powerset with B ⊆ A, (-1 : ℝ) ^ A.card * (q⁻¹) ^ A.card) =
      (q⁻¹) ^ S.card * (q - 1) ^ S.card * (1 - q) ^ (-(B.card : ℤ)) := by
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hbij : (∑ A ∈ S.powerset with B ⊆ A, (-1 : ℝ) ^ A.card * (q⁻¹) ^ A.card) =
      (-q⁻¹) ^ B.card * ∑ E ∈ (S \ B).powerset, (-q⁻¹) ^ E.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun A _ ↦ A \ B) (fun E _ ↦ E ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
      exact Finset.sdiff_subset_sdiff hA.1 Finset.Subset.rfl
    · intro E hE
      simp only [Finset.mem_powerset, Finset.subset_sdiff] at hE
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hE.1 hBS, Finset.subset_union_right⟩
    · intro A hA; exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA).2
    · intro E hE
      exact Finset.union_sdiff_cancel_right
        (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hE)).2
    · intro A hA
      have hBA : B ⊆ A := (Finset.mem_filter.mp hA).2
      have hcard : B.card + (A \ B).card = A.card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hBA]
      rw [← pow_add, hcard, ← mul_pow, neg_one_mul]
  rw [hbij, sum_powerset_pow, Finset.card_sdiff_of_subset hBS]
  have h1 : 1 + -q⁻¹ = (q - 1) * q⁻¹ := by field_simp; ring
  have h2 : -q⁻¹ = (1 - q)⁻¹ * (q - 1) * q⁻¹ := by
    have hneg : 1 - q = -(q - 1) := by ring
    rw [hneg, inv_neg, neg_mul, inv_mul_cancel₀ hqm1, neg_one_mul]
  have hle : B.card ≤ S.card := Finset.card_le_card hBS
  rw [h1, h2, mul_pow, mul_pow, mul_pow]
  have hpow_q : (q⁻¹) ^ B.card * (q⁻¹) ^ (S.card - B.card) = (q⁻¹) ^ S.card := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hpow_qm1 : (q - 1) ^ B.card * (q - 1) ^ (S.card - B.card) = (q - 1) ^ S.card := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hzpow : ((1 - q)⁻¹) ^ B.card = (1 - q) ^ (-(B.card : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow]
  calc
    (1 - q) ^ (-(B.card : ℤ)) * (q - 1) ^ B.card * (q⁻¹) ^ B.card *
        ((q - 1) ^ (S.card - B.card) * (q⁻¹) ^ (S.card - B.card))
      = ((q⁻¹) ^ B.card * (q⁻¹) ^ (S.card - B.card)) *
          ((q - 1) ^ B.card * (q - 1) ^ (S.card - B.card)) *
          (1 - q) ^ (-(B.card : ℤ)) := by ring
    _ = (q⁻¹) ^ S.card * (q - 1) ^ S.card * (1 - q) ^ (-(B.card : ℤ)) := by
        rw [hpow_q, hpow_qm1]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

/-- Helper for Claim A and Proposition 3.6: for $B \subseteq S$ and any linear code $C'$, the sum
$\sum_{D \in \binom{S^c}{j - |B|}} W_j^{D \cup B}(C')$ counts weight-$j$ codewords $v \in C'$ whose
support intersects $S$ in $B$. -/
private lemma sum_compl_refinedWeightDist_eq_card_filter (C' : LinearCode F ι) {S B : Finset ι}
    (hBS : B ⊆ S) (j : ℕ) :
    ∑ D ∈ Sᶜ.powersetCard (j - B.card), (refinedWeightDist C' (D ∪ B) j : ℝ) =
      (((refinedWeightFinset C' B j).filter fun v ↦ S ∩ wordSupport v = B).card : ℝ) := by
  by_cases hBj : j < B.card
  · have hL : ∑ D ∈ Sᶜ.powersetCard (j - B.card), (refinedWeightDist C' (D ∪ B) j : ℝ) = 0 :=
      Finset.sum_eq_zero fun D _ ↦ by
        rw [refinedWeightDist_eq_zero_of_lt_card C'
          (hBj.trans_le (Finset.card_le_card Finset.subset_union_right)), Nat.cast_zero]
    have hR : ((refinedWeightFinset C' B j).filter fun v ↦ S ∩ wordSupport v = B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv _
      have h0 : refinedWeightDist C' B j = 0 := refinedWeightDist_eq_zero_of_lt_card C' hBj
      rw [refinedWeightDist_def, Finset.card_eq_zero] at h0
      exact Finset.notMem_empty v (h0 ▸ hv)
    rw [hL, hR, Nat.cast_zero]
  have hle : B.card ≤ j := Nat.le_of_not_lt hBj
  have hfib : ((refinedWeightFinset C' B j).filter fun v ↦ S ∩ wordSupport v = B).card =
      ∑ D ∈ Sᶜ.powersetCard (j - B.card),
        (((refinedWeightFinset C' B j).filter fun v ↦ S ∩ wordSupport v = B).filter
          fun v ↦ Sᶜ ∩ wordSupport v = D).card :=
    Finset.card_eq_sum_card_fiberwise fun v hv ↦ by
      obtain ⟨hvB, hSv⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, hwt, _⟩ := mem_refinedWeightFinset.mp hvB
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_left, ?_⟩
      have hunion : (S ∩ wordSupport v) ∪ (Sᶜ ∩ wordSupport v) = wordSupport v := by
        ext u; by_cases hu : u ∈ S <;> simp [hu]
      have hdisj : Disjoint (S ∩ wordSupport v) (Sᶜ ∩ wordSupport v) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_compl_right)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hSv, card_wordSupport, hwt] at hsum; omega
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  obtain ⟨hDS, hDcard⟩ := Finset.mem_powersetCard.mp hD
  have hdisj : Disjoint D B :=
    Finset.disjoint_of_subset_left hDS
      (Finset.disjoint_of_subset_right hBS disjoint_compl_left)
  have hcardDB : (D ∪ B).card = j := by
    rw [Finset.card_union_of_disjoint hdisj, hDcard, Nat.sub_add_cancel hle]
  rw [refinedWeightDist_eq_card_support_eq_of_card_eq C' hcardDB]
  congr 2; ext v
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred,
    mem_refinedWeightFinset]
  constructor
  · rintro ⟨hvC, hEq⟩
    have hSv : S ∩ wordSupport v = B := by
      ext u; have := @hDS u; have := @hBS u
      simp only [hEq, Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at *; tauto
    have hScv : Sᶜ ∩ wordSupport v = D := by
      ext u; have := @hDS u; have := @hBS u
      simp only [hEq, Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at *; tauto
    refine ⟨⟨⟨hvC, ?_, ?_⟩, hSv⟩, hScv⟩
    · rw [← card_wordSupport, hEq, hcardDB]
    · rw [hEq]; exact Finset.subset_union_right
  · rintro ⟨⟨⟨hvC, _⟩, hSv⟩, hScv⟩
    refine ⟨hvC, ?_⟩
    rw [← hScv, ← hSv]; ext u; by_cases hu : u ∈ S <;> simp [hu]

/-- **Claim A**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$, $B \subseteq S \subseteq [n]$, and $j \in \mathbb{N}$,
$$\sum_{\substack{D \subseteq S^c \\ |D| = j - |B|}} W_j^{D \cup B}(\mathcal{C}^\perp)
  = \sum_{B \subseteq D \subseteq S} (-1)^{|D| - |B|} W_j^D(\mathcal{C}^\perp).$$ -/
theorem sum_compl_refinedWeightDist_eq (C : LinearCode F ι) {S B : Finset ι} (hBS : B ⊆ S)
    (j : ℕ) :
    ∑ D ∈ Sᶜ.powersetCard (j - B.card),
        (refinedWeightDist (Submodule.euclideanDual C) (D ∪ B) j : ℝ) =
      ∑ D ∈ S.powerset with B ⊆ D,
        (-1 : ℝ) ^ (D.card - B.card) *
          (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by
  classical
  let C' := Submodule.euclideanDual C
  rw [sum_compl_refinedWeightDist_eq_card_filter C' hBS j]
  have hD : ∀ D ∈ S.powerset.filter (fun D ↦ B ⊆ D),
      (-1 : ℝ) ^ (D.card - B.card) * (refinedWeightDist C' D j : ℝ) =
        ∑ v ∈ refinedWeightFinset C' B j,
          if D ⊆ wordSupport v then (-1 : ℝ) ^ (D.card - B.card) else 0 := by
    intro D hD
    have hBD : B ⊆ D := (Finset.mem_filter.mp hD).2
    rw [← Finset.sum_filter]
    have hfilt : (refinedWeightFinset C' B j).filter (fun v ↦ D ⊆ wordSupport v) =
        refinedWeightFinset C' D j := by
      ext v
      simp only [Finset.mem_filter, mem_refinedWeightFinset]
      exact ⟨fun ⟨⟨hvC, hwt, _⟩, hDv⟩ ↦ ⟨hvC, hwt, hDv⟩,
        fun ⟨hvC, hwt, hDv⟩ ↦ ⟨⟨hvC, hwt, hBD.trans hDv⟩, hDv⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm, refinedWeightDist_def]
  rw [Finset.sum_congr rfl hD, Finset.sum_comm]
  have hv : ∀ v ∈ refinedWeightFinset C' B j,
      (∑ D ∈ S.powerset with B ⊆ D,
          if D ⊆ wordSupport v then (-1 : ℝ) ^ (D.card - B.card) else 0) =
        if S ∩ wordSupport v = B then (1 : ℝ) else 0 := by
    intro v hv
    obtain ⟨_, _, hBv⟩ := mem_refinedWeightFinset.mp hv
    have hBSv : B ⊆ S ∩ wordSupport v := Finset.subset_inter hBS hBv
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hbij : ∑ D ∈ S.powerset with B ⊆ D ∧ D ⊆ wordSupport v, (-1 : ℝ) ^ (D.card - B.card) =
        ∑ A ∈ ((S ∩ wordSupport v) \ B).powerset, (-1 : ℝ) ^ A.card := by
      refine Finset.sum_bij' (fun D _ ↦ D \ B) (fun A _ ↦ A ∪ B) ?_ ?_ ?_ ?_ ?_
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
        exact Finset.sdiff_subset_sdiff (Finset.subset_inter hD.1 hD.2.2) Finset.Subset.rfl
      · intro A hA
        simp only [Finset.mem_powerset, Finset.subset_sdiff, Finset.subset_inter_iff] at hA
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hA.1.1 hBS, Finset.subset_union_right,
          Finset.union_subset hA.1.2 hBv⟩
      · intro D hD; exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hD).2.1
      · intro A hA
        exact Finset.union_sdiff_cancel_right
          (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hA)).2
      · intro D hD; rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hD).2.1]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S ∩ wordSupport v ⊆ B ↔ S ∩ wordSupport v = B :=
      ⟨fun h ↦ Finset.Subset.antisymm h hBSv, fun h ↦ h.le⟩
    simp only [Finset.sdiff_eq_empty_iff_subset, hiff]
  rw [Finset.sum_congr rfl hv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Summing $|\mathcal{C}(S, T)|$ over all $T \in \binom{[n]}{t}$ with $S \subseteq T$ yields the
binomial-moment sum $\sum_{i=0}^t \binom{n - i}{t - i} W_i^S(\mathcal{C})$ (Proposition 3.6 proof,
lines 521–525). -/
private lemma sum_card_supportBoundedSet_eq_sum_choose_mul (C : LinearCode F ι) (S : Finset ι)
    (t : ℕ) :
    ∑ T ∈ Finset.univ.powersetCard t with S ⊆ T, ((supportBoundedSet C S T).card : ℝ) =
      ∑ i ∈ Finset.range (t + 1),
        ((Fintype.card ι - i).choose (t - i) : ℝ) * (refinedWeightDist C S i : ℝ) := by
  classical
  let U := Finset.univ.filter fun x : ι → F ↦ x ∈ C ∧ S ⊆ wordSupport x ∧ hammingNorm x ≤ t
  have hT : ∀ T ∈ (Finset.univ.powersetCard t).filter (fun T ↦ S ⊆ T),
      ((supportBoundedSet C S T).card : ℝ) =
        ∑ x ∈ U, if wordSupport x ⊆ T then 1 else 0 := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_supportBoundedSet, U]
    refine ⟨fun ⟨hxC, hSx, hxT⟩ ↦ ⟨⟨hxC, hSx, ?_⟩, hxT⟩,
      fun ⟨⟨hxC, hSx, _⟩, hxT⟩ ↦ ⟨hxC, hSx, hxT⟩⟩
    rw [← card_wordSupport, ← hTcard]; exact Finset.card_le_card hxT
  rw [Finset.sum_congr rfl hT, Finset.sum_comm]
  have hx : ∀ x ∈ U,
      (∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
          if wordSupport x ⊆ T then (1 : ℝ) else 0) =
        ((Fintype.card ι - hammingNorm x).choose (t - hammingNorm x) : ℝ) := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hfilt : (Finset.univ.powersetCard t).filter (fun T ↦ S ⊆ T ∧ wordSupport x ⊆ T) =
        (Finset.univ.powersetCard t).filter
          (fun T ↦ wordSupport x ⊆ T ∧ T ⊆ Finset.univ) := by
      ext T
      simp only [Finset.mem_filter, Finset.subset_univ, and_true]
      exact ⟨fun ⟨hT, _, hxT⟩ ↦ ⟨hT, hxT⟩, fun ⟨hT, hxT⟩ ↦ ⟨hT, hx.2.1.trans hxT, hxT⟩⟩
    have hcard_x : (wordSupport x).card ≤ t := by rw [card_wordSupport]; exact hx.2.2
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_powersetCard_filter_subset (A := wordSupport x) (Finset.subset_univ _) hcard_x,
      Finset.card_univ, card_wordSupport]
  rw [Finset.sum_congr rfl hx,
    ← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := Finset.range (t + 1))
      fun x hx ↦ Finset.mem_range_succ_iff.mpr (Finset.mem_filter.mp hx).2.2.2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ t := Finset.mem_range_succ_iff.mp hi
  have hfib : U.filter (fun x ↦ hammingNorm x = i) = refinedWeightFinset C S i := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, mem_refinedWeightFinset]
    exact ⟨fun ⟨⟨hxC, hSx, _⟩, hwt⟩ ↦ ⟨hxC, hwt, hSx⟩,
      fun ⟨hxC, hwt, hSx⟩ ↦ ⟨⟨hxC, hSx, hwt ▸ hi_le⟩, hwt⟩⟩
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
    hfib, Finset.sum_const, nsmul_eq_mul, mul_comm, refinedWeightDist_def]

/-- Dual shortened-subcode sum identity (Proposition 3.6 proof, lines 533–542): for $A \subseteq S$
and $|S| \le t$,
$$\sum_{\substack{S \subseteq T \subseteq [n] \\ |T| = t}} |\mathcal{C}^\perp(T^c \cup A)| =
  \sum_{i=0}^n \sum_{B \subseteq A}
    \mathbf{1}_{i \le n - |S| + |B|} \binom{n - |S| + |B| - i}{t - |S|}
    \sum_{\substack{D \subseteq S^c \\ |D| = i - |B|}} W_i^{D \cup B}(\mathcal{C}^\perp).$$ -/
private lemma sum_card_dual_shortenedSubcode_eq (C : LinearCode F ι) {S A : Finset ι} {t : ℕ}
    (hAS : A ⊆ S) (hSt : S.card ≤ t) :
    ∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
        (Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) =
      ∑ i ∈ Finset.range (Fintype.card ι + 1), ∑ B ∈ A.powerset,
        (if i ≤ Fintype.card ι - S.card + B.card then
          ((Fintype.card ι - S.card + B.card - i).choose (t - S.card) : ℝ)
        else 0) *
          ∑ D ∈ Sᶜ.powersetCard (i - B.card),
            (refinedWeightDist (Submodule.euclideanDual C) (D ∪ B) i : ℝ) := by
  classical
  let C' := Submodule.euclideanDual C
  let V := Finset.univ.filter fun x : ι → F ↦ x ∈ C' ∧ S ∩ wordSupport x ⊆ A
  have hT : ∀ T ∈ (Finset.univ.powersetCard t).filter (fun T ↦ S ⊆ T),
      (Nat.card (shortenedSubcode C' (Tᶜ ∪ A)) : ℝ) =
        ∑ x ∈ V, if T ⊆ (wordSupport x ∩ Sᶜ)ᶜ then 1 else 0 := by
    intro T hT
    have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
    rw [← supportBoundedSet_empty_left_card, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 2; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, mem_supportBoundedSet,
      Finset.empty_subset, true_and, V]
    simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_compl, Finset.mem_union]
    refine ⟨fun ⟨hxC, hxTA⟩ ↦ ⟨⟨hxC, fun u ⟨huS, hu⟩ ↦ ?_⟩, fun u huT ⟨hu, huS⟩ ↦ ?_⟩,
      fun ⟨⟨hxC, hxSA⟩, hTx⟩ ↦ ⟨hxC, fun u hu ↦ ?_⟩⟩
    · exact (hxTA hu).resolve_left (fun huT ↦ huT (hST huS))
    · exact huS (hAS ((hxTA hu).resolve_left (fun huTc ↦ huTc huT)))
    · by_cases huS : u ∈ S
      · exact Or.inr (hxSA ⟨huS, hu⟩)
      · exact Or.inl (fun huT ↦ hTx huT ⟨hu, huS⟩)
  rw [Finset.sum_congr rfl hT, Finset.sum_comm]
  have hx : ∀ x ∈ V,
      (∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
          if T ⊆ (wordSupport x ∩ Sᶜ)ᶜ then (1 : ℝ) else 0) =
        ((Fintype.card ι - S.card + (S ∩ wordSupport x).card - hammingNorm x).choose
          (t - S.card) : ℝ) := by
    intro x _
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSD : S ⊆ (wordSupport x ∩ Sᶜ)ᶜ := fun u huS ↦ by simp [huS]
    rw [card_powersetCard_filter_subset hSD hSt]
    have hcard : ((wordSupport x ∩ Sᶜ)ᶜ).card - S.card =
        Fintype.card ι - S.card + (S ∩ wordSupport x).card - hammingNorm x := by
      rw [Finset.card_compl, Finset.inter_comm S (wordSupport x)]
      have hunion : (wordSupport x ∩ S) ∪ (wordSupport x ∩ Sᶜ) = wordSupport x := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hdisj : Disjoint (wordSupport x ∩ S) (wordSupport x ∩ Sᶜ) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, card_wordSupport] at hsum
      have hle : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
      have hS_le : (wordSupport x ∩ S).card ≤ S.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hcard]
  rw [Finset.sum_congr rfl hx,
    ← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
      (t := Finset.range (Fintype.card ι + 1))
      fun x _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ S ∩ wordSupport x) (t := A.powerset)
    fun x hx ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBA : B ⊆ A := Finset.mem_powerset.mp hB
  have hBS : B ⊆ S := hBA.trans hAS
  by_cases hiB : i ≤ Fintype.card ι - S.card + B.card
  · simp only [hiB, ↓reduceIte]
    have hconst : ∀ x ∈ (V.filter fun x ↦ hammingNorm x = i).filter
          (fun x ↦ S ∩ wordSupport x = B),
        ((Fintype.card ι - S.card + (S ∩ wordSupport x).card - hammingNorm x).choose
          (t - S.card) : ℝ) =
        ((Fintype.card ι - S.card + B.card - i).choose (t - S.card) : ℝ) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
      sum_compl_refinedWeightDist_eq_card_filter C' hBS i]
    congr 3; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, mem_refinedWeightFinset]
    refine ⟨fun ⟨⟨⟨hxC, _⟩, hwt⟩, hEq⟩ ↦ ⟨⟨hxC, hwt, hEq ▸ Finset.inter_subset_right⟩, hEq⟩,
      fun ⟨⟨hxC, hwt, _⟩, hEq⟩ ↦ ⟨⟨⟨hxC, hEq ▸ hBA⟩, hwt⟩, hEq⟩⟩
  · simp only [hiB, ↓reduceIte, zero_mul]
    have hzero : ((V.filter fun x ↦ hammingNorm x = i).filter
        (fun x ↦ S ∩ wordSupport x = B)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hwt : hammingNorm x = i :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hEq : S ∩ wordSupport x = B := (Finset.mem_filter.mp hx).2
      have hunion : (S ∩ wordSupport x) ∪ (Sᶜ ∩ wordSupport x) = wordSupport x := by
        ext u; by_cases hu : u ∈ S <;> simp [hu]
      have hdisj : Disjoint (S ∩ wordSupport x) (Sᶜ ∩ wordSupport x) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_compl_right)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hEq, card_wordSupport, hwt] at hsum
      have hSc : (Sᶜ ∩ wordSupport x).card ≤ Fintype.card ι - S.card := by
        rw [← Finset.card_compl S]
        exact Finset.card_le_card Finset.inter_subset_left
      omega
    rw [hzero, Finset.sum_empty]

omit [DecidableEq ι] in
/-- **Proposition 3.6**: MacWilliams binomial-moment identity for the
refined weight distribution. For any linear code $\mathcal{C} \le \mathbb{F}_q^n$,
$S \subseteq [n]$, and $|S| \le t \le n$,
$$\sum_{i=0}^t \binom{n - i}{t - i} W_i^S(\mathcal{C}) =
  q^{k - n + t - |S|} (q - 1)^{|S|} \sum_{i=0}^n \sum_{D \subseteq S} \sum_{B \subseteq D}
    (-1)^{|D| - |B|} (1 - q)^{-|B|} \mathbf{1}_{i \le n - |S| + |B|}
    \binom{n - |S| + |B| - i}{t - |S|} W_i^D(\mathcal{C}^\perp),$$
where the indicator guard prevents natural-number subtraction underflow at $t = |S|$. -/
theorem sum_choose_mul_refinedWeightDist_eq (C : LinearCode F ι) {S : Finset ι} {t : ℕ}
    (hSt : S.card ≤ t) (htn : t ≤ Fintype.card ι) :
    ∑ i ∈ Finset.range (t + 1),
        ((Fintype.card ι - i).choose (t - i) : ℝ) * (refinedWeightDist C S i : ℝ) =
      (Fintype.card F : ℝ) ^
          ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) + (t : ℤ) - (S.card : ℤ)) *
        ((Fintype.card F : ℝ) - 1) ^ S.card *
        ∑ i ∈ Finset.range (Fintype.card ι + 1), ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (D.card - B.card) *
            (1 - (Fintype.card F : ℝ)) ^ (-(B.card : ℤ)) *
            (if i ≤ Fintype.card ι - S.card + B.card then
              ((Fintype.card ι - S.card + B.card - i).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ) := by
  classical
  set n := Fintype.card ι
  set k := Module.finrank F C
  set q := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ≠ 1 := by linarith
  rw [← sum_card_supportBoundedSet_eq_sum_choose_mul C S t]
  have hT : ∀ T ∈ (Finset.univ.powersetCard t).filter (fun T ↦ S ⊆ T),
      ((supportBoundedSet C S T).card : ℝ) =
        (Nat.card C : ℝ) *
          ∑ A ∈ S.powerset,
            (-1 : ℝ) ^ A.card *
              ((Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) /
                q ^ (n - t + A.card)) := fun T hT ↦ by
    obtain ⟨hTt, hST⟩ := Finset.mem_filter.mp hT
    rw [card_supportBoundedSet_eq C hST, (Finset.mem_powersetCard.mp hTt).2]
  rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, Finset.sum_comm]
  have hA2 : ∀ A ∈ S.powerset,
      (∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
          (-1 : ℝ) ^ A.card *
            ((Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) /
              q ^ (n - t + A.card))) =
        ∑ i ∈ Finset.range (n + 1), ∑ B ∈ S.powerset,
          if B ⊆ A then
            ((-1 : ℝ) ^ A.card / q ^ (n - t + A.card)) *
              ((if i ≤ n - S.card + B.card then
                  ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                else 0) *
                ∑ D ∈ S.powerset with B ⊆ D,
                  (-1 : ℝ) ^ (D.card - B.card) *
                    (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ))
          else 0 := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    have hpull : (∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
        (-1 : ℝ) ^ A.card *
          ((Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) /
            q ^ (n - t + A.card))) =
        ((-1 : ℝ) ^ A.card / q ^ (n - t + A.card)) *
          ∑ T ∈ Finset.univ.powersetCard t with S ⊆ T,
            (Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_card_dual_shortenedSubcode_eq C hAS hSt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hpow : S.powerset.filter (fun B ↦ B ⊆ A) = A.powerset := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hAS, h⟩⟩
    rw [hpow]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [sum_compl_refinedWeightDist_eq C ((Finset.mem_powerset.mp hB).trans hAS) i]
  rw [Finset.sum_congr rfl hA2, Finset.sum_comm]
  have hinner :
      (∑ i ∈ Finset.range (n + 1), ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
          if B ⊆ A then
            ((-1 : ℝ) ^ A.card / q ^ (n - t + A.card)) *
              ((if i ≤ n - S.card + B.card then
                  ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                else 0) *
                ∑ D ∈ S.powerset with B ⊆ D,
                  (-1 : ℝ) ^ (D.card - B.card) *
                    (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ))
          else 0) =
        (q ^ (n - t))⁻¹ * (q⁻¹) ^ S.card * (q - 1) ^ S.card *
          ∑ i ∈ Finset.range (n + 1), ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
            (-1 : ℝ) ^ (D.card - B.card) * (1 - q) ^ (-(B.card : ℤ)) *
              (if i ≤ n - S.card + B.card then
                ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
              else 0) *
              (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hB : ∀ B ∈ S.powerset,
        (∑ A ∈ S.powerset,
            if B ⊆ A then
              ((-1 : ℝ) ^ A.card / q ^ (n - t + A.card)) *
                ((if i ≤ n - S.card + B.card then
                    ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                  else 0) *
                  ∑ D ∈ S.powerset with B ⊆ D,
                    (-1 : ℝ) ^ (D.card - B.card) *
                      (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ))
            else 0) =
          (q ^ (n - t))⁻¹ * (q⁻¹) ^ S.card * (q - 1) ^ S.card *
            ∑ D ∈ S.powerset,
              if B ⊆ D then
                (-1 : ℝ) ^ (D.card - B.card) * (1 - q) ^ (-(B.card : ℤ)) *
                  (if i ≤ n - S.card + B.card then
                    ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                  else 0) *
                  (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ)
              else 0 := by
      intro B hB
      have hBS : B ⊆ S := Finset.mem_powerset.mp hB
      rw [← Finset.sum_filter]
      have hfactor : ∀ A ∈ S.powerset.filter (fun A ↦ B ⊆ A),
          ((-1 : ℝ) ^ A.card / q ^ (n - t + A.card)) *
              ((if i ≤ n - S.card + B.card then
                  ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                else 0) *
                ∑ D ∈ S.powerset with B ⊆ D,
                  (-1 : ℝ) ^ (D.card - B.card) *
                    (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ)) =
            ((-1 : ℝ) ^ A.card * (q⁻¹) ^ A.card) *
              ((q ^ (n - t))⁻¹ *
                ((if i ≤ n - S.card + B.card then
                    ((n - S.card + B.card - i).choose (t - S.card) : ℝ)
                  else 0) *
                  ∑ D ∈ S.powerset with B ⊆ D,
                    (-1 : ℝ) ^ (D.card - B.card) *
                      (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ))) := fun _ _ ↦ by
        rw [div_eq_mul_inv, pow_add, mul_inv, inv_pow]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul,
        sum_superset_neg_one_pow_mul_inv_pow hBS hq0 hq1, ← Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ ↦ by ring
    rw [Finset.sum_congr rfl hB, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDS : D ⊆ S := Finset.mem_powerset.mp hD
    rw [← Finset.sum_filter]
    have hpowD : S.powerset.filter (fun B ↦ B ⊆ D) = D.powerset := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hDS, h⟩⟩
    rw [hpowD]
  rw [hinner]
  have hcardC : (Nat.card C : ℝ) = q ^ k := by
    have hC : Nat.card C = Fintype.card F ^ k := by
      rw [← Nat.card_eq_fintype_card (α := F), Module.natCard_eq_pow_finrank (K := F)]
    rw [hC, Nat.cast_pow]
  have hpow_pref : q ^ ((k : ℤ) - (n : ℤ) + (t : ℤ) - (S.card : ℤ)) =
      q ^ k * (q ^ (n - t))⁻¹ * (q⁻¹) ^ S.card := by
    have hnt : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := Nat.cast_sub htn
    have hexp : (k : ℤ) - (n : ℤ) + (t : ℤ) - (S.card : ℤ) =
        (k : ℤ) + -((n - t : ℕ) : ℤ) + -(S.card : ℤ) := by omega
    rw [hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hcardC, hpow_pref]; ring

omit [DecidableEq ι] in
/-- Full-range form of **Proposition 3.6**: summing over $0 \le i \le n$
with $\binom{n - i}{n - t}$ (which equals $\binom{n - i}{t - i}$ for $i \le t$ and $0$ for
$t < i \le n$), with the natural-number underflow guard on $\binom{n - |S| + |B| - i}{t - |S|}$. -/
theorem sum_choose_mul_refinedWeightDist_eq_full (C : LinearCode F ι) {S : Finset ι} {t : ℕ}
    (hSt : S.card ≤ t) (htn : t ≤ Fintype.card ι) :
    ∑ i ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι - i).choose (Fintype.card ι - t) : ℝ) *
          (refinedWeightDist C S i : ℝ) =
      (Fintype.card F : ℝ) ^
          ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) + (t : ℤ) - (S.card : ℤ)) *
        ((Fintype.card F : ℝ) - 1) ^ S.card *
        ∑ i ∈ Finset.range (Fintype.card ι + 1), ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (D.card - B.card) *
            (1 - (Fintype.card F : ℝ)) ^ (-(B.card : ℤ)) *
            (if i ≤ Fintype.card ι - S.card + B.card then
              ((Fintype.card ι - S.card + B.card - i).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D i : ℝ) := by
  classical
  rw [← sum_choose_mul_refinedWeightDist_eq C hSt htn]
  have hsub : Finset.range (t + 1) ⊆ Finset.range (Fintype.card ι + 1) :=
    Finset.range_mono (Nat.add_le_add_right htn 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := Finset.mem_range_succ_iff.mp hi
    have hsymm : (Fintype.card ι - i).choose (Fintype.card ι - t) =
        (Fintype.card ι - i).choose (t - i) := by
      have hsub_eq : Fintype.card ι - i - (t - i) = Fintype.card ι - t := by omega
      rw [← hsub_eq, Nat.choose_symm (by omega)]
    rw [hsymm]
  · intro i hi hit
    have hin : i ≤ Fintype.card ι := Finset.mem_range_succ_iff.mp hi
    rw [Finset.mem_range_succ_iff] at hit
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

end BinomialMomentIdentity

/-! ### 5. Upper Binomial Inversion and the MacWilliams Identity (Lemma 3.7, Theorem 3.8) -/

section MacWilliamsIdentity

/-- Binomial product identity for $j \le t \le i \le n$:
$\binom{n - t}{i - t} \binom{n - j}{t - j} = \binom{n - j}{n - i} \binom{i - j}{t - j}$. -/
private lemma choose_sub_mul_choose_sub {n i t j : ℕ} (hjt : j ≤ t) (hti : t ≤ i) (hin : i ≤ n) :
    (n - t).choose (i - t) * (n - j).choose (t - j) =
      (n - j).choose (n - i) * (i - j).choose (t - j) := by
  have h1 : (n - t).choose (i - t) = (n - t).choose (n - i) := by
    have heq : n - t - (n - i) = i - t := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  have h2 : (n - j).choose (t - j) = (n - j).choose (n - t) := by
    have heq : n - j - (n - t) = t - j := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  have h3 : (i - j).choose (t - j) = (i - j).choose (i - t) := by
    have heq : i - j - (i - t) = t - j := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  rw [h1, h2, h3, mul_comm ((n - t).choose (n - i))]
  have hmul := Nat.choose_mul (n := n - j) (k := n - t) (s := n - i) (by omega)
  have hsub1 : n - j - (n - i) = i - j := by omega
  have hsub2 : n - t - (n - i) = i - t := by omega
  rw [hsub1, hsub2] at hmul
  exact hmul

/-- Weighted binomial alternating sum over $j \le t \le i$:
$\sum_{t = j}^i (-1)^{i - t} q^t \binom{i - j}{t - j} = q^j (q - 1)^{i - j}$. -/
private lemma sum_Icc_neg_one_pow_mul_pow_mul_choose {j i : ℕ} (hji : j ≤ i) (q : ℝ) :
    ∑ t ∈ Finset.Icc j i, (-1 : ℝ) ^ (i - t) * q ^ t * ((i - j).choose (t - j) : ℝ) =
      q ^ j * (q - 1) ^ (i - j) := by
  have hbij : ∑ t ∈ Finset.Icc j i, (-1 : ℝ) ^ (i - t) * q ^ t * ((i - j).choose (t - j) : ℝ) =
      q ^ j * ∑ s ∈ Finset.range (i - j + 1),
        q ^ s * (-1 : ℝ) ^ (i - j - s) * ((i - j).choose s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun t _ ↦ t - j) (fun s _ ↦ j + s) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
    · intro s hs; simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
    · intro s _; omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have hsub : i - j - (t - j) = i - t := by omega
      have hpow : q ^ t = q ^ j * q ^ (t - j) := by rw [← pow_add, Nat.add_sub_of_le ht.1]
      rw [hsub, hpow]; ring
  rw [hbij, ← add_pow q (-1 : ℝ) (i - j), sub_eq_add_neg]

/-- **Lemma 3.7**: upper binomial inversion. If
$\alpha_t = \sum_{j=0}^t \binom{n - j}{t - j} \beta_j$ for all $0 \le t \le n$, then
$$\beta_i = \sum_{t=0}^i (-1)^{i - t} \binom{n - t}{i - t} \alpha_t$$
for all $0 \le i \le n$. -/
theorem binomial_inversion_upper {n : ℕ} {α β : ℕ → ℝ}
    (hα : ∀ t ≤ n, α t = ∑ j ∈ Finset.range (t + 1), ((n - j).choose (t - j) : ℝ) * β j)
    {i : ℕ} (hi : i ≤ n) :
    β i = ∑ t ∈ Finset.range (i + 1), (-1 : ℝ) ^ (i - t) * ((n - t).choose (i - t) : ℝ) * α t := by
  have hsub : ∀ t ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ (i - t) * ((n - t).choose (i - t) : ℝ) * α t =
        ∑ j ∈ Finset.range (i + 1),
          if j ≤ t then
            (-1 : ℝ) ^ (i - t) *
              (((n - t).choose (i - t) * (n - j).choose (t - j) : ℕ) : ℝ) * β j
          else 0 := by
    intro t ht
    have hti : t ≤ i := Finset.mem_range_succ_iff.mp ht
    rw [hα t (hti.trans hi), Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (i + 1)).filter (fun j ↦ j ≤ t) = Finset.range (t + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range_succ_iff]; omega
    rw [hfilt]; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range (i + 1),
      (∑ t ∈ Finset.range (i + 1),
          if j ≤ t then
            (-1 : ℝ) ^ (i - t) *
              (((n - t).choose (i - t) * (n - j).choose (t - j) : ℕ) : ℝ) * β j
          else 0) =
        if j = i then β i else 0 := by
    intro j hj
    have hji : j ≤ i := Finset.mem_range_succ_iff.mp hj
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (i + 1)).filter (fun t ↦ j ≤ t) = Finset.Icc j i := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range_succ_iff, Finset.mem_Icc]; omega
    rw [hfilt]
    have hrew : ∀ t ∈ Finset.Icc j i,
        (-1 : ℝ) ^ (i - t) *
            (((n - t).choose (i - t) * (n - j).choose (t - j) : ℕ) : ℝ) * β j =
          ((-1 : ℝ) ^ (i - t) * 1 ^ t * ((i - j).choose (t - j) : ℝ)) *
            (((n - j).choose (n - i) : ℝ) * β j) := by
      intro t ht
      obtain ⟨hjt, hti⟩ := Finset.mem_Icc.mp ht
      rw [choose_sub_mul_choose_sub hjt hti hi]; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul,
      sum_Icc_neg_one_pow_mul_pow_mul_choose hji 1, one_pow, one_mul, sub_self]
    rcases eq_or_lt_of_le hji with rfl | hlt
    · simp
    · simp [zero_pow (by omega : i - j ≠ 0), hlt.ne]
  rw [Finset.sum_congr rfl hj, Finset.sum_ite_eq']; simp

/-- Full-range form of **Lemma 3.7**: if
$\alpha_t = \sum_{j=0}^n \binom{n - j}{n - t} \beta_j$ for all $0 \le t \le n$, then
$$\beta_i = \sum_{t=0}^n (-1)^{i - t} \binom{n - t}{n - i} \alpha_t$$
for all $0 \le i \le n$. -/
theorem binomial_inversion_upper_full {n : ℕ} {α β : ℕ → ℝ}
    (hα : ∀ t ≤ n, α t = ∑ j ∈ Finset.range (n + 1), ((n - j).choose (n - t) : ℝ) * β j)
    {i : ℕ} (hi : i ≤ n) :
    β i = ∑ t ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ ((i : ℤ) - (t : ℤ)) * ((n - t).choose (n - i) : ℝ) * α t := by
  have hα' : ∀ t ≤ n, α t = ∑ j ∈ Finset.range (t + 1), ((n - j).choose (t - j) : ℝ) * β j := by
    intro t ht
    rw [hα t ht, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right ht 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j ≤ t := Finset.mem_range_succ_iff.mp hj
      have heq : n - j - (n - t) = t - j := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    · intro j hj hjt
      have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
      rw [Finset.mem_range_succ_iff] at hjt
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [binomial_inversion_upper hα' hi,
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hi 1))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : t ≤ i := Finset.mem_range_succ_iff.mp ht
    have heq : n - t - (n - i) = i - t := by omega
    have hz : ((i : ℤ) - (t : ℤ)) = ((i - t : ℕ) : ℤ) := (Nat.cast_sub hti).symm
    rw [hz, zpow_natCast, ← heq, Nat.choose_symm (by omega)]
  · intro t ht hti
    have htn : t ≤ n := Finset.mem_range_succ_iff.mp ht
    rw [Finset.mem_range_succ_iff] at hti
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Theorem 3.8**: MacWilliams-type duality identity for the refined weight
distribution. For any linear code $\mathcal{C} \le \mathbb{F}_q^n$, $S \subseteq [n]$, and
$0 \le i \le n$,
$$W_i^S(\mathcal{C}) = q^{k - n - |S|} (q - 1)^{|S|}
  \sum_{t = |S|}^i \sum_{j = 0}^n \sum_{D \subseteq S} \sum_{B \subseteq D}
    (-1)^{i - t + |D|} q^t (q - 1)^{-|B|} \binom{n - t}{i - t}
    \mathbf{1}_{j \le n - |S| + |B|} \binom{n - |S| + |B| - j}{t - |S|}
    W_j^D(\mathcal{C}^\perp),$$
where the indicator guard prevents natural-number subtraction underflow at $t = |S|$. -/
theorem refinedWeightDist_macWilliams (C : LinearCode F ι) (S : Finset ι) {i : ℕ}
    (hi : i ≤ Fintype.card ι) :
    (refinedWeightDist C S i : ℝ) =
      (Fintype.card F : ℝ) ^
          ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - (S.card : ℤ)) *
        ((Fintype.card F : ℝ) - 1) ^ S.card *
        ∑ t ∈ Finset.Icc S.card i, ∑ j ∈ Finset.range (Fintype.card ι + 1),
          ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
            (-1 : ℝ) ^ (i - t + D.card) *
              (Fintype.card F : ℝ) ^ t *
              ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
              ((Fintype.card ι - t).choose (i - t) : ℝ) *
              (if j ≤ Fintype.card ι - S.card + B.card then
                ((Fintype.card ι - S.card + B.card - j).choose (t - S.card) : ℝ)
              else 0) *
              (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by
  classical
  set n := Fintype.card ι
  set k := Module.finrank F C
  set q := (Fintype.card F : ℝ)
  have hq_gt_one : (1 : ℝ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := by linarith
  let β : ℕ → ℝ := fun j ↦ (refinedWeightDist C S j : ℝ)
  let α : ℕ → ℝ := fun t ↦
    ∑ j ∈ Finset.range (t + 1), ((n - j).choose (t - j) : ℝ) * β j
  have hβi := binomial_inversion_upper (n := n) (α := α) (β := β) (fun _ _ ↦ rfl) hi
  change (refinedWeightDist C S i : ℝ) = _ at hβi
  rw [hβi]
  have hsub : Finset.Icc S.card i ⊆ Finset.range (i + 1) := fun t ht ↦
    Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp ht).2
  rw [← Finset.sum_subset hsub]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hSt, hti⟩ := Finset.mem_Icc.mp ht
    have htn : t ≤ n := hti.trans hi
    dsimp only [α, β]
    rw [sum_choose_mul_refinedWeightDist_eq C hSt htn]
    have hpow_q : q ^ ((k : ℤ) - (n : ℤ) + (t : ℤ) - (S.card : ℤ)) =
        q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * q ^ t := by
      have hexp : (k : ℤ) - (n : ℤ) + (t : ℤ) - (S.card : ℤ) =
          ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) + (t : ℤ) := by omega
      rw [hexp, zpow_add₀ hq0, zpow_natCast]
    rw [hpow_q, ← mul_assoc ((-1 : ℝ) ^ (i - t) * ((n - t).choose (i - t) : ℝ)),
      mul_comm ((-1 : ℝ) ^ (i - t) * ((n - t).choose (i - t) : ℝ))
        (q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * q ^ t * (q - 1) ^ S.card)]
    have hpre : q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * q ^ t * (q - 1) ^ S.card *
        ((-1 : ℝ) ^ (i - t) * ((n - t).choose (i - t) : ℝ)) =
        (q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * (q - 1) ^ S.card) *
          ((-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ)) := by ring
    rw [hpre, mul_assoc (q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * (q - 1) ^ S.card)]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBD : B.card ≤ D.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
    have hsign : (-1 : ℝ) ^ (i - t) * (-1 : ℝ) ^ (D.card - B.card) *
        (1 - q) ^ (-(B.card : ℤ)) =
        (-1 : ℝ) ^ (i - t + D.card) * (q - 1) ^ (-(B.card : ℤ)) := by
      have h1mq : (1 - q) ^ (-(B.card : ℤ)) =
          (-1 : ℝ) ^ B.card * (q - 1) ^ (-(B.card : ℤ)) := by
        have hneg : (1 - q)⁻¹ = (-1 : ℝ) * (q - 1)⁻¹ := by
          have h : 1 - q = -(q - 1) := by ring
          rw [h, inv_neg, neg_one_mul]
        rw [zpow_neg, zpow_natCast, ← inv_pow, hneg, mul_pow, inv_pow,
          ← zpow_natCast (q - 1), ← zpow_neg]
      have hexp : i - t + (D.card - B.card) + B.card = i - t + D.card := by omega
      rw [h1mq, ← mul_assoc, ← pow_add, ← pow_add, hexp]
    calc
      (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
          ((-1 : ℝ) ^ (D.card - B.card) * (1 - q) ^ (-(B.card : ℤ)) *
            (if j ≤ n - S.card + B.card then
              ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ))
        = ((-1 : ℝ) ^ (i - t) * (-1 : ℝ) ^ (D.card - B.card) * (1 - q) ^ (-(B.card : ℤ))) *
            q ^ t * ((n - t).choose (i - t) : ℝ) *
            (if j ≤ n - S.card + B.card then
              ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by ring
      _ = (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
            ((n - t).choose (i - t) : ℝ) *
            (if j ≤ n - S.card + B.card then
              ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by rw [hsign]; ring
  · intro t ht hnot
    have hti : t ≤ i := Finset.mem_range_succ_iff.mp ht
    have hlt : t < S.card := by rw [Finset.mem_Icc] at hnot; omega
    have hα0 : α t = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hjt : j ≤ t := Finset.mem_range_succ_iff.mp hj
      dsimp only [β]
      rw [refinedWeightDist_eq_zero_of_lt_card C (hjt.trans_lt hlt), Nat.cast_zero, mul_zero]
    rw [hα0, mul_zero]

/-- Full-range form of **Theorem 3.8**: summing $t$ over
$|S| \le t \le n$ with $\binom{n - t}{n - i}$, with the natural-number underflow guard on
$\binom{n - |S| + |B| - j}{t - |S|}$. -/
theorem refinedWeightDist_macWilliams_full (C : LinearCode F ι) (S : Finset ι) {i : ℕ}
    (hi : i ≤ Fintype.card ι) :
    (refinedWeightDist C S i : ℝ) =
      (Fintype.card F : ℝ) ^
          ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - (S.card : ℤ)) *
        ((Fintype.card F : ℝ) - 1) ^ S.card *
        ∑ t ∈ Finset.Icc S.card (Fintype.card ι),
          ∑ j ∈ Finset.range (Fintype.card ι + 1),
            ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
              (-1 : ℝ) ^ ((i : ℤ) - (t : ℤ) + (D.card : ℤ)) *
                (Fintype.card F : ℝ) ^ t *
                ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
                ((Fintype.card ι - t).choose (Fintype.card ι - i) : ℝ) *
                (if j ≤ Fintype.card ι - S.card + B.card then
                  ((Fintype.card ι - S.card + B.card - j).choose (t - S.card) : ℝ)
                else 0) *
                (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by
  rw [refinedWeightDist_macWilliams C S hi]
  congr 1
  have hsub : Finset.Icc S.card i ⊆ Finset.Icc S.card (Fintype.card ι) :=
    Finset.Icc_subset_Icc_right hi
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : t ≤ i := (Finset.mem_Icc.mp ht).2
    have hsymm : (Fintype.card ι - t).choose (Fintype.card ι - i) =
        (Fintype.card ι - t).choose (i - t) := by
      have heq : Fintype.card ι - t - (i - t) = Fintype.card ι - i := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun D _ ↦
      Finset.sum_congr rfl fun B _ ↦ ?_
    have hz : ((i : ℤ) - (t : ℤ) + (D.card : ℤ)) = ((i - t + D.card : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast, hsymm]
  · intro t ht hnot
    have htn : t ≤ Fintype.card ι := (Finset.mem_Icc.mp ht).2
    have hlt : i < t := by rw [Finset.mem_Icc] at ht hnot; omega
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun D _ ↦
      Finset.sum_eq_zero fun B _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card ι - t < Fintype.card ι - i),
      Nat.cast_zero, mul_zero, zero_mul, zero_mul]

end MacWilliamsIdentity

/-! ### 6. Reduction to the Classical MacWilliams Identity (Remark 3.9) -/

section ClassicalMacWilliamsReduction

/-- Binomial-to-Krawtchouk identity (**Remark 3.9**, lines 619–622): for all
$q, n, i, j \in \mathbb{N}$ with $j \le n$,
$$\sum_{t = 0}^i (-1)^{i - t} q^t \binom{n - t}{i - t} \binom{n - j}{t} = K_i^{(q, n)}(j).$$ -/
theorem sum_Icc_choose_eq_krawtchouk (q n i j : ℕ) (hj : j ≤ n) :
    ∑ t ∈ Finset.Icc 0 i,
      (-1 : ℝ) ^ (i - t) * (q : ℝ) ^ t * ((n - t).choose (i - t) : ℝ) *
        ((n - j).choose t : ℝ) = (krawtchouk q n i j : ℝ) := by
  have hint : ∑ t ∈ Finset.Icc 0 i,
      (-1 : ℤ) ^ (i - t) * (q : ℤ) ^ t * ((n - t).choose (i - t) : ℤ) *
        ((n - j).choose t : ℤ) = krawtchouk q n i j := by
    rw [← coeff_krawtchouk_generating]
    have hsplit : (1 + (q - 1 : Polynomial ℤ) * Polynomial.X) =
        ((q : Polynomial ℤ) * Polynomial.X) + (1 - Polynomial.X) := by ring
    rw [hsplit, add_pow, Finset.sum_mul]
    have hterm : ∀ t ∈ Finset.range (n - j + 1),
        ((q : Polynomial ℤ) * Polynomial.X) ^ t * (1 - Polynomial.X) ^ (n - j - t) *
          (((n - j).choose t : ℕ) : Polynomial ℤ) * (1 - Polynomial.X) ^ j =
          Polynomial.C ((q : ℤ) ^ t * ((n - j).choose t : ℤ)) *
            (Polynomial.X ^ t * (1 - Polynomial.X) ^ (n - t)) := by
      intro t ht
      have htnj : t ≤ n - j := Finset.mem_range_succ_iff.mp ht
      have hexp : n - j - t + j = n - t := by omega
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
      calc
        (Polynomial.C (q : ℤ) * Polynomial.X) ^ t * (1 - Polynomial.X) ^ (n - j - t) *
            Polynomial.C ((n - j).choose t : ℤ) * (1 - Polynomial.X) ^ j
          = (Polynomial.C (q : ℤ) ^ t * Polynomial.C ((n - j).choose t : ℤ)) *
              (Polynomial.X ^ t * ((1 - Polynomial.X) ^ (n - j - t) * (1 - Polynomial.X) ^ j)) := by
              ring
        _ = Polynomial.C ((q : ℤ) ^ t * ((n - j).choose t : ℤ)) *
              (Polynomial.X ^ t * (1 - Polynomial.X) ^ (n - t)) := by
            rw [← map_pow, ← map_mul, ← pow_add, hexp]
    rw [Finset.sum_congr rfl hterm, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ t ∈ Finset.range (n - j + 1),
        (Polynomial.C ((q : ℤ) ^ t * ((n - j).choose t : ℤ)) *
            (Polynomial.X ^ t * (1 - Polynomial.X) ^ (n - t))).coeff i =
          if t ≤ i then
            (-1 : ℤ) ^ (i - t) * (q : ℤ) ^ t * ((n - t).choose (i - t) : ℤ) *
              ((n - j).choose t : ℤ)
          else 0 := by
      intro t _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hti
      · have hneg : (1 - Polynomial.X : Polynomial ℤ) =
            Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
        rw [hneg, coeff_C_add_C_mul_X_pow, one_pow, mul_one]
        ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]
    have hfilt : (Finset.range (n - j + 1)).filter (· ≤ i) =
        (Finset.Icc 0 i).filter (· ≤ n - j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range_succ_iff, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with htnj
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - j < t), Nat.cast_zero, mul_zero]
  exact_mod_cast hint

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- Specializing the right-hand side of **Theorem 3.8** at $S = \emptyset$
yields the classical Krawtchouk transform of the dual weight distribution (**Remark 3.9**,
lines 619–622). -/
theorem refinedWeightDist_macWilliams_empty_rhs (C : LinearCode F ι) (i : ℕ) :
    (Fintype.card F : ℝ) ^
        ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - ((∅ : Finset ι).card : ℤ)) *
      ((Fintype.card F : ℝ) - 1) ^ (∅ : Finset ι).card *
      ∑ t ∈ Finset.Icc (∅ : Finset ι).card i, ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ∑ D ∈ (∅ : Finset ι).powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (i - t + D.card) *
            (Fintype.card F : ℝ) ^ t *
            ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
            ((Fintype.card ι - t).choose (i - t) : ℝ) *
            (if j ≤ Fintype.card ι - (∅ : Finset ι).card + B.card then
              ((Fintype.card ι - (∅ : Finset ι).card + B.card - j).choose
                (t - (∅ : Finset ι).card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) =
      (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          (krawtchouk (Fintype.card F) (Fintype.card ι) i j : ℝ) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℝ) := by
  simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero, pow_zero, mul_one,
    Finset.powerset_empty, Finset.sum_singleton, add_zero, neg_zero, zpow_zero, tsub_zero,
    refinedWeightDist_empty_eq_weightDistribution]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ Fintype.card ι := Finset.mem_range_succ_iff.mp hj
  have hterm : ∀ t ∈ Finset.Icc 0 i,
      (-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
          ((Fintype.card ι - t).choose (i - t) : ℝ) *
          (if j ≤ Fintype.card ι then ((Fintype.card ι - j).choose t : ℝ) else 0) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℝ) =
        ((-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
          ((Fintype.card ι - t).choose (i - t) : ℝ) * ((Fintype.card ι - j).choose t : ℝ)) *
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℝ) := by
    intro t _; simp [hjn]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    sum_Icc_choose_eq_krawtchouk (Fintype.card F) (Fintype.card ι) i j hjn]

/-- **Remark 3.9 (lines 619–622)**: specializing **Theorem 3.8** at
$S = \emptyset$ recovers the classical Krawtchouk MacWilliams identity for the weight
distribution $W_i(\mathcal{C})$ in terms of $W_j(\mathcal{C}^\perp)$. -/
theorem refinedWeightDist_macWilliams_empty_eq_classical_krawtchouk (C : LinearCode F ι) {i : ℕ}
    (hi : i ≤ Fintype.card ι) :
    ((C : Set (ι → F)).weightDistribution i : ℝ) =
      (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          (krawtchouk (Fintype.card F) (Fintype.card ι) i j : ℝ) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℝ) := by
  rw [← refinedWeightDist_empty_eq_weightDistribution, refinedWeightDist_macWilliams C ∅ hi,
    refinedWeightDist_macWilliams_empty_rhs C i]

/-- Equivalence of the $S = \emptyset$ Krawtchouk identity in
`refinedWeightDist_macWilliams_empty_eq_classical_krawtchouk` with TauCeti's classical
MacWilliams identity `TauCeti.weightDistribution_euclideanDual_eq_sum_div` applied to
$\mathcal{C}^\perp$. -/
theorem refinedWeightDist_macWilliams_empty_eq_sum_div (C : LinearCode F ι) {i : ℕ}
    (hi : i ≤ Fintype.card ι) :
    (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          (krawtchouk (Fintype.card F) (Fintype.card ι) i j : ℝ) *
            ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℝ) =
      (((∑ j ∈ Finset.range (Fintype.card ι + 1),
          ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution j : ℚ) *
            (krawtchouk (Nat.card F) (Fintype.card ι) i j : ℚ)) /
          Nat.card (Submodule.euclideanDual C) : ℚ) : ℝ) := by
  have h1 := refinedWeightDist_macWilliams_empty_eq_classical_krawtchouk C hi
  have h2 := congrArg ((↑) : ℚ → ℝ)
    (TauCeti.weightDistribution_euclideanDual_eq_sum_div i (Submodule.euclideanDual C))
  rw [Submodule.euclideanDual_euclideanDual, Rat.cast_natCast] at h2
  exact h1.symm.trans h2

end ClassicalMacWilliamsReduction

/-! ### 7. Equicardinal Dual Determination when $|S| \le d^\perp$ (Corollary 3.10) -/

section EquicardinalDualDetermination

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

/-- **Corollary 3.10**: if $\mathcal{C} \ne \mathbb{F}_q^n$ and
$|S| \le d^\perp = d(\mathcal{C}^\perp)$, then for every $0 \le i \le n$, $W_i^S(\mathcal{C})$ is
determined by $W_j^T(\mathcal{C}^\perp)$ over $d^\perp \le j \le n$ and $T \in \binom{[n]}{|S|}$:
$$W_i^S(\mathcal{C}) = \binom{n - |S|}{n - i} q^{k - n} (q - 1)^i +
  q^{k - n - |S|} (q - 1)^{|S|} \sum_{t = |S|}^i \sum_{j = d^\perp}^n
  \sum_{\substack{T \subseteq [n] \\ |T| = |S|}} \sum_{D \subseteq S \cap T} \sum_{B \subseteq D}
    (-1)^{i - t + |D|} q^t (q - 1)^{-|B|} \binom{n - t}{i - t}
    \mathbf{1}_{j \le n - |S| + |B|} \binom{n - |S| + |B| - j}{t - |S|}
    \binom{j - |D|}{|S| - |D|}^{-1} W_j^T(\mathcal{C}^\perp),$$
where the indicator guard prevents natural-number subtraction underflow at $t = |S|$. -/
theorem refinedWeightDist_of_card_le_dual_minDist (C : LinearCode F ι) {S : Finset ι} {i : ℕ}
    (hi : i ≤ Fintype.card ι) (hC : C ≠ ⊤)
    (hSd : S.card ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist) :
    (refinedWeightDist C S i : ℝ) =
      ((Fintype.card ι - S.card).choose (Fintype.card ι - i) : ℝ) *
          (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ) ^
            ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - (S.card : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ S.card *
          ∑ t ∈ Finset.Icc S.card i,
            ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
                (Fintype.card ι),
              ∑ T ∈ Finset.univ.powersetCard S.card,
                ∑ D ∈ (S ∩ T).powerset, ∑ B ∈ D.powerset,
                  (-1 : ℝ) ^ (i - t + D.card) *
                    (Fintype.card F : ℝ) ^ t *
                    ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
                    ((Fintype.card ι - t).choose (i - t) : ℝ) *
                    (if j ≤ Fintype.card ι - S.card + B.card then
                      ((Fintype.card ι - S.card + B.card - j).choose (t - S.card) : ℝ)
                    else 0) *
                    (((j - D.card).choose (S.card - D.card) : ℝ)⁻¹) *
                    (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ) := by
  set n := Fintype.card ι
  set k := Module.finrank F C
  set q := (Fintype.card F : ℝ)
  set d_perp := (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
  have hq_gt_one : (1 : ℝ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := by linarith
  have hdual_ne_bot : Submodule.euclideanDual C ≠ ⊥ := fun hbot ↦
    hC (by rw [← Submodule.euclideanDual_euclideanDual C, hbot, Submodule.euclideanDual_bot_eq_top])
  have hd_pos : 1 ≤ d_perp := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne_bot
    exact Set.hammingMinDist_pos_iff.mpr ⟨0, (Submodule.euclideanDual C).zero_mem, v, hv, hv0.symm⟩
  rw [refinedWeightDist_macWilliams C S hi]
  have hsplit_j : ∀ t ∈ Finset.Icc S.card i,
      (∑ j ∈ Finset.range (n + 1), ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
            ((n - t).choose (i - t) : ℝ) *
            (if j ≤ n - S.card + B.card then
              ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ)) =
        ((-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
          ((n - S.card).choose (t - S.card) : ℝ)) +
        ∑ j ∈ Finset.Icc d_perp n,
          ∑ T ∈ Finset.univ.powersetCard S.card,
            ∑ D ∈ (S ∩ T).powerset, ∑ B ∈ D.powerset,
              (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
                ((n - t).choose (i - t) : ℝ) *
                (if j ≤ n - S.card + B.card then
                  ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
                else 0) *
                (((j - D.card).choose (S.card - D.card) : ℝ)⁻¹) *
                (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ) := by
    intro t _
    rw [Finset.sum_range_succ']
    have hj0 : (∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
        (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
          ((n - t).choose (i - t) : ℝ) *
          (if 0 ≤ n - S.card + B.card then
            ((n - S.card + B.card - 0).choose (t - S.card) : ℝ)
          else 0) *
          (refinedWeightDist (Submodule.euclideanDual C) D 0 : ℝ)) =
        (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
          ((n - S.card).choose (t - S.card) : ℝ) := by
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr (Finset.empty_mem_powerset S))]
      · simp
      · intro D _ hD0
        rw [refinedWeightDist_zero_of_nonempty _
          (Finset.nonempty_iff_ne_empty.mpr (Finset.notMem_singleton.mp hD0))]; simp
    rw [hj0, add_comm]
    congr 1
    have hIcc : (Finset.range n).image (· + 1) = Finset.Icc 1 n := by
      ext j; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨m, hm, hEq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hj1, hjn⟩ ↦ ⟨j - 1, by omega, by omega⟩⟩
    have hrange : (∑ k ∈ Finset.range n, ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
        (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
          ((n - t).choose (i - t) : ℝ) *
          (if k + 1 ≤ n - S.card + B.card then
            ((n - S.card + B.card - (k + 1)).choose (t - S.card) : ℝ)
          else 0) *
          (refinedWeightDist (Submodule.euclideanDual C) D (k + 1) : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n, ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
            ((n - t).choose (i - t) : ℝ) *
            (if j ≤ n - S.card + B.card then
              ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
            else 0) *
            (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ) := by
      rw [← hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
    rw [hrange, ← Finset.sum_subset (Finset.Icc_subset_Icc_left hd_pos)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : d_perp ≤ j := (Finset.mem_Icc.mp hj).1
      have hD_lem : ∀ D ∈ S.powerset,
          (∑ B ∈ D.powerset,
              (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
                ((n - t).choose (i - t) : ℝ) *
                (if j ≤ n - S.card + B.card then
                  ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
                else 0) *
                (refinedWeightDist (Submodule.euclideanDual C) D j : ℝ)) =
            ∑ T ∈ Finset.univ.powersetCard S.card,
              if D ⊆ T then
                ∑ B ∈ D.powerset,
                  (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
                    ((n - t).choose (i - t) : ℝ) *
                    (if j ≤ n - S.card + B.card then
                      ((n - S.card + B.card - j).choose (t - S.card) : ℝ)
                    else 0) *
                    (((j - D.card).choose (S.card - D.card) : ℝ)⁻¹) *
                    (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ)
              else 0 := by
        intro D hD
        have hDS : D.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hD)
        rw [refinedWeightDist_eq_inv_choose_mul_sum (Submodule.euclideanDual C) D hDS
          (hSd.trans hjd), ← Finset.sum_filter, Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
      rw [Finset.sum_congr rfl hD_lem, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_filter]
      have hpowT : S.powerset.filter (fun D ↦ D ⊆ T) = (S ∩ T).powerset := by
        ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      rw [hpowT]
    · intro j hj hnot
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have hjlt : j < d_perp := by rw [Finset.mem_Icc] at hnot; omega
      refine Finset.sum_eq_zero fun D _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
      rw [refinedWeightDist_eq_zero_of_lt_hammingMinDist _ D hj1 hjlt, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, mul_add]
  congr 1
  by_cases hSi : S.card ≤ i
  · have hrew0 : ∀ t ∈ Finset.Icc S.card i,
        (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
            ((n - S.card).choose (t - S.card) : ℝ) =
          ((-1 : ℝ) ^ (i - t) * q ^ t * ((i - S.card).choose (t - S.card) : ℝ)) *
            ((n - S.card).choose (n - i) : ℝ) := by
      intro t ht
      obtain ⟨hSt, hti⟩ := Finset.mem_Icc.mp ht
      have hmul : (((n - t).choose (i - t) * (n - S.card).choose (t - S.card) : ℕ) : ℝ) =
          (((n - S.card).choose (n - i) * (i - S.card).choose (t - S.card) : ℕ) : ℝ) := by
        exact_mod_cast choose_sub_mul_choose_sub hSt hti hi
      push_cast at hmul
      calc
        (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
            ((n - S.card).choose (t - S.card) : ℝ)
          = (-1 : ℝ) ^ (i - t) * q ^ t *
              (((n - t).choose (i - t) : ℝ) * ((n - S.card).choose (t - S.card) : ℝ)) := by ring
        _ = ((-1 : ℝ) ^ (i - t) * q ^ t * ((i - S.card).choose (t - S.card) : ℝ)) *
              ((n - S.card).choose (n - i) : ℝ) := by rw [hmul]; ring
    rw [Finset.sum_congr rfl hrew0, ← Finset.sum_mul,
      sum_Icc_neg_one_pow_mul_pow_mul_choose hSi q]
    have hpow_q : q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * q ^ S.card =
        q ^ ((k : ℤ) - (n : ℤ)) := by
      rw [← zpow_natCast q S.card, ← zpow_add₀ hq0, sub_add_cancel]
    have hpow_qm1 : (q - 1) ^ S.card * (q - 1) ^ (i - S.card) = (q - 1) ^ i := by
      rw [← pow_add, Nat.add_sub_of_le hSi]
    calc
      q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * (q - 1) ^ S.card *
          (q ^ S.card * (q - 1) ^ (i - S.card) * ((n - S.card).choose (n - i) : ℝ))
        = ((n - S.card).choose (n - i) : ℝ) *
            (q ^ ((k : ℤ) - (n : ℤ) - (S.card : ℤ)) * q ^ S.card) *
            ((q - 1) ^ S.card * (q - 1) ^ (i - S.card)) := by ring
      _ = ((n - S.card).choose (n - i) : ℝ) * q ^ ((k : ℤ) - (n : ℤ)) * (q - 1) ^ i := by
          rw [hpow_q, hpow_qm1]
  · have hlt : i < S.card := Nat.lt_of_not_ge hSi
    have hSn : S.card ≤ n := Finset.card_le_univ S
    rw [Finset.Icc_eq_empty hSi, Finset.sum_empty, mul_zero,
      Nat.choose_eq_zero_of_lt (by omega : n - S.card < n - i), Nat.cast_zero, zero_mul, zero_mul]

/-- Form of **Corollary 3.10** for $|S| \le i \le n$ with
$\binom{n - |S|}{i - |S|}$ and the natural-number underflow guard on
$\binom{n - |S| + |B| - j}{t - |S|}$. -/
theorem refinedWeightDist_of_card_le_dual_minDist_of_card_le (C : LinearCode F ι) {S : Finset ι}
    {i : ℕ} (hSi : S.card ≤ i) (hi : i ≤ Fintype.card ι) (hC : C ≠ ⊤)
    (hSd : S.card ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist) :
    (refinedWeightDist C S i : ℝ) =
      ((Fintype.card ι - S.card).choose (i - S.card) : ℝ) *
          (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ) ^
            ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - (S.card : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ S.card *
          ∑ t ∈ Finset.Icc S.card i,
            ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
                (Fintype.card ι),
              ∑ T ∈ Finset.univ.powersetCard S.card,
                ∑ D ∈ (S ∩ T).powerset, ∑ B ∈ D.powerset,
                  (-1 : ℝ) ^ (i - t + D.card) *
                    (Fintype.card F : ℝ) ^ t *
                    ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
                    ((Fintype.card ι - t).choose (i - t) : ℝ) *
                    (if j ≤ Fintype.card ι - S.card + B.card then
                      ((Fintype.card ι - S.card + B.card - j).choose (t - S.card) : ℝ)
                    else 0) *
                    (((j - D.card).choose (S.card - D.card) : ℝ)⁻¹) *
                    (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ) := by
  rw [refinedWeightDist_of_card_le_dual_minDist C hi hC hSd]
  have hsymm : (Fintype.card ι - S.card).choose (Fintype.card ι - i) =
      (Fintype.card ι - S.card).choose (i - S.card) := by
    have heq : Fintype.card ι - S.card - (i - S.card) = Fintype.card ι - i := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  rw [hsymm]

/-- Form of **Corollary 3.10** when `S` is nonempty (`1 ≤ S.card`): the non-top condition
`C ≠ ⊤` follows automatically from `1 ≤ S.card ≤ d(C^⊥)`. -/
theorem refinedWeightDist_of_card_le_dual_minDist_of_nonempty (C : LinearCode F ι) {S : Finset ι}
    {i : ℕ} (hi : i ≤ Fintype.card ι) (hS : 1 ≤ S.card)
    (hSd : S.card ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist) :
    (refinedWeightDist C S i : ℝ) =
      ((Fintype.card ι - S.card).choose (Fintype.card ι - i) : ℝ) *
          (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ) ^
            ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - (S.card : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ S.card *
          ∑ t ∈ Finset.Icc S.card i,
            ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
                (Fintype.card ι),
              ∑ T ∈ Finset.univ.powersetCard S.card,
                ∑ D ∈ (S ∩ T).powerset, ∑ B ∈ D.powerset,
                  (-1 : ℝ) ^ (i - t + D.card) *
                    (Fintype.card F : ℝ) ^ t *
                    ((Fintype.card F : ℝ) - 1) ^ (-(B.card : ℤ)) *
                    ((Fintype.card ι - t).choose (i - t) : ℝ) *
                    (if j ≤ Fintype.card ι - S.card + B.card then
                      ((Fintype.card ι - S.card + B.card - j).choose (t - S.card) : ℝ)
                    else 0) *
                    (((j - D.card).choose (S.card - D.card) : ℝ)⁻¹) *
                    (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ) := by
  have hC : C ≠ ⊤ := by
    intro htop
    have hd0 : (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist = 0 := by
      rw [htop, Submodule.euclideanDual_top_eq_bot]
      simp
    omega
  exact refinedWeightDist_of_card_le_dual_minDist C hi hC hSd

/-- Witness showing why `C ≠ ⊤` (standing non-trivial code convention, Section 2, line 274) is
necessary in **Corollary 3.10**: for `C = (⊤ : LinearCode (ZMod 2) (Fin 2))`, `S = ∅`, and
`i = 0`, we have `S.card ≤ d(C^⊥) = 0`, yet the left-hand side `W_0^∅(⊤) = 1` differs from the
right-hand side `1 + 1 = 2` (because `j = 0` is included in `Finset.Icc d(C^⊥) n`). -/
theorem top_counterexample_refinedWeightDist_of_card_le_dual_minDist :
    let C : LinearCode (ZMod 2) (Fin 2) := ⊤
    (∅ : Finset (Fin 2)).card ≤ (Submodule.euclideanDual C : Set (Fin 2 → ZMod 2)).hammingMinDist ∧
      (refinedWeightDist C ∅ 0 : ℝ) ≠
        ((Fintype.card (Fin 2) - (∅ : Finset (Fin 2)).card).choose (Fintype.card (Fin 2) - 0) :
            ℝ) *
          (Fintype.card (ZMod 2) : ℝ) ^ ((Module.finrank (ZMod 2) C : ℤ) -
            (Fintype.card (Fin 2) : ℤ)) *
          ((Fintype.card (ZMod 2) : ℝ) - 1) ^ 0 +
        (Fintype.card (ZMod 2) : ℝ) ^
            ((Module.finrank (ZMod 2) C : ℤ) - (Fintype.card (Fin 2) : ℤ) -
              ((∅ : Finset (Fin 2)).card : ℤ)) *
          ((Fintype.card (ZMod 2) : ℝ) - 1) ^ (∅ : Finset (Fin 2)).card *
          ∑ t ∈ Finset.Icc (∅ : Finset (Fin 2)).card 0,
            ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (Fin 2 → ZMod 2)).hammingMinDist
                (Fintype.card (Fin 2)),
              ∑ T ∈ Finset.univ.powersetCard (∅ : Finset (Fin 2)).card,
                ∑ D ∈ ((∅ : Finset (Fin 2)) ∩ T).powerset, ∑ B ∈ D.powerset,
                  (-1 : ℝ) ^ (0 - t + D.card) *
                    (Fintype.card (ZMod 2) : ℝ) ^ t *
                    ((Fintype.card (ZMod 2) : ℝ) - 1) ^ (-(B.card : ℤ)) *
                    ((Fintype.card (Fin 2) - t).choose (0 - t) : ℝ) *
                    (if j ≤ Fintype.card (Fin 2) - (∅ : Finset (Fin 2)).card + B.card then
                      ((Fintype.card (Fin 2) - (∅ : Finset (Fin 2)).card + B.card - j).choose
                        (t - (∅ : Finset (Fin 2)).card) : ℝ)
                    else 0) *
                    (((j - D.card).choose ((∅ : Finset (Fin 2)).card - D.card) : ℝ)⁻¹) *
                    (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ) := by
  intro C
  have hdual : Submodule.euclideanDual C = (⊥ : LinearCode (ZMod 2) (Fin 2)) :=
    Submodule.euclideanDual_top_eq_bot
  have hd : (Submodule.euclideanDual C : Set (Fin 2 → ZMod 2)).hammingMinDist = 0 := by
    rw [hdual]
    simp
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    change Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 2)) = 2
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨by simp [hd], ?_⟩
  rw [hd, hdim, Fintype.card_fin, ZMod.card, refinedWeightDist_zero_empty]
  have hw_bot : ∀ {i : ℕ}, 1 ≤ i →
      refinedWeightDist (Submodule.euclideanDual C) ∅ i = 0 := by
    intro i hi
    rw [hdual, refinedWeightDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx0, hwt, _⟩ := mem_refinedWeightFinset.mp hx
    rw [(Submodule.mem_bot (ZMod 2)).mp hx0, hammingNorm_zero] at hwt
    omega
  have hIcc2 : Finset.Icc 0 2 = {0, 1, 2} := by decide
  simp only [Finset.card_empty, tsub_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
    Nat.cast_ofNat, sub_self, zpow_zero, pow_zero, mul_one, one_mul, Finset.Icc_self,
    Finset.sum_singleton, Finset.powersetCard_zero, Finset.empty_inter, Finset.powerset_empty,
    add_zero, CharP.cast_eq_zero, neg_zero, inv_one, hIcc2,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [refinedWeightDist_zero_empty, hw_bot (by decide : 1 ≤ 1), hw_bot (by decide : 1 ≤ 2)]
  norm_num

end EquicardinalDualDetermination

end Papers.arxiv_2309_03676
