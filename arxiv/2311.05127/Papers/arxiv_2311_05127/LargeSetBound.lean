module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Paige Bright, Ben Lund, and Thang Pham, "On a radial projection conjecture and pinned directions
   in finite spaces", arXiv:2311.05127 (v2), https://arxiv.org/abs/2311.05127. Original paper
   copyright (c) 2023-2025 Paige Bright, Ben Lund, and Thang Pham, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.RadialProjection.Basic

import PaperLib.Combinatorics.Additive.RadialProjection.ExceptionalSet
import PaperLib.Combinatorics.Additive.RadialProjection.SubspaceSampling
import Papers.arxiv_2311_05127.FiniteGeometry

/-!
# Grassmannian Subspace Sampling, Large-Set Bounds, and Pinned Directions in $\mathbb{F}_q^d$

This module formalizes the Grassmannian subspace-sampling lemma, the codimension-$1$ and
general-$k$ large-set discrete radial projection bounds, and the pinned-directions application on
coordinate spaces `Fin d → F` from Paige Bright, Ben Lund, and Thang Pham,
*On a radial projection conjecture and pinned directions in finite spaces* (`arXiv:2311.05127v2`,
Sections 1 and 3), proved unconditionally under standard Lean axioms:

- **Theorem 3.3 (Codimension-$1$ large-set radial projection bound on `Fin d → F`)**: for
  $E \subseteq F^d$ and any positive integer $M$ with $|E| \ge 6 q^{d-1}$ and
  $M \le 4^{-1} q^{d-1}$ ($q = |F|$), $|\{y \in F^d : |\pi^y(E)| \le M\}| < 12 q^{d-1} M |E|^{-1}$
  (`ncard_radialProj_le_lt_twelve_fin`).
- **Lemma 3.1 (Grassmannian pair-collision expectation, Markov concentration, and simultaneous
  subspace sampling on `Fin n → F`)**: for $k < n$ and $X \subseteq F^n$, summing the fiberwise
  unordered collision count $\sum_{y \in F^n / \Gamma} \binom{|X \cap \pi_\Gamma^{-1}(y)|}{2}$ over
  all $(n - k - 1)$-dimensional subspaces $\Gamma \le F^n$ evaluates to
  $\binom{n}{n-k-1}_q \frac{q^{n-k-1} - 1}{q^n - 1} \binom{|X|}{2}$
  (`finsum_choose_two_inter_preimage_mkQ_finrank_eq_fin`), Markov's inequality yields at least
  $\frac{3}{4} \binom{n}{n-k-1}_q$ subspaces satisfying the factor-$4$ collision bound for one set
  (`ncard_projectionCondition_ge_three_fourths_fin`) and strictly more than
  $\frac{1}{2} \binom{n}{n-k-1}_q$ subspaces simultaneously for two sets $A, B \subseteq F^n$
  (`ncard_simultaneous_projectionCondition_ge_half_fin`), and Cauchy–Schwarz produces an
  $(n - k - 1)$-dimensional subspace $\Gamma$ (and an explicit surjective linear map onto
  `Fin (k + 1) → F`) preserving both cardinalities within a factor $5^{-1}$ whenever
  $|A|, |B| < q^{k+1}$ or $|A|, |B| \le q^{k+1}$ (`exists_subspace_ncard_mkQ_image_ge_fin`,
  `exists_subspace_ncard_mkQ_image_ge_of_le_fin`, `exists_linearMap_fin_ncard_image_ge`).
- **Lemma 3.2 and Theorem 1.2 (Weak radial projection bound and general-$k$ large-set theorem)**:
  collinear-pair double counting yields $|\{y \in F^n : |\pi^y(E)| < C^{-1} |E|\}| <
  (C - 1)^{-1} q |E|$ for $1 < C < |E|$ (`ncard_radialProj_lt_inv_mul_lt_fin`), which combines with
  simultaneous subspace sampling, quotient radial-projection monotonicity, linear-equivalence
  transfer to `Fin (k + 1) → F`, and Theorem 3.3 to establish
  $|\{y \in F^n : |\pi^y(E)| \le M\}| < 300 q^k M |E|^{-1}$ for $k < n$,
  $30 q^k \le |E| \le q^{k+1}$, and both real $0 < M \le 4^{-1} q^k$ and integer
  $|E| q^{-1} \le M \le 4^{-1} q^k$ (`ncard_radialProj_le_lt_three_hundred_fin`,
  `ncard_radialProj_le_nat_lt_three_hundred_fin`,
  `ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin`).
- **Theorem 1.3 (Application to pinned directions)**: for $k \in \{1, \dots, d - 1\}$ and any
  $E \subseteq F^d$ with $|E| > 30 q^k$, there exists a point $y \in E$ determining at least
  $q^k / 4$ directions, i.e., $|\pi^y(E)| \ge q^k / 4$ (`exists_mem_ncard_radialProj_ge_div_four`,
  `exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc`), proved via Theorem 1.2 when
  $|E| \le q^{k+1}$ and via the trivial degree bound $|\pi^y(E)| \ge |E| q^{-1}$ when
  $|E| > q^{k+1}$.

## Main declarations

- `Papers.arxiv_2311_05127.ncard_radialProj_le_lt_twelve_fin`
- `Papers.arxiv_2311_05127.finsum_choose_two_inter_preimage_mkQ_finrank_eq_fin`,
  `Papers.arxiv_2311_05127.ncard_projectionCondition_ge_three_fourths_fin`,
  `Papers.arxiv_2311_05127.ncard_simultaneous_projectionCondition_ge_half_fin`
- `Papers.arxiv_2311_05127.exists_subspace_ncard_mkQ_image_ge_of_le_fin`,
  `Papers.arxiv_2311_05127.exists_subspace_ncard_mkQ_image_ge_fin`,
  `Papers.arxiv_2311_05127.exists_linearMap_fin_ncard_image_ge`
- `Papers.arxiv_2311_05127.ncard_radialProj_lt_inv_mul_lt_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_le_lt_three_hundred_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_nat_lt_three_hundred_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin`
- `Papers.arxiv_2311_05127.exists_mem_ncard_radialProj_ge_div_four`,
  `Papers.arxiv_2311_05127.exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc`
- `Papers.arxiv_2311_05127.exists_zmod127_fullDimLargeESC_witness`,
  `Papers.arxiv_2311_05127.exists_zmod31_k_zero_fullDimLargeESC_witness`,
  `Papers.arxiv_2311_05127.exists_zmod127_pinned_directions_witness`

## Source correspondence

- `Arxiv_2025__1_.tex` (`arXiv:2311.05127v2`):
  - Theorem 3.3 (Section 3, cited from Lund, Pham, and Thu, *Proc. Amer. Math. Soc.* 153(5)
    (2025), 2169–2183, Theorem 1.1): `ncard_radialProj_le_lt_twelve_fin`.
  - Lemma 3.1 (Section 3, subspace-sampling lemma and Markov pair-collision condition):
    `finsum_choose_two_inter_preimage_mkQ_finrank_eq_fin`,
    `ncard_projectionCondition_ge_three_fourths_fin`,
    `ncard_simultaneous_projectionCondition_ge_half_fin`,
    `exists_subspace_ncard_mkQ_image_ge_fin`,
    `exists_subspace_ncard_mkQ_image_ge_of_le_fin`,
    `exists_linearMap_fin_ncard_image_ge`.
  - Lemma 3.2 (Section 3, cited from Lund, Pham, and Thu, Theorem 1.5):
    `ncard_radialProj_lt_inv_mul_lt_fin`.
  - Theorem 1.2 (Section 1 and Section 3 proof): `ncard_radialProj_le_lt_three_hundred_fin`,
    `ncard_radialProj_le_nat_lt_three_hundred_fin`,
    `ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin`,
    `exists_zmod127_fullDimLargeESC_witness`,
    `exists_zmod31_k_zero_fullDimLargeESC_witness`.
  - Theorem 1.3 (Section 1.1, application to pinned directions):
    `exists_mem_ncard_radialProj_ge_div_four`,
    `exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc`,
    `exists_zmod127_pinned_directions_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2311_05127

open PaperLib PaperLib.AffineSubspace PaperLib.Submodule

section LargeSetCodimOneFin

/-- **Theorem 3.3** (Lund–Pham–Thu, Theorem 1.1): over a finite field $F$ of cardinality $q = |F|$,
for any subset $E \subseteq F^d$ and positive integer $M$ satisfying $|E| \ge 6 q^{d-1}$ and
$M \le 4^{-1} q^{d-1}$, the radial projection exceptional set
$\{y \in F^d \mid |\pi^y(E)| \le M\}$ has cardinality strictly less than
$12 q^{d-1} M |E|^{-1}$. -/
theorem ncard_radialProj_le_lt_twelve_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (E : Set (Fin d → F)) {M : ℕ} (hM_pos : 0 < M)
    (hE : 6 * Fintype.card F ^ (d - 1) ≤ E.ncard)
    (hM : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ (d - 1)) :
    ({y : Fin d → F | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
      12 * (Fintype.card F : ℝ) ^ (d - 1) * (M : ℝ) * (E.ncard : ℝ)⁻¹ := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  simpa only [hfin] using
    ncard_radialProj_le_lt_twelve (F := F) (V := Fin d → F) E hM_pos
      (hfin.symm ▸ hE) (hfin.symm ▸ hM)

end LargeSetCodimOneFin

section RandomQuotientProjectionFin

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma two_mul_finsum_choose_two_inter_preimage_mkQ {F : Type*} [Field F] [Finite F]
    {n : ℕ} (Γ : Submodule F (Fin n → F)) (X : Set (Fin n → F)) :
    2 * (∑ᶠ y : (Fin n → F) ⧸ Γ, (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2) =
      mkQPairCount Γ X := by
  classical
  have : Finite (Fin n → F) := Pi.finite
  cases nonempty_fintype (Fin n → F)
  cases nonempty_fintype ((Fin n → F) ⧸ Γ)
  let S : Finset (Fin n → F) := X.toFinset
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  have hterm :
      ∀ y : (Fin n → F) ⧸ Γ,
        2 * (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 =
          (S.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag.card := by
    intro y
    have hcard :
        (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard =
          (S.filter (fun x ↦ Submodule.mkQ Γ x = y)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext x
      simp only [S, Set.mem_toFinset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_filter]
    rw [hcard, two_mul_choose_two, Finset.offDiag_card, Nat.mul_sub_one]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
  have hdisj :
      (↑(Finset.univ : Finset ((Fin n → F) ⧸ Γ)) : Set ((Fin n → F) ⧸ Γ)).PairwiseDisjoint
        (fun y ↦ (S.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag) := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  rw [← Finset.card_biUnion hdisj]
  have hbiU :
      (Finset.univ : Finset ((Fin n → F) ⧸ Γ)).biUnion
          (fun y ↦ (S.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag) =
        S.offDiag.filter (fun p ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag,
      Finset.mem_filter]
    exact ⟨fun ⟨y, ⟨⟨hu, hy₁⟩, ⟨hv, hy₂⟩, hne⟩⟩ ↦ ⟨⟨hu, hv, hne⟩, hy₁.trans hy₂.symm⟩,
      fun ⟨⟨hu, hv, hne⟩, hmk⟩ ↦ ⟨Submodule.mkQ Γ u, ⟨⟨hu, rfl⟩, ⟨hv, hmk.symm⟩, hne⟩⟩⟩
  rw [hbiU, mkQPairCount_def, Set.ncard_eq_toFinset_card']
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Set.mem_toFinset, Set.mem_ofPred_eq, S]
  tauto

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k < n$ and any subset
$X \subseteq F^n$, summing the fiberwise unordered pair-collision count
$\sum_{y \in F^n / \Gamma} \binom{|X \cap \pi_\Gamma^{-1}(y)|}{2}$ over all
$(n - k - 1)$-dimensional linear subspaces $\Gamma$ of `Fin n → F` equals
$\binom{n}{n-k-1}_q \frac{q^{n-k-1} - 1}{q^n - 1} \binom{|X|}{2}$. -/
theorem finsum_choose_two_inter_preimage_mkQ_finrank_eq_fin {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : k < n) (X : Set (Fin n → F)) :
    (∑ᶠ Γ : {Γ : Submodule F (Fin n → F) // Module.finrank F Γ = n - k - 1},
        ((∑ᶠ y : (Fin n → F) ⧸ Γ.1,
            (X ∩ Submodule.mkQ Γ.1 ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ)) =
      ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) *
        (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
        (X.ncard.choose 2 : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  set m : ℕ := n - k - 1
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hn1 : 1 ≤ n := by omega
  have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hqn2 : 2 ≤ q ^ n :=
    calc 2 ≤ q ^ 1 := by simp [hq2]
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn1
  have hqn1 : 1 ≤ q ^ n := by omega
  have hqn_sub_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hqn2
    linarith
  let G : Finset (Submodule F (Fin n → F)) :=
    Finset.univ.filter (fun Γ : Submodule F (Fin n → F) ↦ Module.finrank F Γ = m)
  have hmul := mul_sum_mkQPairCount_finrank_eq (F := F) (V := Fin n → F) m X
  rw [Module.finrank_fin_fun] at hmul
  have hsum_two :
      (∑ Γ ∈ G, mkQPairCount Γ X) =
        2 * ∑ Γ ∈ G, ∑ᶠ y : (Fin n → F) ⧸ Γ,
          (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Γ _ ↦ (two_mul_finsum_choose_two_inter_preimage_mkQ Γ X).symm
  rw [hsum_two, ← two_mul_choose_two X.ncard] at hmul
  have hcast :
      ((q : ℝ) ^ n - 1) *
          (2 * ∑ Γ ∈ G,
            ((∑ᶠ y : (Fin n → F) ⧸ Γ,
                (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ)) =
        ((qBinom q n m : ℕ) : ℝ) * ((q : ℝ) ^ m - 1) * (2 * (X.ncard.choose 2 : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) hmul
    simpa [q, G, Nat.cast_sub hqn1, Nat.cast_sub hqm1, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sum] using h
  rw [finsum_eq_sum_of_fintype]
  have hsub_sum :
      (∑ Γ : {Γ : Submodule F (Fin n → F) // Module.finrank F Γ = m},
          ((∑ᶠ y : (Fin n → F) ⧸ Γ.1,
              (X ∩ Submodule.mkQ Γ.1 ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ)) =
        ∑ Γ ∈ G,
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) :=
    (Finset.sum_subtype G
      (p := fun Γ : Submodule F (Fin n → F) ↦ Module.finrank F Γ = m)
      (fun Γ ↦ by simp only [G, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun Γ : Submodule F (Fin n → F) ↦
        ((∑ᶠ y : (Fin n → F) ⧸ Γ,
          (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ))).symm
  rw [hsub_sum]
  have hlin :
      ((q : ℝ) ^ n - 1) *
          (∑ Γ ∈ G,
            ((∑ᶠ y : (Fin n → F) ⧸ Γ,
                (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ)) =
        ((qBinom q n m : ℕ) : ℝ) * ((q : ℝ) ^ m - 1) * (X.ncard.choose 2 : ℝ) := by
    linarith
  have hrhs_div :
      ((qBinom q n m : ℕ) : ℝ) * (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ n - 1)) *
          (X.ncard.choose 2 : ℝ) =
        (((qBinom q n m : ℕ) : ℝ) * ((q : ℝ) ^ m - 1) * (X.ncard.choose 2 : ℝ)) /
          ((q : ℝ) ^ n - 1) := by
    ring
  rw [hrhs_div, eq_div_iff hqn_sub_pos.ne', mul_comm, hlin]

private lemma three_fourths_mul_qBinom_lt_ncard_projectionCondition {F : Type*} [Field F]
    [Fintype F] {n k : ℕ} (hk : k < n) (X : Set (Fin n → F)) :
    (3 / 4 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) <
      ({Γ : Submodule F (Fin n → F) |
          Module.finrank F Γ = n - k - 1 ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (X.ncard.choose 2 : ℝ)}.ncard : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  set m : ℕ := n - k - 1
  let f : Submodule F (Fin n → F) → ℝ := fun Γ ↦
    ((∑ᶠ y : (Fin n → F) ⧸ Γ, (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ)
  let μ : ℝ := (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ n - 1)) * (X.ncard.choose 2 : ℝ)
  let G : Finset (Submodule F (Fin n → F)) :=
    Finset.univ.filter (fun Γ : Submodule F (Fin n → F) ↦ Module.finrank F Γ = m)
  let good : Finset (Submodule F (Fin n → F)) := G.filter (fun Γ ↦ f Γ ≤ 4 * μ)
  let bad : Finset (Submodule F (Fin n → F)) := G.filter (fun Γ ↦ ¬ f Γ ≤ 4 * μ)
  have hG_card : G.card = qBinom q n m := by
    have hc := ncard_finrank_eq_fin F n m
    rw [Set.ncard_eq_toFinset_card'] at hc
    convert hc using 2
    ext Γ
    simp [G]
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    rw [hG_card]
    exact Nat.cast_pos.mpr (_root_.Nat.qBinom_pos q (by omega : m ≤ n))
  have hpart : good.card + bad.card = G.card := by
    have hs := Finset.sum_filter_add_sum_filter_not G (fun Γ ↦ f Γ ≤ 4 * μ) (fun _ ↦ 1)
    simpa only [good, bad, Finset.sum_const, smul_eq_mul, mul_one] using hs
  have hgood_ncard :
      {Γ : Submodule F (Fin n → F) |
          Module.finrank F Γ = m ∧
            ((∑ᶠ y : (Fin n → F) ⧸ Γ,
                (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
              4 * (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ n - 1)) *
                (X.ncard.choose 2 : ℝ)}.ncard = good.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext Γ
    simp only [good, G, f, μ, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, mul_assoc]
  have hexp : (∑ Γ ∈ G, f Γ) = (G.card : ℝ) * μ := by
    have h1 := finsum_choose_two_inter_preimage_mkQ_finrank_eq_fin hk X
    rw [finsum_eq_sum_of_fintype] at h1
    have hsub :
        (∑ Γ : {Γ : Submodule F (Fin n → F) // Module.finrank F Γ = m}, f Γ.1) =
          ∑ Γ ∈ G, f Γ :=
      (Finset.sum_subtype G
        (p := fun Γ : Submodule F (Fin n → F) ↦ Module.finrank F Γ = m)
        (fun Γ ↦ by simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]) f).symm
    rw [hsub] at h1
    simpa only [hG_card, μ, q, m, mul_assoc] using h1
  have hf_nonneg : ∀ Γ : Submodule F (Fin n → F), 0 ≤ f Γ := fun Γ ↦ Nat.cast_nonneg _
  rw [← hG_card, hgood_ncard]
  rcases bad.eq_empty_or_nonempty with hbad_emp | hbad_ne
  · have hgood_eq : (good.card : ℝ) = (G.card : ℝ) := by
      have hbad0 : bad.card = 0 := by simp [hbad_emp]
      exact_mod_cast (by omega : good.card = G.card)
    linarith
  · obtain ⟨Γ₀, hΓ₀⟩ := hbad_ne
    have hΓ₀G : Γ₀ ∈ G := (Finset.mem_filter.mp hΓ₀).1
    have hΓ₀_gt : 4 * μ < f Γ₀ := not_le.mp (Finset.mem_filter.mp hΓ₀).2
    have hμ_nonneg : 0 ≤ μ := by
      have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
      have hqm1 : (1 : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast Nat.one_le_pow m q (by omega)
      have hqn2 : (2 : ℝ) ≤ (q : ℝ) ^ n := by
        exact_mod_cast (calc 2 ≤ q ^ 1 := by simp [hq2]
          _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega))
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _)
    have hf₀_pos : 0 < f Γ₀ := by linarith
    have hsum_pos : 0 < (G.card : ℝ) * μ := by
      rw [← hexp]
      exact lt_of_lt_of_le hf₀_pos (Finset.single_le_sum (fun Γ _ ↦ hf_nonneg Γ) hΓ₀G)
    have hμ_pos : 0 < μ := pos_of_mul_pos_right hsum_pos hG_pos.le
    have hmarkov : (bad.card : ℝ) * (4 * μ) < (G.card : ℝ) * μ := by
      calc
        (bad.card : ℝ) * (4 * μ)
            = ∑ _Γ ∈ bad, 4 * μ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ Γ ∈ bad, f Γ :=
            Finset.sum_lt_sum_of_nonempty ⟨Γ₀, hΓ₀⟩ fun Γ hΓ ↦
              not_le.mp (Finset.mem_filter.mp hΓ).2
        _ ≤ ∑ Γ ∈ G, f Γ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ G)
              fun Γ _ _ ↦ hf_nonneg Γ
        _ = (G.card : ℝ) * μ := hexp
    have hbad_lt : 4 * (bad.card : ℝ) < (G.card : ℝ) := by
      have hmul : (4 * (bad.card : ℝ)) * μ < (G.card : ℝ) * μ := by linarith
      exact lt_of_mul_lt_mul_right hmul hμ_pos.le
    have hpart_real : (good.card : ℝ) + (bad.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hpart
    linarith

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k < n$ and any subset
$X \subseteq F^n$, at least $\frac{3}{4} \binom{n}{n-k-1}_q$ of the $(n - k - 1)$-dimensional
linear subspaces $\Gamma$ of `Fin n → F` satisfy the Markov pair-collision bound
$\sum_{y \in F^n / \Gamma} \binom{|X \cap \pi_\Gamma^{-1}(y)|}{2} \le
4 \frac{q^{n-k-1} - 1}{q^n - 1} \binom{|X|}{2}$. -/
theorem ncard_projectionCondition_ge_three_fourths_fin {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : k < n) (X : Set (Fin n → F)) :
    (3 / 4 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) ≤
      ({Γ : Submodule F (Fin n → F) |
          Module.finrank F Γ = n - k - 1 ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (X.ncard.choose 2 : ℝ)}.ncard : ℝ) :=
  (three_fourths_mul_qBinom_lt_ncard_projectionCondition hk X).le

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k < n$ and any two subsets
$A, B \subseteq F^n$, strictly more than (and in particular at least)
$\frac{1}{2} \binom{n}{n-k-1}_q$ of the $(n - k - 1)$-dimensional linear subspaces $\Gamma$ of
`Fin n → F` simultaneously satisfy the Markov pair-collision bound for $A$ and for $B$. -/
theorem ncard_simultaneous_projectionCondition_ge_half_fin {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : k < n) (A B : Set (Fin n → F)) :
    (1 / 2 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) <
      ({Γ : Submodule F (Fin n → F) |
          Module.finrank F Γ = n - k - 1 ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (A ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (A.ncard.choose 2 : ℝ) ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (B ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (B.ncard.choose 2 : ℝ)}.ncard : ℝ) := by
  classical
  let cond : Set (Fin n → F) → Submodule F (Fin n → F) → Prop := fun X Γ ↦
    ((∑ᶠ y : (Fin n → F) ⧸ Γ, (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
      4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
        (X.ncard.choose 2 : ℝ)
  let G : Set (Submodule F (Fin n → F)) :=
    {Γ : Submodule F (Fin n → F) | Module.finrank F Γ = n - k - 1}
  let GA : Set (Submodule F (Fin n → F)) := {Γ | Module.finrank F Γ = n - k - 1 ∧ cond A Γ}
  let GB : Set (Submodule F (Fin n → F)) := {Γ | Module.finrank F Γ = n - k - 1 ∧ cond B Γ}
  let GAB : Set (Submodule F (Fin n → F)) :=
    {Γ | Module.finrank F Γ = n - k - 1 ∧ cond A Γ ∧ cond B Γ}
  have hGA_lt := three_fourths_mul_qBinom_lt_ncard_projectionCondition hk A
  have hGB_lt := three_fourths_mul_qBinom_lt_ncard_projectionCondition hk B
  change (3 / 4 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) < (GA.ncard : ℝ) at hGA_lt
  change (3 / 4 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) < (GB.ncard : ℝ) at hGB_lt
  have hGAB_eq : GAB = GA ∩ GB := by
    ext Γ
    simp only [GAB, GA, GB, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  have hunion_sub : GA ∪ GB ⊆ G := by
    rintro Γ (h | h) <;> exact h.1
  have hmod := Set.ncard_inter_add_ncard_union GA GB (Set.toFinite GA) (Set.toFinite GB)
  have hunion_le : (GA ∪ GB).ncard ≤ qBinom (Fintype.card F) n (n - k - 1) :=
    (Set.ncard_le_ncard hunion_sub (Set.toFinite G)).trans_eq
      (ncard_finrank_eq_fin F n (n - k - 1))
  have hmod_real :
      (GAB.ncard : ℝ) + ((GA ∪ GB).ncard : ℝ) = (GA.ncard : ℝ) + (GB.ncard : ℝ) := by
    rw [hGAB_eq]
    exact_mod_cast hmod
  have hunion_real :
      ((GA ∪ GB).ncard : ℝ) ≤ ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hunion_le
  change (1 / 2 : ℝ) * ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) < (GAB.ncard : ℝ)
  linarith

private lemma five_inv_mul_ncard_le_mkQ_image_of_projectionCondition {F : Type*} [Field F]
    [Fintype F] {n k : ℕ} (hk : k < n) {Γ : Submodule F (Fin n → F)}
    {X : Set (Fin n → F)} (hX : X.ncard ≤ Fintype.card F ^ (k + 1))
    (hcond :
      ((∑ᶠ y : (Fin n → F) ⧸ Γ, (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
        4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
          (X.ncard.choose 2 : ℝ)) :
    5⁻¹ * (X.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) := by
  rcases eq_or_ne X.ncard 0 with hX0 | hX_ne
  · rw [hX0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · set q : ℕ := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
    have hn1 : 1 ≤ n := by omega
    have hqn2 : (2 : ℝ) ≤ (q : ℝ) ^ n := by
      exact_mod_cast (calc 2 ≤ q ^ 1 := by simp [hq2]
        _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn1)
    have hqn_sub_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by linarith
    have hQ_pos : (0 : ℝ) < (q : ℝ) ^ (k + 1) :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1)
    have hrat_le :
        (((q : ℝ) ^ (n - k - 1) - 1) / ((q : ℝ) ^ n - 1)) ≤ ((q : ℝ) ^ (k + 1))⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hqn_sub_pos hQ_pos, one_mul]
      have hexp : n - k - 1 + (k + 1) = n := by omega
      have hQ_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.one_le_pow (k + 1) q (by omega)
      calc
        ((q : ℝ) ^ (n - k - 1) - 1) * (q : ℝ) ^ (k + 1)
            = (q : ℝ) ^ (n - k - 1) * (q : ℝ) ^ (k + 1) - (q : ℝ) ^ (k + 1) := by ring
        _ = (q : ℝ) ^ n - (q : ℝ) ^ (k + 1) := by rw [← pow_add, hexp]
        _ ≤ (q : ℝ) ^ n - 1 := by linarith
    have hpair_eq :
        (mkQPairCount Γ X : ℝ) =
          2 * ((∑ᶠ y : (Fin n → F) ⧸ Γ,
            (X ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast (two_mul_finsum_choose_two_inter_preimage_mkQ Γ X).symm
    have hchoose_eq :
        2 * (X.ncard.choose 2 : ℝ) = ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two X.ncard
    have hpair_le1 :
        (mkQPairCount Γ X : ℝ) ≤
          4 * ((q : ℝ) ^ (k + 1))⁻¹ * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
      calc
        (mkQPairCount Γ X : ℝ)
            ≤ 2 * (4 * (((q : ℝ) ^ (n - k - 1) - 1) / ((q : ℝ) ^ n - 1)) *
                (X.ncard.choose 2 : ℝ)) := by linarith
        _ = 4 * (((q : ℝ) ^ (n - k - 1) - 1) / ((q : ℝ) ^ n - 1)) *
              (2 * (X.ncard.choose 2 : ℝ)) := by ring
        _ = 4 * (((q : ℝ) ^ (n - k - 1) - 1) / ((q : ℝ) ^ n - 1)) *
              ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by rw [hchoose_eq]
        _ ≤ 4 * ((q : ℝ) ^ (k + 1))⁻¹ * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              linarith
    have hpair_sq :
        ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) ≤ (X.ncard : ℝ) * (X.ncard : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left X.ncard (Nat.sub_le X.ncard 1)
    have hX_real : (X.ncard : ℝ) ≤ (q : ℝ) ^ (k + 1) := by exact_mod_cast hX
    have hX_pos : (0 : ℝ) < (X.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX_ne)
    have hpair_lin : (mkQPairCount Γ X : ℝ) ≤ 4 * (X.ncard : ℝ) := by
      calc
        (mkQPairCount Γ X : ℝ)
            ≤ 4 * ((q : ℝ) ^ (k + 1))⁻¹ * ((X.ncard : ℝ) * (X.ncard : ℝ)) :=
              hpair_le1.trans (mul_le_mul_of_nonneg_left hpair_sq (by positivity))
        _ ≤ 4 * ((q : ℝ) ^ (k + 1))⁻¹ * ((q : ℝ) ^ (k + 1) * (X.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hX_real hX_pos.le) (by positivity)
        _ = 4 * (X.ncard : ℝ) := by field_simp [hQ_pos.ne']
    have hcs_real :
        (X.ncard : ℝ) * (X.ncard : ℝ) ≤
          ((Submodule.mkQ Γ '' X).ncard : ℝ) * ((mkQPairCount Γ X : ℝ) + (X.ncard : ℝ)) := by
      have hcs_nat := ncard_sq_le_ncard_mkQ_image_mul Γ X
      rw [sq] at hcs_nat
      exact_mod_cast hcs_nat
    have hprod_le :
        (X.ncard : ℝ) * (X.ncard : ℝ) ≤
          (5 * ((Submodule.mkQ Γ '' X).ncard : ℝ)) * (X.ncard : ℝ) := by
      calc
        (X.ncard : ℝ) * (X.ncard : ℝ)
            ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) * ((mkQPairCount Γ X : ℝ) + (X.ncard : ℝ)) :=
              hcs_real
        _ ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) * (5 * (X.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = (5 * ((Submodule.mkQ Γ '' X).ncard : ℝ)) * (X.ncard : ℝ) := by ring
    have hlin := le_of_mul_le_mul_right hprod_le hX_pos
    linarith

/-- **Lemma 3.1** (non-strict cardinality form): over a finite field $F$ of cardinality $q = |F|$,
for $k < n$ and subsets $A, B \subseteq F^n$ satisfying $|A| \le q^{k+1}$ and $|B| \le q^{k+1}$,
there exists an $(n - k - 1)$-dimensional linear subspace $\Gamma$ of `Fin n → F` such that
$|\pi_\Gamma(A)| \ge 5^{-1} |A|$ and $|\pi_\Gamma(B)| \ge 5^{-1} |B|$. -/
theorem exists_subspace_ncard_mkQ_image_ge_of_le_fin {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : k < n) {A B : Set (Fin n → F)}
    (hA : A.ncard ≤ Fintype.card F ^ (k + 1))
    (hB : B.ncard ≤ Fintype.card F ^ (k + 1)) :
    ∃ Γ : Submodule F (Fin n → F),
      Module.finrank F Γ = n - k - 1 ∧
      5⁻¹ * (A.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' A).ncard : ℝ) ∧
      5⁻¹ * (B.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' B).ncard : ℝ) := by
  have hqB_pos : (0 : ℝ) < ((qBinom (Fintype.card F) n (n - k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (_root_.Nat.qBinom_pos (Fintype.card F) (by omega : n - k - 1 ≤ n))
  have hlt := ncard_simultaneous_projectionCondition_ge_half_fin hk A B
  have hncard_pos :
      0 < {Γ : Submodule F (Fin n → F) |
          Module.finrank F Γ = n - k - 1 ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (A ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (A.ncard.choose 2 : ℝ) ∧
          ((∑ᶠ y : (Fin n → F) ⧸ Γ,
              (B ∩ Submodule.mkQ Γ ⁻¹' {y}).ncard.choose 2 : ℕ) : ℝ) ≤
            4 * (((Fintype.card F : ℝ) ^ (n - k - 1) - 1) /
              ((Fintype.card F : ℝ) ^ n - 1)) * (B.ncard.choose 2 : ℝ)}.ncard :=
    Nat.cast_pos (α := ℝ).mp (lt_trans (by positivity) hlt)
  obtain ⟨Γ, hΓ_dim, hΓA, hΓB⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  exact ⟨Γ, hΓ_dim,
    five_inv_mul_ncard_le_mkQ_image_of_projectionCondition hk hA hΓA,
    five_inv_mul_ncard_le_mkQ_image_of_projectionCondition hk hB hΓB⟩

/-- **Lemma 3.1**: over a finite field $F$ of cardinality $q = |F|$, for $k < n$ and subsets
$A, B \subseteq F^n$ satisfying $|A| < q^{k+1}$ and $|B| < q^{k+1}$, there exists an
$(n - k - 1)$-dimensional linear subspace $\Gamma$ of `Fin n → F` such that
$|\pi_\Gamma(A)| \ge 5^{-1} |A|$ and $|\pi_\Gamma(B)| \ge 5^{-1} |B|$. -/
theorem exists_subspace_ncard_mkQ_image_ge_fin {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : k < n) {A B : Set (Fin n → F)}
    (hA : A.ncard < Fintype.card F ^ (k + 1))
    (hB : B.ncard < Fintype.card F ^ (k + 1)) :
    ∃ Γ : Submodule F (Fin n → F),
      Module.finrank F Γ = n - k - 1 ∧
      5⁻¹ * (A.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' A).ncard : ℝ) ∧
      5⁻¹ * (B.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' B).ncard : ℝ) :=
  exists_subspace_ncard_mkQ_image_ge_of_le_fin hk hA.le hB.le

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k < n$ and subsets $A, B \subseteq F^n$
satisfying $|A| \le q^{k+1}$ and $|B| \le q^{k+1}$, transporting `Submodule.mkQ Γ` along an
$F$-linear isomorphism `((Fin n → F) ⧸ Γ) ≃ₗ[F] (Fin (k + 1) → F)` yields a surjective $F$-linear
map $\pi : F^n \to_F F^{k+1}$ with $\dim_F \ker(\pi) = n - k - 1$, $|\pi(A)| \ge 5^{-1} |A|$, and
$|\pi(B)| \ge 5^{-1} |B|$. -/
theorem exists_linearMap_fin_ncard_image_ge {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : k < n) {A B : Set (Fin n → F)}
    (hA : A.ncard ≤ Fintype.card F ^ (k + 1))
    (hB : B.ncard ≤ Fintype.card F ^ (k + 1)) :
    ∃ π : (Fin n → F) →ₗ[F] (Fin (k + 1) → F),
      Function.Surjective π ∧
      Module.finrank F (LinearMap.ker π) = n - k - 1 ∧
      5⁻¹ * (A.ncard : ℝ) ≤ ((π '' A).ncard : ℝ) ∧
      5⁻¹ * (B.ncard : ℝ) ≤ ((π '' B).ncard : ℝ) := by
  obtain ⟨Γ, hΓ_dim, hA_im, hB_im⟩ := exists_subspace_ncard_mkQ_image_ge_of_le_fin hk hA hB
  obtain ⟨-, ⟨e⟩⟩ := finrank_quotient_fin_of_finrank_eq hk hΓ_dim
  let π : (Fin n → F) →ₗ[F] (Fin (k + 1) → F) := e.toLinearMap.comp (Submodule.mkQ Γ)
  have hsurj : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective Γ)
  have hker : LinearMap.ker π = Γ := by
    rw [show π = e.toLinearMap.comp (Submodule.mkQ Γ) from rfl, LinearMap.ker_comp,
      LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have him : ∀ S : Set (Fin n → F), (π '' S).ncard = (Submodule.mkQ Γ '' S).ncard := by
    intro S
    have hcomp : π '' S = e '' (Submodule.mkQ Γ '' S) := by
      ext z
      simp [π]
    rw [hcomp, Set.ncard_image_of_injective _ e.injective]
  refine ⟨π, hsurj, ?_, ?_, ?_⟩
  · rw [hker, hΓ_dim]
  · rwa [him A]
  · rwa [him B]

end RandomQuotientProjectionFin

section WeakBoundAndFullDimLargeSetFin

/-- **Lemma 3.2** (Lund–Pham–Thu, Theorem 1.5): over a finite field $F$ of cardinality $q = |F|$,
for any subset $E \subseteq F^n$ and real parameter $1 < C < |E|$, the strict radial projection
exceptional set $\{y \in F^n \mid |\pi^y(E)| < C^{-1} |E|\}$ has cardinality strictly less than
$(C - 1)^{-1} q |E|$. -/
theorem ncard_radialProj_lt_inv_mul_lt_fin {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (E : Set (Fin n → F)) {C : ℝ}
    (hC1 : 1 < C) (hCE : C < (E.ncard : ℝ)) :
    ({y : Fin n → F |
        ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)}.ncard : ℝ) <
      (C - 1)⁻¹ * (Fintype.card F : ℝ) * (E.ncard : ℝ) :=
  ncard_radialProj_lt_inv_mul_lt E hC1 hCE

/-- **Theorem 1.2** (real threshold form): over a finite field $F$ of cardinality $q = |F|$, for
$k < n$, any subset $E \subseteq F^n$ satisfying $30 q^k \le |E| \le q^{k+1}$, and any real
threshold $0 < M \le 4^{-1} q^k$, the radial projection exceptional set
$\{y \in F^n \mid |\pi^y(E)| \le M\}$ has cardinality strictly less than
$300 q^k M |E|^{-1}$. -/
theorem ncard_radialProj_le_lt_three_hundred_fin {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : k < n) (E : Set (Fin n → F))
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard)
    (hE_high : E.ncard ≤ Fintype.card F ^ (k + 1))
    {M : ℝ} (hM_pos : 0 < M)
    (hM : M ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    ({y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ M}.ncard : ℝ) <
      300 * (Fintype.card F : ℝ) ^ k * M * (E.ncard : ℝ)⁻¹ := by
  set q : ℕ := Fintype.card F
  have hqk_nat_pos : 1 ≤ q ^ k := Nat.one_le_pow k q Fintype.card_pos
  have hE2 : 2 ≤ E.ncard := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set Qk : ℝ := (q : ℝ) ^ k with hQk_def
  have hQk_pos : (0 : ℝ) < Qk := pow_pos hq_pos k
  have hE_low_real : 30 * Qk ≤ (E.ncard : ℝ) := by
    simpa [hQk_def, q] using (Nat.cast_le (α := ℝ).mpr hE_low)
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by linarith
  rcases lt_or_ge M 1 with hM_lt1 | hM_ge1
  · have hemp :
        {y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ M} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h1 : (1 : ℝ) ≤ ((radialProj F y E).ncard : ℝ) :=
        Nat.one_le_cast.mpr (one_le_ncard_radialProj_of_two_le_ncard F y hE2)
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  · let M₀ : ℕ := ⌊M⌋₊
    have hM₀_pos : 0 < M₀ := Nat.floor_pos.mpr hM_ge1
    have hM₀_le : (M₀ : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hM₀_upp : (M₀ : ℝ) ≤ 4⁻¹ * Qk := hM₀_le.trans hM
    have hQk_ge4 : (4 : ℝ) ≤ Qk := by linarith
    let T : Set (Fin n → F) :=
      {y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ (M₀ : ℝ)}
    have hT_eq :
        {y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ M} = T := by
      ext y
      simp only [T, M₀, Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ Nat.cast_le.mpr ((Nat.le_floor_iff hM_pos.le).mpr hy),
        fun hy ↦ hy.trans hM₀_le⟩
    rw [hT_eq]
    set c : ℝ := (E.ncard : ℝ) / Qk with hc_def
    have hc_ge30 : 30 ≤ c := by
      rw [hc_def, le_div_iff₀ hQk_pos]
      exact hE_low_real
    set C : ℝ := (7 / 2 : ℝ) * c with hC_def
    have hC1 : 1 < C := by linarith
    have hCE : C < (E.ncard : ℝ) := by
      have hdiv : C = (7 / 2 : ℝ) * (E.ncard : ℝ) / Qk := by
        rw [hC_def, hc_def]
        ring
      rw [hdiv, div_lt_iff₀ hQk_pos]
      nlinarith
    have hCinv_E : C⁻¹ * (E.ncard : ℝ) = (2 / 7 : ℝ) * Qk := by
      rw [inv_mul_eq_iff_eq_mul₀ (by linarith : C ≠ 0), hC_def, hc_def]
      field_simp [hQk_pos.ne']
    have hT_sub_weak :
        T ⊆ {y : Fin n → F |
          ((radialProj F y E).ncard : ℝ) < C⁻¹ * (E.ncard : ℝ)} := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy ⊢
      rw [hCinv_E]
      linarith
    have hweak_lt :=
      (Nat.cast_le (α := ℝ).mpr (Set.ncard_le_ncard hT_sub_weak)).trans_lt
        (ncard_radialProj_lt_inv_mul_lt_fin E hC1 hCE)
    have hinv_le : (C - 1)⁻¹ * c ≤ 3⁻¹ := by
      have hC_sub_pos : (0 : ℝ) < C - 1 := by linarith
      rw [inv_mul_eq_div, div_le_iff₀ hC_sub_pos, hC_def]
      linarith
    have hT_lt_third : (T.ncard : ℝ) < 3⁻¹ * (q : ℝ) ^ (k + 1) := by
      refine hweak_lt.trans_le ?_
      have hE_eq : (E.ncard : ℝ) = c * Qk := by
        rw [hc_def]
        exact (div_mul_cancel₀ _ hQk_pos.ne').symm
      calc
        (C - 1)⁻¹ * (q : ℝ) * (E.ncard : ℝ)
            = ((C - 1)⁻¹ * c) * ((q : ℝ) * Qk) := by rw [hE_eq]; ring
        _ ≤ 3⁻¹ * ((q : ℝ) * Qk) :=
              mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hq_pos.le hQk_pos.le)
        _ = 3⁻¹ * (q : ℝ) ^ (k + 1) := by rw [hQk_def, pow_succ']
    have hT_high : T.ncard ≤ q ^ (k + 1) := by
      have hpow_pos : (0 : ℝ) ≤ (q : ℝ) ^ (k + 1) := pow_nonneg hq_pos.le (k + 1)
      have hT_le_real : (T.ncard : ℝ) ≤ ((q ^ (k + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        linarith
      exact Nat.cast_le.mp hT_le_real
    obtain ⟨Γ, hΓ_dim, hE_im, hT_im⟩ :=
      exists_subspace_ncard_mkQ_image_ge_of_le_fin hk hE_high hT_high
    obtain ⟨-, ⟨e⟩⟩ := finrank_quotient_fin_of_finrank_eq hk hΓ_dim
    have : Finite ((Fin n → F) ⧸ Γ) := Finite.of_equiv _ e.symm.toEquiv
    let E' : Set (Fin (k + 1) → F) := e '' (Submodule.mkQ Γ '' E)
    have hE'_ncard : E'.ncard = (Submodule.mkQ Γ '' E).ncard :=
      Set.ncard_image_of_injective _ e.injective
    have hE'_low : 6 * q ^ ((k + 1) - 1) ≤ E'.ncard := by
      rw [Nat.add_sub_cancel]
      have hreal : ((6 * q ^ k : ℕ) : ℝ) ≤ (E'.ncard : ℝ) := by
        rw [hE'_ncard, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← hQk_def]
        linarith
      exact Nat.cast_le.mp hreal
    have hsub_quot := mkQ_image_exceptional_subset_fin Γ E (M₀ : ℝ)
    have himg_le_quot :
        (Submodule.mkQ Γ '' T).ncard ≤
          {w : (Fin n → F) ⧸ Γ |
            ((radialProj F w (Submodule.mkQ Γ '' E)).ncard : ℝ) ≤ (M₀ : ℝ)}.ncard :=
      Set.ncard_le_ncard hsub_quot
    have hlin_eq := ncard_radialProj_le_linearEquiv e (Submodule.mkQ Γ '' E) (M₀ : ℝ)
    have hcast_exc :
        {z : Fin (k + 1) → F |
            ((radialProj F z E').ncard : ℝ) ≤ (M₀ : ℝ)} =
          {z : Fin (k + 1) → F |
            (radialProj F z E').ncard ≤ M₀} := by
      ext z
      simp
    have hcodim1 :=
      ncard_radialProj_le_lt_twelve_fin (d := k + 1) E' hM₀_pos hE'_low
        (by simpa [Nat.add_sub_cancel, hQk_def, q] using hM₀_upp)
    rw [Nat.add_sub_cancel] at hcodim1
    have hT_im_lt :
        ((Submodule.mkQ Γ '' T).ncard : ℝ) <
          12 * Qk * (M₀ : ℝ) * (E'.ncard : ℝ)⁻¹ := by
      have hle_z :
          (Submodule.mkQ Γ '' T).ncard ≤
            {z : Fin (k + 1) → F |
              (radialProj F z E').ncard ≤ M₀}.ncard := by
        rw [← hcast_exc]
        exact hlin_eq ▸ himg_le_quot
      exact (Nat.cast_le (α := ℝ).mpr hle_z).trans_lt hcodim1
    have hinv_E' : (E'.ncard : ℝ)⁻¹ ≤ 5 * (E.ncard : ℝ)⁻¹ := by
      rw [hE'_ncard]
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 5⁻¹ * (E.ncard : ℝ)) hE_im
      rwa [mul_inv, inv_inv] at h1
    have hT_im_lt60 :
        ((Submodule.mkQ Γ '' T).ncard : ℝ) < 60 * Qk * M * (E.ncard : ℝ)⁻¹ := by
      calc
        ((Submodule.mkQ Γ '' T).ncard : ℝ)
            < 12 * Qk * (M₀ : ℝ) * (E'.ncard : ℝ)⁻¹ := hT_im_lt
        _ ≤ 12 * Qk * (M₀ : ℝ) * (5 * (E.ncard : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_E' (by positivity)
        _ ≤ 12 * Qk * M * (5 * (E.ncard : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM₀_le (by positivity)) (by positivity)
        _ = 60 * Qk * M * (E.ncard : ℝ)⁻¹ := by ring
    linarith

/-- **Theorem 1.2** (positive integer threshold form): over a finite field $F$ of cardinality
$q = |F|$, for $k < n$, any subset $E \subseteq F^n$ satisfying $30 q^k \le |E| \le q^{k+1}$, and
any positive integer $M$ satisfying $M \le 4^{-1} q^k$, the radial projection exceptional set
$\{y \in F^n \mid |\pi^y(E)| \le M\}$ has cardinality strictly less than $300 q^k M |E|^{-1}$. -/
theorem ncard_radialProj_le_nat_lt_three_hundred_fin {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : k < n) (E : Set (Fin n → F))
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard)
    (hE_high : E.ncard ≤ Fintype.card F ^ (k + 1))
    {M : ℕ} (hM_pos : 0 < M)
    (hM : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    ({y : Fin n → F | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
      300 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (E.ncard : ℝ)⁻¹ := by
  have hset :
      {y : Fin n → F | (radialProj F y E).ncard ≤ M} =
        {y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ (M : ℝ)} := by
    ext y
    simp
  rw [hset]
  exact ncard_radialProj_le_lt_three_hundred_fin hk E hE_low hE_high (Nat.cast_pos.mpr hM_pos) hM

/-- **Theorem 1.2** (`arXiv:2311.05127v2`, Section 1): let $k \in \{1, 2, \dots, d - 1\}$,
$E \subseteq \mathbb{F}_q^d$ with $30 q^k \le |E| \le q^{k+1}$, and $M \in \mathbb{N}$ with
$|E| q^{-1} \le M \le 4^{-1} q^k$. Then
$\#\{y \in \mathbb{F}_q^d : |\pi^y(E)| \le M\} < 300 q^k M |E|^{-1}$. -/
theorem ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk : k ∈ Finset.Icc 1 (d - 1)) (E : Set (Fin d → F))
    (hE_low : 30 * Fintype.card F ^ k ≤ E.ncard)
    (hE_high : E.ncard ≤ Fintype.card F ^ (k + 1))
    {M : ℕ} (hM_low : (E.ncard : ℝ) * (Fintype.card F : ℝ)⁻¹ ≤ (M : ℝ))
    (hM_high : (M : ℝ) ≤ 4⁻¹ * (Fintype.card F : ℝ) ^ k) :
    ({y : Fin d → F | (radialProj F y E).ncard ≤ M}.ncard : ℝ) <
      300 * (Fintype.card F : ℝ) ^ k * (M : ℝ) * (E.ncard : ℝ)⁻¹ := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩
  have hkd_lt : k < d := by omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_pos : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ Fintype.card_pos
  have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos_real : (0 : ℝ) < (M : ℝ) :=
    lt_of_lt_of_le (mul_pos hE_pos (inv_pos.mpr hq_pos)) hM_low
  exact ncard_radialProj_le_nat_lt_three_hundred_fin hkd_lt E hE_low hE_high
    (Nat.cast_pos.mp hM_pos_real) hM_high

end WeakBoundAndFullDimLargeSetFin

section PinnedDirections

/-- **Theorem 1.3** (`arXiv:2311.05127v2`, Section 1.1, pinned directions): let
$1 \le k \le d - 1$ and $E \subseteq \mathbb{F}_q^d$. If $|E| > 30 q^k$, then there exists a point
$y \in E$ such that $|\pi^y(E)| \ge q^k / 4$. -/
theorem exists_mem_ncard_radialProj_ge_div_four {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) (E : Set (Fin d → F))
    (hE : 30 * Fintype.card F ^ k < E.ncard) :
    ∃ y ∈ E, (Fintype.card F : ℝ) ^ k / 4 ≤ ((radialProj F y E).ncard : ℝ) := by
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqk_nat_pos : 1 ≤ q ^ k := Nat.one_le_pow k q Fintype.card_pos
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  have hE2 : 2 ≤ E.ncard := by omega
  rcases le_or_gt E.ncard (q ^ (k + 1)) with hE_high | hE_gt
  · have hkd_lt : k < d := by omega
    let T : Set (Fin d → F) :=
      {z : Fin d → F | ((radialProj F z E).ncard : ℝ) ≤ 4⁻¹ * (q : ℝ) ^ k}
    have hT_lt :
        (T.ncard : ℝ) <
          300 * (q : ℝ) ^ k * (4⁻¹ * (q : ℝ) ^ k) * (E.ncard : ℝ)⁻¹ :=
      ncard_radialProj_le_lt_three_hundred_fin hkd_lt E hE.le hE_high (by positivity) le_rfl
    have hE_real_gt : 30 * (q : ℝ) ^ k < (E.ncard : ℝ) := by
      exact_mod_cast hE
    have hE_pos : (0 : ℝ) < (E.ncard : ℝ) := by linarith
    have hrhs_lt :
        300 * (q : ℝ) ^ k * (4⁻¹ * (q : ℝ) ^ k) * (E.ncard : ℝ)⁻¹ < (E.ncard : ℝ) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hE_pos]
      nlinarith
    have hT_lt_E : T.ncard < E.ncard := Nat.cast_lt.mp (hT_lt.trans hrhs_lt)
    obtain ⟨y, hyE, hyT⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard hT_lt_E
    refine ⟨y, hyE, ?_⟩
    have hnot : ¬ ((radialProj F y E).ncard : ℝ) ≤ 4⁻¹ * (q : ℝ) ^ k := hyT
    linarith
  · have hE_ne : E.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨y, hyE⟩ := hE_ne
    have hdiv := div_card_le_ncard_radialProj_fin y hE2
    have hE_gt_real : (q : ℝ) ^ (k + 1) < (E.ncard : ℝ) := by exact_mod_cast hE_gt
    have hqk_lt : (q : ℝ) ^ k < (E.ncard : ℝ) * (q : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hq_pos, ← pow_succ]
      exact hE_gt_real
    refine ⟨y, hyE, ?_⟩
    linarith

/-- **Theorem 1.3** (interval-membership form): let $k \in \{1, 2, \dots, d - 1\}$
(`k ∈ Finset.Icc 1 (d - 1)`) and $E \subseteq \mathbb{F}_q^d$. If $|E| > 30 q^k$, then there
exists a point $y \in E$ such that $|\pi^y(E)| \ge q^k / 4$. -/
theorem exists_mem_ncard_radialProj_ge_div_four_of_mem_Icc {F : Type*} [Field F] [Fintype F]
    {d k : ℕ} (hk : k ∈ Finset.Icc 1 (d - 1)) (E : Set (Fin d → F))
    (hE : 30 * Fintype.card F ^ k < E.ncard) :
    ∃ y ∈ E, (Fintype.card F : ℝ) ^ k / 4 ≤ ((radialProj F y E).ncard : ℝ) := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩
  exact exists_mem_ncard_radialProj_ge_div_four hk1 hkd E hE

end PinnedDirections

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on `Fin 3 → ZMod 127` ($n = 3$, $k = 1$,
$q = 127$, $M = 31$): the union $E$ of $31$ distinct affine lines through the origin has
cardinality $|E| = 1 + 31 \cdot 126 = 3907$, satisfies all hypotheses of
`ncard_radialProj_le_nat_lt_three_hundred_of_mem_Icc_fin` simultaneously
($1 \in \{1, 2\}$, $30 \cdot 127^1 \le |E| \le 127^2$, and $|E| \cdot 127^{-1} \le 31 \le
4^{-1} \cdot 127^1$), contains $0$ in its $31$-exceptional set so that the exceptional set is
genuinely nonempty ($1 \le |T|$), and satisfies $|T| < 300 \cdot 127^1 \cdot 31 \cdot |E|^{-1}$. -/
theorem exists_zmod127_fullDimLargeESC_witness :
    ∃ E : Set (Fin 3 → ZMod 127),
      E.ncard = 3907 ∧
      30 * Fintype.card (ZMod 127) ^ 1 ≤ E.ncard ∧
      E.ncard ≤ Fintype.card (ZMod 127) ^ (1 + 1) ∧
      (31 : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 127) : ℝ) ^ 1 ∧
      (0 : Fin 3 → ZMod 127) ∈
        {y : Fin 3 → ZMod 127 |
          (radialProj (ZMod 127) y E).ncard ≤ 31} ∧
      1 ≤ {y : Fin 3 → ZMod 127 |
          (radialProj (ZMod 127) y E).ncard ≤ 31}.ncard ∧
      ({y : Fin 3 → ZMod 127 |
          (radialProj (ZMod 127) y E).ncard ≤ 31}.ncard : ℝ) <
        300 * (Fintype.card (ZMod 127) : ℝ) ^ 1 * (31 : ℝ) * (E.ncard : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 127) := ⟨by decide⟩
  have hexE :
      ∃ E : Set (Fin 3 → ZMod 127),
        (radialProj (ZMod 127) 0 E).ncard = 31 ∧ E.ncard = 3907 := by
    let v : Fin 31 → (Fin 3 → ZMod 127) := fun t i ↦
      if i = 0 then 1 else if i = 1 then (t.val : ZMod 127) else 0
    let ℓ : Fin 31 → AffineSubspace (ZMod 127) (Fin 3 → ZMod 127) := fun t ↦
      (ZMod 127 ∙ v t).toAffineSubspace
    have hv_ne : ∀ t : Fin 31, v t ≠ 0 := by
      intro t h0
      have h1 : v t 0 = 0 := congrFun h0 0
      simp [v] at h1
    have hℓ_line :
        ∀ t : Fin 31, IsAffineLine (ZMod 127) (ℓ t) ∧ (0 : Fin 3 → ZMod 127) ∈ ℓ t := by
      intro t
      refine ⟨⟨⟨0, (ZMod 127 ∙ v t).zero_mem⟩, ?_⟩, (ZMod 127 ∙ v t).zero_mem⟩
      rw [Submodule.toAffineSubspace_direction, finrank_span_singleton (hv_ne t)]
    have hℓ_inj : Function.Injective ℓ := by
      intro t₁ t₂ hEq
      have hmem : v t₁ ∈ (ℓ t₂ : Set (Fin 3 → ZMod 127)) := by
        rw [← hEq]
        exact Submodule.mem_span_singleton_self (v t₁)
      change v t₁ ∈ (ZMod 127 ∙ v t₂) at hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hc0 : c = 1 := by
        have h0 := congrFun hc 0
        simpa [v] using h0
      have hc1 : (t₂.val : ZMod 127) = (t₁.val : ZMod 127) := by
        have h1 := congrFun hc 1
        simpa [v, hc0] using h1
      have hval : t₁.val = t₂.val := by
        have hlt₁ : t₁.val < 127 := lt_trans t₁.isLt (by omega)
        have hlt₂ : t₂.val < 127 := lt_trans t₂.isLt (by omega)
        have hv := congrArg ZMod.val hc1.symm
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact Fin.ext hval
    let L₀ : Set (AffineSubspace (ZMod 127) (Fin 3 → ZMod 127)) := Set.range ℓ
    have hL₀_ne : L₀.Nonempty := ⟨ℓ 0, ⟨0, rfl⟩⟩
    have hL₀_card : L₀.ncard = 31 := by
      rw [Set.ncard_range_of_injective hℓ_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hL₀_lines :
        ∀ l ∈ L₀, IsAffineLine (ZMod 127) l ∧ (0 : Fin 3 → ZMod 127) ∈ l := by
      rintro _ ⟨t, rfl⟩
      exact hℓ_line t
    obtain ⟨hrad, -, hE_card_formula⟩ :=
      radialProj_biUnion_isAffineLine_through hL₀_ne hL₀_lines
    refine ⟨⋃ l ∈ L₀, (l : Set (Fin 3 → ZMod 127)), ?_, ?_⟩
    · rw [hrad, hL₀_card]
    · rw [hE_card_formula, hL₀_card, ZMod.card]
  obtain ⟨E, hrad0, hE_card⟩ := hexE
  have hE_low : 30 * Fintype.card (ZMod 127) ^ 1 ≤ E.ncard := by
    rw [ZMod.card, hE_card]
    norm_num
  have hE_high : E.ncard ≤ Fintype.card (ZMod 127) ^ (1 + 1) := by
    rw [ZMod.card, hE_card]
    norm_num
  have hM : (31 : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 127) : ℝ) ^ 1 := by
    rw [ZMod.card]
    norm_num
  have h0_mem :
      (0 : Fin 3 → ZMod 127) ∈
        {y : Fin 3 → ZMod 127 |
          (radialProj (ZMod 127) y E).ncard ≤ 31} := by
    rw [Set.mem_ofPred_eq, hrad0]
  have hT_nonempty :
      1 ≤ {y : Fin 3 → ZMod 127 |
          (radialProj (ZMod 127) y E).ncard ≤ 31}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, h0_mem⟩
  have hupp :=
    ncard_radialProj_le_nat_lt_three_hundred_fin (n := 3) (k := 1) (by omega) E
      hE_low hE_high (M := 31) (by omega) hM
  exact ⟨E, hE_card, hE_low, hE_high, hM, h0_mem, hT_nonempty, hupp⟩

/-- Concrete non-vacuity witness for the $k = 0$ boundary case on `Fin 2 → ZMod 31` ($n = 2$,
$k = 0$, $q = 31$, real threshold $M = 4^{-1}$): the horizontal coordinate line $E$ of cardinality
$|E| = 31$ satisfies all hypotheses of `ncard_radialProj_le_lt_three_hundred_fin` simultaneously
($0 < 2$, $30 \cdot 31^0 \le |E| \le 31^1$, $0 < 4^{-1}$, and $4^{-1} \le 4^{-1} \cdot 31^0$)
together with its strict upper bound. -/
theorem exists_zmod31_k_zero_fullDimLargeESC_witness :
    ∃ E : Set (Fin 2 → ZMod 31),
      E.ncard = 31 ∧
      30 * Fintype.card (ZMod 31) ^ 0 ≤ E.ncard ∧
      E.ncard ≤ Fintype.card (ZMod 31) ^ (0 + 1) ∧
      (4⁻¹ : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 31) : ℝ) ^ 0 ∧
      ({y : Fin 2 → ZMod 31 |
          ((radialProj (ZMod 31) y E).ncard : ℝ) ≤ 4⁻¹}.ncard : ℝ) <
        300 * (Fintype.card (ZMod 31) : ℝ) ^ 0 * 4⁻¹ * (E.ncard : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  let f : ZMod 31 → (Fin 2 → ZMod 31) := fun x i ↦ if i = 0 then x else 0
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [f] using h0
  let E : Set (Fin 2 → ZMod 31) := Set.range f
  have hE_card : E.ncard = 31 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, ZMod.card]
  have hE_low : 30 * Fintype.card (ZMod 31) ^ 0 ≤ E.ncard := by
    rw [hE_card]
    norm_num
  have hE_high : E.ncard ≤ Fintype.card (ZMod 31) ^ (0 + 1) := by
    rw [ZMod.card, hE_card]
    norm_num
  have hM : (4⁻¹ : ℝ) ≤ 4⁻¹ * (Fintype.card (ZMod 31) : ℝ) ^ 0 := by
    norm_num
  have hupp :=
    ncard_radialProj_le_lt_three_hundred_fin (n := 2) (k := 0) (by omega) E
      hE_low hE_high (M := 4⁻¹) (by norm_num) hM
  exact ⟨E, hE_card, hE_low, hE_high, hM, hupp⟩

/-- Concrete intended-domain non-vacuity witness for **Theorem 1.3** (pinned directions) on
`Fin 3 → ZMod 127` ($d = 3$, $k = 1$, $q = 127$): there exists $E \subseteq \mathbb{F}_{127}^3$
with $|E| = 3907 > 30 \cdot 127^1$ and a pinned point $y \in E$ satisfying
$|\pi^y(E)| \ge 127 / 4$. -/
theorem exists_zmod127_pinned_directions_witness :
    ∃ E : Set (Fin 3 → ZMod 127),
      E.ncard = 3907 ∧
      30 * Fintype.card (ZMod 127) ^ 1 < E.ncard ∧
      ∃ y ∈ E, (Fintype.card (ZMod 127) : ℝ) ^ 1 / 4 ≤
        ((radialProj (ZMod 127) y E).ncard : ℝ) := by
  have : Fact (Nat.Prime 127) := ⟨by decide⟩
  obtain ⟨E, hcard, -, -, -, -, -, -⟩ := exists_zmod127_fullDimLargeESC_witness
  have hgt : 30 * Fintype.card (ZMod 127) ^ 1 < E.ncard := by
    rw [ZMod.card, hcard]
    norm_num
  exact ⟨E, hcard, hgt, exists_mem_ncard_radialProj_ge_div_four (by omega) (by omega) E hgt⟩

end NonVacuityWitnesses

end Papers.arxiv_2311_05127
