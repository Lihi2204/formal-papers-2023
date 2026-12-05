module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.Section4Propositions
public import Papers.arxiv_2304_06290.SmallAndOddCases

/-!
# Main Theorem: Minimal Spectral Radius with Independence Number $\lceil n/2 \rceil - 1$

This module assembles the final classification of spectral-radius minimizers in
$\mathbb{G}_{n, \lceil n/2 \rceil - 1}$ for $n \ge 7$ from Jinwon Choi and Jooyeon Park,
*The minimal spectral radius with given independence number* (`arXiv:2304.06290`), under standard
Lean axioms.

## Main declarations

* `isInG_dumbbellBicyclic_mod0`, `isMinimizerInG_of_mod_six_eq_zero`: for $n \ge 7$ with
  $n \equiv 0 \pmod 6$ and $k = \lceil n/3 \rceil$, the unique minimizer in
  $\mathbb{G}_{n, \lceil n/2 \rceil - 1}$ is $B(k + 1, k - 1, k + 1)$.
* `isInG_dumbbellBicyclic_mod4`, `isMinimizerInG_of_mod_six_eq_four`: for $n \ge 7$ with
  $n \equiv 4 \pmod 6$ and $k = \lceil n/3 \rceil$, the unique minimizer in
  $\mathbb{G}_{n, \lceil n/2 \rceil - 1}$ is $B(k - 1, k + 1, k - 1)$.
* `main_theorem`: full four-case characterization for all $n \ge 7$ (odd $n$, and
  $n \equiv 0, 2, 4 \pmod 6$).

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`):

* Theorem 1.1 (`\label{mainthm}`, lines 66–76) and its assembly at the end of Section 4 (line 645):
  `isMinimizerInG_of_mod_six_eq_zero`, `isMinimizerInG_of_mod_six_eq_four`, `main_theorem`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Helper Lemmas on Membership and Theta Parameter Normalization -/

section Helpers

private lemma exists_normalized_thetaBicyclic_of_contains {V : Type*} {G : SimpleGraph V}
    {m p q : ℕ} (hval : IsValidThetaParams m p q)
    (hsub : ContainsSubgraph G (thetaBicyclic m p q)) :
    ∃ m' p' q', 2 ≤ m' ∧ 1 ≤ p' ∧ 2 ≤ q' ∧ ContainsSubgraph G (thetaBicyclic m' p' q') := by
  rw [isValidThetaParams_iff] at hval
  by_cases hm : 2 ≤ m
  · by_cases hq : 2 ≤ q
    · exact ⟨m, p, q, hm, hval.2.1, hq, hsub⟩
    · have hq1 : q = 1 := by omega
      have hp2 : 2 ≤ p := by
        by_contra hp2
        exact hval.2.2.2.2 (by omega) hq1
      exact ⟨m, q, p, hm, hval.2.2.1, hp2,
        (iso_containsSubgraph_iff_right (thetaBicyclicSwap23Iso m p q)).mp hsub⟩
  · have hm1 : m = 1 := by omega
    have hp2 : 2 ≤ p := by
      by_contra hp2
      exact (hval.2.2.2.1 hm1).1 (by omega)
    have hq2 : 2 ≤ q := by
      by_contra hq2
      exact (hval.2.2.2.1 hm1).2 (by omega)
    exact ⟨p, m, q, hp2, hval.1, hq2,
      (iso_containsSubgraph_iff_right (thetaBicyclicSwap12Iso m p q)).mp hsub⟩

/-- For `n ≥ 7` with `n ≡ 0 (mod 6)` and `k = ⌈n / 3⌉`, the dumbbell graph
`B(k + 1, k - 1, k + 1)` belongs to `𝔾_{n, ⌈n / 2⌉ - 1}`. -/
theorem isInG_dumbbellBicyclic_mod0 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsInG (dumbbellBicyclic (k + 1) (k - 1) (k + 1)) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k
  obtain ⟨hk_even, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hsum : (k + 1) + (k - 1) + (k + 1) - 1 = n := by omega
  obtain ⟨k0, hk0⟩ := hk_even
  have hk_p1_odd : Odd (k + 1) := ⟨k0, by omega⟩
  have hk_m1_odd : Odd (k - 1) := ⟨k0 - 1, by omega⟩
  rw [isInG_iff]
  refine ⟨connected_dumbbellBicyclic (by omega) (by omega) (by omega), ?_, ?_⟩
  · rw [card_verts_fin2_chain3 (by omega) (by omega) (by omega), hsum]
  · rw [indepNum_dumbbellBicyclic (by omega) (by omega) (by omega), hsum,
      ite_eq_left_iff.mpr fun hno ↦ (hno (Or.inl ⟨hk_p1_odd, hk_m1_odd⟩)).elim]

/-- For `n ≥ 7` with `n ≡ 4 (mod 6)` and `k = ⌈n / 3⌉`, the dumbbell graph
`B(k - 1, k + 1, k - 1)` belongs to `𝔾_{n, ⌈n / 2⌉ - 1}`. -/
theorem isInG_dumbbellBicyclic_mod4 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsInG (dumbbellBicyclic (k - 1) (k + 1) (k - 1)) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k
  obtain ⟨hk_even, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hsum : (k - 1) + (k + 1) + (k - 1) - 1 = n := by omega
  obtain ⟨k0, hk0⟩ := hk_even
  have hk_p1_odd : Odd (k + 1) := ⟨k0, by omega⟩
  have hk_m1_odd : Odd (k - 1) := ⟨k0 - 1, by omega⟩
  rw [isInG_iff]
  refine ⟨connected_dumbbellBicyclic (by omega) (by omega) (by omega), ?_, ?_⟩
  · rw [card_verts_fin2_chain3 (by omega) (by omega) (by omega), hsum]
  · rw [indepNum_dumbbellBicyclic (by omega) (by omega) (by omega), hsum,
      ite_eq_left_iff.mpr fun hno ↦ (hno (Or.inl ⟨hk_m1_odd, hk_p1_odd⟩)).elim]

private lemma not_isInG_theta_mod0_opt1 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0) :
    let k := ⌈(n : ℚ) / 3⌉₊
    ¬ IsInG (thetaBicyclic k (k + 1) k) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k hP
  obtain ⟨hk_even, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hval : IsValidThetaParams k (k + 1) k := by rw [isValidThetaParams_iff]; omega
  have hind := (isInG_iff.mp hP).2.2
  rw [indepNum_thetaBicyclic hval, show k + (k + 1) + k - 1 = n by omega] at hind
  have hnot_odd : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_even
  have hcond : ¬ ((Odd k ∧ Odd (k + 1) ∧ Even k) ∨ (Odd k ∧ Even (k + 1) ∧ Odd k) ∨
      (Even k ∧ Odd (k + 1) ∧ Odd k)) := by tauto
  rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq] at hind
  omega

private lemma not_isInG_theta_mod0_opt2 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0) :
    let k := ⌈(n : ℚ) / 3⌉₊
    ¬ IsInG (thetaBicyclic (k + 1) (k - 1) (k + 1)) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k hP
  obtain ⟨hk_even, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hval : IsValidThetaParams (k + 1) (k - 1) (k + 1) := by
    rw [isValidThetaParams_iff]; omega
  have hind := (isInG_iff.mp hP).2.2
  rw [indepNum_thetaBicyclic hval, show (k + 1) + (k - 1) + (k + 1) - 1 = n by omega] at hind
  obtain ⟨k0, hk0⟩ := hk_even
  have hnot_even_p1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr ⟨k0, by omega⟩
  have hnot_even_m1 : ¬ Even (k - 1) := Nat.not_even_iff_odd.mpr ⟨k0 - 1, by omega⟩
  have hcond : ¬ ((Odd (k + 1) ∧ Odd (k - 1) ∧ Even (k + 1)) ∨
      (Odd (k + 1) ∧ Even (k - 1) ∧ Odd (k + 1)) ∨
      (Even (k + 1) ∧ Odd (k - 1) ∧ Odd (k + 1))) := by tauto
  rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq] at hind
  omega

private lemma not_isInG_theta_mod4_opt1 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4) :
    let k := ⌈(n : ℚ) / 3⌉₊
    ¬ IsInG (thetaBicyclic k (k - 1) k) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k hP
  obtain ⟨hk_even, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hval : IsValidThetaParams k (k - 1) k := by rw [isValidThetaParams_iff]; omega
  have hind := (isInG_iff.mp hP).2.2
  rw [indepNum_thetaBicyclic hval, show k + (k - 1) + k - 1 = n by omega] at hind
  have hnot_odd : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_even
  have hcond : ¬ ((Odd k ∧ Odd (k - 1) ∧ Even k) ∨ (Odd k ∧ Even (k - 1) ∧ Odd k) ∨
      (Even k ∧ Odd (k - 1) ∧ Odd k)) := by tauto
  rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq] at hind
  omega

private lemma not_isInG_theta_mod4_opt2 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4) :
    let k := ⌈(n : ℚ) / 3⌉₊
    ¬ IsInG (thetaBicyclic (k - 1) (k + 1) (k - 1)) n (⌈(n : ℚ) / 2⌉₊ - 1) := by
  intro k hP
  obtain ⟨hk_even, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hval : IsValidThetaParams (k - 1) (k + 1) (k - 1) := by
    rw [isValidThetaParams_iff]; omega
  have hind := (isInG_iff.mp hP).2.2
  rw [indepNum_thetaBicyclic hval, show (k - 1) + (k + 1) + (k - 1) - 1 = n by omega] at hind
  obtain ⟨k0, hk0⟩ := hk_even
  have hnot_even_p1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr ⟨k0, by omega⟩
  have hnot_even_m1 : ¬ Even (k - 1) := Nat.not_even_iff_odd.mpr ⟨k0 - 1, by omega⟩
  have hcond : ¬ ((Odd (k - 1) ∧ Odd (k + 1) ∧ Even (k - 1)) ∨
      (Odd (k - 1) ∧ Even (k + 1) ∧ Odd (k - 1)) ∨
      (Even (k - 1) ∧ Odd (k + 1) ∧ Odd (k - 1))) := by tauto
  rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq] at hind
  omega

end Helpers

/-! ### 2. Unique Minimizers for `n ≡ 0, 4 (mod 6)` -/

section EvenModZeroAndFour

private lemma adjSpectralRadius_dumbbell_le_of_isInG_mod0 {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0)
    (hH : IsInG H n (⌈(n : ℚ) / 2⌉₊ - 1)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ H.adjSpectralRadius ∧
      ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = H.adjSpectralRadius →
        Nonempty (H ≃g dumbbellBicyclic (k + 1) (k - 1) (k + 1))) := by
  intro k
  obtain ⟨hConn, hcard, _⟩ := isInG_iff.mp hH
  by_cases hC : ∃ m q, 3 ≤ m ∧ 3 ≤ q ∧ ContainsSubgraph H (coalescedCycles m q)
  · obtain ⟨m, q, hm, hq, hsub⟩ := hC
    have hlt := adjSpectralRadius_gt_of_contains_coalescedCycles_mod0 hn hmod hcard hm hq hsub
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  · by_cases hP : ∃ m p q, IsValidThetaParams m p q ∧ ContainsSubgraph H (thetaBicyclic m p q)
    · obtain ⟨m, p, q, hval, hsub⟩ := hP
      obtain ⟨m', p', q', hm', hp', hq', hsub'⟩ :=
        exists_normalized_thetaBicyclic_of_contains hval hsub
      have hne1 : ¬ Nonempty (H ≃g thetaBicyclic k (k + 1) k) := by
        rintro ⟨e⟩
        exact not_isInG_theta_mod0_opt1 hn hmod ((iso_isInG_iff e).mp hH)
      have hge := adjSpectralRadius_ge_of_contains_thetaBicyclic_mod0
        hn hmod hConn hcard hm' hp' hq' hsub' hne1
      refine ⟨hge.1, fun heq ↦ ?_⟩
      obtain ⟨e⟩ := hge.2.mp heq
      exact absurd ((iso_isInG_iff e).mp hH) (not_isInG_theta_mod0_opt2 hn hmod)
    · push Not at hC hP
      have hDisj : CyclesMutuallyDisjoint H :=
        cyclesMutuallyDisjoint_of_not_contains_C_and_P hC hP
      have hge := adjSpectralRadius_ge_of_disjoint_cycles_mod0 hn hmod hH hDisj
      exact ⟨hge.1, hge.2.mp⟩

/-- When `n ≥ 7` and `n ≡ 0 (mod 6)`, the unique spectral-radius minimizer in
`𝔾_{n, ⌈n / 2⌉ - 1}` is isomorphic to `B(k + 1, k - 1, k + 1)`, where `k = ⌈n / 3⌉`. -/
theorem isMinimizerInG_of_mod_six_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔
      Nonempty (G ≃g dumbbellBicyclic (k + 1) (k - 1) (k + 1)) := by
  intro k
  have hB_inG := isInG_dumbbellBicyclic_mod0 hn hmod
  have hB_minG : IsMinimizerInG (dumbbellBicyclic (k + 1) (k - 1) (k + 1))
      n (⌈(n : ℚ) / 2⌉₊ - 1) :=
    isMinimizerInG_of_forall hB_inG fun H _ hH ↦
      (adjSpectralRadius_dumbbell_le_of_isInG_mod0 hn hmod hH).1
  constructor
  · intro hmin
    have h := adjSpectralRadius_dumbbell_le_of_isInG_mod0 hn hmod hmin.isInG
    exact h.2 (le_antisymm h.1 (hmin.adjSpectralRadius_le hB_inG))
  · rintro ⟨e⟩
    exact (iso_isMinimizerInG_iff e).mpr hB_minG

private lemma adjSpectralRadius_dumbbell_le_of_isInG_mod4 {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4)
    (hH : IsInG H n (⌈(n : ℚ) / 2⌉₊ - 1)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ H.adjSpectralRadius ∧
      ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = H.adjSpectralRadius →
        Nonempty (H ≃g dumbbellBicyclic (k - 1) (k + 1) (k - 1))) := by
  intro k
  obtain ⟨hConn, hcard, _⟩ := isInG_iff.mp hH
  by_cases hC : ∃ m q, 3 ≤ m ∧ 3 ≤ q ∧ ContainsSubgraph H (coalescedCycles m q)
  · obtain ⟨m, q, hm, hq, hsub⟩ := hC
    have hlt := adjSpectralRadius_gt_of_contains_coalescedCycles_mod4 hn hmod hcard hm hq hsub
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
  · by_cases hP : ∃ m p q, IsValidThetaParams m p q ∧ ContainsSubgraph H (thetaBicyclic m p q)
    · obtain ⟨m, p, q, hval, hsub⟩ := hP
      obtain ⟨m', p', q', hm', hp', hq', hsub'⟩ :=
        exists_normalized_thetaBicyclic_of_contains hval hsub
      have hne1 : ¬ Nonempty (H ≃g thetaBicyclic k (k - 1) k) := by
        rintro ⟨e⟩
        exact not_isInG_theta_mod4_opt1 hn hmod ((iso_isInG_iff e).mp hH)
      have hge := adjSpectralRadius_ge_of_contains_thetaBicyclic_mod4
        hn hmod hConn hcard hm' hp' hq' hsub' hne1
      refine ⟨hge.1, fun heq ↦ ?_⟩
      obtain ⟨e⟩ := hge.2.mp heq
      exact absurd ((iso_isInG_iff e).mp hH) (not_isInG_theta_mod4_opt2 hn hmod)
    · push Not at hC hP
      have hDisj : CyclesMutuallyDisjoint H :=
        cyclesMutuallyDisjoint_of_not_contains_C_and_P hC hP
      have hge := adjSpectralRadius_ge_of_disjoint_cycles_mod4 hn hmod hH hDisj
      exact ⟨hge.1, hge.2.mp⟩

/-- When `n ≥ 7` and `n ≡ 4 (mod 6)`, the unique spectral-radius minimizer in
`𝔾_{n, ⌈n / 2⌉ - 1}` is isomorphic to `B(k - 1, k + 1, k - 1)`, where `k = ⌈n / 3⌉`. -/
theorem isMinimizerInG_of_mod_six_eq_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4) :
    let k := ⌈(n : ℚ) / 3⌉₊
    IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔
      Nonempty (G ≃g dumbbellBicyclic (k - 1) (k + 1) (k - 1)) := by
  intro k
  have hB_inG := isInG_dumbbellBicyclic_mod4 hn hmod
  have hB_minG : IsMinimizerInG (dumbbellBicyclic (k - 1) (k + 1) (k - 1))
      n (⌈(n : ℚ) / 2⌉₊ - 1) :=
    isMinimizerInG_of_forall hB_inG fun H _ hH ↦
      (adjSpectralRadius_dumbbell_le_of_isInG_mod4 hn hmod hH).1
  constructor
  · intro hmin
    have h := adjSpectralRadius_dumbbell_le_of_isInG_mod4 hn hmod hmin.isInG
    exact h.2 (le_antisymm h.1 (hmin.adjSpectralRadius_le hB_inG))
  · rintro ⟨e⟩
    exact (iso_isMinimizerInG_iff e).mpr hB_minG

end EvenModZeroAndFour

/-! ### 3. Main Theorem (Theorem 1.1) -/

section MainResult

/-- For every `n ≥ 7` and `k = ⌈n / 3⌉`, a finite simple graph `G` is a spectral-radius minimizer
in `𝔾_{n, ⌈n / 2⌉ - 1}` if and only if:
- `G ≃g cycleGraph n` when `n` is odd;
- `G ≃g B(k + 1, k - 1, k + 1)` when `n ≡ 0 (mod 6)`;
- `G ≃g B(k, k, k)` when `n ≡ 2 (mod 6)`;
- `G ≃g B(k - 1, k + 1, k - 1)` when `n ≡ 4 (mod 6)`. -/
theorem main_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 7 ≤ n) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (Odd n →
      (IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔ Nonempty (G ≃g cycleGraph n))) ∧
    (n % 6 = 0 →
      (IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔
        Nonempty (G ≃g dumbbellBicyclic (k + 1) (k - 1) (k + 1)))) ∧
    (n % 6 = 2 →
      (IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔
        Nonempty (G ≃g dumbbellBicyclic k k k))) ∧
    (n % 6 = 4 →
      (IsMinimizerInG G n (⌈(n : ℚ) / 2⌉₊ - 1) ↔
        Nonempty (G ≃g dumbbellBicyclic (k - 1) (k + 1) (k - 1)))) :=
  ⟨fun hodd ↦ isMinimizerInG_of_odd (by omega) hodd,
   fun hmod ↦ isMinimizerInG_of_mod_six_eq_zero hn hmod,
   fun hmod ↦ isMinimizerInG_of_mod_six_eq_two hn hmod,
   fun hmod ↦ isMinimizerInG_of_mod_six_eq_four hn hmod⟩

/-- Non-vacuity witness: for every `n ≥ 7`, the class `𝔾_{n, ⌈n / 2⌉ - 1}` admits a minimizer
graph (on `Fin n`, up to isomorphism realized by the explicit extremal graph for each parity and
residue class modulo `6`). -/
theorem exists_isMinimizerInG_of_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (Odd n ∧ IsMinimizerInG (cycleGraph n) n (⌈(n : ℚ) / 2⌉₊ - 1)) ∨
    (n % 6 = 0 ∧ IsMinimizerInG (dumbbellBicyclic (k + 1) (k - 1) (k + 1))
      n (⌈(n : ℚ) / 2⌉₊ - 1)) ∨
    (n % 6 = 2 ∧ IsMinimizerInG (dumbbellBicyclic k k k) n (⌈(n : ℚ) / 2⌉₊ - 1)) ∨
    (n % 6 = 4 ∧ IsMinimizerInG (dumbbellBicyclic (k - 1) (k + 1) (k - 1))
      n (⌈(n : ℚ) / 2⌉₊ - 1)) := by
  intro k
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hmod : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
    rcases hmod with h0 | h2 | h4
    · exact Or.inr (Or.inl ⟨h0,
        (isMinimizerInG_of_mod_six_eq_zero hn h0).mpr ⟨Iso.refl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2,
        (isMinimizerInG_of_mod_six_eq_two hn h2).mpr ⟨Iso.refl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4,
        (isMinimizerInG_of_mod_six_eq_four hn h4).mpr ⟨Iso.refl⟩⟩))
  · exact Or.inl ⟨hodd, (isMinimizerInG_of_odd (by omega) hodd).mpr ⟨Iso.refl⟩⟩

end MainResult

end Papers.arxiv_2304_06290
