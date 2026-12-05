module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import Papers.arxiv_2304_13526.BasicProperties

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Strongly $(t, n)$-Absorbing $\delta$-Semiprimary Hyperideals and $\delta$-$(t, n)$-Zeros

This module formalizes the setwise absorption theorems, free $\delta$-zero criteria, and
annihilation / nilpotency results in the middle part of Section 2 of M. Anbarloei,
"A more general framework than the $\delta$-primary hyperideals" (`arXiv:2304.13526v1`):

1. **Setwise $(2, 2)$-absorption and free $\delta$-$(2, 2)$-zeros (`main.tex:270-291`)**:
   `theorem_2_18` (`main.tex:270-272`), `theorem_2_19` (`main.tex:276-278`), `theorem_2_21`
   (`main.tex:285-287`), and equivalence between $(2, 2)$-absorbing and strongly $(2, 2)$-absorbing
   $\delta$-semiprimary hyperideals (`isStronglyTNAbsorbingDeltaSemiprimary_iff_two_two`).
2. **Repaired general $(t, n)$ setwise absorption (`main.tex:295-318`)**:
   sharp repaired forms at $t = 1$ (`theorem_2_23_repaired_t_one`,
   `theorem_2_25_repaired_t_one`), at $(t, n) = (2, 2)$ (`theorem_2_25_repaired_two_two`), and for
   families of principal hyperideals at arbitrary $(m, n, t)$ (`theorem_2_23_repaired_principal`,
   `theorem_2_25_repaired_principal`).
3. **Annihilation of $\delta$-zeros and nilpotency of non-absorbing weak hyperideals
   (`main.tex:319-403`)**:
   unified perturbation vanishing lemma `finsetProd_ite_eq_zero_of_isDeltaTNZero` yielding
   `theorem_2_26` (`main.tex:319-325`), `theorem_2_27` (`main.tex:347-349`), `theorem_2_29`
   (`main.tex:366-369`), `theorem_2_30` (`main.tex:381-383`), `corollary_2_31` (`main.tex:389-391`),
   `corollary_2_32_repaired` (`main.tex:392-394`), and `theorem_2_33` (`main.tex:396-398`), together
   with concrete witnesses for `IsDelta22Zero`, `IsDeltaTNZero`, `IsFreeDelta22Zero`,
   `IsFreeDeltaTNZero`, `IsStronglyTNAbsorbingDeltaSemiprimary`, and
   `IsStronglyWeaklyTNAbsorbingDeltaSemiprimary`.

## Main declarations

- `Papers.arxiv_2304_13526.theorem_2_18`, `Papers.arxiv_2304_13526.theorem_2_19`,
  `Papers.arxiv_2304_13526.theorem_2_21`
- `Papers.arxiv_2304_13526.theorem_2_23_repaired_t_one`,
  `Papers.arxiv_2304_13526.theorem_2_23_repaired_principal`
- `Papers.arxiv_2304_13526.theorem_2_25_repaired_t_one`,
  `Papers.arxiv_2304_13526.theorem_2_25_repaired_two_two`,
  `Papers.arxiv_2304_13526.theorem_2_25_repaired_principal`
- `Papers.arxiv_2304_13526.theorem_2_26`, `Papers.arxiv_2304_13526.theorem_2_27`,
  `Papers.arxiv_2304_13526.theorem_2_29`, `Papers.arxiv_2304_13526.theorem_2_30`
- `Papers.arxiv_2304_13526.corollary_2_31`,
  `Papers.arxiv_2304_13526.corollary_2_32_repaired`,
  `Papers.arxiv_2304_13526.theorem_2_33`

## Formalization Notes

- At `main.tex:295-297`, the conclusion that a $(t - 1)n - t + 2$-subproduct *including at least
  one $Q_i$* lies in $\delta(Q)$ omits the hypothesis that no $Q_i$-free subproduct already lies in
  $\delta(Q)$, and for $t \ge 3$ in characteristic $2$ both `main.tex:295-297` and
  `main.tex:313-315` fail because an $\mathbb{F}_2$-vector space of dimension $\ge 2$ is covered by
  three proper subspaces (`Counterexamples.counterexample_theorem_2_23_missing_free_subprod`,
  `Counterexamples.counterexample_theorem_2_23_char_two`,
  `Counterexamples.counterexample_theorem_2_25`).
- At `main.tex:392-394`, `Q = ⊥` in a reduced non-domain such as $(\mathbb{Z}/2\mathbb{Z})^3$ is
  weakly $(2, 2)$-absorbing $\delta_0$-semiprimary without being $(2, 2)$-absorbing
  (`Counterexamples.counterexample_corollary_2_32`); adding `Q ≠ ⊥` yields
  `corollary_2_32_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2304_13526

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring

/-! ### Section 1: Setwise $(2, 2)$-Absorption and Free $\delta$-$(2, 2)$-Zeros -/

section TwoTwoSetwise
variable {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G]

private lemma exists_eq_univ_erase_of_card_two {s : Finset (Fin 3)} (hcard : s.card = 2) :
    ∃ k : Fin 3, s = Finset.univ.erase k := by
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp [hcard]
  rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  ext j
  have hj : j ∈ Finset.univ \ s ↔ j = k := by rw [hk, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
  simp [Finset.mem_erase, not_iff_comm.mp hj]

/-- If `Q` is weakly $(2, 2)$-absorbing $\delta$-semiprimary, `binMul (binMul u v) w ∈ Q`, and
`(u, v, w)` is not a $\delta$-$(2, 2)$-zero of `Q`, then one of `binMul u v`, `binMul v w`,
`binMul u w` lies in `δ Q`. -/
theorem mem_pair_of_not_isDelta22Zero {δ : HyperidealExpansion m 2 G} {Q : Hyperideal m 2 G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q) {u v w : G}
    (hmem : binMul (m := m) (n := 2) (binMul (m := m) (n := 2) u v) w ∈ Q)
    (hnot : ¬ IsDelta22Zero δ Q u v w) :
    binMul (m := m) (n := 2) u v ∈ δ Q ∨
      binMul (m := m) (n := 2) v w ∈ δ Q ∨
      binMul (m := m) (n := 2) u w ∈ δ Q := by
  by_cases h0 : binMul (m := m) (n := 2) (binMul (m := m) (n := 2) u v) w = 0
  · rw [isDelta22Zero_iff_binMul] at hnot
    by_contra hnone
    push Not at hnone
    exact hnot ⟨h0, hnone.1, hnone.2.1, hnone.2.2⟩
  · have hg0 : gIter (m := m) (n := 2) 2 ![u, v, w] ≠ 0 := by
      rwa [gIter_two_two_eq_binMul]
    have hgQ : gIter (m := m) (n := 2) 2 ![u, v, w] ∈ Q := by
      rwa [gIter_two_two_eq_binMul]
    rcases (isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2 ![u, v, w]
        (by rwa [← gIter_eq_finsetProd]) (by rwa [← gIter_eq_finsetProd]) with ⟨s, hcard, hs⟩
    rcases exists_eq_univ_erase_of_card_two hcard with ⟨k, rfl⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl
    · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 0) ![u, v, w] =
          binMul (m := m) (n := 2) v w := by
        have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
        rw [this, finsetProd_insert (by decide), finsetProd_singleton]
        rfl
      exact Or.inr (Or.inl (hp ▸ hs))
    · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 1) ![u, v, w] =
          binMul (m := m) (n := 2) u w := by
        have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
        rw [this, finsetProd_insert (by decide), finsetProd_singleton]
        rfl
      exact Or.inr (Or.inr (hp ▸ hs))
    · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 2) ![u, v, w] =
          binMul (m := m) (n := 2) u v := by
        have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
        rw [this, finsetProd_insert (by decide), finsetProd_singleton]
        rfl
      exact Or.inl (hp ▸ hs)

/-- Setwise absorption for one hyperideal and two elements in a commutative Krasner
$(m, 2)$-hyperring: if `Q` is weakly $(2, 2)$-absorbing $\delta$-semiprimary,
`gIterSet 2 ![Q₁, {x}, {y}] ⊆ Q`, no `(q, x, y)` (`q ∈ Q₁`) is a $\delta$-$(2, 2)$-zero of `Q`, and
`hmul m ![x, y] ∉ δ Q`, then `hmulSet ![Q₁, {x}] ⊆ δ Q` or `hmulSet ![Q₁, {y}] ⊆ δ Q`. -/
theorem theorem_2_18 {δ : HyperidealExpansion m 2 G} {Q Q₁ : Hyperideal m 2 G} {x y : G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (hsub : gIterSet (m := m) (n := 2) 2 ![(Q₁ : Set G), {x}, {y}] ⊆ (Q : Set G))
    (hfree : ∀ q ∈ Q₁, ¬ IsDelta22Zero δ Q q x y)
    (hxy : KrasnerMNHyperring.hmul m ![x, y] ∉ δ Q) :
    hmulSet (m := m) ![(Q₁ : Set G), {x}] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₁ : Set G), {y}] ⊆ (δ Q : Set G) := by
  rw [hmul_two_eq_binMul] at hxy
  have hmemQ : ∀ q ∈ Q₁, binMul (m := m) (n := 2) (binMul (m := m) (n := 2) q x) y ∈ Q := by
    intro q hq
    rw [← gIter_two_two_eq_binMul]
    refine hsub (mem_gIterSet.mpr ⟨![q, x, y], ?_, rfl⟩)
    intro i; fin_cases i <;> simp [hq]
  by_contra hnot
  push Not at hnot
  rcases Set.not_subset.mp hnot.1 with ⟨z₁, hz₁, hnot₁⟩
  rcases mem_hmulSet.mp hz₁ with ⟨a₁, ha₁, rfl⟩
  rcases Set.not_subset.mp hnot.2 with ⟨z₂, hz₂, hnot₂⟩
  rcases mem_hmulSet.mp hz₂ with ⟨a₂, ha₂, rfl⟩
  have hq₁ : a₁ 0 ∈ Q₁ := ha₁ 0
  have hx₁ : a₁ 1 = x := Set.mem_singleton_iff.mp (ha₁ 1)
  have hq₂ : a₂ 0 ∈ Q₁ := ha₂ 0
  have hy₂ : a₂ 1 = y := Set.mem_singleton_iff.mp (ha₂ 1)
  have ha₁_eq : a₁ = ![a₁ 0, x] := by funext k; fin_cases k <;> simp [hx₁]
  have ha₂_eq : a₂ = ![a₂ 0, y] := by funext k; fin_cases k <;> simp [hy₂]
  rw [ha₁_eq, hmul_two_eq_binMul] at hnot₁
  rw [ha₂_eq, hmul_two_eq_binMul] at hnot₂
  set q₁ := a₁ 0
  set q₂ := a₂ 0
  have hq₁y : binMul (m := m) (n := 2) q₁ y ∈ δ Q := by
    rcases mem_pair_of_not_isDelta22Zero hQ (hmemQ q₁ hq₁) (hfree q₁ hq₁) with h | h | h
    · exact (hnot₁ h).elim
    · exact (hxy h).elim
    · exact h
  have hq₂x : binMul (m := m) (n := 2) q₂ x ∈ δ Q := by
    rcases mem_pair_of_not_isDelta22Zero hQ (hmemQ q₂ hq₂) (hfree q₂ hq₂) with h | h | h
    · exact h
    · exact (hxy h).elim
    · exact (hnot₂ h).elim
  rcases binAdd_nonempty (m := m) q₁ q₂ with ⟨z, hz_bin⟩
  have hzQ₁ : z ∈ Q₁ := Q₁.binAdd_mem hq₁ hq₂ hz_bin
  rcases mem_pair_of_not_isDelta22Zero hQ (hmemQ z hzQ₁) (hfree z hzQ₁) with hzx | hxy' | hzy
  · have hmem_add : binMul (m := m) (n := 2) z x ∈
        binAdd (m := m) (binMul (m := m) (n := 2) q₁ x) (binMul (m := m) (n := 2) q₂ x) := by
      rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
    exact hnot₁ ((δ Q).mem_of_binAdd_mem_left hmem_add hzx hq₂x)
  · exact hxy hxy'
  · have hmem_add : binMul (m := m) (n := 2) z y ∈
        binAdd (m := m) (binMul (m := m) (n := 2) q₁ y) (binMul (m := m) (n := 2) q₂ y) := by
      rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
    exact hnot₂ ((δ Q).mem_of_binAdd_mem_right hmem_add hzy hq₁y)

/-- Elementwise-reformulated helper for `hmulSet ![S₁, S₂] ⊆ I` in arity `n = 2`. -/
private lemma hmulSet_two_subset_iff {S₁ S₂ : Set G} {I : Hyperideal m 2 G} :
    hmulSet (m := m) ![S₁, S₂] ⊆ (I : Set G) ↔
      ∀ u ∈ S₁, ∀ v ∈ S₂, binMul (m := m) (n := 2) u v ∈ I := by
  constructor
  · intro h u hu v hv
    rw [← hmul_two_eq_binMul]
    refine h (mem_hmulSet.mpr ⟨![u, v], ?_, rfl⟩)
    intro i; fin_cases i <;> simp [hu, hv]
  · intro h z hz
    rcases mem_hmulSet.mp hz with ⟨a, ha, rfl⟩
    have ha_eq : a = ![a 0, a 1] := by funext k; fin_cases k <;> rfl
    rw [ha_eq, hmul_two_eq_binMul]
    exact h (a 0) (ha 0) (a 1) (ha 1)

/-- Symmetry of `IsDelta22Zero` in its first two arguments. -/
private lemma isDelta22Zero_swap12 {δ : HyperidealExpansion m 2 G} {Q : Hyperideal m 2 G}
    {x y z : G} : IsDelta22Zero δ Q x y z ↔ IsDelta22Zero δ Q y x z := by
  simp only [isDelta22Zero_iff_binMul, binMul_comm x y]
  tauto

/-- Setwise absorption for two hyperideals and one element in a commutative Krasner
$(m, 2)$-hyperring: if `Q` is weakly $(2, 2)$-absorbing $\delta$-semiprimary,
`gIterSet 2 ![Q₁, Q₂, {x}] ⊆ Q`, and no `(q₁, q₂, x)` (`q₁ ∈ Q₁, q₂ ∈ Q₂`) is a
$\delta$-$(2, 2)$-zero of `Q`, then `hmulSet ![Q₁, {x}] ⊆ δ Q` or `hmulSet ![Q₂, {x}] ⊆ δ Q` or
`hmulSet ![Q₁, Q₂] ⊆ δ Q`. -/
theorem theorem_2_19 {δ : HyperidealExpansion m 2 G} {Q Q₁ Q₂ : Hyperideal m 2 G} {x : G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (hsub : gIterSet (m := m) (n := 2) 2 ![(Q₁ : Set G), (Q₂ : Set G), {x}] ⊆ (Q : Set G))
    (hfree : ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, ¬ IsDelta22Zero δ Q q₁ q₂ x) :
    hmulSet (m := m) ![(Q₁ : Set G), {x}] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₂ : Set G), {x}] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₁ : Set G), (Q₂ : Set G)] ⊆ (δ Q : Set G) := by
  simp only [hmulSet_two_subset_iff, Set.mem_singleton_iff, forall_eq]
  have hQ₂_step : ∀ q ∈ Q₁, binMul (m := m) (n := 2) q x ∉ δ Q →
      (∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) q₂ x ∈ δ Q) ∨
      (∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) q q₂ ∈ δ Q) := by
    intro q hq hqx
    have hsub_q : gIterSet (m := m) (n := 2) 2 ![(Q₂ : Set G), {q}, {x}] ⊆ (Q : Set G) := by
      intro w hw
      rcases mem_gIterSet.mp hw with ⟨a, ha, rfl⟩
      have h0 : a 0 ∈ Q₂ := ha 0
      have h1 : a 1 = q := Set.mem_singleton_iff.mp (ha 1)
      have h2 : a 2 = x := Set.mem_singleton_iff.mp (ha 2)
      have ha_eq : a = ![a 0, q, x] := by funext k; fin_cases k <;> simp [h1, h2]
      rw [ha_eq, gIter_two_two_eq_binMul, binMul_comm (a 0) q, ← gIter_two_two_eq_binMul]
      refine hsub (mem_gIterSet.mpr ⟨![q, a 0, x], ?_, rfl⟩)
      intro i; fin_cases i <;> simp [hq, h0]
    have hfree_q : ∀ q₂ ∈ Q₂, ¬ IsDelta22Zero δ Q q₂ q x :=
      fun q₂ hq₂ h0 ↦ hfree q hq q₂ hq₂ (isDelta22Zero_swap12.mp h0)
    have hdisj := theorem_2_18 hQ hsub_q hfree_q (by rwa [hmul_two_eq_binMul])
    simp only [hmulSet_two_subset_iff, Set.mem_singleton_iff, forall_eq, SetLike.mem_coe] at hdisj
    rcases hdisj with h1 | h2
    · exact Or.inr fun q₂ hq₂ ↦ by rw [binMul_comm]; exact h1 q₂ hq₂
    · exact Or.inl h2
  simp only [SetLike.mem_coe]
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnot₁x, hrest⟩
  rcases not_or.mp hrest with ⟨hnot₂x, hnot₁₂⟩
  push Not at hnot₁x hnot₁₂
  rcases hnot₁x with ⟨q, hq, hqx⟩
  rcases hnot₁₂ with ⟨q₁, hq₁, q₂₀, hq₂₀, hq₁q₂₀⟩
  have hqQ₂ : ∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) q q₂ ∈ δ Q := by
    rcases hQ₂_step q hq hqx with h | h
    · exact (hnot₂x h).elim
    · exact h
  have hq₁x : binMul (m := m) (n := 2) q₁ x ∈ δ Q := by
    by_contra hq₁x_not
    rcases hQ₂_step q₁ hq₁ hq₁x_not with h | h
    · exact hnot₂x h
    · exact hq₁q₂₀ (h q₂₀ hq₂₀)
  rcases binAdd_nonempty (m := m) q q₁ with ⟨z, hz_bin⟩
  have hzQ₁ : z ∈ Q₁ := Q₁.binAdd_mem hq hq₁ hz_bin
  have hzx_not : binMul (m := m) (n := 2) z x ∉ δ Q := by
    intro hzx
    have hmem_add : binMul (m := m) (n := 2) z x ∈
        binAdd (m := m) (binMul (m := m) (n := 2) q x) (binMul (m := m) (n := 2) q₁ x) := by
      rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
    exact hqx ((δ Q).mem_of_binAdd_mem_left hmem_add hzx hq₁x)
  have hzQ₂ : ∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) z q₂ ∈ δ Q := by
    rcases hQ₂_step z hzQ₁ hzx_not with h | h
    · exact (hnot₂x h).elim
    · exact h
  have hmem_q₂₀ : binMul (m := m) (n := 2) z q₂₀ ∈
      binAdd (m := m) (binMul (m := m) (n := 2) q q₂₀) (binMul (m := m) (n := 2) q₁ q₂₀) := by
    rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
  exact hq₁q₂₀ ((δ Q).mem_of_binAdd_mem_right hmem_q₂₀ (hzQ₂ q₂₀ hq₂₀) (hqQ₂ q₂₀ hq₂₀))

/-- Unconditional three-hyperideal absorption in a commutative Krasner $(m, 2)$-hyperring: if `Q` is
weakly $(2, 2)$-absorbing $\delta$-semiprimary, `gIterSet 2 ![Q₁, Q₂, Q₃] ⊆ Q`, and `Q` is a free
$\delta$-$(2, 2)$-zero with respect to `(Q₁, Q₂, Q₃)`, then `hmulSet ![Q₁, Q₂] ⊆ δ Q` or
`hmulSet ![Q₂, Q₃] ⊆ δ Q` or `hmulSet ![Q₁, Q₃] ⊆ δ Q`. -/
theorem theorem_2_21_unconditional {δ : HyperidealExpansion m 2 G}
    {Q Q₁ Q₂ Q₃ : Hyperideal m 2 G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (hsub : gIterSet (m := m) (n := 2) 2 ![(Q₁ : Set G), (Q₂ : Set G), (Q₃ : Set G)] ⊆ (Q : Set G))
    (hfree : IsFreeDelta22Zero δ Q Q₁ Q₂ Q₃) :
    hmulSet (m := m) ![(Q₁ : Set G), (Q₂ : Set G)] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₂ : Set G), (Q₃ : Set G)] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₁ : Set G), (Q₃ : Set G)] ⊆ (δ Q : Set G) := by
  simp only [hmulSet_two_subset_iff, SetLike.mem_coe]
  have hstep : ∀ x ∈ Q₁,
      (∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) q₂ x ∈ δ Q) ∨
      (∀ q₃ ∈ Q₃, binMul (m := m) (n := 2) q₃ x ∈ δ Q) ∨
      (∀ q₂ ∈ Q₂, ∀ q₃ ∈ Q₃, binMul (m := m) (n := 2) q₂ q₃ ∈ δ Q) := by
    intro x hx
    have hsub_x :
        gIterSet (m := m) (n := 2) 2 ![(Q₂ : Set G), (Q₃ : Set G), {x}] ⊆ (Q : Set G) := by
      intro w hw
      rcases mem_gIterSet.mp hw with ⟨a, ha, rfl⟩
      have h0 : a 0 ∈ Q₂ := ha 0
      have h1 : a 1 ∈ Q₃ := ha 1
      have h2 : a 2 = x := Set.mem_singleton_iff.mp (ha 2)
      have ha_eq : a = ![a 0, a 1, x] := by funext k; fin_cases k <;> simp [h2]
      have hperm : gIter (m := m) (n := 2) 2 ![a 0, a 1, x] =
          gIter (m := m) (n := 2) 2 ![x, a 0, a 1] := by
        simp only [gIter_two_two_eq_binMul]
        rw [binMul_comm _ x, binMul_assoc]
      rw [ha_eq, hperm]
      refine hsub (mem_gIterSet.mpr ⟨![x, a 0, a 1], ?_, rfl⟩)
      intro i; fin_cases i <;> simp [hx, h0, h1]
    have hfree_x : ∀ q₂ ∈ Q₂, ∀ q₃ ∈ Q₃, ¬ IsDelta22Zero δ Q q₂ q₃ x := by
      intro q₂ hq₂ q₃ hq₃ h0
      apply hfree x hx q₂ hq₂ q₃ hq₃
      rw [isDelta22Zero_iff_binMul] at h0 ⊢
      rcases h0 with ⟨hprod, h23, h3x, h2x⟩
      refine ⟨?_, ?_, h23, ?_⟩
      · rw [binMul_assoc, binMul_comm, hprod]
      · rwa [binMul_comm]
      · rwa [binMul_comm]
    have hdisj := theorem_2_19 hQ hsub_x hfree_x
    simpa only [hmulSet_two_subset_iff, Set.mem_singleton_iff, forall_eq, SetLike.mem_coe]
      using hdisj
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnot₁₂, hrest⟩
  rcases not_or.mp hrest with ⟨hnot₂₃, hnot₁₃⟩
  push Not at hnot₁₂ hnot₁₃
  rcases hnot₁₂ with ⟨q, hq, q₂₀, hq₂₀, hqq₂₀⟩
  rcases hnot₁₃ with ⟨q₁, hq₁, q₃₀, hq₃₀, hq₁q₃₀⟩
  have hqQ₃ : ∀ q₃ ∈ Q₃, binMul (m := m) (n := 2) q q₃ ∈ δ Q := by
    rcases hstep q hq with h | h | h
    · exact (hqq₂₀ (by rw [binMul_comm]; exact h q₂₀ hq₂₀)).elim
    · exact fun q₃ hq₃ ↦ by rw [binMul_comm]; exact h q₃ hq₃
    · exact (hnot₂₃ h).elim
  have hq₁Q₂ : ∀ q₂ ∈ Q₂, binMul (m := m) (n := 2) q₁ q₂ ∈ δ Q := by
    rcases hstep q₁ hq₁ with h | h | h
    · exact fun q₂ hq₂ ↦ by rw [binMul_comm]; exact h q₂ hq₂
    · exact (hq₁q₃₀ (by rw [binMul_comm]; exact h q₃₀ hq₃₀)).elim
    · exact (hnot₂₃ h).elim
  rcases binAdd_nonempty (m := m) q q₁ with ⟨z, hz_bin⟩
  have hzQ₁ : z ∈ Q₁ := Q₁.binAdd_mem hq hq₁ hz_bin
  rcases hstep z hzQ₁ with hz₂ | hz₃ | h₂₃
  · have hzx : binMul (m := m) (n := 2) z q₂₀ ∈ δ Q := by
      rw [binMul_comm]; exact hz₂ q₂₀ hq₂₀
    have hmem_add : binMul (m := m) (n := 2) z q₂₀ ∈
        binAdd (m := m) (binMul (m := m) (n := 2) q q₂₀) (binMul (m := m) (n := 2) q₁ q₂₀) := by
      rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
    exact hqq₂₀ ((δ Q).mem_of_binAdd_mem_left hmem_add hzx (hq₁Q₂ q₂₀ hq₂₀))
  · have hzx : binMul (m := m) (n := 2) z q₃₀ ∈ δ Q := by
      rw [binMul_comm]; exact hz₃ q₃₀ hq₃₀
    have hmem_add : binMul (m := m) (n := 2) z q₃₀ ∈
        binAdd (m := m) (binMul (m := m) (n := 2) q q₃₀) (binMul (m := m) (n := 2) q₁ q₃₀) := by
      rw [← image_binMul_right_binAdd]; exact ⟨z, hz_bin, rfl⟩
    exact hq₁q₃₀ ((δ Q).mem_of_binAdd_mem_right hmem_add hzx (hqQ₃ q₃₀ hq₃₀))
  · exact hnot₂₃ h₂₃

/-- Three-hyperideal absorption under `gIterSet 2 ![Q₁, Q₂, Q₃] ≠ {0}` and `IsFreeDelta22Zero`. -/
theorem theorem_2_21 {δ : HyperidealExpansion m 2 G} {Q Q₁ Q₂ Q₃ : Hyperideal m 2 G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (_hne : gIterSet (m := m) (n := 2) 2 ![(Q₁ : Set G), (Q₂ : Set G), (Q₃ : Set G)] ≠ {(0 : G)})
    (hsub : gIterSet (m := m) (n := 2) 2 ![(Q₁ : Set G), (Q₂ : Set G), (Q₃ : Set G)] ⊆ (Q : Set G))
    (hfree : IsFreeDelta22Zero δ Q Q₁ Q₂ Q₃) :
    hmulSet (m := m) ![(Q₁ : Set G), (Q₂ : Set G)] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₂ : Set G), (Q₃ : Set G)] ⊆ (δ Q : Set G) ∨
      hmulSet (m := m) ![(Q₁ : Set G), (Q₃ : Set G)] ⊆ (δ Q : Set G) :=
  theorem_2_21_unconditional hQ hsub hfree

/-- Multiplicative distributivity of `finsetProd` over `binMul`. -/
private lemma finsetProd_binMul_eq {m n : ℕ} {H : Type*} [CommKrasnerMNHyperring m n H]
    {ι : Type*} (s : Finset ι) (f g : ι → H) :
    finsetProd (m := m) (n := n) s (fun j ↦ binMul (m := m) (n := n) (f j) (g j)) =
      binMul (m := m) (n := n) (finsetProd (m := m) (n := n) s f)
        (finsetProd (m := m) (n := n) s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [finsetProd_insert hx, finsetProd_insert hx, finsetProd_insert hx, ih,
      binMul_assoc, ← binMul_assoc (g x), binMul_comm (g x), binMul_assoc, ← binMul_assoc]

/-- In any commutative Krasner $(m, 2)$-hyperring, $(2, 2)$-absorbing $\delta$-semiprimary and
strongly $(2, 2)$-absorbing $\delta$-semiprimary hyperideals coincide. -/
theorem isStronglyTNAbsorbingDeltaSemiprimary_iff_two_two {δ : HyperidealExpansion m 2 G}
    {Q : Hyperideal m 2 G} :
    IsStronglyTNAbsorbingDeltaSemiprimary δ 2 Q ↔ IsTNAbsorbingDeltaSemiprimary δ 2 Q := by
  constructor
  · rintro ⟨_, _, hne, hstrong⟩
    refine ⟨by decide, by decide, hne, fun a ha ↦ ?_⟩
    let Qs : Fin 3 → Hyperideal m 2 G := fun i ↦ Hyperideal.spanSingleton (a i)
    have hsub : gIterSet (m := m) (n := 2) 2 (fun i ↦ (Qs i : Set G)) ⊆ (Q : Set G) := by
      intro w hw
      rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
      have hmult : ∀ i : Fin 3, ∃ r : G, b i = binMul (m := m) (n := 2) r (a i) := by
        intro i
        rcases Hyperideal.mem_spanSingleton.mp (hb i) with ⟨r, hr⟩
        exact ⟨r, hr.symm⟩
      choose r hr using hmult
      have hb_eq : b = fun i ↦ binMul (m := m) (n := 2) (r i) (a i) := funext hr
      rw [hb_eq, gIter_eq_finsetProd, finsetProd_binMul_eq, ← gIter_eq_finsetProd,
        ← gIter_eq_finsetProd]
      exact Q.binMul_mem_left _ ha
    rcases hstrong Qs hsub with ⟨e, he⟩
    refine ⟨e, he (mem_gIterSet.mpr ⟨a ∘ e,
      fun j ↦ Hyperideal.self_mem_spanSingleton (a (e j)), rfl⟩)⟩
  · intro hQ
    refine ⟨by decide, by decide, hQ.2.2.1, fun Qs hsub ↦ ?_⟩
    have hqs_eq : (fun i : Fin 3 ↦ (Qs i : Set G)) =
        ![(Qs 0 : Set G), (Qs 1 : Set G), (Qs 2 : Set G)] := by
      funext i; fin_cases i <;> rfl
    rw [hqs_eq] at hsub
    have hdisj := theorem_2_21_unconditional hQ.isWeakly hsub
      (hQ.isFreeDelta22Zero (Qs 0) (Qs 1) (Qs 2))
    have hlift : ∀ (i j : Fin 3) (hij : i ≠ j),
        hmulSet (m := m) ![(Qs i : Set G), (Qs j : Set G)] ⊆ (δ Q : Set G) →
        ∃ e : Fin 2 ↪ Fin 3,
          gIterSet (m := m) (n := 2) 1 (fun r ↦ (Qs (e r) : Set G)) ⊆ (δ Q : Set G) := by
      intro i j hij hsub_ij
      let e : Fin 2 ↪ Fin 3 :=
        { toFun := ![i, j]
          inj' := fun u v huv ↦ by
            fin_cases u <;> fin_cases v
            · rfl
            · exact (hij (by simpa using huv)).elim
            · exact (hij (by simpa using huv.symm)).elim
            · rfl }
      refine ⟨e, ?_⟩
      intro w hw
      rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
      rw [gIter_one_eq_hmul]
      refine hsub_ij (mem_hmulSet.mpr ⟨![b 0, b 1], ?_, ?_⟩)
      · intro r; fin_cases r
        · exact hb 0
        · exact hb 1
      · congr 1; funext r; fin_cases r <;> rfl
    rcases hdisj with h01 | h12 | h02
    · exact hlift 0 1 (by decide) h01
    · exact hlift 1 2 (by decide) h12
    · exact hlift 0 2 (by decide) h02

end TwoTwoSetwise

/-! ### Section 2: Repaired Setwise $(t, n)$-Absorption (`main.tex:295-318`) -/

section RepairedGeneralSetwise
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- Repaired mixed element/hyperideal $(1, n)$-absorption (`t = 1, s = 1`): if `Q` is weakly
$(1, n)$-absorbing $\delta$-semiprimary, `i₀ : Fin n`, replacing slot `i₀` of `a : Fin n → G` by
elements of `Q₁` always lands in `Q` without creating a $\delta$-$(1, n)$-zero of `Q`, and no
`a j` (`j ≠ i₀`) lies in `δ Q`, then `(Q₁ : Set G) ⊆ δ Q`. -/
theorem theorem_2_23_repaired_t_one {δ : HyperidealExpansion m n G} {Q Q₁ : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 1 Q) (a : Fin (1 * (n - 1) + 1) → G)
    (i₀ : Fin (1 * (n - 1) + 1))
    (hsub : ∀ q ∈ Q₁, gIter (m := m) (n := n) 1 (Function.update a i₀ q) ∈ Q)
    (hfree : ∀ q ∈ Q₁, ¬ IsDeltaTNZero δ 1 Q (Function.update a i₀ q))
    (hnot_other : ∀ j : Fin (1 * (n - 1) + 1), j ≠ i₀ → a j ∉ δ Q) :
    (Q₁ : Set G) ⊆ (δ Q : Set G) := by
  intro q hq
  let b := Function.update a i₀ q
  by_cases hb0 : gIter (m := m) (n := n) 1 b = 0
  · by_contra hq_not
    apply hfree q hq
    refine ⟨le_rfl, hQ.2.1, hb0, fun e ↦ ?_⟩
    rw [gIter_zero]
    let j := e ⟨0, by omega⟩
    change b j ∉ δ Q
    by_cases hji : j = i₀
    · subst hji; simpa [b] using hq_not
    · simpa [b, hji] using hnot_other j hji
  · rcases hQ.2.2.2 b hb0 (hsub q hq) with ⟨e, he⟩
    rw [gIter_zero] at he
    let j := e ⟨0, by omega⟩
    change b j ∈ δ Q at he
    by_cases hji : j = i₀
    · subst hji; simpa [b] using he
    · exact (hnot_other j hji (by simpa [b, hji] using he)).elim

/-- Repaired mixed element/principal-hyperideal $(t, n)$-absorption for arbitrary `m, n ≥ 2`,
`1 ≤ t`, and any subset `A` of slots occupied by principal hyperideals `spanSingleton (c i)`: if
no `A`-free subproduct of `a` lies in `δ Q`, then there is a `(t - 1) * (n - 1) + 1`-subproduct
intersecting `A` whose setwise product is contained in `δ Q`. -/
theorem theorem_2_23_repaired_principal {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    (A : Finset (Fin (t * (n - 1) + 1))) (a c : Fin (t * (n - 1) + 1) → G)
    (hsub : gIter (m := m) (n := n) t (fun i ↦ if i ∈ A then c i else a i) ∈ Q)
    (hfree : ¬ IsDeltaTNZero δ t Q (fun i ↦ if i ∈ A then c i else a i))
    (hnot_free : ∀ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      (∀ j, e j ∉ A) → gIter (m := m) (n := n) (t - 1) (a ∘ e) ∉ δ Q) :
    ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      (∃ j, e j ∈ A) ∧
      gIterSet (m := m) (n := n) (t - 1)
        (fun j ↦ if e j ∈ A then
          (Hyperideal.spanSingleton (m := m) (n := n) (c (e j)) : Set G) else {a (e j)}) ⊆
        (δ Q : Set G) := by
  let u : Fin (t * (n - 1) + 1) → G := fun i ↦ if i ∈ A then c i else a i
  have hex_emb : ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      gIter (m := m) (n := n) (t - 1) (u ∘ e) ∈ δ Q := by
    by_cases hu0 : gIter (m := m) (n := n) t u = 0
    · by_contra hnone
      push Not at hnone
      exact hfree ⟨hQ.1, hQ.2.1, hu0, hnone⟩
    · exact hQ.2.2.2 u hu0 hsub
  rcases hex_emb with ⟨e, he⟩
  have hinter : ∃ j, e j ∈ A := by
    by_contra hdisj
    push Not at hdisj
    have heq : u ∘ e = a ∘ e := by
      funext j; simp [u, hdisj j]
    rw [heq] at he
    exact hnot_free e hdisj he
  refine ⟨e, hinter, ?_⟩
  intro w hw
  rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
  have hmult : ∀ j : Fin ((t - 1) * (n - 1) + 1),
      ∃ r : G, b j = binMul (m := m) (n := n) r (u (e j)) := by
    intro j
    have hbj := hb j
    by_cases hj : e j ∈ A
    · simp only [hj, ↓reduceIte, SetLike.mem_coe, Hyperideal.mem_spanSingleton] at hbj
      rcases hbj with ⟨r, hr⟩
      exact ⟨r, by simp [u, hj, hr]⟩
    · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hbj
      exact ⟨1, by simp [u, hj, hbj]⟩
  choose r hr using hmult
  have hb_eq : b = fun j ↦ binMul (m := m) (n := n) (r j) (u (e j)) := funext hr
  rw [hb_eq, gIter_eq_finsetProd, finsetProd_binMul_eq, ← gIter_eq_finsetProd,
    show (fun j ↦ u (e j)) = u ∘ e from rfl, ← gIter_eq_finsetProd]
  exact (δ Q).binMul_mem_left _ he

/-- Repaired setwise $(1, n)$-absorption for free $\delta$-$(1, n)$-zeros (`t = 1`, arbitrary
`m, n ≥ 2`): if `Q` is weakly $(1, n)$-absorbing $\delta$-semiprimary, `gIterSet 1 Qs ⊆ Q`, and
`IsFreeDeltaTNZero δ 1 Q Qs`, then `(Qs i : Set G) ⊆ δ Q` for some `i`. -/
theorem theorem_2_25_repaired_t_one {δ : HyperidealExpansion m n G} {Q : Hyperideal m n G}
    {Qs : Fin (1 * (n - 1) + 1) → Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 1 Q)
    (hsub : gIterSet (m := m) (n := n) 1 (fun i ↦ (Qs i : Set G)) ⊆ (Q : Set G))
    (hfree : IsFreeDeltaTNZero δ 1 Q Qs) :
    ∃ e : Fin ((1 - 1) * (n - 1) + 1) ↪ Fin (1 * (n - 1) + 1),
      gIterSet (m := m) (n := n) 0 (fun j ↦ (Qs (e j) : Set G)) ⊆ (δ Q : Set G) := by
  by_contra hnot
  have hnot_each : ∀ i : Fin (1 * (n - 1) + 1), ∃ q ∈ Qs i, q ∉ δ Q := by
    intro i
    by_contra hall
    push Not at hall
    let e : Fin ((1 - 1) * (n - 1) + 1) ↪ Fin (1 * (n - 1) + 1) :=
      { toFun := fun _ ↦ i
        inj' := fun j₁ j₂ _ ↦ Fin.ext (by have := j₁.2; have := j₂.2; omega) }
    apply hnot ⟨e, ?_⟩
    intro w hw
    rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
    rw [gIter_zero]
    exact hall (b ⟨0, by omega⟩) (hb ⟨0, by omega⟩)
  choose q hq_mem hq_not using hnot_each
  have hqQ : gIter (m := m) (n := n) 1 q ∈ Q := hsub (mem_gIterSet.mpr ⟨q, hq_mem, rfl⟩)
  by_cases hq0 : gIter (m := m) (n := n) 1 q = 0
  · refine hfree.2.2 q hq_mem ⟨le_rfl, hQ.2.1, hq0, fun e ↦ ?_⟩
    rw [gIter_zero]
    exact hq_not (e ⟨0, by omega⟩)
  · rcases hQ.2.2.2 q hq0 hqQ with ⟨e, he⟩
    rw [gIter_zero] at he
    exact hq_not (e ⟨0, by omega⟩) he

/-- Repaired setwise $(2, 2)$-absorption in `IsFreeDeltaTNZero` form (`(t, n) = (2, 2)`, arbitrary
`m ≥ 2`). -/
theorem theorem_2_25_repaired_two_two {H : Type*} [CommKrasnerMNHyperring m 2 H]
    {δ : HyperidealExpansion m 2 H} {Q : Hyperideal m 2 H}
    {Qs : Fin (2 * (2 - 1) + 1) → Hyperideal m 2 H}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (hsub : gIterSet (m := m) (n := 2) 2 (fun i ↦ (Qs i : Set H)) ⊆ (Q : Set H))
    (hfree : IsFreeDeltaTNZero δ 2 Q Qs) :
    ∃ e : Fin ((2 - 1) * (2 - 1) + 1) ↪ Fin (2 * (2 - 1) + 1),
      gIterSet (m := m) (n := 2) 1 (fun j ↦ (Qs (e j) : Set H)) ⊆ (δ Q : Set H) := by
  have hqs_eq : (fun i : Fin 3 ↦ (Qs i : Set H)) =
      ![(Qs 0 : Set H), (Qs 1 : Set H), (Qs 2 : Set H)] := by
    funext i; fin_cases i <;> rfl
  rw [hqs_eq] at hsub
  have hfree22 : IsFreeDelta22Zero δ Q (Qs 0) (Qs 1) (Qs 2) := by
    intro q₀ h₀ q₁ h₁ q₂ h₂ hz
    apply hfree.2.2 ![q₀, q₁, q₂] (fun i ↦ by fin_cases i <;> simp [h₀, h₁, h₂])
    rcases isDelta22Zero_iff_binMul.mp hz with ⟨hp, h01, h12, h02⟩
    rw [isDeltaTNZero_iff_finsetProd]
    refine ⟨by decide, ?_, ?_⟩
    · rw [← gIter_eq_finsetProd, gIter_two_two_eq_binMul]; exact hp
    · intro s hcard
      rcases exists_eq_univ_erase_of_card_two hcard with ⟨k, rfl⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 0) ![q₀, q₁, q₂] =
            binMul (m := m) (n := 2) q₁ q₂ := by
          have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 1) ![q₀, q₁, q₂] =
            binMul (m := m) (n := 2) q₀ q₂ := by
          have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 2) ![q₀, q₁, q₂] =
            binMul (m := m) (n := 2) q₀ q₁ := by
          have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
  have hdisj := theorem_2_21_unconditional hQ hsub hfree22
  have hlift : ∀ (i j : Fin 3) (hij : i ≠ j),
      hmulSet (m := m) ![(Qs i : Set H), (Qs j : Set H)] ⊆ (δ Q : Set H) →
      ∃ e : Fin 2 ↪ Fin 3,
        gIterSet (m := m) (n := 2) 1 (fun r ↦ (Qs (e r) : Set H)) ⊆ (δ Q : Set H) := by
    intro i j hij hsub_ij
    let e : Fin 2 ↪ Fin 3 :=
      { toFun := ![i, j]
        inj' := fun u v huv ↦ by
          fin_cases u <;> fin_cases v
          · rfl
          · exact (hij (by simpa using huv)).elim
          · exact (hij (by simpa using huv.symm)).elim
          · rfl }
    refine ⟨e, ?_⟩
    intro w hw
    rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
    rw [gIter_one_eq_hmul]
    refine hsub_ij (mem_hmulSet.mpr ⟨![b 0, b 1], ?_, ?_⟩)
    · intro r; fin_cases r
      · exact hb 0
      · exact hb 1
    · congr 1; funext r; fin_cases r <;> rfl
  rcases hdisj with h01 | h12 | h02
  · exact hlift 0 1 (by decide) h01
  · exact hlift 1 2 (by decide) h12
  · exact hlift 0 2 (by decide) h02

/-- Repaired setwise $(t, n)$-absorption for families of principal hyperideals at arbitrary
`m, n ≥ 2` and `1 ≤ t`. -/
theorem theorem_2_25_repaired_principal {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (c : Fin (t * (n - 1) + 1) → G)
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    (hsub : gIterSet (m := m) (n := n) t
      (fun i ↦ (Hyperideal.spanSingleton (m := m) (n := n) (c i) : Set G)) ⊆ (Q : Set G))
    (hfree : IsFreeDeltaTNZero δ t Q (fun i ↦ Hyperideal.spanSingleton (m := m) (n := n) (c i))) :
    ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      gIterSet (m := m) (n := n) (t - 1)
        (fun j ↦ (Hyperideal.spanSingleton (m := m) (n := n) (c (e j)) : Set G)) ⊆
        (δ Q : Set G) := by
  have hcQ : gIter (m := m) (n := n) t c ∈ Q :=
    hsub (mem_gIterSet.mpr ⟨c, fun i ↦ Hyperideal.self_mem_spanSingleton (c i), rfl⟩)
  have hc_not : ¬ IsDeltaTNZero δ t Q c :=
    hfree.2.2 c (fun i ↦ Hyperideal.self_mem_spanSingleton (c i))
  have hnot_free : ∀ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      (∀ j, e j ∉ (Finset.univ : Finset (Fin (t * (n - 1) + 1)))) →
      gIter (m := m) (n := n) (t - 1) (c ∘ e) ∉ δ Q := by
    intro e hall
    have := hall ⟨0, by omega⟩ (Finset.mem_univ _)
    exact this.elim
  rcases theorem_2_23_repaired_principal hQ Finset.univ c c (by simpa using hcQ)
      (by simpa using hc_not) hnot_free with ⟨e, _, he⟩
  exact ⟨e, by simpa using he⟩

end RepairedGeneralSetwise

/-! ### Section 3: Annihilation of $\delta$-Zeros and Nilpotency (`main.tex:319-403`) -/

section AnnihilationAndNilpotency
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- Master perturbation vanishing theorem: if `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary
and `a` is a $\delta$-$(t, n)$-zero of `Q`, then replacing any subset `A` of entries of `a` by
elements `q i ∈ Q` (`i ∈ A`) yields a zero product. -/
theorem finsetProd_ite_eq_zero_of_isDeltaTNZero {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    {a : Fin (t * (n - 1) + 1) → G} (ha : IsDeltaTNZero δ t Q a)
    (A : Finset (Fin (t * (n - 1) + 1))) (q : Fin (t * (n - 1) + 1) → G)
    (hq : ∀ i ∈ A, q i ∈ Q) :
    finsetProd (m := m) (n := n) Finset.univ (fun i ↦ if i ∈ A then q i else a i) = 0 := by
  have hstrong : ∀ k : ℕ,
      ∀ B : Finset (Fin (t * (n - 1) + 1)), B.card = k →
      (∀ i ∈ B, q i ∈ Q) →
      finsetProd (m := m) (n := n) Finset.univ (fun i ↦ if i ∈ B then q i else a i) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro B hcard hqB
      by_cases hk0 : k = 0
      · have hB_emp : B = ∅ := Finset.card_eq_zero.mp (hcard.trans hk0)
        subst hB_emp
        simpa [← gIter_eq_finsetProd] using ha.2.2.1
      · by_contra hne0
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        rcases hB_ne with ⟨i₀, hi₀⟩
        have hmem_Q : finsetProd (m := m) (n := n) Finset.univ
            (fun i ↦ if i ∈ B then q i else a i) ∈ Q :=
          Q.finsetProd_mem_of_mem (Finset.mem_univ i₀) (by simp [hi₀, hqB i₀ hi₀])
        have hex_u : ∀ i : Fin (t * (n - 1) + 1),
            ∃ u : G, (i ∈ B → u ∈ binAdd (m := m) (a i) (q i)) ∧ (i ∉ B → u = a i) := by
          intro i
          by_cases hiB : i ∈ B
          · rcases binAdd_nonempty (m := m) (a i) (q i) with ⟨u, hu⟩
            exact ⟨u, fun _ ↦ hu, fun hnot ↦ (hnot hiB).elim⟩
          · exact ⟨a i, fun h ↦ (hiB h).elim, fun _ ↦ rfl⟩
        choose u hu_in hu_out using hex_u
        have hprod_u : finsetProd (m := m) (n := n) Finset.univ u =
            finsetProd (m := m) (n := n) Finset.univ (fun i ↦ if i ∈ B then q i else a i) := by
          refine CommKrasnerMNHyperring.finsetProd_eq_of_perturb_zero Finset.univ B
            (Finset.subset_univ B) a q u (fun i hi ↦ hu_in i hi)
            (fun i hi ↦ hu_out i (Finset.mem_sdiff.mp hi).2) fun C hCB ↦ ?_
          have hcardC : C.card < k := hcard ▸ Finset.card_lt_card hCB
          exact ih C.card hcardC C rfl (fun i hi ↦ hqB i (hCB.subset hi))
        have hu_ne0 : finsetProd (m := m) (n := n) Finset.univ u ≠ 0 := by rwa [hprod_u]
        have hu_Q : finsetProd (m := m) (n := n) Finset.univ u ∈ Q := by rwa [hprod_u]
        rcases (isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2 u hu_ne0 hu_Q with
          ⟨S, hcardS, hSu⟩
        have hpertS : ∀ i ∈ S, ∃ d ∈ δ Q, u i ∈ binAdd (m := m) (a i) d := by
          intro i _
          by_cases hiB : i ∈ B
          · exact ⟨q i, δ.le_apply Q (hqB i hiB), hu_in i hiB⟩
          · exact ⟨0, (δ Q).zero_mem, by rw [hu_out i hiB]; simp⟩
        have hSa : finsetProd (m := m) (n := n) S a ∈ δ Q :=
          (δ Q).finsetProd_mem_of_perturb_mem S a u hpertS hSu
        exact (isDeltaTNZero_iff_finsetProd.mp ha).2.2 S hcardS hSa
  exact hstrong A.card A rfl hq

/-- Annihilation of $\delta$-$(2, 2)$-zeros by `Q` and `Q × Q` in a commutative Krasner
$(m, 2)$-hyperring. -/
theorem theorem_2_26 {H : Type*} [CommKrasnerMNHyperring m 2 H]
    {δ : HyperidealExpansion m 2 H} {Q : Hyperideal m 2 H} {x y z : H}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q) (hzero : IsDelta22Zero δ Q x y z) :
    (∀ q ∈ Q, gIter (m := m) (n := 2) 2 ![x, y, q] = 0 ∧
              gIter (m := m) (n := 2) 2 ![y, z, q] = 0 ∧
              gIter (m := m) (n := 2) 2 ![x, z, q] = 0) ∧
    (∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      gIter (m := m) (n := 2) 2 ![x, q₁, q₂] = 0 ∧
      gIter (m := m) (n := 2) 2 ![y, q₁, q₂] = 0 ∧
      gIter (m := m) (n := 2) 2 ![z, q₁, q₂] = 0) := by
  have ha : IsDeltaTNZero δ 2 Q ![x, y, z] := by
    rcases isDelta22Zero_iff_binMul.mp hzero with ⟨hp, hxy, hyz, hxz⟩
    rw [isDeltaTNZero_iff_finsetProd]
    refine ⟨by decide, ?_, ?_⟩
    · rw [← gIter_eq_finsetProd, gIter_two_two_eq_binMul]; exact hp
    · intro s hcard
      rcases exists_eq_univ_erase_of_card_two hcard with ⟨k, rfl⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 0) ![x, y, z] =
            binMul (m := m) (n := 2) y z := by
          have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 1) ![x, y, z] =
            binMul (m := m) (n := 2) x z := by
          have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
      · have hp' : finsetProd (m := m) (n := 2) (Finset.univ.erase 2) ![x, y, z] =
            binMul (m := m) (n := 2) x y := by
          have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
          rw [this, finsetProd_insert (by decide), finsetProd_singleton]; rfl
        rwa [hp']
  constructor
  · intro q hq
    refine ⟨?_, ?_, ?_⟩
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {2} (fun _ ↦ q) (fun _ _ ↦ hq)
      rw [← gIter_eq_finsetProd] at h
      convert h using 2; funext k; fin_cases k <;> rfl
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {0} (fun _ ↦ q) (fun _ _ ↦ hq)
      have hf : (fun i : Fin 3 ↦ if i ∈ ({0} : Finset (Fin 3)) then q else ![x, y, z] i) =
          ![q, y, z] := by funext i; fin_cases i <;> simp
      rw [hf, ← gIter_eq_finsetProd, gIter_two_two_eq_binMul] at h
      rw [gIter_two_two_eq_binMul, binMul_comm (binMul y z) q, ← binMul_assoc, h]
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {1} (fun _ ↦ q) (fun _ _ ↦ hq)
      have hf : (fun i : Fin 3 ↦ if i ∈ ({1} : Finset (Fin 3)) then q else ![x, y, z] i) =
          ![x, q, z] := by funext i; fin_cases i <;> simp
      rw [hf, ← gIter_eq_finsetProd, gIter_two_two_eq_binMul] at h
      rw [gIter_two_two_eq_binMul, binMul_assoc, binMul_comm z q, ← binMul_assoc]
      exact h
  · intro q₁ hq₁ q₂ hq₂
    refine ⟨?_, ?_, ?_⟩
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {1, 2} ![x, q₁, q₂]
        (fun i hi ↦ by fin_cases i <;> simp at hi <;> simp [hq₁, hq₂])
      rw [← gIter_eq_finsetProd] at h
      convert h using 2; funext k; fin_cases k <;> rfl
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {0, 2} ![q₁, y, q₂]
        (fun i hi ↦ by fin_cases i <;> simp at hi <;> simp [hq₁, hq₂])
      have hf : (fun i : Fin 3 ↦
          if i ∈ ({0, 2} : Finset (Fin 3)) then ![q₁, y, q₂] i else ![x, y, z] i) =
          ![q₁, y, q₂] := by funext i; fin_cases i <;> simp
      rw [hf, ← gIter_eq_finsetProd, gIter_two_two_eq_binMul] at h
      rw [gIter_two_two_eq_binMul, binMul_comm y q₁]
      exact h
    · have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha {0, 1} ![q₁, q₂, z]
        (fun i hi ↦ by fin_cases i <;> simp at hi <;> simp [hq₁, hq₂])
      have hf : (fun i : Fin 3 ↦
          if i ∈ ({0, 1} : Finset (Fin 3)) then ![q₁, q₂, z] i else ![x, y, z] i) =
          ![q₁, q₂, z] := by funext i; fin_cases i <;> simp
      rw [hf, ← gIter_eq_finsetProd, gIter_two_two_eq_binMul] at h
      rw [gIter_two_two_eq_binMul, binMul_assoc, binMul_comm z (binMul q₁ q₂), h]

/-- If `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary and `a` is a $\delta$-$(t, n)$-zero of
`Q`, then replacing any subset `A` (`1 ≤ A.card ≤ (t - 1) * (n - 1) + 1`) of entries of `a` by
elements of `Q` yields `0`. -/
theorem theorem_2_29 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    {a : Fin (t * (n - 1) + 1) → G} (ha : IsDeltaTNZero δ t Q a)
    (A : Finset (Fin (t * (n - 1) + 1)))
    (_hA_pos : 1 ≤ A.card) (_hA_le : A.card ≤ (t - 1) * (n - 1) + 1)
    (q : Fin (t * (n - 1) + 1) → G) (hq : ∀ i ∈ A, q i ∈ Q) :
    gIter (m := m) (n := n) t (fun i ↦ if i ∈ A then q i else a i) = 0 := by
  rw [gIter_eq_finsetProd]
  exact finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha A q hq

/-- If `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary but not $(t, n)$-absorbing
$\delta$-semiprimary, then `gIterSet t (Q, ..., Q) = {0}`. -/
theorem theorem_2_30 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    (hnot : ¬ IsTNAbsorbingDeltaSemiprimary δ t Q) :
    gIterSet (m := m) (n := n) t (fun _ ↦ (Q : Set G)) = {(0 : G)} := by
  have hex_zero : ∃ a : Fin (t * (n - 1) + 1) → G, IsDeltaTNZero δ t Q a := by
    by_contra hno
    push Not at hno
    apply hnot
    refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, fun a ha ↦ ?_⟩
    by_cases ha0 : gIter (m := m) (n := n) t a = 0
    · by_contra hnone
      push Not at hnone
      exact hno a ⟨hQ.1, hQ.2.1, ha0, hnone⟩
    · exact hQ.2.2.2 a ha0 ha
  rcases hex_zero with ⟨a, ha⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    rcases mem_gIterSet.mp hw with ⟨q, hq, rfl⟩
    rw [Set.mem_singleton_iff, gIter_eq_finsetProd]
    have h := finsetProd_ite_eq_zero_of_isDeltaTNZero hQ ha Finset.univ q (fun i _ ↦ hq i)
    simpa using h
  · rw [Set.singleton_subset_iff, mem_gIterSet]
    refine ⟨fun _ ↦ 0, fun _ ↦ Q.zero_mem, ?_⟩
    rw [gIter_const, binPow_succ, binMul_zero]

/-- In a commutative Krasner $(m, 2)$-hyperring, if `Q` is weakly $(2, 2)$-absorbing
$\delta$-semiprimary but not $(2, 2)$-absorbing $\delta$-semiprimary, then
`gIterSet 2 (Q, Q, Q) = {0}`. -/
theorem theorem_2_27 {H : Type*} [CommKrasnerMNHyperring m 2 H]
    {δ : HyperidealExpansion m 2 H} {Q : Hyperideal m 2 H}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 Q)
    (hnot : ¬ IsTNAbsorbingDeltaSemiprimary δ 2 Q) :
    gIterSet (m := m) (n := 2) 2 (fun _ ↦ (Q : Set H)) = {(0 : H)} :=
  theorem_2_30 hQ hnot

/-- If `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary but not $(t, n)$-absorbing
$\delta$-semiprimary, then `Q` is contained in the nilradical `(⊥ : Hyperideal m n G).radical`. -/
theorem corollary_2_31 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q)
    (hnot : ¬ IsTNAbsorbingDeltaSemiprimary δ t Q) :
    Q ≤ (⊥ : Hyperideal m n G).radical := by
  have hzero := theorem_2_30 hQ hnot
  intro x hx
  rw [Hyperideal.mem_radical_iff_binPow]
  refine ⟨t * (n - 1) + 1, Nat.succ_pos _, ?_⟩
  rw [Hyperideal.mem_bot, ← gIter_const]
  have hmem : gIter (m := m) (n := n) t (fun _ ↦ x) ∈
      gIterSet (m := m) (n := n) t (fun _ ↦ (Q : Set G)) :=
    mem_gIterSet.mpr ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩
  rwa [hzero, Set.mem_singleton_iff] at hmem

/-- Repaired reduced-hyperring upgrade: if `G` has no nonzero nilpotent elements, `Q ≠ ⊥`, and `Q`
is weakly $(t, n)$-absorbing $\delta$-semiprimary, then `Q` is $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem corollary_2_32_repaired {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hred : ∀ x : G, (∃ k : ℕ, 0 < k ∧ binPow (m := m) (n := n) x k = 0) → x = 0)
    (hQ_ne_bot : Q ≠ ⊥)
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q) :
    IsTNAbsorbingDeltaSemiprimary δ t Q := by
  by_contra hnot
  have hle := corollary_2_31 hQ hnot
  apply hQ_ne_bot
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Hyperideal.mem_bot]
  rcases Hyperideal.mem_radical_iff_binPow.mp (hle hx) with ⟨k, hk, hpow⟩
  exact hred x ⟨k, hk, Hyperideal.mem_bot.mp hpow⟩

/-- When `Q` is weakly $(t, n)$-absorbing $\delta$-semiprimary and `δ Q = δ ⊥`, `Q` fails to be
$(t, n)$-absorbing $\delta$-semiprimary if and only if `⊥` admits a $\delta$-$(t, n)$-zero. -/
theorem theorem_2_33 {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    (hQ : IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q) (hδ : δ Q = δ ⊥) :
    ¬ IsTNAbsorbingDeltaSemiprimary δ t Q ↔
      ∃ a : Fin (t * (n - 1) + 1) → G, IsDeltaTNZero δ t ⊥ a := by
  constructor
  · intro hnot
    by_contra hno
    push Not at hno
    apply hnot
    refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, fun a ha ↦ ?_⟩
    by_cases ha0 : gIter (m := m) (n := n) t a = 0
    · by_contra hnone
      push Not at hnone
      refine hno a ⟨hQ.1, hQ.2.1, ha0, fun e ↦ ?_⟩
      rw [← hδ]
      exact hnone e
    · exact hQ.2.2.2 a ha0 ha
  · rintro ⟨a, ha⟩ hstrong
    have haQ : gIter (m := m) (n := n) t a ∈ Q := by
      rw [ha.2.2.1]; exact Q.zero_mem
    rcases hstrong.2.2.2 a haQ with ⟨e, he⟩
    rw [hδ] at he
    exact ha.2.2.2 e he

end AnnihilationAndNilpotency

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Scoped Krasner $(2, 2)$-hyperring structure on `ZMod 8` for concrete $\delta$-zero witnesses. -/
local instance instCommKrasnerMNHyperringZMod8 : CommKrasnerMNHyperring 2 2 (ZMod 8) :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) (ZMod 8)

/-- Concrete witness for `IsDelta22Zero`: `(2, 2, 2)` in `ZMod 8` is a `delta0`-$(2, 2)$-zero of
`⊥` (`2 * 2 * 2 = 0` while `2 * 2 = 4 ≠ 0`). -/
theorem isDelta22Zero_zmod8_bot :
    IsDelta22Zero delta0 (⊥ : Hyperideal 2 2 (ZMod 8)) 2 2 2 := by
  rw [isDelta22Zero_iff_binMul]
  simp only [delta0_apply, Hyperideal.mem_bot,
    CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
    CommKrasnerMNHyperring.ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
  decide

/-- Concrete witness for `IsDeltaTNZero`: `![2, 2, 2]` in `ZMod 8` is a `delta0`-$(2, 2)$-zero of
`⊥`. -/
theorem isDeltaTNZero_zmod8_bot :
    IsDeltaTNZero delta0 2 (⊥ : Hyperideal 2 2 (ZMod 8)) ![2, 2, 2] := by
  rw [isDeltaTNZero_iff_finsetProd]
  refine ⟨by decide, ?_, ?_⟩
  · rw [← gIter_eq_finsetProd, gIter_two_two_eq_binMul,
      CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
      CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
      CommKrasnerMNHyperring.ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
    decide
  · intro s hcard
    rcases exists_eq_univ_erase_of_card_two hcard with ⟨k, rfl⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl | rfl
    · have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton, delta0_apply,
        Hyperideal.mem_bot,
        CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
        CommKrasnerMNHyperring.ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
      decide
    · have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton, delta0_apply,
        Hyperideal.mem_bot,
        CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
        CommKrasnerMNHyperring.ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
      decide
    · have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton, delta0_apply,
        Hyperideal.mem_bot,
        CommKrasnerMNHyperring.ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide),
        CommKrasnerMNHyperring.ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
      decide

/-- Concrete witness for `IsStronglyTNAbsorbingDeltaSemiprimary`: `zmod12EvenHyperideal` is strongly
$(2, 2)$-absorbing `delta1`-semiprimary. -/
theorem isStronglyTNAbsorbingDeltaSemiprimary_zmod12Even :
    IsStronglyTNAbsorbingDeltaSemiprimary delta1 2 zmod12EvenHyperideal :=
  isStronglyTNAbsorbingDeltaSemiprimary_iff_two_two.mpr isTNAbsorbingDeltaSemiprimary_zmod12Even

/-- Concrete witness for `IsStronglyWeaklyTNAbsorbingDeltaSemiprimary`: `zmod12EvenHyperideal` is
strongly weakly $(2, 2)$-absorbing `delta1`-semiprimary. -/
theorem isStronglyWeaklyTNAbsorbingDeltaSemiprimary_zmod12Even :
    IsStronglyWeaklyTNAbsorbingDeltaSemiprimary delta1 2 zmod12EvenHyperideal :=
  isStronglyTNAbsorbingDeltaSemiprimary_zmod12Even.isWeakly

/-- Concrete witness for `IsFreeDelta22Zero` on `zmod12EvenHyperideal`. -/
theorem isFreeDelta22Zero_zmod12Even :
    IsFreeDelta22Zero delta1 zmod12EvenHyperideal
      zmod12EvenHyperideal zmod12EvenHyperideal zmod12EvenHyperideal :=
  isTNAbsorbingDeltaSemiprimary_zmod12Even.isFreeDelta22Zero _ _ _

/-- Concrete witness for `IsFreeDeltaTNZero` on `zmod12EvenHyperideal`. -/
theorem isFreeDeltaTNZero_zmod12Even :
    IsFreeDeltaTNZero delta1 2 zmod12EvenHyperideal (fun _ ↦ zmod12EvenHyperideal) :=
  isTNAbsorbingDeltaSemiprimary_zmod12Even.isFreeDeltaTNZero _

end NonVacuityWitnesses

end Papers.arxiv_2304_13526
