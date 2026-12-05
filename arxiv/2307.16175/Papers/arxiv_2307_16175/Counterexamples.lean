module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Papers.arxiv_2307_16175.ClosureCharacterization
public import Papers.arxiv_2307_16175.ColonLocalization
public import Papers.arxiv_2307_16175.Examples
public import Papers.arxiv_2307_16175.HomomorphismsTwinZero

import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses (`arXiv:2307.16175v1`)

This module formalizes compiling counterexamples on genuine canonical carriers (`ℤ`, `ZMod n`,
`Rat.PruferGroup`, `Localization`) demonstrating all nine mathematical inaccuracies in the
compiled source `main.tex`, together with joint non-vacuity
witnesses for the main repaired theorems:

1. **Example (4)** (`main.tex:206`): `IsPhiDeltaPrimary φ δ N` does not imply
   `IsPhiDeltaSPrimary φ δ ⊥ N 1` without $\delta(N :_R M) \ne R$.
2. **Monotonicity in $\delta$** (`main.tex:222-223`): $\delta_1 \le \delta_2$ and
   `IsPhiDeltaSPrimary φ δ₁ S N s` do not yield `IsPhiDeltaSPrimary φ δ₂ S N s` without
   $\delta_2(N :_R M) \cap S = \emptyset$.
3. **Example 2.9 at $t = 0$** (`main.tex:219-221`): $G_0 = \{0\} \le \mathbb{Z}_{p^\infty}$ is
   $\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary, refuting the claim for all $t \ge 0$.
4. **Theorem 2.16(2)** (`main.tex:278`): printed $\delta((N : M) : s)$ fails to hold
   at $a = 3$ in $\mathbb{Z}_3 \times \mathbb{Z}$ with $\delta = \delta_{6\mathbb{Z}}$ and $s = 2$,
   whereas repaired $(\delta(N : M) : s)$ holds.
5. **Theorem 2.17(2)** (`main.tex:290`): placing `∃ s ∈ S` inside `∀ L N` fails to characterize
   fixed-$s$ `IsPhiDeltaSPrimary` on $\mathbb{Z} \times \mathbb{Z}_4$.
6. **Corollary 2.27** (`main.tex:353-355`): omitting `associated to s ∈ S` on the positive
   $\phi$-$\delta$-$S$-primary assumption allows $s_1 \ne s_2$ on $\mathbb{Z} \times \mathbb{Z}_6$
   with $\mathrm{rad}(\phi_0(N)) \ne \mathrm{rad}(N)$.
7. **Proposition 2.28(2)** (`main.tex:368`): the printed equivalence fails on $\mathbb{Z}$ with
   $S = \mathbb{Z} \setminus \{0\}$ and $\phi(K) = K \cap 4\mathbb{Z}$ without requiring
   $L = \phi(N)$ proper and $\delta(L :_R M) \cap S = \emptyset$.
8. **Theorems 4.1 and 4.2** (`main.tex:515-532`): both
   $\phi_2(M_2) \ne M_2$ (Theorem 4.1) and $\phi_2(M_2) = M_2$ (Theorem 4.2) must be theorem-level
   hypotheses rather than nested inside one branch.
9. **Monotonicity in $S$** (`main.tex:385`): $S_1 \subseteq S_2$ and
   `IsPhiDeltaSPrimary φ δ S₁ N s` do not imply `IsPhiDeltaSPrimary φ δ S₂ N s` without
   $\delta(N :_R M) \cap S_2 = \emptyset$.
10. **Joint non-vacuity checks**: explicit verification that all hypotheses of
    `isPhiDeltaSPrimary_tfae`, `isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`,
    `IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary`,
    `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff`, `isPhiDeltaSPrimary_tfae_localized'`,
    `phiDeltaSPrimaryQuotientOrderIso`, `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top`, and
    `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top` hold jointly on genuine objects.

## Main declarations

- `erratum_ex2_6_4_isPhiDeltaPrimary`, `erratum_ex2_6_4_not_isPhiDeltaSPrimary`.
- `erratum_mono_expansion_isPhiDeltaSPrimary`, `erratum_mono_expansion_not_isPhiDeltaSPrimary`.
- `erratum_ex2_9_zero_isPhiDeltaSPrimary`.
- `erratum_thm_IK_2_isPhiDeltaSPrimary`, `erratum_thm_IK_2_printed_fails`.
- `erratum_thm_2_17_printed_2_holds`, `erratum_thm_2_17_not_isPhiDeltaSPrimary_one`.
- `erratum_cor_2_27_isPhiDeltaSPrimary`, `erratum_cor_2_27_not_isDeltaSPrimary`,
  `erratum_cor_2_27_primeRadical_ne`.
- `erratum_prop_2_28_lhs_holds`, `erratum_prop_2_28_rhs_fails`.
- `erratum_thm_4_1_lhs_holds`, `erratum_thm_4_1_rhs_fails`,
  `erratum_thm_4_2_rhs_holds`, `erratum_thm_4_2_lhs_fails`.
- `erratum_mono_submonoid_isPhiDeltaSPrimary`, `erratum_mono_submonoid_not_isPhiDeltaSPrimary`.
- Joint non-vacuity theorems `nonvacuity_*`.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`): lines 206, 219--223, 278,
  290, 353--355, 368, 385, 515--518, and 529--532.

## Formalization Notes

See `README.md#formalization-notes` for mathematical commentary and repaired statements.
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

private lemma int_prime_of_nat' {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

/-! ### Erratum 1: Example (4) (`main.tex:206`) -/

section Erratum1

/-- The constant-top ideal expansion $\delta_\top(I) = R$. -/
@[expose] def topIdealExpansion (R : Type*) [CommSemiring R] : IdealExpansion R where
  toFun _ := ⊤
  mono' _ := le_rfl
  le_apply' _ := le_top

/-- **Erratum 1 (`main.tex:206`, positive half)**: $2\mathbb{Z} \le \mathbb{Z}$ is
$\phi_\emptyset$-$\delta_\top$-primary. -/
theorem erratum_ex2_6_4_isPhiDeltaPrimary :
    IsPhiDeltaPrimary (SubmoduleReduction.empty ℤ ℤ) (topIdealExpansion ℤ)
      (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) := by
  refine ⟨fun htop ↦ ?_, fun _ _ _ _ ↦ Or.inr trivial⟩
  have h1 : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ mem_top)
  omega

/-- **Erratum 1 (`main.tex:206`, counterexample half)**: $2\mathbb{Z} \le \mathbb{Z}$ is not
$\phi_\emptyset$-$\delta_\top$-$\{1\}$-primary because $\delta_\top(2\mathbb{Z} : \mathbb{Z}) =
\mathbb{Z}$ intersects $\{1\}$. -/
theorem erratum_ex2_6_4_not_isPhiDeltaSPrimary :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (topIdealExpansion ℤ) ⊥
      (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) 1 := by
  intro hN
  exact Set.disjoint_left.mp hN.2.1 (by trivial) (Submonoid.one_mem _)

end Erratum1

/-! ### Erratum 2: Monotonicity in $\delta$ (`main.tex:222-223`) -/

section Erratum2

/-- **Erratum 2 (`main.tex:222-223`, positive half)**: $\{0\} \le \mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S$-primary for $S = \{3^n\}$. -/
theorem erratum_mono_expansion_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ)
      (Submonoid.powers (3 : ℤ)) (⊥ : Submodule ℤ ℤ) 1 := by
  have hdisj : Disjoint ((IdealExpansion.id ℤ) ((⊥ : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((Submonoid.powers (3 : ℤ) : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    subst hr
    exact pow_ne_zero n (by decide : (3 : ℤ) ≠ 0) hn
  refine ⟨bot_ne_top, hdisj, fun {a m} ham _ ↦ ?_⟩
  rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at ham
  rcases ham with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- **Erratum 2 (`main.tex:222-223`, counterexample half)**: Although
$\delta_{\mathrm{id}} \le \delta_{3\mathbb{Z}}$, $\{0\} \le \mathbb{Z}$ is not
$\phi_\emptyset$-$\delta_{3\mathbb{Z}}$-$S$-primary for $S = \{3^n\}$. -/
theorem erratum_mono_expansion_not_isPhiDeltaSPrimary (s : Submonoid.powers (3 : ℤ)) :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ)
      (IdealExpansion.sup ℤ (Ideal.span {(3 : ℤ)}))
      (Submonoid.powers (3 : ℤ)) (⊥ : Submodule ℤ ℤ) s := by
  intro hN
  have hmem : (3 : ℤ) ∈ IdealExpansion.sup ℤ (Ideal.span {(3 : ℤ)})
      ((⊥ : Submodule ℤ ℤ).colon Set.univ) := by
    rw [IdealExpansion.sup_apply, Submodule.colon_univ, bot_sup_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Set.disjoint_left.mp hN.2.1 hmem ⟨1, pow_one _⟩

end Erratum2

/-! ### Erratum 3: Example 2.9 at $t = 0$ (`main.tex:219-221`) -/

section Erratum3

/-- **Erratum 3 (`main.tex:219-221`)**: At $t = 0$, $G_0 = \{0\} \le \mathbb{Z}_{p^\infty}$ IS
$\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary for $S = \{q^n\}$ ($q \ne 0$), refuting the paper's
claim for all $t \ge 0$. -/
theorem erratum_ex2_9_zero_isPhiDeltaSPrimary {p q : ℕ} (hp : p.Prime) (hq0 : q ≠ 0) :
    IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ (Rat.PruferGroup p))
      (IdealExpansion.radical ℤ) (Submonoid.powers (q : ℤ)) (pruferSubmodule p 0) 1 := by
  have hne : pruferSubmodule p 0 ≠ ⊤ := fun htop ↦ by
    have hmem : Rat.pruferGen p 1 ∈ (⊥ : Submodule ℤ (Rat.PruferGroup p)) := by
      rw [← pruferSubmodule_zero_eq_bot p, htop]
      exact mem_top
    rw [Submodule.mem_bot] at hmem
    exact Rat.pruferGen_one_ne_zero hp hmem
  have hdisj : Disjoint ((IdealExpansion.radical ℤ)
      ((pruferSubmodule p 0).colon Set.univ) : Set ℤ)
      ((Submonoid.powers (q : ℤ) : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.radical_apply, pruferSubmodule_colon_eq_bot hp,
      Ideal.radical_bot_of_isReduced, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    subst hr
    exact pow_ne_zero n (Int.natCast_ne_zero.mpr hq0) hn
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ ?_⟩
  rw [pruferSubmodule_zero_eq_bot] at ham hnot
  exact False.elim (hnot ham)

end Erratum3

/-! ### Erratum 4: Theorem (2) (`main.tex:278`) -/

section Erratum4

private lemma erratum4_colon_eq :
    (⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ = ⊥ := by
  ext a
  rw [mem_colon_univ_iff, Ideal.mem_bot]
  refine ⟨fun ha ↦ ?_, fun h m ↦ by simp [h]⟩
  simpa [zsmul_eq_mul] using congrArg Prod.snd (ha (0, 1))

/-- **Erratum 4 (`main.tex:278`, positive half)**: $\{0\} \le \mathbb{Z}_3 \times \mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{6\mathbb{Z}}$-$S$-primary associated to $s = 2$ for $S = \{2^n\}$. -/
theorem erratum_thm_IK_2_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ (ZMod 3 × ℤ))
      (IdealExpansion.sup ℤ (Ideal.span {(6 : ℤ)}))
      (Submonoid.powers (2 : ℤ)) (⊥ : Submodule ℤ (ZMod 3 × ℤ))
      ⟨(2 : ℤ), 1, pow_one 2⟩ := by
  have hcol : IdealExpansion.sup ℤ (Ideal.span {(6 : ℤ)})
      ((⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ) = Ideal.span {(6 : ℤ)} := by
    rw [IdealExpansion.sup_apply, erratum4_colon_eq, bot_sup_eq]
  have hdisj : Disjoint (IdealExpansion.sup ℤ (Ideal.span {(6 : ℤ)})
      ((⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ) : Set ℤ)
      ((Submonoid.powers (2 : ℤ) : Submonoid ℤ) : Set ℤ) := by
    rw [hcol, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← hn] at hr
    have h3 : 3 ∣ 2 ^ n :=
      Int.natCast_dvd_natCast.mp (dvd_trans (by decide : (3 : ℤ) ∣ 6) hr)
    have h32 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
    revert h32; decide
  refine ⟨bot_ne_top, hdisj, fun {a m} ham _ ↦ ?_⟩
  rcases m with ⟨m₁, m₂⟩
  have hm2 : a * m₂ = 0 := by simpa [zsmul_eq_mul] using congrArg Prod.snd ham
  rcases mul_eq_zero.mp hm2 with rfl | rfl
  · exact Or.inl (by simp)
  · have hm1 : (a : ZMod 3) * m₁ = 0 := by
      simpa [zsmul_eq_mul] using congrArg Prod.fst ham
    have hm_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hm_cases m₁ with rfl | hm1_eq | hm1_eq
    · refine Or.inr ?_
      change ((2 : ℤ) • ((0 : ZMod 3), (0 : ℤ)) : ZMod 3 × ℤ) = 0
      simp
    · refine Or.inl ?_
      rw [hm1_eq, mul_one] at hm1
      rw [hcol, Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hm1
      exact ⟨k, by rw [Nat.cast_ofNat] at hk; rw [hk]; ring⟩
    · refine Or.inl ?_
      have ha3 : (a : ZMod 3) = 0 := by
        rw [hm1_eq] at hm1
        calc
          (a : ZMod 3) = (a : ZMod 3) * ((2 : ZMod 3) * 2) := by
            rw [show (2 : ZMod 3) * 2 = 1 by decide, mul_one]
          _ = ((a : ZMod 3) * 2) * 2 := by ring
          _ = 0 := by rw [hm1, zero_mul]
      rw [hcol, Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha3
      exact ⟨k, by rw [Nat.cast_ofNat] at hk; rw [hk]; ring⟩

/-- **Erratum 4 (`main.tex:278`, counterexample half)**: The printed condition (2) using
$\delta((N : M) : s)$ instead of $(\delta(N : M) : s)$ fails at $a = 3$. -/
theorem erratum_thm_IK_2_printed_fails :
    ¬ (∀ a : ℤ,
        a ∉ IdealExpansion.sup ℤ (Ideal.span {(6 : ℤ)})
          (((⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ).colon {(2 : ℤ)}) →
        colonElem (⊥ : Submodule ℤ (ZMod 3 × ℤ)) a ≤
          colonElem (⊥ : Submodule ℤ (ZMod 3 × ℤ)) (2 : ℤ) ∨
        (colonElem (⊥ : Submodule ℤ (ZMod 3 × ℤ)) a : Set (ZMod 3 × ℤ)) =
          {m | a • m ∈ (SubmoduleReduction.empty ℤ (ZMod 3 × ℤ)).evalSet ⊥}) := by
  intro h
  have hcol2 : ((⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ).colon {(2 : ℤ)} = ⊥ := by
    rw [erratum4_colon_eq]
    ext r
    simp [mem_colon_singleton]
  have ha3 : (3 : ℤ) ∉ IdealExpansion.sup ℤ (Ideal.span {(6 : ℤ)})
      (((⊥ : Submodule ℤ (ZMod 3 × ℤ)).colon Set.univ).colon {(2 : ℤ)}) := by
    rw [hcol2, IdealExpansion.sup_apply, bot_sup_eq, Ideal.mem_span_singleton]
    decide
  rcases h 3 ha3 with hle | heq
  · have hmem3 : ((1 : ZMod 3), (0 : ℤ)) ∈ colonElem (⊥ : Submodule ℤ (ZMod 3 × ℤ)) 3 := by
      rw [mem_colonElem_iff]
      change ((3 : ℤ) • ((1 : ZMod 3), (0 : ℤ)) : ZMod 3 × ℤ) = 0
      rw [Prod.smul_mk]
      exact Prod.ext (by decide) (by norm_num)
    have hmem2 := hle hmem3
    rw [mem_colonElem_iff] at hmem2
    have h1 := congrArg Prod.fst hmem2
    revert h1; decide
  · have h0 : (0 : ZMod 3 × ℤ) ∈ {m : ZMod 3 × ℤ | (3 : ℤ) • m ∈
        (SubmoduleReduction.empty ℤ (ZMod 3 × ℤ)).evalSet ⊥} := by
      rw [← heq]
      exact (colonElem (⊥ : Submodule ℤ (ZMod 3 × ℤ)) 3).zero_mem
    exact SubmoduleReduction.mem_optToSet_none (R := ℤ) _ h0

end Erratum4

/-! ### Erratum 5: Theorem 2.17(2) (`main.tex:290`) -/

section Erratum5

/-- **Erratum 5 (`main.tex:290`, printed `(2)` holds)**: On $R = M = \mathbb{Z} \times
\mathbb{Z}_4$, $P = \{0\}$, and $S = \{(2, 2)^n\}$, the printed existential condition `(2)` holds
via $s' = (4, 0) = (2, 2)^2 \in S$. -/
theorem erratum_thm_2_17_printed_2_holds :
    ∀ L N : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4),
      mulMod L N ≤ (⊥ : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4)) →
      ¬ (((mulMod L N : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4)) : Set (ℤ × ZMod 4)) ⊆
        (SubmoduleReduction.empty (ℤ × ZMod 4) (ℤ × ZMod 4)).evalSet ⊥) →
      ∃ s' : Submonoid.powers ((2 : ℤ), (2 : ZMod 4)),
        (∀ n ∈ N,
          (s' : ℤ × ZMod 4) • n ∈ (SubmoduleExpansion.id (ℤ × ZMod 4) (ℤ × ZMod 4)) ⊥) ∨
        (∀ l ∈ L, (s' : ℤ × ZMod 4) • l ∈ (⊥ : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4))) := by
  intro L N hLN _
  refine ⟨⟨((4 : ℤ), (0 : ZMod 4)), 2, Prod.ext (by decide) (by decide)⟩, ?_⟩
  by_cases hL : ∀ l ∈ L, (l : ℤ × ZMod 4).1 = 0
  · refine Or.inr fun l hl ↦ ?_
    change (((4 : ℤ), (0 : ZMod 4)) : ℤ × ZMod 4) * l = (0, 0)
    rw [Prod.ext_iff]
    exact ⟨by simp [hL l hl], by simp⟩
  · push Not at hL
    obtain ⟨l, hlL, hl1⟩ := hL
    refine Or.inl fun n hnN ↦ ?_
    have hln : l • n ∈ (⊥ : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4)) := by
      apply hLN
      rw [mulMod_def]
      exact Submodule.smul_mem_smul (Submodule.mem_colon_univ_iff.mpr fun x ↦ by
        rw [smul_eq_mul, mul_comm]
        exact L.smul_mem x hlL) hnN
    have hn1 : n.1 = 0 := by
      have h1 : l.1 * n.1 = 0 := congrArg Prod.fst hln
      exact (mul_eq_zero.mp h1).resolve_left hl1
    change (((4 : ℤ), (0 : ZMod 4)) : ℤ × ZMod 4) * n = (0, 0)
    rw [Prod.ext_iff]
    exact ⟨by simp [hn1], by simp⟩

/-- **Erratum 5 (`main.tex:290`, `(1)` fails at fixed $s = (1, 1)$)**: For $P = \{0\} \le
\mathbb{Z} \times \mathbb{Z}_4$, $P$ is not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S$-primary
associated to $s = 1 \in S$. -/
theorem erratum_thm_2_17_not_isPhiDeltaSPrimary_one :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty (ℤ × ZMod 4) (ℤ × ZMod 4))
      (IdealExpansion.id (ℤ × ZMod 4)) (Submonoid.powers ((2 : ℤ), (2 : ZMod 4)))
      (⊥ : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4)) 1 := by
  intro hP
  have ham : (((0 : ℤ), (2 : ZMod 4)) : ℤ × ZMod 4) • ((0 : ℤ), (2 : ZMod 4)) ∈
      (⊥ : Submodule (ℤ × ZMod 4) (ℤ × ZMod 4)) := by
    change (((0 : ℤ), (2 : ZMod 4)) : ℤ × ZMod 4) * ((0 : ℤ), (2 : ZMod 4)) = (0, 0)
    exact Prod.ext rfl (by decide)
  rcases hP.2.2 ham (SubmoduleReduction.mem_optToSet_none _) with ha | hm
  · rw [IdealExpansion.id_apply, Submodule.colon_univ, OneMemClass.coe_one, one_mul,
      Ideal.mem_bot] at ha
    have h2 := congrArg Prod.snd ha
    revert h2; decide
  · rw [OneMemClass.coe_one, one_smul, Submodule.mem_bot] at hm
    have h2 := congrArg Prod.snd hm
    revert h2; decide

end Erratum5

/-! ### Erratum 6: Corollary 2.27 (`main.tex:353-355`) -/

section Erratum6

private lemma zmod6_two_pow_ne_zero (n : ℕ) : (2 : ZMod 6) ^ n ≠ 0 := by
  have hcases : (2 : ZMod 6) ^ n = 1 ∨ (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := by
    induction n with
    | zero => exact Or.inl (pow_zero 2)
    | succ k ih =>
      rw [pow_succ]
      rcases ih with hk | hk | hk <;> rw [hk]
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inl (by decide))
  rcases hcases with h | h | h <;> rw [h] <;> decide

/-- The ideal $N = \{0\} \times 2\mathbb{Z}_6$ of $\mathbb{Z} \times \mathbb{Z}_6$. -/
def erratum6_I : Ideal (ℤ × ZMod 6) :=
  Ideal.prod ⊥ (Ideal.span {(2 : ZMod 6)})

/-- **Erratum 6 (`main.tex:353-355`, positive half)**: $N = \{0\} \times 2\mathbb{Z}_6$ is
$\phi_0$-$\delta_{\mathrm{id}}$-$S$-primary associated to $s_1 = (2, 0)$ for $S = \{(2, 0)^n\}$. -/
theorem erratum_cor_2_27_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.zero (ℤ × ZMod 6) (ℤ × ZMod 6))
      (IdealExpansion.id (ℤ × ZMod 6)) (Submonoid.powers ((2 : ℤ), (0 : ZMod 6)))
      (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6))
      ⟨((2 : ℤ), (0 : ZMod 6)), 1, pow_one _⟩ := by
  have hne : (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℤ × ZMod 6) ∈ erratum6_I := htop ▸ mem_top
    exact one_ne_zero h1.1
  have hdisj : Disjoint ((IdealExpansion.id (ℤ × ZMod 6))
      ((erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)).colon Set.univ) : Set (ℤ × ZMod 6))
      ((Submonoid.powers ((2 : ℤ), (0 : ZMod 6)) : Submonoid (ℤ × ZMod 6)) :
        Set (ℤ × ZMod 6)) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    rw [SetLike.mem_coe, erratum6_I, Ideal.mem_prod, Ideal.mem_bot] at hr
    dsimp only at hn
    rw [← hn] at hr
    exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) (by simpa using hr.1)
  refine ⟨hne, hdisj, fun {a m} ham _ ↦ ?_⟩
  have h1 : a.1 * m.1 = 0 := ham.1
  rcases mul_eq_zero.mp h1 with ha1 | hm1
  · refine Or.inl ?_
    rw [IdealExpansion.id_apply, Submodule.colon_univ]
    change (((2 : ℤ), (0 : ZMod 6)) * a) ∈ erratum6_I
    rw [erratum6_I, Ideal.mem_prod]
    exact ⟨by simp [ha1], by simp⟩
  · refine Or.inr ?_
    change (((2 : ℤ), (0 : ZMod 6)) • m) ∈ erratum6_I
    rw [erratum6_I, Ideal.mem_prod, Ideal.mem_bot]
    exact ⟨by simp [hm1], by simp⟩

/-- **Erratum 6 (`main.tex:353-355`, negative half at $s_2 = (1, 1)$)**: $N$ is not
$\delta_{\mathrm{id}}$-$S$-primary associated to $s_2 = (1, 1)$. -/
theorem erratum_cor_2_27_not_isDeltaSPrimary :
    ¬ IsDeltaSPrimary (IdealExpansion.id (ℤ × ZMod 6))
      (Submonoid.powers ((2 : ℤ), (0 : ZMod 6)))
      (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) 1 := by
  intro hN
  have ham : (((0 : ℤ), (1 : ZMod 6)) : ℤ × ZMod 6) • ((1 : ℤ), (2 : ZMod 6)) ∈
      (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) := by
    change (((0 : ℤ), (1 : ZMod 6)) * ((1 : ℤ), (2 : ZMod 6))) ∈ erratum6_I
    rw [erratum6_I, Ideal.mem_prod, Ideal.mem_bot]
    exact ⟨by simp, Ideal.subset_span (by simp)⟩
  rcases hN.2.2 ham with ha | hm
  · rw [IdealExpansion.id_apply, Submodule.colon_univ, OneMemClass.coe_one, one_mul] at ha
    change ((0 : ℤ), (1 : ZMod 6)) ∈ erratum6_I at ha
    rw [erratum6_I, Ideal.mem_prod, Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha.2
    have hex : ∃ x : ZMod 6, (1 : ZMod 6) = 2 * x := ⟨c, hc⟩
    revert hex; decide
  · rw [OneMemClass.coe_one, one_smul] at hm
    change ((1 : ℤ), (2 : ZMod 6)) ∈ erratum6_I at hm
    rw [erratum6_I, Ideal.mem_prod, Ideal.mem_bot] at hm
    exact one_ne_zero hm.1

/-- **Erratum 6 (`main.tex:353-355`, radical mismatch)**: $\sqrt{\phi_0(N)} = \sqrt{0} \ne
\sqrt{N}$ in $\mathbb{Z} \times \mathbb{Z}_6$. -/
theorem erratum_cor_2_27_primeRadical_ne :
    primeRadical (⊥ : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) ≠
      primeRadical (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) := by
  intro heq
  have hmem : ((0 : ℤ), (2 : ZMod 6)) ∈
      primeRadical (erratum6_I : Submodule (ℤ × ZMod 6) (ℤ × ZMod 6)) := by
    refine le_primeRadical _ ?_
    change ((0 : ℤ), (2 : ZMod 6)) ∈ erratum6_I
    rw [erratum6_I, Ideal.mem_prod, Ideal.mem_bot]
    exact ⟨rfl, Ideal.subset_span rfl⟩
  rw [← heq, primeRadical_ideal_eq, Ideal.mem_radical_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [Ideal.mem_bot] at hn
  exact zmod6_two_pow_ne_zero n (congrArg Prod.snd hn)

end Erratum6

/-! ### Erratum 7: Proposition 2.28(2) (`main.tex:368`) -/

section Erratum7

/-- Idempotent reduction $\phi(K) = K \cap 4\mathbb{Z}$ on $\mathbb{Z}$. -/
@[expose] def inf4Reduction : SubmoduleReduction ℤ ℤ where
  toFun K := some (K ⊓ Ideal.span {(4 : ℤ)})
  mono' h := SetLike.coe_subset_coe.mpr (inf_le_inf_right _ h)
  le_apply' _ := SetLike.coe_subset_coe.mpr inf_le_left

private lemma inf4Reduction_idem (N L : Submodule ℤ ℤ) (h : inf4Reduction N = some L) :
    inf4Reduction L = some L := by
  have hL : N ⊓ Ideal.span {(4 : ℤ)} = L := Option.some.inj h
  change some (L ⊓ Ideal.span {(4 : ℤ)}) = some L
  congr 1
  rw [← hL, inf_assoc, inf_idem]

/-- **Erratum 7 (`main.tex:368`, `(1)` holds)**: With $S = \mathbb{Z} \setminus \{0\}$ and
$\phi(K) = K \cap 4\mathbb{Z}$, every $\phi$-$\delta_{\mathrm{id}}$-$S$-primary submodule of
$\mathbb{Z}$ is $\delta_{\mathrm{id}}$-primary. -/
theorem erratum_prop_2_28_lhs_holds :
    inf4Reduction ≠ SubmoduleReduction.empty ℤ ℤ ∧
      (∀ N L : Submodule ℤ ℤ, inf4Reduction N = some L → inf4Reduction L = some L) ∧
      ∀ (N : Submodule ℤ ℤ) (s : nonZeroDivisors ℤ),
        IsPhiDeltaSPrimary inf4Reduction (IdealExpansion.id ℤ) (nonZeroDivisors ℤ) N s →
        IsDeltaPrimary (IdealExpansion.id ℤ) N := by
  refine ⟨fun h ↦ ?_, inf4Reduction_idem, fun N _ hN ↦ ?_⟩
  · have hbot := congrFun (congrArg SubmoduleReduction.toFun h) ⊥
    cases hbot
  have hN_bot : N = ⊥ := by
    rw [eq_bot_iff]
    intro x hxN
    by_contra hx0
    have hcol : x ∈ N.colon Set.univ := by
      rw [mem_colon_univ_iff]
      intro y
      rw [smul_eq_mul, mul_comm]
      exact N.smul_mem y hxN
    exact Set.disjoint_left.mp hN.2.1 hcol (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)
  rw [hN_bot]
  refine ⟨bot_ne_top, fun {a m} ham ↦ ?_⟩
  rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at ham
  rcases ham with rfl | rfl
  · exact Or.inr (by simp)
  · exact Or.inl rfl

/-- **Erratum 7 (`main.tex:368`, printed `(2)` fails)**: $\phi(4\mathbb{Z}) = 4\mathbb{Z}$ is not
$\delta_{\mathrm{id}}$-primary in $\mathbb{Z}$. -/
theorem erratum_prop_2_28_rhs_fails :
    ¬ ∀ N L : Submodule ℤ ℤ, inf4Reduction N = some L →
      IsDeltaPrimary (IdealExpansion.id ℤ) L := by
  intro h
  have h4 := h (Ideal.span {(4 : ℤ)}) (Ideal.span {(4 : ℤ)}) (by
    change some ((Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) ⊓ Ideal.span {(4 : ℤ)}) = _
    rw [inf_idem])
  have ham : (2 : ℤ) • (2 : ℤ) ∈ (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) := by
    rw [smul_eq_mul, Ideal.mem_span_singleton]
    decide
  rcases h4.2 ham with hm | ha
  · rw [Ideal.mem_span_singleton] at hm
    omega
  · rw [IdealExpansion.id_apply, Submodule.colon_univ, Ideal.mem_span_singleton] at ha
    omega

end Erratum7

/-! ### Erratum 8: Theorems 4.1 and 4.2 (`main.tex:515-532`) -/

section Erratum8

open scoped ProdModule

/-- **Erratum 8a (`main.tex:515-518`, Theorem 4.1)**: When $\phi_2(M_2) = M_2$, the product
$4\mathbb{Z} \times \mathbb{Z}$ is $\phi_\times$-$\delta_{\mathrm{id}}$-$\{(1, 1)\}$-primary for
$\phi_1 = \phi_2 = \phi_{\mathrm{id}}$, even though $4\mathbb{Z}$ is not
$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem erratum_thm_4_1_lhs_holds :
    IsPhiDeltaSPrimary
      (submoduleReductionProd (SubmoduleReduction.id ℤ ℤ) (SubmoduleReduction.id ℤ ℤ))
      (idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
      ((⊥ : Submonoid ℤ).prod (⊥ : Submonoid ℤ))
      (prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ)) 1 := by
  have hne : prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ) ≠ ⊤ := by
    intro htop
    have h1 : ((1 : ℤ), (1 : ℤ)) ∈
        prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ) :=
      htop ▸ mem_top
    rw [mem_prodSubmodule] at h1
    have hd : (4 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp h1.1
    omega
  have hdisj : Disjoint
      ((idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
        ((prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ)
          (⊤ : Submodule ℤ ℤ)).colon Set.univ) : Set (ℤ × ℤ))
      (((⊥ : Submonoid ℤ).prod (⊥ : Submonoid ℤ) : Submonoid (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rw [colon_univ_prodSubmodule, Submodule.colon_univ, Submodule.top_colon,
      idealExpansionProd_apply, IdealExpansion.id_apply, IdealExpansion.id_apply,
      Set.disjoint_left]
    rintro ⟨r₁, r₂⟩ ⟨hr₁, _⟩ ⟨h1, _⟩
    rw [Submonoid.coe_bot, Set.mem_singleton_iff] at h1
    subst h1
    have hd : (4 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hr₁
    omega
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ False.elim (hnot ?_)⟩
  rwa [evalSet_submoduleReductionProd, SubmoduleReduction.evalSet_id,
    SubmoduleReduction.evalSet_id, ← coe_prodSubmodule]

/-- **Erratum 8a (`main.tex:515-518`, Theorem 4.1)**: $4\mathbb{Z} \le \mathbb{Z}$ is not
$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem erratum_thm_4_1_rhs_fails :
    ¬ IsDeltaSPrimary (IdealExpansion.id ℤ) (⊥ : Submonoid ℤ)
      (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) 1 := by
  intro h
  have ham : (2 : ℤ) • (2 : ℤ) ∈ (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) := by
    rw [smul_eq_mul, Ideal.mem_span_singleton]
    decide
  rcases h.2.2 ham with ha | hm
  · rw [IdealExpansion.id_apply, Submodule.colon_univ, OneMemClass.coe_one, one_mul,
      Ideal.mem_span_singleton] at ha
    omega
  · rw [OneMemClass.coe_one, one_smul, Ideal.mem_span_singleton] at hm
    omega

/-- **Erratum 8b (`main.tex:529-532`, Theorem 4.2)**: When $\phi_2(M_2) \ne M_2$ ($\phi_2 =
\phi_\emptyset$), $4\mathbb{Z} \le \mathbb{Z}$ is
$\phi_{\mathrm{id}}$-$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem erratum_thm_4_2_rhs_holds :
    IsPhiDeltaSPrimary (SubmoduleReduction.id ℤ ℤ) (IdealExpansion.id ℤ) (⊥ : Submonoid ℤ)
      (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) 1 := by
  have hne : (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) ≠ ⊤ := fun htop ↦ by
    have hd : (4 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ mem_top)
    omega
  have hdisj : Disjoint ((IdealExpansion.id ℤ)
      ((Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((⊥ : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    intro r hr h1
    rw [Submonoid.coe_bot, Set.mem_singleton_iff] at h1
    subst h1
    have hd : (4 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hr
    omega
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ False.elim (hnot ham)⟩

/-- **Erratum 8b (`main.tex:529-532`, Theorem 4.2)**: For $\phi_1 = \phi_{\mathrm{id}}$,
$\phi_2 = \phi_\emptyset$, $4\mathbb{Z} \times \mathbb{Z}$ is not
$\phi_\times$-$\delta_{\mathrm{id}}$-$\{(1, 1)\}$-primary. -/
theorem erratum_thm_4_2_lhs_fails :
    ¬ IsPhiDeltaSPrimary
      (submoduleReductionProd (SubmoduleReduction.id ℤ ℤ) (SubmoduleReduction.empty ℤ ℤ))
      (idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
      ((⊥ : Submonoid ℤ).prod (⊥ : Submonoid ℤ))
      (prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ)) 1 := by
  intro h
  have ham : ((2 : ℤ), (1 : ℤ)) • ((2 : ℤ), (1 : ℤ)) ∈
      prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ) := by
    rw [mem_prodSubmodule, ProdModule.prod_smul_def, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨dvd_rfl, trivial⟩
  have hnotφ : ((2 : ℤ), (1 : ℤ)) • ((2 : ℤ), (1 : ℤ)) ∉
      (submoduleReductionProd (SubmoduleReduction.id ℤ ℤ)
        (SubmoduleReduction.empty ℤ ℤ)).evalSet
        (prodSubmodule (Ideal.span {(4 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ)) := by
    rw [evalSet_submoduleReductionProd, SubmoduleReduction.evalSet_empty, Set.prod_empty]
    exact Set.notMem_empty _
  rcases h.2.2 ham hnotφ with ha | hm
  · rw [colon_univ_prodSubmodule, Submodule.colon_univ, Submodule.top_colon,
      idealExpansionProd_apply, IdealExpansion.id_apply, OneMemClass.coe_one, one_mul,
      Ideal.mem_prod, Ideal.mem_span_singleton] at ha
    omega
  · rw [OneMemClass.coe_one, one_smul, mem_prodSubmodule, Ideal.mem_span_singleton] at hm
    omega

end Erratum8

/-! ### Erratum 9: Submonoid inclusion remark (`main.tex:385`) -/

section Erratum9

/-- **Erratum 9 (`main.tex:385`, positive half)**: $2\mathbb{Z} \le \mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$\{1\}$-primary associated to $s = 1$. -/
theorem erratum_mono_submonoid_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ)
      (⊥ : Submonoid ℤ) (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) 1 := by
  have hne : (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) ≠ ⊤ := fun htop ↦ by
    have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ mem_top)
    omega
  have hdisj : Disjoint ((IdealExpansion.id ℤ)
      ((Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((⊥ : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    intro r hr h1
    rw [Submonoid.coe_bot, Set.mem_singleton_iff] at h1
    subst h1
    have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hr
    omega
  refine ⟨hne, hdisj, fun {a m} ham _ ↦ ?_⟩
  rw [smul_eq_mul, Ideal.mem_span_singleton] at ham
  rcases (int_prime_of_nat' (by decide : Nat.Prime 2)).dvd_or_dvd ham with ha | hm
  · exact Or.inl (by simpa [Ideal.mem_span_singleton] using ha)
  · exact Or.inr (by simpa [Ideal.mem_span_singleton] using hm)

/-- **Erratum 9 (`main.tex:385`, counterexample half)**: Although $\{1\} \subseteq \{2^n\}$,
$2\mathbb{Z} \le \mathbb{Z}$ is not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S_2$-primary for
$S_2 = \{2^n\}$ because $2 \in \delta_{\mathrm{id}}(2\mathbb{Z} : \mathbb{Z}) \cap S_2$. -/
theorem erratum_mono_submonoid_not_isPhiDeltaSPrimary (s : Submonoid.powers (2 : ℤ)) :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ)
      (Submonoid.powers (2 : ℤ)) (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) s := by
  intro hN
  have hmem : (2 : ℤ) ∈ (IdealExpansion.id ℤ)
      ((Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ).colon Set.univ) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Set.disjoint_left.mp hN.2.1 hmem ⟨1, pow_one _⟩

end Erratum9

/-! ### Joint Non-Vacuity Witnesses for Repaired Main Theorems -/

section NonVacuity

private lemma three_span_ne_top : (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) ≠ ⊤ := fun htop ↦ by
  have hd : (3 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ mem_top)
  omega

private lemma three_span_disjoint_powers_two :
    Disjoint ((IdealExpansion.id ℤ)
      ((Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((Submonoid.powers (2 : ℤ) : Submonoid ℤ) : Set ℤ) := by
  rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
  rintro r hr ⟨n, hn⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← hn] at hr
  have h3 : 3 ∣ 2 ^ n := Int.natCast_dvd_natCast.mp hr
  have h32 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  revert h32; decide

private lemma three_span_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ)
      (Submonoid.powers (2 : ℤ)) (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) 1 := by
  refine ⟨three_span_ne_top, three_span_disjoint_powers_two, fun {a m} ham _ ↦ ?_⟩
  rw [smul_eq_mul, Ideal.mem_span_singleton] at ham
  rcases (int_prime_of_nat' (by decide : Nat.Prime 3)).dvd_or_dvd ham with ha | hm
  · exact Or.inl (by simpa [Ideal.mem_span_singleton] using ha)
  · exact Or.inr (by simpa [Ideal.mem_span_singleton] using hm)

/-- Joint non-vacuity check for Theorem 2.16 (, `isPhiDeltaSPrimary_tfae`): all
hypotheses hold jointly on $3\mathbb{Z} \le \mathbb{Z}$ with $S = \{2^n\}$, yielding all three
equivalent conditions. -/
theorem nonvacuity_isPhiDeltaSPrimary_tfae :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ)
      (Submonoid.powers (2 : ℤ)) (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) 1 ∧
    (∀ a : ℤ, (1 : ℤ) * a ∉ (IdealExpansion.id ℤ)
      ((Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ).colon Set.univ) →
      colonElem (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) a ≤
        colonElem (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) (1 : ℤ) ∨
      (colonElem (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) a : Set ℤ) =
        {m : ℤ | a • m ∈ (SubmoduleReduction.empty ℤ ℤ).evalSet
          (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ)}) := by
  have htfae := isPhiDeltaSPrimary_tfae (φ := SubmoduleReduction.empty ℤ ℤ)
    (δ := IdealExpansion.id ℤ) (S := Submonoid.powers (2 : ℤ))
    (N := (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ)) (s := 1)
    three_span_ne_top three_span_disjoint_powers_two
  exact ⟨three_span_isPhiDeltaSPrimary, (htfae.out 1 2).mp three_span_isPhiDeltaSPrimary⟩

/-- Joint non-vacuity check for Theorem 2.17 (`isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`):
all hypotheses hold jointly on $3\mathbb{Z} \le \mathbb{Z}$. -/
theorem nonvacuity_mulMod_of_isMultiplication :
    ∀ L N : Submodule ℤ ℤ, mulMod L N ≤ (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) →
      ¬ ((mulMod L N : Submodule ℤ ℤ) : Set ℤ) ⊆
        (SubmoduleReduction.empty ℤ ℤ).evalSet (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) →
      (∀ n ∈ N, (1 : ℤ) • n ∈ (SubmoduleExpansion.id ℤ ℤ) (Ideal.span {(3 : ℤ)})) ∨
      (∀ l ∈ L, (1 : ℤ) • l ∈ (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ)) :=
  (isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication (φ := SubmoduleReduction.empty ℤ ℤ)
    (δ := SubmoduleExpansion.id ℤ ℤ) (δ_R := IdealExpansion.id ℤ)
    (S := Submonoid.powers (2 : ℤ)) (P := (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ))
    (s := 1) rfl three_span_disjoint_powers_two).mp three_span_isPhiDeltaSPrimary

/-- Joint non-vacuity check for Corollary 2.27
(`IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary`) on the multiplication
$\mathbb{Z}$-module $\mathbb{Z}_{12}$ (`ex2_24_N = \langle 4 \rangle`). -/
theorem nonvacuity_cor_2_27 :
    ∃ L : Submodule ℤ (ZMod 12),
      idealSmulReduction ℤ (ZMod 12) (ex2_24_N.colon Set.univ) ex2_24_N = some L ∧
      primeRadical L = primeRadical ex2_24_N := by
  have : IsMultiplicationModule ℤ (ZMod 12) :=
    IsMultiplicationModule.of_span_singleton_eq_top (by
      rw [eq_top_iff]
      intro m _
      rw [Submodule.mem_span_singleton]
      exact ⟨(m.val : ℤ), by rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩)
  exact ex2_24_isPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary ex2_24_not_isDeltaSPrimary

/-- Joint non-vacuity check for Proposition 2.28
(`forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff`) on $\mathbb{Z}$ with $S = \mathbb{Z}
\setminus \{0\}$, $\delta = \delta_{\mathrm{id}}$, and the non-empty idempotent reduction
$\phi_0$: verifies $\phi_0 \ne \phi_\emptyset$, idempotence, non-trivial primary witness
$\{0\} \le \mathbb{Z}$, and the truth of both sides of the equivalence. -/
theorem nonvacuity_prop_2_28 :
    SubmoduleReduction.zero ℤ ℤ ≠ SubmoduleReduction.empty ℤ ℤ ∧
      (∀ N L : Submodule ℤ ℤ,
        SubmoduleReduction.zero ℤ ℤ N = some L → SubmoduleReduction.zero ℤ ℤ L = some L) ∧
      IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ ℤ) (IdealExpansion.id ℤ)
        (nonZeroDivisors ℤ) (⊥ : Submodule ℤ ℤ) 1 ∧
      (∀ (N : Submodule ℤ ℤ) (s : nonZeroDivisors ℤ),
        IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ ℤ) (IdealExpansion.id ℤ)
          (nonZeroDivisors ℤ) N s →
        IsDeltaPrimary (IdealExpansion.id ℤ) N) ∧
      ((∀ (N L : Submodule ℤ ℤ), SubmoduleReduction.zero ℤ ℤ N = some L → L ≠ ⊤ →
          Disjoint ((IdealExpansion.id ℤ) (L.colon Set.univ) : Set ℤ)
            ((nonZeroDivisors ℤ : Submonoid ℤ) : Set ℤ) →
          IsDeltaPrimary (IdealExpansion.id ℤ) L) ∧
        ∀ (N : Submodule ℤ ℤ) (s : nonZeroDivisors ℤ),
          IsDeltaSPrimary (IdealExpansion.id ℤ) (nonZeroDivisors ℤ) N s →
          IsDeltaPrimary (IdealExpansion.id ℤ) N) := by
  have hne_phi : SubmoduleReduction.zero ℤ ℤ ≠ SubmoduleReduction.empty ℤ ℤ := fun h ↦ by
    have hbot := congrFun (congrArg SubmoduleReduction.toFun h) ⊥
    cases hbot
  have hidem : ∀ N L : Submodule ℤ ℤ,
      SubmoduleReduction.zero ℤ ℤ N = some L → SubmoduleReduction.zero ℤ ℤ L = some L := by
    intro N L h
    cases Option.some.inj h
    rfl
  have hbot_disj : Disjoint ((IdealExpansion.id ℤ) ((⊥ : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((nonZeroDivisors ℤ : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    intro r hr hS
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    exact mem_nonZeroDivisors_iff_ne_zero.mp hS hr
  have hbot_prim : IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ ℤ) (IdealExpansion.id ℤ)
      (nonZeroDivisors ℤ) (⊥ : Submodule ℤ ℤ) 1 := by
    refine ⟨bot_ne_top, hbot_disj, fun {a m} ham _ ↦ ?_⟩
    rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at ham
    rcases ham with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  have hlhs : ∀ (N : Submodule ℤ ℤ) (s : nonZeroDivisors ℤ),
      IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ ℤ) (IdealExpansion.id ℤ)
        (nonZeroDivisors ℤ) N s →
      IsDeltaPrimary (IdealExpansion.id ℤ) N := by
    intro N _ hN
    have hN_bot : N = ⊥ := by
      rw [eq_bot_iff]
      intro x hxN
      by_contra hx0
      have hcol : x ∈ N.colon Set.univ := by
        rw [mem_colon_univ_iff]
        intro y
        rw [smul_eq_mul, mul_comm]
        exact N.smul_mem y hxN
      exact Set.disjoint_left.mp hN.2.1 hcol (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)
    rw [hN_bot]
    refine ⟨bot_ne_top, fun {a m} ham ↦ ?_⟩
    rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at ham
    rcases ham with rfl | rfl
    · exact Or.inr (by simp)
    · exact Or.inl rfl
  refine ⟨hne_phi, hidem, hbot_prim, hlhs,
    (forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff hidem).mp hlhs⟩

/-- Joint non-vacuity check for Theorem 2.34 (`isPhiDeltaSPrimary_tfae_localized'`): all eight
compatibility hypotheses hold jointly on $X \mathbb{Z}[X]$ localized at $S = \{2^n\}$. -/
theorem nonvacuity_tfae_localized :
    IsPhiDeltaPrimary
      (SubmoduleReduction.empty
        (Localization (Submonoid.powers (Polynomial.C (2 : ℤ))))
        (Localization (Submonoid.powers (Polynomial.C (2 : ℤ)))))
      (IdealExpansion.id (Localization (Submonoid.powers (Polynomial.C (2 : ℤ)))))
      ((Ideal.span {Polynomial.X} : Submodule (Polynomial ℤ) (Polynomial ℤ)).localized'
        (Localization (Submonoid.powers (Polynomial.C (2 : ℤ))))
        (Submonoid.powers (Polynomial.C (2 : ℤ)))
        (Algebra.linearMap (Polynomial ℤ)
          (Localization (Submonoid.powers (Polynomial.C (2 : ℤ)))))) := by
  let S := Submonoid.powers (Polynomial.C (2 : ℤ))
  let R_S := Localization S
  let f : Polynomial ℤ →ₗ[Polynomial ℤ] R_S := Algebra.linearMap (Polynomial ℤ) R_S
  let N : Submodule (Polynomial ℤ) (Polynomial ℤ) := Ideal.span {Polynomial.X}
  have : IsLocalizedModule S f := by
    rw [_root_.isLocalizedModule_iff_isLocalization']
    infer_instance
  have hne : N ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : Polynomial ℤ) ∈ N := htop ▸ mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hq
    simp at hc
  have hdisj : Disjoint
      ((IdealExpansion.id (Polynomial ℤ)) (N.colon Set.univ) : Set (Polynomial ℤ))
      (S : Set (Polynomial ℤ)) := by
    rw [IdealExpansion.id_apply, Submodule.colon_univ, Set.disjoint_left]
    rintro p hp ⟨n, hn⟩
    dsimp only at hn
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
    have hc := congrArg (fun r : Polynomial ℤ ↦ r.coeff 0) (hn.trans hq)
    rw [← Polynomial.C_pow, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero] at hc
    exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hc
  have hN : IsPhiDeltaSPrimary (SubmoduleReduction.empty (Polynomial ℤ) (Polynomial ℤ))
      (IdealExpansion.id (Polynomial ℤ)) S N 1 := by
    refine ⟨hne, hdisj, fun {a m} ham _ ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mem_span_singleton] at ham
    obtain ⟨q, hq⟩ := ham
    have hc : a.coeff 0 * m.coeff 0 = 0 := by
      have h0 := congrArg (fun r : Polynomial ℤ ↦ r.coeff 0) hq
      simpa using h0
    rcases mul_eq_zero.mp hc with ha0 | hm0
    · refine Or.inl ?_
      rw [IdealExpansion.id_apply, Submodule.colon_univ, OneMemClass.coe_one, one_mul,
        Ideal.mem_span_singleton]
      exact Polynomial.X_dvd_iff.mpr ha0
    · refine Or.inr ?_
      rw [OneMemClass.coe_one, one_smul, Ideal.mem_span_singleton]
      exact Polynomial.X_dvd_iff.mpr hm0
  have htfae := isPhiDeltaSPrimary_tfae_localized' (R_S := R_S) (S := S) (M_S := R_S) (f := f)
    (φ := SubmoduleReduction.empty (Polynomial ℤ) (Polynomial ℤ))
    (φ_S := SubmoduleReduction.empty R_S R_S)
    (δ := IdealExpansion.id (Polynomial ℤ)) (δ_S := IdealExpansion.id R_S) (N := N)
    ((reductionLocalizedCompat_def R_S S f).mpr fun _ ↦ rfl)
    ((expansionLocalizedCompat_def R_S S).mpr fun _ ↦ rfl)
    hdisj (fun _ ↦ rfl) (fun _ ↦ by ext; simp) rfl (s := 1) (by ext; simp)
    (fun _ _ ↦ Set.Subset.rfl)
  have hres := (htfae.out 1 3).mp hN
  exact hres.1

/-- Joint non-vacuity check for Theorem 3.3 (`phiDeltaSPrimaryQuotientOrderIso`): $6\mathbb{Z} \le
3\mathbb{Z} \le \mathbb{Z}$ yields a genuine order-isomorphism image in
$\mathbb{Z} / 6\mathbb{Z}$. -/
theorem nonvacuity_quotient_orderIso :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ (ℤ ⧸ (Ideal.span {(6 : ℤ)})))
      (IdealExpansion.id ℤ) ⊥
      (Submodule.map (Ideal.span {(6 : ℤ)} : Submodule ℤ ℤ).mkQ
        (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ)) 1 := by
  have hle : (Ideal.span {(6 : ℤ)} : Submodule ℤ ℤ) ≤ Ideal.span {(3 : ℤ)} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    decide
  have h3 : IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.id ℤ) ⊥
      (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) 1 := by
    refine ⟨three_span_ne_top, three_span_disjoint_powers_two.mono_right (by simp),
      fun {a m} ham _ ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mem_span_singleton] at ham
    rcases (int_prime_of_nat' (by decide : Nat.Prime 3)).dvd_or_dvd ham with ha | hm
    · exact Or.inl (by simpa [Ideal.mem_span_singleton] using ha)
    · exact Or.inr (by simpa [Ideal.mem_span_singleton] using hm)
  let e := phiDeltaSPrimaryQuotientOrderIso (Ideal.span {(6 : ℤ)} : Submodule ℤ ℤ)
    (φ := SubmoduleReduction.empty ℤ ℤ)
    (φ' := SubmoduleReduction.empty ℤ (ℤ ⧸ (Ideal.span {(6 : ℤ)})))
    (isPhiHom_def.mpr fun _ ↦ rfl) (IdealExpansion.id ℤ) ⊥ 1
  exact (e ⟨Ideal.span {(3 : ℤ)}, hle, h3⟩).2

/-- Joint non-vacuity check for Theorems 4.1 and 4.2 on $3\mathbb{Z} \times \mathbb{Z}$. -/
theorem nonvacuity_direct_products :
    IsPhiDeltaSPrimary
        (submoduleReductionProd (SubmoduleReduction.empty ℤ ℤ) (SubmoduleReduction.empty ℤ ℤ))
        (idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
        ((Submonoid.powers (2 : ℤ)).prod (⊥ : Submonoid ℤ))
        (prodSubmodule (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ))
        ⟨(1, 1), Submonoid.one_mem _, Submonoid.one_mem _⟩ ∧
      IsPhiDeltaSPrimary
        (submoduleReductionProd (SubmoduleReduction.empty ℤ ℤ) (SubmoduleReduction.id ℤ ℤ))
        (idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
        ((Submonoid.powers (2 : ℤ)).prod (⊥ : Submonoid ℤ))
        (prodSubmodule (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ))
        ⟨(1, 1), Submonoid.one_mem _, Submonoid.one_mem _⟩ := by
  have h1 : IsDeltaSPrimary (IdealExpansion.id ℤ) (Submonoid.powers (2 : ℤ))
      (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) 1 :=
    (isDeltaSPrimary_iff_isPhiDeltaSPrimary).mpr three_span_isPhiDeltaSPrimary
  have hprod : IsDeltaSPrimary (idealExpansionProd (IdealExpansion.id ℤ) (IdealExpansion.id ℤ))
      ((Submonoid.powers (2 : ℤ)).prod (⊥ : Submonoid ℤ))
      (prodSubmodule (Ideal.span {(3 : ℤ)} : Submodule ℤ ℤ) (⊤ : Submodule ℤ ℤ))
      ⟨(1, 1), Submonoid.one_mem _, Submonoid.one_mem _⟩ := by
    refine ⟨fun htop ↦ three_span_ne_top (prodSubmodule_eq_top_iff.mp htop).1, ?_,
      fun {a m} ham ↦ ?_⟩
    · rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
        IdealExpansion.id_apply, IdealExpansion.id_apply, Set.disjoint_left]
      rintro ⟨r₁, r₂⟩ ⟨hr₁, _⟩ ⟨hs₁, _⟩
      exact Set.disjoint_left.mp three_span_disjoint_powers_two hr₁ hs₁
    · rw [mem_prodSubmodule, ProdModule.prod_smul_def] at ham
      rcases h1.2.2 ham.1 with ha | hm
      · refine Or.inl ?_
        rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
          IdealExpansion.id_apply, IdealExpansion.id_apply]
        exact ⟨ha, trivial⟩
      · exact Or.inr ⟨hm, trivial⟩
  have hne : (SubmoduleReduction.empty ℤ ℤ).evalSet ⊤ ≠ (⊤ : Set ℤ) := by
    rw [SubmoduleReduction.evalSet_empty]
    intro h
    have hmem : (0 : ℤ) ∈ (⊤ : Set ℤ) := trivial
    rw [← h] at hmem
    exact hmem
  refine ⟨(isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top
    (φ₁ := SubmoduleReduction.empty ℤ ℤ) (φ₂ := SubmoduleReduction.empty ℤ ℤ)
    (δ₁ := IdealExpansion.id ℤ) (δ₂ := IdealExpansion.id ℤ)
    (S₁ := Submonoid.powers (2 : ℤ)) (S₂ := ⊥)
    (N₁ := Ideal.span {(3 : ℤ)}) (s₁ := 1) (s₂ := 1) hne).mpr ⟨h1, hprod⟩, ?_⟩
  exact (isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top
    (φ₁ := SubmoduleReduction.empty ℤ ℤ) (φ₂ := SubmoduleReduction.id ℤ ℤ)
    (δ₁ := IdealExpansion.id ℤ) (δ₂ := IdealExpansion.id ℤ)
    (S₁ := Submonoid.powers (2 : ℤ)) (S₂ := ⊥)
    (N₁ := Ideal.span {(3 : ℤ)}) (s₁ := 1) (s₂ := 1)
    (SubmoduleReduction.evalSet_id (R := ℤ) (M := ℤ) ⊤)).mpr three_span_isPhiDeltaSPrimary

end NonVacuity

end Papers.arxiv_2307_16175
