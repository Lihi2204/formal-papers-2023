module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shadi Shaqaqha and Nadeen Kdaisat, "Extraction Algorithm of Hom-Lie Algebras Based on Solvable
and Nilpotent Groups", arXiv:2303.14826 (arXiv:2303.14826v2),
https://arxiv.org/abs/2303.14826. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_14826.Solvable

/-!
# Nilpotent Hom-Lie Algebras (Section 4)

Formalization of Section 4 of *Extraction Algorithm of Hom-Lie Algebras Based on Solvable and
Nilpotent Groups* (`arXiv:2303.14826v2`) by Shadi Shaqaqha and Nadeen Kdaisat (with the final two
polynomial subalgebra examples in `Papers.arxiv_2303_14826.PolynomialExamples`).

## Main declarations

- `Papers.arxiv_2303_14826.nilTestHomLie_lowerCentralSeries`,
  `Papers.arxiv_2303_14826.nilTestHomLie_lcs_sub_two_ne_bot`,
  `Papers.arxiv_2303_14826.nilTestHomLie_not_nilpotentOfClass_sub_two`,
  `Papers.arxiv_2303_14826.nilTestHomLie_five_rat_not_nilpotentOfClass_three`,
  `Papers.arxiv_2303_14826.nilTestHomLie_isNilpotentOfClass_sub_one`: exact lower central
  series of `nilTestHomLie F n` (`n ≥ 5`), counterexample showing `L^(n - 2) ≠ {0}`, and
  repaired nilpotency class `n - 1`.
- `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_lowerCentralSeries_central`,
  `Papers.arxiv_2303_14826.lowerCentralSeries_le_centralSeries`,
  `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_exists_centralSeries`,
  `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_exists_strictCentralSeries`,
  `Papers.arxiv_2303_14826.nilpotentOfClass_one_iff_abelian`: central series and strict-length
  central series characterizations of nilpotency.
- `Papers.arxiv_2303_14826.morphism_lowerCentralSeries`,
  `Papers.arxiv_2303_14826.complexTwoHomLie_not_nilpotent`,
  `Papers.arxiv_2303_14826.matrixTwoHomLie_not_nilpotent`,
  `Papers.arxiv_2303_14826.subalgebra_lowerCentralSeries_le`,
  `Papers.arxiv_2303_14826.subalgebra_quotient_nilpotent`,
  `Papers.arxiv_2303_14826.twoDimNonNilpHomLie`,
  `Papers.arxiv_2303_14826.twoDimNonNilpHomLie_not_nilpotent`,
  `Papers.arxiv_2303_14826.prod_nilpotentOfClass`,
  `Papers.arxiv_2303_14826.centralSeries_isSolvableSeries`,
  `Papers.arxiv_2303_14826.nilpotent_isSolvable`: morphism functoriality, non-nilpotency of `ℂ²`
  and the matrix algebra, subalgebras/quotients, the 2-dimensional non-nilpotent extension of
  nilpotent algebras, product nilpotency class `max k m`, and nilpotency implies solvability.

## Source correspondence

- `main.tex` (Section 4, `arXiv:2303.14826v2`):
  - Lower central series & nilpotency Definitions — `HomLieAlgebra.lowerCentralSeries`,
    `HomLieAlgebra.IsNilpotent`, `HomLieAlgebra.IsNilpotentOfClass`,
    `HomLieAlgebra.IsNilpotentOfClassLe`
  - Example (lines 358–368, repaired) —
    `Papers.arxiv_2303_14826.nilTestHomLie_lowerCentralSeries`,
    `Papers.arxiv_2303_14826.nilTestHomLie_lcs_sub_two_ne_bot`,
    `Papers.arxiv_2303_14826.nilTestHomLie_not_nilpotentOfClass_sub_two`,
    `Papers.arxiv_2303_14826.nilTestHomLie_five_rat_not_nilpotentOfClass_three`,
    `Papers.arxiv_2303_14826.nilTestHomLie_isNilpotentOfClass_sub_one`
  - Central series Definition — `HomLieAlgebra.DescendingSeries.IsCentral`,
    `HomLieAlgebra.DescendingSeries.IsStrictLength`, `HomLieAlgebra.IsCentralSeries`
  - Theorem `\label{nilpthm}` —
    `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_lowerCentralSeries_central`
  - Unlabelled Theorem (`L^i ⊆ L_i`) —
    `Papers.arxiv_2303_14826.lowerCentralSeries_le_centralSeries`
  - Theorem `\label{cen}` —
    `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_exists_centralSeries`,
    `Papers.arxiv_2303_14826.nilpotentOfClassLe_iff_exists_strictCentralSeries`
  - Unlabelled Corollary (class `1` iff abelian) —
    `Papers.arxiv_2303_14826.nilpotentOfClass_one_iff_abelian`
  - Theorem `\label{morphnilp}` — `Papers.arxiv_2303_14826.morphism_lowerCentralSeries`
  - Unlabelled Example (`ℂ²` and matrix algebra not nilpotent) —
    `Papers.arxiv_2303_14826.complexTwoHomLie_not_nilpotent`,
    `Papers.arxiv_2303_14826.matrixTwoHomLie_not_nilpotent`
  - Lemma `\label{nilp}` — `Papers.arxiv_2303_14826.subalgebra_lowerCentralSeries_le`
  - Theorem `\label{subnilp}` — `Papers.arxiv_2303_14826.subalgebra_quotient_nilpotent`
  - Remark & Example (2D non-nilpotent extension) —
    `Papers.arxiv_2303_14826.twoDimNonNilpHomLie`,
    `Papers.arxiv_2303_14826.twoDimNonNilpIdeal_nilpotent`,
    `Papers.arxiv_2303_14826.twoDimNonNilpQuotient_nilpotent`,
    `Papers.arxiv_2303_14826.twoDimNonNilpHomLie_not_nilpotent`
  - Unlabelled Theorem (product class `max m k`) — `Papers.arxiv_2303_14826.prod_nilpotentOfClass`
  - Unlabelled Theorem (central series is solvable) —
    `Papers.arxiv_2303_14826.centralSeries_isSolvableSeries`
  - Corollary `\label{solv.nil}` — `Papers.arxiv_2303_14826.nilpotent_isSolvable`

## Formalization notes

- Section 4 Example (`main.tex` lines 358–368, `arXiv:2303.14826v2`): states `L^{n-2} = {0}`
  and nilpotency class `n - 2` for `nilTestHomLie F n` (`n ≥ 5`). In fact
  `L^{n-2} = Span{e₁} ≠ {0}` and the true nilpotency class is `n - 1` (witnessed by
  `nilTestHomLie_lcs_sub_two_ne_bot`, `nilTestHomLie_not_nilpotentOfClass_sub_two`,
  `nilTestHomLie_five_rat_not_nilpotentOfClass_three`, and
  `nilTestHomLie_isNilpotentOfClass_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2303_14826

open PaperLib

section NilTestNilpotency

variable (F : Type*) [Field F]

/-- Exact bracket formula `[⊤, prefixSubmodule F n m] = prefixSubmodule F n (m - 1)` in
`nilTestHomLie F n` when `m < n`. -/
theorem bracketSubmodule_top_prefix {n m : ℕ} (hm : m < n) :
    HomLieAlgebra.bracketSubmodule (nilTestHomLie F n) ⊤ (prefixSubmodule F n m) =
      prefixSubmodule F n (m - 1) := by
  refine le_antisymm ?_ ?_
  · rw [HomLieAlgebra.bracketSubmodule_le_iff]
    intro x _ y hy k hk
    change nilTestBracket F n x y k = 0
    rw [nilTestBracket_coord]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : m ≤ b.val
    · simp [hy b hb]
    · have hbm : b.val < m := Nat.lt_of_not_le hb
      have hzero : nilTestBasisBracket F n a b k = 0 := by
        by_cases h1 : 0 < a.val ∧ a.val < b.val
        · rw [nilTestBasisBracket_of_lt F h1.1 h1.2]
          have hne : (⟨a.val - 1, by omega⟩ : Fin n) ≠ k := by
            intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hne]
        · by_cases h2 : 0 < b.val ∧ b.val < a.val
          · rw [nilTestBasisBracket_of_gt F h2.1 h2.2]
            have hne : (⟨b.val - 1, by omega⟩ : Fin n) ≠ k := by
              intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
            simp [hne]
          · rw [nilTestBasisBracket_of_not F h1 h2]
            rfl
      simp [hzero]
  · intro w hw
    have hsum : w = ∑ c : Fin n, w c • Pi.single c (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    by_cases hc : m - 1 ≤ c.val
    · rw [hw c hc, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ (w c) ?_
      have hcm : c.val + 1 < m := by omega
      have h2 : (Pi.single ⟨c.val + 1, by omega⟩ (1 : F)) ∈ prefixSubmodule F n m := by
        intro k hk
        have hne : k ≠ ⟨c.val + 1, by omega⟩ := by
          intro heq; rw [heq] at hk; exact absurd hk (by simp; omega)
        simp [hne]
      have hbr := HomLieAlgebra.bracket_mem_bracketSubmodule (nilTestHomLie F n)
        (U := ⊤) (V := prefixSubmodule F n m) (u := Pi.single ⟨n - 1, by omega⟩ 1) trivial h2
      have heq : (nilTestHomLie F n).bracket
          (Pi.single ⟨n - 1, by omega⟩ (1 : F))
          (Pi.single ⟨c.val + 1, by omega⟩ (1 : F)) = -(Pi.single c (1 : F)) := by
        change nilTestBracket F n _ _ = _
        rw [nilTestBracket_single,
          nilTestBasisBracket_of_gt F (Nat.succ_pos c.val)
            (by change c.val + 1 < n - 1; omega)]
        simp
      rw [heq] at hbr
      simpa using neg_mem hbr

/-- Exact lower central series of `nilTestHomLie F n` for `n ≥ 5` and `i ≥ 1`:
`L^i = Span{e_0, ..., e_{n - 2 - i}}`. -/
theorem nilTestHomLie_lowerCentralSeries {n : ℕ} (hn : 5 ≤ n) {i : ℕ} (hi : 1 ≤ i) :
    (HomLieAlgebra.lowerCentralSeries (nilTestHomLie F n) i).toSubmodule =
      prefixSubmodule F n (n - 1 - i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule,
      HomLieAlgebra.lowerCentralSeries_zero, HomLieIdeal.top_toSubmodule,
      show (⊤ : Submodule F (Fin n → F)) = prefixSubmodule F n n from
        (prefixSubmodule_eq_top F (le_refl n)).symm,
      bracketSubmodule_prefix_self F (le_refl n),
      show n - 2 = n - 1 - 1 by omega]
  | succ k hk ih =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule, ih,
      bracketSubmodule_top_prefix F (by omega),
      show n - 1 - k - 1 = n - 1 - (k + 1) by omega]

/-- In `nilTestHomLie F n` (`n ≥ 5`), `L^{n - 3} = Span{e_0, e_1}` (`0`-indexed). -/
theorem nilTestHomLie_lcs_sub_three {n : ℕ} (hn : 5 ≤ n) :
    (HomLieAlgebra.lowerCentralSeries (nilTestHomLie F n) (n - 3)).toSubmodule =
      prefixSubmodule F n 2 := by
  rw [nilTestHomLie_lowerCentralSeries F hn (by omega)]
  congr 1
  omega

/-- **Section 4 counterexample witness**: In `nilTestHomLie F n` (`n ≥ 5`),
`L^{n - 2} = Span{e_0} ≠ {0}`, contradicting the claim `L^{n - 2} = {0}` in Section 4
(`arXiv:2303.14826v2`). -/
theorem nilTestHomLie_lcs_sub_two_ne_bot {n : ℕ} (hn : 5 ≤ n) :
    HomLieAlgebra.lowerCentralSeries (nilTestHomLie F n) (n - 2) ≠ ⊥ := by
  intro hbot
  rw [← HomLieIdeal.toSubmodule_inj, nilTestHomLie_lowerCentralSeries F hn (by omega),
    HomLieIdeal.bot_toSubmodule, show n - 1 - (n - 2) = 1 by omega] at hbot
  exact prefixSubmodule_ne_bot F (by omega) zero_lt_one hbot

/-- **Section 4 refutation**: `nilTestHomLie F n` (`n ≥ 5`) is not nilpotent of class `n - 2`. -/
theorem nilTestHomLie_not_nilpotentOfClass_sub_two {n : ℕ} (hn : 5 ≤ n) :
    ¬ HomLieAlgebra.IsNilpotentOfClass (nilTestHomLie F n) (n - 2) := by
  intro h
  exact nilTestHomLie_lcs_sub_two_ne_bot F hn h.1

/-- **Concrete rational counterexample witness**: `nilTestHomLie ℚ 5` is not nilpotent of
class `3` (`5 - 2`). -/
theorem nilTestHomLie_five_rat_not_nilpotentOfClass_three :
    ¬ HomLieAlgebra.IsNilpotentOfClass (nilTestHomLie ℚ 5) 3 :=
  nilTestHomLie_not_nilpotentOfClass_sub_two ℚ (le_refl 5)

/-- **Repaired Section 4 Example**: `nilTestHomLie F n` (`n ≥ 5`) is nilpotent of class `n - 1`. -/
theorem nilTestHomLie_isNilpotentOfClass_sub_one {n : ℕ} (hn : 5 ≤ n) :
    HomLieAlgebra.IsNilpotentOfClass (nilTestHomLie F n) (n - 1) := by
  rw [HomLieAlgebra.isNilpotentOfClass_iff]
  refine ⟨?_, fun _ hbot ↦ ?_⟩
  · rw [← HomLieIdeal.toSubmodule_inj, nilTestHomLie_lowerCentralSeries F hn (by omega),
      HomLieIdeal.bot_toSubmodule, show n - 1 - (n - 1) = 0 by omega, prefixSubmodule_zero]
  · rw [show (n - 1) - 1 = n - 2 by omega] at hbot
    exact nilTestHomLie_lcs_sub_two_ne_bot F hn hbot

end NilTestNilpotency

section Section4Theorems

variable {F : Type*} [Field F]

/-- **Theorem `\label{nilpthm}`**: `H` is nilpotent of class `≤ k` if and only if the truncated
lower central series is a central series vanishing at step `k`. -/
theorem nilpotentOfClassLe_iff_lowerCentralSeries_central {L : Type*} [AddCommGroup L]
    [Module F L] (H : HomLieAlgebra F L) [H.IsMultiplicative] (k : ℕ) :
    HomLieAlgebra.IsNilpotentOfClassLe H k ↔
      ∃ hk : HomLieAlgebra.lowerCentralSeries H k = ⊥,
        (HomLieAlgebra.lowerCentralSeriesTrunc H hk).IsCentral :=
  ⟨fun hk ↦ ⟨hk, HomLieAlgebra.isCentral_lowerCentralSeriesTrunc H hk⟩, fun ⟨hk, _⟩ ↦ hk⟩

/-- **Unlabelled Theorem (`L^i ⊆ L_i`)**: For any central series `C`, `L^i ⊆ C_i` for all
`i : ℕ`. -/
theorem lowerCentralSeries_le_centralSeries {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] {C : ℕ → HomLieSubalgebra H}
    (hC : HomLieAlgebra.IsCentralSeries H C) (i : ℕ) :
    (HomLieAlgebra.lowerCentralSeries H i).toHomLieSubalgebra ≤ C i :=
  HomLieAlgebra.lowerCentralSeries_le_of_isCentralSeries hC i

/-- **Theorem `\label{cen}`**: `H` is nilpotent of class `≤ k` if and only if `H` admits a
central series of length `k`. -/
theorem nilpotentOfClassLe_iff_exists_centralSeries {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] (k : ℕ) :
    HomLieAlgebra.IsNilpotentOfClassLe H k ↔
      ∃ D : HomLieAlgebra.DescendingSeries H k, D.IsCentral :=
  HomLieAlgebra.isNilpotentOfClassLe_iff_exists_centralSeries H k

/-- **Theorem `\label{cen}` (strict length form)**: For a nontrivial multiplicative Hom-Lie
algebra `H`, `H` is nilpotent of class `≤ k` if and only if `H` admits a central series of
strict length `k` (`L_k = {0}` and, for `k > 0`, `L_{k-1} ≠ {0}`). -/
theorem nilpotentOfClassLe_iff_exists_strictCentralSeries {L : Type*} [AddCommGroup L]
    [Module F L] (H : HomLieAlgebra F L) [H.IsMultiplicative] [Nontrivial L] (k : ℕ) :
    HomLieAlgebra.IsNilpotentOfClassLe H k ↔
      ∃ D : HomLieAlgebra.DescendingSeries H k, D.IsCentral ∧ D.IsStrictLength := by
  constructor
  · intro hk
    obtain ⟨c, hc⟩ := hk.isNilpotent.exists_isNilpotentOfClass
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hsub : Subsingleton L :=
        (HomLieAlgebra.isNilpotentOfClass_zero_iff H).mp (hc0 ▸ hc)
      obtain ⟨a, b, hab⟩ := ‹Nontrivial L›
      exact hab (Subsingleton.elim a b)
    have hck : c ≤ k := by
      by_contra hlt
      exact hc.2 hc_pos (hk.mono (by omega))
    let f : ℕ → HomLieSubalgebra H := fun m ↦
      if m ≤ k - c then ⊤
      else (HomLieAlgebra.lowerCentralSeries H (m - (k - c))).toHomLieSubalgebra
    have hf_zero : f 0 = ⊤ := by simp [f]
    have hf_k : f k = ⊥ := by
      have hnot : ¬ k ≤ k - c := by omega
      simp only [f, hnot, ↓reduceIte, show k - (k - c) = c by omega, hc.1]
      rfl
    have hf_succ : ∀ m : ℕ, f (m + 1) ≤ f m := by
      intro m
      dsimp only [f]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; omega
      · exact le_top
      · rw [show m + 1 - (k - c) = (m - (k - c)) + 1 by omega]
        exact HomLieAlgebra.lowerCentralSeries_succ_le H _
    have hf_central : ∀ m : ℕ,
        HomLieAlgebra.bracketSubmodule H ⊤ (f m).toSubmodule ≤ (f (m + 1)).toSubmodule := by
      intro m
      dsimp only [f]
      split_ifs with h1 h2 h3
      · simp only [HomLieSubalgebra.top_toSubmodule]
        exact le_top
      · rw [show m + 1 - (k - c) = 1 by omega]
        simp only [HomLieSubalgebra.top_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
          HomLieAlgebra.lowerCentralSeries_succ_toSubmodule, HomLieAlgebra.lowerCentralSeries_zero,
          HomLieIdeal.top_toSubmodule]
        exact le_rfl
      · exfalso; omega
      · rw [show m + 1 - (k - c) = (m - (k - c)) + 1 by omega]
        simp only [HomLieIdeal.toHomLieSubalgebra_toSubmodule,
          HomLieAlgebra.lowerCentralSeries_succ_toSubmodule]
        exact le_rfl
    let D : HomLieAlgebra.DescendingSeries H k :=
      { step := fun i ↦ f i.val
        step_zero := hf_zero
        step_last := by simpa [Fin.val_last] using hf_k
        antitone := fun i ↦ hf_succ i.val }
    refine ⟨D, fun i ↦ hf_central i.val, fun _ ↦ ?_⟩
    dsimp only [D, f]
    split_ifs with h1
    · intro hbot
      obtain ⟨x, hx⟩ := exists_ne (0 : L)
      have hmem : x ∈ (⊤ : HomLieSubalgebra H) := trivial
      rw [hbot, HomLieSubalgebra.mem_bot] at hmem
      exact hx hmem
    · rw [show k - 1 - (k - c) = c - 1 by omega]
      intro hbot
      apply hc.2 hc_pos
      exact HomLieIdeal.toSubmodule_inj.mp (congrArg HomLieSubalgebra.toSubmodule hbot)
  · rintro ⟨D, hD, _⟩
    exact (HomLieAlgebra.isNilpotentOfClassLe_iff_exists_centralSeries H k).mpr ⟨D, hD⟩

/-- **Unlabelled Corollary**: A nontrivial multiplicative Hom-Lie algebra is nilpotent of class
`1` if and only if it is abelian. -/
theorem nilpotentOfClass_one_iff_abelian {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] [Nontrivial L] :
    HomLieAlgebra.IsNilpotentOfClass H 1 ↔ H.IsAbelian :=
  HomLieAlgebra.isNilpotentOfClass_one_iff_isAbelian H

/-- **Theorem `\label{morphnilp}`**: For any morphism `φ : H₁ → H₂` of multiplicative Hom-Lie
algebras, (i) `(φ(L₁))^i = φ(L₁^i)`, (ii) if `H₁` is nilpotent of class `k` then `φ(L₁)` is
nilpotent of class `≤ k`, and (iii) if `φ` is an equivalence, `H₁` is nilpotent of class `k` iff
`H₂` is nilpotent of class `k`. -/
theorem morphism_lowerCentralSeries {L₁ L₂ : Type*} [AddCommGroup L₁] [Module F L₁]
    [AddCommGroup L₂] [Module F L₂] {H₁ : HomLieAlgebra F L₁} {H₂ : HomLieAlgebra F L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] :
    (∀ (φ : HomLieHom H₁ H₂) (i : ℕ),
      (HomLieAlgebra.lowerCentralSeries H₁ i).toHomLieSubalgebra.map φ =
        (HomLieAlgebra.lowerCentralSeries (HomLieHom.range φ).toHomLieAlgebra i
          ).toHomLieSubalgebra.map (HomLieHom.range φ).incl) ∧
    (∀ (φ : HomLieHom H₁ H₂) (k : ℕ),
      HomLieAlgebra.IsNilpotentOfClass H₁ k →
        HomLieAlgebra.IsNilpotentOfClassLe (HomLieHom.range φ).toHomLieAlgebra k) ∧
    (HomLieEquiv H₁ H₂ → ∀ k : ℕ,
      HomLieAlgebra.IsNilpotentOfClass H₁ k ↔ HomLieAlgebra.IsNilpotentOfClass H₂ k) :=
  ⟨fun φ i ↦ HomLieAlgebra.lowerCentralSeries_map φ i,
    fun φ _ hk ↦ hk.isNilpotentOfClassLe.range φ,
    fun eqv k ↦ HomLieEquiv.isNilpotentOfClass_iff eqv k⟩

/-- **Lemma `\label{nilp}`**: For any Hom-Lie subalgebra `S` of `H`, `S^i ⊆ H^i`. -/
theorem subalgebra_lowerCentralSeries_le {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] (S : HomLieSubalgebra H) (i : ℕ) :
    (HomLieAlgebra.lowerCentralSeries S.toHomLieAlgebra i).toHomLieSubalgebra.map S.incl ≤
      (HomLieAlgebra.lowerCentralSeries H i).toHomLieSubalgebra :=
  HomLieAlgebra.lowerCentralSeries_subalgebra_le S i

/-- **Theorem `\label{subnilp}`**: Every Hom-Lie subalgebra and every quotient of a nilpotent
Hom-Lie algebra of class `k` is nilpotent of class `≤ k`. -/
theorem subalgebra_quotient_nilpotent {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] {k : ℕ}
    (hk : HomLieAlgebra.IsNilpotentOfClass H k) :
    (∀ S : HomLieSubalgebra H, HomLieAlgebra.IsNilpotentOfClassLe S.toHomLieAlgebra k) ∧
      (∀ I : HomLieIdeal H,
        HomLieAlgebra.IsNilpotentOfClassLe (HomLieIdeal.Quotient.homLieAlgebra I) k) :=
  ⟨fun S ↦ hk.isNilpotentOfClassLe.subalgebra S, fun I ↦ hk.isNilpotentOfClassLe.quotient I⟩

/-- **Unlabelled Theorem (product nilpotency class)**: If `H₁` and `H₂` are nilpotent of
classes `k` and `m`, then `H₁.prod H₂` is nilpotent of class `max m k`. -/
theorem prod_nilpotentOfClass {L₁ L₂ : Type*} [AddCommGroup L₁] [Module F L₁]
    [AddCommGroup L₂] [Module F L₂] {H₁ : HomLieAlgebra F L₁} {H₂ : HomLieAlgebra F L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : HomLieAlgebra.IsNilpotentOfClass H₁ k) (hm : HomLieAlgebra.IsNilpotentOfClass H₂ m) :
    HomLieAlgebra.IsNilpotentOfClass (H₁.prod H₂) (max m k) := by
  rw [max_comm]
  exact HomLieAlgebra.isNilpotentOfClass_prod hk hm

/-- **Unlabelled Theorem**: Every central series is a solvable series. -/
theorem centralSeries_isSolvableSeries {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} {n : ℕ} {D : HomLieAlgebra.DescendingSeries H n} (hD : D.IsCentral) :
    D.IsSolvable :=
  hD.isSolvable

/-- **Corollary `\label{solv.nil}`**: Every nilpotent Hom-Lie algebra is solvable. -/
theorem nilpotent_isSolvable {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] (h : HomLieAlgebra.IsNilpotent H) :
    HomLieAlgebra.IsSolvable H :=
  h.isSolvable

end Section4Theorems

section NonNilpotentExamples

/-- Exact lower central series of `complexTwoHomLie`: `(ℂ²)^i = {(x, x) | x ∈ ℂ}` for all
`i ≥ 1`. -/
theorem complexTwoHomLie_lowerCentralSeries {i : ℕ} (hi : 1 ≤ i) :
    (HomLieAlgebra.lowerCentralSeries complexTwoHomLie i).toSubmodule =
      complexTwoDiagSubmodule := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule,
      HomLieAlgebra.lowerCentralSeries_zero, HomLieIdeal.top_toSubmodule]
    simpa [HomLieAlgebra.derivedSeries_succ_toSubmodule] using complexTwoHomLie_derivedSeries_one
  | succ k hk ih =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule, ih]
    refine le_antisymm ?_ ?_
    · rw [HomLieAlgebra.bracketSubmodule_le_iff]
      intro x _ y _
      change (complexTwoHomLie.bracket x y).1 = (complexTwoHomLie.bracket x y).2
      simp
    · rintro ⟨x, y⟩ (hxy : x = y)
      subst hxy
      have hbr : complexTwoHomLie.bracket (-Complex.I, (0 : ℂ)) (x, x) = (x, x) := by
        ext <;> simp [← mul_assoc]
      rw [← hbr]
      exact HomLieAlgebra.bracket_mem_bracketSubmodule complexTwoHomLie trivial (by rfl)

/-- `complexTwoHomLie` is not nilpotent. -/
theorem complexTwoHomLie_not_nilpotent : ¬ HomLieAlgebra.IsNilpotent complexTwoHomLie := by
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [HomLieAlgebra.lowerCentralSeries_zero, ← HomLieIdeal.toSubmodule_inj,
      HomLieIdeal.top_toSubmodule, HomLieIdeal.bot_toSubmodule] at hn
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ (⊤ : Submodule ℂ (ℂ × ℂ)) := trivial
    rw [hn, Submodule.mem_bot] at hmem
    have h1 := (Prod.ext_iff.mp hmem).1
    norm_num at h1
  · rw [← HomLieIdeal.toSubmodule_inj, complexTwoHomLie_lowerCentralSeries hpos,
      HomLieIdeal.bot_toSubmodule] at hn
    have hmem : ((1 : ℂ), (1 : ℂ)) ∈ complexTwoDiagSubmodule := rfl
    rw [hn, Submodule.mem_bot] at hmem
    have h1 := (Prod.ext_iff.mp hmem).1
    norm_num at h1

/-- `matrixTwoHomLie` is not nilpotent (via `matrixTwoEquivComplexTwo`). -/
theorem matrixTwoHomLie_not_nilpotent : ¬ HomLieAlgebra.IsNilpotent matrixTwoHomLie := by
  intro h
  exact complexTwoHomLie_not_nilpotent ((HomLieEquiv.isNilpotent_iff matrixTwoEquivComplexTwo).mp h)

section TwoDimExtension

variable (F : Type*) [Field F]

/-- Skew-symmetric bracket on `F²` with `[e₀, e₁] = e₀` (`0`-indexed). -/
def twoDimNonNilpBracket : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F) where
  toFun x :=
    { toFun := fun y ↦ (x 0 * y 1 - x 1 * y 0) • Pi.single 0 1
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, mul_add, ← add_smul]
        congr 1; ring
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
        congr 1; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [Pi.add_apply, add_mul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ← add_smul]
    congr 1; ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, RingHom.id_apply, smul_smul]
    congr 1; ring

/-- Skew-symmetry of `twoDimNonNilpBracket`. -/
theorem twoDimNonNilpBracket_skew (x y : Fin 2 → F) :
    twoDimNonNilpBracket F x y = -twoDimNonNilpBracket F y x := by
  dsimp only [twoDimNonNilpBracket, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← neg_smul]
  congr 1
  ring

/-- The 2-dimensional zero-twist Hom-Lie algebra `(F², [·, ·], 0)` with `[e₀, e₁] = e₀`. -/
def twoDimNonNilpHomLie : HomLieAlgebra F (Fin 2 → F) :=
  HomLieAlgebra.ofZeroTwist F (Fin 2 → F) (twoDimNonNilpBracket F)
    (twoDimNonNilpBracket_skew F)

/-- `twoDimNonNilpHomLie F` is multiplicative. -/
instance instIsMultiplicativeTwoDimNonNilp : (twoDimNonNilpHomLie F).IsMultiplicative :=
  HomLieAlgebra.instIsMultiplicativeOfZeroTwist _ _

/-- The 1-dimensional ideal `H = Span{e₀}` inside `twoDimNonNilpHomLie F`. -/
def twoDimNonNilpIdeal : HomLieIdeal (twoDimNonNilpHomLie F) where
  toSubmodule := prefixSubmodule F 2 1
  twist_mem' _ := by
    change (0 : Fin 2 → F) ∈ prefixSubmodule F 2 1
    exact zero_mem _
  bracket_mem_left' {x y} _ := by
    change twoDimNonNilpBracket F x y ∈ prefixSubmodule F 2 1
    intro k hk
    have hk1 : k = 1 := by omega
    subst hk1
    simp [twoDimNonNilpBracket]

/-- `twoDimNonNilpIdeal F` is abelian (hence nilpotent of class `1`). -/
theorem twoDimNonNilpIdeal_nilpotent :
    HomLieAlgebra.IsNilpotentOfClass (twoDimNonNilpIdeal F).toHomLieAlgebra 1 := by
  have hab : (twoDimNonNilpIdeal F).toHomLieAlgebra.IsAbelian := by
    rw [HomLieAlgebra.isAbelian_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    change twoDimNonNilpBracket F x y = 0
    have hx1 : x 1 = 0 := hx 1 (le_refl 1)
    have hy1 : y 1 = 0 := hy 1 (le_refl 1)
    simp [twoDimNonNilpBracket, hx1, hy1]
  have : Nontrivial ↥(twoDimNonNilpIdeal F) := by
    refine ⟨⟨⟨Pi.single 0 1, ?_⟩, 0, ?_⟩⟩
    · intro k hk
      have hk1 : k = 1 := by omega
      subst hk1
      simp
    · intro h
      have h0 := congrFun (congrArg Subtype.val h) 0
      simp at h0
  exact (HomLieAlgebra.isNilpotentOfClass_one_iff_isAbelian
    (twoDimNonNilpIdeal F).toHomLieAlgebra).mpr hab

/-- The quotient `(twoDimNonNilpHomLie F) ⧸ twoDimNonNilpIdeal F` is abelian (nilpotent of
class `1`). -/
theorem twoDimNonNilpQuotient_nilpotent :
    HomLieAlgebra.IsNilpotentOfClass
      (HomLieIdeal.Quotient.homLieAlgebra (twoDimNonNilpIdeal F)) 1 := by
  have hab : (HomLieIdeal.Quotient.homLieAlgebra (twoDimNonNilpIdeal F)).IsAbelian := by
    rw [HomLieAlgebra.isAbelian_iff]
    intro q₁ q₂
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        rw [HomLieIdeal.Quotient.bracket_mk, Submodule.Quotient.mk_eq_zero]
        change twoDimNonNilpBracket F x y ∈ prefixSubmodule F 2 1
        intro k hk
        have hk1 : k = 1 := by omega
        subst hk1
        simp [twoDimNonNilpBracket]
  have : Nontrivial ((Fin 2 → F) ⧸ (twoDimNonNilpIdeal F).toSubmodule) := by
    refine ⟨⟨Submodule.Quotient.mk (Pi.single 1 1), 0, ?_⟩⟩
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h1 := h 1 (le_refl 1)
    simp at h1
  exact (HomLieAlgebra.isNilpotentOfClass_one_iff_isAbelian
    (HomLieIdeal.Quotient.homLieAlgebra (twoDimNonNilpIdeal F))).mpr hab

/-- Lower central series of `twoDimNonNilpHomLie F` stabilizes at `Span{e₀}` for `i ≥ 1`. -/
theorem twoDimNonNilpHomLie_lcs {i : ℕ} (hi : 1 ≤ i) :
    (HomLieAlgebra.lowerCentralSeries (twoDimNonNilpHomLie F) i).toSubmodule =
      prefixSubmodule F 2 1 := by
  have hbr : ∀ S : Submodule F (Fin 2 → F),
      (prefixSubmodule F 2 1 ≤ S) →
      HomLieAlgebra.bracketSubmodule (twoDimNonNilpHomLie F) ⊤ S = prefixSubmodule F 2 1 := by
    intro S hS
    refine le_antisymm ?_ ?_
    · rw [HomLieAlgebra.bracketSubmodule_le_iff]
      intro x _ y _ k hk
      have hk1 : k = 1 := by omega
      subst hk1
      change twoDimNonNilpBracket F x y 1 = 0
      simp [twoDimNonNilpBracket]
    · intro w hw
      have hsum : w = w 0 • Pi.single 0 1 := by
        ext k
        fin_cases k
        · simp
        · simp [hw 1 (le_refl 1)]
      rw [hsum]
      refine Submodule.smul_mem _ (w 0) ?_
      have he0 : (Pi.single 0 (1 : F)) ∈ S := hS fun k hk ↦ by
        have : k = 1 := by omega
        subst this; simp
      have hmem := HomLieAlgebra.bracket_mem_bracketSubmodule (twoDimNonNilpHomLie F)
        (U := ⊤) (V := S) (u := -(Pi.single 1 (1 : F))) (v := Pi.single 0 1) trivial he0
      have heq : (twoDimNonNilpHomLie F).bracket (-(Pi.single 1 (1 : F))) (Pi.single 0 1) =
          Pi.single 0 1 := by
        change twoDimNonNilpBracket F _ _ = _
        simp [twoDimNonNilpBracket]
      rwa [heq] at hmem
  induction i, hi using Nat.le_induction with
  | base =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule,
      HomLieAlgebra.lowerCentralSeries_zero, HomLieIdeal.top_toSubmodule]
    exact hbr ⊤ le_top
  | succ k hk ih =>
    rw [HomLieAlgebra.lowerCentralSeries_succ_toSubmodule, ih]
    exact hbr _ le_rfl

/-- `twoDimNonNilpHomLie F` is not nilpotent, even though both `twoDimNonNilpIdeal F` and
`(twoDimNonNilpHomLie F) ⧸ twoDimNonNilpIdeal F` are nilpotent. -/
theorem twoDimNonNilpHomLie_not_nilpotent :
    ¬ HomLieAlgebra.IsNilpotent (twoDimNonNilpHomLie F) := by
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [HomLieAlgebra.lowerCentralSeries_zero, ← HomLieIdeal.toSubmodule_inj,
      HomLieIdeal.top_toSubmodule, HomLieIdeal.bot_toSubmodule] at hn
    have hmem : (Pi.single 0 (1 : F)) ∈ (⊤ : Submodule F (Fin 2 → F)) := trivial
    rw [hn, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp at h0
  · rw [← HomLieIdeal.toSubmodule_inj, twoDimNonNilpHomLie_lcs F hpos,
      HomLieIdeal.bot_toSubmodule] at hn
    exact prefixSubmodule_ne_bot F (by omega) zero_lt_one hn

end TwoDimExtension

end NonNilpotentExamples

end Papers.arxiv_2303_14826
