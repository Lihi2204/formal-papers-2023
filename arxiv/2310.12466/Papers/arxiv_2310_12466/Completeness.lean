module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rajagopal, P. Vanchinathan, "Higher
   Level Completeness for Permutation Polynomials", arXiv:2310.12466,
   https://arxiv.org/abs/2310.12466. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12466.Defs

/-!
# Higher-Level Completeness, Maximal Completeness, and Prime-Field Rigidity

This module formalizes the completeness theorems, repaired sharp characterizations, prime-field
obstructions, middle-subfield constructions, and concrete finite-field examples of Rajagopal and
Vanchinathan (`arXiv:2310.12466`) under standard Lean axioms.

1. **Affine completeness thresholds**: over a finite field $K$, a linear polynomial $a X + b$ is
   maximally complete when $a$ lies outside the prime subfield, and for $1 \le a' \le p - 1$ in the
   prime subfield, $a' X + b$ is complete to level $k > 0$ if and only if $k \le p - 1 - a'$,
   illustrated by $-X + 1$ over $\mathbb{F}_5$.
2. **Additive family completeness**: for any finite extension $L / K$ of odd characteristic
   $p = \mathrm{ringChar}(L) \ge 3$, `addPoly K L c` is $(p - 2)$-complete (via the linear-shift
   identity $f_{c+}(X) + j X = (j + 1) f_{c / (j + 1)+}(X)$), never maximally complete, and
   nonlinear (both in degree and as a function $L \to L$) whenever $[L : K] \ge 2$ and $c \ne 0$.
3. **Multiplicative family completeness**: `mulPoly K L c` is $(p - 2)$-complete whenever
   $c = 0$ or $c$ lies outside the prime subfield. When $[L : K] \ge 2$ and $c \ne 1$,
   $(p - 2)$-completeness holds if and only if $c = 0$ or $c \notin \mathbb{F}_p$; for
   $2 \le a' \le p - 1$ in $\mathbb{F}_p$, `mulPoly K L a'` is complete to exact level $a' - 2$
   and fails at level $a' - 1$. In particular, `mulPoly K L 2` is not even a complete permutation
   polynomial when $[L : K] \ge 2$, witnessed over $\mathbb{F}_{25} / \mathbb{F}_5$.
4. **Maximal completeness via middle subfields**: for any intermediate field $E$ of $L / F$ and
   $b \in E \setminus \mathbb{F}_p$, $b f_{c+}(X)$ is maximally complete for all $c \in E$; when
   $E \ne \top$, $b f_{c*}(X)$ is maximally complete if and only if $b(c - 1) \notin \mathbb{F}_p$
   (in particular for all $c \in \mathbb{F}_p \setminus \{1\}$). Three concrete counterexamples on
   $\mathrm{GF}(3, 4)$ over $\mathbb{F}_3$ demonstrate the necessity of excluding
   $b \in \mathbb{F}_p$, taking $b, c$ in the same middle subfield $E$, and restricting
   $b(c - 1) \notin \mathbb{F}_p$.
5. **Existence theorems, prime-field rigidity, and concrete examples**: existence of nonlinear
   maximally complete polynomials on composite-degree extensions $p^n$, existence of nonlinear
   $(p - 2)$-complete polynomials on all non-prime finite fields of characteristic $p \ge 3$,
   prime-field obstructions showing that every $(p - 2)$-complete polynomial over $\mathbb{F}_p$ is
   affine as a function, and explicit polynomial expansions and completeness levels over
   $\mathbb{F}_{25}$ and $\mathbb{F}_{49}$.

## Main declarations

- `Papers.arxiv_2310_12466.linearPoly_isMaximallyComplete_of_notMem_range`,
  `Papers.arxiv_2310_12466.linearPoly_isCompleteToLevel_iff_of_natCast`,
  `Papers.arxiv_2310_12466.example_neg_X_add_C_not_isCompletePermutation`: affine thresholds.
- `Papers.arxiv_2310_12466.addPoly_add_natCast_mul_X`,
  `Papers.arxiv_2310_12466.addPoly_isCompleteToLevel`,
  `Papers.arxiv_2310_12466.addPoly_not_isMaximallyComplete`,
  `Papers.arxiv_2310_12466.addPoly_nonLinear_isCompleteToLevel`: additive-family completeness.
- `Papers.arxiv_2310_12466.mulPoly_isCompleteToLevel_of_notMem`,
  `Papers.arxiv_2310_12466.mulPoly_isCompleteToLevel_iff`,
  `Papers.arxiv_2310_12466.mulPoly_isCompleteToLevel_of_natCast`,
  `Papers.arxiv_2310_12466.mulPoly_not_isCompleteToLevel_of_natCast`,
  `Papers.arxiv_2310_12466.mulPoly_not_isCompletePermutation_two`,
  `Papers.arxiv_2310_12466.mulPoly_not_isMaximallyComplete`,
  `Papers.arxiv_2310_12466.mulPoly_completeToLevel_counterexample`: multiplicative-family
  completeness and sharp threshold counterexample.
- `Papers.arxiv_2310_12466.C_mul_addPoly_isMaximallyComplete`,
  `Papers.arxiv_2310_12466.C_mul_mulPoly_isMaximallyComplete_iff`,
  `Papers.arxiv_2310_12466.C_mul_mulPoly_isMaximallyComplete_of_mem_range`,
  `Papers.arxiv_2310_12466.C_mul_addPoly_nonLinear`,
  `Papers.arxiv_2310_12466.C_mul_mulPoly_nonLinear`,
  `Papers.arxiv_2310_12466.exists_notMem_range_natCast_of_isMiddleSubfield`,
  `Papers.arxiv_2310_12466.maxcpp_counterexample_base_in_prime`,
  `Papers.arxiv_2310_12466.maxcpp_counterexample_mismatched_subfields`,
  `Papers.arxiv_2310_12466.maxcpp_counterexample_mul_bad_c`: maximal completeness over middle
  subfields and boundary counterexamples.
- `Papers.arxiv_2310_12466.exists_nonLinear_isMaximallyComplete_of_composite`,
  `Papers.arxiv_2310_12466.exists_nonLinear_isMaximallyComplete_galoisField`,
  `Papers.arxiv_2310_12466.exists_nonLinear_isCompleteToLevel_of_nonPrime`,
  `Papers.arxiv_2310_12466.not_exists_nonLinear_reduced_isCompleteToLevel_prime`,
  `Papers.arxiv_2310_12466.not_exists_nonAffine_isCompleteToLevel_prime`,
  `Papers.arxiv_2310_12466.not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five`,
  `Papers.arxiv_2310_12466.example_addPoly_f25_eq`,
  `Papers.arxiv_2310_12466.example_addPoly_f25_complete`,
  `Papers.arxiv_2310_12466.example_mulPoly_f25_eq`,
  `Papers.arxiv_2310_12466.example_mulPoly_f25_level2_not_3`,
  `Papers.arxiv_2310_12466.example_addPoly_f49_eq`,
  `Papers.arxiv_2310_12466.example_addPoly_f49_complete`,
  `Papers.arxiv_2310_12466.example_mulPoly_f49_eq`,
  `Papers.arxiv_2310_12466.example_mulPoly_f49_level4_not_5`: main existence theorems,
  prime-field rigidity, and concrete examples.

## Source correspondence

- `main.tex` (`arXiv:2310.12466`):
  - Section 1, affine example (lines 90–94): `linearPoly_isMaximallyComplete_of_notMem_range`,
    `linearPoly_isCompleteToLevel_iff_of_natCast`, `example_neg_X_add_C_not_isCompletePermutation`.
  - Section 2, Theorem 1 (lines 221–245): `addPoly_add_natCast_mul_X`,
    `addPoly_isCompleteToLevel`, `addPoly_not_isMaximallyComplete`,
    `addPoly_nonLinear_isCompleteToLevel`.
  - Section 2, Theorem 2 (lines 247–261): `mulPoly_isCompleteToLevel_of_notMem`,
    `mulPoly_isCompleteToLevel_iff`, `mulPoly_isCompleteToLevel_of_natCast`,
    `mulPoly_not_isCompleteToLevel_of_natCast`, `mulPoly_not_isCompletePermutation_two`,
    `mulPoly_not_isMaximallyComplete`, `mulPoly_completeToLevel_counterexample`.
  - Section 2, Theorem 3 (lines 269–295): `C_mul_addPoly_isMaximallyComplete`,
    `C_mul_mulPoly_isMaximallyComplete_iff`, `C_mul_mulPoly_isMaximallyComplete_of_mem_range`,
    `C_mul_addPoly_nonLinear`, `C_mul_mulPoly_nonLinear`,
    `exists_notMem_range_natCast_of_isMiddleSubfield`, `maxcpp_counterexample_base_in_prime`,
    `maxcpp_counterexample_mismatched_subfields`, `maxcpp_counterexample_mul_bad_c`.
  - Section 1, Theorem A (lines 105–108): `exists_nonLinear_isMaximallyComplete_of_composite`,
    `exists_nonLinear_isMaximallyComplete_galoisField`.
  - Section 1, Theorem B (lines 116–118): `exists_nonLinear_isCompleteToLevel_of_nonPrime`,
    `not_exists_nonLinear_reduced_isCompleteToLevel_prime`,
    `not_exists_nonAffine_isCompleteToLevel_prime`,
    `not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five`.
  - Section 2, Examples (lines 346–355): `example_addPoly_f25_eq`,
    `example_addPoly_f25_complete`, `example_mulPoly_f25_eq`, `example_mulPoly_f25_level2_not_3`,
    `example_addPoly_f49_eq`, `example_addPoly_f49_complete`, `example_mulPoly_f49_eq`,
    `example_mulPoly_f49_level4_not_5`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2310_12466

local instance instFactPrimeFiveComp : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenComp : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Private Helpers -/

private lemma exists_notMem_range_of_two_le_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hdeg : 2 ≤ Module.finrank K L) : ∃ a : L, a ∉ Set.range (algebraMap K L) := by
  by_contra h
  push Not at h
  have hbot : (⊥ : IntermediateField K L) = ⊤ := by
    ext x
    simp [IntermediateField.mem_bot, h x]
  have hfin : Module.finrank K ↥(⊥ : IntermediateField K L) =
      Module.finrank K ↥(⊤ : IntermediateField K L) := by
    rw [hbot]
  rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at hfin
  omega

private lemma exists_notMem_range_of_ne_top {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : IntermediateField F L} (hE : E ≠ ⊤) : ∃ a : L, a ∉ Set.range (algebraMap E L) := by
  by_contra h
  push Not at h
  apply hE
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  obtain ⟨y, rfl⟩ := h x
  exact y.2

private lemma two_le_finrank_of_ne_top {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    {E : IntermediateField F L} (hE : E ≠ ⊤) : 2 ≤ Module.finrank E L := by
  by_contra hlt
  have hpos : 0 < Module.finrank E L := Module.finrank_pos
  have h1 : Module.finrank E L = 1 := by omega
  have hmul := Module.finrank_mul_finrank F E L
  rw [h1, mul_one] at hmul
  apply hE
  rw [IntermediateField.eq_iff_finrank_eq E ⊤, IntermediateField.finrank_top']
  exact hmul

private lemma ringChar_eq_of_algebra (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ringChar K = ringChar L := by
  have _ : CharP K (ringChar L) :=
    ⟨fun n ↦ by rw [← (algebraMap K L).injective.eq_iff, map_zero, map_natCast, ringChar.spec]⟩
  exact ringChar.eq K (ringChar L)

private lemma natCast_ringChar_sub_one {K : Type*} [Field K] [Finite K] :
    ((ringChar K - 1 : ℕ) : K) = -1 := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hadd : ((ringChar K - 1 : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.pos, ringChar.Nat.cast_ringChar]
  exact eq_neg_of_add_eq_zero_left hadd

private lemma isPermutation_C_mul {L : Type*} [Field L] {u : L} (hu : u ≠ 0) {f : L[X]}
    (hf : f.IsPermutation) : (C u * f).IsPermutation := by
  have hcomp : C u * f = (C u * X).comp f := by simp
  rw [hcomp]
  exact (Ne.isUnit hu).isPermutation_C_mul_X.comp hf

private lemma add_natCast_ne_zero_of_notMem {K : Type*} [Field K] [Finite K] {b : K}
    (hb : b ∉ Set.range (Nat.cast : ℕ → K)) (j : ℕ) : b + (j : K) ≠ 0 := by
  intro hzero
  apply hb
  refine ⟨j * (ringChar K - 1), ?_⟩
  rw [Nat.cast_mul, natCast_ringChar_sub_one, mul_neg_one]
  exact (eq_neg_of_add_eq_zero_left hzero).symm

private lemma mem_range_natCast_of_mul_sub_one {E : Type*} [Field E] [Finite E] {b c : E}
    (hc : c ∈ Set.range (Nat.cast : ℕ → E)) (hc1 : c ≠ 1) :
    b * (c - 1) ∈ Set.range (Nat.cast : ℕ → E) → b ∈ Set.range (Nat.cast : ℕ → E) := by
  rintro ⟨r, hr⟩
  obtain ⟨n, rfl⟩ := hc
  let p := ringChar E
  have _ : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let k : ℕ := n + (p - 1)
  have hk_eq : (k : E) = (n : E) - 1 := by
    dsimp only [k]
    rw [Nat.cast_add, natCast_ringChar_sub_one, ← sub_eq_add_neg]
  have hk0 : (k : E) ≠ 0 := by
    rw [hk_eq]
    exact sub_ne_zero.mpr hc1
  let φ : ZMod p →+* E := ZMod.castHom (dvd_refl p) E
  have hkZ : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hk0
    have hmap : φ (k : ZMod p) = (k : E) := by simp [φ]
    rw [← hmap, h0, map_zero]
  let z : ZMod p := (r : ZMod p) * (k : ZMod p)⁻¹
  have hz_eq : φ z * (k : E) = (r : E) := by
    have hzk : z * (k : ZMod p) = (r : ZMod p) := by
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hkZ, mul_one]
    have hmap : φ z * φ (k : ZMod p) = φ (r : ZMod p) := by rw [← map_mul, hzk]
    have hk_cast : φ (k : ZMod p) = (k : E) := by simp [φ]
    have hr_cast : φ (r : ZMod p) = (r : E) := by simp [φ]
    rw [hk_cast, hr_cast] at hmap
    exact hmap
  have hbz : b = φ z := mul_right_cancel₀ hk0 (by rw [hz_eq, hr, hk_eq])
  refine ⟨z.val, ?_⟩
  rw [hbz, ← ZMod.natCast_zmod_val z]
  simp [φ]

private lemma natCast_succ_ne_zero_of_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    (j : ℕ) (hj : j + 1 < ringChar L) :
    ((j + 1 : ℕ) : L) ≠ 0 ∧ ((j + 1 : ℕ) : K) ≠ 0 := by
  have hjL : ((j + 1 : ℕ) : L) ≠ 0 := by
    rw [ne_eq, ringChar.spec]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj
  have hjK : ((j + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    apply hjL
    have halg : ((j + 1 : ℕ) : L) = algebraMap K L ((j + 1 : ℕ) : K) := by simp
    rw [halg, h0, map_zero]
  exact ⟨hjL, hjK⟩

/-! ### 1. Affine Completeness Thresholds -/

section Affine

/-- Over a finite field $K$, a linear polynomial $a X + b \in K[X]$ whose leading coefficient $a$
lies outside the prime subfield $\mathrm{range}(\mathbb{N} \to K)$ is maximally complete. -/
theorem linearPoly_isMaximallyComplete_of_notMem_range {K : Type*} [Field K] [Finite K]
    {a : K} (ha : a ∉ Set.range (Nat.cast : ℕ → K)) (b : K) :
    (C a * X + C b).IsMaximallyComplete :=
  FiniteField.isMaximallyComplete_C_mul_X_add_C ha b

/-- Over a finite field $K$ of characteristic $p = \mathrm{ringChar}(K)$, for any integer
$1 \le a' \le p - 1$, $b \in K$, and $k > 0$, the prime-subfield linear polynomial $a' X + b$ is
complete to level $k$ if and only if $k \le p - 1 - a'$. -/
theorem linearPoly_isCompleteToLevel_iff_of_natCast {K : Type*} [Field K] [Finite K]
    {a' : ℕ} (ha1 : 1 ≤ a') (ha2 : a' ≤ ringChar K - 1) (b : K) {k : ℕ} (hk : 0 < k) :
    (C (a' : K) * X + C b).IsCompleteToLevel k ↔ k ≤ ringChar K - 1 - a' := by
  refine ⟨fun hcomp ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hgt
    have hk_ge : ringChar K - a' ≤ k := by omega
    have hpos : 0 < ringChar K - a' := by omega
    exact FiniteField.not_isCompleteToLevel_C_mul_X_add_C_of_natCast ha2 b (hcomp.mono hpos hk_ge)
  · have hlt : a' < ringChar K - 1 := by omega
    exact (FiniteField.isCompleteToLevel_C_mul_X_add_C_of_natCast ha1 hlt b).mono hk hle

/-- Boundary witness over $\mathbb{F}_5$: the linear polynomial $-X + 1 \in \mathbb{F}_5[X]$
(corresponding to $a' = 4 = 5 - 1$, where $p - 1 - a' = 0$) is not a complete permutation
polynomial. -/
theorem example_neg_X_add_C_not_isCompletePermutation :
    ¬ (-X + C (1 : ZMod 5)).IsCompletePermutation :=
  FiniteField.not_isCompletePermutation_neg_X_add_C (1 : ZMod 5)

end Affine

/-! ### 2. Completeness of the Additive Family -/

section AdditiveCompleteness

/-- Algebraic shift identity for the additive family: whenever $(j + 1 : K) \ne 0$,
$f_{c+}(X) + j X = (j + 1) f_{c / (j + 1)+}(X)$ in $L[X]$. -/
theorem addPoly_add_natCast_mul_X {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : K) {j : ℕ} (hj : ((j + 1 : ℕ) : K) ≠ 0) :
    addPoly K L c + C (j : L) * X =
      C ((j + 1 : ℕ) : L) * addPoly K L (c / ((j + 1 : ℕ) : K)) := by
  rw [addPoly_def, addPoly_def]
  set S : L[X] := ∑ i ∈ Finset.Icc 1 (mParam K L), X ^ (i * (Nat.card K - 1))
  have hmul : ((j + 1 : ℕ) : L) * algebraMap K L (c / ((j + 1 : ℕ) : K)) =
      algebraMap K L c := by
    have hcast : ((j + 1 : ℕ) : L) = algebraMap K L ((j + 1 : ℕ) : K) := by simp
    rw [hcast, ← map_mul, mul_div_cancel₀ _ hj]
  calc
    X + C (algebraMap K L c) * S + C (j : L) * X
        = C ((j : L) + 1) * X + C (algebraMap K L c) * S := by rw [C_add, C_1]; ring
    _ = C ((j + 1 : ℕ) : L) * X +
          C (((j + 1 : ℕ) : L) * algebraMap K L (c / ((j + 1 : ℕ) : K))) * S := by
        rw [hmul, Nat.cast_add_one]
    _ = C ((j + 1 : ℕ) : L) *
          (X + C (algebraMap K L (c / ((j + 1 : ℕ) : K))) * S) := by
        rw [C_mul]
        ring

/-- For every finite extension $L / K$ of characteristic $p = \mathrm{ringChar}(L) \ge 3$ and every
$c \in K$, `addPoly K L c` is complete to level $p - 2$. -/
theorem addPoly_isCompleteToLevel {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (hp3 : 3 ≤ ringChar L) (c : K) :
    (addPoly K L c).IsCompleteToLevel (ringChar L - 2) := by
  rw [isCompleteToLevel_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  obtain ⟨hjL, hjK⟩ := natCast_succ_ne_zero_of_lt (K := K) (L := L) j (by omega)
  rw [addPoly_add_natCast_mul_X c hjK]
  exact isPermutation_C_mul hjL (addPoly_isPermutation K L _)

/-- For any finite extension $L / K$ and any $c \in K$, `addPoly K L c` is never maximally
complete (at $j = \mathrm{ringChar}(L) - 1$, $f_{c+}(X) + j X$ maps both $0$ and $1$ to $0$). -/
theorem addPoly_not_isMaximallyComplete {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (c : K) : ¬ (addPoly K L c).IsMaximallyComplete := by
  intro hf
  rw [isMaximallyComplete_iff] at hf
  have hperm := hf.isPermutation_add_natCast_mul_X (le_refl (ringChar L - 1))
  have hm1 : ((ringChar L - 1 : ℕ) : L) = -1 := natCast_ringChar_sub_one
  have hev0 : (addPoly K L c + C ((ringChar L - 1 : ℕ) : L) * X).eval 0 = 0 := by
    simp [eval_addPoly_mem c ⟨0, map_zero _⟩]
  have hev1 : (addPoly K L c + C ((ringChar L - 1 : ℕ) : L) * X).eval 1 = 0 := by
    simp [eval_addPoly_mem c ⟨1, map_one _⟩, hm1]
  exact zero_ne_one (hperm.1 (hev0.trans hev1.symm))

/-- When $[L : K] \ge 2$, $\mathrm{ringChar}(L) \ge 3$, and $c \ne 0$, `addPoly K L c` is a
$(p - 2)$-complete permutation polynomial with $1 < \mathrm{natDegree} < |L|$ that is not affine
as a function $L \to L$. -/
theorem addPoly_nonLinear_isCompleteToLevel {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hdeg : 2 ≤ Module.finrank K L) (hp3 : 3 ≤ ringChar L)
    {c : K} (hc : c ≠ 0) :
    (addPoly K L c).IsCompleteToLevel (ringChar L - 2) ∧
      1 < (addPoly K L c).natDegree ∧
      (addPoly K L c).natDegree < Nat.card L ∧
      ¬ ∃ u v : L, ∀ x : L, (addPoly K L c).eval x = u * x + v :=
  ⟨addPoly_isCompleteToLevel hp3 c, one_lt_natDegree_addPoly hdeg hc,
    natDegree_addPoly_lt_card hdeg hc, not_eval_eq_affine_addPoly hdeg hc⟩

end AdditiveCompleteness

/-! ### 3. Completeness of the Multiplicative Family and Sharp Characterization -/

section MultiplicativeCompleteness

/-- Algebraic shift identity for the multiplicative family: whenever $(j + 1 : K) \ne 0$,
$f_{c*}(X) + j X = (j + 1) f_{c / (j + 1)*}(X)$ in $L[X]$. -/
theorem mulPoly_add_natCast_mul_X {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : K) {j : ℕ} (hj : ((j + 1 : ℕ) : K) ≠ 0) :
    mulPoly K L c + C (j : L) * X =
      C ((j + 1 : ℕ) : L) * mulPoly K L (c / ((j + 1 : ℕ) : K)) := by
  rw [mulPoly_def, mulPoly_def]
  set S : L[X] := ∑ i ∈ Finset.Icc 1 (mParam K L), X ^ (i * (Nat.card K - 1))
  have hmul : ((j + 1 : ℕ) : L) * algebraMap K L (c / ((j + 1 : ℕ) : K)) =
      algebraMap K L c := by
    have hcast : ((j + 1 : ℕ) : L) = algebraMap K L ((j + 1 : ℕ) : K) := by simp
    rw [hcast, ← map_mul, mul_div_cancel₀ _ hj]
  calc
    X + C (algebraMap K L c) * X * S + C (j : L) * X
        = C ((j : L) + 1) * X + C (algebraMap K L c) * X * S := by rw [C_add, C_1]; ring
    _ = C ((j + 1 : ℕ) : L) * X +
          C (((j + 1 : ℕ) : L) * algebraMap K L (c / ((j + 1 : ℕ) : K))) * X * S := by
        rw [hmul, Nat.cast_add_one]
    _ = C ((j + 1 : ℕ) : L) *
          (X + C (algebraMap K L (c / ((j + 1 : ℕ) : K))) * X * S) := by
        rw [C_mul]
        ring

/-- For a finite extension $L / K$ with $\mathrm{ringChar}(L) \ge 3$, if $c = 0$ or
$c \notin \mathrm{range}(\mathbb{N} \to K)$, then `mulPoly K L c` is complete to level
$\mathrm{ringChar}(L) - 2$. -/
theorem mulPoly_isCompleteToLevel_of_notMem {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hp3 : 3 ≤ ringChar L) {c : K}
    (hc : c = 0 ∨ c ∉ Set.range (Nat.cast : ℕ → K)) :
    (mulPoly K L c).IsCompleteToLevel (ringChar L - 2) := by
  rw [isCompleteToLevel_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  obtain ⟨hjL, hjK⟩ := natCast_succ_ne_zero_of_lt (K := K) (L := L) j (by omega)
  have hc' : c / ((j + 1 : ℕ) : K) ≠ 1 := by
    intro h1
    have hceq : c = ((j + 1 : ℕ) : K) := (div_eq_one_iff_eq hjK).mp h1
    rcases hc with rfl | hnot
    · exact hjK hceq.symm
    · exact hnot ⟨j + 1, hceq.symm⟩
  rw [mulPoly_add_natCast_mul_X c hjK]
  exact isPermutation_C_mul hjL (mulPoly_isPermutation K L _ hc')

/-- When $[L : K] = 1$, `mulPoly K L c` equals `X` and is complete to level
$\mathrm{ringChar}(L) - 2$ for any $c \in K$. -/
theorem mulPoly_isCompleteToLevel_of_finrank_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] (hdeg : Module.finrank K L = 1) (hp3 : 3 ≤ ringChar L) (c : K) :
    (mulPoly K L c).IsCompleteToLevel (ringChar L - 2) := by
  have hmul : mulPoly K L c = X := by
    rw [mulPoly_def, mParam_eq_zero_of_finrank_eq_one hdeg]
    simp
  rw [hmul, isCompleteToLevel_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  obtain ⟨hjL, _⟩ := natCast_succ_ne_zero_of_lt (K := K) (L := L) j (by omega)
  have hpoly : X + C (j : L) * X = C ((j + 1 : ℕ) : L) * X := by
    rw [Nat.cast_add_one, C_add, C_1]
    ring
  rw [hpoly]
  exact (Ne.isUnit hjL).isPermutation_C_mul_X

/-- For a prime-subfield parameter $a' \in \mathbb{N}$ with $3 \le a' \le \mathrm{ringChar}(L) - 1$,
`mulPoly K L (a' : K)` is complete to level $a' - 2$. -/
theorem mulPoly_isCompleteToLevel_of_natCast {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {a' : ℕ} (ha3 : 3 ≤ a') (ha2 : a' ≤ ringChar L - 1) :
    (mulPoly K L (a' : K)).IsCompleteToLevel (a' - 2) := by
  rw [isCompleteToLevel_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  obtain ⟨hjL, hjK⟩ := natCast_succ_ne_zero_of_lt (K := K) (L := L) j (by omega)
  have hc' : (a' : K) / ((j + 1 : ℕ) : K) ≠ 1 := by
    intro h1
    have hceq : (a' : K) = ((j + 1 : ℕ) : K) := (div_eq_one_iff_eq hjK).mp h1
    have hsub : ((a' - (j + 1) : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (by omega), hceq, sub_self]
    have hsubL : ((a' - (j + 1) : ℕ) : L) = 0 := by
      have halg : ((a' - (j + 1) : ℕ) : L) = algebraMap K L ((a' - (j + 1) : ℕ) : K) := by simp
      rw [halg, hsub, map_zero]
    rw [ringChar.spec] at hsubL
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsubL
  rw [mulPoly_add_natCast_mul_X (a' : K) hjK]
  exact isPermutation_C_mul hjL (mulPoly_isPermutation K L _ hc')

/-- Sharp failure threshold for prime-subfield parameters: when $[L : K] \ge 2$ and $a' \ge 2$,
`mulPoly K L (a' : K)` fails to be complete to level $a' - 1$ (since $f_{a'*} + (a' - 1) X$ maps
both $0$ and every $a \in L \setminus K$ to $0$). -/
theorem mulPoly_not_isCompleteToLevel_of_natCast {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] {a' : ℕ} (ha1 : 2 ≤ a') (hdeg : 2 ≤ Module.finrank K L) :
    ¬ (mulPoly K L (a' : K)).IsCompleteToLevel (a' - 1) := by
  intro hcomp
  have hperm := hcomp.isPermutation_add_natCast_mul_X (le_refl (a' - 1))
  obtain ⟨a, ha⟩ := exists_notMem_range_of_two_le_finrank hdeg
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, map_zero _⟩
  have hev0 : (mulPoly K L (a' : K) + C ((a' - 1 : ℕ) : L) * X).eval 0 = 0 := by
    simp [eval_mulPoly_mem (a' : K) ⟨0, map_zero _⟩]
  have heva : (mulPoly K L (a' : K) + C ((a' - 1 : ℕ) : L) * X).eval a = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_mulPoly_notMem (a' : K) ha]
    rw [map_natCast]
    have hcast : (1 : L) + ((a' - 1 : ℕ) : L) = (a' : L) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (by omega : 1 ≤ a')]
    calc
      a * (1 - (a' : L)) + ((a' - 1 : ℕ) : L) * a
          = a * ((1 : L) + ((a' - 1 : ℕ) : L) - (a' : L)) := by ring
      _ = 0 := by rw [hcast, sub_self, mul_zero]
  exact ha0 (hperm.1 (heva.trans hev0.symm))

/-- Repaired sharp characterization for `mulPoly K L c`: when $[L : K] \ge 2$,
$\mathrm{ringChar}(L) \ge 3$, and $c \ne 1$, `mulPoly K L c` is $(\mathrm{ringChar}(L) - 2)$-
complete if and only if $c = 0$ or $c \notin \mathrm{range}(\mathbb{N} \to K)$. -/
theorem mulPoly_isCompleteToLevel_iff {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : 2 ≤ Module.finrank K L) (hp3 : 3 ≤ ringChar L) {c : K} (hc : c ≠ 1) :
    (mulPoly K L c).IsCompleteToLevel (ringChar L - 2) ↔
      c = 0 ∨ c ∉ Set.range (Nat.cast : ℕ → K) := by
  refine ⟨fun hcomp ↦ ?_, mulPoly_isCompleteToLevel_of_notMem hp3⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hc0, ⟨n, rfl⟩⟩
  have hrc : ringChar K = ringChar L := ringChar_eq_of_algebra K L
  let a' := n % ringChar L
  have hp : (ringChar L).Prime := CharP.char_is_prime L (ringChar L)
  have _ : CharP K (ringChar L) := ⟨fun m ↦ by rw [← hrc, ringChar.spec]⟩
  have hcast : (a' : K) = (n : K) := (CharP.cast_eq_mod K (ringChar L) n).symm
  have ha0 : a' ≠ 0 := by
    intro h0
    apply hc0
    rw [← hcast, h0, Nat.cast_zero]
  have ha1 : a' ≠ 1 := by
    intro h1
    apply hc
    rw [← hcast, h1, Nat.cast_one]
  have ha2 : 2 ≤ a' := by omega
  have ha_le : a' ≤ ringChar L - 1 := by
    have hlt := Nat.mod_lt n hp.pos
    omega
  rw [← hcast] at hcomp
  exact mulPoly_not_isCompleteToLevel_of_natCast ha2 hdeg
    (hcomp.mono (by omega) (by omega))

/-- Whenever $[L : K] \ge 2$, `mulPoly K L 2` is not a complete permutation polynomial. -/
theorem mulPoly_not_isCompletePermutation_two {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hdeg : 2 ≤ Module.finrank K L) :
    ¬ (mulPoly K L (2 : K)).IsCompletePermutation := by
  rw [← isCompleteToLevel_one_iff]
  have h := mulPoly_not_isCompleteToLevel_of_natCast (K := K) (L := L)
    (a' := 2) (le_refl 2) hdeg
  simpa using h

/-- For any finite extension $L / K$ and any $c \in K$, `mulPoly K L c` is never maximally
complete (at $j = \mathrm{ringChar}(L) - 1$, $f_{c*}(X) + j X$ maps both $0$ and $1$ to $0$). -/
theorem mulPoly_not_isMaximallyComplete {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (c : K) : ¬ (mulPoly K L c).IsMaximallyComplete := by
  intro hf
  rw [isMaximallyComplete_iff] at hf
  have hperm := hf.isPermutation_add_natCast_mul_X (le_refl (ringChar L - 1))
  have hm1 : ((ringChar L - 1 : ℕ) : L) = -1 := natCast_ringChar_sub_one
  have hev0 : (mulPoly K L c + C ((ringChar L - 1 : ℕ) : L) * X).eval 0 = 0 := by
    simp [eval_mulPoly_mem c ⟨0, map_zero _⟩]
  have hev1 : (mulPoly K L c + C ((ringChar L - 1 : ℕ) : L) * X).eval 1 = 0 := by
    simp [eval_mulPoly_mem c ⟨1, map_one _⟩, hm1]
  exact zero_ne_one (hperm.1 (hev0.trans hev1.symm))

/-- Concrete counterexample over $\mathbb{F}_{25} = \mathrm{GF}(5, 2)$ over $\mathbb{F}_5$:
for $c = 2 \in \mathbb{F}_5 \setminus \{1\}$, `mulPoly (ZMod 5) (GaloisField 5 2) 2` fails to be
$3$-complete (and is not even a complete permutation polynomial). -/
theorem mulPoly_completeToLevel_counterexample :
    let c : ZMod 5 := 2
    c ≠ 1 ∧ 3 ≤ ringChar (GaloisField 5 2) ∧
      2 ≤ Module.finrank (ZMod 5) (GaloisField 5 2) ∧
      ¬ (mulPoly (ZMod 5) (GaloisField 5 2) c).IsCompleteToLevel
          (ringChar (GaloisField 5 2) - 2) ∧
      ¬ (mulPoly (ZMod 5) (GaloisField 5 2) c).IsCompletePermutation := by
  have hrc : ringChar (GaloisField 5 2) = 5 := ringChar.eq (GaloisField 5 2) 5
  have hfin : Module.finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 two_ne_zero
  have hp3 : 3 ≤ ringChar (GaloisField 5 2) := by omega
  have hdeg : 2 ≤ Module.finrank (ZMod 5) (GaloisField 5 2) := by omega
  have hncp := mulPoly_not_isCompletePermutation_two hdeg
  refine ⟨by decide, hp3, hdeg, fun hcomp ↦ hncp ?_, hncp⟩
  exact (hcomp.mono (by omega : 0 < 1)
    (by omega : 1 ≤ ringChar (GaloisField 5 2) - 2)).isCompletePermutation

end MultiplicativeCompleteness

/-! ### 4. Maximal Completeness via Middle Subfields and Boundary Counterexamples -/

section MaximalCompleteness

private lemma C_mul_addPoly_add_natCast_mul_X {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) {b c : E} {j : ℕ} (hbj : b + (j : E) ≠ 0) :
    C (algebraMap E L b) * addPoly E L c + C (j : L) * X =
      C (algebraMap E L (b + (j : E))) * addPoly E L (b * c / (b + (j : E))) := by
  rw [addPoly_def, addPoly_def]
  set S : L[X] := ∑ i ∈ Finset.Icc 1 (mParam E L), X ^ (i * (Nat.card E - 1))
  have hmul : algebraMap E L (b + (j : E)) * algebraMap E L (b * c / (b + (j : E))) =
      algebraMap E L b * algebraMap E L c := by
    rw [← map_mul, mul_div_cancel₀ _ hbj, map_mul]
  have hL : C (algebraMap E L (b + (j : E))) *
      (C (algebraMap E L (b * c / (b + (j : E)))) * S) =
      C (algebraMap E L b) * C (algebraMap E L c) * S := by
    rw [← mul_assoc, ← C_mul, hmul, map_mul]
  rw [mul_add, mul_add, hL, map_add, map_natCast, C_add, add_mul]
  simp only [map_natCast]
  ring

private lemma C_mul_mulPoly_add_natCast_mul_X {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) {b c : E} {j : ℕ} (hbj : b + (j : E) ≠ 0) :
    C (algebraMap E L b) * mulPoly E L c + C (j : L) * X =
      C (algebraMap E L (b + (j : E))) * mulPoly E L (b * c / (b + (j : E))) := by
  rw [mulPoly_def, mulPoly_def]
  set S : L[X] := ∑ i ∈ Finset.Icc 1 (mParam E L), X ^ (i * (Nat.card E - 1))
  have hmul : algebraMap E L (b + (j : E)) * algebraMap E L (b * c / (b + (j : E))) =
      algebraMap E L b * algebraMap E L c := by
    rw [← map_mul, mul_div_cancel₀ _ hbj, map_mul]
  have hL : C (algebraMap E L (b + (j : E))) *
      (C (algebraMap E L (b * c / (b + (j : E)))) * X * S) =
      C (algebraMap E L b) * C (algebraMap E L c) * X * S := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, hmul, map_mul]
  rw [mul_add, mul_add, hL, map_add, map_natCast, C_add, add_mul]
  simp only [map_natCast]
  ring

/-- For an intermediate field $E$ of a finite field extension $L / F$, if $b \in E$
lies outside the prime subfield $\mathrm{range}(\mathbb{N} \to E)$ and $c \in E$, then
$b f_{c+}(X)$ is maximally complete. -/
theorem C_mul_addPoly_isMaximallyComplete {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] (E : IntermediateField F L) {b : E}
    (hb : b ∉ Set.range (Nat.cast : ℕ → E)) (c : E) :
    (C (algebraMap E L b) * addPoly E L c).IsMaximallyComplete := by
  have _ : Finite E := Subtype.finite
  have hp : (ringChar L).Prime := CharP.char_is_prime L (ringChar L)
  rw [isMaximallyComplete_iff, isCompleteToLevel_iff]
  refine ⟨Nat.sub_pos_of_lt hp.one_lt, fun j _ ↦ ?_⟩
  have hbj : b + (j : E) ≠ 0 := add_natCast_ne_zero_of_notMem hb j
  have hbjL : algebraMap E L (b + (j : E)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap E L).injective).mpr hbj
  rw [C_mul_addPoly_add_natCast_mul_X E hbj]
  exact isPermutation_C_mul hbjL (addPoly_isPermutation E L _)

/-- Sharp criterion for maximal completeness of $b f_{c*}(X)$: for an intermediate field
$E \ne \top$ of $L / F$, $b \in E \setminus \mathrm{range}(\mathbb{N} \to E)$, and $c \in E$,
$b f_{c*}(X)$ is maximally complete if and only if
$b(c - 1) \notin \mathrm{range}(\mathbb{N} \to E)$. -/
theorem C_mul_mulPoly_isMaximallyComplete_iff {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] (E : IntermediateField F L) (hE : E ≠ ⊤) {b : E}
    (hb : b ∉ Set.range (Nat.cast : ℕ → E)) (c : E) :
    (C (algebraMap E L b) * mulPoly E L c).IsMaximallyComplete ↔
      b * (c - 1) ∉ Set.range (Nat.cast : ℕ → E) := by
  have _ : Finite E := Subtype.finite
  have hp : (ringChar L).Prime := CharP.char_is_prime L (ringChar L)
  refine ⟨fun hmax ⟨n, hn⟩ ↦ ?_, fun hbc ↦ ?_⟩
  · have hrc : ringChar E = ringChar L := ringChar_eq_of_algebra E L
    have _ : CharP E (ringChar L) := ⟨fun m ↦ by rw [← hrc, ringChar.spec]⟩
    let j : ℕ := n % ringChar L
    have hj_le : j ≤ ringChar L - 1 := by
      have hlt := Nat.mod_lt n hp.pos
      omega
    have hj_eq : (j : E) = b * (c - 1) := by
      rw [← hn]
      exact (CharP.cast_eq_mod E (ringChar L) n).symm
    have hperm := (isMaximallyComplete_iff.mp hmax).isPermutation_add_natCast_mul_X hj_le
    obtain ⟨a, ha⟩ := exists_notMem_range_of_ne_top hE
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha ⟨0, map_zero _⟩
    have hev0 : (C (algebraMap E L b) * mulPoly E L c + C (j : L) * X).eval 0 = 0 := by
      simp [eval_mulPoly_mem c ⟨0, map_zero _⟩]
    have heva : (C (algebraMap E L b) * mulPoly E L c + C (j : L) * X).eval a = 0 := by
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_mulPoly_notMem c ha]
      have hjL : (j : L) = algebraMap E L (b * (c - 1)) := by
        rw [← hj_eq, map_natCast]
      rw [hjL]
      have halg : algebraMap E L b * (a * (1 - algebraMap E L c)) +
          algebraMap E L (b * (c - 1)) * a = 0 := by
        rw [map_mul, map_sub, map_one]
        ring
      exact halg
    exact ha0 (hperm.1 (heva.trans hev0.symm))
  · rw [isMaximallyComplete_iff, isCompleteToLevel_iff]
    refine ⟨Nat.sub_pos_of_lt hp.one_lt, fun j _ ↦ ?_⟩
    have hbj : b + (j : E) ≠ 0 := add_natCast_ne_zero_of_notMem hb j
    have hbjL : algebraMap E L (b + (j : E)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap E L).injective).mpr hbj
    have hc' : b * c / (b + (j : E)) ≠ 1 := by
      intro h1
      have heq : b * c = b + (j : E) := (div_eq_one_iff_eq hbj).mp h1
      apply hbc
      refine ⟨j, ?_⟩
      calc
        (j : E) = b * c - b := eq_sub_of_add_eq' heq.symm
        _ = b * (c - 1) := by ring
    rw [C_mul_mulPoly_add_natCast_mul_X E hbj]
    exact isPermutation_C_mul hbjL (mulPoly_isPermutation E L _ hc')

/-- Whenever $E \ne \top$, $b \in E \setminus \mathrm{range}(\mathbb{N} \to E)$,
$c \in \mathrm{range}(\mathbb{N} \to E)$, and $c \ne 1$, the polynomial $b f_{c*}(X)$ is
maximally complete. -/
theorem C_mul_mulPoly_isMaximallyComplete_of_mem_range {F L : Type*} [Field F] [Field L]
    [Finite L] [Algebra F L] (E : IntermediateField F L) (hE : E ≠ ⊤) {b : E}
    (hb : b ∉ Set.range (Nat.cast : ℕ → E)) {c : E}
    (hc : c ∈ Set.range (Nat.cast : ℕ → E)) (hc1 : c ≠ 1) :
    (C (algebraMap E L b) * mulPoly E L c).IsMaximallyComplete := by
  have _ : Finite E := Subtype.finite
  rw [C_mul_mulPoly_isMaximallyComplete_iff E hE hb c]
  intro hmem
  exact hb (mem_range_natCast_of_mul_sub_one hc hc1 hmem)

/-- Non-linearity of $b f_{c+}(X)$ when $E \ne \top$, $b \ne 0$, and $c \ne 0$. -/
theorem C_mul_addPoly_nonLinear {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    {E : IntermediateField F L} (hE : E ≠ ⊤) {b : E} (hb : b ≠ 0) {c : E} (hc : c ≠ 0) :
    1 < (C (algebraMap E L b) * addPoly E L c).natDegree ∧
      (C (algebraMap E L b) * addPoly E L c).natDegree < Nat.card L ∧
      ¬ ∃ u v : L, ∀ x : L, (C (algebraMap E L b) * addPoly E L c).eval x = u * x + v := by
  have hdeg : 2 ≤ Module.finrank E L := two_le_finrank_of_ne_top hE
  have hbL : algebraMap E L b ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
  rw [natDegree_C_mul hbL]
  refine ⟨one_lt_natDegree_addPoly hdeg hc, natDegree_addPoly_lt_card hdeg hc, ?_⟩
  rintro ⟨u, v, huv⟩
  apply not_eval_eq_affine_addPoly hdeg hc
  refine ⟨(algebraMap E L b)⁻¹ * u, (algebraMap E L b)⁻¹ * v, fun x ↦ ?_⟩
  have hx := huv x
  simp only [eval_mul, eval_C] at hx
  calc
    (addPoly E L c).eval x
        = (algebraMap E L b)⁻¹ * (algebraMap E L b * (addPoly E L c).eval x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hbL, one_mul]
    _ = (algebraMap E L b)⁻¹ * (u * x + v) := by rw [hx]
    _ = (algebraMap E L b)⁻¹ * u * x + (algebraMap E L b)⁻¹ * v := by ring

/-- Non-linearity of $b f_{c*}(X)$ when $E \ne \top$, $b \ne 0$, and $c \ne 0$. -/
theorem C_mul_mulPoly_nonLinear {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    {E : IntermediateField F L} (hE : E ≠ ⊤) {b : E} (hb : b ≠ 0) {c : E} (hc : c ≠ 0) :
    1 < (C (algebraMap E L b) * mulPoly E L c).natDegree ∧
      (C (algebraMap E L b) * mulPoly E L c).natDegree < Nat.card L ∧
      ¬ ∃ u v : L, ∀ x : L, (C (algebraMap E L b) * mulPoly E L c).eval x = u * x + v := by
  have hdeg : 2 ≤ Module.finrank E L := two_le_finrank_of_ne_top hE
  have hbL : algebraMap E L b ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
  rw [natDegree_C_mul hbL]
  refine ⟨one_lt_natDegree_mulPoly hdeg hc, natDegree_mulPoly_lt_card hdeg hc, ?_⟩
  rintro ⟨u, v, huv⟩
  apply not_eval_eq_affine_mulPoly hdeg hc
  refine ⟨(algebraMap E L b)⁻¹ * u, (algebraMap E L b)⁻¹ * v, fun x ↦ ?_⟩
  have hx := huv x
  simp only [eval_mul, eval_C] at hx
  calc
    (mulPoly E L c).eval x
        = (algebraMap E L b)⁻¹ * (algebraMap E L b * (mulPoly E L c).eval x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hbL, one_mul]
    _ = (algebraMap E L b)⁻¹ * (u * x + v) := by rw [hx]
    _ = (algebraMap E L b)⁻¹ * u * x + (algebraMap E L b)⁻¹ * v := by ring

/-- Any middle subfield $E$ of a field extension $L / \mathbb{F}_p$ satisfies $E \ne \top$
and contains an element $b \in E \setminus \mathrm{range}(\mathbb{N} \to E)$. -/
theorem exists_notMem_range_natCast_of_isMiddleSubfield {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L]
    {E : IntermediateField (ZMod p) L} (hE : IsMiddleSubfield E) :
    E ≠ ⊤ ∧ ∃ b : E, b ∉ Set.range (Nat.cast : ℕ → E) := by
  rw [isMiddleSubfield_iff] at hE
  refine ⟨hE.2, ?_⟩
  have hex : ∃ x : L, x ∈ E ∧ x ∉ (⊥ : IntermediateField (ZMod p) L) := by
    by_contra h
    push Not at h
    apply hE.1
    exact le_antisymm (fun x hx ↦ h x hx) bot_le
  obtain ⟨x, hxE, hxbot⟩ := hex
  refine ⟨⟨x, hxE⟩, ?_⟩
  rintro ⟨n, hn⟩
  apply hxbot
  rw [IntermediateField.mem_bot]
  refine ⟨(n : ZMod p), ?_⟩
  have hval := congrArg Subtype.val hn
  change ((n : E) : L) = x at hval
  rw [← hval]
  simp

/-- The quadratic intermediate field $\mathbb{F}_9$ inside $\mathbb{F}_{81} = \mathrm{GF}(3, 4)$
over $\mathbb{F}_3$ is a middle subfield. -/
theorem isMiddleSubfield_frobeniusPow_three_four :
    IsMiddleSubfield (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2) := by
  rw [isMiddleSubfield_iff_finrank, IntermediateField.finrank_frobeniusPow,
    GaloisField.finrank 3 (by decide)]
  decide

/-- Counterexample 1 to the unamended middle-subfield statement on $\mathrm{GF}(3, 4)$: choosing
$b = -1 \in \mathbb{F}_3 \subset E$ in the middle subfield $E \cong \mathbb{F}_9$ fails to produce
a maximally complete polynomial ($-f_{1+}(X) + X$ vanishes at both $0$ and $1$). -/
theorem maxcpp_counterexample_base_in_prime :
    let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
    IsMiddleSubfield E ∧
      ¬ (C (algebraMap E (GaloisField 3 4) (-1 : E)) *
          addPoly E (GaloisField 3 4) (1 : E)).IsMaximallyComplete := by
  let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
  refine ⟨isMiddleSubfield_frobeniusPow_three_four, fun hmax ↦ ?_⟩
  have hrc : ringChar (GaloisField 3 4) = 3 := ringChar.eq (GaloisField 3 4) 3
  have hperm := (isMaximallyComplete_iff.mp hmax).isPermutation_add_natCast_mul_X
    (show 1 ≤ ringChar (GaloisField 3 4) - 1 by omega)
  have hev0 : (C (algebraMap E (GaloisField 3 4) (-1 : E)) *
      addPoly E (GaloisField 3 4) (1 : E) + C (1 : GaloisField 3 4) * X).eval 0 = 0 := by
    simp [eval_addPoly_mem (1 : E) ⟨0, map_zero _⟩]
  have hev1 : (C (algebraMap E (GaloisField 3 4) (-1 : E)) *
      addPoly E (GaloisField 3 4) (1 : E) + C (1 : GaloisField 3 4) * X).eval 1 = 0 := by
    simp [eval_addPoly_mem (1 : E) ⟨1, map_one _⟩]
  exact zero_ne_one (hperm.1 (hev0.trans hev1.symm))

/-- Counterexample 2 to the unamended middle-subfield statement on $\mathrm{GF}(3, 4)$: taking
$b \in E \setminus \mathbb{F}_3$ and $c = 1 \in \mathbb{F}_3$ from a *different* proper subfield
$\mathbb{F}_3$ yields a polynomial $b f_{1+}(X)$ (relative to $\mathbb{F}_3$) that is not even a
complete permutation polynomial, because $b f_{1+}(X) + X$ maps both $0$ and $b / (b + 1)$ to $0$.
-/
theorem maxcpp_counterexample_mismatched_subfields :
    let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
    IsMiddleSubfield E ∧
      ∃ b : E, b ∉ Set.range (Nat.cast : ℕ → E) ∧
        ¬ (C (algebraMap E (GaloisField 3 4) b) *
            addPoly (ZMod 3) (GaloisField 3 4) (1 : ZMod 3)).IsCompletePermutation := by
  let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
  have hE : IsMiddleSubfield E := isMiddleSubfield_frobeniusPow_three_four
  obtain ⟨_, b, hb⟩ := exists_notMem_range_natCast_of_isMiddleSubfield hE
  refine ⟨hE, b, hb, fun hcp ↦ ?_⟩
  have hperm := hcp.add_X_isPermutation
  let bL : GaloisField 3 4 := algebraMap E (GaloisField 3 4) b
  have hbL : bL ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 4)) := by
    rintro ⟨z, hz⟩
    apply hb
    refine ⟨z.val, ?_⟩
    apply (algebraMap E (GaloisField 3 4)).injective
    have hval : (z.val : ZMod 3) = z := ZMod.natCast_zmod_val z
    rw [map_natCast, ← map_natCast (algebraMap (ZMod 3) (GaloisField 3 4)) z.val, hval, hz]
  have hb0 : bL ≠ 0 := by
    rintro h0
    exact hbL ⟨0, by rw [map_zero, h0]⟩
  have hb1 : bL + 1 ≠ 0 := by
    intro h0
    apply hbL
    refine ⟨-1, ?_⟩
    rw [map_neg, map_one]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  let x : GaloisField 3 4 := bL / (bL + 1)
  have hx0 : x ≠ 0 := div_ne_zero hb0 hb1
  have hx_notMem : x ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 4)) := by
    rintro ⟨z, hz⟩
    have hz1 : z ≠ 1 := by
      rintro rfl
      rw [map_one] at hz
      have heq : bL = bL + 1 := (div_eq_one_iff_eq hb1).mp hz.symm
      exact zero_ne_one (by linear_combination heq)
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h1zL : 1 - algebraMap (ZMod 3) (GaloisField 3 4) z ≠ 0 := by
      rw [← map_one (algebraMap (ZMod 3) (GaloisField 3 4)), ← map_sub]
      exact (map_ne_zero_iff _ (algebraMap (ZMod 3) (GaloisField 3 4)).injective).mpr h1z
    have hmul : bL * (1 - algebraMap (ZMod 3) (GaloisField 3 4) z) =
        algebraMap (ZMod 3) (GaloisField 3 4) z := by
      have hdiv : bL = algebraMap (ZMod 3) (GaloisField 3 4) z * (bL + 1) :=
        (div_eq_iff hb1).mp hz.symm
      linear_combination hdiv
    apply hbL
    refine ⟨z * (1 - z)⁻¹, ?_⟩
    apply mul_right_cancel₀ h1zL
    rw [← map_one (algebraMap (ZMod 3) (GaloisField 3 4)), ← map_sub, ← map_mul,
      mul_assoc, inv_mul_cancel₀ h1z, mul_one, map_sub, map_one]
    exact hmul.symm
  have hev0 : (C bL * addPoly (ZMod 3) (GaloisField 3 4) (1 : ZMod 3) + X).eval 0 = 0 := by
    simp [eval_addPoly_mem (1 : ZMod 3) ⟨0, map_zero _⟩]
  have hevx : (C bL * addPoly (ZMod 3) (GaloisField 3 4) (1 : ZMod 3) + X).eval x = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X,
      eval_addPoly_notMem (1 : ZMod 3) hx_notMem, map_one]
    calc
      bL * (x - 1) + x = (bL + 1) * (bL / (bL + 1)) - bL := by dsimp only [x]; ring
      _ = 0 := by rw [mul_div_cancel₀ _ hb1, sub_self]
  exact hx0 (hperm.1 (hevx.trans hev0.symm))

/-- Counterexample 3 to the unamended middle-subfield statement on $\mathrm{GF}(3, 4)$: even with
$b \in E \setminus \mathbb{F}_3$ and $c = 1 + b^{-1} \in E \setminus \{1\}$ in the same middle
subfield $E$, $b f_{c*}(X) + X$ vanishes on $(L \setminus E) \cup \{0\}$, so $b f_{c*}(X)$ is
not a complete permutation polynomial. -/
theorem maxcpp_counterexample_mul_bad_c :
    let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
    IsMiddleSubfield E ∧
      ∃ b c : E, b ∉ Set.range (Nat.cast : ℕ → E) ∧ c ≠ 1 ∧
        ¬ (C (algebraMap E (GaloisField 3 4) b) *
            mulPoly E (GaloisField 3 4) c).IsCompletePermutation := by
  let E := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
  have hE : IsMiddleSubfield E := isMiddleSubfield_frobeniusPow_three_four
  obtain ⟨hE_ne_top, b, hb⟩ := exists_notMem_range_natCast_of_isMiddleSubfield hE
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb ⟨0, Nat.cast_zero⟩
  let c : E := 1 + b⁻¹
  have hc1 : c ≠ 1 := by
    intro h1
    have hinv : b⁻¹ = 0 := by linear_combination h1
    exact inv_ne_zero hb0 hinv
  refine ⟨hE, b, c, hb, hc1, fun hcp ↦ ?_⟩
  have hperm := hcp.add_X_isPermutation
  obtain ⟨a, ha⟩ := exists_notMem_range_of_ne_top hE_ne_top
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, map_zero _⟩
  have hev0 : (C (algebraMap E (GaloisField 3 4) b) *
      mulPoly E (GaloisField 3 4) c + X).eval 0 = 0 := by
    simp [eval_mulPoly_mem c ⟨0, map_zero _⟩]
  have heva : (C (algebraMap E (GaloisField 3 4) b) *
      mulPoly E (GaloisField 3 4) c + X).eval a = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_mulPoly_notMem c ha]
    have halg : algebraMap E (GaloisField 3 4) b *
        (a * (1 - algebraMap E (GaloisField 3 4) c)) + a = 0 := by
      have hc_eq : 1 - algebraMap E (GaloisField 3 4) c =
          -(algebraMap E (GaloisField 3 4) b)⁻¹ := by
        dsimp only [c]
        rw [map_add, map_one, map_inv₀]
        ring
      rw [hc_eq]
      calc
        algebraMap E (GaloisField 3 4) b * (a * -(algebraMap E (GaloisField 3 4) b)⁻¹) + a
            = -((algebraMap E (GaloisField 3 4) b *
                (algebraMap E (GaloisField 3 4) b)⁻¹) * a) + a := by ring
        _ = 0 := by
            have hbL : algebraMap E (GaloisField 3 4) b ≠ 0 :=
              (map_ne_zero_iff _ (algebraMap E (GaloisField 3 4)).injective).mpr hb0
            rw [mul_inv_cancel₀ hbL, one_mul, neg_add_cancel]
    exact halg
  exact ha0 (hperm.1 (heva.trans hev0.symm))

end MaximalCompleteness

/-! ### 5. Existence Theorems, Prime-Field Rigidity, and Concrete Examples -/

section MainTheoremsAndExamples

/-- Any finite field $L$ of cardinality $\mathrm{ringChar}(L)^n$ with composite exponent $n > 1$
admits a nonlinear maximally complete permutation polynomial. -/
theorem exists_nonLinear_isMaximallyComplete_of_composite {L : Type*} [Field L] [Finite L] {n : ℕ}
    (hn1 : 1 < n) (hnc : ¬ n.Prime) (hcard : Nat.card L = ringChar L ^ n) :
    ∃ f : L[X], f.IsMaximallyComplete ∧ 1 < f.natDegree ∧ f.natDegree < Nat.card L ∧
      ¬ ∃ u v : L, ∀ x : L, f.eval x = u * x + v := by
  let p := ringChar L
  have hp_prime : p.Prime := CharP.char_is_prime L p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP L p := ⟨fun m ↦ ringChar.spec L m⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hfin : Module.finrank (ZMod p) L = n := by
    have hm := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
    rw [Nat.card_zmod, hcard] at hm
    exact Nat.pow_right_injective hp_prime.two_le hm.symm
  obtain ⟨E, hE⟩ := (exists_isMiddleSubfield_iff_composite (F := ZMod p) (L := L)).mpr
    ⟨hfin.symm ▸ hn1, hfin.symm ▸ hnc⟩
  obtain ⟨hE_ne_top, b, hb⟩ := exists_notMem_range_natCast_of_isMiddleSubfield hE
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb ⟨0, Nat.cast_zero⟩
  refine ⟨C (algebraMap E L b) * addPoly E L (1 : E),
    C_mul_addPoly_isMaximallyComplete E hb (1 : E),
    C_mul_addPoly_nonLinear hE_ne_top hb0 one_ne_zero⟩

/-- Every Galois field $\mathrm{GF}(p, n)$ with prime $p$ and composite $n > 1$ admits a
nonlinear maximally complete permutation polynomial. -/
theorem exists_nonLinear_isMaximallyComplete_galoisField {p n : ℕ} [Fact p.Prime]
    (hn1 : 1 < n) (hnc : ¬ n.Prime) :
    ∃ f : (GaloisField p n)[X], f.IsMaximallyComplete ∧ 1 < f.natDegree ∧
      f.natDegree < Nat.card (GaloisField p n) ∧
      ¬ ∃ u v : GaloisField p n, ∀ x : GaloisField p n, f.eval x = u * x + v := by
  have hrc : ringChar (GaloisField p n) = p := ringChar.eq (GaloisField p n) p
  have hcard : Nat.card (GaloisField p n) = ringChar (GaloisField p n) ^ n := by
    rw [hrc, GaloisField.card p n (by omega)]
  exact exists_nonLinear_isMaximallyComplete_of_composite hn1 hnc hcard

/-- Repaired existence theorem for non-prime finite fields: every non-prime finite field $L$ of
characteristic $p \ge 3$ admits a nonlinear $(p - 2)$-complete permutation polynomial. -/
theorem exists_nonLinear_isCompleteToLevel_of_nonPrime {L : Type*} [Field L] [Finite L]
    (hp3 : 3 ≤ ringChar L) (hnp : ringChar L < Nat.card L) :
    ∃ f : L[X], f.IsCompleteToLevel (ringChar L - 2) ∧ 1 < f.natDegree ∧
      f.natDegree < Nat.card L ∧ ¬ ∃ u v : L, ∀ x : L, f.eval x = u * x + v := by
  let p := ringChar L
  have _ : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  have _ : CharP L p := ⟨fun m ↦ ringChar.spec L m⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hdeg : 2 ≤ Module.finrank (ZMod p) L := by
    by_contra hlt
    have hpos : 0 < Module.finrank (ZMod p) L := Module.finrank_pos
    have h1 : Module.finrank (ZMod p) L = 1 := by omega
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
    rw [Nat.card_zmod, h1, pow_one] at hcard
    omega
  exact ⟨addPoly (ZMod p) L (1 : ZMod p),
    addPoly_nonLinear_isCompleteToLevel hdeg hp3 (one_ne_zero : (1 : ZMod p) ≠ 0)⟩

/-- Prime-field obstruction: over a prime field $K$ of characteristic $p \ge 3$, no reduced
polynomial $f$ with $1 < \mathrm{natDegree}(f) < |K|$ is $(p - 2)$-complete. -/
theorem not_exists_nonLinear_reduced_isCompleteToLevel_prime {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = ringChar K) (hp3 : 3 ≤ ringChar K) :
    ¬ ∃ f : K[X], 1 < f.natDegree ∧ f.natDegree < Nat.card K ∧
      f.IsCompleteToLevel (ringChar K - 2) := by
  let _ := Fintype.ofFinite K
  rintro ⟨f, hdeg1, hdeg_lt, hf⟩
  have hFcard : Fintype.card K = ringChar K := Nat.card_eq_fintype_card.symm.trans hcard
  have hred : (f %ₘ (X ^ Fintype.card K - X)).natDegree = 1 :=
    FiniteField.natDegree_modByMonic_eq_one_of_isCompleteToLevel_prime hFcard hp3 hf
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by simp [Fintype.one_lt_card])
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg1
    omega
  have hlt : f.degree < (X ^ Fintype.card K - X : K[X]).degree := by
    rw [degree_eq_natDegree hf_ne, degree_X_pow_sub_X Fintype.one_lt_card,
      ← Nat.card_eq_fintype_card]
    exact_mod_cast hdeg_lt
  rw [(modByMonic_eq_self_iff hmonic).mpr hlt] at hred
  omega

/-- Prime-field obstruction against non-affine evaluation: over a prime field $K$ of characteristic
$p \ge 3$, no $(p - 2)$-complete polynomial fails to be an affine map $x \mapsto u x + v$. -/
theorem not_exists_nonAffine_isCompleteToLevel_prime {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = ringChar K) (hp3 : 3 ≤ ringChar K) :
    ¬ ∃ f : K[X], f.IsCompleteToLevel (ringChar K - 2) ∧
      ¬ ∃ u v : K, ∀ x : K, f.eval x = u * x + v := by
  rintro ⟨f, hf, hna⟩
  apply hna
  refine ⟨1, f.eval 0, fun x ↦ ?_⟩
  rw [one_mul]
  exact FiniteField.eval_eq_add_eval_zero_of_isCompleteToLevel_prime hcard hp3 hf x

/-- Concrete prime-field obstruction over $\mathbb{F}_5$: no reduced polynomial $f$ with
$1 < \mathrm{natDegree}(f) < 5$ is $3$-complete. -/
theorem not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five :
    ¬ ∃ f : (ZMod 5)[X], 1 < f.natDegree ∧ f.natDegree < 5 ∧ f.IsCompleteToLevel 3 :=
  FiniteField.not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five

private lemma sum_Icc_five {R : Type*} [CommRing R] (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 5, f j = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_Icc_seven {R : Type*} [CommRing R] (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 7, f j = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have h : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [h]
  simp [add_assoc]

/-- Explicit expansion of $f_{2+}(X) \in \mathbb{F}_{25}[X]$ over $\mathbb{F}_5$. -/
theorem example_addPoly_f25_eq :
    addPoly (ZMod 5) (GaloisField 5 2) 2 =
      2 * X ^ 20 + 2 * X ^ 16 + 2 * X ^ 12 + 2 * X ^ 8 + 2 * X ^ 4 + X := by
  rw [addPoly_def, mParam_def, GaloisField.finrank 5 two_ne_zero, Nat.card_zmod]
  have hm : ∑ i ∈ Finset.Ico 1 2, 5 ^ i = 5 := by norm_num
  rw [hm, sum_Icc_five, map_ofNat, map_ofNat]
  norm_num
  ring

/-- The additive-family polynomial $f_{2+}(X) \in \mathbb{F}_{25}[X]$ is $3$-complete. -/
theorem example_addPoly_f25_complete :
    (addPoly (ZMod 5) (GaloisField 5 2) 2).IsCompleteToLevel 3 := by
  have hrc : ringChar (GaloisField 5 2) = 5 := ringChar.eq (GaloisField 5 2) 5
  simpa [hrc] using addPoly_isCompleteToLevel (K := ZMod 5) (L := GaloisField 5 2) (by omega) 2

/-- Explicit expansion of $f_{4*}(X) \in \mathbb{F}_{25}[X]$ over $\mathbb{F}_5$. -/
theorem example_mulPoly_f25_eq :
    mulPoly (ZMod 5) (GaloisField 5 2) 4 =
      4 * X ^ 21 + 4 * X ^ 17 + 4 * X ^ 13 + 4 * X ^ 9 + 4 * X ^ 5 + X := by
  rw [mulPoly_def, mParam_def, GaloisField.finrank 5 two_ne_zero, Nat.card_zmod]
  have hm : ∑ i ∈ Finset.Ico 1 2, 5 ^ i = 5 := by norm_num
  rw [hm, sum_Icc_five, map_ofNat, map_ofNat]
  norm_num
  ring

/-- The multiplicative-family polynomial $f_{4*}(X) \in \mathbb{F}_{25}[X]$ is $2$-complete but not
$3$-complete. -/
theorem example_mulPoly_f25_level2_not_3 :
    (mulPoly (ZMod 5) (GaloisField 5 2) 4).IsCompleteToLevel 2 ∧
      ¬ (mulPoly (ZMod 5) (GaloisField 5 2) 4).IsCompleteToLevel 3 := by
  have hrc : ringChar (GaloisField 5 2) = 5 := ringChar.eq (GaloisField 5 2) 5
  have hfin : Module.finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 two_ne_zero
  have h4 : ((4 : ℕ) : ZMod 5) = 4 := rfl
  refine ⟨?_, ?_⟩
  · simpa [h4] using mulPoly_isCompleteToLevel_of_natCast (K := ZMod 5) (L := GaloisField 5 2)
      (a' := 4) (by omega) (by omega)
  · simpa [h4] using mulPoly_not_isCompleteToLevel_of_natCast (K := ZMod 5) (L := GaloisField 5 2)
      (a' := 4) (by omega) (by omega)

/-- Explicit expansion of $f_{4+}(X) \in \mathbb{F}_{49}[X]$ over $\mathbb{F}_7$. -/
theorem example_addPoly_f49_eq :
    addPoly (ZMod 7) (GaloisField 7 2) 4 =
      4 * X ^ 42 + 4 * X ^ 36 + 4 * X ^ 30 + 4 * X ^ 24 +
        4 * X ^ 18 + 4 * X ^ 12 + 4 * X ^ 6 + X := by
  rw [addPoly_def, mParam_def, GaloisField.finrank 7 two_ne_zero, Nat.card_zmod]
  have hm : ∑ i ∈ Finset.Ico 1 2, 7 ^ i = 7 := by norm_num
  rw [hm, sum_Icc_seven, map_ofNat, map_ofNat]
  norm_num
  ring

/-- The additive-family polynomial $f_{4+}(X) \in \mathbb{F}_{49}[X]$ is $5$-complete. -/
theorem example_addPoly_f49_complete :
    (addPoly (ZMod 7) (GaloisField 7 2) 4).IsCompleteToLevel 5 := by
  have hrc : ringChar (GaloisField 7 2) = 7 := ringChar.eq (GaloisField 7 2) 7
  simpa [hrc] using addPoly_isCompleteToLevel (K := ZMod 7) (L := GaloisField 7 2) (by omega) 4

/-- Explicit expansion of $f_{6*}(X) \in \mathbb{F}_{49}[X]$ over $\mathbb{F}_7$. -/
theorem example_mulPoly_f49_eq :
    mulPoly (ZMod 7) (GaloisField 7 2) 6 =
      6 * X ^ 43 + 6 * X ^ 37 + 6 * X ^ 31 + 6 * X ^ 25 +
        6 * X ^ 19 + 6 * X ^ 13 + 6 * X ^ 7 + X := by
  rw [mulPoly_def, mParam_def, GaloisField.finrank 7 two_ne_zero, Nat.card_zmod]
  have hm : ∑ i ∈ Finset.Ico 1 2, 7 ^ i = 7 := by norm_num
  rw [hm, sum_Icc_seven, map_ofNat, map_ofNat]
  norm_num
  ring

/-- The multiplicative-family polynomial $f_{6*}(X) \in \mathbb{F}_{49}[X]$ is $4$-complete but not
$5$-complete. -/
theorem example_mulPoly_f49_level4_not_5 :
    (mulPoly (ZMod 7) (GaloisField 7 2) 6).IsCompleteToLevel 4 ∧
      ¬ (mulPoly (ZMod 7) (GaloisField 7 2) 6).IsCompleteToLevel 5 := by
  have hrc : ringChar (GaloisField 7 2) = 7 := ringChar.eq (GaloisField 7 2) 7
  have hfin : Module.finrank (ZMod 7) (GaloisField 7 2) = 2 := GaloisField.finrank 7 two_ne_zero
  have h6 : ((6 : ℕ) : ZMod 7) = 6 := rfl
  refine ⟨?_, ?_⟩
  · simpa [h6] using mulPoly_isCompleteToLevel_of_natCast (K := ZMod 7) (L := GaloisField 7 2)
      (a' := 6) (by omega) (by omega)
  · simpa [h6] using mulPoly_not_isCompleteToLevel_of_natCast (K := ZMod 7) (L := GaloisField 7 2)
      (a' := 6) (by omega) (by omega)

end MainTheoremsAndExamples

end Papers.arxiv_2310_12466
