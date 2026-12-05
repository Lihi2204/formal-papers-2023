module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dan Zhang and Staal A. Vinterbo, "A New Family of Perfect Polyphase Sequences with Low
   Cross-Correlation", arXiv:2308.04837 (v1), https://arxiv.org/abs/2308.04837v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_04837.GeneralizedFrank
public import PaperLib.Combinatorics.Design.FlorentineArray.Basic
public import PaperLib.Combinatorics.Design.FlorentineArray.Bounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Florentine Perfect Polyphase Sequence Families and Cross-Correlation Bounds

Main construction, cross-correlation upper bound, exact equality criterion, and even-period
family-size advantage for `arXiv:2308.04837v1` (Section 1 and Section 3):

1. **Construction (`\eqref{Frankseq}`)**:
   `Papers.arxiv_2308_04837.florentineFamily` and
   `Papers.arxiv_2308_04837.florentineFamilySet`, associating a family of $M$ generalized Frank
   sequences of period $N^2$ to an $M \times N$ array `C : Fin M → Fin N → ZMod N`, together with
   pairwise distinctness (`injective_florentineFamily`, `card_florentineFamilySet`), polyphase
   property (`isPolyphaseSequence_florentineFamily`), and ideal auto-correlation
   (`isPerfectSequence_florentineFamily`, `maxAutoCorr_florentineFamily`).
2. **Cross-correlation bound and sharpness (Theorem 1)**:
   - Exact shift-coincidence sum `periodicCrossCorr_florentineFamily` and norm identity
     `norm_periodicCrossCorr_florentineFamily_eq`.
   - Universal cross-correlation upper bound `norm_periodicCrossCorr_florentineFamily_le`
     ($|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| \le 2N$ for all $i \neq j$ and all
     $\tau \in \mathbb{Z}/N^2\mathbb{Z}$), `maxCrossCorr_florentineFamily_le` ($R_c \le 2N$), and
     the extremal-size existence theorem `exists_florentineFamily_maxRows` ($M = F(N)$, $R_a = 0$,
     $R_c \le 2N$).
   - Necessary and sufficient phase-alignment condition for equality $R_c = 2N$:
     `frankExponent`, `norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff`, and
     `maxCrossCorr_florentineFamily_eq_two_mul_iff`.
   - Even-period family-size comparison:
     `circularFlorentineMaxRows_lt_florentineMaxRows_of_even` ($F_c(N) = p - 1 = 1 < 2 \le F(N)$
     for all even $N \ge 2$, with $F(N) = N$ whenever $N + 1$ is prime).

## Main declarations

* `Papers.arxiv_2308_04837.florentineFamily`, `Papers.arxiv_2308_04837.florentineFamily_def`,
  `Papers.arxiv_2308_04837.florentineFamily_apply`,
  `Papers.arxiv_2308_04837.florentineFamilySet`,
  `Papers.arxiv_2308_04837.florentineFamilySet_def`,
  `Papers.arxiv_2308_04837.mem_florentineFamilySet`: sequence family of `\eqref{Frankseq}`.
* `Papers.arxiv_2308_04837.injective_florentineFamily`,
  `Papers.arxiv_2308_04837.injective_florentineFamily_of_two_le`,
  `Papers.arxiv_2308_04837.card_florentineFamilySet`,
  `Papers.arxiv_2308_04837.isPolyphaseSequence_florentineFamily`,
  `Papers.arxiv_2308_04837.isPerfectSequence_florentineFamily`,
  `Papers.arxiv_2308_04837.maxAutoCorr_florentineFamily`: family size, polyphase, and perfection.
* `Papers.arxiv_2308_04837.periodicCrossCorr_florentineFamily`,
  `Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_eq`,
  `Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_le`,
  `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_le`,
  `Papers.arxiv_2308_04837.maxCrossCorrOfFinset_florentineFamilySet_le`,
  `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows`: Theorem 1 upper bound and existence.
* `Papers.arxiv_2308_04837.frankExponent`,
  `Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff`,
  `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_eq_two_mul_iff`,
  `Papers.arxiv_2308_04837.circularFlorentineMaxRows_lt_florentineMaxRows_of_even`: exact equality
  criterion and even-period family-size advantage.

## Source correspondence

* Section 1 (`main-final.tex`, lines 135--141) and Section 3
  (lines 369--412, 433--435): all declarations in this module.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_04837

/-! ### Florentine Sequence Family Construction (`\eqref{Frankseq}`) -/

section FamilyDefinition

/-- The Florentine generalized Frank sequence family (`\eqref{Frankseq}`): given an $M \times N$
array `C : Fin M → Fin N → ZMod N`, an $N^2$-th root of unity `ω : ℂ`, and a phase offset
function `σ : ZMod N → ZMod (N ^ 2)`, the $i$-th sequence (`i : Fin M`) has period $N^2$ and
entries $s_i(t) = \omega^{N \cdot \beta_i(t_1) t_2 + \sigma(t_1)}$ where $\beta_i$ is row `i`
of `C` viewed on `ZMod N`. -/
def florentineFamily {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) (i : Fin M) : ZMod (N ^ 2) → ℂ :=
  generalizedFrankSeq N ω (FlorentineArray.rowZMod C i) σ

/-- Definitional unfolding lemma for `florentineFamily`. -/
theorem florentineFamily_def {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) (i : Fin M) :
    florentineFamily C ω σ i = generalizedFrankSeq N ω (FlorentineArray.rowZMod C i) σ := by
  rfl

/-- Pointwise evaluation formula for `florentineFamily`. -/
@[simp, grind =]
theorem florentineFamily_apply {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) (i : Fin M) (t : ZMod (N ^ 2)) :
    florentineFamily C ω σ i t =
      generalizedFrankSeq N ω (FlorentineArray.rowZMod C i) σ t := by
  rfl

/-- The finite sequence family $\mathcal{S}$ of `\eqref{Frankseq}` as a `Finset`. -/
noncomputable def florentineFamilySet {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) : Finset (ZMod (N ^ 2) → ℂ) :=
  Finset.univ.image (florentineFamily C ω σ)

/-- Definitional unfolding lemma for `florentineFamilySet`. -/
theorem florentineFamilySet_def {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) :
    florentineFamilySet C ω σ = Finset.univ.image (florentineFamily C ω σ) := by
  rfl

/-- Membership characterization for `florentineFamilySet`. -/
@[simp]
theorem mem_florentineFamilySet {M N : ℕ} [NeZero N] (C : Fin M → Fin N → ZMod N) (ω : ℂ)
    (σ : ZMod N → ZMod (N ^ 2)) (u : ZMod (N ^ 2) → ℂ) :
    u ∈ florentineFamilySet C ω σ ↔ ∃ i : Fin M, florentineFamily C ω σ i = u := by
  rw [florentineFamilySet_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

private lemma primRoot_pow_inj {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {a b : ℕ}
    (ha : a < N) (hb : b < N) (hab : ζ ^ a = ζ ^ b) : a = b := by
  have hne : ζ ≠ 0 := by
    intro h0
    have hN : 0 < N := by omega
    have h1 : ζ ^ N = 1 := hζ.pow_eq_one
    rw [h0, zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  rcases le_total a b with hle | hle
  · have hpow : ζ ^ (b - a) = 1 := by
      have hadd : b = a + (b - a) := (Nat.add_sub_of_le hle).symm
      rw [hadd, pow_add] at hab
      exact mul_left_cancel₀ (pow_ne_zero a hne) (hab.symm.trans (mul_one _).symm)
    have hdvd : N ∣ b - a := hζ.dvd_of_pow_eq_one (b - a) hpow
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hpow : ζ ^ (a - b) = 1 := by
      have hadd : a = b + (a - b) := (Nat.add_sub_of_le hle).symm
      rw [hadd, pow_add] at hab
      exact mul_left_cancel₀ (pow_ne_zero b hne) (hab.trans (mul_one _).symm)
    have hdvd : N ∣ a - b := hζ.dvd_of_pow_eq_one (a - b) hpow
    have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- Distinct rows of `C : Fin M → Fin N → ZMod N` produce pairwise distinct generalized Frank
sequences whenever `ω` is a primitive `N^2`-th root of unity. -/
theorem injective_florentineFamily {M N : ℕ} [NeZero N] {C : Fin M → Fin N → ZMod N} {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (hCinj : Function.Injective C) (σ : ZMod N → ZMod (N ^ 2)) :
    Function.Injective (florentineFamily C ω σ) := by
  intro i j hij
  apply hCinj
  ext c
  by_cases hN1 : N = 1
  · subst hN1
    apply ZMod.val_injective 1
    have h1 : (C i c).val < 1 := ZMod.val_lt _
    have h2 : (C j c).val < 1 := ZMod.val_lt _
    omega
  · have hN2 : 2 ≤ N := by
      have hpos : 0 < N := NeZero.pos N
      omega
    have hζ : IsPrimitiveRoot (ω ^ N) N := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · rw [← pow_mul, ← sq, hω.pow_eq_one]
      · have hdvd : N ^ 2 ∣ N * l := hω.dvd_of_pow_eq_one (N * l) (by rw [pow_mul]; exact hl)
        rw [sq] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (NeZero.pos N)).mp hdvd
    have hω_ne : ω ≠ 0 := by
      intro h0
      have h1 : ω ^ (N ^ 2) = 1 := hω.pow_eq_one
      rw [h0, zero_pow (pow_pos (NeZero.pos N) 2).ne'] at h1
      exact zero_ne_one h1
    let t₁ : ZMod N := (c.val : ZMod N)
    have hpt := congrFun hij (combineDigits N t₁ 1)
    simp only [florentineFamily_apply, generalizedFrankSeq_apply, lowDigit_combineDigits,
      highDigit_combineDigits] at hpt
    have h1val : (1 : ZMod N).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_cast_of_lt (by omega : 1 < N)
    rw [h1val, mul_one, pow_add, pow_add] at hpt
    have hmul : (ω ^ N) ^ (FlorentineArray.rowZMod C i t₁).val =
        (ω ^ N) ^ (FlorentineArray.rowZMod C j t₁).val := by
      rw [← pow_mul, ← pow_mul]
      exact mul_right_cancel₀ (pow_ne_zero (σ t₁).val hω_ne) hpt
    have hval_eq : (FlorentineArray.rowZMod C i t₁).val =
        (FlorentineArray.rowZMod C j t₁).val :=
      primRoot_pow_inj hζ (ZMod.val_lt _) (ZMod.val_lt _) hmul
    have hrow_eq : FlorentineArray.rowZMod C i t₁ = FlorentineArray.rowZMod C j t₁ :=
      ZMod.val_injective N hval_eq
    rw [FlorentineArray.rowZMod_apply, FlorentineArray.rowZMod_apply] at hrow_eq
    have hc_eq : (⟨t₁.val, ZMod.val_lt t₁⟩ : Fin N) = c := by
      ext
      exact ZMod.val_cast_of_lt c.isLt
    rwa [hc_eq] at hrow_eq

/-- For `2 ≤ N`, row injectivity is automatic from `IsFlorentineArray C`. -/
theorem injective_florentineFamily_of_two_le {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) :
    Function.Injective (florentineFamily C ω σ) :=
  injective_florentineFamily hω (hC.injective_rows hN) σ

/-- The sequence family `florentineFamilySet C ω σ` has exact cardinality `M`. -/
theorem card_florentineFamilySet {M N : ℕ} [NeZero N] {C : Fin M → Fin N → ZMod N} {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (hCinj : Function.Injective C) (σ : ZMod N → ZMod (N ^ 2)) :
    (florentineFamilySet C ω σ).card = M := by
  rw [florentineFamilySet_def,
    Finset.card_image_of_injective Finset.univ (injective_florentineFamily hω hCinj σ),
    Finset.card_univ, Fintype.card_fin]

/-- Every sequence in `florentineFamily C ω σ` is a polyphase sequence. -/
theorem isPolyphaseSequence_florentineFamily {M N : ℕ} [NeZero N]
    (C : Fin M → Fin N → ZMod N) {ω : ℂ} (hω : IsPrimitiveRoot ω (N ^ 2))
    (σ : ZMod N → ZMod (N ^ 2)) (i : Fin M) :
    IsPolyphaseSequence (florentineFamily C ω σ i) := by
  rw [florentineFamily_def]
  exact isPolyphaseSequence_generalizedFrankSeq hω.pow_eq_one (FlorentineArray.rowZMod C i) σ

/-- Every sequence in `florentineFamily C ω σ` is a perfect sequence of period `N ^ 2`
whenever `C` is a Florentine array. -/
theorem isPerfectSequence_florentineFamily {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) (i : Fin M) :
    IsPerfectSequence (florentineFamily C ω σ i) := by
  have heq : FlorentineArray.rowZMod C i = ⇑(FlorentineArray.rowPerm hC i) :=
    funext fun t ↦ (FlorentineArray.rowPerm_apply hC i t).symm
  rw [florentineFamily_def, heq]
  exact isPerfectSequence_generalizedFrankSeq hω (FlorentineArray.rowPerm hC i).bijective σ

/-- The maximum out-of-phase periodic auto-correlation magnitude $R_a$ of
`florentineFamily C ω σ` is zero. -/
theorem maxAutoCorr_florentineFamily {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) :
    maxAutoCorr (florentineFamily C ω σ) = 0 :=
  maxAutoCorr_eq_zero_of_forall_isPerfect (isPerfectSequence_florentineFamily hC hω σ)

end FamilyDefinition

/-! ### Cross-Correlation Formula, Theorem 1 Bound, and Sharpness Criterion -/

section CrossCorrelationAndBounds

/-- Exact periodic cross-correlation between rows `i` and `j` of `florentineFamily C ω σ`,
expressed as a sum over the Florentine shift coincidence set $\mathcal{N}^{\tau_1}_{(j, i)}$. -/
theorem periodicCrossCorr_florentineFamily {M N : ℕ} [NeZero N]
    (C : Fin M → Fin N → ZMod N) {ω : ℂ} (hω : IsPrimitiveRoot ω (N ^ 2))
    (σ : ZMod N → ZMod (N ^ 2)) (i j : Fin M) (τ : ZMod (N ^ 2)) :
    periodicCrossCorr (florentineFamily C ω σ i) (florentineFamily C ω σ j) τ =
      (N : ℂ) * ∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
        frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
          (lowDigit N τ) (highDigit N τ) t₁ := by
  rw [florentineFamily_def, florentineFamily_def, periodicCrossCorr_generalizedFrankSeq hω]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [Finset.mem_filter, FlorentineArray.mem_numEqShiftFinset]
  simp only [Finset.mem_univ, true_and, eq_comm]

/-- Magnitude formula for the periodic cross-correlation between rows `i` and `j` of
`florentineFamily C ω σ`. -/
theorem norm_periodicCrossCorr_florentineFamily_eq {M N : ℕ} [NeZero N]
    (C : Fin M → Fin N → ZMod N) {ω : ℂ} (hω : IsPrimitiveRoot ω (N ^ 2))
    (σ : ZMod N → ZMod (N ^ 2)) (i j : Fin M) (τ : ZMod (N ^ 2)) :
    ‖periodicCrossCorr (florentineFamily C ω σ i) (florentineFamily C ω σ j) τ‖ =
      (N : ℝ) * ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
        frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
          (lowDigit N τ) (highDigit N τ) t₁‖ := by
  rw [periodicCrossCorr_florentineFamily C hω σ i j τ, norm_mul, Complex.norm_natCast]

/-- **Theorem 1, pointwise cross-correlation bound**: for any Florentine
array `C`, distinct indices `i ≠ j`, and **every** cyclic shift `τ : ZMod (N ^ 2)`,
$$|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| \le 2N.$$ -/
theorem norm_periodicCrossCorr_florentineFamily_le {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) {i j : Fin M}
    (hij : i ≠ j) (τ : ZMod (N ^ 2)) :
    ‖periodicCrossCorr (florentineFamily C ω σ i) (florentineFamily C ω σ j) τ‖ ≤ 2 * (N : ℝ) := by
  rw [norm_periodicCrossCorr_florentineFamily_eq C hω σ i j τ]
  have hunit : ∀ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
      ‖frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
        (lowDigit N τ) (highDigit N τ) t₁‖ = 1 :=
    fun t₁ _ ↦ norm_frankCrossTerm_apply hω.pow_eq_one _ σ _ _ t₁
  have hsum_le : ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
      frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
        (lowDigit N τ) (highDigit N τ) t₁‖ ≤ 2 := by
    calc ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
          frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
            (lowDigit N τ) (highDigit N τ) t₁‖
        ≤ ∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
            ‖frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
              (lowDigit N τ) (highDigit N τ) t₁‖ := norm_sum_le _ _
      _ = ∑ _t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ), (1 : ℝ) :=
            Finset.sum_congr rfl hunit
      _ = ((FlorentineArray.numEqShiftFinset C j i (lowDigit N τ)).card : ℝ) := by simp
      _ ≤ 2 := by
            exact_mod_cast FlorentineArray.card_numEqShiftFinset_le_two hC hij.symm (lowDigit N τ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
        frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
          (lowDigit N τ) (highDigit N τ) t₁‖
      ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hsum_le hN0
    _ = 2 * (N : ℝ) := by ring

/-- **Theorem 1, maximum cross-correlation upper bound**:
$R_c(\mathbf{s}) \le 2N$. -/
theorem maxCrossCorr_florentineFamily_le {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) :
    maxCrossCorr (florentineFamily C ω σ) ≤ 2 * (N : ℝ) :=
  maxCrossCorr_le (by positivity) fun _ _ hij τ ↦
    norm_periodicCrossCorr_florentineFamily_le hC hω σ hij τ

/-- **Theorem 1** stated for the `Finset` image `florentineFamilySet`:
$R_c(\mathcal{S}) \le 2N$. -/
theorem maxCrossCorrOfFinset_florentineFamilySet_le {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C)
    (hCinj : Function.Injective C) {ω : ℂ} (hω : IsPrimitiveRoot ω (N ^ 2))
    (σ : ZMod N → ZMod (N ^ 2)) :
    maxCrossCorrOfFinset (florentineFamilySet C ω σ) ≤ 2 * (N : ℝ) := by
  rw [florentineFamilySet_def, maxCrossCorrOfFinset_image (injective_florentineFamily hω hCinj σ)]
  exact maxCrossCorr_florentineFamily_le hC hω σ

/-- **Theorem 1, extremal-size existence statement**: for every positive
integer $N \ge 1$ and arbitrary phase offset function $\sigma : \mathbb{Z}/N\mathbb{Z} \to
\mathbb{Z}/N^2\mathbb{Z}$, there exists an injective family of $F(N)$ perfect polyphase sequences
of period $N^2$ with $R_a = 0$ and $R_c \le 2N$. -/
theorem exists_florentineFamily_maxRows (N : ℕ) [NeZero N] (σ : ZMod N → ZMod (N ^ 2)) :
    ∃ S : Fin (FlorentineArray.florentineMaxRows N) → ZMod (N ^ 2) → ℂ,
      Function.Injective S ∧
      (∀ i, IsPolyphaseSequence (S i)) ∧
      (∀ i, IsPerfectSequence (S i)) ∧
      maxAutoCorr S = 0 ∧
      maxCrossCorr S ≤ 2 * (N : ℝ) := by
  obtain ⟨C, hC, hCinj⟩ := FlorentineArray.exists_isFlorentineArray_zmod N
  have hN2pos : N ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne N)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((N ^ 2 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (N ^ 2) := Complex.isPrimitiveRoot_exp (N ^ 2) hN2pos
  refine ⟨florentineFamily C ω σ, injective_florentineFamily hω hCinj σ,
    isPolyphaseSequence_florentineFamily C hω σ,
    isPerfectSequence_florentineFamily hC hω σ,
    maxAutoCorr_florentineFamily hC hω σ,
    maxCrossCorr_florentineFamily_le hC hω σ⟩

private lemma norm_add_eq_two_iff_of_norm_eq_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z + w‖ = 2 ↔ z = w := by
  constructor
  · intro hzw
    have hpara := parallelogram_law_with_norm ℝ z w
    rw [hzw, hz, hw] at hpara
    have hsub_sq : ‖z - w‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  · rintro rfl
    calc ‖z + z‖ = ‖(2 : ℂ) * z‖ := by ring_nf
      _ = ‖(2 : ℂ)‖ * ‖z‖ := norm_mul 2 z
      _ = 2 * 1 := by simp [hz]
      _ = 2 := by ring

private lemma norm_sum_eq_two_iff_of_card_le_two {ι : Type*}
    (s : Finset ι) (hs : s.card ≤ 2) {f : ι → ℂ} (hf : ∀ x ∈ s, ‖f x‖ = 1) :
    ‖∑ x ∈ s, f x‖ = 2 ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b := by
  classical
  rcases Nat.lt_or_eq_of_le hs with hlt | hcard
  · have hle1 : s.card ≤ 1 := by omega
    have hnorm_le : ‖∑ x ∈ s, f x‖ ≤ 1 := by
      calc ‖∑ x ∈ s, f x‖
          ≤ ∑ x ∈ s, ‖f x‖ := norm_sum_le s f
        _ = ∑ _x ∈ s, (1 : ℝ) := Finset.sum_congr rfl hf
        _ = (s.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hle1
    constructor
    · intro h2
      linarith
    · rintro ⟨a, ha, b, hb, hab, _⟩
      have h2le : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
      omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : ‖f a‖ = 1 := hf a (Finset.mem_insert_self a {b})
    have hb : ‖f b‖ = 1 := hf b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [Finset.sum_pair hab, norm_add_eq_two_iff_of_norm_eq_one ha hb]
    constructor
    · intro hfab
      exact ⟨a, Finset.mem_insert_self a {b},
        b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, hfab⟩
    · rintro ⟨x, hx, y, hy, hxy, hfxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hfxy
      · exact hfxy.symm
      · exact absurd rfl hxy

/-- Modular exponent in `ZMod (N ^ 2)` of the cross-correlation term
`frankCrossTerm N ω π σ τ₁ τ₂ t₁`. -/
def frankExponent (N : ℕ) (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2))
    (τ₁ τ₂ t₁ : ZMod N) : ZMod (N ^ 2) :=
  (N : ZMod (N ^ 2)) * ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)) *
    ((π (t₁ + τ₁)).val : ZMod (N ^ 2)) + σ (t₁ + τ₁) - σ t₁

/-- Definitional unfolding lemma for `frankExponent`. -/
theorem frankExponent_def (N : ℕ) (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2))
    (τ₁ τ₂ t₁ : ZMod N) :
    frankExponent N π σ τ₁ τ₂ t₁ =
      (N : ZMod (N ^ 2)) * ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)) *
        ((π (t₁ + τ₁)).val : ZMod (N ^ 2)) + σ (t₁ + τ₁) - σ t₁ := by
  rfl

private lemma zpow_eq_zpow_iff_intCast_eq {ω : ℂ} {M : ℕ} (hM : 0 < M)
    (hω : IsPrimitiveRoot ω M) (a b : ℤ) :
    ω ^ a = ω ^ b ↔ (a : ZMod M) = (b : ZMod M) := by
  have hne : ω ≠ 0 := by
    intro h0
    have h1 : ω ^ M = 1 := hω.pow_eq_one
    rw [h0, zero_pow hM.ne'] at h1
    exact zero_ne_one h1
  have hsub : ω ^ a = ω ^ b ↔ ω ^ (a - b) = 1 := by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg, mul_inv_eq_one₀ (zpow_ne_zero b hne)]
  rw [hsub]
  have hdvd : ω ^ (a - b) = 1 ↔ (M : ℤ) ∣ a - b := by
    set d : ℤ := a - b
    have hMpos : (0 : ℤ) < M := by positivity
    have hdecomp : d = (M : ℤ) * (d / M) + d % M := (Int.mul_ediv_add_emod d M).symm
    have hmod_nonneg : 0 ≤ d % M := Int.emod_nonneg d (by omega)
    have hmod_lt : d % M < M := Int.emod_lt_of_pos d hMpos
    set r : ℕ := (d % M).toNat
    have hr_eq : (r : ℤ) = d % M := Int.toNat_of_nonneg hmod_nonneg
    have hr_lt : r < M := by omega
    have hωM : ω ^ (M : ℤ) = 1 := by
      rw [zpow_natCast]
      exact hω.pow_eq_one
    have hpow_r : ω ^ d = ω ^ r := by
      conv_lhs => rw [hdecomp, ← hr_eq]
      rw [zpow_add₀ hne, zpow_mul, hωM, one_zpow, one_mul, zpow_natCast]
    rw [hpow_r, hω.pow_eq_one_iff_dvd r]
    constructor
    · intro hr_dvd
      have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hr_dvd hr_lt
      have hmod0 : d % M = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hmod0
    · intro hd_dvd
      have hmod0 : d % M = 0 := Int.emod_eq_zero_of_dvd hd_dvd
      have hr0 : r = 0 := by omega
      rw [hr0]
      exact dvd_zero M
  rw [hdvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

private lemma frankCrossTerm_eq_iff {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2))
    (τ₁ τ₂ a b : ZMod N) :
    frankCrossTerm N ω π σ τ₁ τ₂ a = frankCrossTerm N ω π σ τ₁ τ₂ b ↔
      frankExponent N π σ τ₁ τ₂ a = frankExponent N π σ τ₁ τ₂ b := by
  have hpos : 0 < N ^ 2 := pow_pos (NeZero.pos N) 2
  rw [frankCrossTerm_apply, frankCrossTerm_apply, zpow_eq_zpow_iff_intCast_eq hpos hω]
  have hcast : ∀ t₁ : ZMod N,
      ((((N : ℤ) * ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) * ((π (t₁ + τ₁)).val : ℤ) +
        ((σ (t₁ + τ₁)).val : ℤ) - ((σ t₁).val : ℤ) : ℤ) : ZMod (N ^ 2))) =
      frankExponent N π σ τ₁ τ₂ t₁ := by
    intro t₁
    rw [frankExponent_def]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast a, hcast b]

/-- **Sharpness characterization for Theorem 1**: for any Florentine array
`C`, distinct rows `i ≠ j`, and shift `τ : ZMod (N ^ 2)`, the bound
$|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| \le 2N$ is attained with equality if and only if
$\mathcal{N}^{\tau_1}_{(j, i)}$ has two distinct solutions $a \neq b$ whose modular phases
`frankExponent` agree in `ZMod (N ^ 2)`. -/
theorem norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) {i j : Fin M}
    (hij : i ≠ j) (τ : ZMod (N ^ 2)) :
    ‖periodicCrossCorr (florentineFamily C ω σ i) (florentineFamily C ω σ j) τ‖ = 2 * (N : ℝ) ↔
      ∃ a ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
        ∃ b ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
          a ≠ b ∧
          frankExponent N (FlorentineArray.rowZMod C i) σ (lowDigit N τ) (highDigit N τ) a =
            frankExponent N (FlorentineArray.rowZMod C i) σ (lowDigit N τ) (highDigit N τ) b := by
  rw [norm_periodicCrossCorr_florentineFamily_eq C hω σ i j τ]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hmul_eq :
      ((N : ℝ) * ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
          frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
            (lowDigit N τ) (highDigit N τ) t₁‖ = 2 * (N : ℝ)) ↔
        ‖∑ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
          frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
            (lowDigit N τ) (highDigit N τ) t₁‖ = 2 := by
    rw [mul_comm, mul_left_inj' hNpos.ne']
  rw [hmul_eq]
  have hcard : (FlorentineArray.numEqShiftFinset C j i (lowDigit N τ)).card ≤ 2 :=
    FlorentineArray.card_numEqShiftFinset_le_two hC hij.symm (lowDigit N τ)
  have hunit : ∀ t₁ ∈ FlorentineArray.numEqShiftFinset C j i (lowDigit N τ),
      ‖frankCrossTerm N ω (FlorentineArray.rowZMod C i) σ
        (lowDigit N τ) (highDigit N τ) t₁‖ = 1 :=
    fun t₁ _ ↦ norm_frankCrossTerm_apply hω.pow_eq_one _ σ _ _ t₁
  rw [norm_sum_eq_two_iff_of_card_le_two _ hcard hunit]
  simp_rw [frankCrossTerm_eq_iff hω]

private lemma finset_sSup_mem {s : Finset ℝ} (hs : s.Nonempty) : sSup (s : Set ℝ) ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
      rcases Finset.eq_empty_or_nonempty t with rfl | ht
      · simp
      · rw [Finset.coe_insert, csSup_insert (Finset.bddAbove t) ht]
        rcases le_total a (sSup (t : Set ℝ)) with hle | hle
        · rw [max_eq_right hle]
          exact Finset.mem_insert_of_mem (ih ht)
        · rw [max_eq_left hle]
          exact Finset.mem_insert_self a t

/-- Global maximum cross-correlation equality criterion $R_c(\mathbf{s}) = 2N$. -/
theorem maxCrossCorr_florentineFamily_eq_two_mul_iff {M N : ℕ} [NeZero N]
    {C : Fin M → Fin N → ZMod N} (hC : FlorentineArray.IsFlorentineArray C) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (σ : ZMod N → ZMod (N ^ 2)) :
    maxCrossCorr (florentineFamily C ω σ) = 2 * (N : ℝ) ↔
      ∃ i j : Fin M, i ≠ j ∧ ∃ τ : ZMod (N ^ 2),
        ‖periodicCrossCorr (florentineFamily C ω σ i) (florentineFamily C ω σ j) τ‖ =
          2 * (N : ℝ) := by
  constructor
  · intro hmax
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hemp : (crossCorrMagSet (florentineFamily C ω σ)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : maxCrossCorr (florentineFamily C ω σ) = 0 := by
        rw [maxCrossCorr_def, hemp, Real.sSup_empty]
      linarith
    let pairs : Finset ((Fin M × Fin M) × ZMod (N ^ 2)) :=
      (Finset.univ.filter fun p : (Fin M × Fin M) × ZMod (N ^ 2) ↦ p.1.1 ≠ p.1.2)
    let mags : Finset ℝ :=
      pairs.image fun p ↦
        ‖periodicCrossCorr (florentineFamily C ω σ p.1.1) (florentineFamily C ω σ p.1.2) p.2‖
    have hmags_coe : (mags : Set ℝ) = crossCorrMagSet (florentineFamily C ω σ) := by
      ext r
      rw [Finset.mem_coe, Finset.mem_image, mem_crossCorrMagSet]
      constructor
      · rintro ⟨⟨⟨i, j⟩, τ⟩, hp, rfl⟩
        exact ⟨i, j, (Finset.mem_filter.mp hp).2, τ, rfl⟩
      · rintro ⟨i, j, hij, τ, rfl⟩
        exact ⟨((i, j), τ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hmags_ne : mags.Nonempty := by
      rw [← Finset.coe_nonempty, hmags_coe]
      exact hemp
    have hmem_mags : maxCrossCorr (florentineFamily C ω σ) ∈ mags := by
      rw [maxCrossCorr_def, ← hmags_coe]
      exact finset_sSup_mem hmags_ne
    rw [hmax, ← Finset.mem_coe, hmags_coe, mem_crossCorrMagSet] at hmem_mags
    exact hmem_mags
  · exact fun hatt ↦ maxCrossCorr_eq_of_le_of_exists
      (fun _ _ hij τ ↦ norm_periodicCrossCorr_florentineFamily_le hC hω σ hij τ) hatt

/-- **Even-period family-size advantage (Section 1 & Table 1 `\label{Listofwork}`)**: for every even
positive integer $N \ge 2$, circular Florentine constructions and smallest-prime-divisor
constructions have family size $F_c(N) = p - 1 = 1$, whereas non-circular Florentine constructions
satisfy $2 \le F(N)$ (and $F(N) = N$ whenever $N + 1$ is prime). -/
theorem circularFlorentineMaxRows_lt_florentineMaxRows_of_even {N : ℕ} (hN : 2 ≤ N)
    (heven : Even N) :
    FlorentineArray.circularFlorentineMaxRows N = 1 ∧
      N.minFac - 1 = 1 ∧
      2 ≤ FlorentineArray.florentineMaxRows N := by
  have hFc : FlorentineArray.circularFlorentineMaxRows N = 1 :=
    FlorentineArray.circularFlorentineMaxRows_eq_one_of_even hN heven
  have hmin2 : N.minFac = 2 :=
    Nat.le_antisymm (Nat.minFac_le_of_dvd (by decide) (even_iff_two_dvd.mp heven))
      (Nat.minFac_prime (by omega)).two_le
  have hsucc : 2 ≤ N + 1 := by omega
  set q : ℕ := (N + 1).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    have hdvd2 : 2 ∣ N + 1 := by
      rw [← hq2]
      exact Nat.minFac_dvd (N + 1)
    rcases even_iff_two_dvd.mp heven with ⟨k, rfl⟩
    omega
  have hq_ge3 : 3 ≤ q := by
    have hq_ge2 : 2 ≤ q := hq_prime.two_le
    omega
  have hq_le : q - 1 ≤ FlorentineArray.circularFlorentineMaxRows (N + 1) :=
    FlorentineArray.minFac_sub_one_le_circularFlorentineMaxRows hsucc
  have hFc_le_F : FlorentineArray.circularFlorentineMaxRows (N + 1) ≤
      FlorentineArray.florentineMaxRows N :=
    FlorentineArray.circularFlorentineMaxRows_succ_le_florentineMaxRows N
  refine ⟨hFc, by omega, by omega⟩

end CrossCorrelationAndBounds

end Papers.arxiv_2308_04837
