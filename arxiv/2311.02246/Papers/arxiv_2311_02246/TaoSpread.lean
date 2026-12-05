module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Intersection theorems
   for uniform subfamilies of hereditary families", arXiv:2311.02246,
   https://arxiv.org/abs/2311.02246. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.ParkPham

/-!
# Spread Families, $(r, q)$-Spreadness, and Tao's Spread Lemma

This module formalizes under standard Lean axioms the spreadness definitions and the
quantitative $p$-biased spread threshold lemma from Section 2 of Andrey Kupavskii,
*Intersection theorems for uniform subfamilies of hereditary families* (`arXiv:2311.02246v1`):

1. **Unconditional $r$-spread and $(r, q)$-spread set families**: `IsSpread` and `IsRQSpread`,
   defined without requiring the set family to be nonempty so that `(r, q)`-spreadness applies
   uniformly to all links `𝒜.linkAt S` with `#S ≤ q` (including empty links), together with
   bridges to `Finset.IsRSpread` and `Finset.IsWeaklySpread`, parameter monotonicity, half-density
   subfamily stability, and concrete separation witnesses on `Fin 3`.
2. **Tao's quantitative spread lemma**: `tao_spread_lemma` (for real round parameters `1 ≤ m`, as
   applied at `m = log₂(2k)`) and `tao_spread_lemma_nat` (for integer round counts `1 ≤ m`),
   proved via size-bucketed minimal residual fragment induction on $r$-spread probability
   distributions under the $p$-biased product measure `BooleanFunction.pBiasedMeasure`.
3. **Random two-coloring disjointness for spread families**:
   `half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven` and
   `exists_disjoint_of_isSpread_gt_two_pow_eleven`, deriving the cross-disjointness step used in
   the spread-approximation and stability arguments at $m = \log_2(2k)$ and
   $\delta = (2 \log_2(2k))^{-1}$.

## Main declarations

- `Papers.arxiv_2311_02246.IsSpread`, `Papers.arxiv_2311_02246.isSpread_iff_card_linkAt`,
  `Papers.arxiv_2311_02246.IsSpread.to_isRSpread`,
  `Papers.arxiv_2311_02246.IsSpread.of_isRSpread`,
  `Papers.arxiv_2311_02246.IsSpread.half_subfamily`
- `Papers.arxiv_2311_02246.IsRQSpread`, `Papers.arxiv_2311_02246.IsRQSpread.isSpread`,
  `Papers.arxiv_2311_02246.IsRQSpread.isWeaklySpread`,
  `Papers.arxiv_2311_02246.exists_isRQSpread_and_not_isRQSpread_fin_three`
- `Papers.arxiv_2311_02246.tao_spread_lemma`,
  `Papers.arxiv_2311_02246.tao_spread_lemma_nat`
- `Papers.arxiv_2311_02246.half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven`,
  `Papers.arxiv_2311_02246.exists_disjoint_of_isSpread_gt_two_pow_eleven`
- `Papers.arxiv_2311_02246.exists_counterexample_tao_spread_r_mul_delta_le_one`

## Source correspondence

From `main.tex`:

- Section 2, lines 94–96: `IsSpread` (`|\mathcal{A}(X)| ≤ r^{-|X|} |\mathcal{A}|`) and
  `IsRQSpread` (`\mathcal{A}(S)` is `r`-spread for every `|S| ≤ q`), with link-cardinality
  equivalence `isSpread_iff_card_linkAt` and specialization `S = ∅` in `IsRQSpread.isSpread`.
- Section 2, Theorem 2 (`\label{thmtao}`, lines 100–102): `tao_spread_lemma` and
  `tao_spread_lemma_nat`.
- Section 2, lines 141–145, and Section 3, line 243:
  `half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven` and
  `exists_disjoint_of_isSpread_gt_two_pow_eleven`.

## Formalization Notes

In `arXiv:2311.02246v1`, Theorem 2 (`\label{thmtao}`, Section 2, lines 100–102) leaves implicit
the standing assumptions that $\mathcal{F}$ is nonempty, the round parameter satisfies $m \ge 1$
with $0 < \delta$ and $m\delta \le 1$, and $r\delta > 1$ (so that $\log_2(r\delta) > 0$). When
$r\delta \le 1$, $\log_2(r\delta) \le 0$; for instance, on a $2$-element ground set with $r = 2$,
$k = 1$, $m = 1$, $\delta = 1/4$ ($r\delta = 1/2$), and $\mathcal{F} = \{\{0\}, \{1\}\}$, the
right-hand side $1 - (5 / \log_2(r\delta))^m k$ equals $6 > 1$, exceeding any probability
(`exists_counterexample_tao_spread_r_mul_delta_le_one`). Both applications of Theorem 2 in the
paper (lines 141–142 and line 243) have $m = \log_2(2k) \ge 1$, $m\delta = 1/2$, and
$r\delta > 2^{10} > 1$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2311_02246

open scoped Finset

/-! ### 1. Unconditional `r`-Spread and `(r, q)`-Spread Set Families -/

section SpreadDefs

variable {α : Type*} [DecidableEq α]

/-- A finite set family `𝒜` is *`r`-spread* (`r > 0`) if `|𝒜[X]| ≤ r⁻¹ ^ |X| * |𝒜|` for every
finite set `X`, allowing `𝒜` to be empty. -/
def IsSpread (r : ℝ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < r ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ r⁻¹ ^ #X * (#𝒜 : ℝ)

/-- Definitional unfolding of `IsSpread`. -/
theorem isSpread_def (r : ℝ) (𝒜 : Finset (Finset α)) :
    IsSpread r 𝒜 = (0 < r ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ r⁻¹ ^ #X * (#𝒜 : ℝ)) := rfl

/-- Characterization of `IsSpread` by positivity of `r` and star-cardinality bounds. -/
@[simp, grind =]
theorem isSpread_iff {r : ℝ} {𝒜 : Finset (Finset α)} :
    IsSpread r 𝒜 ↔ 0 < r ∧ ∀ X : Finset α, (#(𝒜.starAt X) : ℝ) ≤ r⁻¹ ^ #X * (#𝒜 : ℝ) := Iff.rfl

/-- The empty set family is vacuously `r`-spread for every `r > 0`. -/
theorem isSpread_empty {r : ℝ} (hr : 0 < r) : IsSpread r (∅ : Finset (Finset α)) :=
  ⟨hr, fun X ↦ by simp [Finset.starAt_def]⟩

/-- Any nonempty `r`-spread family satisfies `Finset.IsRSpread r`. -/
theorem IsSpread.to_isRSpread {r : ℝ} {𝒜 : Finset (Finset α)}
    (h : IsSpread r 𝒜) (hne : 𝒜.Nonempty) : 𝒜.IsRSpread r := by
  rw [Finset.isRSpread_iff]
  exact ⟨h.1, hne, h.2⟩

/-- Every `Finset.IsRSpread r` family satisfies `IsSpread r`. -/
theorem IsSpread.of_isRSpread {r : ℝ} {𝒜 : Finset (Finset α)} (h : 𝒜.IsRSpread r) :
    IsSpread r 𝒜 := by
  rw [Finset.isRSpread_iff] at h
  exact ⟨h.1, h.2.2⟩

/-- `IsSpread r 𝒜` is downward-monotone in `r > 0`. -/
theorem IsSpread.of_le {r r' : ℝ} {𝒜 : Finset (Finset α)}
    (h : IsSpread r 𝒜) (hr' : 0 < r') (hle : r' ≤ r) : IsSpread r' 𝒜 :=
  ⟨hr', fun X ↦ (h.2 X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr h.1.le) (inv_anti₀ hr' hle) #X) (Nat.cast_nonneg _))⟩

/-- Any subfamily `ℬ ⊆ 𝒜` of an `r`-spread family with `|𝒜| ≤ 2 |ℬ|` is `(r / 2)`-spread. -/
theorem IsSpread.half_subfamily {r : ℝ} {𝒜 ℬ : Finset (Finset α)}
    (h : IsSpread r 𝒜) (hsub : ℬ ⊆ 𝒜) (hcard : (#𝒜 : ℝ) ≤ 2 * (#ℬ : ℝ)) :
    IsSpread (r / 2) ℬ := by
  by_cases hne : ℬ.Nonempty
  · have h𝒜ne : 𝒜.Nonempty := hne.mono hsub
    exact IsSpread.of_isRSpread ((h.to_isRSpread h𝒜ne).half_subfamily hsub hne hcard)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact isSpread_empty (half_pos h.1)

/-- Link-cardinality characterization of `IsSpread`: `|𝒜(X)| ≤ r⁻¹ ^ |X| * |𝒜|` for all `X`. -/
theorem isSpread_iff_card_linkAt {r : ℝ} {𝒜 : Finset (Finset α)} :
    IsSpread r 𝒜 ↔ 0 < r ∧ ∀ X : Finset α, (#(𝒜.linkAt X) : ℝ) ≤ r⁻¹ ^ #X * (#𝒜 : ℝ) := by
  simp_rw [isSpread_iff, Finset.card_linkAt]

private lemma linkAt_empty (𝒜 : Finset (Finset α)) : 𝒜.linkAt ∅ = 𝒜 := by
  ext A
  simp [Finset.mem_linkAt]

/-- A finite set family `𝒜` is *`(r, q)`-spread* (`r > 0`) if `𝒜.linkAt S` is `r`-spread for every
finite set `S` of cardinality at most `q`. -/
def IsRQSpread (r : ℝ) (q : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  0 < r ∧ ∀ S : Finset α, #S ≤ q → IsSpread r (𝒜.linkAt S)

/-- Definitional unfolding of `IsRQSpread`. -/
theorem isRQSpread_def (r : ℝ) (q : ℕ) (𝒜 : Finset (Finset α)) :
    IsRQSpread r q 𝒜 = (0 < r ∧ ∀ S : Finset α, #S ≤ q → IsSpread r (𝒜.linkAt S)) := rfl

/-- Characterization of `IsRQSpread` by `r > 0` and `r`-spreadness of all links of size `≤ q`. -/
@[simp, grind =]
theorem isRQSpread_iff {r : ℝ} {q : ℕ} {𝒜 : Finset (Finset α)} :
    IsRQSpread r q 𝒜 ↔ 0 < r ∧ ∀ S : Finset α, #S ≤ q → IsSpread r (𝒜.linkAt S) := Iff.rfl

/-- Every `(r, q)`-spread family is `r`-spread (specializing to the empty link `S = ∅`). -/
theorem IsRQSpread.isSpread {r : ℝ} {q : ℕ} {𝒜 : Finset (Finset α)} (h : IsRQSpread r q 𝒜) :
    IsSpread r 𝒜 := by
  simpa [linkAt_empty] using h.2 ∅ (Nat.zero_le q)

/-- `(r, q)`-spreadness is downward-monotone in the link-size parameter `q`. -/
theorem IsRQSpread.mono_q {r : ℝ} {q q' : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRQSpread r q 𝒜) (hq : q' ≤ q) : IsRQSpread r q' 𝒜 :=
  ⟨h.1, fun S hS ↦ h.2 S (hS.trans hq)⟩

/-- `(r, q)`-spreadness is downward-monotone in the spread parameter `r > 0`. -/
theorem IsRQSpread.of_le {r r' : ℝ} {q : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRQSpread r q 𝒜) (hr' : 0 < r') (hle : r' ≤ r) : IsRQSpread r' q 𝒜 :=
  ⟨hr', fun S hS ↦ (h.2 S hS).of_le hr' hle⟩

/-- In an `(r, q)`-spread family `𝒜`, whenever `T ⊆ S` and `#T ≤ q`, the star cardinalities satisfy
`|𝒜[S]| ≤ r⁻¹ ^ (|S| - |T|) * |𝒜[T]|`. -/
theorem IsRQSpread.card_starAt_le {r : ℝ} {q : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRQSpread r q 𝒜) {T S : Finset α} (hTS : T ⊆ S) (hT : #T ≤ q) :
    (#(𝒜.starAt S) : ℝ) ≤ r⁻¹ ^ (#S - #T) * (#(𝒜.starAt T) : ℝ) := by
  have hDisj : Disjoint T (S \ T) := Finset.disjoint_sdiff
  have hUnion : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hTS
  have hCardDiff : #(S \ T) = #S - #T := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
  have hEq : #(𝒜.starAt S) = #((𝒜.linkAt T).starAt (S \ T)) := by
    rw [Finset.card_starAt_linkAt_of_disjoint 𝒜 hDisj, hUnion]
  rw [hEq, ← hCardDiff, ← Finset.card_linkAt 𝒜 T]
  exact (h.2 T hT).2 (S \ T)

/-- In an `(r, q)`-spread family `𝒜`, whenever `T ⊆ S` and `#T ≤ q`, the link cardinalities satisfy
`|𝒜(S)| ≤ r⁻¹ ^ (|S| - |T|) * |𝒜(T)|`. -/
theorem IsRQSpread.card_linkAt_le {r : ℝ} {q : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRQSpread r q 𝒜) {T S : Finset α} (hTS : T ⊆ S) (hT : #T ≤ q) :
    (#(𝒜.linkAt S) : ℝ) ≤ r⁻¹ ^ (#S - #T) * (#(𝒜.linkAt T) : ℝ) := by
  rw [Finset.card_linkAt, Finset.card_linkAt]
  exact h.card_starAt_le hTS hT

/-- Every `(r, t)`-spread family on a finite ground type is weakly `(r, t)`-spread in the sense of
`Finset.IsWeaklySpread`. -/
theorem IsRQSpread.isWeaklySpread [Fintype α] {r : ℝ} {t : ℕ} {𝒜 : Finset (Finset α)}
    (h : IsRQSpread r t 𝒜) : 𝒜.IsWeaklySpread r t := by
  rw [Finset.isWeaklySpread_iff]
  refine ⟨h.1, fun U hU ↦ ?_⟩
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hU
  calc (#(𝒜.starAt U) : ℝ)
      ≤ r⁻¹ ^ (#U - #T) * (#(𝒜.starAt T) : ℝ) := h.card_starAt_le hTU hT.le
    _ = r⁻¹ ^ (#U - t) * (#(𝒜.starAt T) : ℝ) := by rw [hT]
    _ ≤ r⁻¹ ^ (#U - t) * (𝒜.maxDegreeAt t : ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_starAt_le_maxDegreeAt 𝒜 hT)
        (pow_nonneg (inv_nonneg.mpr h.1.le) _)

/-- Concrete benchmark witnesses on `Fin 3`:
1. The complete `2`-uniform family `𝒜 = univ.powersetCard 2` satisfies `IsRQSpread (3 / 2) 2 𝒜`
   and `¬ IsRQSpread 2 2 𝒜`.
2. The non-uniform family `ℬ = {{0, 1}, {2}}` satisfies `IsSpread (4 / 3) ℬ` yet
   `¬ IsRQSpread (4 / 3) 1 ℬ`, witnessing that `(r, 1)`-spreadness is strictly stronger than
   `r`-spreadness. -/
theorem exists_isRQSpread_and_not_isRQSpread_fin_three :
    (∃ 𝒜 : Finset (Finset (Fin 3)),
      𝒜.Nonempty ∧ IsRQSpread (3 / 2) 2 𝒜 ∧ ¬ IsRQSpread 2 2 𝒜) ∧
    (∃ ℬ : Finset (Finset (Fin 3)),
      ℬ.Nonempty ∧ IsSpread (4 / 3) ℬ ∧ ¬ IsRQSpread (4 / 3) 1 ℬ) := by
  constructor
  · let 𝒜 : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powersetCard 2
    have h𝒜ne : 𝒜.Nonempty := ⟨{0, 1}, by decide⟩
    have hNat : ∀ S : Finset (Fin 3), #S ≤ 2 → ∀ X : Finset (Fin 3),
        3 ^ #X * #((𝒜.linkAt S).starAt X) ≤ 2 ^ #X * #(𝒜.linkAt S) := by decide
    have hRQ : IsRQSpread (3 / 2) 2 𝒜 := by
      refine ⟨by norm_num, fun S hS ↦ ⟨by norm_num, fun X ↦ ?_⟩⟩
      have hCast : ((3 : ℝ) ^ #X) * (#((𝒜.linkAt S).starAt X) : ℝ) ≤
          ((2 : ℝ) ^ #X) * (#(𝒜.linkAt S) : ℝ) := by exact_mod_cast hNat S hS X
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ #X := by positivity
      rw [show (3 / 2 : ℝ)⁻¹ ^ #X = (2 : ℝ) ^ #X / (3 : ℝ) ^ #X by
        rw [inv_div, div_pow], div_mul_eq_mul_div, le_div_iff₀ h3pos]
      linarith
    have hNotRQ : ¬ IsRQSpread 2 2 𝒜 := by
      intro hBad
      have hSp := hBad.isSpread.2 ({0} : Finset (Fin 3))
      have hStar : #(𝒜.starAt ({0} : Finset (Fin 3))) = 2 := by decide
      have hCard : #𝒜 = 3 := by decide
      have hX : #({0} : Finset (Fin 3)) = 1 := by decide
      rw [hStar, hCard, hX] at hSp
      norm_num at hSp
    exact ⟨𝒜, h𝒜ne, hRQ, hNotRQ⟩
  · let ℬ : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
    have hℬne : ℬ.Nonempty := ⟨{2}, by decide⟩
    have hNatℬ : ∀ X : Finset (Fin 3), 4 ^ #X * #(ℬ.starAt X) ≤ 3 ^ #X * #ℬ := by decide
    have hSpℬ : IsSpread (4 / 3) ℬ := by
      refine ⟨by norm_num, fun X ↦ ?_⟩
      have hCast : ((4 : ℝ) ^ #X) * (#(ℬ.starAt X) : ℝ) ≤ ((3 : ℝ) ^ #X) * (#ℬ : ℝ) := by
        exact_mod_cast hNatℬ X
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ #X := by positivity
      rw [show (4 / 3 : ℝ)⁻¹ ^ #X = (3 : ℝ) ^ #X / (4 : ℝ) ^ #X by
        rw [inv_div, div_pow], div_mul_eq_mul_div, le_div_iff₀ h4pos]
      linarith
    have hNotRQℬ : ¬ IsRQSpread (4 / 3) 1 ℬ := by
      intro hBad
      have hLink := (hBad.2 ({0} : Finset (Fin 3)) (by decide)).2 ({1} : Finset (Fin 3))
      have hStar : #((ℬ.linkAt ({0} : Finset (Fin 3))).starAt ({1} : Finset (Fin 3))) = 1 := by
        decide
      have hCard : #(ℬ.linkAt ({0} : Finset (Fin 3))) = 1 := by decide
      have hX : #({1} : Finset (Fin 3)) = 1 := by decide
      rw [hStar, hCard, hX] at hLink
      norm_num at hLink
    exact ⟨ℬ, hℬne, hSpℬ, hNotRQℬ⟩

end SpreadDefs

/-! ### 2. Tao's Spread Lemma via Size-Bucketed Minimal Residual Fragments -/

section TaoSpreadProof

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-Real.log 2)
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  linarith

private lemma mul_two_rpow_neg_le_of_le {t₀ t : ℝ} (ht₀ : 2 ≤ t₀) (hle : t₀ ≤ t) :
    t * (2 : ℝ) ^ (-t) ≤ t₀ * (2 : ℝ) ^ (-t₀) := by
  set u : ℝ := t - t₀
  have hu : 0 ≤ u := sub_nonneg.mpr hle
  have ht₀_pos : 0 < t₀ := by linarith
  have hInvLe : 1 / t₀ ≤ Real.log 2 :=
    (one_div_le_one_div_of_le zero_lt_two ht₀).trans half_le_log_two
  have hMulLe : u / t₀ ≤ u * Real.log 2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hInvLe hu
  have hExp : 1 + u / t₀ ≤ (2 : ℝ) ^ u := by
    rw [Real.rpow_def_of_pos zero_lt_two u, mul_comm (Real.log 2) u]
    linarith [Real.add_one_le_exp (u * Real.log 2)]
  have hLin : t ≤ t₀ * (2 : ℝ) ^ u := by
    have h1 := mul_le_mul_of_nonneg_left hExp ht₀_pos.le
    have hEq : t₀ * (1 + u / t₀) = t := by
      rw [mul_add, mul_one, mul_div_cancel₀ u ht₀_pos.ne']; dsimp only [u]; ring
    linarith
  have hPowPos : 0 < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos zero_lt_two (-t)
  calc t * (2 : ℝ) ^ (-t)
      ≤ (t₀ * (2 : ℝ) ^ u) * (2 : ℝ) ^ (-t) := mul_le_mul_of_nonneg_right hLin hPowPos.le
    _ = t₀ * ((2 : ℝ) ^ u * (2 : ℝ) ^ (-t)) := by ring
    _ = t₀ * (2 : ℝ) ^ (-t₀) := by
        rw [← Real.rpow_add zero_lt_two]; congr 2; dsimp only [u]; ring

private lemma sum_Icc_mul_two_pow_pred {N : ℕ} (hN : 1 ≤ N) :
    ∑ M ∈ Finset.Icc 1 N, (M : ℝ) * (2 : ℝ) ^ (M - 1) = ((N : ℝ) - 1) * (2 : ℝ) ^ N + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ']; ring

private lemma sum_range_half_mul_quarter_pow_le (N K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 2 : ℝ) * ((N + 1 + j : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (N + 1 + j) ≤
      ((2 / 3 : ℝ) * ((N : ℝ) + 1) + 2 / 9) * (1 / 4 : ℝ) ^ (N + 1) := by
  let g : ℕ → ℝ := fun M ↦ ((2 / 3 : ℝ) * (M : ℝ) + 2 / 9) * (1 / 4 : ℝ) ^ M
  have hTel : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (1 / 2 : ℝ) * ((N + 1 + j : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (N + 1 + j) =
        g (N + 1) - g (N + 1 + k) := fun k ↦ by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [g]
      rw [show N + 1 + (k + 1) = (N + 1 + k) + 1 by omega, pow_succ]; push_cast; ring
  have hNonneg : 0 ≤ g (N + 1 + K) := by dsimp only [g]; positivity
  have hG1 : g (N + 1) = ((2 / 3 : ℝ) * ((N : ℝ) + 1) + 2 / 9) * (1 / 4 : ℝ) ^ (N + 1) := by
    dsimp only [g]; push_cast; rfl
  linarith [hTel K]

private lemma poly_le_four_pow {N : ℕ} (hN : 3 ≤ N) : 4 * N ^ 2 + 2 * N + 1 ≤ 4 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hEq : 4 * (3 + d + 1) ^ 2 + 2 * (3 + d + 1) + 1 + (12 * d ^ 2 + 70 * d + 99) =
        4 * (4 * (3 + d) ^ 2 + 2 * (3 + d) + 1) := by ring
    calc 4 * (3 + d + 1) ^ 2 + 2 * (3 + d + 1) + 1
        ≤ 4 * (4 * (3 + d) ^ 2 + 2 * (3 + d) + 1) := by omega
      _ ≤ 4 * 4 ^ (3 + d) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (3 + d + 1) := (pow_succ' 4 (3 + d)).symm

private lemma sum_large_frag_series_le {L₁ : ℝ} (hL₁ : 4 < L₁) (K : ℕ) :
    ∑ M ∈ Finset.Icc 1 K,
        (M : ℝ) * (2 : ℝ) ^ (M - 1) * ((2 : ℝ) ^ (-L₁)) ^ (Nat.floor ((3 / L₁) * (M : ℝ)) + 1) ≤
      1 / L₁ := by
  set N : ℕ := Nat.floor (L₁ / 3)
  have hL₁_pos : 0 < L₁ := by linarith
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ L₁ / 3)
  have h3N_le : 3 * (N : ℝ) ≤ L₁ := by linarith [Nat.floor_le (by positivity : 0 ≤ L₁ / 3)]
  have hL₁_lt : L₁ < 3 * ((N : ℝ) + 1) := by linarith [Nat.lt_floor_add_one (L₁ / 3)]
  let f : ℕ → ℝ := fun M ↦
    (M : ℝ) * (2 : ℝ) ^ (M - 1) * ((2 : ℝ) ^ (-L₁)) ^ (Nat.floor ((3 / L₁) * (M : ℝ)) + 1)
  have hf_nonneg : ∀ M : ℕ, 0 ≤ f M := fun M ↦ by dsimp only [f]; positivity
  have hSplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun M ↦ M ≤ N) f).symm
  have hBaseLe1 : (2 : ℝ) ^ (-L₁) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -L₁ ≤ 0)
  have hBaseNonneg : 0 ≤ (2 : ℝ) ^ (-L₁) := Real.rpow_nonneg zero_le_two (-L₁)
  have hPart1 : ∑ M ∈ (Finset.Icc 1 K).filter (fun M ↦ M ≤ N), f M ≤
      (((N : ℝ) - 1) * (2 : ℝ) ^ N + 1) * (2 : ℝ) ^ (-L₁) := by
    have hSub : (Finset.Icc 1 K).filter (fun M ↦ M ≤ N) ⊆ Finset.Icc 1 N := fun M hM ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hM; exact Finset.mem_Icc.mpr ⟨hM.1.1, hM.2⟩
    calc ∑ M ∈ (Finset.Icc 1 K).filter (fun M ↦ M ≤ N), f M
        ≤ ∑ M ∈ Finset.Icc 1 N, f M :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun M _ _ ↦ hf_nonneg M)
      _ ≤ ∑ M ∈ Finset.Icc 1 N, (M : ℝ) * (2 : ℝ) ^ (M - 1) * (2 : ℝ) ^ (-L₁) := by
          refine Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using pow_le_pow_of_le_one hBaseNonneg hBaseLe1 (Nat.succ_pos _)
      _ = (((N : ℝ) - 1) * (2 : ℝ) ^ N + 1) * (2 : ℝ) ^ (-L₁) := by
          rw [← Finset.sum_mul, sum_Icc_mul_two_pow_pred hN_ge1]
  have hPart2 : ∑ M ∈ (Finset.Icc 1 K).filter (fun M ↦ ¬ M ≤ N), f M ≤
      ((2 / 3 : ℝ) * ((N : ℝ) + 1) + 2 / 9) * (1 / 4 : ℝ) ^ (N + 1) := by
    have hSub2 : (Finset.Icc 1 K).filter (fun M ↦ ¬ M ≤ N) ⊆
        (Finset.range K).image (fun j ↦ N + 1 + j) := fun M hM ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hM
      exact Finset.mem_image.mpr ⟨M - (N + 1), Finset.mem_range.mpr (by omega), by omega⟩
    have hInj : Set.InjOn (fun j : ℕ ↦ N + 1 + j) (Finset.range K) :=
      fun j₁ _ j₂ _ hEq ↦ by dsimp only at hEq; omega
    calc ∑ M ∈ (Finset.Icc 1 K).filter (fun M ↦ ¬ M ≤ N), f M
        ≤ ∑ M ∈ (Finset.range K).image (fun j ↦ N + 1 + j), f M :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub2 (fun M _ _ ↦ hf_nonneg M)
      _ = ∑ j ∈ Finset.range K, f (N + 1 + j) := Finset.sum_image hInj
      _ ≤ ∑ j ∈ Finset.range K,
            (1 / 2 : ℝ) * ((N + 1 + j : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (N + 1 + j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set M := N + 1 + j
          have hM_ge1 : 1 ≤ M := by omega
          set s := Nat.floor ((3 / L₁) * (M : ℝ)) + 1
          have hs_gt : (3 / L₁) * (M : ℝ) < (s : ℝ) := by
            simpa [s] using Nat.lt_floor_add_one ((3 / L₁) * (M : ℝ))
          have hMulGt : 3 * (M : ℝ) < L₁ * (s : ℝ) := by
            have h1 := mul_lt_mul_of_pos_left hs_gt hL₁_pos
            have hEq : L₁ * (3 / L₁ * (M : ℝ)) = 3 * (M : ℝ) := by field_simp
            linarith
          have hPowLe : ((2 : ℝ) ^ (-L₁)) ^ s ≤ (1 / 8 : ℝ) ^ M := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-L₁)) s, ← Real.rpow_mul zero_le_two]
            calc (2 : ℝ) ^ (-L₁ * (s : ℝ))
                ≤ (2 : ℝ) ^ (-(3 : ℝ) * (M : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              _ = ((2 : ℝ) ^ (-(3 : ℝ))) ^ M := by rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
              _ = (1 / 8 : ℝ) ^ M := by
                  congr 1; rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
                    Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
          have h2M : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hM_ge1, pow_succ']
          have hQuarter : (2 : ℝ) ^ M * (1 / 8 : ℝ) ^ M = (1 / 4 : ℝ) ^ M := by
            rw [← mul_pow]; norm_num
          dsimp only [f]
          calc (M : ℝ) * (2 : ℝ) ^ (M - 1) * ((2 : ℝ) ^ (-L₁)) ^ s
              ≤ (M : ℝ) * (2 : ℝ) ^ (M - 1) * (1 / 8 : ℝ) ^ M :=
                mul_le_mul_of_nonneg_left hPowLe (by positivity)
            _ = (1 / 2 : ℝ) * (M : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (M - 1) * (1 / 8 : ℝ) ^ M) := by ring
            _ = (1 / 2 : ℝ) * (M : ℝ) * (1 / 4 : ℝ) ^ M := by rw [← h2M, hQuarter]
      _ ≤ ((2 / 3 : ℝ) * ((N : ℝ) + 1) + 2 / 9) * (1 / 4 : ℝ) ^ (N + 1) :=
          sum_range_half_mul_quarter_pow_le N K
  set A := (((N : ℝ) - 1) * (2 : ℝ) ^ N + 1) * (2 : ℝ) ^ (-L₁)
  set B := ((2 / 3 : ℝ) * ((N : ℝ) + 1) + 2 / 9) * (1 / 4 : ℝ) ^ (N + 1)
  suffices hMain : L₁ * (A + B) ≤ 1 by
    have hSumLe : ∑ M ∈ Finset.Icc 1 K, f M ≤ A + B := by linarith [hSplit, hPart1, hPart2]
    exact hSumLe.trans ((le_div_iff₀' hL₁_pos).mpr hMain)
  rcases eq_or_lt_of_le hN_ge1 with hN1 | hN_gt1
  · have hNeq : N = 1 := hN1.symm
    have hL₁_lt6 : L₁ < 6 := by rw [hNeq] at hL₁_lt; norm_num at hL₁_lt; exact hL₁_lt
    have hA_eq : A = (2 : ℝ) ^ (-L₁) := by dsimp only [A]; rw [hNeq]; norm_num
    have hB_eq : B = 7 / 72 := by dsimp only [B]; rw [hNeq]; norm_num
    have hLA : L₁ * A ≤ 1 / 4 := by
      rw [hA_eq]
      calc L₁ * (2 : ℝ) ^ (-L₁)
          ≤ 4 * (2 : ℝ) ^ (-(4 : ℝ)) := mul_two_rpow_neg_le_of_le (by norm_num) hL₁.le
        _ = 1 / 4 := by
            rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
              Real.rpow_natCast]; norm_num
    rw [hB_eq]; linarith
  · rcases eq_or_lt_of_le (show 2 ≤ N by omega) with hN2 | hN_gt2
    · have hNeq : N = 2 := hN2.symm
      have h6_le : 6 ≤ L₁ := by rw [hNeq] at h3N_le; norm_num at h3N_le; exact h3N_le
      have hL₁_lt9 : L₁ < 9 := by rw [hNeq] at hL₁_lt; norm_num at hL₁_lt; exact hL₁_lt
      have hA_eq : A = 5 * (2 : ℝ) ^ (-L₁) := by dsimp only [A]; rw [hNeq]; norm_num
      have hB_eq : B = 5 / 144 := by dsimp only [B]; rw [hNeq]; norm_num
      have hL2 : L₁ * (2 : ℝ) ^ (-L₁) ≤ 3 / 32 := by
        calc L₁ * (2 : ℝ) ^ (-L₁)
            ≤ 6 * (2 : ℝ) ^ (-(6 : ℝ)) := mul_two_rpow_neg_le_of_le (by norm_num) h6_le
          _ = 3 / 32 := by
              rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
                Real.rpow_natCast]; norm_num
      rw [hA_eq, hB_eq]; linarith
    · have hN_ge3 : 3 ≤ N := by omega
      have h3N_ge2 : (2 : ℝ) ≤ 3 * (N : ℝ) := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
        linarith
      have hL2 : L₁ * (2 : ℝ) ^ (-L₁) ≤ 3 * (N : ℝ) * (1 / 8 : ℝ) ^ N := by
        calc L₁ * (2 : ℝ) ^ (-L₁)
            ≤ (3 * (N : ℝ)) * (2 : ℝ) ^ (-(3 * (N : ℝ))) :=
              mul_two_rpow_neg_le_of_le h3N_ge2 h3N_le
          _ = 3 * (N : ℝ) * (1 / 8 : ℝ) ^ N := by
              congr 1; rw [show -(3 * (N : ℝ)) = (-(3 : ℝ)) * (N : ℝ) by ring,
                Real.rpow_mul zero_le_two, Real.rpow_natCast]; congr 1
              rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
                Real.rpow_natCast]; norm_num
      have hS1Le : ((N : ℝ) - 1) * (2 : ℝ) ^ N + 1 ≤ (N : ℝ) * (2 : ℝ) ^ N := by
        linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := N)]
      have hLA : L₁ * A ≤ 3 * (N : ℝ) ^ 2 * (1 / 4 : ℝ) ^ N := by
        calc L₁ * A
            = (((N : ℝ) - 1) * (2 : ℝ) ^ N + 1) * (L₁ * (2 : ℝ) ^ (-L₁)) := by dsimp only [A]; ring
          _ ≤ ((N : ℝ) * (2 : ℝ) ^ N) * (3 * (N : ℝ) * (1 / 8 : ℝ) ^ N) :=
              mul_le_mul hS1Le hL2 (by positivity) (by positivity)
          _ = 3 * (N : ℝ) ^ 2 * ((2 : ℝ) ^ N * (1 / 8 : ℝ) ^ N) := by ring
          _ = 3 * (N : ℝ) ^ 2 * (1 / 4 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      have hLB : L₁ * B ≤ ((N : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ N := by
        calc L₁ * B
            ≤ (3 * ((N : ℝ) + 1)) * B :=
              mul_le_mul_of_nonneg_right hL₁_lt.le (by dsimp [B]; positivity)
          _ = ((N : ℝ) + 1) * ((6 * (N : ℝ) + 8) / 12) * (1 / 4 : ℝ) ^ N := by
              dsimp only [B]; rw [pow_succ]; ring
          _ ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity)
              linarith [Nat.cast_nonneg (α := ℝ) N]
          _ = ((N : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ N := by ring
      have hPoly : (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) * (1 / 4 : ℝ) ^ N ≤ 1 := by
        have hCast : (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) ≤ (4 : ℝ) ^ N := by
          exact_mod_cast poly_le_four_pow hN_ge3
        calc (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) * (1 / 4 : ℝ) ^ N
            ≤ (4 : ℝ) ^ N * (1 / 4 : ℝ) ^ N := mul_le_mul_of_nonneg_right hCast (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      calc L₁ * (A + B) = L₁ * A + L₁ * B := mul_add L₁ A B
        _ ≤ 3 * (N : ℝ) ^ 2 * (1 / 4 : ℝ) ^ N + ((N : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ N :=
            add_le_add hLA hLB
        _ = (4 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) * (1 / 4 : ℝ) ^ N := by ring
        _ ≤ 1 := hPoly

private lemma two_mul_sum_powerset_card {α : Type*} (C : Finset α) :
    2 * ∑ T ∈ C.powerset, #T = #C * 2 ^ #C := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    have hSplit : ∑ T ∈ (insert x C).powerset, #T =
        (∑ T ∈ C.powerset, #T) + ∑ T ∈ C.powerset, #(insert x T) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        refine Finset.sum_image fun A hA B hB hEq ↦ ?_
        have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hA) h)
        have hxB : x ∉ B := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hB) h)
        simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using
          congrArg (Finset.erase · x) hEq
      · rw [Finset.disjoint_left]
        intro T hT hImg
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hImg
        exact hx (Finset.mem_powerset.mp hT (Finset.mem_insert_self x B))
    have hIns : ∑ T ∈ C.powerset, #(insert x T) = (∑ T ∈ C.powerset, #T) + 2 ^ #C := by
      have hCongr : ∑ T ∈ C.powerset, #(insert x T) = ∑ T ∈ C.powerset, (#T + 1) :=
        Finset.sum_congr rfl fun T hT ↦
          Finset.card_insert_of_notMem (fun hxT ↦ hx (Finset.mem_powerset.mp hT hxT))
      rw [hCongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset, smul_eq_mul,
        mul_one]
    rw [hSplit, hIns, Finset.card_insert_of_notMem hx, pow_succ']
    linarith

private lemma sum_powerset_card_le {α : Type*} {C : Finset α} {M : ℕ}
    (hM : 1 ≤ M) (hC : #C ≤ M) :
    ∑ T ∈ C.powerset, (#T : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (M - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hNat : 2 * ∑ T ∈ C.powerset, #T ≤ 2 * ((m + 1) * 2 ^ m) := by
    rw [two_mul_sum_powerset_card]
    calc #C * 2 ^ #C
        ≤ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hC)
      _ = 2 * ((m + 1) * 2 ^ m) := by rw [pow_succ']; ring
  have hLe : ∑ T ∈ C.powerset, #T ≤ (m + 1) * 2 ^ m :=
    Nat.le_of_mul_le_mul_left hNat zero_lt_two
  simpa using (by exact_mod_cast hLe : (∑ T ∈ C.powerset, (#T : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) * 2 ^ m)

private def IsRSpreadDist {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℝ) (μ : Finset α → ℝ) : Prop :=
  0 < r ∧ (∀ A, 0 ≤ μ A) ∧ (∑ A : Finset α, μ A = 1) ∧
    ∀ X : Finset α, (∑ A : Finset α with X ⊆ A, μ A) ≤ r⁻¹ ^ #X

private def suppLe {α : Type*} [Fintype α] (μ : Finset α → ℝ) (M : ℕ) : Finset (Finset α) :=
  by classical exact Finset.univ.filter fun B ↦ 0 < μ B ∧ #B ≤ M

private lemma mem_suppLe_iff {α : Type*} [Fintype α] {μ : Finset α → ℝ} {M : ℕ} {B : Finset α} :
    B ∈ suppLe μ M ↔ 0 < μ B ∧ #B ≤ M := by
  classical
  simp [suppLe]

private def canonLe {α : Type*} [Fintype α] (μ : Finset α → ℝ) (M : ℕ) (Z : Finset α) :
    Finset α :=
  by classical exact if h : ∃ B ∈ suppLe μ M, B ⊆ Z then h.choose else ∅

private lemma canonLe_mem {α : Type*} [Fintype α] {μ : Finset α → ℝ} {M : ℕ} {Z : Finset α}
    (h : ∃ B ∈ suppLe μ M, B ⊆ Z) : canonLe μ M Z ∈ suppLe μ M := by
  classical
  simp only [canonLe, h, ↓reduceDIte]
  exact h.choose_spec.1

private lemma canonLe_subset {α : Type*} [Fintype α] {μ : Finset α → ℝ} {M : ℕ} {Z : Finset α}
    (h : ∃ B ∈ suppLe μ M, B ⊆ Z) : canonLe μ M Z ⊆ Z := by
  classical
  simp only [canonLe, h, ↓reduceDIte]
  exact h.choose_spec.2

private def candFrags {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W A : Finset α) : Finset (Finset α) :=
  ((suppLe μ (#A)).filter fun B ↦ B ⊆ W ∪ A).image (· \ W)

private lemma candFrags_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {μ : Finset α → ℝ} {W A : Finset α} (hA : 0 < μ A) :
    (candFrags μ W A).Nonempty :=
  ⟨A \ W, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
    ⟨mem_suppLe_iff.mpr ⟨hA, le_rfl⟩, Finset.subset_union_right⟩, rfl⟩⟩

private def minFrag {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W A : Finset α) : Finset α :=
  by classical
  exact if hA : 0 < μ A then
    (Finset.exists_min_image (candFrags μ W A) Finset.card (candFrags_nonempty hA)).choose
  else ∅

private lemma minFrag_spec {α : Type*} [Fintype α] [DecidableEq α]
    {μ : Finset α → ℝ} {W A : Finset α} (hA : 0 < μ A) :
    minFrag μ W A ∈ candFrags μ W A ∧
      ∀ T ∈ candFrags μ W A, #(minFrag μ W A) ≤ #T := by
  classical
  simp only [minFrag, hA, ↓reduceDIte]
  exact (Finset.exists_min_image (candFrags μ W A) Finset.card (candFrags_nonempty hA)).choose_spec

private lemma minFrag_subset {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W A : Finset α) : minFrag μ W A ⊆ A := by
  classical
  by_cases hA : 0 < μ A
  · obtain ⟨B, hBFilt, hEq⟩ := Finset.mem_image.mp (minFrag_spec hA).1
    have hBSub : B ⊆ W ∪ A := (Finset.mem_filter.mp hBFilt).2
    rw [← hEq]
    intro x hx
    obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hBSub hxB)).resolve_left hxW
  · simp [minFrag, hA]

private lemma disjoint_minFrag {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W A : Finset α) : Disjoint W (minFrag μ W A) := by
  classical
  by_cases hA : 0 < μ A
  · obtain ⟨B, _, hEq⟩ := Finset.mem_image.mp (minFrag_spec hA).1
    rw [← hEq]
    exact Finset.disjoint_sdiff
  · simp [minFrag, hA]

private lemma exists_suppLe_subset_union_minFrag {α : Type*} [Fintype α] [DecidableEq α]
    {μ : Finset α → ℝ} (W : Finset α) {A : Finset α} (hA : 0 < μ A) :
    ∃ B ∈ suppLe μ (#A), B ⊆ W ∪ minFrag μ W A := by
  obtain ⟨B, hBFilt, hEq⟩ := Finset.mem_image.mp (minFrag_spec (W := W) hA).1
  refine ⟨B, (Finset.mem_filter.mp hBFilt).1, fun x hx ↦ ?_⟩
  rw [← hEq]
  by_cases hxW : x ∈ W
  · exact Finset.mem_union_left _ hxW
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)

private lemma minFrag_eq_canonLe_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {μ : Finset α → ℝ} (W : Finset α) {A : Finset α} (hA : 0 < μ A) :
    minFrag μ W A = canonLe μ (#A) (W ∪ minFrag μ W A) \ W := by
  have hZ := exists_suppLe_subset_union_minFrag W hA
  set Bstar := canonLe μ (#A) (W ∪ minFrag μ W A)
  have hBstarMem : Bstar ∈ suppLe μ (#A) := canonLe_mem hZ
  have hBstarSub : Bstar ⊆ W ∪ minFrag μ W A := canonLe_subset hZ
  have hSubMin : Bstar \ W ⊆ minFrag μ W A := fun x hx ↦ by
    obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hBstarSub hxB)).resolve_left hxW
  have hInCand : Bstar \ W ∈ candFrags μ W A :=
    Finset.mem_image.mpr ⟨Bstar, Finset.mem_filter.mpr
      ⟨hBstarMem, hBstarSub.trans (Finset.union_subset_union_right (minFrag_subset μ W A))⟩, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hSubMin ((minFrag_spec hA).2 _ hInCand)).symm

private def pushDist {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W T : Finset α) : ℝ :=
  ∑ A : Finset α with minFrag μ W A = T, μ A

private lemma isRSpreadDist_pushDist {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℝ} {μ : Finset α → ℝ} (hμ : IsRSpreadDist r μ) (W : Finset α) :
    IsRSpreadDist r (pushDist μ W) := by
  refine ⟨hμ.1, fun T ↦ Finset.sum_nonneg fun A _ ↦ hμ.2.1 A, ?_, fun X ↦ ?_⟩
  · dsimp only [pushDist]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hμ.2.2.1]
  · have hEq : (∑ T : Finset α with X ⊆ T, pushDist μ W T) =
        ∑ A : Finset α with X ⊆ minFrag μ W A, μ A := by
      dsimp only [pushDist]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext A; simp) fun _ _ ↦ rfl
      · intro T₁ _ T₂ _ hNe
        change Disjoint _ _; rw [Finset.disjoint_left]
        exact fun A h1 h2 ↦ hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hEq]
    have hSub : (Finset.univ : Finset (Finset α)).filter (fun A ↦ X ⊆ minFrag μ W A) ⊆
        (Finset.univ : Finset (Finset α)).filter (fun A ↦ X ⊆ A) := fun A hA ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ A,
        (Finset.mem_filter.mp hA).2.trans (minFrag_subset μ W A)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun A _ _ ↦ hμ.2.1 A).trans (hμ.2.2.2 X)

private lemma sum_pushDist_mul_card {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (W : Finset α) :
    ∑ T : Finset α, pushDist μ W T * (#T : ℝ) =
      ∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ) := by
  dsimp only [pushDist]; simp_rw [Finset.sum_mul]
  have hCongr : ∑ T : Finset α, ∑ A : Finset α with minFrag μ W A = T, μ A * (#T : ℝ) =
      ∑ T : Finset α, ∑ A : Finset α with minFrag μ W A = T, μ A * (#(minFrag μ W A) : ℝ) :=
    Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun A hA ↦ by
      rw [(Finset.mem_filter.mp hA).2]
  rw [hCongr, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]

private lemma subset_upper_of_pushDist {α : Type*} [Fintype α] [DecidableEq α]
    {μ : Finset α → ℝ} (hμ_nonneg : ∀ A, 0 ≤ μ A) (W : Finset α) :
    {U : Finset α | ∃ T, 0 < pushDist μ W T ∧ T ⊆ U} ⊆
      {U : Finset α | W ∪ U ∈ {Z : Finset α | ∃ B, 0 < μ B ∧ B ⊆ Z}} := by
  intro U ⟨T, hTPos, hTU⟩
  obtain ⟨A, hAFilt, hANe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTPos.ne'
  have hEqT : minFrag μ W A = T := (Finset.mem_filter.mp hAFilt).2
  have hAPos : 0 < μ A := lt_of_le_of_ne (hμ_nonneg A) hANe.symm
  obtain ⟨B, hBMem, hBSub⟩ := exists_suppLe_subset_union_minFrag W hAPos
  rw [hEqT] at hBSub
  exact ⟨B, (mem_suppLe_iff.mp hBMem).1, hBSub.trans (Finset.union_subset_union_right hTU)⟩

private def badFragM {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Finset α → ℝ) (L₁ : ℝ) (M : ℕ) (W : Finset α) : Finset (Finset α) :=
  by classical
  exact Finset.univ.filter fun T ↦
    Disjoint W T ∧ Nat.floor ((3 / L₁) * (M : ℝ)) + 1 ≤ #T ∧
      (∃ B ∈ suppLe μ M, B ⊆ W ∪ T) ∧ T = canonLe μ M (W ∪ T) \ W

private lemma pBiasedWeight_mul_inv_pow_le_union {α : Type*} [Fintype α] [DecidableEq α]
    {r p₀ : ℝ} (hr : 0 < r) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) {W T : Finset α}
    (hDisj : Disjoint W T) :
    BooleanFunction.pBiasedWeight p₀ W * r⁻¹ ^ #T ≤
      BooleanFunction.pBiasedWeight p₀ (W ∪ T) * (r * p₀)⁻¹ ^ #T := by
  have hCardU : #(W ∪ T) = #W + #T := Finset.card_union_of_disjoint hDisj
  have hLeUniv : #(W ∪ T) ≤ Fintype.card α := Finset.card_le_univ _
  have hSub : Fintype.card α - #W = (Fintype.card α - #(W ∪ T)) + #T := by omega
  have hrEq : r⁻¹ ^ #T = p₀ ^ #T * (r * p₀)⁻¹ ^ #T := by
    rw [← mul_pow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp₀.1.ne', one_mul]
  have hEq : BooleanFunction.pBiasedWeight p₀ W * r⁻¹ ^ #T =
      BooleanFunction.pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ #T * (r * p₀)⁻¹ ^ #T := by
    rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def, hSub, hCardU, hrEq,
      pow_add, pow_add]; ring
  rw [hEq]
  have hPowLe : (1 - p₀) ^ #T ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])
  have hWNonneg : 0 ≤ BooleanFunction.pBiasedWeight p₀ (W ∪ T) :=
    BooleanFunction.pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ (W ∪ T)
  have hRatioNonneg : 0 ≤ (r * p₀)⁻¹ ^ #T := by
    have hrp : 0 < r * p₀ := mul_pos hr hp₀.1
    positivity
  calc BooleanFunction.pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ #T * (r * p₀)⁻¹ ^ #T
      ≤ BooleanFunction.pBiasedWeight p₀ (W ∪ T) * 1 * (r * p₀)⁻¹ ^ #T := by gcongr
    _ = BooleanFunction.pBiasedWeight p₀ (W ∪ T) * (r * p₀)⁻¹ ^ #T := by ring

private lemma sum_pBiasedWeight_badFragM_le {α : Type*} [Fintype α] [DecidableEq α]
    {r p₀ : ℝ} {μ : Finset α → ℝ} (hr : 0 < r) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hL₁ : 4 < Real.logb 2 (r * p₀)) {M : ℕ} (hM : 1 ≤ M) :
    ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ T ∈ badFragM μ (Real.logb 2 (r * p₀)) M W, (#T : ℝ) * r⁻¹ ^ #T) ≤
      (M : ℝ) * (2 : ℝ) ^ (M - 1) *
        ((2 : ℝ) ^ (-Real.logb 2 (r * p₀))) ^
          (Nat.floor ((3 / Real.logb 2 (r * p₀)) * (M : ℝ)) + 1) := by
  classical
  set L₁ : ℝ := Real.logb 2 (r * p₀)
  set s₀ : ℕ := Nat.floor ((3 / L₁) * (M : ℝ)) + 1
  have hrp_pos : 0 < r * p₀ := mul_pos hr hp₀.1
  have hInvEq : (r * p₀)⁻¹ = (2 : ℝ) ^ (-L₁) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hrp_pos]
  have hBaseLe1 : (2 : ℝ) ^ (-L₁) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -L₁ ≤ 0)
  have hBaseNonneg : 0 ≤ (2 : ℝ) ^ (-L₁) := Real.rpow_nonneg zero_le_two (-L₁)
  let P : Finset (Finset α × Finset α) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ badFragM μ L₁ M p.1
  let Q : Finset (Finset α × Finset α) :=
    (Finset.univ ×ˢ Finset.univ).filter fun y ↦
      (∃ B ∈ suppLe μ M, B ⊆ y.1) ∧ y.2 ⊆ canonLe μ M y.1 ∧ s₀ ≤ #y.2
  let Φ : Finset α × Finset α → Finset α × Finset α := fun p ↦ (p.1 ∪ p.2, p.2)
  have hInj : Set.InjOn Φ (P : Set (Finset α × Finset α)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    unfold badFragM at h1 h2
    have hD1 : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp h1).2.1
    have hD2 : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp h2).2.1
    obtain ⟨hU, hT⟩ := Prod.mk.inj hEq
    refine Prod.ext ?_ hT
    calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right hD1).symm
      _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hU, hT]
      _ = p₂.1 := Finset.union_sdiff_cancel_right hD2
  have hImgSub : P.image Φ ⊆ Q := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hBad := (Finset.mem_filter.mp hp).2
    unfold badFragM at hBad
    obtain ⟨_, _, hGe, hZ, hEqT⟩ := Finset.mem_filter.mp hBad
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hZ, hEqT ▸ Finset.sdiff_subset, hGe⟩
  have hSum1 : ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ T ∈ badFragM μ L₁ M W, (#T : ℝ) * r⁻¹ ^ #T) =
      ∑ p ∈ P, BooleanFunction.pBiasedWeight p₀ p.1 * ((#p.2 : ℝ) * r⁻¹ ^ #p.2) := by
    simp_rw [Finset.mul_sum]; simp only [P, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum2 : ∑ p ∈ P, BooleanFunction.pBiasedWeight p₀ p.1 * ((#p.2 : ℝ) * r⁻¹ ^ #p.2) ≤
      ∑ p ∈ P, BooleanFunction.pBiasedWeight p₀ (Φ p).1 *
        ((#(Φ p).2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #(Φ p).2) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hBad := (Finset.mem_filter.mp hp).2; unfold badFragM at hBad
    have hU := pBiasedWeight_mul_inv_pow_le_union hr hp₀ (Finset.mem_filter.mp hBad).2.1
    rw [hInvEq] at hU
    calc BooleanFunction.pBiasedWeight p₀ p.1 * ((#p.2 : ℝ) * r⁻¹ ^ #p.2)
        = (#p.2 : ℝ) * (BooleanFunction.pBiasedWeight p₀ p.1 * r⁻¹ ^ #p.2) := by ring
      _ ≤ (#p.2 : ℝ) * (BooleanFunction.pBiasedWeight p₀ (p.1 ∪ p.2) *
            ((2 : ℝ) ^ (-L₁)) ^ #p.2) := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
      _ = BooleanFunction.pBiasedWeight p₀ (Φ p).1 *
            ((#(Φ p).2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #(Φ p).2) := by dsimp only [Φ]; ring
  have hSum3 : ∑ p ∈ P, BooleanFunction.pBiasedWeight p₀ (Φ p).1 *
        ((#(Φ p).2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #(Φ p).2) ≤
      ∑ y ∈ Q, BooleanFunction.pBiasedWeight p₀ y.1 *
        ((#y.2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #y.2) := by
    rw [← Finset.sum_image (f := fun y : Finset α × Finset α ↦
      BooleanFunction.pBiasedWeight p₀ y.1 * ((#y.2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #y.2)) hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun y _ _ ↦
      mul_nonneg (BooleanFunction.pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ y.1) (by positivity)
  set cap : ℝ := (M : ℝ) * (2 : ℝ) ^ (M - 1) * ((2 : ℝ) ^ (-L₁)) ^ s₀
  have hSum4 : ∑ y ∈ Q, BooleanFunction.pBiasedWeight p₀ y.1 *
        ((#y.2 : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #y.2) ≤
      ∑ Z : Finset α, BooleanFunction.pBiasedWeight p₀ Z * cap := by
    simp only [Q, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hWNonneg : 0 ≤ BooleanFunction.pBiasedWeight p₀ Z :=
      BooleanFunction.pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ Z
    by_cases hZ : ∃ B ∈ suppLe μ M, B ⊆ Z
    · set C := canonLe μ M Z
      have hCCard : #C ≤ M := (mem_suppLe_iff.mp (canonLe_mem hZ)).2
      have hTerm : ∀ T : Finset α,
          (if (∃ B ∈ suppLe μ M, B ⊆ Z) ∧ T ⊆ C ∧ s₀ ≤ #T then
              BooleanFunction.pBiasedWeight p₀ Z * ((#T : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #T) else 0) ≤
            if T ∈ C.powerset then
              BooleanFunction.pBiasedWeight p₀ Z * ((#T : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ s₀) else 0 :=
        fun T ↦ by
          by_cases hTC : T ⊆ C
          · have hMemP : T ∈ C.powerset := Finset.mem_powerset.mpr hTC
            simp only [hZ, hTC, hMemP, true_and, ↓reduceIte]
            by_cases hGe : s₀ ≤ #T
            · simp only [hGe, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hBaseNonneg hBaseLe1 hGe) (Nat.cast_nonneg _)) hWNonneg
            · simp only [hGe, ↓reduceIte]; positivity
          · have hNotMemP : T ∉ C.powerset := by simpa [Finset.mem_powerset] using hTC
            simp [hTC, hNotMemP]
      calc ∑ T : Finset α, (if (∃ B ∈ suppLe μ M, B ⊆ Z) ∧ T ⊆ C ∧ s₀ ≤ #T then
              BooleanFunction.pBiasedWeight p₀ Z * ((#T : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ #T) else 0)
          ≤ ∑ T : Finset α, (if T ∈ C.powerset then
              BooleanFunction.pBiasedWeight p₀ Z * ((#T : ℝ) * ((2 : ℝ) ^ (-L₁)) ^ s₀) else 0) :=
            Finset.sum_le_sum fun T _ ↦ hTerm T
        _ = BooleanFunction.pBiasedWeight p₀ Z *
              ((∑ T ∈ C.powerset, (#T : ℝ)) * ((2 : ℝ) ^ (-L₁)) ^ s₀) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ BooleanFunction.pBiasedWeight p₀ Z * cap :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (sum_powerset_card_le hM hCCard) (by positivity)) hWNonneg
    · simp only [hZ, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg hWNonneg (by dsimp only [cap]; positivity)
  calc ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ T ∈ badFragM μ L₁ M W, (#T : ℝ) * r⁻¹ ^ #T)
      ≤ ∑ Z : Finset α, BooleanFunction.pBiasedWeight p₀ Z * cap :=
        hSum1 ▸ (hSum2.trans (hSum3.trans hSum4))
    _ = (∑ Z : Finset α, BooleanFunction.pBiasedWeight p₀ Z) * cap := (Finset.sum_mul ..).symm
    _ = cap := by rw [BooleanFunction.sum_pBiasedWeight_eq_one, one_mul]

private lemma expected_minFrag_le {α : Type*} [Fintype α] [DecidableEq α]
    {r p₀ : ℝ} {μ : Finset α → ℝ} (hμ : IsRSpreadDist r μ) (hμ0 : μ ∅ = 0)
    (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (hL₁ : 4 < Real.logb 2 (r * p₀)) :
    ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ)) ≤
      (4 / Real.logb 2 (r * p₀)) * (∑ A : Finset α, μ A * (#A : ℝ)) := by
  classical
  set L₁ : ℝ := Real.logb 2 (r * p₀)
  have hL₁_pos : 0 < L₁ := by linarith
  have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
  have hMeanGe1 : 1 ≤ ∑ A : Finset α, μ A * (#A : ℝ) := by
    rw [← hμ.2.2.1]; refine Finset.sum_le_sum fun A _ ↦ ?_
    by_cases hA0 : A = ∅
    · subst hA0; simp [hμ0]
    · have hCardGe1 : (1 : ℝ) ≤ (#A : ℝ) := by
        exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hA0).card_pos
      simpa using mul_le_mul_of_nonneg_left hCardGe1 (hμ.2.1 A)
  have hPointSplit : ∀ W A : Finset α,
      μ A * (#(minFrag μ W A) : ℝ) =
        (if (#(minFrag μ W A) : ℝ) ≤ (3 / L₁) * (#A : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0) +
        (if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0) := fun W A ↦ by
    by_cases hLe : (#(minFrag μ W A) : ℝ) ≤ (3 / L₁) * (#A : ℝ)
    · simp [hLe, not_lt.mpr hLe]
    · simp [hLe, lt_of_not_ge hLe]
  have hSmallBound : ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, if (#(minFrag μ W A) : ℝ) ≤ (3 / L₁) * (#A : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0) ≤
      (3 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) := by
    calc ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
          (∑ A : Finset α, if (#(minFrag μ W A) : ℝ) ≤ (3 / L₁) * (#A : ℝ) then
            μ A * (#(minFrag μ W A) : ℝ) else 0)
        ≤ ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
            ((3 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ))) := by
          refine Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left ?_
            (BooleanFunction.pBiasedWeight_nonneg hp₀Icc W)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun A _ ↦ ?_
          split_ifs with hLe
          · calc μ A * (#(minFrag μ W A) : ℝ)
                ≤ μ A * ((3 / L₁) * (#A : ℝ)) := mul_le_mul_of_nonneg_left hLe (hμ.2.1 A)
              _ = (3 / L₁) * (μ A * (#A : ℝ)) := by ring
          · have hA := hμ.2.1 A; positivity
      _ = (3 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) := by
          rw [← Finset.sum_mul, BooleanFunction.sum_pBiasedWeight_eq_one, one_mul]
  have hLargeInner : ∀ W : Finset α,
      (∑ A : Finset α, if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0) ≤
        ∑ M ∈ Finset.Icc 1 (Fintype.card α),
          ∑ T ∈ badFragM μ L₁ M W, (#T : ℝ) * r⁻¹ ^ #T := fun W ↦ by
    let term : Finset α → ℝ := fun A ↦
      if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then μ A * (#(minFrag μ W A) : ℝ) else 0
    have hZeroOut : ∀ A : Finset α, ¬ (0 < μ A ∧ 1 ≤ #A) → term A = 0 := fun A hNot ↦ by
      by_cases hPos : 0 < μ A
      · have hNot1 : ¬ 1 ≤ #A := fun h1 ↦ hNot ⟨hPos, h1⟩
        have hEqE : A = ∅ := Finset.card_eq_zero.mp (by omega)
        exact absurd (hEqE ▸ hPos) (by simp [hμ0])
      · simp [term, le_antisymm (le_of_not_gt hPos) (hμ.2.1 A)]
    have hFib : ∑ A : Finset α, term A =
        ∑ M ∈ Finset.Icc 1 (Fintype.card α),
          ∑ A : Finset α with 0 < μ A ∧ #A = M, term A := by
      have h1 : ∑ A : Finset α, term A = ∑ A : Finset α with 0 < μ A ∧ 1 ≤ #A, term A := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ ↦ ?_
        by_cases hC : 0 < μ A ∧ 1 ≤ #A
        · simp [hC]
        · simp only [hC, ↓reduceIte, hZeroOut A hC]
      rw [h1]
      have hMaps : ∀ A ∈ (Finset.univ : Finset (Finset α)).filter (fun A ↦ 0 < μ A ∧ 1 ≤ #A),
          #A ∈ Finset.Icc 1 (Fintype.card α) := fun A hA ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hA).2.2, Finset.card_le_univ A⟩
      rw [← Finset.sum_fiberwise_of_maps_to hMaps]
      refine Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
      exact ⟨fun ⟨⟨hPos, _⟩, hEq⟩ ↦ ⟨hPos, hEq⟩, fun ⟨hPos, hEq⟩ ↦ ⟨⟨hPos, hEq ▸ hM1⟩, hEq⟩⟩
    rw [hFib]; refine Finset.sum_le_sum fun M _ ↦ ?_
    let activeM := (Finset.univ : Finset (Finset α)).filter fun A ↦
      0 < μ A ∧ #A = M ∧ (3 / L₁) * (M : ℝ) < (#(minFrag μ W A) : ℝ)
    have hEqActive : (∑ A : Finset α with 0 < μ A ∧ #A = M, term A) =
        ∑ A ∈ activeM, μ A * (#(minFrag μ W A) : ℝ) := by
      have hStep : (∑ A : Finset α with 0 < μ A ∧ #A = M, term A) =
          ∑ A : Finset α with 0 < μ A ∧ #A = M,
            if (3 / L₁) * (M : ℝ) < (#(minFrag μ W A) : ℝ) then
              μ A * (#(minFrag μ W A) : ℝ) else 0 :=
        Finset.sum_congr rfl fun A hA ↦ by dsimp only [term]; rw [(Finset.mem_filter.mp hA).2.2]
      rw [hStep, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext A; simp [activeM, and_assoc]) fun _ _ ↦ rfl
    rw [hEqActive]
    have hMapsBad : ∀ A ∈ activeM, minFrag μ W A ∈ badFragM μ L₁ M W := fun A hA ↦ by
      obtain ⟨hPos, hCardEq, hLt⟩ := (Finset.mem_filter.mp hA).2
      have hFloorLt : Nat.floor ((3 / L₁) * (M : ℝ)) < #(minFrag μ W A) := by
        by_contra hNot
        have hFloorLe := Nat.floor_le (by positivity : 0 ≤ (3 / L₁) * (M : ℝ))
        have hCastLe : (#(minFrag μ W A) : ℝ) ≤ (Nat.floor ((3 / L₁) * (M : ℝ)) : ℝ) := by
          exact_mod_cast not_lt.mp hNot
        linarith
      unfold badFragM
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, disjoint_minFrag μ W A, by omega, ?_, ?_⟩
      · rw [← hCardEq]; exact exists_suppLe_subset_union_minFrag W hPos
      · rw [← hCardEq]; exact minFrag_eq_canonLe_sdiff W hPos
    rw [← Finset.sum_fiberwise_of_maps_to hMapsBad]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hCongrT : ∑ A ∈ activeM with minFrag μ W A = T, μ A * (#(minFrag μ W A) : ℝ) =
        (∑ A ∈ activeM with minFrag μ W A = T, μ A) * (#T : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
    rw [hCongrT, mul_comm _ (#T : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hSubStar : activeM.filter (fun A ↦ minFrag μ W A = T) ⊆
        (Finset.univ : Finset (Finset α)).filter (fun A ↦ T ⊆ A) := fun A hA ↦ by
      have hEqT : minFrag μ W A = T := (Finset.mem_filter.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, hEqT ▸ minFrag_subset μ W A⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSubStar fun A _ _ ↦ hμ.2.1 A).trans (hμ.2.2.2 T)
  have hLargeBound : ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0) ≤
      (1 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) := by
    calc ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
          (∑ A : Finset α, if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then
            μ A * (#(minFrag μ W A) : ℝ) else 0)
        ≤ ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
            (∑ M ∈ Finset.Icc 1 (Fintype.card α),
              ∑ T ∈ badFragM μ L₁ M W, (#T : ℝ) * r⁻¹ ^ #T) :=
          Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (hLargeInner W)
            (BooleanFunction.pBiasedWeight_nonneg hp₀Icc W)
      _ = ∑ M ∈ Finset.Icc 1 (Fintype.card α),
            ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
              (∑ T ∈ badFragM μ L₁ M W, (#T : ℝ) * r⁻¹ ^ #T) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ M ∈ Finset.Icc 1 (Fintype.card α),
            (M : ℝ) * (2 : ℝ) ^ (M - 1) *
              ((2 : ℝ) ^ (-L₁)) ^ (Nat.floor ((3 / L₁) * (M : ℝ)) + 1) :=
          Finset.sum_le_sum fun M hM ↦
            sum_pBiasedWeight_badFragM_le hμ.1 hp₀ hL₁ (Finset.mem_Icc.mp hM).1
      _ ≤ 1 / L₁ := sum_large_frag_series_le hL₁ (Fintype.card α)
      _ = (1 / L₁) * 1 := (mul_one _).symm
      _ ≤ (1 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) :=
          mul_le_mul_of_nonneg_left hMeanGe1 (by positivity)
  have hTotalEq : ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ)) =
      (∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, if (#(minFrag μ W A) : ℝ) ≤ (3 / L₁) * (#A : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0)) +
      (∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
        (∑ A : Finset α, if (3 / L₁) * (#A : ℝ) < (#(minFrag μ W A) : ℝ) then
          μ A * (#(minFrag μ W A) : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (BooleanFunction.pBiasedWeight p₀ W * ·)
      (Finset.sum_congr rfl fun A _ ↦ hPointSplit W A)
  rw [hTotalEq]
  linarith [hSmallBound, hLargeBound,
    show (3 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) +
        (1 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) =
      (4 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ)) by ring]

private lemma pBiased_miss_le_mean_card {α : Type*} [Fintype α] [DecidableEq α]
    {r p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (hL₁ : 4 < Real.logb 2 (r * p₀)) :
    ∀ (s : ℕ) {μ : Finset α → ℝ}, IsRSpreadDist r μ →
      1 - BooleanFunction.pBiasedMeasure (1 - (1 - p₀) ^ s)
          {W : Finset α | ∃ A, 0 < μ A ∧ A ⊆ W} ≤
        (4 / Real.logb 2 (r * p₀)) ^ s * (∑ A : Finset α, μ A * (#A : ℝ))
  | 0, μ, hμ => by
    classical
    simp only [pow_zero, sub_self, one_mul]
    have hMeanNonneg : 0 ≤ ∑ A : Finset α, μ A * (#A : ℝ) :=
      Finset.sum_nonneg fun A _ ↦ mul_nonneg (hμ.2.1 A) (Nat.cast_nonneg _)
    by_cases h0 : 0 < μ ∅
    · have hMem : (∅ : Finset α) ∈ {W : Finset α | ∃ A, 0 < μ A ∧ A ⊆ W} := ⟨∅, h0, subset_rfl⟩
      rw [BooleanFunction.pBiasedMeasure_zero]; simp only [hMem, ↓reduceIte, sub_self]
      exact hMeanNonneg
    · have hμ0 : μ ∅ = 0 := le_antisymm (le_of_not_gt h0) (hμ.2.1 ∅)
      have hMeanGe1 : 1 ≤ ∑ A : Finset α, μ A * (#A : ℝ) := by
        rw [← hμ.2.2.1]; refine Finset.sum_le_sum fun A _ ↦ ?_
        by_cases hAE : A = ∅
        · subst hAE; simp [hμ0]
        · have hC : (1 : ℝ) ≤ (#A : ℝ) := by
            exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hAE).card_pos
          simpa using mul_le_mul_of_nonneg_left hC (hμ.2.1 A)
      linarith [BooleanFunction.pBiasedMeasure_nonneg ⟨le_rfl, zero_le_one⟩
        {W : Finset α | ∃ A, 0 < μ A ∧ A ⊆ W}]
  | s + 1, μ, hμ => by
    set L₁ : ℝ := Real.logb 2 (r * p₀)
    have hL₁_pos : 0 < L₁ := by linarith
    have hMeanNonneg : 0 ≤ ∑ A : Finset α, μ A * (#A : ℝ) :=
      Finset.sum_nonneg fun A _ ↦ mul_nonneg (hμ.2.1 A) (Nat.cast_nonneg _)
    by_cases h0 : 0 < μ ∅
    · have hUniv : {W : Finset α | ∃ A, 0 < μ A ∧ A ⊆ W} = Set.univ :=
        Set.eq_univ_of_forall fun W ↦ ⟨∅, h0, Finset.empty_subset W⟩
      rw [hUniv, BooleanFunction.pBiasedMeasure_univ, sub_self]; positivity
    · have hμ0 : μ ∅ = 0 := le_antisymm (le_of_not_gt h0) (hμ.2.1 ∅)
      set ps : ℝ := 1 - (1 - p₀) ^ s
      set ℰ : Set (Finset α) := {W : Finset α | ∃ A, 0 < μ A ∧ A ⊆ W}
      have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
      have hpsIcc : ps ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])),
          sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp₀.2) s)⟩
      have hCoupl : 1 - BooleanFunction.pBiasedMeasure (1 - (1 - p₀) ^ (s + 1)) ℰ =
          ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
            (1 - BooleanFunction.pBiasedMeasure ps {U : Finset α | W ∪ U ∈ ℰ}) := by
        have hP : 1 - (1 - p₀) ^ (s + 1) = p₀ + ps - p₀ * ps := by
          dsimp only [ps]; rw [pow_succ]; ring
        symm
        calc ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
              (1 - BooleanFunction.pBiasedMeasure ps {U : Finset α | W ∪ U ∈ ℰ})
            = (∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W) -
              ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
                BooleanFunction.pBiasedMeasure ps {U : Finset α | W ∪ U ∈ ℰ} := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          _ = 1 - BooleanFunction.pBiasedMeasure (1 - (1 - p₀) ^ (s + 1)) ℰ := by
              rw [BooleanFunction.sum_pBiasedWeight_eq_one,
                ← BooleanFunction.pBiasedMeasure_union_coupling p₀ ps ℰ, hP]
      rw [hCoupl]
      have hStepW : ∀ W : Finset α,
          1 - BooleanFunction.pBiasedMeasure ps {U : Finset α | W ∪ U ∈ ℰ} ≤
            (4 / L₁) ^ s * (∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ)) := fun W ↦ by
        have hMono := BooleanFunction.pBiasedMeasure_mono hpsIcc (subset_upper_of_pushDist hμ.2.1 W)
        have hIH := pBiased_miss_le_mean_card hp₀ hL₁ s (isRSpreadDist_pushDist hμ W)
        rw [sum_pushDist_mul_card] at hIH; linarith
      calc ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
            (1 - BooleanFunction.pBiasedMeasure ps {U : Finset α | W ∪ U ∈ ℰ})
          ≤ ∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
              ((4 / L₁) ^ s * (∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ))) :=
            Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (hStepW W)
              (BooleanFunction.pBiasedWeight_nonneg hp₀Icc W)
        _ = (4 / L₁) ^ s * (∑ W : Finset α, BooleanFunction.pBiasedWeight p₀ W *
              (∑ A : Finset α, μ A * (#(minFrag μ W A) : ℝ))) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun W _ ↦ by ring
        _ ≤ (4 / L₁) ^ s * ((4 / L₁) * (∑ A : Finset α, μ A * (#A : ℝ))) :=
            mul_le_mul_of_nonneg_left (expected_minFrag_le hμ hμ0 hp₀ hL₁) (by positivity)
        _ = (4 / L₁) ^ (s + 1) * (∑ A : Finset α, μ A * (#A : ℝ)) := by rw [pow_succ]; ring

private lemma one_sub_pow_le_nat_mul_of_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    1 - (1 - p) ^ s ≤ (s : ℝ) * p := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hPow : (1 - p) ^ s ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast; rw [pow_succ]; nlinarith [hp.1]

/-- **Tao's spread lemma (real round parameter)**: if `ℱ` is a nonempty `r`-spread family of
subsets of a finite ground type `α` of size at most `k` (`1 ≤ r`, `1 ≤ k`), and `1 ≤ m`, `0 < δ`,
`m * δ ≤ 1`, and `1 < r * δ`, then an `(m * δ)`-random subset `W` contains a member of `ℱ` with
probability at least `1 - (5 / log₂(r * δ)) ^ m * k`. -/
theorem tao_spread_lemma {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {r m δ : ℝ} {ℱ : Finset (Finset α)}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ) (hmδ : m * δ ≤ 1)
    (hrδ : 1 < r * δ) (hℱne : ℱ.Nonempty) (hℱcard : ∀ F ∈ ℱ, #F ≤ k)
    (hℱsp : IsSpread r ℱ) :
    1 - (5 / Real.logb 2 (r * δ)) ^ m * (k : ℝ) ≤
      BooleanFunction.pBiasedMeasure (m * δ) {W : Finset α | ∃ F ∈ ℱ, F ⊆ W} := by
  set L : ℝ := Real.logb 2 (r * δ)
  set ℰ : Set (Finset α) := {W : Finset α | ∃ F ∈ ℱ, F ⊆ W}
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_pos : 0 < L := Real.logb_pos one_lt_two hrδ
  have hmδ_Icc : m * δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hmδ⟩
  by_cases hL5 : L ≤ 5
  · have hProdGe1 : 1 ≤ (5 / L) ^ m * (k : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ((one_le_div hL_pos).mpr hL5) (by linarith))
        hk_ge1
    linarith [BooleanFunction.pBiasedMeasure_nonneg hmδ_Icc ℰ]
  · have h5_lt_L : 5 < L := lt_of_not_ge hL5
    set s : ℕ := Nat.ceil m
    have hs_ge_m : m ≤ (s : ℝ) := Nat.le_ceil m
    have hs_ge1_real : (1 : ℝ) ≤ (s : ℝ) := hm.trans hs_ge_m
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hs_le_2m : (s : ℝ) ≤ 2 * m := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ m)]
    set p₀ : ℝ := m * δ / (s : ℝ)
    have hp₀_pos : 0 < p₀ := by dsimp only [p₀]; positivity
    have hp₀_le1 : p₀ ≤ 1 := by
      dsimp only [p₀]; exact (div_le_one hs_pos).mpr (hmδ.trans hs_ge1_real)
    have hp₀Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp₀_pos, hp₀_le1⟩
    have hHalfδ_le_p₀ : δ / 2 ≤ p₀ := by
      dsimp only [p₀]; rw [div_le_div_iff₀ zero_lt_two hs_pos]; nlinarith
    set L₁ : ℝ := Real.logb 2 (r * p₀)
    have hL₁_ge : L - 1 ≤ L₁ := by
      have hrHalf_le : r * δ / 2 ≤ r * p₀ := by
        calc r * δ / 2 = r * (δ / 2) := by ring
          _ ≤ r * p₀ := mul_le_mul_of_nonneg_left hHalfδ_le_p₀ hr_pos.le
      have hrδ_pos : 0 < r * δ := by linarith
      have hLogSub : Real.logb 2 (r * δ / 2) = L - 1 := by
        dsimp only [L]
        rw [Real.logb_div hrδ_pos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
      rw [← hLogSub]; dsimp only [L₁]
      rw [← Real.log_div_log, ← Real.log_div_log]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hrHalf_le) (Real.log_pos one_lt_two).le
    have h4_lt_L₁ : 4 < L₁ := by linarith
    have hL₁_pos : 0 < L₁ := by linarith
    let μ₀ : Finset α → ℝ := fun A ↦ if A ∈ ℱ then (#ℱ : ℝ)⁻¹ else 0
    have hℱcard_pos : (0 : ℝ) < (#ℱ : ℝ) := by exact_mod_cast hℱne.card_pos
    have hμ₀_dist : IsRSpreadDist r μ₀ := by
      refine ⟨hr_pos, fun A ↦ by dsimp only [μ₀]; split_ifs <;> positivity, ?_, fun X ↦ ?_⟩
      · dsimp only [μ₀]
        rw [← Finset.sum_filter, show (Finset.univ : Finset (Finset α)).filter (· ∈ ℱ) = ℱ by
          ext A; simp, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hℱcard_pos.ne']
      · dsimp only [μ₀]
        have hFiltEq : ((Finset.univ : Finset (Finset α)).filter (fun A ↦ X ⊆ A)).filter
            (· ∈ ℱ) = ℱ.starAt X := by
          ext A; simp [Finset.mem_starAt, and_comm]
        rw [← Finset.sum_filter, hFiltEq, Finset.sum_const, nsmul_eq_mul]
        calc (#(ℱ.starAt X) : ℝ) * (#ℱ : ℝ)⁻¹
            ≤ (r⁻¹ ^ #X * (#ℱ : ℝ)) * (#ℱ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (hℱsp.2 X) (inv_nonneg.mpr hℱcard_pos.le)
          _ = r⁻¹ ^ #X := by rw [mul_assoc, mul_inv_cancel₀ hℱcard_pos.ne', mul_one]
    have hMeanLe : ∑ A : Finset α, μ₀ A * (#A : ℝ) ≤ (k : ℝ) := by
      calc ∑ A : Finset α, μ₀ A * (#A : ℝ)
          ≤ ∑ A : Finset α, μ₀ A * (k : ℝ) := by
            refine Finset.sum_le_sum fun A _ ↦ ?_
            by_cases hA : A ∈ ℱ
            · have hC : (#A : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℱcard A hA
              dsimp only [μ₀]
              simp only [hA, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hℱcard_pos.le)
            · simp [μ₀, hA]
        _ = (∑ A : Finset α, μ₀ A) * (k : ℝ) := (Finset.sum_mul ..).symm
        _ = (k : ℝ) := by rw [hμ₀_dist.2.2.1, one_mul]
    have hSetEq : {W : Finset α | ∃ A, 0 < μ₀ A ∧ A ⊆ W} = ℰ := by
      ext W
      simp only [Set.mem_ofPred_eq, ℰ]
      refine ⟨fun ⟨A, hPos, hAW⟩ ↦ ?_, fun ⟨F, hF, hFW⟩ ↦ ?_⟩
      · by_cases hA : A ∈ ℱ
        · exact ⟨A, hA, hAW⟩
        · simp [μ₀, hA] at hPos
      · refine ⟨F, ?_, hFW⟩
        simp [μ₀, hF, hℱcard_pos]
    have hInd := pBiased_miss_le_mean_card hp₀Ioc h4_lt_L₁ s hμ₀_dist
    rw [hSetEq] at hInd
    have hRatioLe : 4 / L₁ ≤ 5 / L := by
      rw [div_le_div_iff₀ hL₁_pos hL_pos]
      linarith
    have h5L_lt1 : 5 / L < 1 := (div_lt_one hL_pos).mpr h5_lt_L
    have hPowBound : (4 / L₁) ^ s ≤ (5 / L) ^ m := by
      calc (4 / L₁) ^ s
          ≤ (5 / L) ^ s := pow_le_pow_left₀ (by positivity) hRatioLe s
        _ = (5 / L) ^ (s : ℝ) := (Real.rpow_natCast (5 / L) s).symm
        _ ≤ (5 / L) ^ m :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) h5L_lt1.le hs_ge_m
    set ps : ℝ := 1 - (1 - p₀) ^ s
    have hpsIcc : ps ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₀_le1) (by linarith [hp₀_pos])),
        sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp₀_le1) s)⟩
    have hps_le_mδ : ps ≤ m * δ := by
      calc ps ≤ (s : ℝ) * p₀ := one_sub_pow_le_nat_mul_of_Icc ⟨hp₀_pos.le, hp₀_le1⟩ s
        _ = m * δ := by dsimp only [p₀]; exact mul_div_cancel₀ (m * δ) hs_pos.ne'
    have hUp : IsUpperSet ℰ := fun _ _ hSub ⟨F, hF, hFW⟩ ↦ ⟨F, hF, hFW.trans hSub⟩
    have hMono := BooleanFunction.monotoneOn_pBiasedMeasure hUp hpsIcc hmδ_Icc hps_le_mδ
    have hProdLe : (4 / L₁) ^ s * (∑ A : Finset α, μ₀ A * (#A : ℝ)) ≤ (5 / L) ^ m * (k : ℝ) :=
      mul_le_mul hPowBound hMeanLe
        (Finset.sum_nonneg fun A _ ↦ mul_nonneg (hμ₀_dist.2.1 A) (Nat.cast_nonneg _))
        (by positivity)
    linarith

/-- **Tao's spread lemma (integer round parameter)**: specialization of `tao_spread_lemma` to a
positive integer round count `1 ≤ m`. -/
theorem tao_spread_lemma_nat {α : Type*} [Fintype α] [DecidableEq α]
    {k m : ℕ} {r δ : ℝ} {ℱ : Finset (Finset α)}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1)
    (hrδ : 1 < r * δ) (hℱne : ℱ.Nonempty) (hℱcard : ∀ F ∈ ℱ, #F ≤ k)
    (hℱsp : IsSpread r ℱ) :
    1 - (5 / Real.logb 2 (r * δ)) ^ m * (k : ℝ) ≤
      BooleanFunction.pBiasedMeasure ((m : ℝ) * δ) {W : Finset α | ∃ F ∈ ℱ, F ⊆ W} := by
  rw [← Real.rpow_natCast (5 / Real.logb 2 (r * δ)) m]
  exact tao_spread_lemma hr hk (by exact_mod_cast hm) hδ hmδ hrδ hℱne hℱcard hℱsp

end TaoSpreadProof

/-! ### 3. Random Two-Coloring Disjointness and Parameter-Domain Sharpness -/

section DisjointnessAndSharpness

/-- If `𝒢` is a nonempty `r`-spread family of sets of size at most `k` (`1 ≤ k`) on a finite
ground type with `2 ^ 11 * log₂(2k) < r`, then a `(1 / 2)`-random subset contains a member of `𝒢`
with probability strictly greater than `1 / 2`. -/
theorem half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven
    {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {r : ℝ} {𝒢 : Finset (Finset α)}
    (hk : 1 ≤ k) (h𝒢ne : 𝒢.Nonempty) (hsz : ∀ A ∈ 𝒢, #A ≤ k)
    (hsp : IsSpread r 𝒢) (hr : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) < r) :
    (1 / 2 : ℝ) < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) {W : Finset α | ∃ A ∈ 𝒢, A ⊆ W} := by
  set m : ℝ := Real.logb 2 (2 * (k : ℝ))
  set δ : ℝ := (2 * m)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_ge2 : (2 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm_ge1 : 1 ≤ m := by
    dsimp only [m]
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    simpa using h2k_ge2
  have hm_pos : 0 < m := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hmδ_eq : m * δ = 1 / 2 := by
    dsimp only [δ]
    field_simp
  have hr_ge1 : 1 ≤ r := by
    have h2pow : (2048 : ℝ) ≤ (2 : ℝ) ^ 11 * m := by nlinarith
    linarith
  have hrδ_gt : (2 : ℝ) ^ 10 < r * δ := by
    dsimp only [δ]
    rw [lt_mul_inv_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 10 * (2 * m) = (2 : ℝ) ^ 11 * m := by ring
      _ < r := hr
  have hrδ_gt1 : 1 < r * δ := by
    have : (1 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    linarith
  have hTao := tao_spread_lemma hr_ge1 hk hm_ge1 hδ_pos (by linarith [hmδ_eq]) hrδ_gt1 h𝒢ne hsz hsp
  rw [hmδ_eq] at hTao
  have hLogGt10 : 10 < Real.logb 2 (r * δ) := by
    have h10 : Real.logb 2 ((2 : ℝ) ^ (10 : ℕ)) = 10 := by
      rw [← Real.rpow_natCast 2 10, Real.logb_rpow zero_lt_two (by norm_num)]
      norm_num
    rw [← h10, Real.logb, Real.logb]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by positivity) hrδ_gt) (Real.log_pos one_lt_two)
  have hRatioLtHalf : 5 / Real.logb 2 (r * δ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  have hPowLt : (5 / Real.logb 2 (r * δ)) ^ m < (1 / 2 : ℝ) ^ m :=
    Real.rpow_lt_rpow (by positivity) hRatioLtHalf hm_pos
  have hHalfPow : (1 / 2 : ℝ) ^ m = (2 * (k : ℝ))⁻¹ := by
    rw [one_div, Real.inv_rpow zero_le_two,
      Real.rpow_logb zero_lt_two (by norm_num) (by linarith : 0 < 2 * (k : ℝ))]
  have hErrLtHalf : (5 / Real.logb 2 (r * δ)) ^ m * (k : ℝ) < 1 / 2 := by
    calc (5 / Real.logb 2 (r * δ)) ^ m * (k : ℝ)
        < (1 / 2 : ℝ) ^ m * (k : ℝ) := mul_lt_mul_of_pos_right hPowLt hk_pos
      _ = (2 * (k : ℝ))⁻¹ * (k : ℝ) := by rw [hHalfPow]
      _ = 1 / 2 := by field_simp
  linarith

private noncomputable def liftSub {α : Type*} (U D : Finset α) : Finset {x // x ∈ U} :=
  D.preimage (Function.Embedding.subtype (· ∈ U)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma map_liftSub {α : Type*} {U D : Finset α} (hD : D ⊆ U) :
    (liftSub U D).map (Function.Embedding.subtype (· ∈ U)) = D := by
  ext x
  simp only [liftSub, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hD hx, hx⟩⟩

/-- If `𝒢₁` and `𝒢₂` are nonempty `r₁`-spread and `r₂`-spread families of finite sets of
cardinality at most `k` (`1 ≤ k`) with `2 ^ 11 * log₂(2k) < r₁` and `2 ^ 11 * log₂(2k) < r₂`,
then there exist `A ∈ 𝒢₁` and `B ∈ 𝒢₂` that are disjoint. -/
theorem exists_disjoint_of_isSpread_gt_two_pow_eleven {α : Type*} [DecidableEq α]
    {k : ℕ} {r₁ r₂ : ℝ} {𝒢₁ 𝒢₂ : Finset (Finset α)}
    (hk : 1 ≤ k) (h𝒢₁ne : 𝒢₁.Nonempty) (h𝒢₂ne : 𝒢₂.Nonempty)
    (hsz₁ : ∀ A ∈ 𝒢₁, #A ≤ k) (hsz₂ : ∀ B ∈ 𝒢₂, #B ≤ k)
    (hsp₁ : IsSpread r₁ 𝒢₁) (hsp₂ : IsSpread r₂ 𝒢₂)
    (hr₁ : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) < r₁)
    (hr₂ : (2 : ℝ) ^ 11 * Real.logb 2 (2 * (k : ℝ)) < r₂) :
    ∃ A ∈ 𝒢₁, ∃ B ∈ 𝒢₂, Disjoint A B := by
  let U : Finset α := (𝒢₁ ∪ 𝒢₂).biUnion id
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  have hLiftSp : ∀ {r : ℝ} {𝒢 : Finset (Finset α)}, IsSpread r 𝒢 → (∀ A ∈ 𝒢, A ⊆ U) →
      IsSpread r (𝒢.image (liftSub U)) := fun {r 𝒢} h𝒢 hU ↦ by
    have hInj : Set.InjOn (liftSub U) ↑𝒢 := fun A hA B hB hEq ↦ by
      rw [← map_liftSub (hU A (Finset.mem_coe.mp hA)),
        ← map_liftSub (hU B (Finset.mem_coe.mp hB)), hEq]
    refine ⟨h𝒢.1, fun X ↦ ?_⟩
    have hStar : #((𝒢.image (liftSub U)).starAt X) = #(𝒢.starAt (X.map emb)) := by
      refine Finset.card_nbij' (·.map emb) (liftSub U) ?_ ?_ ?_ ?_
      · intro P hP
        obtain ⟨hPm, hXP⟩ := Finset.mem_starAt.mp (Finset.mem_coe.mp hP)
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hPm
        dsimp only
        rw [map_liftSub (hU A hA)]
        exact Finset.mem_coe.mpr (Finset.mem_starAt.mpr
          ⟨hA, map_liftSub (hU A hA) ▸ Finset.map_subset_map.mpr hXP⟩)
      · intro A hA
        obtain ⟨hA𝒢, hXA⟩ := Finset.mem_starAt.mp (Finset.mem_coe.mp hA)
        exact Finset.mem_coe.mpr (Finset.mem_starAt.mpr
          ⟨Finset.mem_image_of_mem (liftSub U) hA𝒢,
            fun x hx ↦ Finset.mem_preimage.mpr (hXA (Finset.mem_map_of_mem emb hx))⟩)
      · intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_starAt.mp (Finset.mem_coe.mp hP)).1
        dsimp only
        rw [map_liftSub (hU A hA)]
      · intro A hA
        exact map_liftSub (hU A (Finset.mem_starAt.mp (Finset.mem_coe.mp hA)).1)
    rw [Finset.card_image_of_injOn hInj, hStar, ← Finset.card_map emb]
    exact h𝒢.2 (X.map emb)
  have hU₁ : ∀ A ∈ 𝒢₁, A ⊆ U := fun A hA _x hx ↦
    Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left 𝒢₂ hA, hx⟩
  have hU₂ : ∀ B ∈ 𝒢₂, B ⊆ U := fun B hB _x hx ↦
    Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_right 𝒢₁ hB, hx⟩
  let 𝒢₁' := 𝒢₁.image (liftSub U)
  let 𝒢₂' := 𝒢₂.image (liftSub U)
  have h1 := half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven hk
    (h𝒢₁ne.image (liftSub U))
    (fun _A' hA' ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      rw [← Finset.card_map emb, map_liftSub (hU₁ A hA)]
      exact hsz₁ A hA)
    (hLiftSp hsp₁ hU₁) hr₁
  have h2 := half_lt_pBiasedMeasure_half_of_isSpread_gt_two_pow_eleven hk
    (h𝒢₂ne.image (liftSub U))
    (fun _B' hB' ↦ by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      rw [← Finset.card_map emb, map_liftSub (hU₂ B hB)]
      exact hsz₂ B hB)
    (hLiftSp hsp₂ hU₂) hr₂
  set ℰ₁ : Set (Finset {x // x ∈ U}) := {W | ∃ A' ∈ 𝒢₁', A' ⊆ W}
  set ℰ₂ : Set (Finset {x // x ∈ U}) := {W | ∃ B' ∈ 𝒢₂', B' ⊆ W}
  set ℰ₂c : Set (Finset {x // x ∈ U}) := {W | ∃ B' ∈ 𝒢₂', B' ⊆ Wᶜ}
  have h2c : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℰ₂c =
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℰ₂ := by
    classical
    rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
    refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun W ↦ ?_
    have hw : BooleanFunction.pBiasedWeight (1 / 2 : ℝ) W =
        BooleanFunction.pBiasedWeight (1 / 2 : ℝ) Wᶜ := by
      simp only [BooleanFunction.pBiasedWeight_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _)]
    change (if Wᶜ ∈ ℰ₂ then BooleanFunction.pBiasedWeight (1 / 2 : ℝ) W else 0) =
      if Wᶜ ∈ ℰ₂ then BooleanFunction.pBiasedWeight (1 / 2 : ℝ) Wᶜ else 0
    rw [hw]
  have hHalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInterPos : 0 < BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (ℰ₁ ∩ ℰ₂c) := by
    have hU := BooleanFunction.pBiasedMeasure_le_one hHalf (ℰ₁ ∪ ℰ₂c)
    have hIE := BooleanFunction.pBiasedMeasure_union_add_inter (1 / 2 : ℝ) ℰ₁ ℰ₂c
    linarith
  have hNe : (ℰ₁ ∩ ℰ₂c).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty.mp hEmp, BooleanFunction.pBiasedMeasure_empty] at hInterPos
    exact lt_irrefl _ hInterPos
  obtain ⟨W, ⟨A', hA', hA'W⟩, ⟨B', hB', hB'Wc⟩⟩ := hNe
  have hAB' : Disjoint A' B' := disjoint_compl_right.mono hA'W hB'Wc
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
  refine ⟨A, hA, B, hB, ?_⟩
  rw [← map_liftSub (hU₁ A hA), ← map_liftSub (hU₂ B hB)]
  exact Finset.disjoint_left.mpr fun _x hx₁ hx₂ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hx₂
    exact Finset.disjoint_left.mp hAB' ha (emb.injective hEq ▸ hb)

/-- Sharpness of the `1 < r * δ` hypothesis in `tao_spread_lemma`: on `Fin 2` with `r = 2`,
`k = 1`, `m = 1`, `δ = 1 / 4` (`r * δ = 1 / 2 ≤ 1`), and `ℱ = {{0}, {1}}`, all other hypotheses of
`tao_spread_lemma` hold, yet the `pBiasedMeasure (m * δ)` containment probability is strictly less
than `1 - (5 / log₂(r * δ)) ^ m * k = 6`. -/
theorem exists_counterexample_tao_spread_r_mul_delta_le_one :
    ∃ (r δ : ℝ) (k m : ℕ) (ℱ : Finset (Finset (Fin 2))),
      1 ≤ r ∧ 1 ≤ k ∧ 1 ≤ m ∧ 0 < δ ∧ (m : ℝ) * δ ≤ 1 ∧ r * δ ≤ 1 ∧
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, #F ≤ k) ∧ IsSpread r ℱ ∧
      BooleanFunction.pBiasedMeasure ((m : ℝ) * δ) {W : Finset (Fin 2) | ∃ F ∈ ℱ, F ⊆ W} <
        1 - (5 / Real.logb 2 (r * δ)) ^ m * (k : ℝ) := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
  refine ⟨2, 1 / 4, 1, 1, ℱ, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
    ⟨{0}, by decide⟩, ?_, ?_, ?_⟩
  · decide
  · have hNat : ∀ X : Finset (Fin 2), 2 ^ #X * #(ℱ.starAt X) ≤ #ℱ := by decide
    refine ⟨by norm_num, fun X ↦ ?_⟩
    have hCast : ((2 : ℝ) ^ #X) * (#(ℱ.starAt X) : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast hNat X
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ #X := by positivity
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ h2pos, mul_comm]
    exact hCast
  · have hMeasLe : BooleanFunction.pBiasedMeasure ((1 : ℕ) * (1 / 4 : ℝ))
        {W : Finset (Fin 2) | ∃ F ∈ ℱ, F ⊆ W} ≤ 1 :=
      BooleanFunction.pBiasedMeasure_le_one ⟨by norm_num, by norm_num⟩ _
    have hLog : Real.logb 2 (2 * (1 / 4 : ℝ)) = -1 := by
      rw [show (2 : ℝ) * (1 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb, Real.log_inv,
        neg_div, div_self (Real.log_pos one_lt_two).ne']
    rw [hLog]
    norm_num at hMeasLe ⊢
    linarith

end DisjointnessAndSharpness

end Papers.arxiv_2311_02246
