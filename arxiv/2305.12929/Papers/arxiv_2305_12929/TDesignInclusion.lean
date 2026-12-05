module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Moore–Penrose Inverses of `t`-Design Inclusion Incidence Matrices

Formalization of Section 4 ("`$t$-Design inclusion incidence matrices`", lines 216–246) of
Ali Azimi, R. B. Bapat, and Mohammad Farrokhi Derakhshandeh Ghouchan, *Moore-Penrose inverses of
incidence matrices*, `arXiv:2305.12929v1`.

Given a `t`-`(v, k, l)`-design `𝒟 : Finset (Finset V)` on a `v`-element point set `V`, Section 4
recalls the subdesign replication numbers
$$\lambda_s = l \frac{\binom{v - s}{t - s}}{\binom{k - s}{t - s}} \qquad (0 \le s \le t),$$
the total block count $b = \lambda_0 = l \binom{v}{t} / \binom{k}{t}$, the `s`-subset–block
inclusion incidence matrices $M_s$ indexed by `Johnson.Slice V s` and `𝒟`, and the Gram matrix
identity $M_1 M_1^T = (\lambda_1 - \lambda_2) I + \lambda_2 J$. Using the invertibility criterion
and explicit inverse formula for $x I + y J$, Proposition 4.1 establishes the closed-form matrix
and entrywise formulas for the Moore–Penrose pseudoinverse $M_1^+$ when $2 \le t \le k < v$.

## Main declarations

- `Papers.arxiv_2305_12929.tDesignLambda`, `Papers.arxiv_2305_12929.tDesignLambda_self`,
  `Papers.arxiv_2305_12929.tDesignLambda_mul_choose_eq`,
  `Papers.arxiv_2305_12929.cast_tDesignLambda`,
  `Papers.arxiv_2305_12929.isTDesign_tDesignLambda`,
  `Papers.arxiv_2305_12929.card_eq_tDesignLambda_zero`,
  `Papers.arxiv_2305_12929.tDesignLambda_two_mul_sub_one_real`: subdesign parameters $\lambda_s$,
  exact divisibility and field-division identities, subdesign reduction, block count $b =
  \lambda_0$,
  and the parameter relation $\lambda_2 (v - 1) = \lambda_1 (k - 1)$.
- `Papers.arxiv_2305_12929.tDesignIncidenceMatrix`,
  `Papers.arxiv_2305_12929.singletonSliceEquiv`,
  `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_submatrix`,
  `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_eq_submatrix`: the `s`-subset–block `0`-`1`
  inclusion incidence matrix $M_s$ and canonical reindexing equivalence between $M_1$ on
  `Johnson.Slice V 1` and `Configuration.incidenceMatrix` on `V`.
- `Papers.arxiv_2305_12929.isUnit_smul_one_add_smul_ones_iff`,
  `Papers.arxiv_2305_12929.inv_smul_one_add_smul_ones`: invertibility criterion and explicit
  inverse formula for rank-one perturbations $x I + y J$.
- `Papers.arxiv_2305_12929.tDesign_incidenceMatrix_mul_transpose`,
  `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_mul_transpose`,
  `Papers.arxiv_2305_12929.isUnit_tDesignGramMatrix`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_tDesign_pointIncidenceMatrix`,
  `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix`,
  `Papers.arxiv_2305_12929.isMoorePenroseInverse_tDesignIncidenceMatrix_one`,
  `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one`,
  `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_apply`,
  `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_apply`: Gram matrix identity
  $M_1 M_1^T = (\lambda_1 - \lambda_2) I + \lambda_2 J$, nonsingularity of the Gram matrix for
  incomplete designs ($2 \le t \le k < v$), Moore–Penrose inverse certificates over general
  characteristic-zero fields with trivial star, and matrix/entrywise pseudoinverse formulas over
  star-ordered fields and `ℝ`.
- `Papers.arxiv_2305_12929.counterexample_complete_tDesign_pinv`: boundary counterexample at
  $k = v$ on `Fin 3` showing that for the complete `2`-`(3, 3, 1)`-design `{univ}`,
  $(\lambda_1 - \lambda_2) I + \lambda_2 J = J$ is singular and
  $(M_1^+)_{B, 0} = 1 / 3 \ne 1 / \lambda_1$.
- `Papers.arxiv_2305_12929.witness_two_four_two_one_tDesign_pinv`,
  `Papers.arxiv_2305_12929.witness_three_five_three_one_tDesign_pinv`: concrete rectangular
  witnesses on `Fin 4` (`2-(4, 2, 1)`, $4 \times 6$) and `Fin 5` (`3-(5, 3, 1)`, $5 \times 10$).

## Source correspondence

- `main.tex` (`arXiv:2305.12929v1`, Section 4, lines 216–246):
  - Lines 217–220 (subdesign parameters $\lambda_s$, block count $b$, inclusion incidence matrix
    $M_s$, and Gram identity $M_1 M_1^T = (\lambda_1 - \lambda_2) I + \lambda_2 J$):
    `Papers.arxiv_2305_12929.tDesignLambda`,
    `Papers.arxiv_2305_12929.tDesignLambda_mul_choose_eq`,
    `Papers.arxiv_2305_12929.cast_tDesignLambda`,
    `Papers.arxiv_2305_12929.isTDesign_tDesignLambda`,
    `Papers.arxiv_2305_12929.card_eq_tDesignLambda_zero`,
    `Papers.arxiv_2305_12929.tDesignLambda_two_mul_sub_one_real`,
    `Papers.arxiv_2305_12929.tDesignIncidenceMatrix`,
    `Papers.arxiv_2305_12929.singletonSliceEquiv`,
    `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_submatrix`,
    `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_eq_submatrix`,
    `Papers.arxiv_2305_12929.tDesign_incidenceMatrix_mul_transpose`,
    `Papers.arxiv_2305_12929.tDesignIncidenceMatrix_one_mul_transpose`.
  - Lines 229–231 (Bapat, *Graphs and Matrices*, Lemma 4.4 on $x I + y J$):
    `Papers.arxiv_2305_12929.isUnit_smul_one_add_smul_ones_of_unit`,
    `Papers.arxiv_2305_12929.isUnit_smul_one_add_smul_ones_iff`,
    `Papers.arxiv_2305_12929.inv_smul_one_add_smul_ones`.
  - Proposition 4.1, lines 221–243 ($M_1^+ = M_1^T ((\lambda_1 - \lambda_2) I + \lambda_2 J)^{-1}$
    and entrywise values $1 / \lambda_1$ vs $-(1 / \lambda_1)(k - 1)/(v - k)$):
    `Papers.arxiv_2305_12929.isUnit_tDesignGramMatrix_of_field`,
    `Papers.arxiv_2305_12929.isUnit_tDesignGramMatrix`,
    `Papers.arxiv_2305_12929.isMoorePenroseInverse_tDesign_pointIncidenceMatrix`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_of_field`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix`,
    `Papers.arxiv_2305_12929.isMoorePenroseInverse_tDesignIncidenceMatrix_one`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_of_field`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_of_field_apply`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_apply`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_apply_of_mem`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_apply_of_notMem`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_of_field_apply`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_apply`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_apply_of_subset`,
    `Papers.arxiv_2305_12929.pinv_tDesignIncidenceMatrix_one_apply_of_not_subset`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_fin`,
    `Papers.arxiv_2305_12929.pinv_tDesign_pointIncidenceMatrix_fin_apply`.

## Formalization Notes

- **Incompleteness hypothesis $k < v$ in Proposition 4.1 (`arXiv:2305.12929v1`, lines 217–227)**:
  Section 4 introduces a $t$-$(v, k, \lambda)$ design without explicitly excluding complete blocks
  $k = v$ (in standard design theory, "incomplete" block designs satisfy $k < v$, and the off-block
  denominator $v - k$ in line 225 vanishes at $k = v$). When $k = v$, every point lies in every
  block (so $u \notin B$ is empty), $\lambda_1 = \lambda_2 = \lambda$, the Gram matrix
  $X = (\lambda_1 - \lambda_2) I + \lambda_2 J = \lambda J$ is singular for $v \ge 2$, and for
  $u \in B$ the Moore–Penrose pseudoinverse entry is $1 / (v \lambda)$ rather than $1 / \lambda_1$.
  This boundary discrepancy is witnessed in
  `Papers.arxiv_2305_12929.counterexample_complete_tDesign_pinv` on the `2`-`(3, 3, 1)`-design
  `{Finset.univ}` on `Fin 3`, and Proposition 4.1 is proved under the sharp parameter bounds
  `2 ≤ t`, `t ≤ k`, and `k < v` (with `0 < l` built into `Finset.IsTDesign`).
- **Display typo in the proof of Proposition 4.1 (`arXiv:2305.12929v1`, line 239)**: the denominator
  in the intermediate $u \in B$ display reads $(\lambda_1 - \lambda_2 + b \lambda_2)$ in place of
  $(\lambda_1 - \lambda_2 + v \lambda_2)$ (compare line 234); line 240 already evaluates the term
  using $v \lambda_2$.
-/

@[expose] public section

namespace Papers.arxiv_2305_12929

open Finset
open scoped Matrix

/-! ### Subdesign parameters $\lambda_s$ and $s$-subset inclusion incidence matrices $M_s$ -/

section TDesignLambda

/-- The subdesign replication parameter $\lambda_s = l \binom{v - s}{t - s} / \binom{k - s}{t - s}$
associated with reducing a `t`-`(v, k, l)`-design to strength `s`. -/
def tDesignLambda (s t v k l : ℕ) : ℕ :=
  l * (v - s).choose (t - s) / (k - s).choose (t - s)

/-- Definitional unfolding of `tDesignLambda`. -/
lemma tDesignLambda_def (s t v k l : ℕ) :
    tDesignLambda s t v k l = l * (v - s).choose (t - s) / (k - s).choose (t - s) := rfl

/-- At `s = t`, `tDesignLambda t t v k l` equals `l`. -/
@[simp, grind =]
lemma tDesignLambda_self (t v k l : ℕ) : tDesignLambda t t v k l = l := by
  simp [tDesignLambda_def]

variable {V : Type*} [Fintype V]

/-- Exact divisibility `(k - s).choose (t - s) ∣ l * (v - s).choose (t - s)` for any
`t`-`(v, k, l)`-design when `s ≤ t` and `t ≤ v`. -/
theorem choose_dvd_mul_choose_of_le {s t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) :=
  h𝒟.choose_dvd_mul_choose hst (hst.trans htv)

/-- Exact multiplication law `tDesignLambda s t v k l * (k - s).choose (t - s) =
l * (v - s).choose (t - s)` for any `t`-`(v, k, l)`-design when `s ≤ t` and `t ≤ v`. -/
theorem tDesignLambda_mul_choose_eq {s t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    tDesignLambda s t v k l * (k - s).choose (t - s) = l * (v - s).choose (t - s) := by
  rw [tDesignLambda_def]
  exact Nat.div_mul_cancel (choose_dvd_mul_choose_of_le h𝒟 hst htv)

/-- Over any field `K` of characteristic zero, `tDesignLambda s t v k l` for a
`t`-`(v, k, l)`-design with `s ≤ t` and `t ≤ v` equals the exact field quotient
`(l : K) * ((v - s).choose (t - s) : K) / ((k - s).choose (t - s) : K)`. -/
theorem cast_tDesignLambda {K : Type*} [Field K] [CharZero K] {s t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    (tDesignLambda s t v k l : K) =
      (l : K) * ((v - s).choose (t - s) : K) / ((k - s).choose (t - s) : K) := by
  obtain ⟨htk, -⟩ := h𝒟.le_of_isTDesign htv
  have hpos : 0 < (k - s).choose (t - s) := Nat.choose_pos (Nat.sub_le_sub_right htk s)
  have hne : ((k - s).choose (t - s) : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [eq_div_iff hne]
  exact_mod_cast tDesignLambda_mul_choose_eq h𝒟 hst htv

/-- Every `t`-`(v, k, l)`-design with `s ≤ t` and `t ≤ v` is an
`s`-`(v, k, tDesignLambda s t v k l)`-design. -/
theorem isTDesign_tDesignLambda {s t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    𝒟.IsTDesign s v k (tDesignLambda s t v k l) := by
  obtain ⟨htk, hkv⟩ := h𝒟.le_of_isTDesign htv
  rw [tDesignLambda_def]
  exact h𝒟.of_le hst htk hkv

/-- Every subdesign parameter `tDesignLambda s t v k l` (`s ≤ t ≤ v`) of a `t`-`(v, k, l)`-design
is strictly positive. -/
theorem tDesignLambda_pos {s t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    0 < tDesignLambda s t v k l :=
  (isTDesign_tDesignLambda h𝒟 hst htv).pos

/-- Every `t`-`(v, k, l)`-design with `2 ≤ t` and `t ≤ v` is a
`(v, k, tDesignLambda 2 t v k l)`-BIBD. -/
theorem isBIBD_tDesignLambda {t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    𝒟.IsBIBD v k (tDesignLambda 2 t v k l) :=
  isTDesign_tDesignLambda h𝒟 ht htv

/-- Total block count formula `#𝒟 = tDesignLambda 0 t v k l` (`= l * v.choose t / k.choose t`)
for any `t`-`(v, k, l)`-design with `t ≤ v`. -/
theorem card_eq_tDesignLambda_zero {t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (htv : t ≤ v) :
    #𝒟 = tDesignLambda 0 t v k l := by
  obtain ⟨htk, -⟩ := h𝒟.le_of_isTDesign htv
  simpa [tDesignLambda_def] using h𝒟.card_blocks_eq htk

/-- Natural-number parameter relation `tDesignLambda 2 t v k l * (v - 1) =
tDesignLambda 1 t v k l * (k - 1)` for any `t`-`(v, k, l)`-design with `2 ≤ t` and `t ≤ v`. -/
theorem tDesignLambda_two_mul_pred_eq {t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    tDesignLambda 2 t v k l * (v - 1) = tDesignLambda 1 t v k l * (k - 1) := by
  classical
  have h1 : 𝒟.IsTDesign 1 v k (tDesignLambda 1 t v k l) :=
    isTDesign_tDesignLambda h𝒟 (by omega) htv
  have h2 : 𝒟.IsBIBD v k (tDesignLambda 2 t v k l) := isBIBD_tDesignLambda h𝒟 ht htv
  have hcfg : Configuration.IsBlockDesign V 𝒟 k (tDesignLambda 2 t v k l) :=
    h2.configurationIsBlockDesign
  have hVpos : 0 < Fintype.card V := by
    have hcard := h𝒟.card_ground
    omega
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hVpos
  have hline : Configuration.lineCount 𝒟 p = tDesignLambda 1 t v k l := by
    rw [lineCount_blockSubtype_eq_card_filter]
    have hsub : 𝒟.filter (p ∈ ·) = 𝒟.filter ({p} ⊆ ·) := by ext β; simp
    rw [hsub]
    exact h1.card_filter_subset_eq (card_singleton p)
  have hmul :=
    Configuration.IsBlockDesign.lineCount_mul_pred_eq_fintypeCard
      (P := V) (L := 𝒟) (k := k) (m := tDesignLambda 2 t v k l) p
  rw [hline, h𝒟.card_ground, mul_comm (v - 1)] at hmul
  exact hmul.symm

/-- Ring-cast parameter relation `(tDesignLambda 2 t v k l : R) * ((v : R) - 1) =
(tDesignLambda 1 t v k l : R) * ((k : R) - 1)` for any `t`-`(v, k, l)`-design with `2 ≤ t` and
`t ≤ v`. -/
theorem cast_tDesignLambda_two_mul_sub_one (R : Type*) [Ring R] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    (tDesignLambda 2 t v k l : R) * ((v : R) - 1) =
      (tDesignLambda 1 t v k l : R) * ((k : R) - 1) := by
  obtain ⟨htk, -⟩ := h𝒟.le_of_isTDesign htv
  have hv1 : 1 ≤ v := by omega
  have hk1 : 1 ≤ k := by omega
  have hcast := congrArg (Nat.cast (R := R)) (tDesignLambda_two_mul_pred_eq h𝒟 ht htv)
  simpa only [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_sub hk1, Nat.cast_one] using hcast

/-- Real parameter relation `(tDesignLambda 2 t v k l : ℝ) * ((v : ℝ) - 1) =
(tDesignLambda 1 t v k l : ℝ) * ((k : ℝ) - 1)` for any `t`-`(v, k, l)`-design with `2 ≤ t` and
`t ≤ v`. -/
theorem tDesignLambda_two_mul_sub_one_real {t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    (tDesignLambda 2 t v k l : ℝ) * ((v : ℝ) - 1) =
      (tDesignLambda 1 t v k l : ℝ) * ((k : ℝ) - 1) :=
  cast_tDesignLambda_two_mul_sub_one ℝ h𝒟 ht htv

/-- In any incomplete `t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`), the `2`-subset
replication number is strictly smaller than the point replication number:
`tDesignLambda 2 t v k l < tDesignLambda 1 t v k l`. -/
theorem tDesignLambda_two_lt_one {t v k l : ℕ} {𝒟 : Finset (Finset V)}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k < v) :
    tDesignLambda 2 t v k l < tDesignLambda 1 t v k l := by
  have htv : t ≤ v := htk.trans hkv.le
  have hpos : 0 < tDesignLambda 2 t v k l := tDesignLambda_pos h𝒟 ht htv
  have hmul : tDesignLambda 2 t v k l * (k - 1) < tDesignLambda 1 t v k l * (k - 1) := by
    rw [← tDesignLambda_two_mul_pred_eq h𝒟 ht htv]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

end TDesignLambda

section TDesignIncidenceMatrix

/-- The `s`-subset–block `0`-`1` inclusion incidence matrix $M_s$ of a block family
`𝒟 : Finset (Finset V)` over `R`, with rows indexed by `Johnson.Slice V s` and columns indexed by
`𝒟`, having `(S, B)`-entry `1` if `S.1 ⊆ B.1` and `0` otherwise. -/
noncomputable def tDesignIncidenceMatrix (R : Type*) [Zero R] [One R] {V : Type*} (s : ℕ)
    (𝒟 : Finset (Finset V)) : Matrix (Johnson.Slice V s) 𝒟 R :=
  Matrix.of fun S B ↦ @ite R (S.1 ⊆ B.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `tDesignIncidenceMatrix`. -/
lemma tDesignIncidenceMatrix_def (R : Type*) [Zero R] [One R] {V : Type*} (s : ℕ)
    (𝒟 : Finset (Finset V)) :
    tDesignIncidenceMatrix R s 𝒟 =
      Matrix.of fun S B ↦ @ite R (S.1 ⊆ B.1) (Classical.propDecidable _) 1 0 := rfl

/-- When `S.1 ⊆ B.1`, the `(S, B)`-entry of `tDesignIncidenceMatrix R s 𝒟` is `1`. -/
@[simp, grind =]
lemma tDesignIncidenceMatrix_apply_of_subset {R : Type*} [Zero R] [One R] {V : Type*} {s : ℕ}
    {𝒟 : Finset (Finset V)} {S : Johnson.Slice V s} {B : 𝒟} (h : S.1 ⊆ B.1) :
    tDesignIncidenceMatrix R s 𝒟 S B = 1 := by
  simp [tDesignIncidenceMatrix_def, h]

/-- When `¬ S.1 ⊆ B.1`, the `(S, B)`-entry of `tDesignIncidenceMatrix R s 𝒟` is `0`. -/
@[simp, grind =]
lemma tDesignIncidenceMatrix_apply_of_not_subset {R : Type*} [Zero R] [One R] {V : Type*} {s : ℕ}
    {𝒟 : Finset (Finset V)} {S : Johnson.Slice V s} {B : 𝒟} (h : ¬ S.1 ⊆ B.1) :
    tDesignIncidenceMatrix R s 𝒟 S B = 0 := by
  simp [tDesignIncidenceMatrix_def, h]

/-- Entrywise `if`-formula for `tDesignIncidenceMatrix` given a decidable inclusion instance. -/
lemma tDesignIncidenceMatrix_apply {R : Type*} [Zero R] [One R] {V : Type*} (s : ℕ)
    (𝒟 : Finset (Finset V)) (S : Johnson.Slice V s) (B : 𝒟) [Decidable (S.1 ⊆ B.1)] :
    tDesignIncidenceMatrix R s 𝒟 S B = if S.1 ⊆ B.1 then 1 else 0 := by
  by_cases h : S.1 ⊆ B.1 <;> simp [h]

/-- Canonical equivalence between a type `V` and its singleton Johnson slice `Johnson.Slice V 1`
sending `u : V` to `{u}` and extracting the unique member in the inverse direction. -/
noncomputable def singletonSliceEquiv (V : Type*) : V ≃ Johnson.Slice V 1 where
  toFun u := ⟨{u}, card_singleton u⟩
  invFun S := (card_eq_one.mp S.2).choose
  left_inv u := singleton_injective (card_eq_one.mp (card_singleton u)).choose_spec.symm
  right_inv S := Subtype.ext (card_eq_one.mp S.2).choose_spec.symm

/-- Underlying `Finset` of `singletonSliceEquiv V u` is `{u}`. -/
@[simp, grind =]
lemma coe_singletonSliceEquiv {V : Type*} (u : V) :
    (singletonSliceEquiv V u : Finset V) = {u} := rfl

/-- Evaluating `singletonSliceEquiv V` on `u` yields `⟨{u}, card_singleton u⟩`. -/
lemma singletonSliceEquiv_apply {V : Type*} (u : V) :
    singletonSliceEquiv V u = ⟨{u}, card_singleton u⟩ := rfl

/-- Applying `(singletonSliceEquiv V).symm` to any singleton slice `⟨{u}, h⟩` recovers `u`. -/
@[simp, grind =]
lemma singletonSliceEquiv_symm_singleton {V : Type*} (u : V) (h : #({u} : Finset V) = 1) :
    (singletonSliceEquiv V).symm ⟨{u}, h⟩ = u := by
  have heq : (⟨{u}, h⟩ : Johnson.Slice V 1) = singletonSliceEquiv V u := Subtype.ext rfl
  rw [heq, Equiv.symm_apply_apply]

/-- For every `S : Johnson.Slice V 1`, the singleton `{(singletonSliceEquiv V).symm S}` equals
`S.1`. -/
@[simp, grind =]
lemma singleton_singletonSliceEquiv_symm {V : Type*} (S : Johnson.Slice V 1) :
    ({(singletonSliceEquiv V).symm S} : Finset V) = S.1 :=
  congrArg Subtype.val ((singletonSliceEquiv V).apply_symm_apply S)

/-- The extracted point `(singletonSliceEquiv V).symm S` belongs to `S.1`. -/
@[simp]
lemma singletonSliceEquiv_symm_mem {V : Type*} (S : Johnson.Slice V 1) :
    (singletonSliceEquiv V).symm S ∈ S.1 := by
  rw [← singleton_singletonSliceEquiv_symm S]
  exact mem_singleton_self _

/-- Inclusion of `S : Johnson.Slice V 1` in a `Finset` `A` is equivalent to membership of
`(singletonSliceEquiv V).symm S` in `A`. -/
lemma subset_iff_singletonSliceEquiv_symm_mem {V : Type*} (S : Johnson.Slice V 1) (A : Finset V) :
    S.1 ⊆ A ↔ (singletonSliceEquiv V).symm S ∈ A := by
  rw [← singleton_singletonSliceEquiv_symm S, singleton_subset_iff]

/-- Reindexing rows of `tDesignIncidenceMatrix R 1 𝒟` along `singletonSliceEquiv V` recovers the
point–block incidence matrix `Configuration.incidenceMatrix R V 𝒟`. -/
@[simp, grind =]
theorem tDesignIncidenceMatrix_one_submatrix (R : Type*) [Zero R] [One R] {V : Type*}
    (𝒟 : Finset (Finset V)) :
    (tDesignIncidenceMatrix R 1 𝒟).submatrix (singletonSliceEquiv V) id =
      Configuration.incidenceMatrix R V 𝒟 := by
  ext u B
  simp only [Matrix.submatrix_apply, id_eq]
  have hiff : (singletonSliceEquiv V u).1 ⊆ B.1 ↔ u ∈ B := by
    rw [coe_singletonSliceEquiv, singleton_subset_iff, mem_blockSubtype_iff]
  by_cases hu : u ∈ B
  · rw [tDesignIncidenceMatrix_apply_of_subset (hiff.mpr hu),
      Configuration.incidenceMatrix_apply_of_mem hu]
  · rw [tDesignIncidenceMatrix_apply_of_not_subset (mt hiff.mp hu),
      Configuration.incidenceMatrix_apply_of_notMem hu]

/-- `tDesignIncidenceMatrix R 1 𝒟` is `Configuration.incidenceMatrix R V 𝒟` reindexed along
`(singletonSliceEquiv V).symm`. -/
theorem tDesignIncidenceMatrix_one_eq_submatrix (R : Type*) [Zero R] [One R] {V : Type*}
    (𝒟 : Finset (Finset V)) :
    tDesignIncidenceMatrix R 1 𝒟 =
      (Configuration.incidenceMatrix R V 𝒟).submatrix (singletonSliceEquiv V).symm id := by
  rw [← tDesignIncidenceMatrix_one_submatrix R 𝒟]
  ext S B
  simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]

end TDesignIncidenceMatrix

/-! ### Invertibility and explicit inverse of $x I + y J$ -/

section RankOnePerturbation

private lemma allOnes_mul_allOnes {R V : Type*} [Semiring R] [Fintype V] :
    AssociationScheme.allOnes V R * AssociationScheme.allOnes V R =
      (Fintype.card V : R) • AssociationScheme.allOnes V R := by
  ext i j
  simp [Matrix.mul_apply, AssociationScheme.allOnes_apply]

private lemma smul_one_add_smul_ones_mul {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (x y a b : R) :
    (x • (1 : Matrix V V R) + y • AssociationScheme.allOnes V R) *
        (a • (1 : Matrix V V R) + b • AssociationScheme.allOnes V R) =
      (x * a) • (1 : Matrix V V R) +
        (x * b + y * a + (Fintype.card V : R) * y * b) • AssociationScheme.allOnes V R := by
  let J : Matrix V V R := AssociationScheme.allOnes V R
  have hJJ : J * J = (Fintype.card V : R) • J := allOnes_mul_allOnes
  change (x • (1 : Matrix V V R) + y • J) * (a • (1 : Matrix V V R) + b • J) =
    (x * a) • (1 : Matrix V V R) + (x * b + y * a + (Fintype.card V : R) * y * b) • J
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
  rw [← add_smul, add_assoc, ← add_smul]
  congr 1
  · rw [mul_comm]
  · congr 1
    ring

/-- Over a commutative ring `R`, if `x * (x + |V| * y)` is a unit in `R`, then the rank-one
perturbation `x • 1 + y • J` is an invertible matrix on `V`. -/
theorem isUnit_smul_one_add_smul_ones_of_unit {R V : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] {x y : R} (h : IsUnit (x * (x + (Fintype.card V : R) * y))) :
    IsUnit (x • (1 : Matrix V V R) + y • AssociationScheme.allOnes V R) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_cases hV : Nonempty V
  · rw [AssociationScheme.allOnes_def, Configuration.det_smul_one_add_smul_ones]
    rcases IsUnit.mul_iff.mp h with ⟨hx, hxny⟩
    exact hxny.mul (hx.pow _)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

/-- Over a commutative ring `R` on a nontrivial finite index type `V`, the matrix `x • 1 + y • J`
is invertible if and only if `x * (x + |V| * y)` is a unit in `R`. -/
theorem isUnit_smul_one_add_smul_ones_iff {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    [Nontrivial V] (x y : R) :
    IsUnit (x • (1 : Matrix V V R) + y • AssociationScheme.allOnes V R) ↔
      IsUnit (x * (x + (Fintype.card V : R) * y)) := by
  refine ⟨fun h ↦ ?_, isUnit_smul_one_add_smul_ones_of_unit⟩
  rw [Matrix.isUnit_iff_isUnit_det, AssociationScheme.allOnes_def,
    Configuration.det_smul_one_add_smul_ones, IsUnit.mul_iff] at h
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have hne : Fintype.card V - 1 ≠ 0 := by omega
  exact IsUnit.mul_iff.mpr ⟨(isUnit_pow_iff hne).mp h.2, h.1⟩

/-- Explicit inverse formula `(x • 1 + y • J)⁻¹ = (1 / x) • 1 - (y / (x * (x + |V| * y))) • J`
over a field `K` whenever `x * (x + |V| * y) ≠ 0`. -/
theorem inv_smul_one_add_smul_ones {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {x y : K}
    (hx : x * (x + (Fintype.card V : K) * y) ≠ 0) :
    (x • (1 : Matrix V V K) + y • AssociationScheme.allOnes V K)⁻¹ =
      (1 / x) • (1 : Matrix V V K) -
        (y / (x * (x + (Fintype.card V : K) * y))) • AssociationScheme.allOnes V K := by
  apply Matrix.inv_eq_right_inv
  have hx₀ : x ≠ 0 := left_ne_zero_of_mul hx
  rw [sub_eq_add_neg, ← neg_smul, smul_one_add_smul_ones_mul]
  have h1 : x * (1 / x) = 1 := mul_one_div_cancel hx₀
  have hdiv : 1 / x = (x + (Fintype.card V : K) * y) / (x * (x + (Fintype.card V : K) * y)) := by
    rw [div_eq_div_iff hx₀ hx]
    ring
  have h2 : x * -(y / (x * (x + (Fintype.card V : K) * y))) + y * (1 / x) +
      (Fintype.card V : K) * y * -(y / (x * (x + (Fintype.card V : K) * y))) = 0 := by
    rw [hdiv]
    ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

end RankOnePerturbation

/-! ### Gram matrix identity and Moore–Penrose inverse of $M_1$ -/

section GramAndPinv

/-- Point–block Gram matrix identity `N * Nᵀ = (λ₁ - λ₂) • 1 + λ₂ • J` over any ring `R` for a
`t`-`(v, k, l)`-design `𝒟` with `2 ≤ t` and `t ≤ v`. -/
theorem tDesign_incidenceMatrix_mul_transpose (R : Type*) [Ring R] {V : Type*} [Fintype V]
    [DecidableEq V] {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l)
    (ht : 2 ≤ t) (htv : t ≤ v) :
    Configuration.incidenceMatrix R V 𝒟 * (Configuration.incidenceMatrix R V 𝒟)ᵀ =
      ((tDesignLambda 1 t v k l : R) - (tDesignLambda 2 t v k l : R)) • (1 : Matrix V V R) +
        (tDesignLambda 2 t v k l : R) • AssociationScheme.allOnes V R := by
  have h1 : 𝒟.IsTDesign 1 v k (tDesignLambda 1 t v k l) :=
    isTDesign_tDesignLambda h𝒟 (by omega) htv
  have h2 : 𝒟.IsBIBD v k (tDesignLambda 2 t v k l) := isBIBD_tDesignLambda h𝒟 ht htv
  have hcfg : Configuration.IsBlockDesign V 𝒟 k (tDesignLambda 2 t v k l) :=
    h2.configurationIsBlockDesign
  have hreg : Configuration.IsPointRegular V 𝒟 (tDesignLambda 1 t v k l) :=
    { lineCount_eq := fun p ↦ by
        rw [lineCount_blockSubtype_eq_card_filter]
        have hsub : 𝒟.filter (p ∈ ·) = 𝒟.filter ({p} ⊆ ·) := by ext β; simp
        rw [hsub]
        exact h1.card_filter_subset_eq (card_singleton p) }
  exact Configuration.incidenceMatrix_mul_transpose_eq R V 𝒟

/-- Singleton-slice Gram matrix identity `M₁ * M₁ᵀ = (λ₁ - λ₂) • 1 + λ₂ • J` over any ring `R`
for `tDesignIncidenceMatrix R 1 𝒟` of a `t`-`(v, k, l)`-design `𝒟` with `2 ≤ t` and `t ≤ v`. -/
theorem tDesignIncidenceMatrix_one_mul_transpose (R : Type*) [Ring R] {V : Type*} [Fintype V]
    [DecidableEq V] {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l)
    (ht : 2 ≤ t) (htv : t ≤ v) :
    tDesignIncidenceMatrix R 1 𝒟 * (tDesignIncidenceMatrix R 1 𝒟)ᵀ =
      ((tDesignLambda 1 t v k l : R) - (tDesignLambda 2 t v k l : R)) •
          (1 : Matrix (Johnson.Slice V 1) (Johnson.Slice V 1) R) +
        (tDesignLambda 2 t v k l : R) • AssociationScheme.allOnes (Johnson.Slice V 1) R := by
  rw [tDesignIncidenceMatrix_one_eq_submatrix R 𝒟, Matrix.transpose_submatrix]
  have hmul :
      (Configuration.incidenceMatrix R V 𝒟).submatrix (singletonSliceEquiv V).symm (Equiv.refl 𝒟) *
        (Configuration.incidenceMatrix R V 𝒟)ᵀ.submatrix (Equiv.refl 𝒟)
          (singletonSliceEquiv V).symm =
      (Configuration.incidenceMatrix R V 𝒟 * (Configuration.incidenceMatrix R V 𝒟)ᵀ).submatrix
        (singletonSliceEquiv V).symm (singletonSliceEquiv V).symm :=
    Matrix.submatrix_mul_equiv _ _ _ _ _
  change (Configuration.incidenceMatrix R V 𝒟).submatrix (singletonSliceEquiv V).symm
      (Equiv.refl 𝒟) *
    (Configuration.incidenceMatrix R V 𝒟)ᵀ.submatrix (Equiv.refl 𝒟)
      (singletonSliceEquiv V).symm = _
  rw [hmul, tDesign_incidenceMatrix_mul_transpose R h𝒟 ht htv]
  ext S₁ S₂
  by_cases hS : S₁ = S₂
  · subst hS; simp [AssociationScheme.allOnes_apply]
  · simp [hS, (singletonSliceEquiv V).symm.injective.ne hS, AssociationScheme.allOnes_apply]

private lemma gram_scalar_ne_zero {K V : Type*} [Field K] [CharZero K] [Fintype V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l)
    (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k < v) :
    ((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) *
      ((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K) +
        (Fintype.card V : K) * (tDesignLambda 2 t v k l : K)) ≠ 0 := by
  have htv : t ≤ v := htk.trans hkv.le
  have hlt : tDesignLambda 2 t v k l < tDesignLambda 1 t v k l :=
    tDesignLambda_two_lt_one h𝒟 ht htk hkv
  have hsub_ne : (tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hlt.ne')
  have hratio := cast_tDesignLambda_two_mul_sub_one K h𝒟 ht htv
  have hsum_eq :
      (tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K) +
        (Fintype.card V : K) * (tDesignLambda 2 t v k l : K) =
      (k : K) * (tDesignLambda 1 t v k l : K) := by
    rw [h𝒟.card_ground]
    linear_combination hratio
  rw [hsum_eq]
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl1_ne : (tDesignLambda 1 t v k l : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tDesignLambda_pos h𝒟 (by omega) htv).ne'
  exact mul_ne_zero hsub_ne (mul_ne_zero hk_ne hl1_ne)

/-- Over any characteristic-zero field `K`, the point–block Gram matrix
`(λ₁ - λ₂) • 1 + λ₂ • J` of an incomplete `t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`) is
invertible. -/
theorem isUnit_tDesignGramMatrix_of_field {K V : Type*} [Field K] [CharZero K] [Fintype V]
    [DecidableEq V] {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l)
    (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k < v) :
    IsUnit (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) • (1 : Matrix V V K) +
      (tDesignLambda 2 t v k l : K) • AssociationScheme.allOnes V K) :=
  isUnit_smul_one_add_smul_ones_of_unit
    (isUnit_iff_ne_zero.mpr (gram_scalar_ne_zero h𝒟 ht htk hkv))

/-- The real point–block Gram matrix `(λ₁ - λ₂) • 1 + λ₂ • J` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`) is invertible. -/
theorem isUnit_tDesignGramMatrix {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    IsUnit (((tDesignLambda 1 t v k l : ℝ) - (tDesignLambda 2 t v k l : ℝ)) • (1 : Matrix V V ℝ) +
      (tDesignLambda 2 t v k l : ℝ) • AssociationScheme.allOnes V ℝ) :=
  isUnit_tDesignGramMatrix_of_field h𝒟 ht htk hkv

private lemma isMoorePenroseInverse_transpose_mul_gram_inv {K m n : Type*} [Field K]
    [StarRing K] [TrivialStar K] [Fintype m] [DecidableEq m] [Fintype n]
    {M : Matrix m n K} {X : Matrix m m K} (hMX : M * Mᵀ = X) (hXsymm : Xᵀ = X) (hX : IsUnit X) :
    Matrix.IsMoorePenroseInverse M (Mᵀ * X⁻¹) := by
  rw [Matrix.isMoorePenroseInverse_iff]
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hXX : M * (Mᵀ * X⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hMX, X.mul_nonsing_inv hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXX, Matrix.one_mul]
  · rw [Matrix.mul_assoc (Mᵀ * X⁻¹) M (Mᵀ * X⁻¹), hXX, Matrix.mul_one]
  · rw [hXX]
    exact Matrix.isHermitian_one
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hXsymm,
      Matrix.mul_assoc]

/-- Over any characteristic-zero field `K` with trivial star, `M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹`
is a Moore–Penrose inverse of the point–block incidence matrix
`Configuration.incidenceMatrix K V 𝒟` of an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem isMoorePenroseInverse_tDesign_pointIncidenceMatrix {K V : Type*} [Field K] [CharZero K]
    [StarRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    Matrix.IsMoorePenroseInverse (Configuration.incidenceMatrix K V 𝒟)
      ((Configuration.incidenceMatrix K V 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) • (1 : Matrix V V K) +
          (tDesignLambda 2 t v k l : K) • AssociationScheme.allOnes V K)⁻¹) := by
  refine isMoorePenroseInverse_transpose_mul_gram_inv
    (tDesign_incidenceMatrix_mul_transpose K h𝒟 ht (htk.trans hkv.le)) ?_
    (isUnit_tDesignGramMatrix_of_field h𝒟 ht htk hkv)
  ext i j
  by_cases hij : i = j <;> simp [hij, eq_comm, AssociationScheme.allOnes_apply]

/-- Over a star-ordered field `K` with trivial star, the Moore–Penrose pseudoinverse of the
point–block incidence matrix `Configuration.incidenceMatrix K V 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`) equals
`M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹`. -/
theorem pinv_tDesign_pointIncidenceMatrix_of_field {K V : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    (Configuration.incidenceMatrix K V 𝒟).pinv =
      (Configuration.incidenceMatrix K V 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) • (1 : Matrix V V K) +
          (tDesignLambda 2 t v k l : K) • AssociationScheme.allOnes V K)⁻¹ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_tDesign_pointIncidenceMatrix h𝒟 ht htk hkv)

/-- Matrix Moore–Penrose pseudoinverse formula `M₁⁺ = M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹` for the
real point–block incidence matrix `Configuration.incidenceMatrix ℝ V 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesign_pointIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    (Configuration.incidenceMatrix ℝ V 𝒟).pinv =
      (Configuration.incidenceMatrix ℝ V 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : ℝ) - (tDesignLambda 2 t v k l : ℝ)) • (1 : Matrix V V ℝ) +
          (tDesignLambda 2 t v k l : ℝ) • AssociationScheme.allOnes V ℝ)⁻¹ :=
  pinv_tDesign_pointIncidenceMatrix_of_field h𝒟 ht htk hkv

/-- Over any characteristic-zero field `K` with trivial star, `M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹`
is a Moore–Penrose inverse of the singleton-slice incidence matrix
`tDesignIncidenceMatrix K 1 𝒟` of an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem isMoorePenroseInverse_tDesignIncidenceMatrix_one {K V : Type*} [Field K] [CharZero K]
    [StarRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    Matrix.IsMoorePenroseInverse (tDesignIncidenceMatrix K 1 𝒟)
      ((tDesignIncidenceMatrix K 1 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) •
            (1 : Matrix (Johnson.Slice V 1) (Johnson.Slice V 1) K) +
          (tDesignLambda 2 t v k l : K) •
            AssociationScheme.allOnes (Johnson.Slice V 1) K)⁻¹) := by
  have hcard : Fintype.card (Johnson.Slice V 1) = Fintype.card V :=
    Fintype.card_congr (singletonSliceEquiv V).symm
  have hunit :
      IsUnit (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) •
          (1 : Matrix (Johnson.Slice V 1) (Johnson.Slice V 1) K) +
        (tDesignLambda 2 t v k l : K) • AssociationScheme.allOnes (Johnson.Slice V 1) K) := by
    refine isUnit_smul_one_add_smul_ones_of_unit (isUnit_iff_ne_zero.mpr ?_)
    rw [hcard]
    exact gram_scalar_ne_zero h𝒟 ht htk hkv
  refine isMoorePenroseInverse_transpose_mul_gram_inv
    (tDesignIncidenceMatrix_one_mul_transpose K h𝒟 ht (htk.trans hkv.le)) ?_ hunit
  ext i j
  by_cases hij : i = j <;> simp [hij, eq_comm, AssociationScheme.allOnes_apply]

/-- Over a star-ordered field `K` with trivial star, the Moore–Penrose pseudoinverse of the
singleton-slice incidence matrix `tDesignIncidenceMatrix K 1 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`) equals
`M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹`. -/
theorem pinv_tDesignIncidenceMatrix_one_of_field {K V : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    (tDesignIncidenceMatrix K 1 𝒟).pinv =
      (tDesignIncidenceMatrix K 1 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)) •
            (1 : Matrix (Johnson.Slice V 1) (Johnson.Slice V 1) K) +
          (tDesignLambda 2 t v k l : K) •
            AssociationScheme.allOnes (Johnson.Slice V 1) K)⁻¹ :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_tDesignIncidenceMatrix_one h𝒟 ht htk hkv)

/-- Matrix Moore–Penrose pseudoinverse formula `M₁⁺ = M₁ᵀ * ((λ₁ - λ₂) • 1 + λ₂ • J)⁻¹` for the
real singleton-slice incidence matrix `tDesignIncidenceMatrix ℝ 1 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesignIncidenceMatrix_one {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) :
    (tDesignIncidenceMatrix ℝ 1 𝒟).pinv =
      (tDesignIncidenceMatrix ℝ 1 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : ℝ) - (tDesignLambda 2 t v k l : ℝ)) •
            (1 : Matrix (Johnson.Slice V 1) (Johnson.Slice V 1) ℝ) +
          (tDesignLambda 2 t v k l : ℝ) •
            AssociationScheme.allOnes (Johnson.Slice V 1) ℝ)⁻¹ :=
  pinv_tDesignIncidenceMatrix_one_of_field h𝒟 ht htk hkv

/-- Entrywise Moore–Penrose pseudoinverse formula over a star-ordered field `K` with trivial star
for the point–block incidence matrix `Configuration.incidenceMatrix K V 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesign_pointIncidenceMatrix_of_field_apply {K V : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) (B : 𝒟) (u : V) :
    ((Configuration.incidenceMatrix K V 𝒟).pinv) B u =
      if u ∈ B.1 then 1 / (tDesignLambda 1 t v k l : K)
      else -(1 / (tDesignLambda 1 t v k l : K)) * (((k : K) - 1) / ((v : K) - (k : K))) := by
  have htv : t ≤ v := htk.trans hkv.le
  rw [pinv_tDesign_pointIncidenceMatrix_of_field h𝒟 ht htk hkv, Matrix.mul_apply,
    inv_smul_one_add_smul_ones (gram_scalar_ne_zero h𝒟 ht htk hkv)]
  set x : K := (tDesignLambda 1 t v k l : K) - (tDesignLambda 2 t v k l : K)
  set y : K := (tDesignLambda 2 t v k l : K)
  set c : K := y / (x * (x + (Fintype.card V : K) * y))
  let W : Matrix V V K := (1 / x) • (1 : Matrix V V K) - c • AssociationScheme.allOnes V K
  change ∑ w : V, (Configuration.incidenceMatrix K V 𝒟)ᵀ B w * W w u = _
  have hterm : ∀ w : V,
      (Configuration.incidenceMatrix K V 𝒟)ᵀ B w * W w u =
      if w ∈ B.1 then (if w = u then 1 / x else 0) - c else 0 := fun w ↦ by
    rw [Matrix.transpose_apply]
    by_cases hw : w ∈ B.1
    · have hwB : w ∈ B := hw
      rw [Configuration.incidenceMatrix_apply_of_mem hwB, one_mul]
      rcases eq_or_ne w u with rfl | hwu <;> simp [W, AssociationScheme.allOnes_apply, *]
    · have hwB : w ∉ B := hw
      rw [Configuration.incidenceMatrix_apply_of_notMem hwB, zero_mul]
      simp [hw]
  simp_rw [hterm]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib]
  have hsum1 : (∑ w ∈ B.1, if w = u then (1 / x : K) else 0) = if u ∈ B.1 then 1 / x else 0 := by
    by_cases hu : u ∈ B.1
    · rw [sum_eq_single u (fun w _ hwu ↦ by simp [hwu]) (fun h ↦ absurd hu h)]
      simp [hu]
    · simp only [hu, ↓reduceIte]
      exact sum_eq_zero fun w hw ↦ by simp [show w ≠ u from fun hwu ↦ hu (hwu ▸ hw)]
  rw [hsum1, sum_const, h𝒟.card_block B.2, nsmul_eq_mul]
  have hlt : tDesignLambda 2 t v k l < tDesignLambda 1 t v k l :=
    tDesignLambda_two_lt_one h𝒟 ht htk hkv
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hlt.ne')
  have hl1_ne : (tDesignLambda 1 t v k l : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tDesignLambda_pos h𝒟 (by omega) htv).ne'
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvk_ne : (v : K) - (k : K) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkv.ne')
  have hratio : y * ((v : K) - 1) = (tDesignLambda 1 t v k l : K) * ((k : K) - 1) :=
    cast_tDesignLambda_two_mul_sub_one K h𝒟 ht htv
  have hxvy : x + (Fintype.card V : K) * y = (k : K) * (tDesignLambda 1 t v k l : K) := by
    rw [h𝒟.card_ground]
    dsimp only [x, y]
    linear_combination hratio
  have hkc : (k : K) * c =
      (1 / (tDesignLambda 1 t v k l : K)) * (((k : K) - 1) / ((v : K) - (k : K))) := by
    dsimp only [c]
    rw [hxvy]
    field_simp [hx_ne, hl1_ne, hk_ne, hvk_ne]
    dsimp only [x, y]
    linear_combination hratio
  rw [hkc]
  split_ifs with hu
  · field_simp [hx_ne, hl1_ne, hvk_ne]
    dsimp only [x, y]
    linear_combination hratio
  · ring

/-- Entrywise Moore–Penrose pseudoinverse formula for the real point–block incidence matrix
`Configuration.incidenceMatrix ℝ V 𝒟` of an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesign_pointIncidenceMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) (B : 𝒟) (u : V) :
    ((Configuration.incidenceMatrix ℝ V 𝒟).pinv) B u =
      if u ∈ B.1 then 1 / (tDesignLambda 1 t v k l : ℝ)
      else -(1 / (tDesignLambda 1 t v k l : ℝ)) * (((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ))) :=
  pinv_tDesign_pointIncidenceMatrix_of_field_apply h𝒟 ht htk hkv B u

/-- On-block entry `((Configuration.incidenceMatrix ℝ V 𝒟).pinv) B u = 1 / λ₁` when `u ∈ B.1`
for an incomplete `t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesign_pointIncidenceMatrix_apply_of_mem {V : Type*} [Fintype V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) {B : 𝒟} {u : V} (hu : u ∈ B.1) :
    ((Configuration.incidenceMatrix ℝ V 𝒟).pinv) B u = 1 / (tDesignLambda 1 t v k l : ℝ) := by
  classical
  rw [pinv_tDesign_pointIncidenceMatrix_apply h𝒟 ht htk hkv B u]
  simp only [hu, ↓reduceIte]

/-- Off-block entry `((Configuration.incidenceMatrix ℝ V 𝒟).pinv) B u =
-(1 / λ₁) * ((k - 1) / (v - k))` when `u ∉ B.1` for an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesign_pointIncidenceMatrix_apply_of_notMem {V : Type*} [Fintype V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) {B : 𝒟} {u : V} (hu : u ∉ B.1) :
    ((Configuration.incidenceMatrix ℝ V 𝒟).pinv) B u =
      -(1 / (tDesignLambda 1 t v k l : ℝ)) * (((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ))) := by
  classical
  rw [pinv_tDesign_pointIncidenceMatrix_apply h𝒟 ht htk hkv B u]
  simp only [hu, ↓reduceIte]

/-- Entrywise Moore–Penrose pseudoinverse formula over a star-ordered field `K` with trivial star
for the singleton-slice incidence matrix `tDesignIncidenceMatrix K 1 𝒟` of an incomplete
`t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesignIncidenceMatrix_one_of_field_apply {K V : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] [TrivialStar K] [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k)
    (hkv : k < v) (B : 𝒟) (S : Johnson.Slice V 1) :
    ((tDesignIncidenceMatrix K 1 𝒟).pinv) B S =
      if S.1 ⊆ B.1 then 1 / (tDesignLambda 1 t v k l : K)
      else -(1 / (tDesignLambda 1 t v k l : K)) * (((k : K) - 1) / ((v : K) - (k : K))) := by
  rw [tDesignIncidenceMatrix_one_eq_submatrix K 𝒟]
  set A := Configuration.incidenceMatrix K V 𝒟
  set e := (singletonSliceEquiv V).symm
  have hpinv : ((A.submatrix e (Equiv.refl 𝒟)).pinv) = A.pinv.submatrix (Equiv.refl 𝒟) e := by
    have hA : Matrix.IsMoorePenroseInverse A A.pinv :=
      Matrix.pinv_eq_iff_isMoorePenroseInverse.mp rfl
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        hA.isInnerInverse.mul_mul_eq_self]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        hA.isOuterInverse.mul_mul_eq_right]
    · rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix]
      have h3 : (A * A.pinv)ᵀ = A * A.pinv := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hA.isHermitian_mul_left
      rw [h3]
    · rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix]
      have h4 : (A.pinv * A)ᵀ = A.pinv * A := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hA.isHermitian_mul_right
      rw [h4]
  change ((A.submatrix e (Equiv.refl 𝒟)).pinv) B S = _
  rw [hpinv, Matrix.submatrix_apply, Equiv.refl_apply,
    pinv_tDesign_pointIncidenceMatrix_of_field_apply h𝒟 ht htk hkv]
  simp only [e, subset_iff_singletonSliceEquiv_symm_mem]

/-- Entrywise Moore–Penrose pseudoinverse formula for the real singleton-slice incidence matrix
`tDesignIncidenceMatrix ℝ 1 𝒟` of an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesignIncidenceMatrix_one_apply {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) (B : 𝒟) (S : Johnson.Slice V 1) :
    ((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B S =
      if S.1 ⊆ B.1 then 1 / (tDesignLambda 1 t v k l : ℝ)
      else -(1 / (tDesignLambda 1 t v k l : ℝ)) * (((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ))) :=
  pinv_tDesignIncidenceMatrix_one_of_field_apply h𝒟 ht htk hkv B S

/-- On-block entry `((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B S = 1 / λ₁` when `S.1 ⊆ B.1` for an
incomplete `t`-`(v, k, l)`-design (`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesignIncidenceMatrix_one_apply_of_subset {V : Type*} [Fintype V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) {B : 𝒟} {S : Johnson.Slice V 1} (hS : S.1 ⊆ B.1) :
    ((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B S = 1 / (tDesignLambda 1 t v k l : ℝ) := by
  classical
  rw [pinv_tDesignIncidenceMatrix_one_apply h𝒟 ht htk hkv B S]
  simp only [hS, ↓reduceIte]

/-- Off-block entry `((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B S =
-(1 / λ₁) * ((k - 1) / (v - k))` when `¬ S.1 ⊆ B.1` for an incomplete `t`-`(v, k, l)`-design
(`2 ≤ t`, `t ≤ k`, `k < v`). -/
theorem pinv_tDesignIncidenceMatrix_one_apply_of_not_subset {V : Type*} [Fintype V]
    {t v k l : ℕ} {𝒟 : Finset (Finset V)} (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t)
    (htk : t ≤ k) (hkv : k < v) {B : 𝒟} {S : Johnson.Slice V 1} (hS : ¬ S.1 ⊆ B.1) :
    ((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B S =
      -(1 / (tDesignLambda 1 t v k l : ℝ)) * (((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ))) := by
  classical
  rw [pinv_tDesignIncidenceMatrix_one_apply h𝒟 ht htk hkv B S]
  simp only [hS, ↓reduceIte]

/-- Specialization of the matrix Moore–Penrose pseudoinverse formula to designs on the standard
`v`-element ground set `Fin v`. -/
theorem pinv_tDesign_pointIncidenceMatrix_fin {t v k l : ℕ} {𝒟 : Finset (Finset (Fin v))}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k < v) :
    (Configuration.incidenceMatrix ℝ (Fin v) 𝒟).pinv =
      (Configuration.incidenceMatrix ℝ (Fin v) 𝒟)ᵀ *
        (((tDesignLambda 1 t v k l : ℝ) - (tDesignLambda 2 t v k l : ℝ)) •
            (1 : Matrix (Fin v) (Fin v) ℝ) +
          (tDesignLambda 2 t v k l : ℝ) • AssociationScheme.allOnes (Fin v) ℝ)⁻¹ :=
  pinv_tDesign_pointIncidenceMatrix h𝒟 ht htk hkv

/-- Specialization of the entrywise Moore–Penrose pseudoinverse formula to designs on the standard
`v`-element ground set `Fin v`. -/
theorem pinv_tDesign_pointIncidenceMatrix_fin_apply {t v k l : ℕ} {𝒟 : Finset (Finset (Fin v))}
    (h𝒟 : 𝒟.IsTDesign t v k l) (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k < v) (B : 𝒟) (u : Fin v) :
    ((Configuration.incidenceMatrix ℝ (Fin v) 𝒟).pinv) B u =
      if u ∈ B.1 then 1 / (tDesignLambda 1 t v k l : ℝ)
      else -(1 / (tDesignLambda 1 t v k l : ℝ)) * (((k : ℝ) - 1) / ((v : ℝ) - (k : ℝ))) :=
  pinv_tDesign_pointIncidenceMatrix_apply h𝒟 ht htk hkv B u

end GramAndPinv

/-! ### Boundary counterexample at $k = v$ and intended-domain witnesses -/

section CounterexampleAndWitnesses

/-- Boundary counterexample at `k = v` on `Fin 3`: `𝒟 = {Finset.univ}` is a `2`-`(3, 3, 1)`-design
with `λ₁ = 1` and `λ₂ = 1`, yet its Gram matrix `X = (1 - 1) • 1 + 1 • J` is not invertible and
for `B = ⟨Finset.univ, _⟩` and `0 ∈ B.1` the Moore–Penrose pseudoinverse entry is `1 / 3 ≠ 1 / λ₁`.
This shows that the strict incompleteness condition `k < v` is essential. -/
theorem counterexample_complete_tDesign_pinv :
    let 𝒟 : Finset (Finset (Fin 3)) := {Finset.univ}
    let X : Matrix (Fin 3) (Fin 3) ℝ :=
      ((1 : ℝ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ) • AssociationScheme.allOnes (Fin 3) ℝ
    let B : 𝒟 := ⟨Finset.univ, Finset.mem_singleton_self _⟩
    let u : Fin 3 := 0
    𝒟.IsTDesign 2 3 3 1 ∧
      tDesignLambda 1 2 3 3 1 = 1 ∧
      tDesignLambda 2 2 3 3 1 = 1 ∧
      ¬ IsUnit X ∧
      u ∈ B.1 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 3) 𝒟).pinv) B u = 1 / 3 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 3) 𝒟).pinv) B u ≠
        1 / (tDesignLambda 1 2 3 3 1 : ℝ) := by
  intro 𝒟 X B u
  have hdes : 𝒟.IsTDesign 2 3 3 1 := by
    rw [isTDesign_iff]
    refine ⟨Fintype.card_fin 3, Nat.one_pos, fun β hβ ↦ ?_, fun T _ ↦ ?_⟩
    · rw [mem_singleton.mp hβ, card_univ, Fintype.card_fin]
    · have hfilt : 𝒟.filter (T ⊆ ·) = {Finset.univ} := by
        ext β
        simp only [𝒟, mem_filter, mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact subset_univ T
      rw [hfilt, card_singleton]
  have hnotUnit : ¬ IsUnit X := by
    rw [isUnit_smul_one_add_smul_ones_iff]
    simp
  let G : Matrix 𝒟 (Fin 3) ℝ := Matrix.of (fun _ _ ↦ (1 / 3 : ℝ))
  have hpinv : (Configuration.incidenceMatrix ℝ (Fin 3) 𝒟).pinv = G := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have huniq : ∀ β : 𝒟, β = B := fun β ↦ Subtype.ext (mem_singleton.mp β.2)
    have hM : ∀ (w : Fin 3) (β : 𝒟), Configuration.incidenceMatrix ℝ (Fin 3) 𝒟 w β = 1 :=
      fun w β ↦ by
        rw [huniq β]
        exact Configuration.incidenceMatrix_apply_of_mem (mem_univ w)
    have hMG : Configuration.incidenceMatrix ℝ (Fin 3) 𝒟 * G =
        Matrix.of (fun _ _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
      ext i j
      rw [Matrix.mul_apply, sum_eq_single B (fun β _ hβ ↦ absurd (huniq β) hβ)
        (fun h ↦ absurd (mem_univ B) h), hM]
      simp [G]
    have hGM : G * Configuration.incidenceMatrix ℝ (Fin 3) 𝒟 = 1 := by
      ext β₁ β₂
      rw [huniq β₁, huniq β₂, Matrix.one_apply_eq, Matrix.mul_apply]
      simp_rw [hM, G, Matrix.of_apply]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hGM, Matrix.mul_one]
    · rw [hGM, Matrix.one_mul]
    · rw [hMG]
      ext i j
      simp
    · rw [hGM]
      exact Matrix.isHermitian_one
  refine ⟨hdes, by decide, by decide, hnotUnit, mem_univ u, ?_, ?_⟩
  · rw [hpinv]
    rfl
  · rw [hpinv]
    change (1 / 3 : ℝ) ≠ 1 / (tDesignLambda 1 2 3 3 1 : ℝ)
    have hl1 : tDesignLambda 1 2 3 3 1 = 1 := by decide
    rw [hl1]
    norm_num

/-- Concrete intended-domain witness 1: the complete uniform `2`-`(4, 2, 1)`-design
`(Finset.univ : Finset (Fin 4)).powersetCard 2` has `b = 6` blocks (`4 × 6` rectangular incidence
matrix), `λ₁ = 3`, `λ₂ = 1`, on-block pseudoinverse entry `1 / 3`, and off-block pseudoinverse
entry `-1 / 6`. -/
theorem witness_two_four_two_one_tDesign_pinv :
    let 𝒟 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    let B₀ : 𝒟 := ⟨{0, 1}, by decide⟩
    𝒟.IsTDesign 2 4 2 1 ∧
      #𝒟 = 6 ∧
      tDesignLambda 1 2 4 2 1 = 3 ∧
      tDesignLambda 2 2 4 2 1 = 1 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 4) 𝒟).pinv) B₀ 0 = 1 / 3 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 4) 𝒟).pinv) B₀ 2 = -1 / 6 := by
  intro 𝒟 B₀
  have hdes : 𝒟.IsTDesign 2 4 2 1 := by
    simpa [𝒟] using isTDesign_powersetCard_univ (V := Fin 4) (t := 2) (k := 2)
      (by decide) (by decide)
  have hcard : #𝒟 = 6 := by
    rw [card_eq_tDesignLambda_zero hdes (by decide)]
    decide
  have hmem : (0 : Fin 4) ∈ B₀.1 := by decide
  have hnotMem : (2 : Fin 4) ∉ B₀.1 := by decide
  refine ⟨hdes, hcard, by decide, by decide, ?_, ?_⟩
  · rw [pinv_tDesign_pointIncidenceMatrix_apply_of_mem hdes (by decide) (by decide) (by decide)
      hmem]
    norm_num [tDesignLambda_def]
  · rw [pinv_tDesign_pointIncidenceMatrix_apply_of_notMem hdes (by decide) (by decide) (by decide)
      hnotMem]
    norm_num [tDesignLambda_def]

/-- Concrete intended-domain witness 2: the `3`-`(5, 3, 1)`-design
`(Finset.univ : Finset (Fin 5)).powersetCard 3` is a genuine higher `3`-design with `b = 10`
blocks (`5 × 10` rectangular incidence matrix), `λ₁ = 6`, `λ₂ = 3`, on-block pseudoinverse entry
`1 / 6`, and off-block pseudoinverse entry `-1 / 6` for both `Configuration.incidenceMatrix` and
`tDesignIncidenceMatrix ℝ 1`. -/
theorem witness_three_five_three_one_tDesign_pinv :
    let 𝒟 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3
    let B₀ : 𝒟 := ⟨{0, 1, 2}, by decide⟩
    𝒟.IsTDesign 3 5 3 1 ∧
      #𝒟 = 10 ∧
      tDesignLambda 1 3 5 3 1 = 6 ∧
      tDesignLambda 2 3 5 3 1 = 3 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 5) 𝒟).pinv) B₀ 0 = 1 / 6 ∧
      ((Configuration.incidenceMatrix ℝ (Fin 5) 𝒟).pinv) B₀ 3 = -1 / 6 ∧
      ((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B₀ (singletonSliceEquiv (Fin 5) 0) = 1 / 6 ∧
      ((tDesignIncidenceMatrix ℝ 1 𝒟).pinv) B₀ (singletonSliceEquiv (Fin 5) 3) = -1 / 6 := by
  intro 𝒟 B₀
  have hdes : 𝒟.IsTDesign 3 5 3 1 := by
    simpa [𝒟] using isTDesign_powersetCard_univ (V := Fin 5) (t := 3) (k := 3)
      (by decide) (by decide)
  have hcard : #𝒟 = 10 := by
    rw [card_eq_tDesignLambda_zero hdes (by decide)]
    decide
  have hmem : (0 : Fin 5) ∈ B₀.1 := by decide
  have hnotMem : (3 : Fin 5) ∉ B₀.1 := by decide
  have hsub : (singletonSliceEquiv (Fin 5) 0).1 ⊆ B₀.1 := by
    rw [coe_singletonSliceEquiv]
    decide
  have hnotSub : ¬ (singletonSliceEquiv (Fin 5) 3).1 ⊆ B₀.1 := by
    rw [coe_singletonSliceEquiv]
    decide
  have hl1 : tDesignLambda 1 3 5 3 1 = 6 := by decide
  have hl2 : tDesignLambda 2 3 5 3 1 = 3 := by decide
  refine ⟨hdes, hcard, hl1, hl2, ?_, ?_, ?_, ?_⟩
  · rw [pinv_tDesign_pointIncidenceMatrix_apply_of_mem hdes (by decide) (by decide) (by decide)
      hmem, hl1]
    norm_num
  · rw [pinv_tDesign_pointIncidenceMatrix_apply_of_notMem hdes (by decide) (by decide) (by decide)
      hnotMem, hl1]
    norm_num
  · rw [pinv_tDesignIncidenceMatrix_one_apply hdes (by decide) (by decide) (by decide), hl1]
    simp only [hsub, ↓reduceIte]
    norm_num
  · rw [pinv_tDesignIncidenceMatrix_one_apply hdes (by decide) (by decide) (by decide), hl1]
    simp only [hnotSub, ↓reduceIte]
    norm_num

end CounterexampleAndWitnesses

end Papers.arxiv_2305_12929
