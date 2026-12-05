module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.ColoredPartition

/-!
# Introductory Colored Partitions, Congruence Weights, and Paired $q$-Pochhammer Symbols

This module establishes the introductory partition-theoretic definitions, generating functions,
paired $q$-Pochhammer notation, Cauchy-product helpers, power-series coefficient extraction, and
bounded-recursion partition evaluators for Section 3 ("Some partition-theoretic results") of
Shraddha Rajkhowa and Nipen Saikia, *Some Identities of Ramanujan's $q$-Continued Fractions of
Order Fourteen and Twenty-Eight, and Vanishing Coefficients* (`arXiv:2305.14988v1`), under
standard Lean axioms.

## Main declarations

- **Introductory $r$-color and congruence-restricted partitions**:
  `Papers.arxiv_2305_14988.colorPartitionCount`,
  `Papers.arxiv_2305_14988.twoColorPartitionsThree`,
  `Papers.arxiv_2305_14988.colorPartitionCount_two_three`,
  `Papers.arxiv_2305_14988.weightedPartitionSeries_colorPartition`,
  `Papers.arxiv_2305_14988.hasSum_colorPartitionCount_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_colorPartitionCount_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_real_colorPartitionCount_mul_pow`,
  `Papers.arxiv_2305_14988.congrPartWeight`,
  `Papers.arxiv_2305_14988.congrPartitionCount`,
  `Papers.arxiv_2305_14988.hasSum_congrPartitionCount_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_congrPartitionCount_mul_pow`,
  `Papers.arxiv_2305_14988.tsum_real_congrPartitionCount_mul_pow`.
- **Paired $q$-Pochhammer products**:
  `Papers.arxiv_2305_14988.qPochhammerPair`,
  `Papers.arxiv_2305_14988.qPochhammerPair_sub`,
  `Papers.arxiv_2305_14988.qPochhammerPair_two_mul`,
  `Papers.arxiv_2305_14988.qPochhammerPair_fourteen_twentyEight`,
  `Papers.arxiv_2305_14988.qPochhammerPair_fourteen_twentyEight_sq`,
  `Papers.arxiv_2305_14988.qPochhammerPair_ne_zero`.
- **Paired congruence generating functions and coefficient extraction**:
  `Papers.arxiv_2305_14988.pairCongrWeight`,
  `Papers.arxiv_2305_14988.hasPolyWeightGrowth_pairCongrWeight`,
  `Papers.arxiv_2305_14988.tsum_weightedPartitionCount_add`,
  `Papers.arxiv_2305_14988.tsum_pairCongrWeight_eq`,
  `Papers.arxiv_2305_14988.tsum_four_pairCongrWeight_eq`,
  `Papers.arxiv_2305_14988.tsum_three_pairCongrWeight_eq`,
  `Papers.arxiv_2305_14988.eq_zero_of_tsum_pow_eq_zero`,
  `Papers.arxiv_2305_14988.eq_add_shifted_of_tsum_eq_zero`.
- **Single-part recurrence and fast finite-support evaluator**:
  `Papers.arxiv_2305_14988.weightedPartitionCount_add_single_of_le`,
  `Papers.arxiv_2305_14988.weightedPartitionCount_add_single`,
  `Papers.arxiv_2305_14988.addSinglePartCount`,
  `Papers.arxiv_2305_14988.addPartsEval`,
  `Papers.arxiv_2305_14988.addPartsWeight`,
  `Papers.arxiv_2305_14988.addPartsEval_eq_weightedPartitionCount`,
  `Papers.arxiv_2305_14988.weightedPartitionCount_eq_addPartsEval`.

## Source correspondence

- `main.tex` (`arXiv:2305.14988v1`), Section 3 (lines 285--296):
  - $r$-color partitions $p_r(n)$ and $p_2(3) = 10$ (lines 289--290): `colorPartitionCount`,
    `twoColorPartitionsThree`, `twoColorPartitionsThree_card_and_eq_univ`,
    `colorPartitionCount_two_three`, `card_coloredPartition_two_three`.
  - Equation `(3.1)` (`\eqref{ww1}`, line 291): `weightedPartitionSeries_colorPartition`,
    `hasSum_colorPartitionCount_mul_pow`, `tsum_colorPartitionCount_mul_pow`,
    `tsum_real_colorPartitionCount_mul_pow`.
  - Equation `(3.2)` (`\eqref{ww2}`, lines 291--293): `congrPartWeight`, `congrPartitionCount`,
    `hasSum_congrPartitionCount_mul_pow`, `tsum_congrPartitionCount_mul_pow`,
    `tsum_real_congrPartitionCount_mul_pow`.
  - Equation `(3.3)` (lines 294--296): `qPochhammerPair`, `qPochhammerPair_sub`,
    `qPochhammerPair_two_mul`, `qPochhammerPair_fourteen_twentyEight`,
    `qPochhammerPair_fourteen_twentyEight_sq`, `qPochhammerPair_ne_zero`.

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for
statement discrepancies in Section 3.
-/

public section

namespace Papers.arxiv_2305_14988

open Filter
open scoped BigOperators Topology PowerSeries

/-! ### Introductory $r$-color partitions, congruence weights, and paired $q$-Pochhammer symbols -/

/-- Number $p_r(n)$ of partitions of $n$ in which each positive part size has $r$ distinct
colors. -/
noncomputable def colorPartitionCount (r n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun _ ↦ r) n

/-- Definitional unfolding of `colorPartitionCount`. -/
theorem colorPartitionCount_def (r n : ℕ) :
    colorPartitionCount r n = Combinatorics.weightedPartitionCount (fun _ ↦ r) n := by
  rfl

/-- Cardinality bridge equating `Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ r) n)` with
`colorPartitionCount r n`. -/
theorem card_coloredPartition_const (r n : ℕ) :
    Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ r) n) = colorPartitionCount r n :=
  Combinatorics.card_coloredPartition (fun _ ↦ r) n

@[simp, grind =]
theorem colorPartitionCount_zero (r : ℕ) : colorPartitionCount r 0 = 1 :=
  Combinatorics.weightedPartitionCount_zero (fun _ ↦ r)

@[simp, grind =]
theorem colorPartitionCount_one (r : ℕ) : colorPartitionCount r 1 = r :=
  Combinatorics.weightedPartitionCount_one (fun _ ↦ r)

/-- Evaluation $p_2(3) = 10$ for $2$-color partitions of $3$. -/
theorem colorPartitionCount_two_three : colorPartitionCount 2 3 = 10 :=
  Combinatorics.weightedPartitionCount_const_two_three

/-- Cardinality form `Fintype.card (ColoredPartition (fun _ ↦ 2) 3) = 10` of $p_2(3) = 10$. -/
theorem card_coloredPartition_two_three :
    Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 3) = 10 := by
  rw [card_coloredPartition_const, colorPartitionCount_two_three]

/-- Explicit `Finset` of all $10$ two-colored partitions of $3$ (with colors $0$ and $1$):
$3_0$, $3_1$, $2_0 + 1_0$, $2_0 + 1_1$, $2_1 + 1_0$, $2_1 + 1_1$, $1_0 + 1_0 + 1_0$,
$1_0 + 1_0 + 1_1$, $1_0 + 1_1 + 1_1$, and $1_1 + 1_1 + 1_1$. -/
def twoColorPartitionsThree : Finset (Combinatorics.ColoredPartition (fun _ ↦ 2) 3) :=
  let mk (l : List (ℕ × ℕ)) (hpos : ∀ p ∈ l, 0 < p.1) (hcol : ∀ p ∈ l, p.2 < 2)
      (hsum : (l.map Prod.fst).sum = 3) : Combinatorics.ColoredPartition (fun _ ↦ 2) 3 :=
    { parts := Multiset.ofList l
      parts_pos := fun hp ↦ hpos _ (Multiset.mem_coe.mp hp)
      parts_color := fun hp ↦ hcol _ (Multiset.mem_coe.mp hp)
      parts_sum := by simpa using hsum }
  { mk [(3, 0)] (by decide) (by decide) rfl,
    mk [(3, 1)] (by decide) (by decide) rfl,
    mk [(2, 0), (1, 0)] (by decide) (by decide) rfl,
    mk [(2, 0), (1, 1)] (by decide) (by decide) rfl,
    mk [(2, 1), (1, 0)] (by decide) (by decide) rfl,
    mk [(2, 1), (1, 1)] (by decide) (by decide) rfl,
    mk [(1, 0), (1, 0), (1, 0)] (by decide) (by decide) rfl,
    mk [(1, 0), (1, 0), (1, 1)] (by decide) (by decide) rfl,
    mk [(1, 0), (1, 1), (1, 1)] (by decide) (by decide) rfl,
    mk [(1, 1), (1, 1), (1, 1)] (by decide) (by decide) rfl }

/-- The $10$ listed two-colored partitions of $3$ are pairwise distinct and exhaust the carrier
`Combinatorics.ColoredPartition (fun _ ↦ 2) 3`. -/
theorem twoColorPartitionsThree_card_and_eq_univ :
    twoColorPartitionsThree.card = 10 ∧ twoColorPartitionsThree = Finset.univ := by
  have hcard : twoColorPartitionsThree.card = 10 := by decide
  refine ⟨hcard, Finset.eq_univ_of_card twoColorPartitionsThree ?_⟩
  rw [hcard, card_coloredPartition_two_three]

/-- Formal generating series identity
$\sum_{n=0}^\infty p_r(n) X^n = (\sum_{n=0}^\infty p(n) X^n)^r$ over any commutative ring `R`. -/
theorem weightedPartitionSeries_colorPartition (R : Type*) [CommRing R] (r : ℕ) :
    PowerSeries.weightedPartitionSeries R (fun _ ↦ r) =
      Nat.Partition.partitionSeries R ^ r := by
  induction r with
  | zero =>
    ext n
    rw [pow_zero, PowerSeries.coeff_weightedPartitionSeries,
      Combinatorics.weightedPartitionCount_zero_fun, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    rw [show (fun _ : ℕ ↦ r + 1) = fun k ↦ (fun _ ↦ r) k + (fun _ ↦ 1) k from rfl,
      PowerSeries.weightedPartitionSeries_add, ih, PowerSeries.weightedPartitionSeries_const_one,
      pow_succ]

/-- Weight sequence assigning $r$ colors to positive parts $k$ satisfying $k \equiv s \pmod m$ and
$0$ colors otherwise. -/
def congrPartWeight (r s m k : ℕ) : ℕ :=
  if k % m = s % m then r else 0

/-- Definitional unfolding of `congrPartWeight`. -/
theorem congrPartWeight_def (r s m k : ℕ) :
    congrPartWeight r s m k = if k % m = s % m then r else 0 := by
  rfl

/-- Number of colored partitions of $n$ into parts $k \equiv s \pmod m$ with $r$ colors per
allowed part size. -/
noncomputable def congrPartitionCount (r s m n : ℕ) : ℕ :=
  Fintype.card (Combinatorics.ColoredPartition (congrPartWeight r s m) n)

/-- Definitional unfolding of `congrPartitionCount`. -/
theorem congrPartitionCount_def (r s m n : ℕ) :
    congrPartitionCount r s m n =
      Fintype.card (Combinatorics.ColoredPartition (congrPartWeight r s m) n) := by
  rfl

@[simp, grind =]
theorem congrPartitionCount_eq_weightedPartitionCount (r s m n : ℕ) :
    congrPartitionCount r s m n = Combinatorics.weightedPartitionCount (congrPartWeight r s m) n :=
  Combinatorics.card_coloredPartition (congrPartWeight r s m) n

private lemma hasPolyWeightGrowth_congrPartWeight (r s m : ℕ) :
    Combinatorics.HasPolyWeightGrowth (congrPartWeight r s m) :=
  (Combinatorics.hasPolyWeightGrowth_const r).mono fun k _ ↦ by
    rw [congrPartWeight_def]; split_ifs <;> omega

/-- Analytic generating function (`HasSum` form) for $r$-color partitions into parts congruent to
$s \pmod m$ ($0 < s \le m$) over any complete normed field `𝕜` on $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty p_{r, s \bmod m}(n) q^n = 1 / (q^s; q^m)_\infty^r$. -/
theorem hasSum_congrPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (r : ℕ) {s m : ℕ} (hs : 0 < s) (hsm : s ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (congrPartitionCount r s m n : 𝕜) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r) := by
  have hm : 0 < m := lt_of_lt_of_le hs hsm
  have hpoly := hasPolyWeightGrowth_congrPartWeight r s m
  have hbase := Combinatorics.hasSum_weightedPartitionCount_mul_pow_tprod hpoly hq
  simp_rw [← congrPartitionCount_eq_weightedPartitionCount] at hbase
  let F : ℕ → 𝕜 := fun i ↦ ((1 - q ^ (i + 1)) ^ congrPartWeight r s m (i + 1))⁻¹
  let g : ℕ → ℕ := fun j ↦ m * j + s - 1
  have hg1 : ∀ j : ℕ, g j + 1 = m * j + s := fun j ↦ Nat.sub_add_cancel (by omega)
  have hinj : Function.Injective g := fun j₁ j₂ h ↦ by
    have h1 : g j₁ + 1 = g j₂ + 1 := congrArg (· + 1) h
    rw [hg1, hg1] at h1
    exact Nat.eq_of_mul_eq_mul_left hm (by omega)
  have hsupp : ∀ i ∉ Set.range g, F i = 1 := fun i hi ↦ by
    by_contra hne
    have hmod : (i + 1) % m = s % m := by
      by_contra hmod_ne; exact hne (by simp [F, congrPartWeight_def, hmod_ne])
    refine hi ?_
    rcases lt_or_eq_of_le hsm with hlt | hEq
    · refine ⟨(i + 1) / m, ?_⟩
      have hdiv := Nat.div_add_mod (i + 1) m
      rw [hmod, Nat.mod_eq_of_lt hlt] at hdiv; dsimp only [g]; omega
    · rw [hEq, Nat.mod_self] at hmod
      have hpos_div : 1 ≤ (i + 1) / m := by
        by_contra! h0
        have hdiv := Nat.div_add_mod (i + 1) m
        rw [Nat.lt_one_iff.mp h0, mul_zero, hmod] at hdiv; omega
      refine ⟨(i + 1) / m - 1, ?_⟩
      have hdiv := Nat.div_add_mod (i + 1) m
      have hmul : m * ((i + 1) / m - 1) + m = m * ((i + 1) / m) := by
        conv_rhs => rw [← Nat.sub_add_cancel hpos_div, Nat.mul_add, mul_one]
      dsimp only [g]; omega
  have hmultG : Multipliable (F ∘ g) :=
    (hinj.multipliable_iff hsupp).mpr (Combinatorics.multipliable_inv_one_sub_pow hpoly hq)
  have hFG : ∀ j : ℕ, F (g j) = ((1 - q ^ (m * j + s)) ^ r)⁻¹ := fun j ↦ by
    dsimp only [F]; rw [hg1, congrPartWeight_def, Nat.mul_add_mod, ite_eq_left rfl]
  have hqm : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  have hqs : ‖q ^ s‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hs.ne'
  have hne : TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r ≠ 0 :=
    pow_ne_zero r (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm hqs)
  have htend : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, F (g j)) atTop
      (𝓝 (1 / TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r)) := by
    have hp := ((TauCeti.tendsto_qPochhammer hqm (q ^ s)).pow r).inv₀ hne
    rw [← one_div] at hp
    refine hp.congr fun N ↦ ?_
    rw [TauCeti.qPochhammer_def, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hFG, ← pow_mul, ← pow_add, add_comm]
  have htprod : (∏' i : ℕ, F i) = 1 / TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r := by
    rw [← hinj.tprod_eq (fun i hi ↦ by_contra fun h ↦ hi (hsupp i h))]
    exact (hmultG.hasProd_iff_tendsto_nat.mpr htend).tprod_eq
  rwa [htprod] at hbase

/-- Analytic generating function (`tsum` form) for $r$-color partitions into parts congruent to
$s \pmod m$ ($0 < s \le m$) over any complete normed field `𝕜` on $\lVert q \rVert < 1$. -/
theorem tsum_congrPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (r : ℕ) {s m : ℕ} (hs : 0 < s) (hsm : s ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (congrPartitionCount r s m n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r :=
  (hasSum_congrPartitionCount_mul_pow r hs hsm hq).tsum_eq

/-- Real analytic generating function for $r$-color partitions into parts congruent to
$s \pmod m$ ($0 < s \le m$) on $|q| < 1$. -/
theorem tsum_real_congrPartitionCount_mul_pow (r : ℕ) {s m : ℕ} (hs : 0 < s) (hsm : s ≤ m)
    {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (congrPartitionCount r s m n : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ s) (q ^ m) ^ r :=
  tsum_congrPartitionCount_mul_pow r hs hsm (by rwa [Real.norm_eq_abs])

/-- Analytic generating function (`HasSum` form)
$\sum_{n=0}^\infty p_r(n) q^n = 1 / (q; q)_\infty^r$ over any complete normed field `𝕜` on
$\lVert q \rVert < 1$. -/
theorem hasSum_colorPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (colorPartitionCount r n : 𝕜) * q ^ n)
      (1 / TauCeti.qPochhammerInf q q ^ r) := by
  have h := hasSum_congrPartitionCount_mul_pow r zero_lt_one le_rfl hq
  rw [pow_one] at h
  refine h.congr_fun fun n ↦ ?_
  have hc : congrPartitionCount r 1 1 n = colorPartitionCount r n := by
    rw [congrPartitionCount_eq_weightedPartitionCount, colorPartitionCount_def]
    exact Combinatorics.weightedPartitionCount_congr fun k _ _ ↦ by
      rw [congrPartWeight_def, Nat.mod_one, Nat.mod_one, ite_eq_left rfl]
  rw [hc]

/-- Analytic generating function (`tsum` form) $\sum_{n=0}^\infty p_r(n) q^n = 1 / (q; q)_\infty^r$
over any complete normed field `𝕜` on $\lVert q \rVert < 1$. -/
theorem tsum_colorPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (colorPartitionCount r n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q ^ r :=
  (hasSum_colorPartitionCount_mul_pow r hq).tsum_eq

/-- Real analytic generating function $\sum_{n=0}^\infty p_r(n) q^n = 1 / (q; q)_\infty^r$ on
$|q| < 1$. -/
theorem tsum_real_colorPartitionCount_mul_pow (r : ℕ) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (colorPartitionCount r n : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q ^ r :=
  tsum_colorPartitionCount_mul_pow r (by rwa [Real.norm_eq_abs])

/-- Paired $q$-Pochhammer product
$(q^{r\pm}; q^t)_\infty := (q^r; q^t)_\infty (q^{t - r}; q^t)_\infty$ over a normed field `𝕜`. -/
noncomputable def qPochhammerPair {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (r t : ℕ) : 𝕜 :=
  TauCeti.qPochhammerInf (q ^ r) (q ^ t) * TauCeti.qPochhammerInf (q ^ (t - r)) (q ^ t)

/-- Definitional unfolding of `qPochhammerPair`. -/
theorem qPochhammerPair_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (r t : ℕ) :
    qPochhammerPair q r t =
      TauCeti.qPochhammerInf (q ^ r) (q ^ t) * TauCeti.qPochhammerInf (q ^ (t - r)) (q ^ t) := by
  rfl

/-- Reflection symmetry $(q^{(t - r)\pm}; q^t)_\infty = (q^{r\pm}; q^t)_\infty$ for $r \le t$. -/
theorem qPochhammerPair_sub {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) {r t : ℕ} (hrt : r ≤ t) :
    qPochhammerPair q (t - r) t = qPochhammerPair q r t := by
  rw [qPochhammerPair_def, qPochhammerPair_def, Nat.sub_sub_self hrt, mul_comm]

/-- Midpoint squaring identity $(q^{r\pm}; q^{2r})_\infty = (q^r; q^{2r})_\infty^2$. -/
theorem qPochhammerPair_two_mul {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (r : ℕ) :
    qPochhammerPair q r (2 * r) = TauCeti.qPochhammerInf (q ^ r) (q ^ (2 * r)) ^ 2 := by
  rw [qPochhammerPair_def, show 2 * r - r = r by omega, sq]

/-- At the self-inverse modulo-$28$ residue $r = 14$, $t = 28$, the paired symbol evaluates to
$(q^{14\pm}; q^{28})_\infty = (q^{14}; q^{28})_\infty^2$. -/
theorem qPochhammerPair_fourteen_twentyEight {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    qPochhammerPair q 14 28 = TauCeti.qPochhammerInf (q ^ 14) (q ^ 28) ^ 2 :=
  qPochhammerPair_two_mul q 14

/-- Squaring $(q^{14\pm}; q^{28})_\infty$ yields $(q^{14}; q^{28})_\infty^4$, accounting for the
$4$-color multiplicity on parts congruent to $14 \pmod{28}$. -/
theorem qPochhammerPair_fourteen_twentyEight_sq {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    qPochhammerPair q 14 28 ^ 2 = TauCeti.qPochhammerInf (q ^ 14) (q ^ 28) ^ 4 := by
  rw [qPochhammerPair_fourteen_twentyEight, ← pow_mul]

/-- Nonvanishing of `qPochhammerPair q r t` on $\lVert q \rVert < 1$ whenever $0 < r < t$. -/
theorem qPochhammerPair_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {r t : ℕ} (hr : 0 < r) (hrt : r < t) : qPochhammerPair q r t ≠ 0 := by
  have ht : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h1 : ‖q ^ r‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr.ne'
  have h2 : ‖q ^ (t - r)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one ht h1)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one ht h2)

/-! ### Shared Cauchy-product and coefficient-extraction helpers -/

section PartitionGFHelpers

/-- Sum of the $c$-color congruence weights at complementary residues $r$ and $t - r \pmod t$
(giving $2c$ colors when $2 r = t$). -/
def pairCongrWeight (c r t m : ℕ) : ℕ :=
  congrPartWeight c r t m + congrPartWeight c (t - r) t m

/-- Definitional unfolding of `pairCongrWeight`. -/
theorem pairCongrWeight_def (c r t m : ℕ) :
    pairCongrWeight c r t m = congrPartWeight c r t m + congrPartWeight c (t - r) t m := by
  rfl

/-- Polynomial weight growth bound for `pairCongrWeight c r t`. -/
theorem hasPolyWeightGrowth_pairCongrWeight (c r t : ℕ) :
    Combinatorics.HasPolyWeightGrowth (pairCongrWeight c r t) :=
  Combinatorics.hasPolyWeightGrowth_add (hasPolyWeightGrowth_congrPartWeight c r t)
    (hasPolyWeightGrowth_congrPartWeight c (t - r) t)

/-- Cauchy-product factorization of the analytic generating series for a pointwise sum of two
polynomially bounded weight sequences on $\lVert q \rVert < 1$. -/
theorem tsum_weightedPartitionCount_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β : ℕ → ℕ} (hα : Combinatorics.HasPolyWeightGrowth α)
    (hβ : Combinatorics.HasPolyWeightGrowth β) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount (fun k ↦ α k + β k) n : 𝕜) * q ^ n) =
      (∑' n : ℕ, (Combinatorics.weightedPartitionCount α n : 𝕜) * q ^ n) *
        (∑' n : ℕ, (Combinatorics.weightedPartitionCount β n : 𝕜) * q ^ n) := by
  have hna := Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := 𝕜) hα hq
  have hnb := Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := 𝕜) hβ hq
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb]
  refine tsum_congr fun n ↦ ?_
  rw [Combinatorics.weightedPartitionCount_add, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [Nat.cast_mul, ← hij, pow_add]; ring

/-- Analytic generating function for `pairCongrWeight c r t` on $\lVert q \rVert < 1$ when
$0 < r < t$: $\sum_{n=0}^\infty p_{\mathrm{pair}}(n) q^n = 1 / (q^{r\pm}; q^t)_\infty^c$. -/
theorem tsum_pairCongrWeight_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ) {r t : ℕ} (hr : 0 < r) (hrt : r < t) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount (pairCongrWeight c r t) n : 𝕜) * q ^ n) =
      1 / qPochhammerPair q r t ^ c := by
  have h1 := tsum_congrPartitionCount_mul_pow c hr hrt.le hq
  have h2 := tsum_congrPartitionCount_mul_pow c (by omega : 0 < t - r) (Nat.sub_le t r) hq
  simp_rw [congrPartitionCount_eq_weightedPartitionCount] at h1 h2
  rw [show pairCongrWeight c r t = fun k ↦ congrPartWeight c r t k + congrPartWeight c (t - r) t k
      from rfl,
    tsum_weightedPartitionCount_add (hasPolyWeightGrowth_congrPartWeight c r t)
      (hasPolyWeightGrowth_congrPartWeight c (t - r) t) hq,
    h1, h2, one_div_mul_one_div, ← mul_pow, qPochhammerPair_def]

/-- Analytic generating function for a modulo-$28$ weight decomposing as two $2$-color paired
classes and two $1$-color paired classes. -/
theorem tsum_four_pairCongrWeight_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {r₁ r₂ r₃ r₄ : ℕ} (hr₁ : 0 < r₁) (ht₁ : r₁ < 28) (hr₂ : 0 < r₂) (ht₂ : r₂ < 28)
    (hr₃ : 0 < r₃) (ht₃ : r₃ < 28) (hr₄ : 0 < r₄) (ht₄ : r₄ < 28) {α : ℕ → ℕ}
    (hα : ∀ m, α m = pairCongrWeight 2 r₁ 28 m + pairCongrWeight 2 r₂ 28 m +
      pairCongrWeight 1 r₃ 28 m + pairCongrWeight 1 r₄ 28 m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount α n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q r₁ 28 ^ 2 * qPochhammerPair q r₂ 28 ^ 2 *
        qPochhammerPair q r₃ 28 * qPochhammerPair q r₄ 28) := by
  simp_rw [show α = fun m ↦
    ((pairCongrWeight 2 r₁ 28 m + pairCongrWeight 2 r₂ 28 m) + pairCongrWeight 1 r₃ 28 m) +
      pairCongrWeight 1 r₄ 28 m from funext hα]
  have hp1 := hasPolyWeightGrowth_pairCongrWeight 2 r₁ 28
  have hp2 := hasPolyWeightGrowth_pairCongrWeight 2 r₂ 28
  have hp3 := hasPolyWeightGrowth_pairCongrWeight 1 r₃ 28
  have hp4 := hasPolyWeightGrowth_pairCongrWeight 1 r₄ 28
  rw [tsum_weightedPartitionCount_add
        (Combinatorics.hasPolyWeightGrowth_add (Combinatorics.hasPolyWeightGrowth_add hp1 hp2) hp3)
        hp4 hq,
    tsum_weightedPartitionCount_add (Combinatorics.hasPolyWeightGrowth_add hp1 hp2) hp3 hq,
    tsum_weightedPartitionCount_add hp1 hp2 hq,
    tsum_pairCongrWeight_eq 2 hr₁ ht₁ hq, tsum_pairCongrWeight_eq 2 hr₂ ht₂ hq,
    tsum_pairCongrWeight_eq 1 hr₃ ht₃ hq, tsum_pairCongrWeight_eq 1 hr₄ ht₄ hq]
  simp only [pow_one, one_div_mul_one_div]

/-- Analytic generating function for a modulo-$28$ weight decomposing as three $2$-color paired
classes. -/
theorem tsum_three_pairCongrWeight_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {r₁ r₂ r₃ : ℕ} (hr₁ : 0 < r₁) (ht₁ : r₁ < 28) (hr₂ : 0 < r₂) (ht₂ : r₂ < 28)
    (hr₃ : 0 < r₃) (ht₃ : r₃ < 28) {α : ℕ → ℕ}
    (hα : ∀ m, α m = pairCongrWeight 2 r₁ 28 m + pairCongrWeight 2 r₂ 28 m +
      pairCongrWeight 2 r₃ 28 m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount α n : 𝕜) * q ^ n) =
      1 / (qPochhammerPair q r₁ 28 ^ 2 * qPochhammerPair q r₂ 28 ^ 2 *
        qPochhammerPair q r₃ 28 ^ 2) := by
  simp_rw [show α = fun m ↦
    (pairCongrWeight 2 r₁ 28 m + pairCongrWeight 2 r₂ 28 m) + pairCongrWeight 2 r₃ 28 m
      from funext hα]
  have hp1 := hasPolyWeightGrowth_pairCongrWeight 2 r₁ 28
  have hp2 := hasPolyWeightGrowth_pairCongrWeight 2 r₂ 28
  have hp3 := hasPolyWeightGrowth_pairCongrWeight 2 r₃ 28
  rw [tsum_weightedPartitionCount_add (Combinatorics.hasPolyWeightGrowth_add hp1 hp2) hp3 hq,
    tsum_weightedPartitionCount_add hp1 hp2 hq,
    tsum_pairCongrWeight_eq 2 hr₁ ht₁ hq, tsum_pairCongrWeight_eq 2 hr₂ ht₂ hq,
    tsum_pairCongrWeight_eq 2 hr₃ ht₃ hq]
  simp only [one_div_mul_one_div]

/-- Identity theorem for real power series: if $\sum |d_n| (1/2)^n < \infty$ and
$\sum d_n q^n = 0$ for all $0 < q < 1/2$, then $d_k = 0$ for every $k \in \mathbb{N}$. -/
theorem eq_zero_of_tsum_pow_eq_zero {d : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ |d n| * (1 / 2 : ℝ) ^ n))
    (hzero : ∀ q : ℝ, 0 < q → q < 1 / 2 → (∑' n : ℕ, d n * q ^ n) = 0) :
    ∀ k : ℕ, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hdk
    have hdk_pos : 0 < |d k| := abs_pos.mpr hdk
    have htail_half : Summable (fun m : ℕ ↦ |d (m + (k + 1))| * (1 / 2 : ℝ) ^ m) := by
      have hs := ((summable_nat_add_iff (k + 1)).mpr hsum).mul_right ((2 : ℝ) ^ (k + 1))
      refine hs.congr fun m ↦ ?_
      rw [pow_add (1 / 2 : ℝ) m (k + 1), mul_assoc, mul_assoc, ← mul_pow,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
    let M : ℝ := ∑' m : ℕ, |d (m + (k + 1))| * (1 / 2 : ℝ) ^ m
    have hM_nn : 0 ≤ M := tsum_nonneg fun m ↦ by positivity
    let q : ℝ := min (1 / 4) (|d k| / (2 * (M + 1)))
    have hq_pos : 0 < q := lt_min (by norm_num) (div_pos hdk_pos (by linarith))
    have hq_lt_half : q < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hq_le_half : q ≤ 1 / 2 := hq_lt_half.le
    have hq_le_bound : q ≤ |d k| / (2 * (M + 1)) := min_le_right _ _
    have hdq_sum : Summable (fun n : ℕ ↦ d n * q ^ n) :=
      Summable.of_norm_bounded hsum fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_half n) (abs_nonneg _)
    have hsplit := hdq_sum.sum_add_tsum_nat_add (k + 1)
    rw [hzero q hq_pos hq_lt_half, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul]),
      zero_add] at hsplit
    have htail_q_norm : Summable (fun m : ℕ ↦ ‖d (m + (k + 1)) * q ^ m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_half m) (abs_nonneg _))
        htail_half
    have htail_rew : (∑' m : ℕ, d (m + (k + 1)) * q ^ (m + (k + 1))) =
        q ^ k * (q * ∑' m : ℕ, d (m + (k + 1)) * q ^ m) := by
      have hc : (fun m : ℕ ↦ d (m + (k + 1)) * q ^ (m + (k + 1))) =
          fun m : ℕ ↦ q ^ (k + 1) * (d (m + (k + 1)) * q ^ m) := funext fun m ↦ by
        rw [pow_add q m (k + 1)]; ring
      rw [hc, tsum_mul_left, pow_succ q k, mul_assoc]
    rw [htail_rew, show d k * q ^ k + q ^ k * (q * ∑' m : ℕ, d (m + (k + 1)) * q ^ m) =
        q ^ k * (d k + q * ∑' m : ℕ, d (m + (k + 1)) * q ^ m) by ring] at hsplit
    have hlin : d k = -(q * ∑' m : ℕ, d (m + (k + 1)) * q ^ m) := by
      have h0 := (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero k hq_pos.ne')
      linarith
    have hnorm_le : ‖∑' m : ℕ, d (m + (k + 1)) * q ^ m‖ ≤ M :=
      (norm_tsum_le_tsum_norm htail_q_norm).trans <| htail_q_norm.tsum_le_tsum
        (fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_half m) (abs_nonneg _))
        htail_half
    have habs_dk : |d k| ≤ q * M := by
      rw [hlin, abs_neg, abs_mul, abs_of_pos hq_pos]
      exact mul_le_mul_of_nonneg_left (by rwa [Real.norm_eq_abs] at hnorm_le) hq_pos.le
    have hlt_strict : q * M < |d k| / 2 := by
      calc q * M < q * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hq_pos
        _ ≤ (|d k| / (2 * (M + 1))) * (M + 1) :=
            mul_le_mul_of_nonneg_right hq_le_bound (by linarith)
        _ = |d k| / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    linarith

/-- Extracts coefficient identities from a real generating-function relation
$F_1(q) - q^k F_2(q) - F_3(q) = 0$ on $|q| < 1$ for polynomially bounded partition weights. -/
theorem eq_add_shifted_of_tsum_eq_zero {α₁ α₂ α₃ : ℕ → ℕ}
    (h₁ : Combinatorics.HasPolyWeightGrowth α₁)
    (h₂ : Combinatorics.HasPolyWeightGrowth α₂)
    (h₃ : Combinatorics.HasPolyWeightGrowth α₃) (k : ℕ)
    (hgf : ∀ q : ℝ, |q| < 1 →
      (∑' n : ℕ, (Combinatorics.weightedPartitionCount α₁ n : ℝ) * q ^ n) -
        q ^ k * (∑' n : ℕ, (Combinatorics.weightedPartitionCount α₂ n : ℝ) * q ^ n) -
        (∑' n : ℕ, (Combinatorics.weightedPartitionCount α₃ n : ℝ) * q ^ n) = 0) :
    (∀ n < k, Combinatorics.weightedPartitionCount α₁ n =
      Combinatorics.weightedPartitionCount α₃ n) ∧
    (∀ n ≥ k, Combinatorics.weightedPartitionCount α₁ n =
      Combinatorics.weightedPartitionCount α₂ (n - k) +
        Combinatorics.weightedPartitionCount α₃ n) := by
  let s₂ : ℕ → ℝ := fun n ↦
    if k ≤ n then (Combinatorics.weightedPartitionCount α₂ (n - k) : ℝ) else 0
  let d : ℕ → ℝ := fun n ↦
    (Combinatorics.weightedPartitionCount α₁ n : ℝ) - s₂ n -
      (Combinatorics.weightedPartitionCount α₃ n : ℝ)
  have hs₂_sum : ∀ {q : ℝ}, |q| < 1 → Summable (fun n : ℕ ↦ s₂ n * q ^ n) := fun {q} hq ↦ by
    rw [← summable_nat_add_iff k]
    refine ((Combinatorics.summable_real_weightedPartitionCount_mul_pow h₂ hq).mul_left
      (q ^ k)).congr fun m ↦ ?_
    dsimp only [s₂]
    rw [ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel_right, pow_add]; ring
  have hs₂_tsum : ∀ {q : ℝ}, |q| < 1 → (∑' n : ℕ, s₂ n * q ^ n) =
      q ^ k * ∑' m : ℕ, (Combinatorics.weightedPartitionCount α₂ m : ℝ) * q ^ m := fun {q} hq ↦ by
    rw [← (hs₂_sum hq).sum_add_tsum_nat_add k,
      Finset.sum_eq_zero (fun j hj ↦ by
        dsimp only [s₂]
        rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hj)), zero_mul]),
      zero_add, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [s₂]
    rw [ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel_right, pow_add]; ring
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hd_half : Summable (fun n : ℕ ↦ |d n| * (1 / 2 : ℝ) ^ n) := by
    have ha₁ := Combinatorics.summable_real_weightedPartitionCount_mul_pow h₁ hhalf
    have ha₂ := (hs₂_sum (q := 1 / 2) hhalf).abs
    have ha₃ := Combinatorics.summable_real_weightedPartitionCount_mul_pow h₃ hhalf
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) ((ha₁.add ha₂).add ha₃)
    dsimp only [d]
    have htri : |(Combinatorics.weightedPartitionCount α₁ n : ℝ) - s₂ n -
        (Combinatorics.weightedPartitionCount α₃ n : ℝ)| ≤
        (Combinatorics.weightedPartitionCount α₁ n : ℝ) + |s₂ n| +
          (Combinatorics.weightedPartitionCount α₃ n : ℝ) := by
      have h1 := abs_sub ((Combinatorics.weightedPartitionCount α₁ n : ℝ) - s₂ n)
        (Combinatorics.weightedPartitionCount α₃ n : ℝ)
      have h2 := abs_sub (Combinatorics.weightedPartitionCount α₁ n : ℝ) (s₂ n)
      rw [abs_of_nonneg (a := (Combinatorics.weightedPartitionCount α₃ n : ℝ))
        (Nat.cast_nonneg _)] at h1
      rw [abs_of_nonneg (a := (Combinatorics.weightedPartitionCount α₁ n : ℝ))
        (Nat.cast_nonneg _)] at h2
      linarith
    calc |((Combinatorics.weightedPartitionCount α₁ n : ℝ) - s₂ n -
            (Combinatorics.weightedPartitionCount α₃ n : ℝ))| * (1 / 2 : ℝ) ^ n
        ≤ ((Combinatorics.weightedPartitionCount α₁ n : ℝ) + |s₂ n| +
            (Combinatorics.weightedPartitionCount α₃ n : ℝ)) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = (Combinatorics.weightedPartitionCount α₁ n : ℝ) * (1 / 2 : ℝ) ^ n +
            |s₂ n * (1 / 2 : ℝ) ^ n| +
            (Combinatorics.weightedPartitionCount α₃ n : ℝ) * (1 / 2 : ℝ) ^ n := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n)]; ring
  have hd_zero : ∀ q : ℝ, 0 < q → q < 1 / 2 → (∑' n : ℕ, d n * q ^ n) = 0 :=
    fun q hq0 hq1 ↦ by
      have hq : |q| < 1 := by rw [abs_of_pos hq0]; linarith
      have hs1 := Combinatorics.summable_real_weightedPartitionCount_mul_pow h₁ hq
      have hs2 := hs₂_sum hq
      have hs3 := Combinatorics.summable_real_weightedPartitionCount_mul_pow h₃ hq
      have heq : (fun n : ℕ ↦ d n * q ^ n) = fun n : ℕ ↦
          ((Combinatorics.weightedPartitionCount α₁ n : ℝ) * q ^ n - s₂ n * q ^ n) -
            (Combinatorics.weightedPartitionCount α₃ n : ℝ) * q ^ n :=
        funext fun n ↦ by dsimp only [d]; ring
      rw [heq, (hs1.sub hs2).tsum_sub hs3, hs1.tsum_sub hs2, hs₂_tsum hq, hgf q hq]
  have hall := eq_zero_of_tsum_pow_eq_zero hd_half hd_zero
  refine ⟨fun n hnk ↦ ?_, fun n hkn ↦ ?_⟩
  · have hn := hall n; dsimp only [d, s₂] at hn
    rw [ite_eq_right (not_le_of_gt hnk), sub_zero, sub_eq_zero] at hn
    exact_mod_cast hn
  · have hn := hall n; dsimp only [d, s₂] at hn
    rw [ite_eq_left hkn] at hn
    have hR : (Combinatorics.weightedPartitionCount α₁ n : ℝ) =
        ((Combinatorics.weightedPartitionCount α₂ (n - k) +
          Combinatorics.weightedPartitionCount α₃ n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR

end PartitionGFHelpers

/-! ### Single-part recurrence and fast finite-support evaluator -/

section FastPartitionEval

/-- Adding one extra color to a positive part size `m ≤ n` increases
`Combinatorics.weightedPartitionCount α n` by the count at `n - m` for the augmented weight. -/
theorem weightedPartitionCount_add_single_of_le (α : ℕ → ℕ) {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) :
    Combinatorics.weightedPartitionCount (fun k ↦ α k + if k = m then 1 else 0) n =
      Combinatorics.weightedPartitionCount α n +
        Combinatorics.weightedPartitionCount (fun k ↦ α k + if k = m then 1 else 0) (n - m) := by
  let β : ℕ → ℕ := fun k ↦ α k + if k = m then 1 else 0
  have hcard1 := Combinatorics.card_coloredPartition β n
  have hcard2 := Combinatorics.card_coloredPartition α n
  have hcard3 := Combinatorics.card_coloredPartition β (n - m)
  rw [← hcard1, ← hcard2, ← hcard3, ← Fintype.card_sum]
  classical
  refine Fintype.card_congr
    { toFun := fun Λ ↦
        if h : (m, α m) ∈ Λ.parts then Sum.inr (Λ.erasePart m (α m) h)
        else Sum.inl
          { parts := Λ.parts
            parts_pos := Λ.parts_pos
            parts_color := fun {p} hp ↦ by
              have hlt := Λ.parts_color hp
              by_cases hpm : p.1 = m
              · subst hpm
                have hne : p.2 ≠ α p.1 := fun heq ↦ h (by rwa [← heq, Prod.mk.eta])
                simp only [β, ↓reduceIte] at hlt
                omega
              · simpa [β, hpm] using hlt
            parts_sum := Λ.parts_sum }
      invFun := fun x ↦ match x with
        | Sum.inl Λ =>
          { parts := Λ.parts
            parts_pos := Λ.parts_pos
            parts_color := fun {p} hp ↦ lt_of_lt_of_le (Λ.parts_color hp) (Nat.le_add_right _ _)
            parts_sum := Λ.parts_sum }
        | Sum.inr Λ' =>
          (Λ'.insertPart m (α m) hm (by simp [β])).cast (Nat.sub_add_cancel hmn)
      left_inv := fun Λ ↦ by
        by_cases h : (m, α m) ∈ Λ.parts
        · simp only [dite_eq_left h]
          exact Λ.insertPart_erasePart h
        · simp only [dite_eq_right h]
      right_inv := fun x ↦ by
        rcases x with Λ | Λ'
        · have hnot : (m, α m) ∉ Λ.parts := fun hmem ↦
            lt_irrefl (α m) (Λ.parts_color hmem)
          simp only [dite_eq_right hnot]
        · have hmem : (m, α m) ∈
              ((Λ'.insertPart m (α m) hm (by simp [β])).cast (Nat.sub_add_cancel hmn)).parts := by
            rw [Combinatorics.ColoredPartition.cast_parts,
              Combinatorics.ColoredPartition.insertPart_parts]
            exact Multiset.mem_cons_self _ _
          simp only [dite_eq_left hmem]
          congr 1
          ext
          rw [Combinatorics.ColoredPartition.erasePart_parts,
            Combinatorics.ColoredPartition.cast_parts,
            Combinatorics.ColoredPartition.insertPart_parts, Multiset.erase_cons_head] }

/-- Unified single-part recurrence for adding one color at positive part size `m`: the count at
`n` equals the base count plus the augmented count at `n - m` when `m ≤ n`. -/
theorem weightedPartitionCount_add_single (α : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Combinatorics.weightedPartitionCount (fun k ↦ α k + if k = m then 1 else 0) n =
      Combinatorics.weightedPartitionCount α n +
        if m ≤ n then
          Combinatorics.weightedPartitionCount (fun k ↦ α k + if k = m then 1 else 0) (n - m)
        else 0 := by
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, weightedPartitionCount_add_single_of_le α hm hmn]
  · rw [ite_eq_right hmn, add_zero]
    exact Combinatorics.weightedPartitionCount_congr fun k _ hkn ↦ by
      have hne : k ≠ m := by omega
      simp [hne]

/-- Adds one color of part size `m` to a partition-count function `f` via bounded recursion,
computing $\sum_{j \ge 0} f(n - j m)$ when `n < fuel` and `0 < m`. -/
@[expose] def addSinglePartCount (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => f n + if m ≤ n then addSinglePartCount m f fuel (n - m) else 0

/-- Evaluates the colored partition count obtained from a base count function `f` by adjoining one
color for each part size listed in `parts`. -/
@[expose] def addPartsEval (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], n => f n
  | m :: ms, n => addSinglePartCount m (addPartsEval f ms) (n + 1) n

/-- Weight sequence obtained from `α` by adding one color for each occurrence of a part size in
`parts`. -/
@[expose] def addPartsWeight (α : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], k => α k
  | m :: ms, k => addPartsWeight α ms k + if k = m then 1 else 0

/-- Correctness of `addSinglePartCount` whenever `0 < m` and `n < fuel`. -/
theorem addSinglePartCount_eq_weightedPartitionCount (α : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ fuel n : ℕ, n < fuel →
      addSinglePartCount m (Combinatorics.weightedPartitionCount α) fuel n =
        Combinatorics.weightedPartitionCount (fun k ↦ α k + if k = m then 1 else 0) n
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, n, hlt => by
    rw [addSinglePartCount, weightedPartitionCount_add_single α hm n]
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn, ite_eq_left hmn,
        addSinglePartCount_eq_weightedPartitionCount α hm fuel (n - m) (by omega)]
    · rw [ite_eq_right hmn, ite_eq_right hmn]

/-- Correctness of `addPartsEval`: when `f` computes `Combinatorics.weightedPartitionCount α` and
every entry of `parts` is positive, `addPartsEval f parts n` equals
`Combinatorics.weightedPartitionCount (addPartsWeight α parts) n`. -/
theorem addPartsEval_eq_weightedPartitionCount {α : ℕ → ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, f n = Combinatorics.weightedPartitionCount α n) :
    ∀ {parts : List ℕ}, (∀ m ∈ parts, 0 < m) → ∀ n : ℕ,
      addPartsEval f parts n = Combinatorics.weightedPartitionCount (addPartsWeight α parts) n
  | [], _, n => hf n
  | m :: ms, hparts, n => by
    have hm : 0 < m := hparts m (List.mem_cons_self ..)
    have hms : ∀ k ∈ ms, 0 < k := fun k hk ↦ hparts k (List.mem_cons_of_mem m hk)
    have hfun : addPartsEval f ms = Combinatorics.weightedPartitionCount (addPartsWeight α ms) :=
      funext (addPartsEval_eq_weightedPartitionCount hf hms)
    rw [addPartsEval, hfun]
    exact addSinglePartCount_eq_weightedPartitionCount (addPartsWeight α ms) hm (n + 1) n
      (Nat.lt_succ_self n)

/-- Fast verified evaluation bridge: if `α` agrees with `addPartsWeight α₀ parts` on `1 ≤ m ≤ n`,
then `Combinatorics.weightedPartitionCount α n = addPartsEval f parts n`. -/
theorem weightedPartitionCount_eq_addPartsEval {α α₀ : ℕ → ℕ} {f : ℕ → ℕ}
    (hf : ∀ k, f k = Combinatorics.weightedPartitionCount α₀ k)
    {parts : List ℕ} (hparts : ∀ m ∈ parts, 0 < m) {n : ℕ}
    (hcongr : ∀ m, 1 ≤ m → m ≤ n → α m = addPartsWeight α₀ parts m) :
    Combinatorics.weightedPartitionCount α n = addPartsEval f parts n := by
  rw [Combinatorics.weightedPartitionCount_congr hcongr,
    ← addPartsEval_eq_weightedPartitionCount hf hparts n]

end FastPartitionEval

end Papers.arxiv_2305_14988
