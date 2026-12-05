module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_03157.RootedDecomp

/-!
# Generating Series for Rooted Trees and $S$-Trees

Formalization of the generating series $r(X)$ for unlabeled finite vertex-rooted trees, its
plethystic exponential functional equation, successive substitution via degree-$n$ truncations, the
Otter–Cayley divisor-sum recurrence, fast quadratic-time dynamic-programming evaluation and OEIS
A000081 initial coefficients, together with the generating series $s(X)$ for unlabeled $S$-trees,
its cardinality-filtered and plethystic functional equations, fast dynamic-programming evaluation,
and the degree-$4$ analysis of the substitution note on $r(X / (1 + X))$ from Ira M. Gessel,
*Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees* (`arXiv:2305.03157v1`).

## Main declarations
- `Papers.arxiv_2305_03157.rootedTreeSeries`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries`,
  `Papers.arxiv_2305_03157.constantCoeff_rootedTreeSeries`,
  `Papers.arxiv_2305_03157.rootedTreeSeries_eq_X_mul_homogSymmTotal`,
  `Papers.arxiv_2305_03157.rootedTreeSeries_eq_X_mul_exp_tsum`: generating series $r(X)$ for
  unlabeled rooted trees and functional equation
  $r(X) = X h[r(X)] = X \exp(\sum_{k=1}^\infty r(X^k) / k)$.
- `Papers.arxiv_2305_03157.rootedTreeTruncSeries`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeTruncSeries`,
  `Papers.arxiv_2305_03157.constantCoeff_rootedTreeTruncSeries`,
  `Papers.arxiv_2305_03157.coeff_succ_rootedTreeSeries_eq_exp_sum`,
  `Papers.arxiv_2305_03157.coeff_succ_rootedTreeSeries_eq_exp_sum_trunc`: degree-$n$ truncation
  $r^{(n)}(X)$ and successive-substitution coefficient formulas.
- `Papers.arxiv_2305_03157.mul_coeff_rootedTreeSeries_succ_succ`,
  `Papers.arxiv_2305_03157.mul_natCard_unlabeledRootedTree_succ_succ`,
  `Papers.arxiv_2305_03157.rootedTreeCount`,
  `Papers.arxiv_2305_03157.rootedTreeCount_eq_natCard`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries_eq_rootedTreeCount`,
  `Papers.arxiv_2305_03157.rootedTreeCount_oeis_a000081`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries_oeis_a000081`: Otter–Cayley divisor-sum
  recurrence, quadratic-time `rootedTreeCount`, and OEIS A000081.
- `Papers.arxiv_2305_03157.sTreeSeries`, `Papers.arxiv_2305_03157.coeff_sTreeSeries`,
  `Papers.arxiv_2305_03157.constantCoeff_sTreeSeries`,
  `Papers.arxiv_2305_03157.hasSum_sTreeSeries_card_ne_one`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_tsum_card_ne_one`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_homogSymmTotal_sub`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_exp_tsum_sub`,
  `Papers.arxiv_2305_03157.one_add_X_mul_sTreeSeries`,
  `Papers.arxiv_2305_03157.sTreeCount`, `Papers.arxiv_2305_03157.sTreeCount_eq_natCard`,
  `Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_sTreeCount`: $S$-tree series $s(X)$, functional
  equations, and quadratic-time `sTreeCount`.
- `Papers.arxiv_2305_03157.xDivOneAddX`, `Papers.arxiv_2305_03157.one_add_X_mul_xDivOneAddX`,
  `Papers.arxiv_2305_03157.coeff_xDivOneAddX`, `Papers.arxiv_2305_03157.hasSubst_xDivOneAddX`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_xDivOneAddX_mul_homogSymmTotal`,
  `Papers.arxiv_2305_03157.isSTree_clawGraph_three`, `Papers.arxiv_2305_03157.sTreeCount_four`,
  `Papers.arxiv_2305_03157.coeff_four_sTreeSeries`,
  `Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_subst_xDivOneAddX_of_le_three`,
  `Papers.arxiv_2305_03157.coeff_four_rootedTreeSeries_subst_xDivOneAddX`,
  `Papers.arxiv_2305_03157.sTreeSeries_ne_rootedTreeSeries_subst_xDivOneAddX`: formal series
  $X / (1 + X)$, rewritten identity $s(X) = \frac{X}{1 + X} h[s(X)]$, degree-$\le 3$ match, and
  degree-$4$ split.

## Source correspondence
Source file: `hunting-5-2-23-for_arXiv.tex` (`arXiv:2305.03157v1`):
- Section 4.1 (`\label{s-rootedgf}`, lines 379–391) and Equation (2) (`\label{e-R}`, line 384):
  `Papers.arxiv_2305_03157.rootedTreeSeries`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries`,
  `Papers.arxiv_2305_03157.constantCoeff_rootedTreeSeries`,
  `Papers.arxiv_2305_03157.rootedTreeSeries_eq_X_mul_homogSymmTotal`,
  `Papers.arxiv_2305_03157.rootedTreeSeries_eq_X_mul_exp_tsum`.
- Section 4.1 successive substitution (lines 392–398):
  `Papers.arxiv_2305_03157.rootedTreeTruncSeries`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeTruncSeries`,
  `Papers.arxiv_2305_03157.coeff_succ_rootedTreeSeries_eq_exp_sum`,
  `Papers.arxiv_2305_03157.coeff_succ_rootedTreeSeries_eq_exp_sum_trunc`.
- Section 4.1 exponential derivative recurrence (`\label{e-exprec}`, lines 400–410) and OEIS
  A000081 (lines 411–422): `Papers.arxiv_2305_03157.mul_coeff_rootedTreeSeries_succ_succ`,
  `Papers.arxiv_2305_03157.mul_natCard_unlabeledRootedTree_succ_succ`,
  `Papers.arxiv_2305_03157.rootedTreeCount`,
  `Papers.arxiv_2305_03157.rootedTreeCount_eq_natCard`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries_eq_rootedTreeCount`,
  `Papers.arxiv_2305_03157.rootedTreeCount_oeis_a000081`,
  `Papers.arxiv_2305_03157.coeff_rootedTreeSeries_oeis_a000081`.
- Section 5 $S$-tree series and Equation (4) (`\label{e-S}`, lines 559–566 and 575–577):
  `Papers.arxiv_2305_03157.sTreeSeries`,
  `Papers.arxiv_2305_03157.hasSum_sTreeSeries_card_ne_one`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_tsum_card_ne_one`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_homogSymmTotal_sub`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_exp_tsum_sub`,
  `Papers.arxiv_2305_03157.one_add_X_mul_sTreeSeries`,
  `Papers.arxiv_2305_03157.sTreeCount`, `Papers.arxiv_2305_03157.sTreeCount_eq_natCard`,
  `Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_sTreeCount`.
- Section 5, Footnote 4 (lines 560–562): `Papers.arxiv_2305_03157.xDivOneAddX`,
  `Papers.arxiv_2305_03157.sTreeSeries_eq_xDivOneAddX_mul_homogSymmTotal`,
  `Papers.arxiv_2305_03157.isSTree_clawGraph_three`, `Papers.arxiv_2305_03157.sTreeCount_four`,
  `Papers.arxiv_2305_03157.coeff_four_sTreeSeries`,
  `Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_subst_xDivOneAddX_of_le_three`,
  `Papers.arxiv_2305_03157.coeff_four_rootedTreeSeries_subst_xDivOneAddX`,
  `Papers.arxiv_2305_03157.sTreeSeries_ne_rootedTreeSeries_subst_xDivOneAddX`.

## Formalization Notes
- **Section 5, Footnote 4 (`hunting-5-2-23-for_arXiv.tex`, lines 560–562, `arXiv:2305.03157v1`)**:
  Footnote 4 rewrites the $S$-tree functional equation $s(x) = x(h[s(x)] - s(x))$ as
  $s(x) = \bigl(x / (1 + x)\bigr) h[s(x)]$ (which holds identically; see
  `Papers.arxiv_2305_03157.sTreeSeries_eq_xDivOneAddX_mul_homogSymmTotal`) and then remarks that
  comparing with $r(x) = x h[r(x)]$ yields $s(x) = r\bigl(x / (1 + x)\bigr)$ (also referring to the
  section label `\ref{s-unrooted}` rather than Section 4.1). Because the plethystic operator
  $h[f(x)] = \exp\!\bigl(\sum_{k=1}^\infty f(x^k) / k\bigr)$ substitutes $x \mapsto x^k$ into the
  argument series, it does not commute with $x \mapsto u(x) := x / (1 + x)$: for $k = 2$,
  $u(x)^2 = x^2 - 2 x^3 + \cdots$ differs at degree $3$ from $u(x^2) = x^2 - x^4 + \cdots$.
  Consequently $s(x)$ and $r\bigl(x / (1 + x)\bigr)$ agree through degree $3$
  (`Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_subst_xDivOneAddX_of_le_three`, both expanding
  as $x + x^3 + O(x^4)$), but diverge at degree $4$: the $3$-leaf star graph `clawGraph 3` rooted
  at its center is a $4$-vertex $S$-tree (`Papers.arxiv_2305_03157.isSTree_clawGraph_three`)
  giving $[x^4] s(x) = 1$ (`Papers.arxiv_2305_03157.coeff_four_sTreeSeries`), whereas
  $[x^4] r\bigl(x / (1 + x)\bigr) = 0$
  (`Papers.arxiv_2305_03157.coeff_four_rootedTreeSeries_subst_xDivOneAddX`), so
  $s(x) \neq r\bigl(x / (1 + x)\bigr)$
  (`Papers.arxiv_2305_03157.sTreeSeries_ne_rootedTreeSeries_subst_xDivOneAddX`). This remark is
  confined to Footnote 4 and is not used in the proof of the main enumeration formula of Section 5,
  which uses $s(x) = x(h[s(x)] - s(x))$ directly.
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open Combinatorics PowerSeries SimpleGraph
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Auxiliary Substitution Congruence Lemmas and $X / (1 + X)$ -/

private theorem coeff_subst_congr_right {R : Type*} [CommRing R] (f : R⟦X⟧) {g₁ g₂ : R⟦X⟧}
    (hg₁ : g₁.constantCoeff = 0) (hg₂ : g₂.constantCoeff = 0) {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → coeff m g₁ = coeff m g₂) :
    coeff n (f.subst g₁) = coeff n (f.subst g₂) := by
  rw [Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength f hg₁ n,
    Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength f hg₂ n]
  refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg (coeff ℓ f * ·) ?_
  refine Finset.sum_congr rfl fun K hK ↦ congrArg List.prod (List.map_congr_left fun m hm ↦ ?_)
  obtain ⟨_, hpos, hsum⟩ := Combinatorics.mem_posCompositionsOfLength_iff.mp hK
  exact h m (hpos m hm) (hsum ▸ List.le_sum_of_mem hm)

private theorem coeff_subst_congr_left {R : Type*} [CommRing R] {f₁ f₂ g : R⟦X⟧}
    (hg : g.constantCoeff = 0) {n : ℕ} (h : ∀ ℓ ≤ n, coeff ℓ f₁ = coeff ℓ f₂) :
    coeff n (f₁.subst g) = coeff n (f₂.subst g) := by
  rw [Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength f₁ hg n,
    Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength f₂ hg n]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [h ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))]

/-- The formal power series $\frac{X}{1 + X} = X (1 + X)^{-1} = \sum_{n=1}^\infty (-1)^{n-1} X^n$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def xDivOneAddX : ℚ⟦X⟧ := X * invOfUnit (1 + X) 1
/-- Definitional unfolding of `Papers.arxiv_2305_03157.xDivOneAddX`. -/
theorem xDivOneAddX_def : xDivOneAddX = X * invOfUnit (1 + X) 1 := rfl
/-- Defining multiplicative identity $(1 + X) \cdot \frac{X}{1 + X} = X$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_add_X_mul_xDivOneAddX : (1 + X) * xDivOneAddX = X := by
  rw [xDivOneAddX_def, mul_left_comm, mul_invOfUnit (1 + X) 1 (by simp), mul_one]
@[simp] theorem constantCoeff_xDivOneAddX : constantCoeff xDivOneAddX = 0 := by
  simp [xDivOneAddX_def]
/-- `xDivOneAddX` has zero constant term and therefore admits formal power-series substitution. -/
theorem hasSubst_xDivOneAddX : HasSubst xDivOneAddX :=
  .of_constantCoeff_zero' constantCoeff_xDivOneAddX

private theorem invOfUnit_one_add_X_eq_mk :
    invOfUnit (1 + X : ℚ⟦X⟧) 1 = mk fun k ↦ (-1 : ℚ) ^ k := by
  let g : ℚ⟦X⟧ := mk fun k ↦ (-1 : ℚ) ^ k
  have hmul : g * (1 + X) = 1 := by
    ext (_ | m) <;> simp [g, mul_add, coeff_succ_mul_X, pow_succ]
  calc invOfUnit (1 + X : ℚ⟦X⟧) 1 = (g * (1 + X)) * invOfUnit (1 + X) 1 := by rw [hmul, one_mul]
    _ = g := by rw [mul_assoc, mul_invOfUnit (1 + X) 1 (by simp), mul_one]

@[simp, grind =] theorem coeff_xDivOneAddX (n : ℕ) :
    coeff n xDivOneAddX = if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) := by
  rw [xDivOneAddX_def, invOfUnit_one_add_X_eq_mk]
  cases n with
  | zero => simp
  | succ m => simp [coeff_succ_X_mul]

/-! ### Unlabeled Rooted-Tree Generating Series $r(X)$ and Functional Equation -/

private theorem sizeGeneratingSeries_unit_const_one (R : Type*) [Semiring R] :
    sizeGeneratingSeries R (fun _ : Unit ↦ 1) = PowerSeries.X := by
  ext n; rw [coeff_sizeGeneratingSeries, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn; rw [ite_eq_left rfl]
    have : Unique {u : Unit // 1 = 1} := ⟨⟨(), rfl⟩, fun ⟨(), _⟩ ↦ rfl⟩
    rw [Nat.card_unique, Nat.cast_one]
  · rw [ite_eq_right hn]
    have : IsEmpty {u : Unit // 1 = n} := ⟨fun ⟨_, h⟩ ↦ hn h.symm⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- The formal generating series
$r(X) = \sum_{n=1}^\infty |\{t \in \mathrm{UnlabeledRootedTree} \mid |t| = n\}|\, X^n
\in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled finite vertex-rooted trees by vertex count. -/
noncomputable def rootedTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ UnlabeledRootedTree.size
/-- Definitional unfolding of `Papers.arxiv_2305_03157.rootedTreeSeries`. -/
theorem rootedTreeSeries_def :
    rootedTreeSeries = sizeGeneratingSeries ℚ UnlabeledRootedTree.size := rfl
@[simp, grind =] theorem coeff_rootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n rootedTreeSeries =
      (Nat.card {t : UnlabeledRootedTree // t.size = n} : ℚ) := by
  rw [rootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_rootedTreeSeries :
    PowerSeries.constantCoeff rootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ UnlabeledRootedTree.size_pos

/-- **Functional equation for the rooted-tree generating series (`homogSymmTotal` form)**:
$r(X) = X h[r(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem rootedTreeSeries_eq_X_mul_homogSymmTotal :
    rootedTreeSeries = PowerSeries.X * homogSymmTotal rootedTreeSeries := by
  let sU : Unit → ℕ := fun _ ↦ 1
  let sM : Multiset UnlabeledRootedTree → ℕ := multisetSize UnlabeledRootedTree.size
  have hfibM : HasFiniteSizeFibers sM :=
    hasFiniteSizeFibers_multisetSize_iff.mpr
      ⟨hasFiniteSizeFibers_unlabeledRootedTree_size, UnlabeledRootedTree.size_pos⟩
  have h1 : rootedTreeSeries =
      sizeGeneratingSeries ℚ (fun p : Unit × Multiset UnlabeledRootedTree ↦
        sU p.1 + sM p.2) := by
    rw [rootedTreeSeries_def]
    exact sizeGeneratingSeries_congr_equiv ℚ
      unlabeledRootedTreeEquivUnitProdMultiset
      (fun t ↦ (size_eq_unlabeledRootedTreeEquivUnitProdMultiset t).symm)
  have h2 := sizeGeneratingSeries_prod ℚ
    (hasFiniteSizeFibers_of_finite sU) hfibM
  conv_lhs => rw [h1, h2, sizeGeneratingSeries_unit_const_one]
  dsimp only [sM]
  rw [sizeGeneratingSeries_multiset_eq_homogSymmTotal
    hasFiniteSizeFibers_unlabeledRootedTree_size UnlabeledRootedTree.size_pos,
    ← rootedTreeSeries_def]

/-- **Functional equation for the rooted-tree generating series (plethystic exponential `tsum`
form)**:
$$r(X) = X \exp\!\left(\sum_{k=1}^\infty \frac{r(X^k)}{k}\right)$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem rootedTreeSeries_eq_X_mul_exp_tsum :
    rootedTreeSeries =
      PowerSeries.X *
        (PowerSeries.exp ℚ).subst
          (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero rootedTreeSeries) := by
  rw [← homogSymmTotal_def, ← rootedTreeSeries_eq_X_mul_homogSymmTotal]

private theorem homogSymmTotal_rootedTreeSeries_eq_weightedPartitionSeries :
    homogSymmTotal rootedTreeSeries =
      PowerSeries.weightedPartitionSeries ℚ
        (fun k ↦ Nat.card {t : UnlabeledRootedTree // t.size = k}) := by
  rw [rootedTreeSeries_def,
    ← sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledRootedTree_size UnlabeledRootedTree.size_pos,
    sizeGeneratingSeries_multiset_eq_weightedPartitionSeries ℚ
      hasFiniteSizeFibers_unlabeledRootedTree_size UnlabeledRootedTree.size_pos]

private theorem coeff_succ_rootedTreeSeries_eq_coeff_homogSymmTotal (n : ℕ) :
    PowerSeries.coeff (n + 1) rootedTreeSeries =
      PowerSeries.coeff n (homogSymmTotal rootedTreeSeries) := by
  conv_lhs => rw [rootedTreeSeries_eq_X_mul_homogSymmTotal]
  exact PowerSeries.coeff_succ_X_mul n _

/-! ### Successive Substitution via Truncated Series $r^{(n)}(X)$ -/

/-- The degree-$n$ polynomial truncation $r^{(n)}(X) := \sum_{m=1}^n r_m X^m \in
\mathbb{Q}\llbracket X \rrbracket$ of `rootedTreeSeries`. -/
noncomputable def rootedTreeTruncSeries (n : ℕ) : ℚ⟦X⟧ :=
  ∑ m ∈ Finset.Icc 1 n, PowerSeries.C (PowerSeries.coeff m rootedTreeSeries) * PowerSeries.X ^ m
/-- Definitional unfolding of `Papers.arxiv_2305_03157.rootedTreeTruncSeries`. -/
theorem rootedTreeTruncSeries_def (n : ℕ) :
    rootedTreeTruncSeries n =
      ∑ m ∈ Finset.Icc 1 n,
        PowerSeries.C (PowerSeries.coeff m rootedTreeSeries) * PowerSeries.X ^ m := rfl

@[simp, grind =] theorem coeff_rootedTreeTruncSeries (n m : ℕ) :
    PowerSeries.coeff m (rootedTreeTruncSeries n) =
      if m ≤ n then PowerSeries.coeff m rootedTreeSeries else 0 := by
  rw [rootedTreeTruncSeries_def, map_sum]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ite_eq_left (Nat.zero_le n), PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_rootedTreeSeries]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : 0 ≠ k := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hk0, mul_zero]
  · by_cases hmn : m ≤ n
    · have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hmn⟩
      rw [ite_eq_left hmn, Finset.sum_eq_single m]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      · intro k _ hkm
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hkm.symm, mul_zero]
      · exact fun hnot ↦ absurd hmem hnot
    · rw [ite_eq_right hmn]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hmk : m ≠ k := by have := (Finset.mem_Icc.mp hk).2; omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hmk, mul_zero]

@[simp] theorem constantCoeff_rootedTreeTruncSeries (n : ℕ) :
    PowerSeries.constantCoeff (rootedTreeTruncSeries n) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rootedTreeTruncSeries,
    ite_eq_left (Nat.zero_le n), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_rootedTreeSeries]

/-- **Successive-substitution coefficient formula (finite plethystic sum)**: for every
$n \in \mathbb{N}$, $[X^{n+1}] r(X)$ agrees with the coefficient of $X^{n+1}$ in
$X \exp\!\bigl(\sum_{k=1}^n \frac{r(X^k)}{k}\bigr)$. -/
theorem coeff_succ_rootedTreeSeries_eq_exp_sum (n : ℕ) :
    PowerSeries.coeff (n + 1) rootedTreeSeries =
      PowerSeries.coeff (n + 1)
        (PowerSeries.X *
          (PowerSeries.exp ℚ).subst
            (∑ k ∈ (Finset.Icc 1 n).attach,
              ((k.1 : ℚ)⁻¹) •
                PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
                  rootedTreeSeries)) := by
  rw [coeff_succ_rootedTreeSeries_eq_coeff_homogSymmTotal,
    homogSymmTotal_eq_plethysticExp constantCoeff_rootedTreeSeries,
    PowerSeries.plethysticExp_def, PowerSeries.coeff_succ_X_mul]
  let S : ℚ⟦X⟧ := ∑ k ∈ (Finset.Icc 1 n).attach,
    ((k.1 : ℚ)⁻¹) •
      PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega) rootedTreeSeries
  have hS0 : S.constantCoeff = 0 := by
    dsimp [S]; rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  refine coeff_subst_congr_right (PowerSeries.exp ℚ)
    (PowerSeries.constantCoeff_divisorTransform _) hS0 fun m hm1 hmn ↦ ?_
  rw [PowerSeries.coeff_divisorTransform, ite_eq_right (by omega : m ≠ 0)]
  dsimp [S]; rw [map_sum]
  have hfilter : m.divisors = (Finset.Icc 1 n).filter (· ∣ m) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hdm, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hdm hm1, (Nat.le_of_dvd hm1 hdm).trans hmn⟩, hdm⟩,
      fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩⟩
  symm
  calc (∑ k ∈ (Finset.Icc 1 n).attach,
          PowerSeries.coeff m (((k.1 : ℚ)⁻¹) •
            PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega) rootedTreeSeries))
      = ∑ k ∈ (Finset.Icc 1 n).attach,
          if k.1 ∣ m then ((k.1 : ℚ)⁻¹) * PowerSeries.coeff (m / k.1) rootedTreeSeries else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, PowerSeries.coeff_expand]; split_ifs <;> simp
    _ = ∑ d ∈ Finset.Icc 1 n,
          if d ∣ m then ((d : ℚ)⁻¹) * PowerSeries.coeff (m / d) rootedTreeSeries else 0 :=
        Finset.sum_attach (Finset.Icc 1 n)
          (fun d ↦ if d ∣ m then ((d : ℚ)⁻¹) * PowerSeries.coeff (m / d) rootedTreeSeries else 0)
    _ = ∑ d ∈ m.divisors,
          algebraMap ℚ ℚ (1 / (d : ℚ)) * PowerSeries.coeff (m / d) rootedTreeSeries := by
        rw [hfilter, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]

/-- **Successive-substitution coefficient formula via degree-$n$ truncations**: for every
$n \in \mathbb{N}$, $[X^{n+1}] r(X)$ is completely determined by $r^{(n)}(X)$ as the coefficient of
$X^{n+1}$ in $X \exp\!\bigl(\sum_{k=1}^n \frac{r^{(n)}(X^k)}{k}\bigr)$. -/
theorem coeff_succ_rootedTreeSeries_eq_exp_sum_trunc (n : ℕ) :
    PowerSeries.coeff (n + 1) rootedTreeSeries =
      PowerSeries.coeff (n + 1)
        (PowerSeries.X *
          (PowerSeries.exp ℚ).subst
            (∑ k ∈ (Finset.Icc 1 n).attach,
              ((k.1 : ℚ)⁻¹) •
                PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
                  (rootedTreeTruncSeries n))) := by
  rw [coeff_succ_rootedTreeSeries_eq_exp_sum, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul]
  have h0₁ : (∑ k ∈ (Finset.Icc 1 n).attach,
      ((k.1 : ℚ)⁻¹) •
        PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
          rootedTreeSeries).constantCoeff = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have h0₂ : (∑ k ∈ (Finset.Icc 1 n).attach,
      ((k.1 : ℚ)⁻¹) •
        PowerSeries.expand k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)
          (rootedTreeTruncSeries n)).constantCoeff = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  refine coeff_subst_congr_right (PowerSeries.exp ℚ) h0₁ h0₂ fun m _ hmn ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  congr 1; split_ifs with hkd
  · rw [coeff_rootedTreeTruncSeries, ite_eq_left ((Nat.div_le_self m k.1).trans hmn)]
  · rfl

/-! ### Otter–Cayley Divisor-Sum Recurrence, Fast `rootedTreeCount`, and OEIS A000081 -/

/-- **Otter–Cayley divisor-sum recurrence (`ℚ⟦X⟧` coefficient form)**: for every $n \in \mathbb{N}$,
$$(n + 1) r_{n+2} = \sum_{k=0}^n (k + 1) \left(\sum_{d \mid (k + 1)} \frac{r_{(k+1)/d}}{d}\right)
  r_{n + 1 - k},$$
obtained by specializing `mul_coeff_succ_eq_sum_of_eq_subst_exp` to
$g(X) = h[r(X)]$ and $f(X) = \sum_{k=1}^\infty \frac{r(X^k)}{k}$. -/
theorem mul_coeff_rootedTreeSeries_succ_succ (n : ℕ) :
    ((n + 1 : ℚ) * PowerSeries.coeff (n + 2) rootedTreeSeries) =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℚ) *
          (∑ d ∈ (k + 1).divisors,
            ((d : ℚ)⁻¹) * PowerSeries.coeff ((k + 1) / d) rootedTreeSeries) *
          PowerSeries.coeff (n + 1 - k) rootedTreeSeries) := by
  let g := homogSymmTotal rootedTreeSeries
  let f := PowerSeries.divisorTransform rootedTreeSeries
  have hf0 : f.constantCoeff = 0 := PowerSeries.constantCoeff_divisorTransform _
  have hg : g = (PowerSeries.exp ℚ).subst f := by
    dsimp [g, f]
    rw [homogSymmTotal_eq_plethysticExp constantCoeff_rootedTreeSeries,
      PowerSeries.plethysticExp_def]
  have hrec := mul_coeff_succ_eq_sum_of_eq_subst_exp hf0 hg n
  rw [coeff_succ_rootedTreeSeries_eq_coeff_homogSymmTotal (n + 1), hrec]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : n + 1 - k = n - k + 1 := by rw [Finset.mem_range] at hk; omega
  rw [hsub, coeff_succ_rootedTreeSeries_eq_coeff_homogSymmTotal (n - k)]
  congr 1; congr 1; dsimp [f]
  rw [PowerSeries.coeff_divisorTransform, ite_eq_right k.succ_ne_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]

/-- **Otter–Cayley divisor-sum recurrence (combinatorial `Nat.card` form)**: for every
$n \in \mathbb{N}$,
$$(n + 1)\, r_{n+2} = \sum_{k=1}^{n+1} \left(\sum_{d \mid k} d\, r_d\right) r_{n + 2 - k}.$$ -/
theorem mul_natCard_unlabeledRootedTree_succ_succ (n : ℕ) :
    (n + 1) * Nat.card {t : UnlabeledRootedTree // t.size = n + 2} =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (∑ d ∈ k.divisors, d * Nat.card {t : UnlabeledRootedTree // t.size = d}) *
          Nat.card {t : UnlabeledRootedTree // t.size = n + 2 - k} := by
  refine Nat.cast_injective (R := ℚ) ?_
  push_cast
  rw [← coeff_rootedTreeSeries, mul_coeff_rootedTreeSeries_succ_succ n]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun k _ ↦ ?_)
  have hsub : n + 1 - k = n + 2 - (k + 1) := by omega
  rw [hsub, coeff_rootedTreeSeries]; congr 1
  rw [Finset.mul_sum,
    ← Nat.sum_div_divisors (k + 1)
      (fun c ↦ (c : ℚ) * (Nat.card {t : UnlabeledRootedTree // t.size = c} : ℚ))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ k + 1 := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hmul_eq : ((k : ℚ) + 1) = (((k + 1) / d : ℕ) : ℚ) * (d : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
  rw [coeff_rootedTreeSeries, ← mul_assoc, hmul_eq, mul_inv_cancel_right₀ hd0]

/-- Strictly evaluate `n : ℕ` via `Nat.casesOn` before passing its value to `f`, preventing thunk
build-up during kernel reduction. -/
def withStrictNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) fun k ↦ f (k + 1)
@[simp] theorem withStrictNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : withStrictNat n f = f n := by
  cases n <;> rfl

/-- Tail-recursive `Nat` scan over `[α(d), α(d - 1), ..., α(1)]` accumulating
$\mathrm{acc} + \sum_{j=1,\, j \mid m}^d j\,\alpha(j)$. -/
def divisorSumRevScan (m : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | d, a :: as, acc =>
    withStrictNat (if m % d = 0 then acc + d * a else acc) (divisorSumRevScan m (d - 1) as)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.divisorSumRevScan`. -/
theorem divisorSumRevScan_def (m d : ℕ) (l : List ℕ) (acc : ℕ) :
    divisorSumRevScan m d l acc = match d, l with
      | _, [] => acc
      | d, a :: as =>
        withStrictNat (if m % d = 0 then acc + d * a else acc)
          (divisorSumRevScan m (d - 1) as) := by
  cases l <;> rfl

/-- Tail-recursive inner product $\mathrm{acc} + \sum_i x_i y_i$ on equal-length `Nat` lists. -/
def listDotProd : List ℕ → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => withStrictNat (acc + x * y) (listDotProd xs ys)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.listDotProd`. -/
theorem listDotProd_def (xs ys : List ℕ) (acc : ℕ) :
    listDotProd xs ys acc = match xs, ys with
      | [], _ => acc
      | _, [] => acc
      | x :: xs', y :: ys' => withStrictNat (acc + x * y) (listDotProd xs' ys') := by
  cases xs <;> cases ys <;> rfl

/-- Shared quadratic-time dynamic-programming state `(a_{m+1}, revA_m, revSig_m, revH_m)` for
self-referential Euler-product recurrences $a_{m+2} = \mathrm{nextFn}(a_{m+1}, p_a(m+1))$. -/
def treePartitionDP (nextFn : ℕ → ℕ → ℕ) (a₁ : ℕ) : ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0 => (a₁, [], [], [1])
  | m + 1 =>
    match treePartitionDP nextFn a₁ m with
    | (aCur, revA, revSig, revH) =>
      let revA' := aCur :: revA
      withStrictNat (divisorSumRevScan (m + 1) (m + 1) revA' 0) fun sigNew ↦
        let revSig' := sigNew :: revSig
        withStrictNat (listDotProd revSig' revH.reverse 0 / (m + 1)) fun hNew ↦
          withStrictNat (nextFn aCur hNew) fun aNext ↦ (aNext, revA', revSig', hNew :: revH)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.treePartitionDP` at `0`. -/
theorem treePartitionDP_zero (nextFn : ℕ → ℕ → ℕ) (a₁ : ℕ) :
    treePartitionDP nextFn a₁ 0 = (a₁, [], [], [1]) := rfl

private def revPosPrefix (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => f (k + 1) :: revPosPrefix f k

private def revNatPrefix (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [f 0]
  | k + 1 => f (k + 1) :: revNatPrefix f k

private theorem divisorSumRevScan_revPosPrefix (α : ℕ → ℕ) (m k acc : ℕ) :
    divisorSumRevScan m k (revPosPrefix α k) acc =
      acc + ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ m), d * α d := by
  induction k generalizing acc with
  | zero => simp [divisorSumRevScan, revPosPrefix]
  | succ d ih =>
    simp only [divisorSumRevScan, revPosPrefix, withStrictNat_eq, Nat.add_sub_cancel, ih]
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [hIcc, Finset.filter_insert]
    have hdvd_iff : m % (d + 1) = 0 ↔ d + 1 ∣ m := Nat.dvd_iff_mod_eq_zero.symm
    by_cases hd : d + 1 ∣ m
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd, Finset.sum_insert
        (fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1)]; omega
    · rw [ite_eq_right (fun h ↦ hd (hdvd_iff.mp h)), ite_eq_right hd]

private theorem reverse_revNatPrefix_eq_map_range (f : ℕ → ℕ) (m : ℕ) :
    (revNatPrefix f m).reverse = (List.range (m + 1)).map f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [revNatPrefix, List.reverse_cons, ih, List.range_succ, List.map_append, List.map_cons,
      List.map_nil]

private theorem listDotProd_eq_sum_range (xs ys : List ℕ) (hxy : xs.length = ys.length) (acc : ℕ) :
    listDotProd xs ys acc =
      acc + ∑ i ∈ Finset.range xs.length, xs.getD i 0 * ys.getD i 0 := by
  induction xs generalizing ys acc with
  | nil => simp [listDotProd]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      rw [listDotProd, withStrictNat_eq, ih ys hxy, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]; omega

private theorem length_revPosPrefix (f : ℕ → ℕ) (k : ℕ) : (revPosPrefix f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [revPosPrefix, ih]

private theorem getD_revPosPrefix (f : ℕ → ℕ) (k i : ℕ) (hi : i < k) :
    (revPosPrefix f k).getD i 0 = f (k - i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [revPosPrefix]
    | succ j =>
      simp only [revPosPrefix, List.getD_cons_succ, Nat.succ_sub_succ]; exact ih j (by omega)

private theorem treePartitionDP_spec {nextFn : ℕ → ℕ → ℕ} {a₁ : ℕ} {α : ℕ → ℕ}
    (h1 : α 1 = a₁)
    (hrec : ∀ m : ℕ,
      α (m + 2) = nextFn (α (m + 1)) (Combinatorics.weightedPartitionCount α (m + 1)))
    (m : ℕ) :
    treePartitionDP nextFn a₁ m =
      (α (m + 1), revPosPrefix α m, revPosPrefix (Combinatorics.weightedDivisorSum α) m,
        revNatPrefix (Combinatorics.weightedPartitionCount α) m) := by
  induction m with
  | zero => simp [treePartitionDP, revPosPrefix, revNatPrefix, h1]
  | succ k ih =>
    simp only [treePartitionDP, ih, withStrictNat_eq]
    have hrevA : α (k + 1) :: revPosPrefix α k = revPosPrefix α (k + 1) := rfl
    have hsig : divisorSumRevScan (k + 1) (k + 1) (revPosPrefix α (k + 1)) 0 =
        Combinatorics.weightedDivisorSum α (k + 1) := by
      rw [divisorSumRevScan_revPosPrefix, zero_add, Combinatorics.weightedDivisorSum_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩, fun ⟨hdm, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hdm (Nat.succ_pos k),
          Nat.le_of_dvd (Nat.succ_pos k) hdm⟩, hdm⟩⟩
    rw [hrevA, hsig]
    have hrevSig :
        Combinatorics.weightedDivisorSum α (k + 1) ::
            revPosPrefix (Combinatorics.weightedDivisorSum α) k =
          revPosPrefix (Combinatorics.weightedDivisorSum α) (k + 1) := rfl
    rw [hrevSig, reverse_revNatPrefix_eq_map_range]
    have hlen :
        (revPosPrefix (Combinatorics.weightedDivisorSum α) (k + 1)).length =
          ((List.range (k + 1)).map (Combinatorics.weightedPartitionCount α)).length := by
      rw [length_revPosPrefix, List.length_map, List.length_range]
    have hdot :
        listDotProd (revPosPrefix (Combinatorics.weightedDivisorSum α) (k + 1))
            ((List.range (k + 1)).map (Combinatorics.weightedPartitionCount α)) 0 =
          (k + 1) * Combinatorics.weightedPartitionCount α (k + 1) := by
      rw [listDotProd_eq_sum_range _ _ hlen 0, zero_add, length_revPosPrefix,
        Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α (k + 1)]
      refine Finset.sum_bij (fun i _ ↦ k + 1 - i)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
        (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨k + 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun i hi ↦ ?_)
      have hlt : i < k + 1 := Finset.mem_range.mp hi
      rw [getD_revPosPrefix _ (k + 1) i hlt, show k + 1 - (k + 1 - i) = i by omega]
      congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]; rfl
    rw [hdot, Nat.mul_div_cancel_left _ (Nat.succ_pos k), ← hrec k]; rfl

/-- Fast quadratic-time total computable count of unlabeled finite vertex-rooted trees on $n$
vertices. -/
def rootedTreeCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => (treePartitionDP (fun _ h ↦ h) 1 m).1
/-- Definitional unfolding of `Papers.arxiv_2305_03157.rootedTreeCount`. -/
theorem rootedTreeCount_def (n : ℕ) :
    rootedTreeCount n = match n with
      | 0 => 0
      | m + 1 => (treePartitionDP (fun _ h ↦ h) 1 m).1 := by
  cases n <;> rfl

/-- `rootedTreeCount n` equals the exact cardinality of isomorphism classes of $n$-vertex rooted
trees. -/
theorem rootedTreeCount_eq_natCard (n : ℕ) :
    rootedTreeCount n = Nat.card {t : UnlabeledRootedTree // t.size = n} := by
  let α : ℕ → ℕ := fun k ↦ Nat.card {t : UnlabeledRootedTree // t.size = k}
  have hrel : ∀ m : ℕ, α (m + 1) = Combinatorics.weightedPartitionCount α m := fun m ↦ by
    refine Nat.cast_injective (R := ℚ) ?_
    dsimp only [α]
    rw [← coeff_rootedTreeSeries, coeff_succ_rootedTreeSeries_eq_coeff_homogSymmTotal,
      homogSymmTotal_rootedTreeSeries_eq_weightedPartitionSeries,
      PowerSeries.coeff_weightedPartitionSeries]
  cases n with
  | zero =>
    have : IsEmpty {t : UnlabeledRootedTree // t.size = 0} := ⟨fun ⟨t, ht⟩ ↦ t.size_pos.ne' ht⟩
    rw [Nat.card_of_isEmpty]; rfl
  | succ m =>
    have hspec := treePartitionDP_spec (nextFn := fun _ h ↦ h) (a₁ := 1) (α := α)
      (by rw [hrel 0, Combinatorics.weightedPartitionCount_zero]) (fun k ↦ hrel (k + 1)) m
    exact congrArg Prod.fst hspec

/-- The $n$-th coefficient of `rootedTreeSeries` equals `(rootedTreeCount n : ℚ)`. -/
theorem coeff_rootedTreeSeries_eq_rootedTreeCount (n : ℕ) :
    PowerSeries.coeff n rootedTreeSeries = (rootedTreeCount n : ℚ) := by
  rw [coeff_rootedTreeSeries, rootedTreeCount_eq_natCard]

/-- Verification of OEIS sequence A000081 for `rootedTreeCount` across $n = 0, \dots, 21$. -/
theorem rootedTreeCount_oeis_a000081 :
    List.ofFn (fun i : Fin 22 ↦ rootedTreeCount i.1) =
      [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811, 235381,
        634847, 1721159, 4688676, 12826228, 35221832] := by decide

/-- Verification of OEIS sequence A000081 for the initial coefficients ($n = 0, \dots, 21$) of
`rootedTreeSeries`. -/
theorem coeff_rootedTreeSeries_oeis_a000081 :
    List.ofFn (fun i : Fin 22 ↦ PowerSeries.coeff i.1 rootedTreeSeries) =
      [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811, 235381,
        634847, 1721159, 4688676, 12826228, 35221832] := by
  simp only [coeff_rootedTreeSeries_eq_rootedTreeCount]; decide

/-! ### $S$-Tree Generating Series $s(X)$, Functional Equations, and `sTreeCount` -/

/-- The formal generating series
$s(X) = \sum_{n=1}^\infty |\{t \in \mathrm{UnlabeledSTree} \mid |t| = n\}|\, X^n
\in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled finite $S$-trees by vertex count. -/
noncomputable def sTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ UnlabeledSTree.size
/-- Definitional unfolding of `Papers.arxiv_2305_03157.sTreeSeries`. -/
theorem sTreeSeries_def :
    sTreeSeries = sizeGeneratingSeries ℚ UnlabeledSTree.size := rfl
@[simp, grind =] theorem coeff_sTreeSeries (n : ℕ) :
    PowerSeries.coeff n sTreeSeries = (Nat.card {t : UnlabeledSTree // t.size = n} : ℚ) := by
  rw [sTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_sTreeSeries :
    PowerSeries.constantCoeff sTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ UnlabeledSTree.size_pos

private theorem homogSymmTotal_sTreeSeries_eq_weightedPartitionSeries :
    homogSymmTotal sTreeSeries =
      PowerSeries.weightedPartitionSeries ℚ
        (fun k ↦ Nat.card {t : UnlabeledSTree // t.size = k}) := by
  rw [sTreeSeries_def,
    ← sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos,
    sizeGeneratingSeries_multiset_eq_weightedPartitionSeries ℚ
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos]

private theorem sizeGeneratingSeries_multiset_sTree_card_ne_one :
    sizeGeneratingSeries ℚ
        (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 1} ↦
          multisetSize UnlabeledSTree.size m.1) =
      homogSymmTotal sTreeSeries - sTreeSeries := by
  classical
  have hfibAll := hasFiniteSizeFibers_multisetSize_iff.mpr
    ⟨hasFiniteSizeFibers_unlabeledSTree_size, UnlabeledSTree.size_pos⟩
  have hfib1 :=
    hasFiniteSizeFibers_multiset_card hasFiniteSizeFibers_unlabeledSTree_size 1
  have hfibNe1 : HasFiniteSizeFibers
      (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 1} ↦
        multisetSize UnlabeledSTree.size m.1) :=
    fun n ↦ (hfibAll n).preimage fun _ _ _ _ h ↦ Subtype.ext h
  have hsplit : sizeGeneratingSeries ℚ (multisetSize UnlabeledSTree.size) =
      sizeGeneratingSeries ℚ
          (fun m : {m : Multiset UnlabeledSTree // m.card = 1} ↦
            multisetSize UnlabeledSTree.size m.1) +
        sizeGeneratingSeries ℚ
          (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 1} ↦
            multisetSize UnlabeledSTree.size m.1) := by
    rw [← sizeGeneratingSeries_sum ℚ hfib1 hfibNe1]
    exact sizeGeneratingSeries_congr_equiv ℚ
      (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 1)).symm
      (fun m ↦ by
        rcases h : (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 1)).symm m with
          x | x <;>
          exact congrArg (multisetSize UnlabeledSTree.size)
            (by simpa [h] using
              (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 1)).apply_symm_apply m))
  rw [sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos,
    sizeGeneratingSeries_multiset_card_one, ← sTreeSeries_def] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

/-- **Functional equation for the $S$-tree generating series (`homogSymmTotal` subtraction form)**:
$s(X) = X \bigl(h[s(X)] - s(X)\bigr)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sTreeSeries_eq_X_mul_homogSymmTotal_sub :
    sTreeSeries = PowerSeries.X * (homogSymmTotal sTreeSeries - sTreeSeries) := by
  let sU : Unit → ℕ := fun _ ↦ 1
  let sM : {m : Multiset UnlabeledSTree // m.card ≠ 1} → ℕ :=
    fun m ↦ multisetSize UnlabeledSTree.size m.1
  have hfibAll := hasFiniteSizeFibers_multisetSize_iff.mpr
    ⟨hasFiniteSizeFibers_unlabeledSTree_size, UnlabeledSTree.size_pos⟩
  have hfibNe1 : HasFiniteSizeFibers sM :=
    fun n ↦ (hfibAll n).preimage fun _ _ _ _ h ↦ Subtype.ext h
  let e : UnlabeledSTree ≃ Unit × {m : Multiset UnlabeledSTree // m.card ≠ 1} :=
    unlabeledSTreeEquivMultiset.trans (Equiv.punitProd _).symm
  have h1 : sTreeSeries = sizeGeneratingSeries ℚ
      (fun p : Unit × {m : Multiset UnlabeledSTree // m.card ≠ 1} ↦ sU p.1 + sM p.2) := by
    rw [sTreeSeries_def]
    exact sizeGeneratingSeries_congr_equiv ℚ e
      (fun t ↦ (size_eq_one_add_multisetSize_unlabeledSTree t).symm)
  have h2 := sizeGeneratingSeries_prod ℚ
    (hasFiniteSizeFibers_of_finite sU) hfibNe1
  conv_lhs => rw [h1, h2, sizeGeneratingSeries_unit_const_one]
  dsimp only [sM]; rw [sizeGeneratingSeries_multiset_sTree_card_ne_one]

/-- **Functional equation for the $S$-tree generating series (plethystic exponential `tsum`
subtraction form)**:
$$s(X) = X \left(\exp\!\left(\sum_{k=1}^\infty \frac{s(X^k)}{k}\right) - s(X)\right)$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sTreeSeries_eq_X_mul_exp_tsum_sub :
    sTreeSeries = PowerSeries.X * ((PowerSeries.exp ℚ).subst
      (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero sTreeSeries) -
        sTreeSeries) := by
  rw [← homogSymmTotal_def, ← sTreeSeries_eq_X_mul_homogSymmTotal_sub]

/-- **Linearized functional equation for $s(X)$**: $(1 + X) s(X) = X h[s(X)]$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_add_X_mul_sTreeSeries :
    (1 + PowerSeries.X) * sTreeSeries = PowerSeries.X * homogSymmTotal sTreeSeries := by
  calc (1 + PowerSeries.X) * sTreeSeries = sTreeSeries + PowerSeries.X * sTreeSeries := by ring
    _ = PowerSeries.X * (homogSymmTotal sTreeSeries - sTreeSeries) +
          PowerSeries.X * sTreeSeries := by
        conv_lhs => enter [1]; rw [sTreeSeries_eq_X_mul_homogSymmTotal_sub]
    _ = PowerSeries.X * homogSymmTotal sTreeSeries := by ring

private theorem hasSum_multiset_sTree_card_ne_one :
    HasSum (fun n : {n : ℕ // n ≠ 1} ↦ sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1))
      (homogSymmTotal sTreeSeries - sTreeSeries) := by
  classical
  let H : ℕ → ℚ⟦X⟧ := fun k ↦ sizeGeneratingSeries ℚ
    (fun m : {m : Multiset UnlabeledSTree // m.card = k} ↦
      multisetSize UnlabeledSTree.size m.1)
  have hfull : HasSum H (homogSymmTotal sTreeSeries) := by
    have h := hasSum_sizeGeneratingSeries_multiset_card
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos
    rwa [sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos, ← sTreeSeries_def] at h
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hfull ⊢; intro d
  have hvan : ∀ k ∉ Finset.range (d + 2), PowerSeries.coeff d (H k) = 0 := by
    intro k hk; rw [Finset.mem_range, not_lt] at hk; dsimp [H]
    rw [coeff_sizeGeneratingSeries]
    have : IsEmpty {m : {m : Multiset UnlabeledSTree // m.card = k} //
        multisetSize UnlabeledSTree.size m.1 = d} :=
      ⟨fun ⟨⟨m, hcard⟩, hsize⟩ ↦ by
        dsimp at hsize; have := card_le_multisetSize UnlabeledSTree.size_pos m; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have hsum_full := (hasSum_sum_of_ne_finset_zero hvan).unique (hfull d)
  let toNe1 : {x : ℕ // x ∈ (Finset.range (d + 2)).erase 1} → {n : ℕ // n ≠ 1} :=
    fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  let F : Finset {n : ℕ // n ≠ 1} := ((Finset.range (d + 2)).erase 1).attach.image toNe1
  have hzero : ∀ n ∉ F, PowerSeries.coeff d (H n.1) = 0 := by
    intro n hn; refine hvan n.1 fun hmem ↦ hn ?_
    have herase : n.1 ∈ (Finset.range (d + 2)).erase 1 := Finset.mem_erase.mpr ⟨n.2, hmem⟩
    exact (show toNe1 ⟨n.1, herase⟩ = n from Subtype.ext rfl) ▸
      Finset.mem_image_of_mem toNe1 (Finset.mem_attach _ _)
  have hsum_F : (∑ n ∈ F, PowerSeries.coeff d (H n.1)) =
      PowerSeries.coeff d (homogSymmTotal sTreeSeries - sTreeSeries) := by
    have hinj : ∀ a ∈ ((Finset.range (d + 2)).erase 1).attach,
        ∀ b ∈ ((Finset.range (d + 2)).erase 1).attach, toNe1 a = toNe1 b → a = b :=
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Finset.sum_image hinj]; dsimp only [toNe1]
    rw [Finset.sum_attach ((Finset.range (d + 2)).erase 1) (fun k ↦ PowerSeries.coeff d (H k))]
    have hadd := Finset.sum_erase_add (Finset.range (d + 2)) (fun k ↦ PowerSeries.coeff d (H k))
      (a := 1) (Finset.mem_range.mpr (by omega))
    have hH1 : H 1 = sTreeSeries := by
      dsimp [H]; rw [sizeGeneratingSeries_multiset_card_one, ← sTreeSeries_def]
    rw [hsum_full, hH1] at hadd; rw [map_sub]; linarith
  rw [← hsum_F]; exact hasSum_sum_of_ne_finset_zero hzero

/-- **Cardinality-stratified infinite-sum representation of $s(X)$ (`HasSum` form)**:
$s(X) = \sum_{n \neq 1} X h_n[s(X)]$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_sTreeSeries_card_ne_one :
    HasSum (fun n : {n : ℕ // n ≠ 1} ↦ PowerSeries.X * sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1)) sTreeSeries := by
  have hsub := hasSum_multiset_sTree_card_ne_one
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsub ⊢
  rw [sTreeSeries_eq_X_mul_homogSymmTotal_sub]; intro d
  cases d with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul]
    exact hasSum_zero
  | succ m => simp only [PowerSeries.coeff_succ_X_mul]; exact hsub m

/-- **Cardinality-stratified infinite-sum representation of $s(X)$ (`tsum` form)**:
$s(X) = X \sum_{n \neq 1} h_n[s(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sTreeSeries_eq_X_mul_tsum_card_ne_one :
    sTreeSeries = PowerSeries.X * ∑' n : {n : ℕ // n ≠ 1}, sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1) := by
  rw [hasSum_multiset_sTree_card_ne_one.tsum_eq, ← sTreeSeries_eq_X_mul_homogSymmTotal_sub]

/-- Fast quadratic-time total computable count of unlabeled finite $S$-trees on $n$ vertices. -/
def sTreeCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => (treePartitionDP (fun a h ↦ h - a) 1 m).1
/-- Definitional unfolding of `Papers.arxiv_2305_03157.sTreeCount`. -/
theorem sTreeCount_def (n : ℕ) :
    sTreeCount n = match n with
      | 0 => 0
      | m + 1 => (treePartitionDP (fun a h ↦ h - a) 1 m).1 := by
  cases n <;> rfl

/-- `sTreeCount n` equals the exact cardinality of isomorphism classes of $n$-vertex $S$-trees. -/
theorem sTreeCount_eq_natCard (n : ℕ) :
    sTreeCount n = Nat.card {t : UnlabeledSTree // t.size = n} := by
  let α : ℕ → ℕ := fun k ↦ Nat.card {t : UnlabeledSTree // t.size = k}
  have hadd : ∀ m : ℕ, α (m + 1) + α m = Combinatorics.weightedPartitionCount α m := fun m ↦ by
    refine Nat.cast_injective (R := ℚ) ?_
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) one_add_X_mul_sTreeSeries
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      homogSymmTotal_sTreeSeries_eq_weightedPartitionSeries,
      PowerSeries.coeff_weightedPartitionSeries, coeff_sTreeSeries, coeff_sTreeSeries] at hcoeff
    exact_mod_cast hcoeff
  have h0 : α 0 = 0 := by
    have : IsEmpty {t : UnlabeledSTree // t.size = 0} := ⟨fun ⟨t, ht⟩ ↦ t.size_pos.ne' ht⟩
    exact Nat.card_of_isEmpty
  cases n with
  | zero => exact h0.symm
  | succ m =>
    have h1 : α 1 = 1 := by
      have h := hadd 0; rw [h0, add_zero, Combinatorics.weightedPartitionCount_zero] at h; exact h
    have hspec := treePartitionDP_spec (nextFn := fun a h ↦ h - a) (a₁ := 1) (α := α)
      h1 (fun k ↦ eq_tsub_of_add_eq (hadd (k + 1))) m
    exact congrArg Prod.fst hspec

/-- The $n$-th coefficient of `sTreeSeries` equals `(sTreeCount n : ℚ)`. -/
theorem coeff_sTreeSeries_eq_sTreeCount (n : ℕ) :
    PowerSeries.coeff n sTreeSeries = (sTreeCount n : ℚ) := by
  rw [coeff_sTreeSeries, sTreeCount_eq_natCard]

/-! ### Footnote 4: Valid Rewritten Equation and Degree-$4$ Counterexample -/

/-- **Rational-factor functional equation for $s(X)$**:
$s(X) = \frac{X}{1 + X} h[s(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sTreeSeries_eq_xDivOneAddX_mul_homogSymmTotal :
    sTreeSeries = xDivOneAddX * homogSymmTotal sTreeSeries := by
  calc sTreeSeries
      = PowerSeries.invOfUnit (1 + PowerSeries.X) 1 * ((1 + PowerSeries.X) * sTreeSeries) := by
        rw [← mul_assoc, PowerSeries.invOfUnit_mul (1 + PowerSeries.X) 1 (by simp), one_mul]
    _ = PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
          (PowerSeries.X * homogSymmTotal sTreeSeries) := by
        rw [one_add_X_mul_sTreeSeries]
    _ = xDivOneAddX * homogSymmTotal sTreeSeries := by
        rw [xDivOneAddX_def]; ring

/-- Concrete $4$-vertex $S$-tree witness: the $3$-leaf claw graph `clawGraph 3` on
`Option (Fin 3)` rooted at its center `none` has root degree $3 \neq 1$ and three leaves of degree
$1 \neq 2$, hence is an $S$-tree. -/
theorem isSTree_clawGraph_three : IsSTree (isTree_clawGraph 3) none := by
  rw [isSTree_iff_degree (isTree_clawGraph 3)]
  refine ⟨by rw [degree_clawGraph_none]; decide, fun v hv ↦ ?_⟩
  rcases v with _ | i
  · exact absurd rfl hv
  · rw [degree_clawGraph_some]; decide

/-- There is a unique unlabeled $S$-tree on $4$ vertices (`sTreeCount 4 = 1`). -/
theorem sTreeCount_four : sTreeCount 4 = 1 := by decide
/-- The degree-$4$ coefficient of `sTreeSeries` equals $1$. -/
theorem coeff_four_sTreeSeries : PowerSeries.coeff 4 sTreeSeries = 1 := by
  rw [coeff_sTreeSeries_eq_sTreeCount, sTreeCount_four]; norm_num

private theorem coeff_rootedTreeSeries_subst_xDivOneAddX_eq_of_le_four {n : ℕ} (hn : n ≤ 4) :
    PowerSeries.coeff n (rootedTreeSeries.subst xDivOneAddX) =
      PowerSeries.coeff n (PowerSeries.X + PowerSeries.X ^ 3 : ℚ⟦X⟧) := by
  let p₄ : ℚ⟦X⟧ :=
    PowerSeries.X + PowerSeries.X ^ 2 + (2 : ℚ) • PowerSeries.X ^ 3 + (4 : ℚ) • PowerSeries.X ^ 4
  let u₄ : ℚ⟦X⟧ := PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4
  have hu₄0 : u₄.constantCoeff = 0 := by simp [u₄]
  have hp₄ : ∀ ℓ ≤ n, PowerSeries.coeff ℓ rootedTreeSeries = PowerSeries.coeff ℓ p₄ := by
    intro ℓ hℓ; have hℓ4 : ℓ ≤ 4 := hℓ.trans hn
    rw [coeff_rootedTreeSeries_eq_rootedTreeCount]; dsimp [p₄]
    simp only [map_add, map_smul, smul_eq_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    interval_cases ℓ <;> norm_num [show rootedTreeCount 0 = 0 by decide,
      show rootedTreeCount 1 = 1 by decide, show rootedTreeCount 2 = 1 by decide,
      show rootedTreeCount 3 = 2 by decide, show rootedTreeCount 4 = 4 by decide]
  have hu₄ : ∀ m, 1 ≤ m → m ≤ n →
      PowerSeries.coeff m xDivOneAddX = PowerSeries.coeff m u₄ := by
    intro m hm1 hmn; have hm4 : m ≤ 4 := hmn.trans hn
    rw [coeff_xDivOneAddX]; dsimp [u₄]
    simp only [map_add, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    interval_cases m <;> norm_num
  rw [coeff_subst_congr_left constantCoeff_xDivOneAddX hp₄,
    coeff_subst_congr_right p₄ constantCoeff_xDivOneAddX hu₄0 hu₄]
  have hsub_u₄ : PowerSeries.HasSubst u₄ := .of_constantCoeff_zero' hu₄0
  have heval : p₄.subst u₄ = u₄ + u₄ ^ 2 + 2 * u₄ ^ 3 + 4 * u₄ ^ 4 := by
    dsimp [p₄]; rw [← PowerSeries.coe_substAlgHom hsub_u₄]
    simp only [Algebra.smul_def, map_add, map_mul, map_pow, PowerSeries.substAlgHom_X, map_ofNat]
  let Xq : ℚ⟦X⟧ := PowerSeries.X
  let v : ℚ⟦X⟧ := -1 + Xq - Xq ^ 2
  let Q : ℚ⟦X⟧ := 2 - 4 * Xq + Xq * (1 - Xq) ^ 2 + (6 * v ^ 2 + 2 * Xq * v ^ 3) +
    4 * v * (4 + 6 * Xq * v + 4 * (Xq * v) ^ 2 + (Xq * v) ^ 3)
  have hpoly : u₄ + u₄ ^ 2 + 2 * u₄ ^ 3 + 4 * u₄ ^ 4 = Xq + Xq ^ 3 + Xq ^ 5 * Q := by
    dsimp [u₄, Xq, v, Q]; ring
  have hvan : PowerSeries.coeff n (Xq ^ 5 * Q) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (PowerSeries.X ^ 5) Q)) n (by omega)
  rw [heval, hpoly, map_add, hvan, add_zero]

/-- **Agreement through degree $3$**: for every $n \le 3$, $[X^n] s(X)$ agrees with
$[X^n] r\bigl(X / (1 + X)\bigr)$. -/
theorem coeff_sTreeSeries_eq_subst_xDivOneAddX_of_le_three {n : ℕ} (hn : n ≤ 3) :
    PowerSeries.coeff n sTreeSeries =
      PowerSeries.coeff n (rootedTreeSeries.subst xDivOneAddX) := by
  rw [coeff_sTreeSeries_eq_sTreeCount,
    coeff_rootedTreeSeries_subst_xDivOneAddX_eq_of_le_four (by omega)]
  simp only [map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  interval_cases n <;> norm_num [show sTreeCount 0 = 0 by decide,
    show sTreeCount 1 = 1 by decide, show sTreeCount 2 = 0 by decide,
    show sTreeCount 3 = 1 by decide]

/-- At degree $4$, the formal composition $r\bigl(X / (1 + X)\bigr)$ has coefficient $0$. -/
theorem coeff_four_rootedTreeSeries_subst_xDivOneAddX :
    PowerSeries.coeff 4 (rootedTreeSeries.subst xDivOneAddX) = 0 := by
  rw [coeff_rootedTreeSeries_subst_xDivOneAddX_eq_of_le_four le_rfl]
  simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

/-- **Non-equality $s(X) \neq r\bigl(X / (1 + X)\bigr)$**: `sTreeSeries` differs from
`rootedTreeSeries.subst xDivOneAddX` (at degree $4$,
$[X^4] s(X) = 1 \neq 0 = [X^4] r(X / (1 + X))$). -/
theorem sTreeSeries_ne_rootedTreeSeries_subst_xDivOneAddX :
    sTreeSeries ≠ rootedTreeSeries.subst xDivOneAddX := by
  intro h; have h4 := congrArg (PowerSeries.coeff 4) h
  rw [coeff_four_sTreeSeries, coeff_four_rootedTreeSeries_subst_xDivOneAddX] at h4
  exact one_ne_zero h4

end Papers.arxiv_2305_03157
end
