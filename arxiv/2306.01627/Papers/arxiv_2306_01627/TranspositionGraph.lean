module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Distinct eigenvalues of the Transposition graph", arXiv:2306.01627v1,
   https://arxiv.org/abs/2306.01627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum

import Mathlib.Data.Nat.Choose.Cast

/-!
# Spectral Integrality, Bipartite Symmetry, Zieschang's Theorem, and Row-Sum Eigenvalues of $T_n$

This module formalizes the Section 1 spectral foundation of the transposition graph
$T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ inside
`namespace Papers.«arxiv-2306.01627»`, built on
`PaperLib.Combinatorics.SpectralGraph.CayleySpectrum` and covering Section 1 (`\label{sec1}`,
`\label{Z-88}`, `\label{eigen_expr}`, `\label{Formula3-KY}`, `\label{transp_eigen}`) of Elena V.
Konstantinova and Artem Kravchuk, *Distinct eigenvalues of the Transposition graph*
(`main.tex`):

1. **Spectral integrality and bipartite symmetry (`main.tex:96`)**:
   - `exists_int_eq_of_mem_spectrumMultiset_transpositionGraph`: every adjacency eigenvalue of $T_n$
     is an integer.
   - `neg_mem_spectrumMultiset_transpositionGraph_iff`,
     `eigenvalueMultiplicity_transpositionGraph_neg`, and
     `map_neg_spectrumMultiset_transpositionGraph`: the spectrum of $T_n$ is symmetric about $0$
     with matching multiplicities (`-\theta` and `\theta` have equal multiplicity).
2. **Zieschang's normal Cayley eigenvalue theorem (`\label{Z-88}`, `\label{eigen_expr}`)**:
   - `normalCayleyCharVal_re_eq_sum_div`: for a symmetric connection set $S \subseteq G$,
     $(\mathrm{Re}\,\lambda_S(\rho) : \mathbb{C}) = \sum_{g \in S} \chi_\rho(g) / \chi_\rho(1_G)$.
   - `mem_spectrumMultiset_rightCayley_iff_eq_sum_div`,
     `mem_spectrumMultiset_rightCayley_iff_exists_isIrreducible_sum_div`, and
     `zieschang_normalCayley_eigenvalues`: every irreducible complex representation $\rho_i$ of $G$
     yields the real eigenvalue $\lambda_i = \sum_{g \in S} \chi_{\rho_i}(g) / \chi_{\rho_i}(1_G)$
     of `SimpleGraph.rightCayley S`, and the spectrum consists precisely of these $\lambda_i$
     counted with multiplicity $(\dim V_i)^2$.
3. **Row-sum content and Frobenius's transposition character ratio (`\label{Formula3-KY}`)**:
   - `two_mul_totalContent_eq_sum_range`, `two_mul_totalContent_eq_row_sum`,
     `totalContent_ratCast_eq_row_sum`, and `totalContent_eq_row_sum`: closed 1-indexed row-sum
     formulas $\kappa(\lambda) = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$.
   - `spechtChar_swap_div_finrank_eq_row_sum`, `character_spechtModuleℂ_swap_div_one_eq_row_sum`,
     and `character_spechtModuleℂ_div_one_eq_row_sum_of_isSwap`: Frobenius's character ratio
     $\chi^\lambda(\tau) / \chi^\lambda(1) = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{n(n - 1)}$ for
     any transposition $\tau \in \mathfrak{S}_n$.
4. **Partition row-sum eigenvalue formula (`\label{transp_eigen}`)**:
   - `sum_isSwap_character_spechtModuleℂ_div_one`: summing the character ratio over all
     $\binom{n}{2}$ transpositions ($n \ge 2$) yields
     $\sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$.
   - `row_sum_mem_spectrumMultiset_transpositionGraph` and
     `mem_spectrumMultiset_transpositionGraph_iff_row_sum`: every partition $\lambda \vdash n$
     contributes the eigenvalue $\sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$ to $\mathrm{Spec}(T_n)$,
     and all eigenvalues of $T_n$ arise in this way.

## Source correspondence

Anchored to `main.tex`:

- Section 1 (`\label{sec1}`, `main.tex:96`):
  `exists_int_eq_of_mem_spectrumMultiset_transpositionGraph`,
  `neg_mem_spectrumMultiset_transpositionGraph_iff`,
  `eigenvalueMultiplicity_transpositionGraph_neg`,
  `map_neg_spectrumMultiset_transpositionGraph`.
- `\label{Z-88}` (`\label{eigen_expr}`):
  `normalCayleyCharVal_re_eq_sum_div`,
  `mem_spectrumMultiset_rightCayley_iff_eq_sum_div`,
  `mem_spectrumMultiset_rightCayley_iff_exists_isIrreducible_sum_div`,
  `zieschang_normalCayley_eigenvalues`.
- `\label{Formula3-KY}`:
  `two_mul_totalContent_eq_sum_range`,
  `two_mul_totalContent_eq_row_sum`,
  `totalContent_ratCast_eq_row_sum`,
  `totalContent_eq_row_sum`,
  `spechtChar_swap_div_finrank_eq_row_sum`,
  `character_spechtModuleℂ_swap_div_one_eq_row_sum`,
  `character_spechtModuleℂ_div_one_eq_row_sum_of_isSwap`.
- `\label{transp_eigen}`:
  `sum_isSwap_character_spechtModuleℂ_div_one`,
  `row_sum_mem_spectrumMultiset_transpositionGraph`,
  `mem_spectrumMultiset_transpositionGraph_iff_row_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2306_01627

open SimpleGraph Nat.Partition TauCeti
open scoped BigOperators Pointwise

/-! ### 1. Spectral Integrality and Bipartite Symmetry of $T_n$ -/

section SpectralIntegralityAndSymmetry

/-- Every adjacency eigenvalue of the transposition graph $T_n$ is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_transpositionGraph (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ (transpositionGraph n).spectrumMultiset) :
    ∃ k : ℤ, (k : ℝ) = θ :=
  SimpleGraph.exists_int_eq_of_mem_spectrumMultiset_transpositionGraph n hθ

/-- Bipartite spectral symmetry of $T_n$: $-\theta \in \mathrm{Spec}(T_n)$ if and only if
$\theta \in \mathrm{Spec}(T_n)$. -/
theorem neg_mem_spectrumMultiset_transpositionGraph_iff (n : ℕ) (θ : ℝ) :
    -θ ∈ (transpositionGraph n).spectrumMultiset ↔ θ ∈ (transpositionGraph n).spectrumMultiset :=
  (colorable_two_transpositionGraph n).neg_mem_spectrumMultiset_iff θ

/-- Bipartite multiplicity symmetry of $T_n$: the eigenvalues $-\theta$ and $\theta$ have equal
multiplicity in $\mathrm{Spec}(T_n)$. -/
theorem eigenvalueMultiplicity_transpositionGraph_neg (n : ℕ) (θ : ℝ) :
    (transpositionGraph n).eigenvalueMultiplicity (-θ) =
      (transpositionGraph n).eigenvalueMultiplicity θ :=
  (colorable_two_transpositionGraph n).eigenvalueMultiplicity_neg θ

/-- Negating the spectrum multiset of the bipartite graph $T_n$ preserves
`(transpositionGraph n).spectrumMultiset`. -/
theorem map_neg_spectrumMultiset_transpositionGraph (n : ℕ) :
    (transpositionGraph n).spectrumMultiset.map Neg.neg =
      (transpositionGraph n).spectrumMultiset :=
  (colorable_two_transpositionGraph n).spectrumMultiset_map_neg

end SpectralIntegralityAndSymmetry

/-! ### 2. Zieschang's Normal Cayley Eigenvalue Theorem -/

section ZieschangSpecialization

variable {G : Type*} [Group G] [Fintype G]

/-- For a symmetric subset $S \subseteq G$ ($S^{-1} = S$), the real part of
`normalCayleyCharVal S ρ` embeds into $\mathbb{C}$ as the character-ratio sum
$\sum_{g \in S} \chi_\rho(g) / \chi_\rho(1_G)$. -/
theorem normalCayleyCharVal_re_eq_sum_div {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {S : Set G} (hSymm : S⁻¹ = S) (ρ : Representation ℂ G V) :
    ((normalCayleyCharVal S ρ).re : ℂ) =
      (let _ := Classical.propDecidable
       ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g / ρ.character 1) := by
  rw [ofReal_re_normalCayleyCharVal hSymm ρ, normalCayleyCharVal_eq_sum_div]

/-- Zieschang's spectrum membership criterion in sum-of-character-ratios form: a real number
$\theta$ lies in `(rightCayley S).spectrumMultiset` if and only if $(\theta : \mathbb{C}) =
\sum_{g \in S} \chi_{\rho_i}(g) / \chi_{\rho_i}(1_G)$ for some $i \in \iota$. -/
theorem mem_spectrumMultiset_rightCayley_iff_eq_sum_div
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    θ ∈ (rightCayley S).spectrumMultiset ↔
      ∃ i : ι, (θ : ℂ) =
        (let _ := Classical.propDecidable
         ∑ g ∈ Finset.univ.filter (· ∈ S), (ρ i).character g / (ρ i).character 1) := by
  rw [mem_spectrumMultiset_rightCayley_iff h1 hSymm hConj ρ hind hcard]
  refine exists_congr fun i ↦ ?_
  rw [← normalCayleyCharVal_re_eq_sum_div hSymm (ρ i), Complex.ofReal_inj, eq_comm]

/-- Intrinsic Zieschang spectrum membership criterion in sum-of-character-ratios form:
$\theta \in \mathrm{Spec}(\mathrm{Cay}(G, S))$ if and only if $(\theta : \mathbb{C}) =
\sum_{g \in S} \chi_\sigma(g) / \chi_\sigma(1_G)$ for some irreducible coordinate-space complex
representation $\sigma$ of $G$. -/
theorem mem_spectrumMultiset_rightCayley_iff_exists_isIrreducible_sum_div
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] (θ : ℝ) :
    θ ∈ (rightCayley S).spectrumMultiset ↔
      ∃ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)),
        σ.IsIrreducible ∧
          (θ : ℂ) =
            (let _ := Classical.propDecidable
             ∑ g ∈ Finset.univ.filter (· ∈ S), σ.character g / σ.character 1) := by
  rw [mem_spectrumMultiset_rightCayley_iff_exists_isIrreducible h1 hSymm hConj]
  refine exists_congr fun d ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [← normalCayleyCharVal_re_eq_sum_div hSymm σ, Complex.ofReal_inj, eq_comm]

/-- **Zieschang's normal Cayley eigenvalue theorem**: for a finite normal Cayley graph
`rightCayley S` and any complete family $\{\rho_i\}_{i \in \iota}$ of pairwise inequivalent
irreducible complex representations of $G$, every $\lambda_i = \sum_{g \in S}
\chi_{\rho_i}(g) / \chi_{\rho_i}(1_G)$ is a real adjacency eigenvalue of `rightCayley S`, and the
spectrum consists precisely of these $\lambda_i$ (each with multiplicity $(\dim V_i)^2$). -/
theorem zieschang_normalCayley_eigenvalues
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    (∀ i : ι, (normalCayleyCharVal S (ρ i)).re ∈ (rightCayley S).spectrumMultiset ∧
      ((normalCayleyCharVal S (ρ i)).re : ℂ) =
        (let _ := Classical.propDecidable
         ∑ g ∈ Finset.univ.filter (· ∈ S), (ρ i).character g / (ρ i).character 1)) ∧
      ((rightCayley S).adjMatrix ℝ).charpoly =
        ∏ i : ι,
          (Polynomial.X - Polynomial.C (normalCayleyCharVal S (ρ i)).re) ^
            (Module.finrank ℂ (V i) ^ 2) := by
  refine ⟨fun i ↦ ?_, charpoly_adjMatrix_rightCayley h1 hSymm hConj ρ hind hcard⟩
  refine ⟨(mem_spectrumMultiset_rightCayley_iff h1 hSymm hConj ρ hind hcard _).mpr ⟨i, rfl⟩,
    normalCayleyCharVal_re_eq_sum_div hSymm (ρ i)⟩

end ZieschangSpecialization

/-! ### 3. Total Content and Frobenius's Transposition Character Ratio -/

section FrobeniusAndRowSum

/-- Zero-indexed doubled row-sum formula for `Nat.Partition.totalContent`:
$2 \kappa(\lambda) = \sum_{i = 0}^{k - 1} n_i (n_i - 1 - 2i)$ where
$(n_0, \dots, n_{k-1})$ are the decreasingly sorted parts of $\lambda$. -/
theorem two_mul_totalContent_eq_sum_range {n : ℕ} (lam : n.Partition) :
    2 * lam.totalContent =
      ∑ i ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD i 0 : ℤ) *
          (((lam.parts.sort (· ≥ ·)).getD i 0 : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [totalContent_def,
    YoungDiagram.two_mul_contentSum_eq_sum_range (N := (lam.parts.sort (· ≥ ·)).length)
      (by rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort])]
  simp_rw [YoungDiagram.rowLen_ofPartition]

/-- One-indexed doubled row-sum formula for `Nat.Partition.totalContent`:
$2 \kappa(\lambda) = \sum_{j = 1}^{k} n_j (n_j - 2j + 1)$ where $n_j$ is the $j$-th part
in decreasing order. -/
theorem two_mul_totalContent_eq_row_sum {n : ℕ} (lam : n.Partition) :
    2 * lam.totalContent =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℤ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℤ) - 2 * (j : ℤ) + 1) := by
  rw [two_mul_totalContent_eq_sum_range]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
        have hj' := Finset.mem_Icc.mp hj; omega),
      by have hj' := Finset.mem_Icc.mp hj; omega⟩)
    (fun i _ ↦ ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Rational row-sum formula for `Nat.Partition.totalContent`:
$\kappa(\lambda) = \sum_{j = 1}^{k} \frac{n_j (n_j - 2j + 1)}{2}$ in $\mathbb{Q}$. -/
theorem totalContent_ratCast_eq_row_sum {n : ℕ} (lam : n.Partition) :
    (lam.totalContent : ℚ) =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℚ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℚ) - 2 * (j : ℚ) + 1) / 2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (two_mul_totalContent_eq_row_sum lam)
  push_cast at h
  rw [← Finset.sum_div, ← h]
  ring

/-- Real row-sum formula for `Nat.Partition.totalContent`:
$\kappa(\lambda) = \sum_{j = 1}^{k} \frac{n_j (n_j - 2j + 1)}{2}$ in $\mathbb{R}$. -/
theorem totalContent_eq_row_sum {n : ℕ} (lam : n.Partition) :
    (lam.totalContent : ℝ) =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) - 2 * (j : ℝ) + 1) / 2 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (totalContent_ratCast_eq_row_sum lam)
  push_cast at h
  exact h

/-- **Frobenius's transposition character-ratio row-sum formula** (rational form): for any
partition $\lambda \vdash n$ and any transposition $(u\; v)$ ($u \ne v$),
$$\frac{\chi^\lambda((u\; v))}{\chi^\lambda(1)} =
\sum_{j = 1}^k \frac{n_j(n_j - 2j + 1)}{n(n - 1)}.$$ -/
theorem spechtChar_swap_div_finrank_eq_row_sum {n : ℕ} (lam : n.Partition) {u v : Fin n}
    (huv : u ≠ v) :
    (spechtChar lam (Equiv.swap u v) : ℚ) / (Module.finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℚ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℚ) - 2 * (j : ℚ) + 1) /
            ((n : ℚ) * ((n : ℚ) - 1)) := by
  have hn2 : 2 ≤ n := by
    have ha := u.isLt; have hb := v.isLt; simp only [ne_eq, Fin.ext_iff] at huv; omega
  have hrat := spechtChar_swap_div_finrank_spechtModule lam huv
  rw [← totalContent_def, Nat.cast_choose_two] at hrat
  have hrow := congrArg (Int.cast : ℤ → ℚ) (two_mul_totalContent_eq_row_sum lam)
  push_cast at hrow
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [hrat, ← Finset.sum_div, ← hrow]
  field_simp [hn0, hn1]

/-- **Frobenius's transposition character-ratio row-sum formula** (complex Specht character form):
for any partition $\lambda \vdash n$ and any transposition $(u\; v)$ ($u \ne v$),
$$\frac{\chi_{S_\mathbb{C}^\lambda}((u\; v))}{\chi_{S_\mathbb{C}^\lambda}(1)} =
\sum_{j = 1}^k \frac{n_j(n_j - 2j + 1)}{n(n - 1)}.$$ -/
theorem character_spechtModuleℂ_swap_div_one_eq_row_sum {n : ℕ} (lam : n.Partition)
    {u v : Fin n} (huv : u ≠ v) :
    (spechtModuleℂ lam).character (Equiv.swap u v) / (spechtModuleℂ lam).character 1 =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) - 2 * (j : ℂ) + 1) /
            ((n : ℂ) * ((n : ℂ) - 1)) := by
  rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast, spechtChar_one]
  have h := congrArg (Rat.cast : ℚ → ℂ) (spechtChar_swap_div_finrank_eq_row_sum lam huv)
  push_cast at h
  exact h

/-- **Frobenius's transposition character-ratio row-sum formula** for an arbitrary transposition
$\tau \in \mathfrak{S}_n$ (`Equiv.Perm.IsSwap`):
$$\frac{\chi_{S_\mathbb{C}^\lambda}(\tau)}{\chi_{S_\mathbb{C}^\lambda}(1)} =
\sum_{j = 1}^k \frac{n_j(n_j - 2j + 1)}{n(n - 1)}.$$ -/
theorem character_spechtModuleℂ_div_one_eq_row_sum_of_isSwap {n : ℕ} (lam : n.Partition)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) :
    (spechtModuleℂ lam).character τ / (spechtModuleℂ lam).character 1 =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) - 2 * (j : ℂ) + 1) /
            ((n : ℂ) * ((n : ℂ) - 1)) := by
  obtain ⟨u, v, huv, rfl⟩ := hτ
  exact character_spechtModuleℂ_swap_div_one_eq_row_sum lam huv

end FrobeniusAndRowSum

/-! ### 4. Partition Row-Sum Eigenvalue Formula for $T_n$ -/

section TranspositionEigenvalues

/-- Summing Frobenius's transposition character ratio over all $\binom{n}{2}$ transpositions
in $\mathfrak{S}_n$ ($n \ge 2$) yields the partition row-sum eigenvalue
$$\sum_{\tau \in S} \frac{\chi_{S_\mathbb{C}^\lambda}(\tau)}{\chi_{S_\mathbb{C}^\lambda}(1)} =
\sum_{j = 1}^k \frac{n_j(n_j - 2j + 1)}{2}.$$ -/
theorem sum_isSwap_character_spechtModuleℂ_div_one {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    (let _ := Classical.propDecidable
     ∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap),
       (spechtModuleℂ lam).character τ / (spechtModuleℂ lam).character 1) =
      ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
        ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) *
          (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) - 2 * (j : ℂ) + 1) / 2 := by
  classical
  dsimp only
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap) =
      (transpositionGraph n).neighborFinset 1 := by
    ext σ
    simp [mem_neighborFinset, transpositionGraph_adj_iff_isSwap]
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap)).card = n.choose 2 := by
    rw [hfilt, card_neighborFinset_eq_degree, isRegularOfDegree_transpositionGraph n 1]
  have hconst : ∀ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap),
      (spechtModuleℂ lam).character τ / (spechtModuleℂ lam).character 1 =
        ∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
          ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) *
            (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℂ) - 2 * (j : ℂ) + 1) /
              ((n : ℂ) * ((n : ℂ) - 1)) := fun τ hτ ↦
    character_spechtModuleℂ_div_one_eq_row_sum_of_isSwap lam (Finset.mem_filter.mp hτ).2
  have hsum :
      (let _ := Classical.propDecidable
       ∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap),
         (spechtModuleℂ lam).character τ / (spechtModuleℂ lam).character 1) =
        ∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap),
          (spechtModuleℂ lam).character τ / (spechtModuleℂ lam).character 1 :=
    Finset.sum_congr
      (by ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert Iff.rfl)
      fun _ _ ↦ rfl
  rw [hsum, Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_choose_two (K := ℂ), ← Finset.sum_div, ← Finset.sum_div]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [hn0, hn1]

/-- Every partition $\lambda \vdash n$ contributes its row-sum eigenvalue
$\sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$ to `(transpositionGraph n).spectrumMultiset`. -/
theorem row_sum_mem_spectrumMultiset_transpositionGraph {n : ℕ} (lam : n.Partition) :
    (∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
      ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) *
        (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) - 2 * (j : ℝ) + 1) / 2) ∈
      (transpositionGraph n).spectrumMultiset := by
  rw [← totalContent_eq_row_sum]
  exact totalContent_mem_spectrumMultiset_transpositionGraph n lam

/-- A real number $\theta$ belongs to the adjacency spectrum of $T_n$ if and only if it equals the
partition row-sum $\sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$ for some $\lambda \vdash n$. -/
theorem mem_spectrumMultiset_transpositionGraph_iff_row_sum (n : ℕ) (θ : ℝ) :
    θ ∈ (transpositionGraph n).spectrumMultiset ↔
      ∃ lam : n.Partition,
        (∑ j ∈ Finset.Icc 1 (lam.parts.sort (· ≥ ·)).length,
          ((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) *
            (((lam.parts.sort (· ≥ ·)).getD (j - 1) 0 : ℝ) - 2 * (j : ℝ) + 1) / 2) = θ := by
  rw [mem_spectrumMultiset_transpositionGraph_iff]
  refine exists_congr fun lam ↦ ?_
  rw [← totalContent_eq_row_sum]

end TranspositionEigenvalues

end Papers.arxiv_2306_01627
