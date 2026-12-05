module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import Papers.arxiv_2302_00929.DerangementReduction
public import Papers.arxiv_2302_00929.SkewNaruseBridge

/-!
# Excited-Diagram Hook Formula for Eigenvalues of the $k$-Point Fixing Graph

This module formalizes Section 3 (main theorem, binomial hook-sum identity, and complete
transposition graph specialization) of Mahdi Ebrahimi, *A hook formula for eigenvalues of
$k$-point fixing graph* (`arXiv:2302.00929v1`, `main.tex`, lines
85--110 and 202--269), inside `namespace Papers.arxiv_2302_00929` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma ** (`pointFixingEigenval_zero_eq_excited_sum`,
   `mem_spectrumMultiset_pointFixingGraph_zero_iff_excited_sum`): excited-diagram hook formula for
   the derangement graph $\mathcal{F}(n, 0)$:
   $$\eta_\lambda(0) = \sum_{k = 0}^n (-1)^{n - k}
     \sum_{D \in \varepsilon(\lambda / (k))} \prod_{u \in D} h_\lambda(u).$$
2. **Theorem ** (`pointFixingEigenval_eq_excited_hook_formula`,
   `spectrumMultiset_pointFixingGraph_eq_hook_formula`,
   `spectrumMultiset_pointFixingGraph_eq_excited_hook_formula`,
   `eigenvalueMultiplicity_pointFixingGraph_eq_hook_formula`,
   `eigenvalueMultiplicity_pointFixingGraph_eq_excited_hook_formula`,
   `mem_spectrumMultiset_pointFixingGraph_iff_excited_hook_formula`): explicit excited-diagram
   hook formula for $\eta_\lambda(k)$ ($k \le n$) and its multiplicity
   $(n! / \prod_{u \in [\lambda]} h_\lambda(u))^2$ in $\mathcal{F}(n, k)$ ($k < n$).
3. **Lemma ** (`choose_eq_sum_excited_hook_div_prod_hookLength`): binomial hook-sum
   identity ($k \le n$):
   $$\binom{n}{k} = \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}}
     \frac{\sum_{E \in \varepsilon(\lambda / \mu)} \prod_{u \in E} h_\lambda(u)}{\prod_{u \in [\mu]}
     h_\mu(u)}.$$
4. **Corollary  (a)--(b)** (`pointFixingEigenval_sub_two_eq_hook_pairs`,
   `mem_spectrumMultiset_transpositionGraph_iff_hook_pairs`,
   `eigenvalueMultiplicity_transpositionGraph_eq_hook_pairs`): diagonal/superdiagonal hook-pair
   formula for the eigenvalues and multiplicities of $T_n = \mathcal{F}(n, n - 2)$ ($n \ge 2$).

## Main declarations

- `pointFixingEigenval_zero_eq_excited_sum`,
  `mem_spectrumMultiset_pointFixingGraph_zero_iff_excited_sum`: excited-diagram hook formula for
  $\mathcal{F}(n, 0)$.
- `pointFixingEigenval_eq_excited_hook_formula`,
  `spectrumMultiset_pointFixingGraph_eq_hook_formula`,
  `spectrumMultiset_pointFixingGraph_eq_excited_hook_formula`,
  `eigenvalueMultiplicity_pointFixingGraph_eq_hook_formula`,
  `eigenvalueMultiplicity_pointFixingGraph_eq_excited_hook_formula`: explicit excited-diagram hook
  formula and multiplicities for $\mathcal{F}(n, k)$.
- `choose_eq_sum_excited_hook_div_prod_hookLength`: binomial excited-diagram hook-sum identity.
- `pointFixingEigenval_sub_two_eq_hook_pairs`,
  `mem_spectrumMultiset_transpositionGraph_iff_hook_pairs`,
  `eigenvalueMultiplicity_transpositionGraph_eq_hook_pairs`: diagonal/superdiagonal hook-pair
  spectrum and multiplicities of $T_n = \mathcal{F}(n, n - 2)$.

## Source correspondence

- `main.tex`:
  - Lemma  (lines 172--175): bridged via `card_skewStandardYoungTableau_eq_naruse_div`
    from `PaperLib.Combinatorics.Young.SkewHookLength`.
  - Lemma  (lines 202--216): `pointFixingEigenval_zero_eq_excited_sum`,
    `mem_spectrumMultiset_pointFixingGraph_zero_iff_excited_sum`.
  - Theorem  (lines 85--91 and 218--235):
    `pointFixingEigenval_eq_excited_hook_formula`,
    `spectrumMultiset_pointFixingGraph_eq_hook_formula`,
    `spectrumMultiset_pointFixingGraph_eq_excited_hook_formula`,
    `eigenvalueMultiplicity_pointFixingGraph_eq_hook_formula`,
    `eigenvalueMultiplicity_pointFixingGraph_eq_excited_hook_formula`,
    `mem_spectrumMultiset_pointFixingGraph_iff_excited_hook_formula`.
  - Lemma  (lines 239--250): `choose_eq_sum_excited_hook_div_prod_hookLength`.
  - Corollary  (lines 101--110 and 252--268):
    `pointFixingEigenval_sub_two_eq_hook_pairs`,
    `mem_spectrumMultiset_transpositionGraph_iff_hook_pairs`,
    `eigenvalueMultiplicity_transpositionGraph_eq_hook_pairs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00929

open PaperLib SimpleGraph TauCeti
open scoped BigOperators Nat

/-! ### 1. Lemma : Excited-Diagram Hook Formula for $\mathcal{F}(n, 0)$ -/

section DerangementHookFormula

/-- **Excited-diagram hook formula for $\eta_\lambda(0)$**: for every partition $\lambda \vdash n$,
$$\eta_\lambda(0) = \sum_{k = 0}^n (-1)^{n - k}
  \sum_{D \in \varepsilon(\lambda / (k))} \prod_{u \in D} h_\lambda(u).$$ -/
theorem pointFixingEigenval_zero_eq_excited_sum {n : ℕ} (lam : n.Partition) :
    pointFixingEigenval lam 0 =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) *
          ∑ D ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam),
            ∏ u ∈ D, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) := by
  rw [pointFixingEigenval_zero_eq_renteln]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_nk : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hprod_ne : (∏ u ∈ (YoungDiagram.ofPartition lam).cells,
      ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (YoungDiagram.ofPartition lam).prod_hookLength_pos.ne'
  rw [card_skewStandardYoungTableau_eq_naruse_div ℝ
      (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam),
    standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength lam,
    YoungDiagram.card_ofPartition, YoungDiagram.card_horizontal]
  field_simp [hfac_n, hfac_nk, hprod_ne]

/-- **Spectral characterization for $\mathcal{F}(n, 0)$ via excited diagrams**: for $n \ge 1$, the
eigenvalues of
$\mathcal{F}(n, 0)$ are precisely the excited-diagram alternating hook sums over $\lambda \vdash n$.
-/
theorem mem_spectrumMultiset_pointFixingGraph_zero_iff_excited_sum {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    θ ∈ (pointFixingGraph n 0).spectrumMultiset ↔
      ∃ lam : n.Partition,
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) *
            ∑ D ∈ YoungDiagram.excitedDiagrams
                (YoungDiagram.horizontal k) (YoungDiagram.ofPartition lam),
              ∏ u ∈ D, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) = θ := by
  rw [mem_spectrumMultiset_pointFixingGraph_iff hn θ]
  exact exists_congr fun lam ↦ by rw [pointFixingEigenval_zero_eq_excited_sum]

end DerangementHookFormula

/-! ### 2. Theorem  and Lemma  -/

section MainHookFormula

/-- Key hook-length cancellation step: for
$k \le n$, $\lambda \vdash n$, and $\mu \vdash (n - k)$ with $\mu \subseteq \lambda$,
$$\frac{\binom{n}{k}}{f^\lambda} \, f^\mu \, f^{\lambda / \mu} =
  \frac{\sum_{E \in \varepsilon(\lambda / \mu)} \prod_{u \in E} h_\lambda(u)}{\prod_{u \in [\mu]}
  h_\mu(u)}.$$ -/
private theorem choose_div_standardCount_mul_skew_eq_excited_div {n k : ℕ} (hk : k ≤ n)
    (lam : n.Partition) (μ : (n - k).Partition) :
    ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        ((standardCount (YoungDiagram.ofPartition μ) : ℝ) *
          (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ)) =
      (∑ E ∈ YoungDiagram.excitedDiagrams
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
        ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
        ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
          ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hprod_lam : (∏ u ∈ (YoungDiagram.ofPartition lam).cells,
      ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (YoungDiagram.ofPartition lam).prod_hookLength_pos.ne'
  have hprod_mu : (∏ u ∈ (YoungDiagram.ofPartition μ).cells,
      ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (YoungDiagram.ofPartition μ).prod_hookLength_pos.ne'
  have hsub : n - (n - k) = k := Nat.sub_sub_self hk
  have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength lam,
    standardCount_ofPartition_cast_eq_factorial_div_prod_hookLength μ,
    card_skewStandardYoungTableau_eq_naruse_div ℝ
      (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
    YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition, hsub]
  field_simp [hfac_n, hprod_lam, hprod_mu]
  linear_combination
    (∑ E ∈ YoungDiagram.excitedDiagrams
        (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
      ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) * hchoose

/-- Intermediate derangement-reduced hook formula: for $k \le n$
and $\lambda \vdash n$,
$$\eta_\lambda(k) = \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}}
  \frac{\eta_\mu(0)}{\prod_{u \in [\mu]} h_\mu(u)}
  \sum_{E \in \varepsilon(\lambda / \mu)} \prod_{u \in E} h_\lambda(u).$$ -/
theorem pointFixingEigenval_eq_sum_derangement_mul_excited {n k : ℕ} (hk : k ≤ n)
    (lam : n.Partition) :
    pointFixingEigenval lam k =
      ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        (pointFixingEigenval μ 0 /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
            ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) := by
  rw [pointFixingEigenval_eq_choose_mul_sum_skew hk lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hstep := choose_div_standardCount_mul_skew_eq_excited_div hk lam μ
  have hassoc :
      ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        ((standardCount (YoungDiagram.ofPartition μ) : ℝ) *
          (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ) *
          pointFixingEigenval μ 0) =
      (((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        ((standardCount (YoungDiagram.ofPartition μ) : ℝ) *
          (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ))) *
        pointFixingEigenval μ 0 := by ring
  rw [hassoc, hstep]
  ring

/-- **Explicit excited-diagram hook formula for $\eta_\lambda(k)$**:
for $k \le n$ and every partition $\lambda \vdash n$,
$$\eta_\lambda(k) = \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}}
  \frac{\sum_{t = 0}^{n - k} (-1)^{n - k - t}
    \sum_{D \in \varepsilon(\mu / (t))} \prod_{u \in D} h_\mu(u)}{\prod_{u \in [\mu]} h_\mu(u)}
  \sum_{E \in \varepsilon(\lambda / \mu)} \prod_{u \in E} h_\lambda(u).$$ -/
theorem pointFixingEigenval_eq_excited_hook_formula {n k : ℕ} (hk : k ≤ n) (lam : n.Partition) :
    pointFixingEigenval lam k =
      ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        ((∑ t ∈ Finset.range (n - k + 1),
            (-1 : ℝ) ^ (n - k - t) *
              ∑ D ∈ YoungDiagram.excitedDiagrams
                  (YoungDiagram.horizontal t) (YoungDiagram.ofPartition μ),
                ∏ u ∈ D, ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
            ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ) := by
  rw [pointFixingEigenval_eq_sum_derangement_mul_excited hk lam]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [pointFixingEigenval_zero_eq_excited_sum μ]

/-- **Full spectrum multiset of $\mathcal{F}(n, k)$ with hook-length multiplicities**:
for $k < n$, the adjacency spectrum multiset of $\mathcal{F}(n, k)$ consists of
`pointFixingEigenval lam k` with multiplicity
$(n! / \prod_{u \in [\lambda]} h_\lambda(u))^2$ as $\lambda$ ranges over `n.Partition`. -/
theorem spectrumMultiset_pointFixingGraph_eq_hook_formula {n k : ℕ} (hk : k < n) :
    (pointFixingGraph n k).spectrumMultiset =
      ∑ lam : n.Partition,
        ((n ! / ∏ u ∈ (YoungDiagram.ofPartition lam).cells,
            (YoungDiagram.ofPartition lam).hookLength u) ^ 2) •
          {pointFixingEigenval lam k} := by
  rw [spectrumMultiset_pointFixingGraph hk]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength]

/-- **Full spectrum multiset of $\mathcal{F}(n, k)$ via explicit excited-diagram hook sums**:
for $k < n$, each $\lambda \vdash n$ contributes the excited-diagram hook-sum eigenvalue with
multiplicity $(n! / \prod_{u \in [\lambda]} h_\lambda(u))^2$. -/
theorem spectrumMultiset_pointFixingGraph_eq_excited_hook_formula {n k : ℕ} (hk : k < n) :
    (pointFixingGraph n k).spectrumMultiset =
      ∑ lam : n.Partition,
        ((n ! / ∏ u ∈ (YoungDiagram.ofPartition lam).cells,
            (YoungDiagram.ofPartition lam).hookLength u) ^ 2) •
          {∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
              YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
            ((∑ t ∈ Finset.range (n - k + 1),
                (-1 : ℝ) ^ (n - k - t) *
                  ∑ D ∈ YoungDiagram.excitedDiagrams
                      (YoungDiagram.horizontal t) (YoungDiagram.ofPartition μ),
                    ∏ u ∈ D, ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) /
              ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
                ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
              ∑ E ∈ YoungDiagram.excitedDiagrams
                  (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
                ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)} := by
  rw [spectrumMultiset_pointFixingGraph_eq_hook_formula hk]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [pointFixingEigenval_eq_excited_hook_formula hk.le lam]

/-- **Eigenvalue multiplicity in $\mathcal{F}(n, k)$ via hook lengths**:
for $k < n$ and any $\theta \in \mathbb{R}$, the multiplicity of $\theta$ as an adjacency
eigenvalue of $\mathcal{F}(n, k)$ equals the sum of
$(n! / \prod_{u \in [\lambda]} h_\lambda(u))^2$ over all $\lambda \vdash n$ with
$\eta_\lambda(k) = \theta$. -/
theorem eigenvalueMultiplicity_pointFixingGraph_eq_hook_formula {n k : ℕ} (hk : k < n)
    (θ : ℝ) :
    (pointFixingGraph n k).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ lam : n.Partition,
         if pointFixingEigenval lam k = θ then
           (n ! / ∏ u ∈ (YoungDiagram.ofPartition lam).cells,
             (YoungDiagram.ofPartition lam).hookLength u) ^ 2
         else 0) := by
  rw [eigenvalueMultiplicity_pointFixingGraph hk θ]
  dsimp only
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength]

/-- **Eigenvalue multiplicity in $\mathcal{F}(n, k)$ via explicit excited-diagram hook sums**:
for $k < n$ and any $\theta \in \mathbb{R}$, the multiplicity of $\theta$ in $\mathcal{F}(n, k)$
equals the sum of $(n! / \prod_{u \in [\lambda]} h_\lambda(u))^2$ over all $\lambda \vdash n$
whose excited-diagram hook sum equals $\theta$. -/
theorem eigenvalueMultiplicity_pointFixingGraph_eq_excited_hook_formula {n k : ℕ} (hk : k < n)
    (θ : ℝ) :
    (pointFixingGraph n k).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ lam : n.Partition,
         if (∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
               YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
             ((∑ t ∈ Finset.range (n - k + 1),
                 (-1 : ℝ) ^ (n - k - t) *
                   ∑ D ∈ YoungDiagram.excitedDiagrams
                       (YoungDiagram.horizontal t) (YoungDiagram.ofPartition μ),
                     ∏ u ∈ D, ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) /
               ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
                 ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
               ∑ E ∈ YoungDiagram.excitedDiagrams
                   (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
                 ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) = θ then
           (n ! / ∏ u ∈ (YoungDiagram.ofPartition lam).cells,
             (YoungDiagram.ofPartition lam).hookLength u) ^ 2
         else 0) := by
  rw [eigenvalueMultiplicity_pointFixingGraph_eq_hook_formula hk θ]
  dsimp only
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [pointFixingEigenval_eq_excited_hook_formula hk.le lam]
  congr!

/-- **Spectral membership in $\mathcal{F}(n, k)$ via the explicit excited-diagram hook formula**:
for $k < n$, $\theta$ is an eigenvalue of $\mathcal{F}(n, k)$ iff $\theta$ equals the
excited-diagram hook sum for some $\lambda \vdash n$. -/
theorem mem_spectrumMultiset_pointFixingGraph_iff_excited_hook_formula {n k : ℕ} (hk : k < n)
    (θ : ℝ) :
    θ ∈ (pointFixingGraph n k).spectrumMultiset ↔
      ∃ lam : n.Partition,
        (∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
            YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
          ((∑ t ∈ Finset.range (n - k + 1),
              (-1 : ℝ) ^ (n - k - t) *
                ∑ D ∈ YoungDiagram.excitedDiagrams
                    (YoungDiagram.horizontal t) (YoungDiagram.ofPartition μ),
                  ∏ u ∈ D, ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) /
            ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
              ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
            ∑ E ∈ YoungDiagram.excitedDiagrams
                (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
              ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) = θ := by
  rw [mem_spectrumMultiset_pointFixingGraph_iff hk θ]
  exact exists_congr fun lam ↦ by rw [pointFixingEigenval_eq_excited_hook_formula hk.le lam]

/-- **Binomial excited-diagram hook-sum identity**: for $k \le n$ and every partition
$\lambda \vdash n$,
$$\binom{n}{k} = \sum_{\substack{\mu \vdash n - k \\ \mu \subseteq \lambda}}
  \frac{\sum_{E \in \varepsilon(\lambda / \mu)} \prod_{u \in E} h_\lambda(u)}{\prod_{u \in [\mu]}
  h_\mu(u)}.$$ -/
theorem choose_eq_sum_excited_hook_div_prod_hookLength {n k : ℕ} (hk : k ≤ n)
    (lam : n.Partition) :
    (n.choose k : ℝ) =
      ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        (∑ E ∈ YoungDiagram.excitedDiagrams
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
          ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
  have hflam_ne : (standardCount (YoungDiagram.ofPartition lam) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by
      rw [← finrank_spechtModule lam]
      exact (finrank_spechtModule_pos (R := ℚ) lam).ne')
  have hdeg := congrArg (Nat.cast (R := ℝ))
    (standardCount_ofPartition_eq_sum_skew_mul (Nat.sub_le n k) lam)
  push_cast at hdeg
  symm
  calc
    ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
        YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
      (∑ E ∈ YoungDiagram.excitedDiagrams
          (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam),
        ∏ u ∈ E, ((YoungDiagram.ofPartition lam).hookLength u : ℝ)) /
        ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
          ((YoungDiagram.ofPartition μ).hookLength u : ℝ)
      = ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
          ((standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (Fintype.card (SkewStandardYoungTableau
              (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ)) :=
      Finset.sum_congr rfl fun μ _ ↦
        (choose_div_standardCount_mul_skew_eq_excited_div hk lam μ).symm
    _ = ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        ∑ μ ∈ Finset.univ.filter (fun μ : (n - k).Partition ↦
            YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
          (Fintype.card (SkewStandardYoungTableau
            (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition lam)) : ℝ) *
            (standardCount (YoungDiagram.ofPartition μ) : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ((n.choose k : ℝ) / (standardCount (YoungDiagram.ofPartition lam) : ℝ)) *
        (standardCount (YoungDiagram.ofPartition lam) : ℝ) := by rw [← hdeg]
    _ = (n.choose k : ℝ) := div_mul_cancel₀ _ hflam_ne

end MainHookFormula

/-! ### 3. Corollary : Complete Transposition Graph $T_n$ -/

section TranspositionGraphCorollary

private theorem partition_two_eq_indiscrete_or_ones (μ : (2 : ℕ).Partition) :
    μ = Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  have hsum := Nat.Partition.sum_sort_parts μ
  have hpos : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
    μ.parts_pos ((Multiset.mem_sort _).mp hx)
  match h : μ.parts.sort (· ≥ ·) with
  | [] => rw [h] at hsum; simp at hsum
  | [a] =>
    rw [h, List.sum_singleton] at hsum
    left
    ext : 1
    rw [← Multiset.sort_eq (r := (· ≥ ·)) μ.parts, h, hsum,
      Nat.Partition.indiscrete_parts (by decide)]
    rfl
  | [a, b] =>
    rw [h] at hsum
    have ha := hpos a (by rw [h]; simp)
    have hb := hpos b (by rw [h]; simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    right
    ext : 1
    rw [← Multiset.sort_eq (r := (· ≥ ·)) μ.parts, h, ha1, hb1,
      TauCeti.Nat.Partition.ones_parts]
    rfl
  | a :: b :: c :: xs =>
    rw [h] at hsum
    have ha := hpos a (by rw [h]; simp)
    have hb := hpos b (by rw [h]; simp)
    have hc := hpos c (by rw [h]; simp)
    simp only [List.sum_cons] at hsum
    omega

private theorem cast_partition_diag_and_eta {m l : ℕ} (h : m = l) (μ : m.Partition) :
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) μ) =
        YoungDiagram.ofPartition μ ∧
      pointFixingEigenval (Equiv.cast (congrArg Nat.Partition h) μ) 0 =
        pointFixingEigenval μ 0 := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **Diagonal/superdiagonal hook-pair formula for $\eta_\lambda(n - 2)$**:
for $n \ge 2$ and $\lambda \vdash n$,
$$\eta_\lambda(n - 2) =
  \sum_{\substack{(i, i), (j, j + 1) \in [\lambda] \\ i \le j}}
    h_\lambda(i, i) \, h_\lambda(j, j + 1) - \binom{n}{2}.$$
-/
theorem pointFixingEigenval_sub_two_eq_hook_pairs {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    pointFixingEigenval lam (n - 2) =
      (∑ p ∈ (Finset.range ((YoungDiagram.ofPartition lam).colLen 0) ×ˢ
            Finset.range ((YoungDiagram.ofPartition lam).colLen 0)).filter
          (fun p : ℕ × ℕ ↦
            p.1 ≤ p.2 ∧ (p.1, p.1) ∈ YoungDiagram.ofPartition lam ∧
              (p.2, p.2 + 1) ∈ YoungDiagram.ofPartition lam),
        ((YoungDiagram.ofPartition lam).hookLength (p.1, p.1) : ℝ) *
          ((YoungDiagram.ofPartition lam).hookLength (p.2, p.2 + 1) : ℝ)) -
        (n.choose 2 : ℝ) := by
  classical
  have hsub : n - (n - 2) = 2 := Nat.sub_sub_self hn
  let lam_d := YoungDiagram.ofPartition lam
  -- Sum over partitions of 2 splits into `(2)` and `(1, 1)` (unfiltered since non-contained give 0)
  have hne2 : (Nat.Partition.indiscrete 2 : (2 : ℕ).Partition) ≠ TauCeti.Nat.Partition.ones 2 := by
    intro heq
    have := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.card) heq
    simp [Nat.Partition.indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at this
  have huniv2 : (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partition_two_eq_indiscrete_or_ones μ
  -- Evaluate hook products and derangement eigenvalues on `(2)` and `(1, 1)`
  have hprod_ind : (∏ u ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).cells,
      ((YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).hookLength u : ℝ)) = 2 := by
    rw [← Nat.cast_prod, YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one
      (YoungDiagram.colLen_ofPartition_indiscrete_le_one 2), YoungDiagram.card_ofPartition]
    norm_num
  have hprod_ones : (∏ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).cells,
      ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).hookLength u : ℝ)) = 2 := by
    rw [← Nat.cast_prod, YoungDiagram.prod_hookLength_eq_factorial_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0), YoungDiagram.card_ofPartition]
    norm_num
  have hr0_swap : Equiv.Perm.rencontres (Fin 2) 0 = {Equiv.swap 0 1} := by decide
  have heta_ind : pointFixingEigenval (Nat.Partition.indiscrete 2) 0 = 1 := by
    rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, hr0_swap, Finset.sum_singleton,
      spechtChar_indiscrete, Int.cast_one, finrank_spechtModule_indiscrete, Nat.cast_one, div_one]
  have heta_ones : pointFixingEigenval (TauCeti.Nat.Partition.ones 2) 0 = -1 := by
    rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, hr0_swap, Finset.sum_singleton,
      spechtChar_ones, Equiv.Perm.sign_swap (by decide), finrank_spechtModule_ones]
    norm_num
  -- Rewrite Theorem  and Lemma  on `n - k = 2`
  have hmain := pointFixingEigenval_eq_sum_derangement_mul_excited (Nat.sub_le n 2) lam
  have hgood := choose_eq_sum_excited_hook_div_prod_hookLength (Nat.sub_le n 2) lam
  -- Lift filtered sum over `(n - (n - 2)).Partition` to unfiltered sum over `(2 : ℕ).Partition`
  let eqv : (n - (n - 2)).Partition ≃ (2 : ℕ).Partition :=
    Equiv.cast (congrArg Nat.Partition hsub)
  have hdrop_filter_main :
      ∑ μ ∈ Finset.univ.filter (fun μ : (n - (n - 2)).Partition ↦
          YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition lam),
        (pointFixingEigenval μ 0 /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
            ∏ u ∈ E, (lam_d.hookLength u : ℝ) =
      ∑ μ : (2 : ℕ).Partition,
        (pointFixingEigenval μ 0 /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
            ∏ u ∈ E, (lam_d.hookLength u : ℝ) := by
    have hzero : ∑ μ ∈ Finset.univ.filter (fun μ : (n - (n - 2)).Partition ↦
          ¬ YoungDiagram.ofPartition μ ≤ lam_d),
        (pointFixingEigenval μ 0 /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ)) *
          ∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
            ∏ u ∈ E, (lam_d.hookLength u : ℝ) = 0 :=
      Finset.sum_eq_zero fun μ hμ ↦ by
        rw [excitedDiagrams_of_not_le (Finset.mem_filter.mp hμ).2,
          Finset.sum_empty, mul_zero]
    rw [← add_zero (∑ μ ∈ _, _), ← hzero, Finset.sum_filter_add_sum_filter_not]
    exact Fintype.sum_equiv eqv _ _ fun μ ↦ by
      obtain ⟨hd, he⟩ := cast_partition_diag_and_eta hsub μ
      rw [hd, he]
  have hdrop_filter_good :
      ∑ μ ∈ Finset.univ.filter (fun μ : (n - (n - 2)).Partition ↦
          YoungDiagram.ofPartition μ ≤ lam_d),
        (∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
          ∏ u ∈ E, (lam_d.hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ) =
      ∑ μ : (2 : ℕ).Partition,
        (∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
          ∏ u ∈ E, (lam_d.hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ) := by
    have hzero : ∑ μ ∈ Finset.univ.filter (fun μ : (n - (n - 2)).Partition ↦
          ¬ YoungDiagram.ofPartition μ ≤ lam_d),
        (∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.ofPartition μ) lam_d,
          ∏ u ∈ E, (lam_d.hookLength u : ℝ)) /
          ∏ u ∈ (YoungDiagram.ofPartition μ).cells,
            ((YoungDiagram.ofPartition μ).hookLength u : ℝ) = 0 :=
      Finset.sum_eq_zero fun μ hμ ↦ by
        rw [excitedDiagrams_of_not_le (Finset.mem_filter.mp hμ).2,
          Finset.sum_empty, zero_div]
    rw [← add_zero (∑ μ ∈ _, _), ← hzero, Finset.sum_filter_add_sum_filter_not]
    exact Fintype.sum_equiv eqv _ _ fun μ ↦ by
      rw [(cast_partition_diag_and_eta hsub μ).1]
  have hch : n.choose (n - 2) = n.choose 2 := by
    rw [← Nat.choose_symm (Nat.sub_le n 2), hsub]
  rw [hdrop_filter_main, show (∑ μ : (2 : ℕ).Partition, _) = ∑ μ ∈ Finset.univ, _ from rfl,
    huniv2, Finset.sum_pair hne2, heta_ind, heta_ones, hprod_ind, hprod_ones,
    YoungDiagram.ofPartition_indiscrete_eq_horizontal] at hmain
  rw [hch, hdrop_filter_good,
    show (∑ μ : (2 : ℕ).Partition, _) = ∑ μ ∈ Finset.univ, _ from rfl,
    huniv2, Finset.sum_pair hne2, hprod_ind, hprod_ones,
    YoungDiagram.ofPartition_indiscrete_eq_horizontal] at hgood
  have hcomb : pointFixingEigenval lam (n - 2) =
      (∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 2) lam_d,
        ∏ u ∈ E, (lam_d.hookLength u : ℝ)) - (n.choose 2 : ℝ) := by
    linarith
  rw [hcomb, sum_prod_excitedDiagrams_horizontal_two]

/-- **Hook-pair spectrum characterization of the complete transposition graph $T_n$**:
for $n \ge 2$, the eigenvalues of `SimpleGraph.transpositionGraph n` are given by the
diagonal/superdiagonal hook-pair sum minus $\binom{n}{2}$ as $\lambda$ ranges over `n.Partition`. -/
theorem mem_spectrumMultiset_transpositionGraph_iff_hook_pairs {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    θ ∈ (transpositionGraph n).spectrumMultiset ↔
      ∃ lam : n.Partition,
        (∑ p ∈ (Finset.range ((YoungDiagram.ofPartition lam).colLen 0) ×ˢ
              Finset.range ((YoungDiagram.ofPartition lam).colLen 0)).filter
            (fun p : ℕ × ℕ ↦
              p.1 ≤ p.2 ∧ (p.1, p.1) ∈ YoungDiagram.ofPartition lam ∧
                (p.2, p.2 + 1) ∈ YoungDiagram.ofPartition lam),
          ((YoungDiagram.ofPartition lam).hookLength (p.1, p.1) : ℝ) *
            ((YoungDiagram.ofPartition lam).hookLength (p.2, p.2 + 1) : ℝ)) -
          (n.choose 2 : ℝ) = θ := by
  have heqG := (pointFixingGraph_sub_two_eq_transpositionGraph hn).symm
  have hspec : (transpositionGraph n).spectrumMultiset =
      (pointFixingGraph n (n - 2)).spectrumMultiset := by
    congr 1
  rw [hspec, mem_spectrumMultiset_pointFixingGraph_iff (by omega : n - 2 < n) θ]
  exact exists_congr fun lam ↦ by rw [pointFixingEigenval_sub_two_eq_hook_pairs hn lam]

/-- **Hook-pair eigenvalue multiplicity formula in $T_n$**:
for $n \ge 2$ and $m \in \mathbb{R}$, the multiplicity of $m$ as an eigenvalue of
`SimpleGraph.transpositionGraph n` equals
$$\sum_{\substack{\lambda \vdash n \\
    \sum_{i \le j} h_\lambda(i, i) h_\lambda(j, j + 1) = \binom{n}{2} + m}}
  \left(\frac{n!}{\prod_{u \in [\lambda]} h_\lambda(u)}\right)^2.$$ -/
theorem eigenvalueMultiplicity_transpositionGraph_eq_hook_pairs {n : ℕ} (hn : 2 ≤ n) (m : ℝ) :
    (transpositionGraph n).eigenvalueMultiplicity m =
      (let _ := Classical.propDecidable
       ∑ lam : n.Partition,
         if (∑ p ∈ (Finset.range ((YoungDiagram.ofPartition lam).colLen 0) ×ˢ
                 Finset.range ((YoungDiagram.ofPartition lam).colLen 0)).filter
               (fun p : ℕ × ℕ ↦
                 p.1 ≤ p.2 ∧ (p.1, p.1) ∈ YoungDiagram.ofPartition lam ∧
                   (p.2, p.2 + 1) ∈ YoungDiagram.ofPartition lam),
             ((YoungDiagram.ofPartition lam).hookLength (p.1, p.1) : ℝ) *
               ((YoungDiagram.ofPartition lam).hookLength (p.2, p.2 + 1) : ℝ)) =
             (n.choose 2 : ℝ) + m then
           (n ! / ∏ u ∈ (YoungDiagram.ofPartition lam).cells,
             (YoungDiagram.ofPartition lam).hookLength u) ^ 2
         else 0) := by
  rw [eigenvalueMultiplicity_transpositionGraph n m]
  dsimp only
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have htot : (lam.totalContent : ℝ) = pointFixingEigenval lam (n - 2) :=
    (pointFixingEigenval_sub_two_eq_totalContent hn lam).symm
  rw [finrank_spechtModuleℂ_eq_factorial_div_prod_hookLength, htot,
    pointFixingEigenval_sub_two_eq_hook_pairs hn lam]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso
    apply h₂
    rw [add_comm, ← sub_eq_iff_eq_add]
    convert h₁ using 3
    ext p; simp
  · exfalso
    apply h₁
    rw [sub_eq_iff_eq_add, add_comm]
    convert h₂ using 2
    ext p; simp
  · rfl

end TranspositionGraphCorollary

end Papers.arxiv_2302_00929
