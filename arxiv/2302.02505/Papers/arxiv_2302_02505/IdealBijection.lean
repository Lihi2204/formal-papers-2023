module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v2), https://arxiv.org/abs/2302.02505v2. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_02505.IdealsAndPartitions

/-!
# Section 5 (Part I): Bijections Between Artinian Monomial Ideals

Formalization of the monomial-ideal bijections in Section 5 of Seth Ireland's paper
*A Bijection Between Strongly Stable and Totally Symmetric Partitions* (`arXiv:2302.02505v2`),
establishing the prefix-sum bijection $\Lambda : \mathcal{B}_d(n) \simeq \mathcal{F}_d(n)$,
the symmetrization bijection $\Omega : \mathcal{F}_d(n) \simeq \mathcal{T}_d(n)$, the composite
ideal bijection $\Omega \circ \Lambda : \mathcal{B}_d(n) \simeq \mathcal{T}_d(n)$, and explicit
witnesses for two intermediate proof discrepancies in Propositions 5.1 and 5.2.

## Main declarations

- **Prefix-sum exchange identities and ideal membership**:
  - `Papers.arxiv_2302_02505.prefixSum_exchange_succ`,
    `Papers.arxiv_2302_02505.monomial_prefixSum_exchange_succ`,
    `Papers.arxiv_2302_02505.prop5_1_proof_counterexample`,
    `Papers.arxiv_2302_02505.prefixSum_single_last`,
    `Papers.arxiv_2302_02505.prefixDiff_single_last`.
  - `Papers.arxiv_2302_02505.mem_prefixSumIdeal_iff_of_isDescStronglyStable`,
    `Papers.arxiv_2302_02505.prop5_2_proof_counterexample`.
- **Minimal Borel and prefix-sum generators**:
  - `Papers.arxiv_2302_02505.minimalMonomialExponents_prefixSumIdeal_eq_min`,
    `Papers.arxiv_2302_02505.monotone_of_mem_minimalMonomialExponents_prefixSumIdeal`,
    `Papers.arxiv_2302_02505.image_prefixSum_minimalBorelExponents`,
    `Papers.arxiv_2302_02505.minimalBorelExponents_eq_prefixDiff_min`,
    `Papers.arxiv_2302_02505.single_last_mem_minimalMonomialExponents_prefixSumIdeal`.
- **Bijection $\Lambda : \mathcal{B}_d(n) \simeq \mathcal{F}_d(n)$**:
  - `Papers.arxiv_2302_02505.lambdaMap`,
    `Papers.arxiv_2302_02505.lambdaMap_def`,
    `Papers.arxiv_2302_02505.coe_lambdaMap`,
    `Papers.arxiv_2302_02505.coe_set_lambdaMap`,
    `Papers.arxiv_2302_02505.lambdaInv`,
    `Papers.arxiv_2302_02505.lambdaInv_def`,
    `Papers.arxiv_2302_02505.lambdaEquiv`,
    `Papers.arxiv_2302_02505.lambdaEquiv_apply`,
    `Papers.arxiv_2302_02505.lambdaEquiv_symm_apply`.
- **Bijection $\Omega : \mathcal{F}_d(n) \simeq \mathcal{T}_d(n)$**:
  - `Papers.arxiv_2302_02505.symmetrizeFinset_minimalMonomialFinset_inter_monotone`,
    `Papers.arxiv_2302_02505.mem_symmetricIdealSet_span_symmetrize`,
    `Papers.arxiv_2302_02505.omegaMap`,
    `Papers.arxiv_2302_02505.omegaMap_def`,
    `Papers.arxiv_2302_02505.omegaInv`,
    `Papers.arxiv_2302_02505.omegaInv_def`,
    `Papers.arxiv_2302_02505.omegaEquiv`,
    `Papers.arxiv_2302_02505.omegaEquiv_apply`,
    `Papers.arxiv_2302_02505.omegaEquiv_symm_apply`.
- **Composite bijection $\Omega \circ \Lambda : \mathcal{B}_d(n) \simeq \mathcal{T}_d(n)$**:
  - `Papers.arxiv_2302_02505.stronglyStableIdealEquivSymmetricIdeal`,
    `Papers.arxiv_2302_02505.stronglyStableIdealEquivSymmetricIdeal_apply`,
    `Papers.arxiv_2302_02505.stronglyStableIdealEquivSymmetricIdeal_symm_apply`,
    `Papers.arxiv_2302_02505.mem_omegaLambda_iff_of_monotone`.

## Source correspondence

Corresponds to the ideal-level results in Section 5 (lines 441–568; excluding the `%`-commented
block at lines 583–617) of `main.tex` (`arXiv:2302.02505v2`):
- **Proposition 5.1 (lines 452–462)**: `prefixSum_exchange_succ`,
  `monomial_prefixSum_exchange_succ`, `prop5_1_proof_counterexample`,
  `prefixSum_single_last`, `prefixDiff_single_last`.
- **Proposition 5.2 (lines 466–493)**: `mem_prefixSumIdeal_iff_of_isDescStronglyStable`,
  `prop5_2_proof_counterexample`.
- **Proposition 5.3 (lines 495–503)**: `minimalMonomialExponents_prefixSumIdeal_eq_min`,
  `monotone_of_mem_minimalMonomialExponents_prefixSumIdeal`,
  `image_prefixSum_minimalBorelExponents`, `minimalBorelExponents_eq_prefixDiff_min`,
  `single_last_mem_minimalMonomialExponents_prefixSumIdeal`.
- **Map $\Lambda$ and Proposition 5.4 (lines 505–526)**: `lambdaMap`, `lambdaMap_def`,
  `coe_lambdaMap`, `coe_set_lambdaMap`, `lambdaInv`, `lambdaInv_def`, `lambdaEquiv`,
  `lambdaEquiv_apply`, `lambdaEquiv_symm_apply`.
- **Proposition 5.5, map $\Omega$, and Proposition 5.6 (lines 528–553)**:
  `symmetrizeFinset_minimalMonomialFinset_inter_monotone`,
  `mem_symmetricIdealSet_span_symmetrize`, `omegaMap`, `omegaMap_def`, `omegaInv`,
  `omegaInv_def`, `omegaEquiv`, `omegaEquiv_apply`, `omegaEquiv_symm_apply`.
- **Composite bijection $\Omega \circ \Lambda$ (lines 555–558, 578–580)**:
  `stronglyStableIdealEquivSymmetricIdeal`,
  `stronglyStableIdealEquivSymmetricIdeal_apply`,
  `stronglyStableIdealEquivSymmetricIdeal_symm_apply`, `mem_omegaLambda_iff_of_monotone`.

## Formalization Notes

Two proof-level discrepancies in Section 5 of `arXiv:2302.02505v2` are witnessed explicitly:
1. **Proof of Proposition 5.1 (line 459)**: the intermediate exponent display applies
   pairwise differences $(a_1, a_2 - a_1, \dots, a_q - a_{q-1} - 1, a_{q+1} - a_q, \dots,
   a_d - a_{d-1})$ instead of cumulative prefix sums. For $\alpha = (1, 2, 2) \in \mathbb{N}^3$
   and $q = 1$ (0-indexed), $\psi(\alpha - e_1 + e_2) = (1, 2, 5) \ne (1, 0, 0)$, witnessed by
   `prop5_1_proof_counterexample`. The statement of Proposition 5.1 remains true via
   `prefixSum_exchange_succ` and `monomial_prefixSum_exchange_succ`.
2. **Proof of Proposition 5.2 (line 492)**: for an arbitrary minimal generator
   $g = \mathbf{x}^c \in G(I)$ satisfying $\psi(g) \mid \psi(m)$ with $m = \mathbf{x}^a \in I$,
   the proof asserts $k_{d-1} = (a_1 + \dots + a_{d-1}) - (c_1 + \dots + c_{d-1}) \le c_d$.
   This fails in general (for $I = (x_1, x_2^2) \in \mathcal{B}_2(2)$, $c = (0, 2) \in G(I)$, and
   $a = (3, 0)$, one has $\psi(c) = (0, 2) \le (3, 3) = \psi(a)$, yet $k_1 = 3 > 2 = c_2$),
   witnessed by `prop5_2_proof_counterexample`. The statement of Proposition 5.2 remains true via
   the degree-equalized Borel move characterization.
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### 1. Prefix-sum exchange identities and ideal membership -/

section PrefixSumIdentities

open PaperLib MvPolynomial PaperLib.MvPolynomial

private lemma mem_span_monomial_image_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    monomial α (1 : R) ∈ Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' S) ↔
      ∃ β ∈ S, β ≤ α := by
  classical
  rw [mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- **Proposition 5.1 (exponent form)** (`arXiv:2302.02505v2`, Section 5): shifting one unit from
variable `q` to `q + 1` subtracts `1` from the `q`-th coordinate of `prefixSum` and leaves all
other prefix sums unchanged. -/
theorem prefixSum_exchange_succ {d : ℕ} {α : Fin d →₀ ℕ} {q : Fin d}
    (hq0 : 0 < α q) (hq : q.val + 1 < d) :
    prefixSum (α - Finsupp.single q 1 + Finsupp.single ⟨q.val + 1, hq⟩ 1) =
      prefixSum α - Finsupp.single q 1 :=
  prefixSum_sub_single_add_single_succ hq0 hq

/-- **Proposition 5.1 (monomial form)** (`arXiv:2302.02505v2`, Section 5): multiplying the monic
monomial of `prefixSum (α - single q 1 + single ⟨q.val + 1, hq⟩ 1)` by `X q` recovers
`monomial (prefixSum α) 1`. -/
theorem monomial_prefixSum_exchange_succ {d : ℕ} {R : Type*} [CommSemiring R]
    {α : Fin d →₀ ℕ} {q : Fin d} (hq0 : 0 < α q) (hq : q.val + 1 < d) :
    monomial (prefixSum (α - Finsupp.single q 1 + Finsupp.single ⟨q.val + 1, hq⟩ 1)) (1 : R) *
        X q =
      monomial (prefixSum α) (1 : R) := by
  have hle : Finsupp.single q 1 ≤ prefixSum α := by
    rw [Finsupp.single_le_iff, prefixSum_apply]
    have hαq : α q ≤ ∑ i ∈ Finset.Iic q, α i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    omega
  rw [prefixSum_exchange_succ hq0 hq, X, monomial_mul_monomial, mul_one,
    tsub_add_cancel_of_le hle]

/-- Explicit counterexample to the intermediate pairwise-difference formula printed in the
proof of Proposition 5.1 (`arXiv:2302.02505v2`, line 459): for
`α = single 0 1 + single 1 2 + single 2 2` (with `0 < α 1`, `α 0 + 1 ≤ α 1`, and
`α 1 ≤ α 2`), `prefixSum (α - single 1 1 + single 2 1)` equals `(1, 2, 5)`, whereas
`![α 0, α 1 - α 0 - 1, α 2 - α 1]` equals `(1, 0, 0)`. -/
theorem prop5_1_proof_counterexample :
    ∃ α : Fin 3 →₀ ℕ,
      0 < α 1 ∧
      α 0 + 1 ≤ α 1 ∧
      α 1 ≤ α 2 ∧
      prefixSum (α - Finsupp.single 1 1 + Finsupp.single 2 1) ≠
        Finsupp.equivFunOnFinite.symm ![α 0, α 1 - α 0 - 1, α 2 - α 1] := by
  let α : Fin 3 →₀ ℕ :=
    Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 2 + Finsupp.single 2 2
  refine ⟨α, by simp [α], by simp [α], by simp [α], fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h 1
  have hl : prefixSum (α - Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1) 1 = 2 := by
    have h2 : (2 : Fin 3) = ⟨(1 : Fin 3).val + 1, by decide⟩ := rfl
    rw [h2, prefixSum_exchange_succ (by simp [α] : (0 : ℕ) < α 1) (by decide),
      Finsupp.tsub_apply, Finsupp.single_eq_same, prefixSum_apply]
    have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
    rw [hIic, Finset.sum_pair (by decide)]
    simp [α]
  have hr : (Finsupp.equivFunOnFinite.symm
      (![α 0, α 1 - α 0 - 1, α 2 - α 1] : Fin 3 → ℕ)) 1 = 0 := by
    change (![α 0, α 1 - α 0 - 1, α 2 - α 1] : Fin 3 → ℕ) 1 = 0
    simp [α]
  rw [hl, hr] at h1
  exact absurd h1 (by decide)

/-- For `0 < d`, `prefixSum` fixes pure powers of the last variable `⟨d - 1, _⟩`. -/
theorem prefixSum_single_last {d : ℕ} (hd : 0 < d) (n : ℕ) :
    prefixSum (Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n) =
      Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  ext k
  rw [prefixSum_single]
  by_cases hkl : k = last
  · subst hkl; simp
  · have hnot : ¬ last ≤ k := fun hle ↦
      hkl (le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt k.isLt)) hle)
    rw [ite_eq_right hnot, Finsupp.single_eq_of_ne hkl]

/-- For `0 < d`, `prefixDiff` fixes pure powers of the last variable `⟨d - 1, _⟩`. -/
theorem prefixDiff_single_last {d : ℕ} (hd : 0 < d) (n : ℕ) :
    prefixDiff (Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n) =
      Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n := by
  conv_lhs => rw [← prefixSum_single_last hd n]
  exact prefixDiff_prefixSum _

/-- **Proposition 5.2** (`arXiv:2302.02505v2`, Section 5): over `[Nontrivial R]`, for a
descending strongly stable ideal `I`, a monic monomial belongs to `I` if and only if its
prefix-sum monic monomial belongs to `prefixSumIdeal R I`. -/
theorem mem_prefixSumIdeal_iff_of_isDescStronglyStable {d : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I)
    {α : Fin d →₀ ℕ} :
    monomial α (1 : R) ∈ I ↔ monomial (prefixSum α) (1 : R) ∈ prefixSumIdeal R I := by
  rw [← mem_monomialUpperSet_iff, ← mem_monomialUpperSet_iff]
  exact hI.mem_monomialUpperSet_iff_prefixSum

/-- Explicit counterexample to the intermediate inequality `k_{d-1} ≤ c_d` claimed in the
proof of Proposition 5.2 (`arXiv:2302.02505v2`, line 492): for
`I = (X 0, X 1 ^ 2) ∈ stronglyStableIdealSet ℚ 2 2`, `c = single 1 2 ∈ minimalMonomialExponents I`,
and `a = single 0 3`, one has `monomial a 1 ∈ I` and `prefixSum c ≤ prefixSum a`, yet
`c 1 < a 0 - c 0` (`2 < 3`). -/
theorem prop5_2_proof_counterexample :
    ∃ I ∈ stronglyStableIdealSet ℚ 2 2,
      ∃ c ∈ minimalMonomialExponents I,
        ∃ a : Fin 2 →₀ ℕ,
          monomial a (1 : ℚ) ∈ I ∧
          prefixSum c ≤ prefixSum a ∧
          c 1 < a 0 - c 0 := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ({X (0 : Fin 2), X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
  have hspan : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 1, Finsupp.single 1 2}) := by
    dsimp only [I]
    congr 1
    rw [X, X_pow_eq_monomial, Set.image_insert_eq, Set.image_singleton]
  have hmem_iff : ∀ α : Fin 2 →₀ ℕ, monomial α (1 : ℚ) ∈ I ↔ 1 ≤ α 0 ∨ 2 ≤ α 1 := fun α ↦ by
    rw [hspan, mem_span_monomial_image_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Finsupp.single_le_iff]
  have hM : IsMonomialIdeal I := hspan ▸ isMonomialIdeal_span_monomial_image _
  have hc_min : Finsupp.single (1 : Fin 2) 2 ∈ minimalMonomialExponents I := by
    rw [mem_minimalMonomialExponents_iff]
    refine ⟨mem_monomialUpperSet_iff.mpr ((hmem_iff _).mpr (Or.inr (by simp))),
      fun β hβ hle ↦ ?_⟩
    dsimp only at hβ
    rw [mem_monomialUpperSet_iff, hmem_iff] at hβ
    have h0 : β 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 0)
    have h1 : 2 ≤ β 1 := by omega
    intro k
    fin_cases k
    · simp
    · simpa using h1
  have hArt : I ∈ artinianMonomialIdealSet ℚ 2 2 := by
    rw [mem_artinianMonomialIdealSet_iff (by decide : 0 < 2)]
    refine ⟨hM, fun j ↦ ?_, ⟨1, hc_min⟩⟩
    fin_cases j <;> (rw [X_pow_eq_monomial, hmem_iff]; simp)
  have hss : IsDescStronglyStable I := by
    refine ⟨hM, fun α i j hij hαj hmem ↦ ?_⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    rw [hmem_iff] at hmem ⊢
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
    omega
  refine ⟨I, ⟨hArt, hss⟩, Finsupp.single 1 2, hc_min, Finsupp.single 0 3,
    (hmem_iff _).mpr (Or.inl (by simp)), fun k ↦ ?_, by simp⟩
  rw [prefixSum_single, prefixSum_single]
  fin_cases k <;> simp

end PrefixSumIdentities

/-! ### 2. Minimal Borel and prefix-sum generating sets -/

section MinimalBorelPrefixSum

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- **Proposition 5.3 (minimal prefix-sum generators)** (`arXiv:2302.02505v2`, Section 5): over
`[Nontrivial R]`, for a descending strongly stable ideal `I`, the minimal monomial exponents of
`prefixSumIdeal R I` are precisely the coordinatewise minimal elements of
`prefixSum '' minimalMonomialExponents I`. -/
theorem minimalMonomialExponents_prefixSumIdeal_eq_min {d : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) :
    minimalMonomialExponents (prefixSumIdeal R I) =
      {β | Minimal (· ∈ prefixSum '' minimalMonomialExponents I) β} := by
  ext β
  rw [mem_minimalMonomialExponents_iff]
  constructor
  · intro hβ
    have hsub : minimalMonomialExponents (prefixSumIdeal R I) ⊆
        prefixSum '' minimalMonomialExponents I :=
      IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
        (by rw [prefixSumIdeal_def, Set.image_image])
    refine ⟨hsub hβ, fun γ hγ hγβ ↦ ?_⟩
    obtain ⟨α, hαmin, rfl⟩ := hγ
    exact hβ.le_of_le (hI.mem_monomialUpperSet_iff_prefixSum.mp hαmin.prop) hγβ
  · rintro ⟨⟨α, hαmin, rfl⟩, hβmin⟩
    refine ⟨hI.mem_monomialUpperSet_iff_prefixSum.mp hαmin.prop, fun δ hδ hδα ↦ ?_⟩
    obtain ⟨γ, hγmin, hγδ⟩ := mem_monomialUpperSet_prefixSumIdeal_iff.mp hδ
    exact (hβmin ⟨γ, hγmin, rfl⟩ (hγδ.trans hδα)).trans hγδ

/-- Over `[Nontrivial R]`, every minimal monomial exponent of `prefixSumIdeal R I` is weakly
increasing (`Monotone`). -/
theorem monotone_of_mem_minimalMonomialExponents_prefixSumIdeal {d : ℕ} {R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial (Fin d) R)} {β : Fin d →₀ ℕ}
    (hβ : β ∈ minimalMonomialExponents (prefixSumIdeal R I)) :
    Monotone (β : Fin d → ℕ) := by
  have hsub : minimalMonomialExponents (prefixSumIdeal R I) ⊆
      prefixSum '' minimalMonomialExponents I :=
    IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      (by rw [prefixSumIdeal_def, Set.image_image])
  obtain ⟨α, _, rfl⟩ := hsub hβ
  exact monotone_prefixSum α

/-- Over `[Nontrivial R]`, `prefixSum` maps `minimalBorelExponents I` onto
`minimalMonomialExponents (prefixSumIdeal R I)`. -/
theorem image_prefixSum_minimalBorelExponents {d : ℕ} {R : Type*}
    [CommSemiring R] [Nontrivial R] (I : Ideal (MvPolynomial (Fin d) R)) :
    prefixSum '' minimalBorelExponents I = minimalMonomialExponents (prefixSumIdeal R I) := by
  ext β
  simp only [Set.mem_image, mem_minimalBorelExponents_iff]
  refine ⟨fun ⟨α, hα, hαβ⟩ ↦ hαβ ▸ hα, fun hβ ↦ ?_⟩
  have hps : prefixSum (prefixDiff β) = β :=
    prefixSum_prefixDiff_of_monotone (monotone_of_mem_minimalMonomialExponents_prefixSumIdeal hβ)
  exact ⟨prefixDiff β, hps.symm ▸ hβ, hps⟩

/-- **Proposition 5.3 (minimal Borel generators)** (`arXiv:2302.02505v2`, Section 5): over
`[Nontrivial R]`, for a descending strongly stable ideal `I`, `minimalBorelExponents I` equals
the `prefixDiff` image of the minimal elements of `prefixSum '' minimalMonomialExponents I`. -/
theorem minimalBorelExponents_eq_prefixDiff_min {d : ℕ} {R : Type*}
    [CommSemiring R] [Nontrivial R] {I : Ideal (MvPolynomial (Fin d) R)}
    (hI : IsDescStronglyStable I) :
    minimalBorelExponents I =
      prefixDiff '' {β | Minimal (· ∈ prefixSum '' minimalMonomialExponents I) β} := by
  rw [← minimalMonomialExponents_prefixSumIdeal_eq_min hI,
    ← image_prefixSum_minimalBorelExponents I, Set.image_image]
  ext α
  simp only [Set.mem_image, prefixDiff_prefixSum, exists_eq_right]

/-- For `0 < d`, `0 < n`, and `I ∈ stronglyStableIdealSet K d n`, the pure power of the last
variable `single ⟨d - 1, _⟩ n` is a minimal monomial exponent of `prefixSumIdeal K I`. -/
theorem single_last_mem_minimalMonomialExponents_prefixSumIdeal {K : Type*} [Field K]
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ stronglyStableIdealSet K d n) :
    Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n ∈
      minimalMonomialExponents (prefixSumIdeal K I) := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hlast_min : Finsupp.single last n ∈ minimalMonomialExponents I :=
    single_last_mem_of_mem_stronglyStableIdealSet hd hn hI
  have hss : IsDescStronglyStable I := (mem_stronglyStableIdealSet_iff.mp hI).2
  rw [mem_minimalMonomialExponents_iff]
  refine ⟨?_, fun δ hδ hδle ↦ ?_⟩
  · rw [← prefixSum_single_last hd n]
    exact hss.mem_monomialUpperSet_iff_prefixSum.mp hlast_min.prop
  · obtain ⟨γ, hγmin, hγδ⟩ := mem_monomialUpperSet_prefixSumIdeal_iff.mp hδ
    have hγps : prefixSum γ ≤ Finsupp.single last n := hγδ.trans hδle
    have hpure : isPurePower γ last := fun i hi ↦ by
      have hi_le : γ i ≤ prefixSum γ i := by
        rw [prefixSum_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
      have h0 : (Finsupp.single last n) i = 0 := Finsupp.single_eq_of_ne hi
      exact Nat.eq_zero_of_le_zero (hi_le.trans ((hγps i).trans_eq h0))
    obtain ⟨k, rfl⟩ := isPurePower_iff_exists_single.mp hpure
    have hkn : k ≤ n := by
      have hlast_le := hγps last
      rw [prefixSum_single_last hd k, Finsupp.single_eq_same, Finsupp.single_eq_same] at hlast_le
      exact hlast_le
    have hle_last : Finsupp.single last k = Finsupp.single last n :=
      hlast_min.eq_of_le hγmin.prop (Finsupp.single_mono hkn)
    rw [hle_last, prefixSum_single_last hd n] at hγδ
    exact hγδ

end MinimalBorelPrefixSum

/-! ### 3. The bijection $\Lambda : \mathcal{B}_d(n) \simeq \mathcal{F}_d(n)$ -/

section LambdaBijection

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- The map $\Lambda : \mathcal{B}_d(n) \to \mathcal{F}_d(n)$ (`arXiv:2302.02505v2`, Section 5)
sending a descending strongly stable Artinian ideal `I` to the finite set of minimal monomial
exponents of `prefixSumIdeal K I`. -/
noncomputable def lambdaMap {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : stronglyStableIdealSet K d n) : IncreasingGenFinset d n := by
  refine ⟨minimalMonomialFinset (prefixSumIdeal K I.1), ?_⟩
  rw [mem_increasingGenSet_iff]
  refine ⟨hd, fun β hβ ↦ ?_, ?_, fun _ ↦ ?_, fun β hβ j ↦ ?_⟩
  · rw [Finset.mem_coe, mem_minimalMonomialFinset_iff] at hβ
    exact monotone_of_mem_minimalMonomialExponents_prefixSumIdeal hβ
  · rw [coe_minimalMonomialFinset]
    exact isAntichain_minimalMonomialExponents _
  · rw [mem_minimalMonomialFinset_iff]
    exact single_last_mem_minimalMonomialExponents_prefixSumIdeal hd hn I.2
  · rw [mem_minimalMonomialFinset_iff, ← image_prefixSum_minimalBorelExponents] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    have hα_min : α ∈ minimalMonomialExponents I.1 :=
      minimalBorelExponents_subset_minimalMonomialExponents I.1 hα
    have hdeg : α.degree ≤ n := degree_le_of_mem_stronglyStableIdealSet hd hn I.2 hα_min
    let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    have hjl : j ≤ last := Fin.le_def.mpr (Nat.le_pred_of_lt j.isLt)
    exact ((monotone_prefixSum α hjl).trans_eq (prefixSum_last hd α)).trans hdeg

/-- Definitional unfolding of the underlying finset of `lambdaMap`. -/
theorem lambdaMap_def {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : stronglyStableIdealSet K d n) :
    (lambdaMap hd hn I).1 = minimalMonomialFinset (prefixSumIdeal K I.1) := by
  rfl

/-- Finset formula for `lambdaMap`: `(lambdaMap hd hn I).1` is the `prefixSum` image of
`minimalBorelFinset I.1`. -/
theorem coe_lambdaMap {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : stronglyStableIdealSet K d n) :
    (lambdaMap hd hn I).1 = (minimalBorelFinset I.1).image prefixSum := by
  rw [lambdaMap_def, ← Finset.coe_inj, coe_minimalMonomialFinset, Finset.coe_image,
    coe_minimalBorelFinset, image_prefixSum_minimalBorelExponents]

/-- Underlying set formula for `lambdaMap`: `((lambdaMap hd hn I).1 : Set _)` equals
`prefixSum '' minimalBorelExponents I.1`. -/
theorem coe_set_lambdaMap {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : stronglyStableIdealSet K d n) :
    ((lambdaMap hd hn I).1 : Set (Fin d →₀ ℕ)) = prefixSum '' minimalBorelExponents I.1 := by
  rw [coe_lambdaMap hd hn I, Finset.coe_image, coe_minimalBorelFinset]

/-- The inverse map $\Lambda^{-1} : \mathcal{F}_d(n) \to \mathcal{B}_d(n)$ (`arXiv:2302.02505v2`,
Section 5) sending an antichain `S` of monotone exponents to the Borel closure of `prefixDiff '' S`.
-/
noncomputable def lambdaInv {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) : stronglyStableIdealSet K d n := by
  let J : Ideal (MvPolynomial (Fin d) K) := borelClosure K (prefixDiff '' (S.1 : Set (Fin d →₀ ℕ)))
  have hS := mem_increasingGenSet_iff.mp S.2
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hlast_in : Finsupp.single last n ∈ prefixDiff '' (S.1 : Set (Fin d →₀ ℕ)) :=
    ⟨Finsupp.single last n, hS.2.2.2.1 hd, prefixDiff_single_last hd n⟩
  have hJ_dss : IsDescStronglyStable J := isDescStronglyStable_borelClosure K _
  have hJ_art : J ∈ artinianMonomialIdealSet K d n := by
    rw [mem_artinianMonomialIdealSet_iff hn]
    refine ⟨hJ_dss.isMonomialIdeal, fun j ↦ ?_, ⟨last, ?_⟩⟩
    · rw [X_pow_eq_monomial, ← mem_monomialUpperSet_iff, mem_monomialUpperSet_borelClosure_iff]
      refine ⟨Finsupp.single last n, hlast_in, fun k ↦ ?_⟩
      rw [prefixSum_single_last hd n, prefixSum_single]
      by_cases hkl : k = last
      · have hjl : j ≤ last := Fin.le_def.mpr (Nat.le_pred_of_lt j.isLt)
        rw [hkl, ite_eq_left hjl]
        dsimp only [last]
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hkl]
        exact Nat.zero_le _
    · rw [mem_minimalMonomialExponents_iff]
      refine ⟨mem_monomialUpperSet_iff.mpr (monomial_mem_borelClosure_of_mem hlast_in),
        fun β hβ hβle ↦ ?_⟩
      obtain ⟨α, ⟨γ, hγS, rfl⟩, hαγ⟩ := mem_monomialUpperSet_borelClosure_iff.mp hβ
      have hγ_mono : Monotone (γ : Fin d → ℕ) := hS.2.1 hγS
      rw [prefixSum_prefixDiff_of_monotone hγ_mono] at hαγ
      have hβps : prefixSum β ≤ Finsupp.single last n := by
        rw [← prefixSum_single_last hd n]
        exact prefixSum_mono hβle
      have hγ_eq : γ = Finsupp.single last n :=
        hS.2.2.1.eq hγS (hS.2.2.2.1 hd) (hαγ.trans hβps)
      have hps_eq : prefixSum β = Finsupp.single last n :=
        le_antisymm hβps (hγ_eq ▸ hαγ)
      have hβ_eq : β = Finsupp.single last n :=
        prefixSum_injective (hps_eq.trans (prefixSum_single_last hd n).symm)
      rw [hβ_eq]
  exact ⟨J, ⟨hJ_art, hJ_dss⟩⟩

/-- Definitional unfolding of the underlying ideal of `lambdaInv`. -/
theorem lambdaInv_def {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) :
    (lambdaInv (K := K) hd hn S).1 =
      borelClosure K (prefixDiff '' (S.1 : Set (Fin d →₀ ℕ))) := by
  rfl

/-- **Proposition 5.4** (`arXiv:2302.02505v2`, Section 5): bijection
$\Lambda : \mathcal{B}_d(n) \simeq \mathcal{F}_d(n)$ between descending strongly stable Artinian
monomial ideals and finite monotone generating antichains. -/
noncomputable def lambdaEquiv (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    stronglyStableIdealSet K d n ≃ IncreasingGenFinset d n where
  toFun := lambdaMap hd hn
  invFun := lambdaInv hd hn
  left_inv I := Subtype.ext <| by
    rw [lambdaInv_def, coe_set_lambdaMap hd hn I, Set.image_image]
    have himg : (fun x : Fin d →₀ ℕ ↦ prefixDiff (prefixSum x)) '' minimalBorelExponents I.1 =
        minimalBorelExponents I.1 := by
      ext α
      simp only [Set.mem_image, prefixDiff_prefixSum, exists_eq_right]
    rw [himg]
    exact I.2.2.borelClosure_minimalBorelExponents
  right_inv S := Subtype.ext <| by
    rw [← Finset.coe_inj, coe_set_lambdaMap]
    have hS := mem_increasingGenSet_iff.mp S.2
    have hsub : prefixSum '' minimalBorelExponents (lambdaInv (K := K) hd hn S).1 ⊆
        (S.1 : Set (Fin d →₀ ℕ)) := by
      have hmb : minimalBorelExponents (lambdaInv (K := K) hd hn S).1 ⊆
          prefixDiff '' (S.1 : Set (Fin d →₀ ℕ)) :=
        (isDescStronglyStable_borelClosure K _).minimalBorelExponents_subset_of_borelClosure_eq
          (lambdaInv_def hd hn S).symm
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨γ, hγS, rfl⟩ := hmb hα
      rwa [prefixSum_prefixDiff_of_monotone (hS.2.1 hγS)]
    refine Set.Subset.antisymm hsub fun γ hγS ↦ ?_
    rw [image_prefixSum_minimalBorelExponents, mem_minimalMonomialExponents_iff]
    have hγ_mono : Monotone (γ : Fin d → ℕ) := hS.2.1 hγS
    have hps_pd : prefixSum (prefixDiff γ) = γ := prefixSum_prefixDiff_of_monotone hγ_mono
    refine ⟨?_, fun δ hδ hδγ ↦ ?_⟩
    · rw [← hps_pd, lambdaInv_def]
      refine (isDescStronglyStable_borelClosure K _).mem_monomialUpperSet_iff_prefixSum.mp ?_
      exact mem_monomialUpperSet_iff.mpr (monomial_mem_borelClosure_of_mem ⟨γ, hγS, rfl⟩)
    · obtain ⟨η, hηmin, hηδ⟩ := mem_monomialUpperSet_prefixSumIdeal_iff.mp hδ
      have hη_mem :
          η ∈ monomialUpperSet (borelClosure K (prefixDiff '' (S.1 : Set (Fin d →₀ ℕ)))) :=
        lambdaInv_def (K := K) hd hn S ▸ hηmin.prop
      obtain ⟨α, ⟨γ', hγ'S, rfl⟩, hαη⟩ := mem_monomialUpperSet_borelClosure_iff.mp hη_mem
      rw [prefixSum_prefixDiff_of_monotone (hS.2.1 hγ'S)] at hαη
      have hγ_eq : γ' = γ := hS.2.2.1.eq hγ'S hγS (hαη.trans (hηδ.trans hδγ))
      exact (hγ_eq ▸ hαη).trans hηδ

/-- Forward evaluation of `lambdaEquiv`. -/
@[simp]
theorem lambdaEquiv_apply (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : stronglyStableIdealSet K d n) :
    lambdaEquiv K hd hn I = lambdaMap hd hn I := by
  rfl

/-- Inverse evaluation of `lambdaEquiv`. -/
@[simp]
theorem lambdaEquiv_symm_apply (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) :
    (lambdaEquiv K hd hn).symm S = lambdaInv hd hn S := by
  rfl

end LambdaBijection

/-! ### 4. Symmetrization and the bijection $\Omega : \mathcal{F}_d(n) \simeq \mathcal{T}_d(n)$ -/

section OmegaBijection

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- **Proposition 5.5** (`arXiv:2302.02505v2`, Section 5): finset version of the symmetric
minimal-generator decomposition; for a symmetric monomial ideal `I`, symmetrizing the weakly
increasing minimal monomial exponents recovers `minimalMonomialFinset I`. -/
theorem symmetrizeFinset_minimalMonomialFinset_inter_monotone {d : ℕ} {R : Type*}
    [CommSemiring R] {I : Ideal (MvPolynomial (Fin d) R)}
    (hM : IsMonomialIdeal I) (hS : IsSymmetricIdeal I) :
    symmetrizeFinset ((minimalMonomialFinset I).filter
        fun α : Fin d →₀ ℕ ↦ Monotone (α : Fin d → ℕ)) =
      minimalMonomialFinset I := by
  rw [← Finset.coe_inj, coe_symmetrizeFinset, coe_minimalMonomialFinset]
  have hcoe : (((minimalMonomialFinset I).filter
      fun α : Fin d →₀ ℕ ↦ Monotone (α : Fin d → ℕ)) : Set (Fin d →₀ ℕ)) =
      minimalMonomialExponents I ∩ {α | Monotone (α : Fin d → ℕ)} := by
    ext α
    simp
  rw [hcoe]
  exact hS.symmetrize_minimalMonomialExponents_inter_monotone hM

/-- The symmetric monomial ideal spanned by `symmetrizeExponents S` for `S ∈ increasingGenSet d n`
belongs to `symmetricIdealSet K d n`. -/
theorem mem_symmetricIdealSet_span_symmetrize (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d)
    (hn : 0 < n) (S : IncreasingGenFinset d n) :
    Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        symmetrizeExponents (S.1 : Set (Fin d →₀ ℕ))) ∈
      symmetricIdealSet K d n := by
  have hS := mem_increasingGenSet_iff.mp S.2
  have hA_mono : (S.1 : Set (Fin d →₀ ℕ)) ⊆ {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)} :=
    fun α hα ↦ mem_monotoneExponents_iff.mp (hS.2.1 hα)
  rw [mem_symmetricIdealSet_iff, mem_artinianMonomialIdealSet_iff hn]
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hlast_in : Finsupp.single last n ∈ S.1 := hS.2.2.2.1 hd
  refine ⟨⟨isMonomialIdeal_span_monomial_image (symmetrizeExponents (S.1 : Set (Fin d →₀ ℕ))),
      fun j ↦ ?_, ⟨last, ?_⟩⟩, isSymmetricIdeal_span_symmetrize (S.1 : Set (Fin d →₀ ℕ))⟩
  · rw [X_pow_eq_monomial]
    refine Ideal.subset_span ⟨Finsupp.single j n, ?_, rfl⟩
    refine ⟨Finsupp.single last n, hlast_in, Equiv.swap last j, ?_⟩
    simp [Finsupp.mapDomain_single]
  · rw [minimalMonomialExponents_span_symmetrize (R := K) hA_mono hS.2.2.1]
    exact subset_symmetrizeExponents _ hlast_in

/-- The map $\Omega : \mathcal{F}_d(n) \to \mathcal{T}_d(n)$ (`arXiv:2302.02505v2`, Section 5)
sending a finite monotone antichain `S` to the symmetric monomial ideal generated by
`symmetrizeExponents S`. -/
noncomputable def omegaMap (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) : symmetricIdealSet K d n :=
  ⟨Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
      symmetrizeExponents (S.1 : Set (Fin d →₀ ℕ))),
    mem_symmetricIdealSet_span_symmetrize K hd hn S⟩

/-- Definitional unfolding of the underlying ideal of `omegaMap`. -/
theorem omegaMap_def (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) :
    (omegaMap K hd hn S).1 =
      Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        symmetrizeExponents (S.1 : Set (Fin d →₀ ℕ))) := by
  rfl

/-- The inverse map $\Omega^{-1} : \mathcal{T}_d(n) \to \mathcal{F}_d(n)$ (`arXiv:2302.02505v2`,
Section 5) sending a symmetric Artinian monomial ideal `I` to its weakly increasing minimal
monomial exponents. -/
noncomputable def omegaInv {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : symmetricIdealSet K d n) : IncreasingGenFinset d n := by
  refine ⟨(minimalMonomialFinset I.1).filter fun α : Fin d →₀ ℕ ↦ Monotone (α : Fin d → ℕ), ?_⟩
  rw [mem_increasingGenSet_iff]
  have hI_art := (mem_artinianMonomialIdealSet_iff hn).mp I.2.1
  refine ⟨hd, fun α hα ↦ ?_, ?_, fun _ ↦ ?_, fun α hα j ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hα
    exact hα.2
  · intro α hα β hβ hne hle
    rw [Finset.mem_coe, Finset.mem_filter, mem_minimalMonomialFinset_iff] at hα hβ
    exact isAntichain_minimalMonomialExponents I.1 hα.1 hβ.1 hne hle
  · rw [Finset.mem_filter, mem_minimalMonomialFinset_iff]
    refine ⟨single_last_mem_of_mem_symmetricIdealSet hd hn I.2, fun i j hij ↦ ?_⟩
    set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    by_cases hil : i = last
    · have hjl : j = last := le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt j.isLt)) (hil ▸ hij)
      rw [hil, hjl]
    · simp [Finsupp.single_eq_of_ne hil]
  · rw [Finset.mem_filter, mem_minimalMonomialFinset_iff] at hα
    by_contra hgt
    push Not at hgt
    have hpow : Finsupp.single j n ∈ monomialUpperSet I.1 := by
      rw [mem_monomialUpperSet_iff, ← X_pow_eq_monomial]
      exact hI_art.2.1 j
    have heq := hα.1.eq_of_le hpow (Finsupp.single_le_iff.mpr hgt.le)
    have hval := DFunLike.congr_fun heq j
    simp only [Finsupp.single_eq_same] at hval
    omega

/-- Definitional unfolding of the underlying finset of `omegaInv`. -/
theorem omegaInv_def {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : symmetricIdealSet K d n) :
    (omegaInv hd hn I).1 =
      (minimalMonomialFinset I.1).filter fun α : Fin d →₀ ℕ ↦ Monotone (α : Fin d → ℕ) := by
  rfl

/-- **Proposition 5.6** (`arXiv:2302.02505v2`, Section 5): bijection
$\Omega : \mathcal{F}_d(n) \simeq \mathcal{T}_d(n)$ between finite monotone generating antichains
and symmetric Artinian monomial ideals. -/
noncomputable def omegaEquiv (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    IncreasingGenFinset d n ≃ symmetricIdealSet K d n where
  toFun := omegaMap K hd hn
  invFun := omegaInv hd hn
  left_inv S := Subtype.ext <| by
    rw [omegaInv_def, ← Finset.coe_inj, omegaMap_def]
    have hcoe : (((minimalMonomialFinset (Ideal.span ((fun α : Fin d →₀ ℕ ↦
        monomial α (1 : K)) '' symmetrizeExponents (S.1 : Set _)))).filter
        fun α : Fin d →₀ ℕ ↦ Monotone (α : Fin d → ℕ)) : Set (Fin d →₀ ℕ)) =
        minimalMonomialExponents (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
          symmetrizeExponents (S.1 : Set _))) ∩ {α | Monotone (α : Fin d → ℕ)} := by
      ext α
      simp
    rw [hcoe]
    have hS := mem_increasingGenSet_iff.mp S.2
    exact minimalMonomialExponents_span_symmetrize_inter_monotone hS.2.1 hS.2.2.1
  right_inv I := Subtype.ext <| by
    rw [omegaMap_def, omegaInv_def, ← coe_symmetrizeFinset,
      symmetrizeFinset_minimalMonomialFinset_inter_monotone I.2.1.1 I.2.2,
      coe_minimalMonomialFinset]
    exact I.2.1.1.eq_span_minimalMonomialExponents.symm

/-- Forward evaluation of `omegaEquiv`. -/
@[simp]
theorem omegaEquiv_apply (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (S : IncreasingGenFinset d n) :
    omegaEquiv K hd hn S = omegaMap K hd hn S := by
  rfl

/-- Inverse evaluation of `omegaEquiv`. -/
@[simp]
theorem omegaEquiv_symm_apply (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (I : symmetricIdealSet K d n) :
    (omegaEquiv K hd hn).symm I = omegaInv hd hn I := by
  rfl

end OmegaBijection

/-! ### 5. Composite ideal bijection $\Omega \circ \Lambda$ and Remark 5.8 correspondence -/

section CompositeIdealBijection

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- **Theorem 1 (ideal bijection)** (`arXiv:2302.02505v2`, Section 5): composite bijection
$\Omega \circ \Lambda : \mathcal{B}_d(n) \simeq \mathcal{T}_d(n)$ between descending strongly
stable Artinian monomial ideals and symmetric Artinian monomial ideals. -/
noncomputable def stronglyStableIdealEquivSymmetricIdeal (K : Type*) [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) :
    stronglyStableIdealSet K d n ≃ symmetricIdealSet K d n :=
  (lambdaEquiv K hd hn).trans (omegaEquiv K hd hn)

/-- Forward evaluation of `stronglyStableIdealEquivSymmetricIdeal`. -/
@[simp]
theorem stronglyStableIdealEquivSymmetricIdeal_apply (K : Type*) [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (I : stronglyStableIdealSet K d n) :
    stronglyStableIdealEquivSymmetricIdeal K hd hn I =
      omegaMap K hd hn (lambdaMap hd hn I) := by
  rfl

/-- Inverse evaluation of `stronglyStableIdealEquivSymmetricIdeal`. -/
@[simp]
theorem stronglyStableIdealEquivSymmetricIdeal_symm_apply (K : Type*) [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (I : symmetricIdealSet K d n) :
    (stronglyStableIdealEquivSymmetricIdeal K hd hn).symm I =
      lambdaInv hd hn (omegaInv hd hn I) := by
  rfl

/-- **Remark 5.8 (ideal-level correspondence)** (`arXiv:2302.02505v2`, Section 5): for
`I ∈ stronglyStableIdealSet K d n` and `α : Fin d →₀ ℕ`, `monomial α 1 ∉ I.1` if and only if
`monomial (prefixSum α) 1` does not belong to
`(stronglyStableIdealEquivSymmetricIdeal K hd hn I).1`. -/
theorem mem_omegaLambda_iff_of_monotone {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (I : stronglyStableIdealSet K d n) (α : Fin d →₀ ℕ) :
    monomial α (1 : K) ∉ I.1 ↔
      monomial (prefixSum α) (1 : K) ∉
        (stronglyStableIdealEquivSymmetricIdeal K hd hn I).1 := by
  refine not_congr ?_
  rw [mem_prefixSumIdeal_iff_of_isDescStronglyStable I.2.2,
    stronglyStableIdealEquivSymmetricIdeal_apply, omegaMap_def, lambdaMap_def,
    coe_minimalMonomialFinset, mem_span_monomial_image_iff]
  have hps : monomial (prefixSum α) (1 : K) ∈ prefixSumIdeal K I.1 ↔
      ∃ γ ∈ minimalMonomialExponents (prefixSumIdeal K I.1), γ ≤ prefixSum α := by
    conv_lhs => rw [(isMonomialIdeal_prefixSumIdeal K I.1).eq_span_minimalMonomialExponents]
    exact mem_span_monomial_image_iff
  rw [hps]
  simp only [mem_symmetrizeExponents_iff]
  refine ⟨fun ⟨γ, hγ, hγle⟩ ↦ ⟨γ, ⟨γ, hγ, 1, by simp⟩, hγle⟩, ?_⟩
  rintro ⟨_, ⟨γ, hγ, σ, rfl⟩, hle⟩
  exact ⟨γ, hγ, monotone_le_of_mapDomain_le
    (monotone_of_mem_minimalMonomialExponents_prefixSumIdeal hγ) (monotone_prefixSum α)
    ⟨σ, hle⟩⟩

end CompositeIdealBijection

end Papers.arxiv_2302_02505
