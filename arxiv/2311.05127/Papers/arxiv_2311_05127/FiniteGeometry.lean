module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Paige Bright, Ben Lund, and Thang Pham, "On a radial projection conjecture and pinned directions
   in finite spaces", arXiv:2311.05127 (v2), https://arxiv.org/abs/2311.05127. Original paper
   copyright (c) 2023-2025 Paige Bright, Ben Lund, and Thang Pham, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.RadialProjection.Basic

import PaperLib.Combinatorics.Additive.RadialProjection.ExceptionalSet
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Finite Geometry, Quotient Projections, and Discrete Radial Projections in $\mathbb{F}_q^d$

This module formalizes the discrete radial-projection setup, Grassmannian subspace-counting
identities, linear quotient-projection geometry, and quotient-reduction and affine-subspace bounds
on coordinate spaces `Fin d → F` from Paige Bright, Ben Lund, and Thang Pham,
*On a radial projection conjecture and pinned directions in finite spaces* (`arXiv:2311.05127v2`,
Sections 1–3), proved unconditionally under standard Lean axioms:

- **Grassmannian subspace enumeration on `Fin n → F`**: exact evaluation of the number of
  $k$-dimensional linear subspaces of `Fin n → F` as the Gaussian $q$-binomial coefficient
  $\binom{n}{k}_q$ (`ncard_finrank_eq_fin`), its real rational-product representations
  (`ncard_finrank_eq_fin_eq_prod_div`, `ncard_finrank_eq_fin_eq_prod_sub_pow_div`), and the
  interval count $\binom{n-\ell}{k-\ell}_q$ of $k$-dimensional subspaces containing a fixed
  $\ell$-dimensional subspace (`ncard_le_and_finrank_eq_fin`).
- **Quotient projection $\pi_\Gamma = \mathrm{Submodule.mkQ}\;\Gamma$ on `Fin n → F`**: for an
  $(n - k - 1)$-dimensional subspace $\Gamma \le F^n$ with $k < n$, the quotient space
  `(Fin n → F) ⧸ Γ` has dimension $k + 1$ and is $F$-linearly isomorphic to `Fin (k + 1) → F`
  (`finrank_quotient_fin_of_finrank_eq`), each singleton fiber `(Submodule.mkQ Γ) ⁻¹' {y}` is a
  nonempty affine $m$-plane with direction $\Gamma$ and finite cardinality $q^m$
  (`exists_affineSubspace_preimage_mkQ_singleton`, `ncard_preimage_mkQ_singleton_fin`), and set
  preimages decompose as fiberwise unions (`preimage_mkQ_eq_biUnion`).
- **Discrete radial projection, trivial bounds, quotient reduction, and affine-subspace
  tightness**: pushing an incident line in $\pi^y(E)$ along `Submodule.mkQ Γ` yields either a line
  in $\pi^{\pi_\Gamma(y)}(\pi_\Gamma(E))$ or the singleton $\{\pi_\Gamma(y)\}$
  (`map_mkQ_mem_radialProj_or_eq_singleton_fin`), implying quotient monotonicity
  $|\pi^{\pi_\Gamma(y)}(\pi_\Gamma(E))| \le |\pi^y(E)|$ (`ncard_radialProj_mkQ_le_fin`),
  exceptional-set image inclusions under both `≤ B` and `< B`
  (`mkQ_image_exceptional_subset_fin`, `mkQ_image_exceptional_lt_subset_fin`), invariance across
  $F$-linear isomorphisms (`ncard_radialProj_linearEquiv`, `ncard_radialProj_le_linearEquiv`,
  `ncard_radialProj_lt_linearEquiv`), the trivial lower bound $|\pi^y(E)| \ge |E| q^{-1}$ and
  emptiness of $\{y : |\pi^y(E)| \le M\}$ for $M < |E| q^{-1}$ when $|E| \ge 2$
  (`div_card_le_ncard_radialProj_fin`, `radialProj_le_eq_empty_of_lt_div_card_fin`), and the
  $k$-dimensional affine-subspace upper bound $|\pi^y(E)| \le \binom{k}{1}_q = (q^k - 1)/(q - 1)$
  together with exact full-plane evaluation and sharpness witnesses
  (`ncard_radialProj_le_qBinom_fin`, `ncard_radialProj_lt_div_mul_pow_fin`,
  `ncard_radialProj_self_affineSubspace_fin`, `pow_le_ncard_radialProj_lt_fifty_inv_fin`,
  `exists_mem_affineSubspace_ncard_radialProj_gt_pow_zmod_two`).

## Main declarations

- `Papers.arxiv_2311_05127.ncard_finrank_eq_fin`,
  `Papers.arxiv_2311_05127.ncard_finrank_eq_fin_eq_prod_div`,
  `Papers.arxiv_2311_05127.ncard_finrank_eq_fin_eq_prod_sub_pow_div`,
  `Papers.arxiv_2311_05127.ncard_le_and_finrank_eq_fin`
- `Papers.arxiv_2311_05127.finrank_quotient_fin_of_finrank_eq`,
  `Papers.arxiv_2311_05127.exists_affineSubspace_preimage_mkQ_singleton`,
  `Papers.arxiv_2311_05127.ncard_preimage_mkQ_singleton_fin`,
  `Papers.arxiv_2311_05127.preimage_mkQ_eq_biUnion`
- `Papers.arxiv_2311_05127.map_mkQ_mem_radialProj_or_eq_singleton_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_mkQ_le_fin`,
  `Papers.arxiv_2311_05127.mkQ_image_exceptional_subset_fin`,
  `Papers.arxiv_2311_05127.mkQ_image_exceptional_lt_subset_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_linearEquiv`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_linearEquiv`,
  `Papers.arxiv_2311_05127.ncard_radialProj_lt_linearEquiv`
- `Papers.arxiv_2311_05127.div_card_le_ncard_radialProj_fin`,
  `Papers.arxiv_2311_05127.radialProj_le_eq_empty_of_lt_div_card_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_le_one_le_card_fin`
- `Papers.arxiv_2311_05127.ncard_radialProj_le_qBinom_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_lt_div_mul_pow_fin`,
  `Papers.arxiv_2311_05127.ncard_radialProj_self_affineSubspace_fin`,
  `Papers.arxiv_2311_05127.pow_le_ncard_radialProj_lt_fifty_inv_fin`,
  `Papers.arxiv_2311_05127.exists_mem_affineSubspace_ncard_radialProj_gt_pow_zmod_two`

## Source correspondence

- `Arxiv_2025__1_.tex` (`arXiv:2311.05127v2`):
  - Section 1 (discrete radial projection $\pi^y(E)$ on $\mathbb{F}_q^d$, trivial upper and lower
    bounds, and affine $k$-plane upper bound $(q^k - 1)/(q - 1)$):
    `div_card_le_ncard_radialProj_fin`, `radialProj_le_eq_empty_of_lt_div_card_fin`,
    `ncard_radialProj_le_qBinom_fin`, `ncard_radialProj_lt_div_mul_pow_fin`,
    `ncard_radialProj_self_affineSubspace_fin`, `pow_le_ncard_radialProj_lt_fifty_inv_fin`,
    `exists_mem_affineSubspace_ncard_radialProj_gt_pow_zmod_two`.
  - Section 2 (Grassmannian subspace counts $\binom{d}{k}_q$ and $\binom{d-\ell}{k-\ell}_q$):
    `ncard_finrank_eq_fin`, `ncard_finrank_eq_fin_eq_prod_div`,
    `ncard_finrank_eq_fin_eq_prod_sub_pow_div`, `ncard_le_and_finrank_eq_fin`.
  - Section 2 (quotient projection $\pi_\Gamma = \mathrm{Submodule.mkQ}\;\Gamma$, quotient
    dimension $k + 1$ and identification with $\mathbb{F}_q^{k+1}$, affine-plane singleton fibers,
    and set preimage decomposition): `finrank_quotient_fin_of_finrank_eq`,
    `exists_affineSubspace_preimage_mkQ_singleton`, `ncard_preimage_mkQ_singleton_fin`,
    `preimage_mkQ_eq_biUnion`, `ncard_radialProj_linearEquiv`, `ncard_radialProj_le_linearEquiv`,
    `ncard_radialProj_lt_linearEquiv`.
  - Sections 1.2 and 3 (quotient monotonicity of radial projections and exceptional-set image
    inclusions): `map_mkQ_mem_radialProj_or_eq_singleton_fin`, `ncard_radialProj_mkQ_le_fin`,
    `mkQ_image_exceptional_subset_fin`, `mkQ_image_exceptional_lt_subset_fin`.
-/

@[expose] public section

namespace Papers.arxiv_2311_05127

open PaperLib PaperLib.AffineSubspace

section GrassmannianEnumeration

/-- Over a finite field $F$ of cardinality $q = |F|$, the number of $k$-dimensional linear
subspaces of `Fin n → F` equals the Gaussian $q$-binomial coefficient $\binom{n}{k}_q$. -/
theorem ncard_finrank_eq_fin (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    {Γ : Submodule F (Fin n → F) | Module.finrank F Γ = k}.ncard =
      qBinom (Fintype.card F) n k := by
  rw [Set.ncard_ofPred, Submodule.natCard_finrank_eq k, Nat.card_eq_fintype_card,
    Module.finrank_fin_fun]

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k \le n$, the number of $k$-dimensional
linear subspaces of `Fin n → F` satisfies the real rational-product formula
$\prod_{j=0}^{k-1} (q^{n-j} - 1) / \prod_{j=0}^{k-1} (q^{j+1} - 1)$. -/
theorem ncard_finrank_eq_fin_eq_prod_div (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (hk : k ≤ n) :
    ({Γ : Submodule F (Fin n → F) | Module.finrank F Γ = k}.ncard : ℝ) =
      (∏ j ∈ Finset.range k, ((Fintype.card F : ℝ) ^ (n - j) - 1)) /
        (∏ j ∈ Finset.range k, ((Fintype.card F : ℝ) ^ (j + 1) - 1)) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F))
  rw [ncard_finrank_eq_fin F n k, qBinom_natCast, qBinom_eq_prod_div_prod hq hk]

/-- Over a finite field $F$ of cardinality $q = |F|$, for $k \le n$, the number of $k$-dimensional
linear subspaces of `Fin n → F` equals the ratio
$\prod_{j=0}^{k-1} (q^n - q^j) / \prod_{j=0}^{k-1} (q^k - q^j)$ of ordered linearly independent
$k$-tuple counts in $F^n$ and $F^k$. -/
theorem ncard_finrank_eq_fin_eq_prod_sub_pow_div (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (hk : k ≤ n) :
    ({Γ : Submodule F (Fin n → F) | Module.finrank F Γ = k}.ncard : ℝ) =
      (∏ j ∈ Finset.range k,
          ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ j)) /
        (∏ j ∈ Finset.range k,
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) := by
  have hq1_card : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F))
  set q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := hq1_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hnum :
      ∏ j ∈ Finset.range k, (q ^ n - q ^ j) =
        (∏ j ∈ Finset.range k, q ^ j) * ∏ j ∈ Finset.range k, (q ^ (n - j) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hk
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hjn]
  have hden :
      ∏ j ∈ Finset.range k, (q ^ k - q ^ j) =
        (∏ j ∈ Finset.range k, q ^ j) * ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) := by
    have hfact :
        ∏ j ∈ Finset.range k, (q ^ k - q ^ j) =
          (∏ j ∈ Finset.range k, q ^ j) * ∏ j ∈ Finset.range k, (q ^ (k - j) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_range.mp hj).le
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hjk]
    rw [hfact]
    congr 1
    calc ∏ j ∈ Finset.range k, (q ^ (k - j) - 1)
        = ∏ j ∈ Finset.range k, (q ^ (k - (k - 1 - j)) - 1) := by
          simpa using (Finset.prod_range_reflect (fun j ↦ q ^ (k - j) - 1) k).symm
      _ = ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          congr 2
          omega
  have hpow_ne : (∏ j ∈ Finset.range k, q ^ j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ pow_pos hq0 j).ne'
  rw [ncard_finrank_eq_fin_eq_prod_div F hk, hnum, hden,
    mul_div_mul_left _ _ hpow_ne]

/-- Over a finite field $F$ of cardinality $q = |F|$, for $\ell \le k$ and a fixed
$\ell$-dimensional linear subspace $U \le (F^n)$, the number of $k$-dimensional linear subspaces
$\Gamma$ of `Fin n → F` containing $U$ is $\binom{n-\ell}{k-\ell}_q$. -/
theorem ncard_le_and_finrank_eq_fin {F : Type*} [Field F] [Fintype F] {n ℓ k : ℕ}
    (hℓk : ℓ ≤ k) {U : Submodule F (Fin n → F)} (hU : Module.finrank F U = ℓ) :
    {Γ : Submodule F (Fin n → F) | U ≤ Γ ∧ Module.finrank F Γ = k}.ncard =
      qBinom (Fintype.card F) (n - ℓ) (k - ℓ) := by
  have heq :
      {Γ : Submodule F (Fin n → F) | U ≤ Γ ∧ Module.finrank F Γ = k} =
        {Γ : Submodule F (Fin n → F) |
          U ≤ Γ ∧ Γ ≤ ⊤ ∧ Module.finrank F Γ = Module.finrank F U + (k - ℓ)} := by
    ext Γ
    simp [hU, Nat.add_sub_of_le hℓk]
  rw [heq, Set.ncard_ofPred,
    Submodule.natCard_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) (k - ℓ),
    Nat.card_eq_fintype_card, finrank_top, Module.finrank_fin_fun, hU]

end GrassmannianEnumeration

section QuotientProjectionFin

/-- Over any field $F$, if $k < n$ and $\Gamma \le (F^n)$ is a linear subspace of dimension
$n - k - 1$, then the quotient space `(Fin n → F) ⧸ Γ` has dimension $k + 1$ over $F$ and admits an
$F$-linear isomorphism onto `Fin (k + 1) → F`. -/
theorem finrank_quotient_fin_of_finrank_eq {F : Type*} [Field F] {n k : ℕ} (hk : k < n)
    {Γ : Submodule F (Fin n → F)} (hΓ : Module.finrank F Γ = n - k - 1) :
    Module.finrank F ((Fin n → F) ⧸ Γ) = k + 1 ∧
      Nonempty (((Fin n → F) ⧸ Γ) ≃ₗ[F] (Fin (k + 1) → F)) := by
  have hsum := Γ.finrank_quotient_add_finrank
  rw [hΓ, Module.finrank_fin_fun] at hsum
  have hdim : Module.finrank F ((Fin n → F) ⧸ Γ) = k + 1 := by omega
  exact ⟨hdim,
    ⟨LinearEquiv.ofFinrankEq ((Fin n → F) ⧸ Γ) (Fin (k + 1) → F)
      (hdim.trans (Module.finrank_fin_fun F).symm)⟩⟩

/-- Over any field $F$, for a linear subspace $\Gamma \le (F^n)$ of dimension $m$ and any coset
$y \in (F^n) \mathbin{\!/\!} \Gamma$, there exists a nonempty affine subspace $\Lambda$ of
`Fin n → F` with direction $\Gamma$, direction dimension $m$, and underlying point set equal to the
fiber `(Submodule.mkQ Γ) ⁻¹' {y}`. -/
theorem exists_affineSubspace_preimage_mkQ_singleton {F : Type*} [Field F] {n m : ℕ}
    {Γ : Submodule F (Fin n → F)} (hΓ : Module.finrank F Γ = m)
    (y : (Fin n → F) ⧸ Γ) :
    ∃ Λ : AffineSubspace F (Fin n → F),
      (Λ : Set (Fin n → F)).Nonempty ∧
        Λ.direction = Γ ∧
        Module.finrank F Λ.direction = m ∧
        (Λ : Set (Fin n → F)) = Submodule.mkQ Γ ⁻¹' {y} := by
  obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective Γ y
  refine ⟨AffineSubspace.mk' x₀ Γ, ⟨x₀, AffineSubspace.self_mem_mk' x₀ Γ⟩,
    AffineSubspace.direction_mk' x₀ Γ, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk' x₀ Γ, hΓ]
  · ext x
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_preimage,
      Set.mem_singleton_iff, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-- Over a finite field $F$ of cardinality $q = |F|$, for any $m$-dimensional linear subspace
$\Gamma \le (F^n)$ and any coset $y \in (F^n) \mathbin{\!/\!} \Gamma$, the fiber
`(Submodule.mkQ Γ) ⁻¹' {y}` has cardinality $q^m$. -/
theorem ncard_preimage_mkQ_singleton_fin {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {Γ : Submodule F (Fin n → F)} (hΓ : Module.finrank F Γ = m)
    (y : (Fin n → F) ⧸ Γ) :
    (Submodule.mkQ Γ ⁻¹' {y}).ncard = Fintype.card F ^ m := by
  obtain ⟨Λ, hne, -, hdim, hcoe⟩ := exists_affineSubspace_preimage_mkQ_singleton hΓ y
  rw [← hcoe]
  change Nat.card Λ = Fintype.card F ^ m
  rw [AffineSubspace.card_eq_pow_finrank_direction hne, hdim]

/-- Over any field $F$, the preimage of a set $S \subseteq (F^n) \mathbin{\!/\!} \Gamma$ under the
quotient projection `Submodule.mkQ Γ` decomposes as the union of the singleton fibers
`(Submodule.mkQ Γ) ⁻¹' {y}` over $y \in S$. -/
theorem preimage_mkQ_eq_biUnion {F : Type*} [Field F] {n : ℕ}
    (Γ : Submodule F (Fin n → F)) (S : Set ((Fin n → F) ⧸ Γ)) :
    Submodule.mkQ Γ ⁻¹' S = ⋃ y ∈ S, Submodule.mkQ Γ ⁻¹' {y} := by
  ext x
  simp

end QuotientProjectionFin

section QuotientRadialProjection

/-- Over any field $F$, for a linear subspace $\Gamma \le (F^n)$, center $y \in F^n$, subset
$E \subseteq F^n$, and incident line $\ell \in \pi^y(E)$, the image of $\ell$ under
`Submodule.mkQ Γ` is either an affine line in $\pi^{\pi_\Gamma(y)}(\pi_\Gamma(E))$ or the singleton
$\{\pi_\Gamma(y)\}$. -/
theorem map_mkQ_mem_radialProj_or_eq_singleton_fin {F : Type*} [Field F] {n : ℕ}
    (Γ : Submodule F (Fin n → F)) {y : Fin n → F} {E : Set (Fin n → F)}
    {ℓ : AffineSubspace F (Fin n → F)} (hℓ : ℓ ∈ radialProj F y E) :
    ℓ.map (Submodule.mkQ Γ).toAffineMap ∈
        radialProj F (Submodule.mkQ Γ y) (Submodule.mkQ Γ '' E) ∨
      (ℓ.map (Submodule.mkQ Γ).toAffineMap : Set ((Fin n → F) ⧸ Γ)) =
        {Submodule.mkQ Γ y} := by
  rcases mem_radialProj_iff.mp hℓ with ⟨x, hxE, -, rfl⟩
  by_cases hxy : Submodule.mkQ Γ x = Submodule.mkQ Γ y
  · right
    rw [AffineSubspace.map_span]
    have himg :
        ((Submodule.mkQ Γ).toAffineMap : (Fin n → F) → (Fin n → F) ⧸ Γ) ''
            ({y, x} : Set (Fin n → F)) =
          {Submodule.mkQ Γ y} := by
      ext w
      simp [LinearMap.coe_toAffineMap, hxy]
    rw [himg]
    ext z
    simp
  · left
    rw [AffineSubspace.map_span]
    refine mem_radialProj_iff.mpr ⟨Submodule.mkQ Γ x, ⟨x, hxE, rfl⟩, hxy, ?_⟩
    simp

/-- Over a finite field $F$, projecting `Fin n → F` modulo any linear subspace $\Gamma$ via
`Submodule.mkQ Γ` does not increase the cardinality of the discrete radial projection from $y$:
$|\pi^{\pi_\Gamma(y)}(\pi_\Gamma(E))| \le |\pi^y(E)|$. -/
theorem ncard_radialProj_mkQ_le_fin {F : Type*} [Field F] [Finite F] {n : ℕ}
    (Γ : Submodule F (Fin n → F)) (y : Fin n → F) (E : Set (Fin n → F)) :
    (radialProj F (Submodule.mkQ Γ y) (Submodule.mkQ Γ '' E)).ncard ≤
      (radialProj F y E).ncard :=
  ncard_radialProj_mkQ_image_le Γ y E

/-- Over a finite field $F$, for any linear subspace $\Gamma \le (F^n)$, subset $E \subseteq F^n$,
and real threshold $B$, the quotient image of the `≤ B` radial-projection exceptional set in
`Fin n → F` is contained in the `≤ B` exceptional set for `Submodule.mkQ Γ '' E` in
`(Fin n → F) ⧸ Γ`. -/
theorem mkQ_image_exceptional_subset_fin {F : Type*} [Field F] [Finite F] {n : ℕ}
    (Γ : Submodule F (Fin n → F)) (E : Set (Fin n → F)) (B : ℝ) :
    Submodule.mkQ Γ ''
        {y : Fin n → F | ((radialProj F y E).ncard : ℝ) ≤ B} ⊆
      {w : (Fin n → F) ⧸ Γ |
        ((radialProj F w (Submodule.mkQ Γ '' E)).ncard : ℝ) ≤ B} := by
  rintro w ⟨y, hy, rfl⟩
  rw [Set.mem_ofPred_eq] at hy ⊢
  exact (Nat.cast_le.mpr (ncard_radialProj_mkQ_le_fin Γ y E)).trans hy

/-- Over a finite field $F$, for any linear subspace $\Gamma \le (F^n)$, subset $E \subseteq F^n$,
and real threshold $B$, the quotient image of the strict `< B` radial-projection exceptional set in
`Fin n → F` is contained in the strict `< B` exceptional set for `Submodule.mkQ Γ '' E` in
`(Fin n → F) ⧸ Γ`. -/
theorem mkQ_image_exceptional_lt_subset_fin {F : Type*} [Field F] [Finite F] {n : ℕ}
    (Γ : Submodule F (Fin n → F)) (E : Set (Fin n → F)) (B : ℝ) :
    Submodule.mkQ Γ ''
        {y : Fin n → F | ((radialProj F y E).ncard : ℝ) < B} ⊆
      {w : (Fin n → F) ⧸ Γ |
        ((radialProj F w (Submodule.mkQ Γ '' E)).ncard : ℝ) < B} := by
  rintro w ⟨y, hy, rfl⟩
  rw [Set.mem_ofPred_eq] at hy ⊢
  exact (Nat.cast_le.mpr (ncard_radialProj_mkQ_le_fin Γ y E)).trans_lt hy

end QuotientRadialProjection

section LinearEquivTransfer

variable {F V W : Type*} [Ring F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Any $F$-linear isomorphism $e : V \simeq_F W$ preserves the cardinality of discrete radial
projections: $|\pi^{e(y)}(e(E))| = |\pi^y(E)|$. -/
theorem ncard_radialProj_linearEquiv (e : V ≃ₗ[F] W) (y : V) (E : Set V) :
    (radialProj F (e y) (e '' E)).ncard = (radialProj F y E).ncard := by
  have himg :
      radialProj F (e y) (e '' E) =
        AffineSubspace.map (e : V →ₗ[F] W).toAffineMap '' radialProj F y E := by
    ext ℓ'
    simp only [mem_radialProj_iff, Set.mem_image]
    constructor
    · rintro ⟨z, ⟨x, hxE, rfl⟩, hne, rfl⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg e h)
      refine ⟨affineSpan F ({y, x} : Set V), ⟨x, hxE, hxy, rfl⟩, ?_⟩
      rw [AffineSubspace.map_span]
      simp
    · rintro ⟨ℓ, ⟨x, hxE, hxy, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hxE, rfl⟩, e.injective.ne hxy, ?_⟩
      rw [AffineSubspace.map_span]
      simp
  have hinj : Function.Injective (AffineSubspace.map (e : V →ₗ[F] W).toAffineMap) := by
    refine Function.LeftInverse.injective
      (g := AffineSubspace.map (e.symm : W →ₗ[F] V).toAffineMap) fun ℓ ↦ ?_
    ext x
    simp [LinearMap.coe_toAffineMap]
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- Any $F$-linear isomorphism $e : V \simeq_F W$ preserves the cardinality of the `≤ B`
radial-projection exceptional set for every real threshold $B$. -/
theorem ncard_radialProj_le_linearEquiv (e : V ≃ₗ[F] W) (E : Set V) (B : ℝ) :
    {z : W | ((radialProj F z (e '' E)).ncard : ℝ) ≤ B}.ncard =
      {y : V | ((radialProj F y E).ncard : ℝ) ≤ B}.ncard := by
  have heq :
      {z : W | ((radialProj F z (e '' E)).ncard : ℝ) ≤ B} =
        e '' {y : V | ((radialProj F y E).ncard : ℝ) ≤ B} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have hrad := ncard_radialProj_linearEquiv e (e.symm z) E
      rw [e.apply_symm_apply] at hrad
      rwa [← hrad]
    · rintro ⟨y, hy, rfl⟩
      rwa [ncard_radialProj_linearEquiv e y E]
  rw [heq, Set.ncard_image_of_injective _ e.injective]

/-- Any $F$-linear isomorphism $e : V \simeq_F W$ preserves the cardinality of the strict `< B`
radial-projection exceptional set for every real threshold $B$. -/
theorem ncard_radialProj_lt_linearEquiv (e : V ≃ₗ[F] W) (E : Set V) (B : ℝ) :
    {z : W | ((radialProj F z (e '' E)).ncard : ℝ) < B}.ncard =
      {y : V | ((radialProj F y E).ncard : ℝ) < B}.ncard := by
  have heq :
      {z : W | ((radialProj F z (e '' E)).ncard : ℝ) < B} =
        e '' {y : V | ((radialProj F y E).ncard : ℝ) < B} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have hrad := ncard_radialProj_linearEquiv e (e.symm z) E
      rw [e.apply_symm_apply] at hrad
      rwa [← hrad]
    · rintro ⟨y, hy, rfl⟩
      rwa [ncard_radialProj_linearEquiv e y E]
  rw [heq, Set.ncard_image_of_injective _ e.injective]

end LinearEquivTransfer

section TrivialBoundsFin

/-- Over a finite field $F$ of cardinality $q = |F|$, for any subset $E \subseteq F^d$ with
$|E| \ge 2$ and any center $y \in F^d$, since every affine line contains $q$ points,
$|\pi^y(E)| \ge |E| q^{-1}$. -/
theorem div_card_le_ncard_radialProj_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (y : Fin d → F) {E : Set (Fin d → F)} (hE2 : 2 ≤ E.ncard) :
    (E.ncard : ℝ) * (Fintype.card F : ℝ)⁻¹ ≤ ((radialProj F y E).ncard : ℝ) := by
  have hdeg := ncard_diff_singleton_le_mul_ncard_radialProj F y E
  have h1 : 1 ≤ (radialProj F y E).ncard := one_le_ncard_radialProj_of_two_le_ncard F y hE2
  have hdiff_add : E.ncard ≤ (E \ {y}).ncard + 1 := by
    by_cases hyE : y ∈ E
    · exact (Set.ncard_sdiff_singleton_add_one hyE (Set.toFinite E)).ge
    · rw [Set.sdiff_singleton_eq_self hyE]
      omega
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul_nat : E.ncard ≤ Fintype.card F * (radialProj F y E).ncard := by
    have hsplit : Fintype.card F * (radialProj F y E).ncard =
        (Fintype.card F - 1) * (radialProj F y E).ncard + (radialProj F y E).ncard := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
    omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_real : (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) * ((radialProj F y E).ncard : ℝ) := by
    exact_mod_cast hmul_nat
  rw [← div_eq_mul_inv, div_le_iff₀ hq_pos, mul_comm]
  exact hmul_real

/-- Over a finite field $F$ of cardinality $q = |F|$, for any subset $E \subseteq F^d$ with
$|E| \ge 2$ and any real threshold $M < |E| q^{-1}$, the exceptional set
$\{y \in F^d \mid |\pi^y(E)| \le M\}$ is empty. -/
theorem radialProj_le_eq_empty_of_lt_div_card_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {E : Set (Fin d → F)} (hE2 : 2 ≤ E.ncard) {M : ℝ}
    (hM : M < (E.ncard : ℝ) * (Fintype.card F : ℝ)⁻¹) :
    {y : Fin d → F | ((radialProj F y E).ncard : ℝ) ≤ M} = ∅ := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  exact hM.trans_le (div_card_le_ncard_radialProj_fin y hE2)

/-- Over a finite field $F$ of cardinality $q = |F|$, for any subset $E \subseteq F^d$ with
$|E| \ge 2$, at most $q$ centers $y \in F^d$ satisfy $|\pi^y(E)| \le 1$ (since any such center
must lie on the unique affine line determined by any two distinct points of $E$). -/
theorem ncard_radialProj_le_one_le_card_fin {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {E : Set (Fin d → F)} (hE2 : 2 ≤ E.ncard) :
    {y : Fin d → F | (radialProj F y E).ncard ≤ 1}.ncard ≤ Fintype.card F := by
  have hnt : E.Nontrivial := (Set.one_lt_ncard (Set.toFinite E)).mp (by omega)
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  let ℓ₀ : AffineSubspace F (Fin d → F) := affineSpan F ({x₁, x₂} : Set (Fin d → F))
  have hsub : {y : Fin d → F | (radialProj F y E).ncard ≤ 1} ⊆ (ℓ₀ : Set (Fin d → F)) := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy
    have h1 : 1 ≤ (radialProj F y E).ncard := one_le_ncard_radialProj_of_two_le_ncard F y hE2
    have hcard1 : (radialProj F y E).ncard = 1 := le_antisymm hy h1
    obtain ⟨ℓ, hℓ_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hℓ_mem : ℓ ∈ radialProj F y E := by
      rw [hℓ_eq]
      exact Set.mem_singleton ℓ
    have hℓ_line : IsAffineLine F ℓ := isAffineLine_of_mem_radialProj hℓ_mem
    have hyℓ : y ∈ ℓ := mem_of_mem_radialProj hℓ_mem
    have hmem_all : ∀ x ∈ E, x ∈ ℓ := by
      intro x hx
      by_cases hxy : x = y
      · exact hxy ▸ hyℓ
      · have hspan_mem : affineSpan F ({y, x} : Set (Fin d → F)) ∈ radialProj F y E :=
          mem_radialProj_iff.mpr ⟨x, hx, hxy, rfl⟩
        rw [hℓ_eq, Set.mem_singleton_iff] at hspan_mem
        rw [← hspan_mem]
        exact right_mem_affineSpan_pair F y x
    have hℓ_eq_ℓ₀ : ℓ = ℓ₀ :=
      eq_affineSpan_pair_of_isAffineLine hℓ_line (hmem_all x₁ hx₁) (hmem_all x₂ hx₂) hne
    exact hℓ_eq_ℓ₀ ▸ hyℓ
  exact (Set.ncard_le_ncard hsub).trans_eq
    (ncard_of_isAffineLine (isAffineLine_affineSpan_pair F hne))

end TrivialBoundsFin

section AffineSubspaceTightnessFin

/-- Over a finite field $F$ of cardinality $q = |F|$, if $\Lambda$ is an affine subspace of
`Fin d → F` whose direction has dimension $k$, $E \subseteq \Lambda$, and $y \in \Lambda$, then
$|\pi^y(E)| \le \binom{k}{1}_q$. -/
theorem ncard_radialProj_le_qBinom_fin {F : Type*} [Field F] [Fintype F] {d k : ℕ}
    {Λ : AffineSubspace F (Fin d → F)} {y : Fin d → F} {E : Set (Fin d → F)}
    (hE : E ⊆ (Λ : Set (Fin d → F))) (hy : y ∈ Λ)
    (hk : Module.finrank F Λ.direction = k) :
    (radialProj F y E).ncard ≤ qBinom (Fintype.card F) k 1 :=
  ncard_radialProj_le_qBinom_of_subset_affineSubspace hE hy hk

/-- Over a finite field $F$ of cardinality $q = |F|$, if $\Lambda$ is an affine subspace of
`Fin d → F` whose direction has dimension $k \ge 1$, $E \subseteq \Lambda$, and $y \in \Lambda$,
then $|\pi^y(E)| < \frac{q}{q - 1} q^{k - 1}$. -/
theorem ncard_radialProj_lt_div_mul_pow_fin {F : Type*} [Field F] [Fintype F] {d k : ℕ}
    {Λ : AffineSubspace F (Fin d → F)} {y : Fin d → F} {E : Set (Fin d → F)}
    (hk1 : 1 ≤ k) (hE : E ⊆ (Λ : Set (Fin d → F))) (hy : y ∈ Λ)
    (hk : Module.finrank F Λ.direction = k) :
    ((radialProj F y E).ncard : ℝ) <
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (k - 1) := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hq1 : 1 ≤ q := by omega
  have hpow1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq1
  have hle : ((radialProj F y E).ncard : ℝ) ≤ ((qBinom q k 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (ncard_radialProj_le_qBinom_fin hE hy hk)
  have htel : ((qBinom q k 1 : ℕ) : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ k - 1 := by
    have hcast : ((qBinom q k 1 * (q - 1) : ℕ) : ℝ) = ((q ^ k - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast (qBinom_one_right_mul_sub_one q k)
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_pow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hmul :
      ((qBinom q k 1 : ℕ) : ℝ) * ((q : ℝ) - 1) <
        (((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (k - 1)) * ((q : ℝ) - 1) := by
    have hrhs :
        (((q : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ (k - 1)) * ((q : ℝ) - 1) = (q : ℝ) ^ k := by
      rw [hq_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hq_sub_pos.ne']
    rw [htel, hrhs]
    linarith
  exact hle.trans_lt (lt_of_mul_lt_mul_right hmul hq_sub_pos.le)

/-- Over a finite field $F$ of cardinality $q = |F|$, for any affine subspace $\Lambda$ of
`Fin d → F` of direction dimension $k$ and any center $y \in \Lambda$, the radial projection of the
full affine subspace $\Lambda$ from $y$ has exact cardinality $\binom{k}{1}_q$. -/
theorem ncard_radialProj_self_affineSubspace_fin {F : Type*} [Field F] [Fintype F] {d k : ℕ}
    {Λ : AffineSubspace F (Fin d → F)} {y : Fin d → F} (hy : y ∈ Λ)
    (hk : Module.finrank F Λ.direction = k) :
    (radialProj F y (Λ : Set (Fin d → F))).ncard = qBinom (Fintype.card F) k 1 := by
  refine le_antisymm (ncard_radialProj_le_qBinom_fin Set.Subset.rfl hy hk) ?_
  have hbij :
      {W : Submodule F (Fin d → F) | W ≤ Λ.direction ∧ Module.finrank F W = 1} ⊆
        AffineSubspace.direction '' radialProj F y (Λ : Set (Fin d → F)) := by
    rintro W ⟨hWΛ, hW1⟩
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hW1
      exact zero_ne_one hW1
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hxΛ : v + y ∈ Λ := by
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction (hWΛ hvW) hy
    have hxy : v + y ≠ y := by
      simpa using hv0
    refine ⟨affineSpan F ({y, v + y} : Set (Fin d → F)),
      mem_radialProj_iff.mpr ⟨v + y, hxΛ, hxy, rfl⟩, ?_⟩
    have hspan_le : (affineSpan F ({y, v + y} : Set (Fin d → F))).direction ≤ W := by
      rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub, Submodule.span_singleton_le_iff_mem]
      have hneg : y - (v + y) = -v := by abel
      rw [hneg]
      exact W.neg_mem hvW
    exact Submodule.eq_of_le_of_finrank_eq hspan_le
      ((isAffineLine_affineSpan_pair F hxy.symm).2.trans hW1.symm)
  have hcount :
      {W : Submodule F (Fin d → F) | W ≤ Λ.direction ∧ Module.finrank F W = 1}.ncard =
        qBinom (Fintype.card F) k 1 := by
    rw [Set.ncard_ofPred, Submodule.natCard_le_and_finrank_eq Λ.direction 1,
      Nat.card_eq_fintype_card, hk]
  calc qBinom (Fintype.card F) k 1
      = {W : Submodule F (Fin d → F) | W ≤ Λ.direction ∧ Module.finrank F W = 1}.ncard :=
        hcount.symm
    _ ≤ (AffineSubspace.direction '' radialProj F y (Λ : Set (Fin d → F))).ncard :=
        Set.ncard_le_ncard hbij
    _ ≤ (radialProj F y (Λ : Set (Fin d → F))).ncard := Set.ncard_image_le

/-- Over a finite field $F$ of cardinality $q = |F| \ge 51$, any nonempty $k$-dimensional affine
subspace $\Lambda$ of `Fin d → F` ($k \ge 1$) has cardinality $q^k$ and satisfies
$|\pi^y(\Lambda)| < 50^{-1} |\Lambda|$ at every point $y \in \Lambda$, yielding at least $q^k$
centers in the $50^{-1}$-exceptional set. -/
theorem pow_le_ncard_radialProj_lt_fifty_inv_fin {F : Type*} [Field F] [Fintype F]
    (hq : 51 ≤ Fintype.card F) {d k : ℕ} (hk : 1 ≤ k)
    {Λ : AffineSubspace F (Fin d → F)} (hΛ : (Λ : Set (Fin d → F)).Nonempty)
    (hdim : Module.finrank F Λ.direction = k) :
    (Λ : Set (Fin d → F)).ncard = Fintype.card F ^ k ∧
      Fintype.card F ^ k ≤
        {y : Fin d → F |
          ((radialProj F y (Λ : Set (Fin d → F))).ncard : ℝ) <
            50⁻¹ * ((Λ : Set (Fin d → F)).ncard : ℝ)}.ncard :=
  pow_le_ncard_radialProj_lt_fifty_inv_of_affineSubspace hq hk hΛ hdim

/-- Concrete witness on `Fin 3 → ZMod 2` ($q = 2$, $d = 3$, $k = 2$): for the $2$-dimensional
coordinate affine subspace $\Lambda = \{v \in \mathbb{F}_2^3 \mid v_2 = 0\}$ and any subset
$E \subseteq \Lambda$ satisfying $2^{2-1} < |E| \le 2^2$, there exists a point $y \in \Lambda$ with
$|\pi^y(E)| = 3 = \binom{2}{1}_2 > 2^{2-1}$, demonstrating that $\binom{k}{1}_q = (q^k - 1)/(q - 1)$
is the sharp universal upper bound for subsets of a $k$-dimensional affine subspace. -/
theorem exists_mem_affineSubspace_ncard_radialProj_gt_pow_zmod_two :
    ∃ Λ : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2),
      (Λ : Set (Fin 3 → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) Λ.direction = 2 ∧
        ∀ E : Set (Fin 3 → ZMod 2),
          E ⊆ (Λ : Set (Fin 3 → ZMod 2)) →
          2 ^ (2 - 1) < E.ncard →
          E.ncard ≤ 2 ^ 2 →
          ∃ y ∈ Λ,
            (radialProj (ZMod 2) y E).ncard = 3 ∧
              2 ^ (2 - 1) < (radialProj (ZMod 2) y E).ncard := by
  let K : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
  let Λ : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2) := K.toAffineSubspace
  have hK_dim : Module.finrank (ZMod 2) K = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    rw [LinearMap.range_eq_top.mpr (Function.surjective_eval (2 : Fin 3)), finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 2) K = 3 at hrn
    omega
  have hΛ_ne : (Λ : Set (Fin 3 → ZMod 2)).Nonempty := ⟨0, K.zero_mem⟩
  have hΛ_dir : Module.finrank (ZMod 2) Λ.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    exact hK_dim
  have hΛ_card : (Λ : Set (Fin 3 → ZMod 2)).ncard = 4 := by
    change Nat.card Λ = 4
    rw [AffineSubspace.card_eq_pow_finrank_direction hΛ_ne, hΛ_dir, ZMod.card]
    norm_num
  have hqB : qBinom (Fintype.card (ZMod 2)) 2 1 = 3 := by
    rw [ZMod.card, qBinom_one_right]
    decide
  refine ⟨Λ, hΛ_ne, hΛ_dir, fun E hE hgt hle ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hle with hE4 | hElt4
  · have hy0 : (0 : Fin 3 → ZMod 2) ∈ Λ := K.zero_mem
    have hub := ncard_radialProj_le_qBinom_fin hE hy0 hΛ_dir
    rw [hqB] at hub
    have hdeg := ncard_diff_singleton_le_mul_ncard_radialProj (ZMod 2) (0 : Fin 3 → ZMod 2) E
    rw [ZMod.card] at hdeg
    have hdiff : 3 ≤ (E \ {0}).ncard := by
      by_cases h0 : (0 : Fin 3 → ZMod 2) ∈ E
      · have h1 := Set.ncard_sdiff_singleton_add_one h0
        omega
      · rw [Set.sdiff_singleton_eq_self h0]
        omega
    exact ⟨0, hy0, by omega, by omega⟩
  · have hE3 : E.ncard = 3 := by omega
    obtain ⟨y, hyΛ, hyE⟩ :=
      Set.sdiff_nonempty_of_ncard_lt_ncard (s := E) (t := (Λ : Set (Fin 3 → ZMod 2)))
        (by omega)
    have hub := ncard_radialProj_le_qBinom_fin hE hyΛ hΛ_dir
    rw [hqB] at hub
    have hdeg := ncard_diff_singleton_le_mul_ncard_radialProj (ZMod 2) y E
    rw [ZMod.card, Set.sdiff_singleton_eq_self hyE, hE3] at hdeg
    exact ⟨y, hyΛ, by omega, by omega⟩

end AffineSubspaceTightnessFin

end Papers.arxiv_2311_05127
