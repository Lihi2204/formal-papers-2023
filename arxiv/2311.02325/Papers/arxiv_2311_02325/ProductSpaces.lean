module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugata Adhya, A. Deb Ray, "Lebesgue
   Property and $G$-completeness in Generalized Quasi-uniform Spaces", arXiv:2311.02325,
   https://arxiv.org/abs/2311.02325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02325.LebesgueAndGCompleteness

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lebesgue Property and (Weak) $G$-Completeness in Product Generalized Quasi-Uniform Spaces

This module formalizes Section 4 of Sugata Adhya and A. Deb Ray, *Lebesgue Property and
$G$-completeness in Generalized Quasi-uniform Spaces* (`arXiv:2311.02325v1`) in Lean with standard
axioms.

It characterizes Cauchy nets, pseudo-Cauchy nets, and $G$-Cauchy sequences in a product
generalized quasi-uniform space coordinatewise, proves that completeness, strong Lebesgue
property, $G$-completeness, and weak $G$-completeness are preserved under arbitrary products and
inherited by nonempty factor spaces, proves that Lebesgue and sequentially Lebesgue properties are
inherited by nonempty factor spaces, constructs the countable-product counterexample showing that
neither Lebesgue nor sequentially Lebesgue is preserved by countable products, and deduces that a
weak $G$-complete generalized quasi-uniform space need not be sequentially Lebesgue or Lebesgue.

## Main declarations

- `isCauchyNet_prodGenQuasiUniformity_iff`: coordinatewise characterization of Cauchy nets in a
  product generalized quasi-uniform space.
- `isComplete_prodGenQuasiUniformity_iff`: completeness of a product generalized quasi-uniform
  space is equivalent to completeness of each factor space.
- `isPseudoCauchyNet_prodGenQuasiUniformity_iff`, `isGCauchySeq_prodGenQuasiUniformity_iff`:
  coordinatewise characterizations of pseudo-Cauchy nets and $G$-Cauchy sequences in products.
- `isStronglyLebesgue_prodGenQuasiUniformity_iff`: strong Lebesgue property of a product
  generalized quasi-uniform space is equivalent to strong Lebesgue property of each factor.
- `IsLebesgue.of_prodGenQuasiUniformity`, `IsSequentiallyLebesgue.of_prodGenQuasiUniformity`:
  heredity of Lebesgue and sequential Lebesgue properties from products to factor spaces.
- `example48Space`, `example48Uniformity`, `example48_factor_isLebesgue`,
  `example48_prod_not_isSequentiallyLebesgue`, `example48_prod_not_isLebesgue`: counterexample
  showing countable products of Lebesgue spaces need not be (sequentially) Lebesgue.
- `isGComplete_prodGenQuasiUniformity_iff`, `isWeakGComplete_prodGenQuasiUniformity_iff`:
  $G$-completeness and weak $G$-completeness of products versus factor spaces.
- `exists_isWeakGComplete_and_not_isSequentiallyLebesgue`: separation showing a weak
  $G$-complete generalized quasi-uniform space need not be sequentially Lebesgue or Lebesgue.

## Source correspondence

* `main.tex`, Section 4 (lines 271–382):
  - Lemma 4.1 (`\label{130223}`, lines 275–277): `isCauchyNet_prodGenQuasiUniformity_iff`.
  - Theorem 4.2 (`\label{chap5_complete_thm}`, lines 279–281):
    `IsComplete.of_prodGenQuasiUniformity`, `isComplete_prodGenQuasiUniformity`,
    `isComplete_prodGenQuasiUniformity_iff`.
  - Lemma 4.3 (`\label{chap5_psedo-Cauchy_lemma}`, lines 285–299):
    `isPseudoCauchyNet_prodGenQuasiUniformity_iff`.
  - Lemma 4.4 (lines 303–305): `isGCauchySeq_prodGenQuasiUniformity_iff`.
  - Theorem 4.5 (lines 309–326): `IsStronglyLebesgue.of_prodGenQuasiUniformity`,
    `isStronglyLebesgue_prodGenQuasiUniformity`, `isStronglyLebesgue_prodGenQuasiUniformity_iff`.
  - Theorem 4.6 (`\label{leb_prod}`, lines 328–336): `IsLebesgue.of_prodGenQuasiUniformity`.
  - Theorem 4.7 (`\label{seq_leb_prod}`, lines 340–342):
    `IsSequentiallyLebesgue.of_prodGenQuasiUniformity`.
  - Example 4.8 (`\label{leb_prod_exm}`, lines 346–367): `example48Space`, `example48Uniformity`,
    `example48_factor_isGenQuasiUniformity`, `example48_factor_isLebesgue`,
    `example48_factor_isSequentiallyLebesgue`, `example48Seq`, `example48Seq_injective`,
    `example48Seq_isPseudoCauchyNet`, `example48Seq_no_isNetClusterPt`,
    `example48_prod_not_isSequentiallyLebesgue`, `example48_prod_not_isLebesgue`.
  - Theorem 4.9 (lines 371–373): `IsGComplete.of_prodGenQuasiUniformity`,
    `isGComplete_prodGenQuasiUniformity`, `isGComplete_prodGenQuasiUniformity_iff`.
  - Theorem 4.10 (`\label{weak_g}`, lines 375–377): `IsWeakGComplete.of_prodGenQuasiUniformity`,
    `isWeakGComplete_prodGenQuasiUniformity`, `isWeakGComplete_prodGenQuasiUniformity_iff`.
  - Remark 4.11 (lines 379–381): `example48_factor_isWeakGComplete`,
    `example48_prod_isWeakGComplete`, `exists_isWeakGComplete_and_not_isSequentiallyLebesgue`.

## Formalization Notes

- None. (Nonemptiness of each factor space $X_i$ in the factor-inheritance directions of Theorems
  4.2, 4.5, 4.6, 4.7, 4.9, and 4.10 is a standing assumption of the paper's definition of a
  $g$-quasi uniform space $(X_i, \mathcal{U}_i)$ with $X_i \neq \emptyset$, formalized explicitly
  via `[∀ i, Nonempty (X i)]`.)
-/

@[expose] public section

namespace Papers.arxiv_2311_02325

/-! ### Helper lemmas for projection convergence/clustering and coordinate lifting -/

section ProductHelpers

variable {I : Type*} {X : I → Type*}

private lemma isNetConvergent_eval_of_prod {𝒰 : ∀ i, Set (Set (X i × X i))}
    {D : Type*} [Preorder D] {R : D → ∀ i, X i} {x : ∀ i, X i}
    (hconv : IsNetConvergent (prodGenQuasiUniformity 𝒰) R x) (i : I) :
    IsNetConvergent (𝒰 i) (fun n ↦ R n i) (x i) := by
  have hcont : IsGenContinuous (inducedSupratopology (prodGenQuasiUniformity 𝒰))
      (inducedSupratopology (𝒰 i)) (Function.eval i) :=
    (isGenQuasiUniformContinuous_eval_prodGenQuasiUniformity 𝒰
      i).isGenContinuous_inducedSupratopology
  intro U hU
  exact hconv (Function.eval i ⁻¹' U) (hcont.preimage_isGenNhds hU)

private lemma isNetClusterPt_eval_of_prod {𝒰 : ∀ i, Set (Set (X i × X i))}
    {D : Type*} [Preorder D] {R : D → ∀ i, X i} {x : ∀ i, X i}
    (hcl : IsNetClusterPt (prodGenQuasiUniformity 𝒰) R x) (i : I) :
    IsNetClusterPt (𝒰 i) (fun n ↦ R n i) (x i) := by
  have hcont : IsGenContinuous (inducedSupratopology (prodGenQuasiUniformity 𝒰))
      (inducedSupratopology (𝒰 i)) (Function.eval i) :=
    (isGenQuasiUniformContinuous_eval_prodGenQuasiUniformity 𝒰
      i).isGenContinuous_inducedSupratopology
  intro U hU n
  exact hcl (Function.eval i ⁻¹' U) (hcont.preimage_isGenNhds hU) n

private lemma isNetConvergent_prod_of_eval {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) {D : Type*} [Preorder D]
    {R : D → ∀ i, X i} {x : ∀ i, X i}
    (hconv : ∀ i : I, IsNetConvergent (𝒰 i) (fun n ↦ R n i) (x i)) :
    IsNetConvergent (prodGenQuasiUniformity 𝒰) R x := by
  intro N hN
  rcases hN with ⟨G, hG, hxG, hGN⟩
  rw [inducedSupratopology_prodGenQuasiUniformity_eq_genProdTopology h𝒰,
    mem_genProdTopology_iff_forall_exists_subbase] at hG
  rcases hG x hxG with ⟨B, ⟨i, V, hV, rfl⟩, hxiV, hBG⟩
  rcases hconv i V (isGenNhds_of_mem hV hxiV) with ⟨m, hm⟩
  exact ⟨m, fun n hmn ↦ hGN (hBG (hm n hmn))⟩

private lemma isNetClusterPt_prod_of_eval {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) {D : Type*} [Preorder D]
    {R : D → ∀ i, X i} {x : ∀ i, X i}
    (hcl : ∀ i : I, IsNetClusterPt (𝒰 i) (fun n ↦ R n i) (x i)) :
    IsNetClusterPt (prodGenQuasiUniformity 𝒰) R x := by
  intro N hN q
  rcases hN with ⟨G, hG, hxG, hGN⟩
  rw [inducedSupratopology_prodGenQuasiUniformity_eq_genProdTopology h𝒰,
    mem_genProdTopology_iff_forall_exists_subbase] at hG
  rcases hG x hxG with ⟨B, ⟨i, V, hV, rfl⟩, hxiV, hBG⟩
  rcases hcl i V (isGenNhds_of_mem hV hxiV) q with ⟨k, hqk, hRkV⟩
  exact ⟨k, hqk, hGN (hBG hRkV)⟩

private noncomputable def liftNet [∀ j, Nonempty (X j)] {D : Type*} (i : I) (S : D → X i) :
    D → ∀ j, X j := by
  classical
  exact fun n ↦ Function.update (fun j ↦ Classical.arbitrary (X j)) i (S n)

private lemma liftNet_eval_self [∀ j, Nonempty (X j)] {D : Type*} (i : I) (S : D → X i) (n : D) :
    liftNet i S n i = S n := by
  classical
  change Function.update (fun j ↦ Classical.arbitrary (X j)) i (S n) i = S n
  simp

private lemma liftNet_eval_of_ne [∀ j, Nonempty (X j)] {D : Type*} {i j : I} (hij : j ≠ i)
    (S : D → X i) (n : D) :
    liftNet i S n j = Classical.arbitrary (X j) := by
  classical
  change Function.update (fun k ↦ Classical.arbitrary (X k)) i (S n) j = Classical.arbitrary (X j)
  simp [hij]

private lemma liftNet_injective [∀ j, Nonempty (X j)] {D : Type*} (i : I) {S : D → X i}
    (hinj : Function.Injective S) : Function.Injective (liftNet i S) := by
  intro m n hmn
  exact hinj (by simpa [liftNet_eval_self] using congrFun hmn i)

end ProductHelpers

/-! ### Lemma 4.1 and Theorem 4.2: Cauchy nets and completeness in products -/

section ProductCauchyAndComplete

variable {I : Type*} {X : I → Type*}

/-- **Lemma 4.1**: A net $(R_n)_{n \in D}$ in a product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is Cauchy if and only if for every
$i \in I$, the projected net $(\pi_i(R_n))_{n \in D}$ is Cauchy in $(X_i, \mathcal{U}_i)$. -/
theorem isCauchyNet_prodGenQuasiUniformity_iff {𝒰 : ∀ i, Set (Set (X i × X i))}
    {D : Type*} [Preorder D] {R : D → ∀ i, X i} :
    IsCauchyNet (prodGenQuasiUniformity 𝒰) R ↔
      ∀ i : I, IsCauchyNet (𝒰 i) (fun n ↦ R n i) := by
  constructor
  · intro hR i U hU
    exact hR (entouragePreimage (Function.eval i) U)
      (mem_prodGenQuasiUniformity_iff.mpr ⟨i, U, hU, Set.Subset.rfl⟩)
  · intro hcoord W hW
    rcases mem_prodGenQuasiUniformity_iff.mp hW with ⟨i, U, hU, hUW⟩
    rcases hcoord i U hU with ⟨m, hm⟩
    exact ⟨m, fun p hp q hq ↦ hUW (hm p hp q hq)⟩

/-- **Theorem 4.2 (forward)**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is complete, then every factor space $(X_i, \mathcal{U}_i)$ is complete. -/
theorem IsComplete.of_prodGenQuasiUniformity.{u, v, w} {I : Type w} {X : I → Type v}
    [∀ j, Nonempty (X j)] {𝒰 : ∀ j, Set (Set (X j × X j))}
    (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsComplete.{u, max w v} (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsComplete.{u, v} (𝒰 i) := by
  classical
  intro D _ hne _ S hS
  let R : D → ∀ j, X j := liftNet i S
  have hR_cauchy : IsCauchyNet (prodGenQuasiUniformity 𝒰) R := by
    rw [isCauchyNet_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hS
    · intro U hU
      obtain ⟨d₀⟩ := hne
      refine ⟨d₀, fun p _ q _ ↦ ?_⟩
      simp only [R, liftNet_eval_of_ne hji]
      exact (h𝒰 j).refl_of_mem hU _
  rcases hprod D R hR_cauchy with ⟨x, hx⟩
  refine ⟨x i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetConvergent_eval_of_prod hx i

/-- **Theorem 4.2 (converse)**: If every factor space $(X_i, \mathcal{U}_i)$ in a family of
generalized quasi-uniform spaces is complete, then their product
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is complete. -/
theorem isComplete_prodGenQuasiUniformity.{u, v, w} {I : Type w} {X : I → Type v}
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i))
    (hcomp : ∀ i : I, IsComplete.{u, v} (𝒰 i)) :
    IsComplete.{u, max w v} (prodGenQuasiUniformity 𝒰) := by
  intro D _ hne _ R hR
  have hR_coord := isCauchyNet_prodGenQuasiUniformity_iff.mp hR
  have hex : ∀ i : I, ∃ c : X i, IsNetConvergent (𝒰 i) (fun n ↦ R n i) c :=
    fun i ↦ hcomp i D (fun n ↦ R n i) (hR_coord i)
  refine ⟨fun i ↦ Classical.choose (hex i), isNetConvergent_prod_of_eval h𝒰 fun i ↦ ?_⟩
  exact Classical.choose_spec (hex i)

/-- **Theorem 4.2**: For a family of nonempty generalized quasi-uniform spaces
$\{(X_i, \mathcal{U}_i) : i \in I\}$, the product space is complete if and only if each factor
space $(X_i, \mathcal{U}_i)$ is complete. -/
theorem isComplete_prodGenQuasiUniformity_iff.{u, v, w} {I : Type w} {X : I → Type v}
    [∀ i, Nonempty (X i)] {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsComplete.{u, max w v} (prodGenQuasiUniformity 𝒰) ↔
      ∀ i : I, IsComplete.{u, v} (𝒰 i) :=
  ⟨fun h i ↦ h.of_prodGenQuasiUniformity h𝒰 i, isComplete_prodGenQuasiUniformity h𝒰⟩

end ProductCauchyAndComplete

/-! ### Lemmas 4.3–4.4 and Theorems 4.5–4.7: Pseudo-Cauchy, $G$-Cauchy, and Lebesgue products -/

section ProductLebesgue

variable {I : Type*} {X : I → Type*}

/-- **Lemma 4.3**: A net $(R_n)_{n \in D}$ in a product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is pseudo-Cauchy if and only if for every
$i \in I$, the projected net $(\pi_i(R_n))_{n \in D}$ is pseudo-Cauchy in $(X_i, \mathcal{U}_i)$.
-/
theorem isPseudoCauchyNet_prodGenQuasiUniformity_iff {𝒰 : ∀ i, Set (Set (X i × X i))}
    {D : Type*} [Preorder D] {R : D → ∀ i, X i} :
    IsPseudoCauchyNet (prodGenQuasiUniformity 𝒰) R ↔
      ∀ i : I, IsPseudoCauchyNet (𝒰 i) (fun n ↦ R n i) := by
  constructor
  · intro hR i U hU q
    exact hR (entouragePreimage (Function.eval i) U)
      (mem_prodGenQuasiUniformity_iff.mpr ⟨i, U, hU, Set.Subset.rfl⟩) q
  · intro hcoord W hW p
    rcases mem_prodGenQuasiUniformity_iff.mp hW with ⟨i, U, hU, hUW⟩
    rcases hcoord i U hU p with ⟨m, hpm, n, hpn, hmn, hRmn⟩
    exact ⟨m, hpm, n, hpn, hmn, hUW hRmn⟩

/-- **Lemma 4.4**: A sequence $(x_n)_{n \in \mathbb{N}}$ in a product generalized quasi-uniform
space $(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is $G$-Cauchy if and only if for
every $i \in I$, the projected sequence $(\pi_i(x_n))_{n \in \mathbb{N}}$ is $G$-Cauchy in
$(X_i, \mathcal{U}_i)$. -/
theorem isGCauchySeq_prodGenQuasiUniformity_iff {𝒰 : ∀ i, Set (Set (X i × X i))}
    {x : ℕ → ∀ i, X i} :
    IsGCauchySeq (prodGenQuasiUniformity 𝒰) x ↔
      ∀ i : I, IsGCauchySeq (𝒰 i) (fun n ↦ x n i) := by
  constructor
  · intro hx i U hU
    exact hx (entouragePreimage (Function.eval i) U)
      (mem_prodGenQuasiUniformity_iff.mpr ⟨i, U, hU, Set.Subset.rfl⟩)
  · intro hcoord W hW
    rcases mem_prodGenQuasiUniformity_iff.mp hW with ⟨i, U, hU, hUW⟩
    rcases hcoord i U hU with ⟨k, hk⟩
    exact ⟨k, fun n hn ↦ hUW (hk n hn)⟩

private lemma isPseudoCauchyNet_const_of_isPseudoCauchyNet {α β : Type*}
    {𝒰 : Set (Set (α × α))} {𝒱 : Set (Set (β × β))} (h𝒰 : IsGenQuasiUniformity 𝒰)
    (h𝒱 : IsGenQuasiUniformity 𝒱) {D : Type*} [Preorder D] {S : D → α}
    (hS : IsPseudoCauchyNet 𝒰 S) (y : β) :
    IsPseudoCauchyNet 𝒱 (fun _ : D ↦ y) := by
  intro V hV p
  rcases h𝒰.nonempty with ⟨U₀, hU₀⟩
  rcases hS U₀ hU₀ p with ⟨m, hpm, n, hpn, hmn, _⟩
  exact ⟨m, hpm, n, hpn, hmn, h𝒱.refl_of_mem hV y⟩

/-- **Theorem 4.5 (forward)**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is strongly Lebesgue, then every factor space $(X_i, \mathcal{U}_i)$ is
strongly Lebesgue. -/
theorem IsStronglyLebesgue.of_prodGenQuasiUniformity.{u, v, w} {I : Type w} {X : I → Type v}
    [∀ j, Nonempty (X j)] {𝒰 : ∀ j, Set (Set (X j × X j))}
    (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsStronglyLebesgue.{u, max w v} (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsStronglyLebesgue.{u, v} (𝒰 i) := by
  classical
  intro D _ _ _ S hS
  let R : D → ∀ j, X j := liftNet i S
  have hR_pc : IsPseudoCauchyNet (prodGenQuasiUniformity 𝒰) R := by
    rw [isPseudoCauchyNet_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hS
    · have hconst := isPseudoCauchyNet_const_of_isPseudoCauchyNet (h𝒰 i) (h𝒰 j) hS
        (Classical.arbitrary (X j))
      simpa [R, liftNet_eval_of_ne hji] using hconst
  rcases hprod D R hR_pc with ⟨x, hx⟩
  refine ⟨x i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetClusterPt_eval_of_prod hx i

/-- **Theorem 4.5 (converse)**: If every factor space $(X_i, \mathcal{U}_i)$ in a family of
generalized quasi-uniform spaces is strongly Lebesgue, then their product
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is strongly Lebesgue. -/
theorem isStronglyLebesgue_prodGenQuasiUniformity.{u, v, w} {I : Type w} {X : I → Type v}
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i))
    (hstr : ∀ i : I, IsStronglyLebesgue.{u, v} (𝒰 i)) :
    IsStronglyLebesgue.{u, max w v} (prodGenQuasiUniformity 𝒰) := by
  intro D _ _ _ R hR
  have hR_coord := isPseudoCauchyNet_prodGenQuasiUniformity_iff.mp hR
  have hex : ∀ i : I, ∃ c : X i, IsNetClusterPt (𝒰 i) (fun n ↦ R n i) c :=
    fun i ↦ hstr i D (fun n ↦ R n i) (hR_coord i)
  refine ⟨fun i ↦ Classical.choose (hex i), isNetClusterPt_prod_of_eval h𝒰 fun i ↦ ?_⟩
  exact Classical.choose_spec (hex i)

/-- **Theorem 4.5**: For a family of nonempty generalized quasi-uniform spaces
$\{(X_i, \mathcal{U}_i) : i \in I\}$, the product space is strongly Lebesgue if and only if each
factor space $(X_i, \mathcal{U}_i)$ is strongly Lebesgue. -/
theorem isStronglyLebesgue_prodGenQuasiUniformity_iff.{u, v, w} {I : Type w} {X : I → Type v}
    [∀ i, Nonempty (X i)] {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsStronglyLebesgue.{u, max w v} (prodGenQuasiUniformity 𝒰) ↔
      ∀ i : I, IsStronglyLebesgue.{u, v} (𝒰 i) :=
  ⟨fun h i ↦ h.of_prodGenQuasiUniformity h𝒰 i, isStronglyLebesgue_prodGenQuasiUniformity h𝒰⟩

/-- **Theorem 4.6**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is Lebesgue, then every factor space $(X_i, \mathcal{U}_i)$ is Lebesgue. -/
theorem IsLebesgue.of_prodGenQuasiUniformity.{u, v, w} {I : Type w} {X : I → Type v}
    [∀ j, Nonempty (X j)] {𝒰 : ∀ j, Set (Set (X j × X j))}
    (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsLebesgue.{u, max w v} (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsLebesgue.{u, v} (𝒰 i) := by
  classical
  intro D _ _ _ S hinj hS
  let R : D → ∀ j, X j := liftNet i S
  have hR_pc : IsPseudoCauchyNet (prodGenQuasiUniformity 𝒰) R := by
    rw [isPseudoCauchyNet_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hS
    · have hconst := isPseudoCauchyNet_const_of_isPseudoCauchyNet (h𝒰 i) (h𝒰 j) hS
        (Classical.arbitrary (X j))
      simpa [R, liftNet_eval_of_ne hji] using hconst
  rcases hprod D R (liftNet_injective i hinj) hR_pc with ⟨x, hx⟩
  refine ⟨x i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetClusterPt_eval_of_prod hx i

/-- **Theorem 4.7**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is sequentially Lebesgue, then every factor space $(X_i, \mathcal{U}_i)$ is
sequentially Lebesgue. -/
theorem IsSequentiallyLebesgue.of_prodGenQuasiUniformity {I : Type*} {X : I → Type*}
    [∀ j, Nonempty (X j)] {𝒰 : ∀ j, Set (Set (X j × X j))}
    (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsSequentiallyLebesgue (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsSequentiallyLebesgue (𝒰 i) := by
  classical
  intro x hinj hx
  let R : ℕ → ∀ j, X j := liftNet i x
  have hR_pc : IsPseudoCauchyNet (prodGenQuasiUniformity 𝒰) R := by
    rw [isPseudoCauchyNet_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hx
    · have hconst := isPseudoCauchyNet_const_of_isPseudoCauchyNet (h𝒰 i) (h𝒰 j) hx
        (Classical.arbitrary (X j))
      simpa [R, liftNet_eval_of_ne hji] using hconst
  rcases hprod R (liftNet_injective i hinj) hR_pc with ⟨c, hc⟩
  refine ⟨c i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetClusterPt_eval_of_prod hc i

end ProductLebesgue

/-! ### Example 4.8: Countable product of Lebesgue spaces failing sequential Lebesgue -/

section Example48

/-- The $k$-th factor space $X_k = \mathbb{N} \cup \{1/(k+1)\} \subseteq \mathbb{R}$
(corresponding to 1-indexed $i = k + 1 \in \mathbb{N}^+$ in Example 4.8). -/
abbrev example48Space (k : ℕ) : Type :=
  {r : ℝ // (∃ m : ℕ, r = (m : ℝ)) ∨ r = 1 / ((k : ℝ) + 1)}

/-- The metric uniformity on `example48Space k` induced by the Euclidean metric on $\mathbb{R}$. -/
def example48Uniformity (k : ℕ) : Set (Set (example48Space k × example48Space k)) :=
  (uniformity (example48Space k)).sets

/-- Definitional unfolding of `example48Uniformity`. -/
lemma example48Uniformity_def (k : ℕ) :
    example48Uniformity k = (uniformity (example48Space k)).sets := rfl

/-- Zero belongs to every factor space `example48Space k`. -/
def example48Zero (k : ℕ) : example48Space k :=
  ⟨0, Or.inl ⟨0, Nat.cast_zero.symm⟩⟩

instance (k : ℕ) : Nonempty (example48Space k) := ⟨example48Zero k⟩

/-- Every factor `example48Uniformity k` is a generalized quasi-uniformity. -/
theorem example48_factor_isGenQuasiUniformity (k : ℕ) :
    IsGenQuasiUniformity (example48Uniformity k) :=
  isGenQuasiUniformity_uniformity (example48Space k)

private lemma one_div_le_abs_nat_sub_one_div (k m : ℕ) (hne : (m : ℝ) ≠ 1 / ((k : ℝ) + 1)) :
    1 / ((k : ℝ) + 1) ≤ |(m : ℝ) - 1 / ((k : ℝ) + 1)| := by
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_pos : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hden
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hinv_pos, le_refl]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hm_ne1 : m ≠ 1 := by
        intro h1
        apply hne
        simp [h1]
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      simp only [Nat.cast_zero, zero_add, div_one]
      rw [abs_of_pos (by linarith)]
      linarith
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
      have hinv_half : 1 / ((k : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk2
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_pos (by linarith)]
      linarith

private lemma example48Space_dist_ge_inv (k : ℕ) {a b : example48Space k} (hab : a ≠ b) :
    1 / ((k : ℝ) + 1) ≤ dist a b := by
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_le_one : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hval_ne : (a : ℝ) ≠ (b : ℝ) := fun h ↦ hab (Subtype.ext h)
  change 1 / ((k : ℝ) + 1) ≤ |(a : ℝ) - (b : ℝ)|
  rcases a.2 with ⟨ma, ha⟩ | ha <;> rcases b.2 with ⟨mb, hb⟩ | hb
  · have hne_nat : ma ≠ mb := fun h ↦ hval_ne (by simp [ha, hb, h])
    have habs_ge_one : (1 : ℝ) ≤ |(ma : ℝ) - (mb : ℝ)| := by
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hle : (ma : ℝ) + 1 ≤ (mb : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (mb : ℝ) + 1 ≤ (ma : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    rw [ha, hb]
    exact hinv_le_one.trans habs_ge_one
  · rw [ha, hb]
    exact one_div_le_abs_nat_sub_one_div k ma fun h ↦ hval_ne (ha.trans (h.trans hb.symm))
  · rw [ha, hb, abs_sub_comm]
    exact one_div_le_abs_nat_sub_one_div k mb fun h ↦ hval_ne (ha.trans (h.symm.trans hb.symm))
  · exact False.elim (hval_ne (ha.trans hb.symm))

private lemma diagonal_mem_example48Uniformity (k : ℕ) :
    Set.diagonal (example48Space k) ∈ example48Uniformity k := by
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine Filter.mem_of_superset
    (Metric.dist_mem_uniformity (one_div_pos.mpr hden)) ?_
  rintro ⟨a, b⟩ hab
  refine Set.mem_diagonal_iff.mpr ?_
  by_contra hne
  exact not_lt_of_ge (example48Space_dist_ge_inv k hne) hab

/-- Every factor space `(example48Space k, example48Uniformity k)` is Lebesgue at every net
universe `u`. -/
theorem example48_factor_isLebesgue.{u} (k : ℕ) :
    IsLebesgue.{u, 0} (example48Uniformity k) := by
  intro D _ hne _ S hinj hpc
  obtain ⟨p₀⟩ := hne
  rcases hpc (Set.diagonal (example48Space k)) (diagonal_mem_example48Uniformity k) p₀ with
    ⟨m, _, n, _, hmn, hdiag⟩
  exact False.elim (hmn (hinj (Set.mem_diagonal_iff.mp hdiag)))

/-- Every factor space `(example48Space k, example48Uniformity k)` is sequentially Lebesgue. -/
theorem example48_factor_isSequentiallyLebesgue (k : ℕ) :
    IsSequentiallyLebesgue (example48Uniformity k) :=
  (example48_factor_isLebesgue.{0} k).isSequentiallyLebesgue

/-- The 0-indexed sequence $(x_n)_{n \in \mathbb{N}}$ in $\prod_{k \in \mathbb{N}} X_k$ from
Example 4.8:
$x_0 = (0, 0, \dots)$, $x_{2m-1} = (m, 0, \dots, 1/m, 0, \dots)$ (with $1/m$ in slot $m - 1$),
and $x_{2m} = (m + 1, 0, \dots)$ for $m \ge 1$. -/
noncomputable def example48Seq (n : ℕ) (k : ℕ) : example48Space k :=
  if n = 0 then example48Zero k
  else if n % 2 = 1 then
    let m := (n + 1) / 2
    if k = m - 1 then
      ⟨1 / ((k : ℝ) + 1), Or.inr rfl⟩
    else if k = 0 then
      ⟨(m : ℝ), Or.inl ⟨m, rfl⟩⟩
    else
      example48Zero k
  else
    let m := n / 2
    if k = 0 then
      ⟨((m + 1 : ℕ) : ℝ), Or.inl ⟨m + 1, rfl⟩⟩
    else
      example48Zero k

private lemma example48Seq_zero (k : ℕ) : example48Seq 0 k = example48Zero k := by
  simp [example48Seq]

private lemma example48Seq_odd_zero {m : ℕ} (hm : 1 ≤ m) :
    (example48Seq (2 * m - 1) 0 : ℝ) = (m : ℝ) := by
  have hne0 : 2 * m - 1 ≠ 0 := by omega
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  by_cases hm1 : m = 1
  · subst hm1
    simp [example48Seq, hne0, hmod, hdiv]
  · have hsub : 0 ≠ m - 1 := by omega
    simp [example48Seq, hne0, hmod, hdiv, hsub]

private lemma example48Seq_odd_slot {m : ℕ} (hm : 1 ≤ m) :
    (example48Seq (2 * m - 1) (m - 1) : ℝ) = 1 / ((m : ℝ)) := by
  have hne0 : 2 * m - 1 ≠ 0 := by omega
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    have : (m - 1) + 1 = m := by omega
    exact_mod_cast this
  simp [example48Seq, hne0, hmod, hdiv, hcast]

private lemma example48Seq_odd_other {m k : ℕ} (hm : 1 ≤ m) (hk0 : k ≠ 0) (hkm : k ≠ m - 1) :
    example48Seq (2 * m - 1) k = example48Zero k := by
  have hne0 : 2 * m - 1 ≠ 0 := by omega
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  simp [example48Seq, hne0, hmod, hdiv, hk0, hkm]

private lemma example48Seq_even_zero {m : ℕ} (hm : 1 ≤ m) :
    (example48Seq (2 * m) 0 : ℝ) = ((m + 1 : ℕ) : ℝ) := by
  have hne0 : 2 * m ≠ 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [example48Seq, hne0, hdiv]

private lemma example48Seq_even_other {m k : ℕ} (hm : 1 ≤ m) (hk0 : k ≠ 0) :
    example48Seq (2 * m) k = example48Zero k := by
  have hne0 : 2 * m ≠ 0 := by omega
  simp [example48Seq, hne0, hk0]

private lemma example48Seq_coord0_ge_half (n : ℕ) :
    ((n + 1) / 2 : ℕ) ≤ (example48Seq n 0 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [example48Seq, example48Zero]
  · rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      rw [example48Seq_even_zero hm]
      exact_mod_cast (by omega : (2 * m + 1) / 2 ≤ m + 1)
    · obtain ⟨m, hm_eq⟩ : ∃ m, n = 2 * m - 1 := ⟨(n + 1) / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      rw [hm_eq, example48Seq_odd_zero hm]
      exact_mod_cast (by omega : (2 * m - 1 + 1) / 2 ≤ m)

/-- The sequence `example48Seq` has pairwise distinct terms. -/
theorem example48Seq_injective : Function.Injective example48Seq := by
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have h0 : (example48Seq i 0 : ℝ) = (example48Seq j 0 : ℝ) :=
      congrArg Subtype.val (congrFun hij 0)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.mod_two_eq_zero_or_one j with hjmod | hjmod
      · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
        have hm : 1 ≤ m := by omega
        rw [example48Seq_zero, example48Seq_even_zero hm] at h0
        have hcast : ((0 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simpa [example48Zero] using h0
        have : (0 : ℕ) = m + 1 := Nat.cast_injective hcast
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m - 1 := ⟨(j + 1) / 2, by omega⟩
        have hm : 1 ≤ m := by omega
        rw [example48Seq_zero, example48Seq_odd_zero hm] at h0
        have hcast : ((0 : ℕ) : ℝ) = (m : ℝ) := by simpa [example48Zero] using h0
        have : (0 : ℕ) = m := Nat.cast_injective hcast
        omega
    · rcases Nat.mod_two_eq_zero_or_one i with himod | himod <;>
        rcases Nat.mod_two_eq_zero_or_one j with hjmod | hjmod
      · obtain ⟨m₁, rfl⟩ : ∃ m₁, i = 2 * m₁ := ⟨i / 2, by omega⟩
        obtain ⟨m₂, rfl⟩ : ∃ m₂, j = 2 * m₂ := ⟨j / 2, by omega⟩
        have hm₁ : 1 ≤ m₁ := by omega
        have hm₂ : 1 ≤ m₂ := by omega
        rw [example48Seq_even_zero hm₁, example48Seq_even_zero hm₂] at h0
        have : m₁ + 1 = m₂ + 1 := Nat.cast_injective h0
        omega
      · obtain ⟨m₁, rfl⟩ : ∃ m₁, i = 2 * m₁ := ⟨i / 2, by omega⟩
        obtain ⟨m₂, rfl⟩ : ∃ m₂, j = 2 * m₂ - 1 := ⟨(j + 1) / 2, by omega⟩
        have hm₁ : 1 ≤ m₁ := by omega
        have hm₂ : 1 ≤ m₂ := by omega
        rw [example48Seq_even_zero hm₁, example48Seq_odd_zero hm₂] at h0
        have hm_eq : m₁ + 1 = m₂ := Nat.cast_injective h0
        have hk0 : m₂ - 1 ≠ 0 := by omega
        have hslot : (example48Seq (2 * m₁) (m₂ - 1) : ℝ) =
            (example48Seq (2 * m₂ - 1) (m₂ - 1) : ℝ) :=
          congrArg Subtype.val (congrFun hij (m₂ - 1))
        rw [example48Seq_even_other hm₁ hk0, example48Seq_odd_slot hm₂] at hslot
        change (0 : ℝ) = 1 / (m₂ : ℝ) at hslot
        have hpos : (0 : ℝ) < 1 / (m₂ : ℝ) := one_div_pos.mpr (by exact_mod_cast hm₂)
        linarith
      · obtain ⟨m₁, rfl⟩ : ∃ m₁, i = 2 * m₁ - 1 := ⟨(i + 1) / 2, by omega⟩
        obtain ⟨m₂, rfl⟩ : ∃ m₂, j = 2 * m₂ := ⟨j / 2, by omega⟩
        have hm₁ : 1 ≤ m₁ := by omega
        have hm₂ : 1 ≤ m₂ := by omega
        rw [example48Seq_odd_zero hm₁, example48Seq_even_zero hm₂] at h0
        have : m₁ = m₂ + 1 := Nat.cast_injective h0
        omega
      · obtain ⟨m₁, rfl⟩ : ∃ m₁, i = 2 * m₁ - 1 := ⟨(i + 1) / 2, by omega⟩
        obtain ⟨m₂, rfl⟩ : ∃ m₂, j = 2 * m₂ - 1 := ⟨(j + 1) / 2, by omega⟩
        have hm₁ : 1 ≤ m₁ := by omega
        have hm₂ : 1 ≤ m₂ := by omega
        rw [example48Seq_odd_zero hm₁, example48Seq_odd_zero hm₂] at h0
        have : m₁ = m₂ := Nat.cast_injective h0
        omega

/-- The sequence `example48Seq` is pseudo-Cauchy in the product generalized quasi-uniformity
`prodGenQuasiUniformity example48Uniformity`. -/
theorem example48Seq_isPseudoCauchyNet :
    IsPseudoCauchyNet (prodGenQuasiUniformity example48Uniformity) example48Seq := by
  rw [isPseudoCauchyNet_prodGenQuasiUniformity_iff]
  intro k U hU p
  let m := max p (k + 2)
  have hm : 1 ≤ m := by omega
  have hm1 : 1 ≤ m + 1 := by omega
  refine ⟨2 * m, by omega, 2 * (m + 1) - 1, by omega, by omega, ?_⟩
  have heq : example48Seq (2 * m) k = example48Seq (2 * (m + 1) - 1) k := by
    by_cases hk0 : k = 0
    · subst hk0
      apply Subtype.ext
      rw [example48Seq_even_zero hm, example48Seq_odd_zero hm1]
    · have hkm : k ≠ (m + 1) - 1 := by omega
      rw [example48Seq_even_other hm hk0, example48Seq_odd_other hm1 hk0 hkm]
  dsimp only
  rw [heq]
  exact (example48_factor_isGenQuasiUniformity k).refl_of_mem hU _

/-- The sequence `example48Seq` has no cluster point in the product generalized quasi-uniform
space `(∀ k, example48Space k, prodGenQuasiUniformity example48Uniformity)`. -/
theorem example48Seq_no_isNetClusterPt (y : ∀ k, example48Space k) :
    ¬ IsNetClusterPt (prodGenQuasiUniformity example48Uniformity) example48Seq y := by
  intro hcl
  rcases exists_nat_gt (y 0 : ℝ) with ⟨K, hK⟩
  have hcl0 := isNetClusterPt_eval_of_prod hcl 0
  rcases ((example48_factor_isGenQuasiUniformity 0).isNetClusterPt_iff.mp hcl0)
    (Set.diagonal (example48Space 0)) (diagonal_mem_example48Uniformity 0) (2 * K) with
    ⟨q, hq, hdiag⟩
  have hy0 : (y 0 : ℝ) = (example48Seq q 0 : ℝ) :=
    congrArg Subtype.val (Set.mem_diagonal_iff.mp hdiag)
  have hq_ge : ((q + 1) / 2 : ℕ) ≤ (example48Seq q 0 : ℝ) := example48Seq_coord0_ge_half q
  have hKq : (K : ℝ) ≤ ((q + 1) / 2 : ℕ) := by exact_mod_cast (by omega : K ≤ (q + 1) / 2)
  linarith

/-- **Example 4.8 (sequentially Lebesgue part)**: The countable product of the Lebesgue spaces
`(example48Space k, example48Uniformity k)` is not sequentially Lebesgue. -/
theorem example48_prod_not_isSequentiallyLebesgue :
    ¬ IsSequentiallyLebesgue (prodGenQuasiUniformity example48Uniformity) := by
  intro hseq
  rcases hseq example48Seq example48Seq_injective example48Seq_isPseudoCauchyNet with ⟨y, hy⟩
  exact example48Seq_no_isNetClusterPt y hy

/-- **Example 4.8 (Lebesgue part)**: The countable product of the Lebesgue spaces
`(example48Space k, example48Uniformity k)` is not Lebesgue. -/
theorem example48_prod_not_isLebesgue :
    ¬ IsLebesgue.{0, 0} (prodGenQuasiUniformity example48Uniformity) :=
  fun hleb ↦ example48_prod_not_isSequentiallyLebesgue hleb.isSequentiallyLebesgue

end Example48

/-! ### Theorems 4.9–4.10 and Remark 4.11: $G$-completeness and weak $G$-completeness in products -/

section ProductGCompletenessAndRemark411

variable {I : Type*} {X : I → Type*}

/-- **Theorem 4.9 (forward)**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is $G$-complete, then every factor space $(X_i, \mathcal{U}_i)$ is
$G$-complete. -/
theorem IsGComplete.of_prodGenQuasiUniformity [∀ j, Nonempty (X j)]
    {𝒰 : ∀ j, Set (Set (X j × X j))} (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsGComplete (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsGComplete (𝒰 i) := by
  classical
  intro x hx
  let R : ℕ → ∀ j, X j := liftNet i x
  have hR_gc : IsGCauchySeq (prodGenQuasiUniformity 𝒰) R := by
    rw [isGCauchySeq_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hx
    · intro U hU
      refine ⟨0, fun n _ ↦ ?_⟩
      simp only [R, liftNet_eval_of_ne hji]
      exact (h𝒰 j).refl_of_mem hU _
  rcases hprod R hR_gc with ⟨c, hc⟩
  refine ⟨c i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetConvergent_eval_of_prod hc i

/-- **Theorem 4.9 (converse)**: If every factor space $(X_i, \mathcal{U}_i)$ in a family of
generalized quasi-uniform spaces is $G$-complete, then their product
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is $G$-complete. -/
theorem isGComplete_prodGenQuasiUniformity {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) (hG : ∀ i : I, IsGComplete (𝒰 i)) :
    IsGComplete (prodGenQuasiUniformity 𝒰) := by
  intro R hR
  have hR_coord := isGCauchySeq_prodGenQuasiUniformity_iff.mp hR
  have hex : ∀ i : I, ∃ c : X i, IsNetConvergent (𝒰 i) (fun n ↦ R n i) c :=
    fun i ↦ hG i (fun n ↦ R n i) (hR_coord i)
  refine ⟨fun i ↦ Classical.choose (hex i), isNetConvergent_prod_of_eval h𝒰 fun i ↦ ?_⟩
  exact Classical.choose_spec (hex i)

/-- **Theorem 4.9**: For a family of nonempty generalized quasi-uniform spaces
$\{(X_i, \mathcal{U}_i) : i \in I\}$, the product space is $G$-complete if and only if each
factor space $(X_i, \mathcal{U}_i)$ is $G$-complete. -/
theorem isGComplete_prodGenQuasiUniformity_iff [∀ i, Nonempty (X i)]
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsGComplete (prodGenQuasiUniformity 𝒰) ↔ ∀ i : I, IsGComplete (𝒰 i) :=
  ⟨fun h i ↦ h.of_prodGenQuasiUniformity h𝒰 i, isGComplete_prodGenQuasiUniformity h𝒰⟩

/-- **Theorem 4.10 (forward)**: If the product generalized quasi-uniform space
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ of a family of nonempty generalized
quasi-uniform spaces is weak $G$-complete, then every factor space $(X_i, \mathcal{U}_i)$ is
weak $G$-complete. -/
theorem IsWeakGComplete.of_prodGenQuasiUniformity [∀ j, Nonempty (X j)]
    {𝒰 : ∀ j, Set (Set (X j × X j))} (h𝒰 : ∀ j, IsGenQuasiUniformity (𝒰 j))
    (hprod : IsWeakGComplete (prodGenQuasiUniformity 𝒰)) (i : I) :
    IsWeakGComplete (𝒰 i) := by
  classical
  intro x hx
  let R : ℕ → ∀ j, X j := liftNet i x
  have hR_gc : IsGCauchySeq (prodGenQuasiUniformity 𝒰) R := by
    rw [isGCauchySeq_prodGenQuasiUniformity_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [R, liftNet_eval_self] using hx
    · intro U hU
      refine ⟨0, fun n _ ↦ ?_⟩
      simp only [R, liftNet_eval_of_ne hji]
      exact (h𝒰 j).refl_of_mem hU _
  rcases hprod R hR_gc with ⟨c, hc⟩
  refine ⟨c i, ?_⟩
  simpa [R, liftNet_eval_self] using isNetClusterPt_eval_of_prod hc i

/-- **Theorem 4.10 (converse)**: If every factor space $(X_i, \mathcal{U}_i)$ in a family of
generalized quasi-uniform spaces is weak $G$-complete, then their product
$(\prod_{i \in I} X_i, \prod_{i \in I} \mathcal{U}_i)$ is weak $G$-complete. -/
theorem isWeakGComplete_prodGenQuasiUniformity {𝒰 : ∀ i, Set (Set (X i × X i))}
    (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) (hG : ∀ i : I, IsWeakGComplete (𝒰 i)) :
    IsWeakGComplete (prodGenQuasiUniformity 𝒰) := by
  intro R hR
  have hR_coord := isGCauchySeq_prodGenQuasiUniformity_iff.mp hR
  have hex : ∀ i : I, ∃ c : X i, IsNetClusterPt (𝒰 i) (fun n ↦ R n i) c :=
    fun i ↦ hG i (fun n ↦ R n i) (hR_coord i)
  refine ⟨fun i ↦ Classical.choose (hex i), isNetClusterPt_prod_of_eval h𝒰 fun i ↦ ?_⟩
  exact Classical.choose_spec (hex i)

/-- **Theorem 4.10**: For a family of nonempty generalized quasi-uniform spaces
$\{(X_i, \mathcal{U}_i) : i \in I\}$, the product space is weak $G$-complete if and only if each
factor space $(X_i, \mathcal{U}_i)$ is weak $G$-complete. -/
theorem isWeakGComplete_prodGenQuasiUniformity_iff [∀ i, Nonempty (X i)]
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsWeakGComplete (prodGenQuasiUniformity 𝒰) ↔ ∀ i : I, IsWeakGComplete (𝒰 i) :=
  ⟨fun h i ↦ h.of_prodGenQuasiUniformity h𝒰 i, isWeakGComplete_prodGenQuasiUniformity h𝒰⟩

/-- **Remark 4.11 (factor weak $G$-completeness)**: Every factor space in Example 4.8 is weak
$G$-complete (either via Theorem 3.9 from its countable uniformity base, or directly because its
diagonal is an entourage). -/
theorem example48_factor_isWeakGComplete (k : ℕ) :
    IsWeakGComplete (example48Uniformity k) := by
  refine (example48_factor_isLebesgue.{0} k).isWeakGComplete_of_countable_base ?_
  refine ⟨{Set.diagonal (example48Space k)}, ?_, Set.countable_singleton _⟩
  refine ⟨Set.singleton_nonempty _,
    Set.singleton_subset_iff.mpr (diagonal_mem_example48Uniformity k),
    fun V hV ↦ ⟨Set.diagonal (example48Space k), Set.mem_singleton _,
      (example48_factor_isGenQuasiUniformity k).diagonal_subset hV⟩⟩

/-- **Remark 4.11 (product weak $G$-completeness)**: By Theorem 4.10, the countable product in
Example 4.8 is weak $G$-complete. -/
theorem example48_prod_isWeakGComplete :
    IsWeakGComplete (prodGenQuasiUniformity example48Uniformity) :=
  isWeakGComplete_prodGenQuasiUniformity example48_factor_isGenQuasiUniformity
    example48_factor_isWeakGComplete

/-- **Remark 4.11 (separation)**: A weak $G$-complete generalized quasi-uniform space need not be
sequentially Lebesgue (nor Lebesgue). -/
theorem exists_isWeakGComplete_and_not_isSequentiallyLebesgue :
    ∃ (Z : Type) (𝒰 : Set (Set (Z × Z))),
      IsGenQuasiUniformity 𝒰 ∧ IsWeakGComplete 𝒰 ∧
        ¬ IsSequentiallyLebesgue 𝒰 ∧ ¬ IsLebesgue.{0, 0} 𝒰 :=
  ⟨∀ k : ℕ, example48Space k, prodGenQuasiUniformity example48Uniformity,
    isGenQuasiUniformity_prodGenQuasiUniformity example48_factor_isGenQuasiUniformity,
    example48_prod_isWeakGComplete,
    example48_prod_not_isSequentiallyLebesgue,
    example48_prod_not_isLebesgue⟩

/-- Intended-domain joint non-vacuity check: the countable product $\mathbb{R}^{\mathbb{N}}$ with
non-discrete Euclidean factor uniformities `(uniformity ℝ).sets` is a generalized quasi-uniform
space that is complete (`IsComplete.{0, 0}`). -/
theorem joint_nonvacuity_real_nat_product :
    let 𝒰 : ∀ _ : ℕ, Set (Set (ℝ × ℝ)) := fun _ ↦ (uniformity ℝ).sets
    IsGenQuasiUniformity (prodGenQuasiUniformity 𝒰) ∧
      IsComplete.{0, 0} (prodGenQuasiUniformity 𝒰) := by
  let 𝒰 : ∀ _ : ℕ, Set (Set (ℝ × ℝ)) := fun _ ↦ (uniformity ℝ).sets
  have h𝒰 : ∀ _ : ℕ, IsGenQuasiUniformity (𝒰 0) :=
    fun _ ↦ isGenQuasiUniformity_uniformity ℝ
  have hcomp : ∀ _ : ℕ, IsComplete.{0, 0} (𝒰 0) := by
    intro _ D _ _ _ S hS
    have hcauchy : Cauchy (Filter.map S Filter.atTop) := by
      rw [cauchy_iff]
      refine ⟨Filter.map_neBot, fun U hU ↦ ?_⟩
      rcases hS U hU with ⟨m, hm⟩
      refine ⟨S '' Set.Ici m, Filter.image_mem_map (Filter.mem_atTop m), ?_⟩
      rintro ⟨_, _⟩ ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
      exact hm p hp q hq
    rcases CompleteSpace.complete hcauchy with ⟨c, hc⟩
    refine ⟨c, fun N hN ↦ ?_⟩
    rcases Filter.eventually_atTop.mp
      (hc (isGenNhds_inducedSupratopology_uniformity_iff.mp hN)) with ⟨m, hm⟩
    exact ⟨m, hm⟩
  exact ⟨isGenQuasiUniformity_prodGenQuasiUniformity h𝒰,
    isComplete_prodGenQuasiUniformity h𝒰 hcomp⟩

/-- Intended-domain joint non-vacuity check for $G$-completeness: the countable product
$\mathbb{N}^{\mathbb{N}}$ with `(uniformity ℕ).sets` is a generalized quasi-uniform space that is
complete, $G$-complete, and weak $G$-complete. -/
theorem joint_nonvacuity_nat_product_gComplete :
    let 𝒰 : ∀ _ : ℕ, Set (Set (ℕ × ℕ)) := fun _ ↦ (uniformity ℕ).sets
    IsGenQuasiUniformity (prodGenQuasiUniformity 𝒰) ∧
      IsComplete.{0, 0} (prodGenQuasiUniformity 𝒰) ∧
      IsGComplete (prodGenQuasiUniformity 𝒰) ∧
      IsWeakGComplete (prodGenQuasiUniformity 𝒰) := by
  let 𝒰 : ∀ _ : ℕ, Set (Set (ℕ × ℕ)) := fun _ ↦ (uniformity ℕ).sets
  have h𝒰 : ∀ _ : ℕ, IsGenQuasiUniformity (𝒰 0) :=
    fun _ ↦ isGenQuasiUniformity_uniformity ℕ
  have hdiag : Set.diagonal ℕ ∈ (uniformity ℕ).sets := by
    have h : Set.diagonal ℕ ∈ uniformity ℕ := Filter.mem_principal_self _
    exact h
  have hcomp : ∀ _ : ℕ, IsComplete.{0, 0} (𝒰 0) := by
    intro _ D _ _ _ S hS
    rcases hS (Set.diagonal ℕ) hdiag with ⟨m, hm⟩
    refine ⟨S m, fun N hN ↦ ⟨m, fun p hp ↦ ?_⟩⟩
    have hpm : S p = S m := Set.mem_diagonal_iff.mp (hm p hp m le_rfl)
    exact hpm ▸ hN.mem
  have hG : ∀ _ : ℕ, IsGComplete (𝒰 0) := by
    intro _ x hx
    rcases hx (Set.diagonal ℕ) hdiag with ⟨k, hk⟩
    have hconst : ∀ d : ℕ, x (k + d) = x k := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have hstep : x (k + d) = x (k + d + 1) :=
          Set.mem_diagonal_iff.mp (hk (k + d) (Nat.le_add_right k d))
        rw [← Nat.add_assoc, ← hstep, ih]
    refine ⟨x k, fun N hN ↦ ⟨k, fun n hn ↦ ?_⟩⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hconst d]
    exact hN.mem
  exact ⟨isGenQuasiUniformity_prodGenQuasiUniformity h𝒰,
    isComplete_prodGenQuasiUniformity h𝒰 hcomp,
    isGComplete_prodGenQuasiUniformity h𝒰 hG,
    isWeakGComplete_prodGenQuasiUniformity h𝒰 fun k ↦ (hG k).isWeakGComplete⟩

end ProductGCompletenessAndRemark411

end Papers.arxiv_2311_02325
