module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Tekgül Kalaycı, "A note on
   the hull and linear complementary pair of cyclic codes", arXiv:2304.12229 (v1),
   https://arxiv.org/abs/2304.12229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12229.Preliminaries

/-!
# Section 5: Linear Complementary Pairs and Intersections of Cyclic Codes

Formalizes Section 5 (`\label{LCP}`, lines 352–414) of Zohreh Aliabadi and Tekgül Kalaycı,
*"A note on the hull and linear complementary pair of cyclic codes"* (`arXiv:2304.12229v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the
canonical `Submodule.IsLCP`, `InformationTheory.basicDualZeroLeaders`,
`InformationTheory.basicDualZero`, and `InformationTheory.genPoly` / `parityCheckPoly` APIs.

## Main declarations

* `Papers.arxiv_2304_12229.isLCP_self_euclideanDual_iff`,
  `Papers.arxiv_2304_12229.isLCP_iff_finrank_inf_eq_zero_and_add_eq`: LCD specialization
  $(C, C^\perp)$ and zero-intersection / dimension-sum characterization of LCPs.
* `Papers.arxiv_2304_12229.cosetLeaderRoots_eq_image`,
  `Papers.arxiv_2304_12229.basicDualZero_subset_cosetLeaderRoots`: bridges relating
  `cosetLeaderRoots` and `basicDualZero`.
* `Papers.arxiv_2304_12229.lemma_bzint_leaders`,
  `Papers.arxiv_2304_12229.lemma_bzint`: Lemma `\ref{BZINT}`,
  $\mathrm{BZ}((C \cap D)^\perp) = \mathrm{BZ}(C^\perp) \cap \mathrm{BZ}(D^\perp)$.
* `Papers.arxiv_2304_12229.thm_lcpofcycliccodes_leaders`,
  `Papers.arxiv_2304_12229.thm_lcpofcycliccodes_arbitrary_length`,
  `Papers.arxiv_2304_12229.thm_lcpofcycliccodes`: Theorem `\ref{lcpofcycliccodes}`
  characterizing linear complementary pairs of cyclic codes via
  $\mathrm{BZ}(C^\perp) = T \setminus \mathrm{BZ}(D^\perp)$.
* `Papers.arxiv_2304_12229.remark_lcp_parityCheckPoly_reciprocal`,
  `Papers.arxiv_2304_12229.remark_lcp_parityCheckPoly_reciprocal_leaders`,
  `Papers.arxiv_2304_12229.remark_lcp_parityCheckPoly_reciprocal_basicDualZero`,
  `Papers.arxiv_2304_12229.remark_lcp_genPoly`,
  `Papers.arxiv_2304_12229.remark_lcp_finrank_add`: polynomial product, coprimality, and
  dimension identities from the LCP remark (`main.tex:393-401`).
* `Papers.arxiv_2304_12229.reciprocal_parityCheckPoly_inf_eq_prod_minpoly`,
  `Papers.arxiv_2304_12229.thm_ell_intersection_leaders`,
  `Papers.arxiv_2304_12229.thm_ell_intersection_natDegree`,
  `Papers.arxiv_2304_12229.thm_ell_intersection`,
  `Papers.arxiv_2304_12229.thm_ell_intersection_subset`: unnumbered $\ell$-intersection
  theorem (`main.tex:401-414`) giving $\dim(C \cap D)$ as the sum of cyclotomic coset sizes.

## Source correspondence

* `main.tex` (`\label{LCP}`, L352–414):
  * L353–354 (LCP definition & LCD specialization): `isLCP_self_euclideanDual_iff`.
  * Lemma `\ref{BZINT}` (L356–359): `lemma_bzint_leaders`, `lemma_bzint`.
  * Theorem `\ref{lcpofcycliccodes}` (L380–382): `thm_lcpofcycliccodes_leaders`,
    `thm_lcpofcycliccodes_arbitrary_length`, `thm_lcpofcycliccodes`.
  * Remark (L393–399): `remark_lcp_parityCheckPoly_reciprocal`,
    `remark_lcp_parityCheckPoly_reciprocal_leaders`,
    `remark_lcp_parityCheckPoly_reciprocal_basicDualZero`, `remark_lcp_genPoly`.
  * L400–401 ($\ell$-intersection pair & LCP dimension sum):
    `isLCP_iff_finrank_inf_eq_zero_and_add_eq`, `remark_lcp_finrank_add`.
  * Unnumbered $\ell$-intersection theorem (L401–414):
    `reciprocal_parityCheckPoly_inf_eq_prod_minpoly`, `thm_ell_intersection_leaders`,
    `thm_ell_intersection_natDegree`, `thm_ell_intersection`, `thm_ell_intersection_subset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_12229

open Finset Polynomial TauCeti InformationTheory PaperLib PaperLib.InformationTheory

section LCPBasicsAndRemarkUnconditional

variable {F : Type*} [Field F]

/-- An LCD code `C` of length `n` over `F` forms a linear complementary pair `(C, C^⊥)` with
its Euclidean dual (and conversely). -/
theorem isLCP_self_euclideanDual_iff {n : ℕ} {C : LinearCode F (Fin n)} :
    Submodule.IsLCP C (Submodule.euclideanDual C) ↔ C.IsLCD :=
  Submodule.isLCP_euclideanDual_iff_isLCD

/-- A pair `(C, D)` of linear codes of length `n` over `F` is a linear complementary pair if and
only if it is a `0`-intersection pair (`Module.finrank F ↥(C ⊓ D) = 0`) with
`Module.finrank F C + Module.finrank F D = n`. -/
theorem isLCP_iff_finrank_inf_eq_zero_and_add_eq {n : ℕ} {C D : LinearCode F (Fin n)} :
    Submodule.IsLCP C D ↔
      Module.finrank F ↥(C ⊓ D) = 0 ∧ Module.finrank F C + Module.finrank F D = n := by
  refine ⟨fun h ↦ ⟨by rw [h.inf_eq_bot, finrank_bot], ?_⟩, fun ⟨h0, hadd⟩ ↦ ?_⟩
  · have hfd := h.finrank_add_finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfd
  · refine (Submodule.isLCP_iff_inf_eq_bot_of_finrank_add_eq ?_).mpr
      (Submodule.finrank_eq_zero.mp h0)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For a linear complementary pair `(C, D)` of length `n` over `F`,
`Module.finrank F C + Module.finrank F D = n`. -/
theorem remark_lcp_finrank_add {n : ℕ} {C D : LinearCode F (Fin n)}
    (hlcp : Submodule.IsLCP C D) :
    Module.finrank F C + Module.finrank F D = n :=
  (isLCP_iff_finrank_inf_eq_zero_and_add_eq.mp hlcp).2

/-- For a linear complementary pair `(C, D)` of cyclic codes of length `n ≠ 0` over `F`, the
parity-check polynomial of `C` equals the generator polynomial of `D`. -/
theorem parityCheckPoly_eq_genPoly_of_isLCP {n : ℕ} [NeZero n] {C D : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hD : IsCyclicCode D) (hlcp : Submodule.IsLCP C D) :
    parityCheckPoly n C = genPoly n D := by
  have hmul : genPoly n C * genPoly n D = X ^ n - 1 :=
    (genPoly_mul_of_isLCP hC hD hlcp).1
  exact mul_left_cancel₀ (genPoly_ne_zero hC) ((genPoly_mul_parityCheckPoly hC).trans hmul.symm)

/-- **Remark (Section `\ref{LCP}`, generator polynomial form)**: if `(C, D)` is a linear
complementary pair of cyclic codes of length `n ≠ 0` over `F`, then
`genPoly n C * genPoly n D = X ^ n - 1` and `IsCoprime (genPoly n C) (genPoly n D)`. -/
theorem remark_lcp_genPoly {n : ℕ} [NeZero n] {C D : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) (hD : IsCyclicCode D) (hlcp : Submodule.IsLCP C D) :
    genPoly n C * genPoly n D = X ^ n - 1 ∧ IsCoprime (genPoly n C) (genPoly n D) :=
  genPoly_mul_of_isLCP hC hD hlcp

/-- **Remark (Section `\ref{LCP}`, reciprocal parity-check form)**: if `(C, D)` is a linear
complementary pair of cyclic codes of length `n ≠ 0` over `F`, then
`(parityCheckPoly n C).reciprocal * (parityCheckPoly n D).reciprocal = X ^ n - 1`. -/
theorem remark_lcp_parityCheckPoly_reciprocal {n : ℕ} [NeZero n]
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    (hlcp : Submodule.IsLCP C D) :
    (parityCheckPoly n C).reciprocal * (parityCheckPoly n D).reciprocal = X ^ n - 1 := by
  have hCD : parityCheckPoly n C = genPoly n D :=
    parityCheckPoly_eq_genPoly_of_isLCP hC hD hlcp
  have hDC : parityCheckPoly n D = genPoly n C :=
    parityCheckPoly_eq_genPoly_of_isLCP hD hC hlcp.symm
  rw [hCD, hDC, mul_comm]
  exact Polynomial.reciprocal_mul_reciprocal_of_mul_eq (genPoly_mul_of_isLCP hC hD hlcp).1

end LCPBasicsAndRemarkUnconditional

section SectionFiveCyclicResults

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

private lemma pow_val_injective {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) :
    Function.Injective (fun l : ZMod n ↦ α ^ l.val) :=
  fun l₁ l₂ heq ↦ ZMod.val_injective n (hα.pow_inj l₁.val_lt l₂.val_lt heq)

omit [Fintype F] in
private lemma minpoly_pow_monic {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (a : ZMod n) : (minpoly F (α ^ a.val)).Monic :=
  minpoly.monic
    ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
        one_pow, sub_self]⟩

omit [Fintype F] in
/-- `cosetLeaderRoots α L` agrees with `L.image (fun l ↦ α ^ l.val)` under any `[DecidableEq E]`
instance. -/
theorem cosetLeaderRoots_eq_image [DecidableEq E] {n : ℕ} (α : E) (L : Finset (ZMod n)) :
    cosetLeaderRoots α L = L.image (fun l : ZMod n ↦ α ^ l.val) := by
  ext z
  simp [cosetLeaderRoots_def]

omit [Fintype F] in
/-- For every linear code `C` of length `n`, `basicDualZero n α L C` is a subset of
`cosetLeaderRoots α L`. -/
theorem basicDualZero_subset_cosetLeaderRoots {n : ℕ} (α : E) (L : Finset (ZMod n))
    (C : LinearCode F (Fin n)) :
    basicDualZero n α L C ⊆ cosetLeaderRoots α L := by
  intro z hz
  obtain ⟨l, hl, rfl⟩ := mem_basicDualZero_iff.mp hz
  exact mem_cosetLeaderRoots_iff.mpr ⟨l, (mem_basicDualZeroLeaders_iff.mp hl).1, rfl⟩

omit [Fintype F] in
/-- For a primitive `n`-th root of unity `α : E`, the product of `minpoly F z` over
`z ∈ basicDualZero n α L C` equals the product over `l ∈ basicDualZeroLeaders n α L C`. -/
theorem prod_minpoly_basicDualZero {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (L : Finset (ZMod n)) (C : LinearCode F (Fin n)) :
    ∏ z ∈ basicDualZero n α L C, minpoly F z =
      ∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val) := by
  let _ := Classical.decEq E
  rw [basicDualZero_def, Finset.prod_image]
  intro l₁ _ l₂ _ heq
  exact pow_val_injective hα heq

/-- **Lemma `\ref{BZINT}` (leader form)**: for two cyclic codes `C` and `D` of length `n`
(`n ≠ 0`, `gcd(n, q) = 1`), `basicDualZeroLeaders n α L (C ⊓ D)` equals
`basicDualZeroLeaders n α L C ∩ basicDualZeroLeaders n α L D`. -/
theorem lemma_bzint_leaders {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    basicDualZeroLeaders n α L (C ⊓ D) =
      basicDualZeroLeaders n α L C ∩ basicDualZeroLeaders n α L D :=
  basicDualZeroLeaders_inf hα hL hC hD

/-- **Lemma `\ref{BZINT}` (basic dual zero form)**: for two cyclic codes `C` and `D` of length
`n` (`n ≠ 0`, `gcd(n, q) = 1`), `BZ((C ⊓ D)^⊥) = BZ(C^⊥) ∩ BZ(D^⊥)`. -/
theorem lemma_bzint [DecidableEq E] {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    basicDualZero n α L (C ⊓ D) = basicDualZero n α L C ∩ basicDualZero n α L D :=
  basicDualZero_inf hα hL hC hD

/-- **Theorem `\ref{lcpofcycliccodes}` (leader partition form, arbitrary length)**: two cyclic
codes `C` and `D` of length `n` (`n ≠ 0`, `gcd(n, q) = 1`) form a linear complementary pair if
and only if `basicDualZeroLeaders n α L C` and `basicDualZeroLeaders n α L D` partition `L`. -/
theorem thm_lcpofcycliccodes_leaders {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    Submodule.IsLCP C D ↔
      Disjoint (basicDualZeroLeaders n α L C) (basicDualZeroLeaders n α L D) ∧
        basicDualZeroLeaders n α L C ∪ basicDualZeroLeaders n α L D = L :=
  isLCP_iff_basicDualZeroLeaders hα hL hC hD

/-- **Theorem `\ref{lcpofcycliccodes}` (basic dual zero form, arbitrary length)**: two cyclic
codes `C` and `D` of length `n` (`n ≠ 0`, `gcd(n, q) = 1`) form a linear complementary pair if
and only if `BZ(C^⊥) = T \ BZ(D^⊥)` for `T = cosetLeaderRoots α L`. -/
theorem thm_lcpofcycliccodes_arbitrary_length [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    Submodule.IsLCP C D ↔
      basicDualZero n α L C = cosetLeaderRoots α L \ basicDualZero n α L D := by
  rw [cosetLeaderRoots_eq_image]
  exact isLCP_iff_basicDualZero_eq_sdiff hα hL hC hD

/-- **Theorem `\ref{lcpofcycliccodes}`**: for cyclic codes `C` and `D` of length `n = q ^ m - 1`
over `F` (`q = Fintype.card F`, `m = Module.finrank F E`), `(C, D)` is a linear complementary pair
if and only if `BZ(C^⊥) = T \ BZ(D^⊥)` for `T = cosetLeaderRoots α L`. -/
theorem thm_lcpofcycliccodes [Finite E] [DecidableEq E] {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal (Fintype.card F ^ Module.finrank F E - 1)
      (Fintype.card F) L)
    {C D : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))}
    (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    Submodule.IsLCP C D ↔
      basicDualZero (Fintype.card F ^ Module.finrank F E - 1) α L C =
        cosetLeaderRoots α L \
          basicDualZero (Fintype.card F ^ Module.finrank F E - 1) α L D := by
  have hn_pos : 0 < Fintype.card F ^ Module.finrank F E - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card Module.finrank_pos.ne')
  have hn_ne : NeZero (Fintype.card F ^ Module.finrank F E - 1) := ⟨hn_pos.ne'⟩
  exact thm_lcpofcycliccodes_arbitrary_length hα hL hC hD

/-- **Remark (Section `\ref{LCP}`, leader product form)**: for a linear complementary pair
`(C, D)` of cyclic codes of length `n ≠ 0` (`gcd(n, q) = 1`), `X ^ n - 1` splits as the product of
the minimal polynomials over `basicDualZeroLeaders n α L C` and `basicDualZeroLeaders n α L D`,
which equals `(parityCheckPoly n C).reciprocal * (parityCheckPoly n D).reciprocal`. -/
theorem remark_lcp_parityCheckPoly_reciprocal_leaders {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    (hlcp : Submodule.IsLCP C D) :
    (X ^ n - 1 : F[X]) =
        (∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val)) *
          (∏ l ∈ basicDualZeroLeaders n α L D, minpoly F (α ^ l.val)) ∧
      (∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val)) *
        (∏ l ∈ basicDualZeroLeaders n α L D, minpoly F (α ^ l.val)) =
        (parityCheckPoly n C).reciprocal * (parityCheckPoly n D).reciprocal := by
  obtain ⟨hdisj, hunion⟩ := (thm_lcpofcycliccodes_leaders hα hL hC hD).mp hlcp
  have hprod :
      (X ^ n - 1 : F[X]) =
        (∏ l ∈ basicDualZeroLeaders n α L C, minpoly F (α ^ l.val)) *
          (∏ l ∈ basicDualZeroLeaders n α L D, minpoly F (α ^ l.val)) := by
    conv_lhs => rw [eq_factor_transversal hα hL, ← hunion, Finset.prod_union hdisj]
  refine ⟨hprod, ?_⟩
  rw [reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hC,
    reciprocal_parityCheckPoly_eq_prod_minpoly hα hL hD]

/-- **Remark (Section `\ref{LCP}`, basic dual zero product form)**: verbatim counterpart of
`remark_lcp_parityCheckPoly_reciprocal_leaders` indexed by `basicDualZero n α L C` and
`basicDualZero n α L D`. -/
theorem remark_lcp_parityCheckPoly_reciprocal_basicDualZero {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    (hlcp : Submodule.IsLCP C D) :
    (X ^ n - 1 : F[X]) =
        (∏ z ∈ basicDualZero n α L C, minpoly F z) *
          (∏ z ∈ basicDualZero n α L D, minpoly F z) ∧
      (∏ z ∈ basicDualZero n α L C, minpoly F z) *
        (∏ z ∈ basicDualZero n α L D, minpoly F z) =
        (parityCheckPoly n C).reciprocal * (parityCheckPoly n D).reciprocal := by
  rw [prod_minpoly_basicDualZero hα L C, prod_minpoly_basicDualZero hα L D]
  exact remark_lcp_parityCheckPoly_reciprocal_leaders hα hL hC hD hlcp

/-- For cyclic codes `C` and `D` of length `n` (`n ≠ 0`, `gcd(n, q) = 1`) with
`BZ(C^⊥) ∩ BZ(D^⊥) = T₁`, the reciprocal of the parity-check polynomial of `C ⊓ D` equals
`∏ z ∈ T₁, minpoly F z`. -/
theorem reciprocal_parityCheckPoly_inf_eq_prod_minpoly [DecidableEq E] {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    {T₁ : Finset E} (hT₁ : basicDualZero n α L C ∩ basicDualZero n α L D = T₁) :
    (parityCheckPoly n (C ⊓ D)).reciprocal = ∏ z ∈ T₁, minpoly F z := by
  rw [reciprocal_parityCheckPoly_eq_prod_minpoly hα hL (isCyclicCode_inf hC hD),
    ← prod_minpoly_basicDualZero hα L (C ⊓ D), lemma_bzint hα hL hC hD, hT₁]

/-- **Unnumbered $\ell$-intersection theorem (Section `\ref{LCP}`, `main.tex:401-405`, leader
form)**: for cyclic codes `C` and `D` of arbitrary length `n` (`n ≠ 0`, `gcd(n, q) = 1`),
`Module.finrank F ↥(C ⊓ D)` equals the sum of `(ZMod.cyclotomicCoset n (Fintype.card F) l).card`
over `basicDualZeroLeaders n α L C ∩ basicDualZeroLeaders n α L D`. -/
theorem thm_ell_intersection_leaders {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D) :
    Module.finrank F ↥(C ⊓ D) =
      ∑ l ∈ basicDualZeroLeaders n α L C ∩ basicDualZeroLeaders n α L D,
        (ZMod.cyclotomicCoset n (Fintype.card F) l).card :=
  finrank_inf_eq_sum_card hα hL hC hD

/-- **Unnumbered $\ell$-intersection theorem (`main.tex:401-405`, minimal-polynomial degree
form)**: for cyclic codes `C` and `D` of arbitrary length `n` (`n ≠ 0`, `gcd(n, q) = 1`), if
`BZ(C^⊥) ∩ BZ(D^⊥) = T₁`, then `Module.finrank F ↥(C ⊓ D) = ∑ z ∈ T₁, (minpoly F z).natDegree`. -/
theorem thm_ell_intersection_natDegree [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    {T₁ : Finset E} (hT₁ : basicDualZero n α L C ∩ basicDualZero n α L D = T₁) :
    Module.finrank F ↥(C ⊓ D) = ∑ z ∈ T₁, (minpoly F z).natDegree := by
  have hinf := isCyclicCode_inf hC hD
  have hT₁_sub : T₁ ⊆ cosetLeaderRoots α L := by
    rw [← hT₁]
    exact Finset.inter_subset_left.trans (basicDualZero_subset_cosetLeaderRoots α L C)
  have hmon : ∀ z ∈ T₁, (minpoly F z).Monic := fun z hz ↦ by
    obtain ⟨l, _, rfl⟩ := mem_cosetLeaderRoots_iff.mp (hT₁_sub hz)
    exact minpoly_pow_monic hα l
  rw [finrank_eq_natDegree_reciprocal_parityCheckPoly hinf,
    reciprocal_parityCheckPoly_inf_eq_prod_minpoly hα hL hC hD hT₁,
    natDegree_prod_of_monic _ _ hmon]

omit [Fintype F] in
private lemma basicDualZeroLeaders_inter_eq_filter [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (L : Finset (ZMod n)) (C D : LinearCode F (Fin n))
    {T₁ : Finset E} (hT₁ : basicDualZero n α L C ∩ basicDualZero n α L D = T₁) :
    let _ := Classical.decPred (fun l : ZMod n ↦ α ^ l.val ∈ T₁)
    basicDualZeroLeaders n α L C ∩ basicDualZeroLeaders n α L D =
      L.filter (fun l ↦ α ^ l.val ∈ T₁) := by
  intro d_inst
  have mem_bz_iff : ∀ (K : LinearCode F (Fin n)) {l : ZMod n}, l ∈ L →
      (l ∈ basicDualZeroLeaders n α L K ↔ α ^ l.val ∈ basicDualZero n α L K) := by
    intro K l _
    refine ⟨fun hl ↦ mem_basicDualZero_iff.mpr ⟨l, hl, rfl⟩, fun hz ↦ ?_⟩
    obtain ⟨l', hl', heq⟩ := mem_basicDualZero_iff.mp hz
    exact pow_val_injective hα heq ▸ hl'
  ext l
  rw [Finset.mem_inter, Finset.mem_filter, ← hT₁, Finset.mem_inter]
  constructor
  · rintro ⟨hlC, hlD⟩
    have hlL : l ∈ L := (mem_basicDualZeroLeaders_iff.mp hlC).1
    exact ⟨hlL, (mem_bz_iff C hlL).mp hlC, (mem_bz_iff D hlL).mp hlD⟩
  · rintro ⟨hlL, hzC, hzD⟩
    exact ⟨(mem_bz_iff C hlL).mpr hzC, (mem_bz_iff D hlL).mpr hzD⟩

/-- **Unnumbered $\ell$-intersection theorem (Section `\ref{LCP}`, `main.tex:401-405`)**: for
cyclic codes `C` and `D` of arbitrary length `n` (`n ≠ 0`, `gcd(n, q) = 1`), if
`BZ(C^⊥) ∩ BZ(D^⊥) = T₁`, then `T₁ ⊆ cosetLeaderRoots α L` and `Module.finrank F ↥(C ⊓ D)` equals
the sum of `(ZMod.cyclotomicCoset n (Fintype.card F) l).card` over all `l ∈ L` with
`α ^ l.val ∈ T₁`. -/
theorem thm_ell_intersection [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    {T₁ : Finset E} (hT₁ : basicDualZero n α L C ∩ basicDualZero n α L D = T₁) :
    T₁ ⊆ cosetLeaderRoots α L ∧
      Module.finrank F ↥(C ⊓ D) =
        ∑ l ∈ (let _ := Classical.decPred (fun l : ZMod n ↦ α ^ l.val ∈ T₁);
          L.filter (fun l ↦ α ^ l.val ∈ T₁)),
          (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
  refine ⟨?_, ?_⟩
  · rw [← hT₁]
    exact Finset.inter_subset_left.trans (basicDualZero_subset_cosetLeaderRoots α L C)
  · rw [thm_ell_intersection_leaders hα hL hC hD,
      basicDualZeroLeaders_inter_eq_filter hα L C D hT₁]

/-- **Unnumbered $\ell$-intersection theorem (`main.tex:401-405`, explicit leader-subset `L₁`
form)**: if `L₁ ⊆ L` has root image `cosetLeaderRoots α L₁ = T₁` matching
`BZ(C^⊥) ∩ BZ(D^⊥) = T₁`, then `T₁ ⊆ cosetLeaderRoots α L` and
`Module.finrank F ↥(C ⊓ D) = ∑ l ∈ L₁, (ZMod.cyclotomicCoset n (Fintype.card F) l).card`. -/
theorem thm_ell_intersection_subset [DecidableEq E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) {L L₁ : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) (hL₁ : L₁ ⊆ L)
    {C D : LinearCode F (Fin n)} (hC : IsCyclicCode C) (hD : IsCyclicCode D)
    {T₁ : Finset E} (hT₁ : cosetLeaderRoots α L₁ = T₁)
    (hBZ : basicDualZero n α L C ∩ basicDualZero n α L D = T₁) :
    T₁ ⊆ cosetLeaderRoots α L ∧
      Module.finrank F ↥(C ⊓ D) =
        ∑ l ∈ L₁, (ZMod.cyclotomicCoset n (Fintype.card F) l).card := by
  have hmain := thm_ell_intersection hα hL hC hD hBZ
  have hL₁_eq :
      L₁ = (let _ := Classical.decPred (fun l : ZMod n ↦ α ^ l.val ∈ T₁);
        L.filter (fun l ↦ α ^ l.val ∈ T₁)) := by
    let _ := Classical.decPred (fun l : ZMod n ↦ α ^ l.val ∈ T₁)
    ext l
    rw [Finset.mem_filter, ← hT₁, mem_cosetLeaderRoots_iff]
    refine ⟨fun hl ↦ ⟨hL₁ hl, l, hl, rfl⟩, ?_⟩
    rintro ⟨_, l', hl', heq⟩
    exact pow_val_injective hα heq ▸ hl'
  exact ⟨hmain.1, hL₁_eq ▸ hmain.2⟩

end SectionFiveCyclicResults

end Papers.arxiv_2304_12229
