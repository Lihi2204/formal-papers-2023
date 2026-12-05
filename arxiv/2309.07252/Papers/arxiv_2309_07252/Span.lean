module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dagur Asgeirsson, "Towards solid abelian groups: A formal proof of Nöbeling's theorem",
arXiv:2309.07252, https://arxiv.org/abs/2309.07252 (published in 15th International Conference on
Interactive Theorem Proving (ITP 2024), DOI: 10.4230/LIPIcs.ITP.2024.6). Original paper copyright
(c) 2023 Dagur Asgeirsson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Category.Profinite.Nobeling.Span
public import Papers.arxiv_2309_07252.Preliminaries

import Mathlib.Topology.Category.Profinite.CofilteredLimit

/-!
# Notation, Generalities, and Spanning of Good Products

This module formalizes Subsections 4.1 (`\ref{sec:notation_and_generalities}`) and 4.2
(`\ref{subsec_span}`) of `nobeling.tex` (`arXiv:2309.07252`),
establishing the basic evaluation, factorization, and monotonicity lemmas for strictly decreasing
products of coordinate indicators $e_{S, i}$ on subsets $S \subseteq \prod_{i \in I} \{0, 1\}$,
the representation of any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$ as a cofiltered
limit of its finite-coordinate projections $S_J$, and the proof that the evaluations of
$E(S)$ span $C(S, \mathbb{Z}) \cong \mathrm{LocallyConstant}\; S\; \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2309_07252.products_eval_eq`: Lemma `\label{Products.eval_eq}` — pointwise
  $0/1$ evaluation formula for $\mathrm{ev}_S(p)(x)$.
- `Papers.arxiv_2309_07252.products_eval_fac_prop`: Lemma `\label{Products.evalFacProp}` —
  $\pi_J^*(\mathrm{ev}_{S_J}(p)) = \mathrm{ev}_S(p)$ whenever all entries of $p$ lie in $J$.
- `Papers.arxiv_2309_07252.mem_of_isGood_proj`: Remark `\label{rem:prop_of_isGood}` — every
  entry of $p \in E(S_J)$ lies in $J$.
- `Papers.arxiv_2309_07252.goodProducts_mono_ord`: Lemma `\label{good_mono}` — monotonicity
  $E(S_{\mu'}) \subseteq E(S_\mu)$ for $\mu' \le \mu$.
- `Papers.arxiv_2309_07252.products_wellOrdered`: Lemma `\label{P_well_ordered}` — the
  lexicographically ordered type `Profinite.NobelingProof.Products I` is well-ordered whenever
  $I$ is well-ordered.
- `Papers.arxiv_2309_07252.goodProducts_span_of_products_span`:
  Lemma `\label{GoodProducts.span_iff_products}` — if $\mathrm{ev}_S(P)$ spans
  `LocallyConstant S ℤ`, then $\mathrm{ev}_S(E(S))$ spans `LocallyConstant S ℤ`.
- `Papers.arxiv_2309_07252.closedSubsetHomeomorphLimit`: Lemma `\label{limit}` — any closed
  subset $S \subseteq \prod_{i \in I} \{0, 1\}$ is homeomorphic to the cofiltered limit of its
  finite projections $J \mapsto S_J$.
- `Papers.arxiv_2309_07252.goodProducts_span_fin`: Lemma `\label{GoodProducts.spanFin}` — for
  every finite subset $J \subseteq I$, $\mathrm{ev}_{S_J}(E(S_J))$ spans
  `LocallyConstant S_J ℤ`.
- `Papers.arxiv_2309_07252.products_span_closed`,
  `Papers.arxiv_2309_07252.goodProducts_span_closed`,
  `Papers.arxiv_2309_07252.goodProducts_span_continuousMap_closed`: spanning of
  `LocallyConstant S ℤ` and $C(S, \mathbb{Z})$ by $\mathrm{ev}_S(P)$ and $\mathrm{ev}_S(E(S))$
  for any closed $S \subseteq \prod_{i \in I} \{0, 1\}$.

## Source correspondence

All references are to `nobeling.tex` (`arXiv:2309.07252`):
- Section 4.1 (`\label{sec:notation_and_generalities}`, lines 327–396):
  - Lemma `\label{Products.eval_eq}`: `products_eval_eq`.
  - Lemma `\label{Products.evalFacProp}`: `products_eval_fac_prop`.
  - Remark `\label{rem:prop_of_isGood}`: `mem_of_isGood_proj`.
  - Lemma `\label{good_mono}`: `goodProducts_mono_ord`.
- Section 4.2 (`\label{subsec_span}`, lines 397–463):
  - Lemma `\label{P_well_ordered}`: `products_wellOrdered`.
  - Lemma `\label{GoodProducts.span_iff_products}`: `goodProducts_span_of_products_span`.
  - Lemma `\label{limit}`: `closedSubsetHomeomorphLimit`.
  - Lemma `\label{GoodProducts.spanFin}`: `goodProducts_span_fin`.
  - Unlabelled Lemma (lines 458–463) and Section 4.2 spanning conclusion:
    `products_span_closed`, `goodProducts_span_closed`,
    `goodProducts_span_continuousMap_closed`.
-/

@[expose] public section

open CategoryTheory Limits Profinite.NobelingProof

namespace Papers.arxiv_2309_07252

universe u

section Generalities

variable {I : Type u} (S : Set (I → Bool)) [LinearOrder I]

/-- For $p \in P$ and $x \in S$, $\mathrm{ev}_S(p)(x)$ equals $1$ if $x_i = \mathrm{true}$ for
all $i \in p$, and $0$ otherwise. -/
theorem products_eval_eq (p : Products I) (x : S) :
    p.eval S x = if ∀ i ∈ p.val, x.val i = true then 1 else 0 :=
  Products.eval_eq S p x

/-- If $J \subseteq I$ and every entry of $p \in P$ belongs to $J$, then pulling back
$\mathrm{ev}_{S_J}(p)$ along the projection $\pi_J : S \to S_J$ equals $\mathrm{ev}_S(p)$. -/
theorem products_eval_fac_prop (J : Set I) [∀ i, Decidable (i ∈ J)] {p : Products I}
    (hp : ∀ i ∈ p.val, i ∈ J) :
    LocallyConstant.comapₗ ℤ ⟨ProjRestrict S (· ∈ J), continuous_projRestrict S (· ∈ J)⟩
      (p.eval (π S (· ∈ J))) = p.eval S := by
  ext x
  exact congrFun (Products.evalFacProp S (· ∈ J) hp) x

/-- If $p \in E(S_J)$ is a good product for $S_J = \pi_J(S)$, then every entry of $p$ belongs
to $J$. -/
theorem mem_of_isGood_proj (J : Set I) [∀ i, Decidable (i ∈ J)] {p : Products I}
    (hp : p ∈ GoodProducts (π S (· ∈ J))) : ∀ i ∈ p.val, i ∈ J :=
  Products.prop_of_isGood S (· ∈ J) hp

/-- For ordinals $\mu' \le \mu$ (in particular $\mu' < \mu$), $E(S_{\mu'}) \subseteq E(S_\mu)$. -/
theorem goodProducts_mono_ord [WellFoundedLT I] {μ' μ : Ordinal.{u}} (h : μ' ≤ μ) :
    GoodProducts (π S (ord I · < μ')) ⊆ GoodProducts (π S (ord I · < μ)) :=
  fun _ hp ↦ Products.isGood_mono S h hp

end Generalities

section Span

variable {I : Type u} [LinearOrder I]

/-- When $I$ is well-ordered, the set $P$ of finite strictly decreasing sequences in $I$ with
the lexicographic order is well-ordered. -/
theorem products_wellOrdered [WellFoundedLT I] : IsWellOrder (Products I) (· < ·) :=
  inferInstance

/-- If $\mathrm{ev}_S(P)$ spans $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$, then
$\mathrm{ev}_S(E(S))$ spans $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$. -/
theorem goodProducts_span_of_products_span (S : Set (I → Bool)) [WellFoundedLT I]
    (h : ⊤ ≤ Submodule.span ℤ (Set.range (Products.eval S))) :
    ⊤ ≤ Submodule.span ℤ (Set.range (GoodProducts.eval S)) :=
  (GoodProducts.span_iff_products S).mpr h

/-- A closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$ is homeomorphic to the cofiltered
limit of the contravariant functor $J \mapsto S_J$ on finite subsets of $I$. -/
noncomputable def closedSubsetHomeomorphLimit {S : Set (I → Bool)}
    [∀ (J : Finset I) (i : I), Decidable (i ∈ J)] (hS : IsClosed S) :
    S ≃ₜ (Profinite.limitCone.{u, u} (spanFunctor hS.isCompact)).pt :=
  let e : (spanCone hS.isCompact).pt ≅
      (Profinite.limitCone.{u, u} (spanFunctor hS.isCompact)).pt :=
    (spanCone_isLimit hS.isCompact).conePointUniqueUpToIso (Profinite.limitConeIsLimit _)
  CompHausLike.homeoOfIso e

/-- For every finite subset $J \subseteq I$, the evaluations of good products $E(S_J)$ span
$\mathrm{LocallyConstant}\; S_J\; \mathbb{Z}$. -/
theorem goodProducts_span_fin (S : Set (I → Bool)) [WellFoundedLT I] (J : Finset I) :
    ⊤ ≤ Submodule.span ℤ (Set.range (GoodProducts.eval (π S (· ∈ J)))) :=
  GoodProducts.spanFin S J

/-- For any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the evaluations of all
strictly decreasing products $P$ span $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$. -/
theorem products_span_closed (S : Set (I → Bool)) [WellFoundedLT I] (hS : IsClosed S) :
    ⊤ ≤ Submodule.span ℤ (Set.range (Products.eval S)) :=
  (GoodProducts.span_iff_products S).mp (GoodProducts.span S hS)

/-- For any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the evaluations of good
products $E(S)$ span $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$. -/
theorem goodProducts_span_closed (S : Set (I → Bool)) [WellFoundedLT I] (hS : IsClosed S) :
    ⊤ ≤ Submodule.span ℤ (Set.range (GoodProducts.eval S)) :=
  GoodProducts.span S hS

/-- For any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the images of the good
products $E(S)$ under the identification $\mathrm{LocallyConstant}\; S\; \mathbb{Z} \simeq
C(S, \mathbb{Z})$ span $C(S, \mathbb{Z})$. -/
theorem goodProducts_span_continuousMap_closed (S : Set (I → Bool)) [WellFoundedLT I]
    (hS : IsClosed S) :
    ⊤ ≤ Submodule.span ℤ
      (Set.range ((continuousMapIntLinearEquiv S).symm ∘ GoodProducts.eval S)) := by
  intro f _
  have hf : continuousMapIntLinearEquiv S f ∈
      Submodule.span ℤ (Set.range (GoodProducts.eval S)) :=
    GoodProducts.span S hS Submodule.mem_top
  have hmap := Submodule.apply_mem_span_image_of_mem_span
    ((continuousMapIntLinearEquiv S).symm : LocallyConstant S ℤ →ₗ[ℤ] C(S, ℤ)) hf
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hmap
  simpa only [← Set.range_comp] using hmap

end Span

end Papers.arxiv_2309_07252
