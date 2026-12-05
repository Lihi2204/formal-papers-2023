module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Semigroups
   of transformations whose characters belong to a given semigroup", arXiv:2310.19414,
   https://arxiv.org/abs/2310.19414. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19414.Basic

/-!
# Errata and Sharp Repairs for `arxiv-2310.19414`

Compiled-source statement discrepancies in `main.tex`
(`arXiv:2310.19414`), together with counterexamples on the paper's carriers and sharp repaired
theorems.

1. **Section 3 (`\label{block-lemma}`, lines 395–397)**: states that $f \in T(X)$ lies in
   $T_{\mathbb{S}(I)}(X, \mathcal{P})$ iff there exists a unique indexed family
   $B(f, I) = \{f_{\upharpoonright X_i} : i \in I\}$ of block mappings induced by $f$.
   The backward implication characterizes $T(X, \mathcal{P})$ rather than
   $T_{\mathbb{S}(I)}(X, \mathcal{P})$, and fails whenever $\mathbb{S}(I) \subsetneq T(I)$, even
   when $\mathbb{S}(I) = \{\mathrm{id}_I\}$ is a subgroup of $\mathrm{Sym}(I)$ and $f$ is
   bijective (`erratum_blockLemma_counterexample`). The sharp repair requires additionally that
   the induced index map lies in $\mathbb{S}(I)$ (`erratum_blockLemma_repaired_charSubsemigroup`).
2. **Section 4 (opening paragraph, line 505)**: states that
   $U(T_{\mathbb{S}(I)}(X, \mathcal{P})) = T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$
   when $\mathrm{id}_I \in \mathbb{S}(I)$. On infinite index sets $I$, a bijective transformation
   in $T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$ can have a character whose
   inverse does not belong to $\mathbb{S}(I)$ (`erratum_units_intersection_counterexample`). The
   sharp characterization requires $\chi^{(f)} \in U(\mathbb{S}(I))$ (`erratum_units_repaired`),
   and equality with $T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$ holds whenever
   $\mathbb{S}(I)$ contains the inverses of its bijective elements—in particular whenever $I$ is
   finite (`erratum_units_intersection_of_inverse_closed`, `erratum_units_intersection_of_finite`).

## Main declarations

- `erratum_blockLemma_counterexample`: counterexample to the backward implication of the
  block-mapping characterization on `Fin 2` with $\mathbb{S}(I) = \{\mathrm{id}_I\}$ and a swap.
- `erratum_blockLemma_repaired_equivPreserving`: characterization of $T(X, \mathcal{P})$
  via unique induced block-mapping families.
- `Papers.arxiv_2310_19414.erratum_blockLemma_repaired_charSubsemigroup`: sharp characterization of
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ via unique induced block-mapping families whose index map
  lies in $\mathbb{S}(I)$.
- `erratum_units_intersection_counterexample`: counterexample on $\mathbb{Z}$ showing
  $U(T_{\mathbb{S}(I)}(X, \mathcal{P})) \subsetneq T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap
  S(X, \mathcal{P})$.
- `Papers.arxiv_2310_19414.erratum_units_repaired`: sharp characterization of units in
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ via $U(\mathbb{S}(I))$.
- `Papers.arxiv_2310_19414.erratum_units_intersection_of_inverse_closed`: recovery of
  $U(T_{\mathbb{S}(I)}(X, \mathcal{P})) = T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$
  when $\mathbb{S}(I)$ contains the inverses of its bijective elements.
- `Papers.arxiv_2310_19414.erratum_units_intersection_of_finite`: specialization of
  `Papers.arxiv_2310_19414.erratum_units_intersection_of_inverse_closed` when `I` is finite.

## Source correspondence

- `main.tex`:
  - Section 3, Lemma `\label{block-lemma}` (lines 395–397):
    `erratum_blockLemma_counterexample`, `erratum_blockLemma_repaired_equivPreserving`,
    `erratum_blockLemma_repaired_charSubsemigroup`
  - Section 4, opening paragraph (line 505):
    `erratum_units_intersection_counterexample`, `erratum_units_repaired`,
    `erratum_units_intersection_of_inverse_closed`, `erratum_units_intersection_of_finite`
-/

@[expose] public section

namespace Papers.arxiv_2310_19414

open Semigroup

section BlockMappingErratum

/-- Counterexample on `Fin 2` showing that inducing a unique indexed family of block mappings
does not imply membership in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ for proper subsemigroups
$\mathbb{S}(I) \subsetneq T(I)$, even when $\mathrm{id}_I \in \mathbb{S}(I)$ and $f$ is
bijective. -/
theorem erratum_blockLemma_counterexample :
    ∃ (P : Fin 2 → Set (Fin 2)) (hs : IndexedPartition P)
      (S : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ) (f : (Function.End (Fin 2))ᵐᵒᵖ),
      (1 : (Function.End (Fin 2))ᵐᵒᵖ) ∈ S ∧ Function.Bijective f.unop ∧
        (∃! B : ∀ i : Fin 2, Σ j : Fin 2, P i → P j, IsInducedBlockFamily hs f.unop B) ∧
        f ∉ charSubsemigroupEnd hs S := by
  let P : Fin 2 → Set (Fin 2) := fun i ↦ {i}
  let hs : IndexedPartition P :=
    { eq_of_mem := fun h1 h2 ↦ h1.symm.trans h2
      some := id
      some_mem := fun _ ↦ rfl
      index := id
      mem_index := fun _ ↦ rfl }
  let S : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ :=
    (⊥ : Submonoid (Function.End (Fin 2))ᵐᵒᵖ).toSubsemigroup
  let f : (Function.End (Fin 2))ᵐᵒᵖ := MulOpposite.op ⇑(Equiv.swap (0 : Fin 2) 1)
  have hf : f ∈ equivPreserving hs.setoid :=
    (mem_equivPreserving_setoid_iff hs).mpr fun i ↦ ⟨f.unop i, by
      rintro _ ⟨x, hx, rfl⟩; exact congrArg f.unop hx⟩
  refine ⟨P, hs, S, f, (⊥ : Submonoid (Function.End (Fin 2))ᵐᵒᵖ).one_mem,
    (Equiv.swap (0 : Fin 2) 1).bijective,
    (mem_equivPreserving_iff_existsUnique_blockFamily hs).mp hf, fun hmem ↦ ?_⟩
  obtain ⟨h, hfS⟩ := mem_charSubsemigroupEnd_iff.mp hmem
  have h01 := congrArg (fun γ : (Function.End (Fin 2))ᵐᵒᵖ ↦ γ.unop 0)
    (Submonoid.mem_bot.mp hfS : partitionChar hs ⟨f, h⟩ = 1)
  rw [partitionChar_apply, equivPreservingFun_def] at h01
  change (1 : Fin 2) = 0 at h01
  exact absurd h01 (by decide)

/-- Block-mapping characterization of $T(X, \mathcal{P})$: $f \in (\mathrm{End}(X))^{\mathrm{op}}$
lies in $T(X, \mathcal{P})$ iff it induces a unique indexed family of block mappings. -/
theorem erratum_blockLemma_repaired_equivPreserving {X I : Type*} {P : I → Set X}
    (hs : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ equivPreserving hs.setoid ↔
      ∃! B : ∀ i : I, Σ j : I, P i → P j, IsInducedBlockFamily hs f.unop B :=
  mem_equivPreserving_iff_existsUnique_blockFamily hs

/-- Sharp characterization of $T_{\mathbb{S}(I)}(X, \mathcal{P})$ via block mappings:
$f \in (\mathrm{End}(X))^{\mathrm{op}}$ belongs to $T_{\mathbb{S}(I)}(X, \mathcal{P})$ iff it
induces a unique indexed family of block mappings whose induced index map belongs to
$\mathbb{S}(I)$. -/
theorem erratum_blockLemma_repaired_charSubsemigroup {X I : Type*} {P : I → Set X}
    (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ charSubsemigroupEnd hs S ↔
      ∃! B : ∀ i : I, Σ j : I, P i → P j,
        IsInducedBlockFamily hs f.unop B ∧ MulOpposite.op (fun i ↦ (B i).1) ∈ S :=
  mem_charSubsemigroupEnd_iff_existsUnique_blockFamily_and_mem hs S

end BlockMappingErratum

section UnitsIntersectionErratum

/-- Counterexample on $\mathbb{Z}$ with $\mathbb{S}(\mathbb{Z}) = \{n \mapsto n + k \mid k \in
\mathbb{N}\}$ showing that $U(T_{\mathbb{S}(I)}(X, \mathcal{P}))$ can be strictly smaller than
$T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$. -/
theorem erratum_units_intersection_counterexample :
    ∃ (P : ℤ → Set ℤ) (hs : IndexedPartition P) (S : Submonoid (Function.End ℤ)ᵐᵒᵖ)
      (f : charSubmonoid hs S), IsUnit f.1 ∧ ¬ IsUnit f :=
  exists_isUnit_equivPreserving_not_isUnit_charSubmonoid

/-- Sharp characterization of units in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when $\mathbb{S}(I)$
is a submonoid: $f \in U(T_{\mathbb{S}(I)}(X, \mathcal{P}))$ iff $f \in S(X, \mathcal{P})$ and
$\chi^{(f)} \in U(\mathbb{S}(I))$. -/
theorem erratum_units_repaired {X I : Type*} {P : I → Set X} {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f : charSubmonoid hs S} :
    IsUnit f ↔ IsUnit f.1 ∧ IsUnit (charMonoidHom hs S f) :=
  isUnit_charSubmonoid_iff

/-- When every bijective element of the submonoid $\mathbb{S}(I)$ has its inverse in
$\mathbb{S}(I)$, the unit group $U(T_{\mathbb{S}(I)}(X, \mathcal{P}))$ coincides with
$T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$. -/
theorem erratum_units_intersection_of_inverse_closed {X I : Type*} {P : I → Set X}
    {hs : IndexedPartition P} {S : Submonoid (Function.End I)ᵐᵒᵖ}
    (hinv : ∀ α ∈ S, Function.Bijective α.unop → ∃ β ∈ S, α * β = 1 ∧ β * α = 1)
    {f : charSubmonoid hs S} :
    IsUnit f ↔ IsUnit f.1 := by
  refine ⟨fun hf ↦ (isUnit_charSubmonoid_iff.mp hf).1, fun hf₁ ↦ ?_⟩
  have hbij : Function.Bijective (partitionChar hs f.1).unop :=
    ((isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char hs).mp hf₁).2
  obtain ⟨β, hβ, hmul₁, hmul₂⟩ := hinv (partitionChar hs f.1) f.2 hbij
  refine isUnit_charSubmonoid_iff.mpr ⟨hf₁, ⟨{
    val := charMonoidHom hs S f
    inv := ⟨β, hβ⟩
    val_inv := Subtype.ext hmul₁
    inv_val := Subtype.ext hmul₂ }, rfl⟩⟩

/-- When the index type `I` is finite, every bijective element of a submonoid $\mathbb{S}(I)$ has
its inverse in $\mathbb{S}(I)$ (as a power), so $U(T_{\mathbb{S}(I)}(X, \mathcal{P})) =
T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$. -/
theorem erratum_units_intersection_of_finite {X I : Type*} [Finite I] {P : I → Set X}
    {hs : IndexedPartition P} {S : Submonoid (Function.End I)ᵐᵒᵖ} {f : charSubmonoid hs S} :
    IsUnit f ↔ IsUnit f.1 := by
  refine erratum_units_intersection_of_inverse_closed (fun α hα hbij ↦ ?_)
  have : Finite (Function.End I)ᵐᵒᵖ :=
    Finite.of_equiv (I → I) (MulOpposite.opEquiv (α := Function.End I))
  have : Finite ((Function.End I)ᵐᵒᵖ)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  obtain ⟨u, hu⟩ := isUnit_endOp_iff_bijective.mpr hbij
  have hαu : (u : (Function.End I)ᵐᵒᵖ) = α := by rw [hu, MulOpposite.op_unop]
  have hn : 0 < orderOf u := orderOf_pos u
  have hpow : (u : (Function.End I)ᵐᵒᵖ) ^ orderOf u = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  refine ⟨α ^ (orderOf u - 1), S.pow_mem hα _, ?_, ?_⟩
  · rw [← hαu, ← pow_succ', Nat.sub_add_cancel hn, hpow]
  · rw [← hαu, ← pow_succ, Nat.sub_add_cancel hn, hpow]

end UnitsIntersectionErratum

end Papers.arxiv_2310_19414
