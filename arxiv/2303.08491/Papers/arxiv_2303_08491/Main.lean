module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.UltrafilterRemainder
public import Papers.arxiv_2303_08491.NonSurjectivity

/-!
# Subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ and Decreasing Chains

This module completes the formalization of Klaas Pieter Hart, *Many subalgebras of
$\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`, Abstract lines 49--58 and Introduction
lines 71--110), constructing the continuum-indexed family $\{\mathcal{B}_X : X \subseteq
\mathfrak{c}\}$ of subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ via Stone duality and
deriving all introduction corollaries:

1. **Continuous surjections from $\omega^*$ onto $K_\emptyset$ and all $K_X$**:
   `doubleArrowSurjectionFromNatRemainder` maps the free-ultrafilter remainder
   `{U : Ultrafilter ℕ // U.IsFree}` continuously and surjectively onto `FamilySpace ∅`, and
   composing with `familyQuotientMap` yields continuous surjections
   `familySurjectionFromNatRemainder X` onto every `FamilySpace X` with commuting triangles
   `familyQuotientMap_comp_familySurjection`.
2. **Stone dual embeddings and subalgebras $\mathcal{B}_X$**: pulling clopen sets back along
   `familySurjectionFromNatRemainder X` and applying `(Order.Ideal.finiteQuotientOrderIsoClopens
   ℕ).symm` gives injective bounded lattice homomorphisms `clopensToFiniteQuotient X` into
   `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`. Their ranges form nontrivial Boolean subalgebras
   `pwModFinSubalgebra X` ($\mathcal{B}_X \cong \mathrm{Clopen}(K_X)$ via
   `clopensIsoPwModFinSubalgebra`), satisfying $X \subseteq Y \implies \mathcal{B}_Y \le
   \mathcal{B}_X$ (`pwModFinSubalgebra_antitone`) and $X \not\subseteq Y \implies$
   $\mathcal{B}_Y$ is not embeddable into $\mathcal{B}_X$
   (`not_exists_injective_boundedLatticeHom_pwModFinSubalgebra`).
3. **Headline theorem, decreasing chains, and separation witness**:
   `exists_subalgebra_family_pwModFin` realizes the full family
   $\{\mathcal{B}_X : X \subseteq \mathfrak{c}\}$;
   `exists_decreasing_nat_chain_pwModFin`, `exists_decreasing_continuum_chain_pwModFin`, and
   `exists_decreasing_real_chain_pwModFin` extract strictly decreasing non-embeddable chains of
   order types $\omega$, $\mathfrak{c}$, and $\mathbb{R}$; and
   `pwModFinSubalgebra_empty_singleton_witness` witnesses positive inclusion and negative
   non-embeddability between $\emptyset$ and $\{\alpha\}$.

## Main declarations

- `Papers.arxiv_2303_08491.exists_continuous_surjective_ultrafilterRemainder_doubleArrow`,
  `Papers.arxiv_2303_08491.doubleArrowSurjectionFromNatRemainder`,
  `Papers.arxiv_2303_08491.doubleArrowSurjectionFromNatRemainder_spec`,
  `Papers.arxiv_2303_08491.familySurjectionFromNatRemainder`,
  `Papers.arxiv_2303_08491.familySurjectionFromNatRemainder_surjective`,
  `Papers.arxiv_2303_08491.familyQuotientMap_comp_familySurjection`.
- `Papers.arxiv_2303_08491.clopensToFiniteQuotient`,
  `Papers.arxiv_2303_08491.clopensToFiniteQuotient_injective`,
  `Papers.arxiv_2303_08491.clopensToFiniteQuotient_factor`,
  `Papers.arxiv_2303_08491.pwModFinSubalgebra`,
  `Papers.arxiv_2303_08491.nontrivial_pwModFinSubalgebra`,
  `Papers.arxiv_2303_08491.bot_lt_pwModFinSubalgebra`,
  `Papers.arxiv_2303_08491.pwModFinSubalgebra_antitone`,
  `Papers.arxiv_2303_08491.clopensIsoPwModFinSubalgebra`,
  `Papers.arxiv_2303_08491.not_exists_injective_boundedLatticeHom_pwModFinSubalgebra`,
  `Papers.arxiv_2303_08491.exists_injective_boundedLatticeHom_pwModFinSubalgebra_iff`.
- `Papers.arxiv_2303_08491.exists_subalgebra_family_pwModFin`,
  `Papers.arxiv_2303_08491.exists_decreasing_chain_pwModFin_of_card_le`,
  `Papers.arxiv_2303_08491.exists_decreasing_nat_chain_pwModFin`,
  `Papers.arxiv_2303_08491.exists_decreasing_continuum_chain_pwModFin`,
  `Papers.arxiv_2303_08491.exists_decreasing_real_chain_pwModFin`,
  `Papers.arxiv_2303_08491.pwModFinSubalgebra_empty_singleton_witness`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Abstract (lines 49--58) and Introduction (lines 85--90):
    `pwModFinSubalgebra`, `pwModFinSubalgebra_antitone`,
    `not_exists_injective_boundedLatticeHom_pwModFinSubalgebra`,
    `exists_injective_boundedLatticeHom_pwModFinSubalgebra_iff`,
    `exists_subalgebra_family_pwModFin`.
  - Introduction (lines 73--83, MathOverflow question):
    `exists_decreasing_nat_chain_pwModFin`.
  - Introduction (lines 91--93, chains of length $\mathfrak{c}$ and order type $\mathbb{R}$):
    `exists_decreasing_continuum_chain_pwModFin`, `exists_decreasing_real_chain_pwModFin`.
  - Introduction (lines 95--110, Stone duality and commuting surjections from $\omega^*$):
    `doubleArrowSurjectionFromNatRemainder`, `familySurjectionFromNatRemainder`,
    `familyQuotientMap_comp_familySurjection`, `clopensToFiniteQuotient`,
    `clopensToFiniteQuotient_injective`, `clopensToFiniteQuotient_factor`,
    `clopensIsoPwModFinSubalgebra`.
  - Section 2 (lines 169--170, $\mathbb{A}$ as a continuous image of $\omega^*$):
    `exists_continuous_surjective_ultrafilterRemainder_doubleArrow`.
-/

public section

namespace Papers.arxiv_2303_08491

open Function Set TopologicalSpace Topology
open scoped Cardinal

/-! ### 1. Continuous surjections from $\omega^*$ onto $\mathbb{A}$, $K_\emptyset$, and all $K_X$ -/

/-- The classical Alexandroff double-arrow space `SplitDoubleArrow ∅` ($\mathbb{A}$) is a
continuous image of the free-ultrafilter remainder `{U : Ultrafilter ℕ // U.IsFree}` ($\omega^*$),
being compact, Hausdorff, separable, and nonempty. -/
theorem exists_continuous_surjective_ultrafilterRemainder_doubleArrow :
    ∃ p : C({U : Ultrafilter ℕ // U.IsFree}, SplitDoubleArrow ∅), Function.Surjective p :=
  TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat (K := SplitDoubleArrow ∅)

/-- A chosen continuous surjection from the free-ultrafilter remainder
`{U : Ultrafilter ℕ // U.IsFree}` ($\omega^*$) onto `FamilySpace ∅` ($K_\emptyset$). -/
noncomputable def doubleArrowSurjectionFromNatRemainder :
    C({U : Ultrafilter ℕ // U.IsFree}, FamilySpace ∅) :=
  (TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat
    (K := FamilySpace ∅)).choose

/-- Specification of `doubleArrowSurjectionFromNatRemainder`: it is surjective. -/
theorem doubleArrowSurjectionFromNatRemainder_spec :
    Function.Surjective doubleArrowSurjectionFromNatRemainder :=
  (TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat
    (K := FamilySpace ∅)).choose_spec

/-- `doubleArrowSurjectionFromNatRemainder` is surjective onto `FamilySpace ∅`. -/
theorem doubleArrowSurjectionFromNatRemainder_surjective :
    Function.Surjective doubleArrowSurjectionFromNatRemainder :=
  doubleArrowSurjectionFromNatRemainder_spec

/-- Continuous surjection `{U : Ultrafilter ℕ // U.IsFree} → FamilySpace X` obtained by composing
`doubleArrowSurjectionFromNatRemainder` with `familyQuotientMap (Set.empty_subset X)`. -/
noncomputable def familySurjectionFromNatRemainder
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    C({U : Ultrafilter ℕ // U.IsFree}, FamilySpace X) :=
  (familyQuotientMap (Set.empty_subset X)).comp doubleArrowSurjectionFromNatRemainder

/-- Definitional formula for `familySurjectionFromNatRemainder`. -/
theorem familySurjectionFromNatRemainder_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    familySurjectionFromNatRemainder X =
      (familyQuotientMap (Set.empty_subset X)).comp doubleArrowSurjectionFromNatRemainder := by rfl

/-- Pointwise evaluation of `familySurjectionFromNatRemainder`. -/
@[simp, grind =]
theorem familySurjectionFromNatRemainder_apply (X : Set Cardinal.continuum.{0}.ord.ToType)
    (U : {U : Ultrafilter ℕ // U.IsFree}) :
    familySurjectionFromNatRemainder X U =
      familyQuotientMap (Set.empty_subset X) (doubleArrowSurjectionFromNatRemainder U) := by rfl

/-- For every `X : Set Cardinal.continuum.{0}.ord.ToType`, `familySurjectionFromNatRemainder X` is
surjective onto `FamilySpace X`. -/
theorem familySurjectionFromNatRemainder_surjective
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    Function.Surjective (familySurjectionFromNatRemainder X) :=
  (familyQuotientMap_surjective (Set.empty_subset X)).comp
    doubleArrowSurjectionFromNatRemainder_surjective

/-- Commuting triangle linking `familySurjectionFromNatRemainder` and `familyQuotientMap`: for
`X ⊆ Y`, `h_{X, Y} ∘ familySurjection X = familySurjection Y`. -/
theorem familyQuotientMap_comp_familySurjection
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    (familyQuotientMap hXY).comp (familySurjectionFromNatRemainder X) =
      familySurjectionFromNatRemainder Y := by
  rw [familySurjectionFromNatRemainder_def, familySurjectionFromNatRemainder_def,
    ← ContinuousMap.comp_assoc,
    ← familyQuotientMap_comp (Set.empty_subset X) hXY]

/-! ### 2. Stone dual embeddings into $\mathcal{P}(\omega)/\mathit{fin}$ and $\mathcal{B}_X$ -/

/-- Stone dual bounded lattice homomorphism embedding `Clopens (FamilySpace X)` into
`(Order.Ideal.finiteIdeal ℕ).BooleanQuotient` ($\mathcal{P}(\omega)/\mathit{fin}$), induced by
`familySurjectionFromNatRemainder X`. -/
noncomputable def clopensToFiniteQuotient (X : Set Cardinal.continuum.{0}.ord.ToType) :
    BoundedLatticeHom (Clopens (FamilySpace X))
      (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  BoundedLatticeHom.comp
    { toFun := (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
      map_sup' := fun a b ↦ map_sup _ a b
      map_inf' := fun a b ↦ InfHomClass.map_inf _ a b
      map_top' := TopHomClass.map_top _
      map_bot' := BotHomClass.map_bot _ }
    (Clopens.comap (familySurjectionFromNatRemainder X))

/-- Definitional formula for `clopensToFiniteQuotient`. -/
theorem clopensToFiniteQuotient_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    clopensToFiniteQuotient X =
      BoundedLatticeHom.comp
        { toFun := (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
          map_sup' := fun a b ↦ map_sup _ a b
          map_inf' := fun a b ↦ InfHomClass.map_inf _ a b
          map_top' := TopHomClass.map_top _
          map_bot' := BotHomClass.map_bot _ }
        (Clopens.comap (familySurjectionFromNatRemainder X)) := by rfl

/-- Pointwise evaluation of `clopensToFiniteQuotient`. -/
@[simp, grind =]
theorem clopensToFiniteQuotient_apply (X : Set Cardinal.continuum.{0}.ord.ToType)
    (K : Clopens (FamilySpace X)) :
    clopensToFiniteQuotient X K =
      (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
        (Clopens.comap (familySurjectionFromNatRemainder X) K) := by rfl

/-- For every `X : Set Cardinal.continuum.{0}.ord.ToType`, `clopensToFiniteQuotient X` is
injective. -/
theorem clopensToFiniteQuotient_injective (X : Set Cardinal.continuum.{0}.ord.ToType) :
    Function.Injective (clopensToFiniteQuotient X) := by
  intro U V hUV
  have hcomap :
      Clopens.comap (familySurjectionFromNatRemainder X) U =
        Clopens.comap (familySurjectionFromNatRemainder X) V :=
    (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm.injective
      ((clopensToFiniteQuotient_apply X U).symm.trans
        (hUV.trans (clopensToFiniteQuotient_apply X V)))
  exact Clopens.ext <|
    Set.preimage_injective.mpr (familySurjectionFromNatRemainder_surjective X)
      (congrArg SetLike.coe hcomap)

/-- Factorization of `clopensToFiniteQuotient Y` through `clopensToFiniteQuotient X` along the
clopen pullback of `familyQuotientMap hXY` whenever `X ⊆ Y`. -/
theorem clopensToFiniteQuotient_factor {X Y : Set Cardinal.continuum.{0}.ord.ToType}
    (hXY : X ⊆ Y) :
    clopensToFiniteQuotient Y =
      (clopensToFiniteQuotient X).comp (Clopens.comap (familyQuotientMap hXY)) := by
  ext K
  rw [BoundedLatticeHom.comp_apply, clopensToFiniteQuotient_apply,
    clopensToFiniteQuotient_apply, ← BoundedLatticeHom.comp_apply,
    ← Clopens.comap_comp, familyQuotientMap_comp_familySurjection hXY]

/-- The Boolean subalgebra $\mathcal{B}_X$ of $\mathcal{P}(\omega)/\mathit{fin}$ defined as the
range of `clopensToFiniteQuotient X`. -/
@[expose] noncomputable def pwModFinSubalgebra (X : Set Cardinal.continuum.{0}.ord.ToType) :
    BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  (clopensToFiniteQuotient X).rangeSubalgebra

/-- Definitional formula for `pwModFinSubalgebra`. -/
theorem pwModFinSubalgebra_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    pwModFinSubalgebra X = (clopensToFiniteQuotient X).rangeSubalgebra := rfl

/-- Membership characterization for `pwModFinSubalgebra`. -/
@[simp, grind =]
theorem mem_pwModFinSubalgebra_iff {X : Set Cardinal.continuum.{0}.ord.ToType}
    {q : (Order.Ideal.finiteIdeal ℕ).BooleanQuotient} :
    q ∈ pwModFinSubalgebra X ↔
      ∃ K : Clopens (FamilySpace X), clopensToFiniteQuotient X K = q := by
  rw [pwModFinSubalgebra_def, BoundedLatticeHom.mem_rangeSubalgebra]

private theorem exists_proper_clopen_familySpace
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    ∃ K : Clopens (FamilySpace X), K ≠ ⊥ ∧ K ≠ ⊤ := by
  have hsep : TotallySeparatedSpace (FamilySpace X) :=
    SplitDoubleArrow.totallySeparatedSpace_of_dense_compl
      (dense_compl_familySupport_inter_Ioo X)
  have hne : (⊥ : FamilySpace X) ≠ ⊤ := bot_ne_top
  obtain ⟨U, hUcl, hbotU, htopU⟩ :=
    totallySeparatedSpace_iff_exists_isClopen.mp hsep hne
  refine ⟨⟨U, hUcl⟩, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (⊥ : FamilySpace X) ∈ (⊥ : Clopens (FamilySpace X)) := by
      rw [← hbot]
      exact hbotU
    exact hmem
  · have hmem : (⊤ : FamilySpace X) ∈ (⊤ : Clopens (FamilySpace X)) := trivial
    rw [← htop] at hmem
    exact htopU hmem

/-- Every subalgebra `pwModFinSubalgebra X` is nontrivial, since `FamilySpace X` is nontrivial
and totally separated. -/
theorem nontrivial_pwModFinSubalgebra (X : Set Cardinal.continuum.{0}.ord.ToType) :
    Nontrivial (pwModFinSubalgebra X) := by
  obtain ⟨K, hK_ne_bot, -⟩ := exists_proper_clopen_familySpace X
  refine ⟨⟨(clopensToFiniteQuotient X).rangeRestrict K,
    (clopensToFiniteQuotient X).rangeRestrict ⊥, fun heq ↦ hK_ne_bot ?_⟩⟩
  refine clopensToFiniteQuotient_injective X ?_
  have hval := congrArg Subtype.val heq
  simpa only [BoundedLatticeHom.coe_rangeRestrict_apply] using hval

/-- Every subalgebra `pwModFinSubalgebra X` strictly contains the two-element subalgebra `⊥`. -/
theorem bot_lt_pwModFinSubalgebra (X : Set Cardinal.continuum.{0}.ord.ToType) :
    (⊥ : BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) <
      pwModFinSubalgebra X := by
  refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
  obtain ⟨K, hK_ne_bot, hK_ne_top⟩ := exists_proper_clopen_familySpace X
  have hmem : clopensToFiniteQuotient X K ∈
      (⊥ : BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient) := by
    rw [← hbot]
    exact mem_pwModFinSubalgebra_iff.mpr ⟨K, rfl⟩
  rw [BooleanSubalgebra.mem_bot] at hmem
  rcases hmem with hq_bot | hq_top
  · apply hK_ne_bot
    refine clopensToFiniteQuotient_injective X ?_
    rw [hq_bot, BotHomClass.map_bot]
  · apply hK_ne_top
    refine clopensToFiniteQuotient_injective X ?_
    rw [hq_top, TopHomClass.map_top]

/-- Inclusion reversal for `pwModFinSubalgebra`: `X ⊆ Y` implies
`pwModFinSubalgebra Y ≤ pwModFinSubalgebra X`. -/
theorem pwModFinSubalgebra_antitone {X Y : Set Cardinal.continuum.{0}.ord.ToType}
    (hXY : X ⊆ Y) : pwModFinSubalgebra Y ≤ pwModFinSubalgebra X := by
  intro q hq
  obtain ⟨K, rfl⟩ := mem_pwModFinSubalgebra_iff.mp hq
  refine mem_pwModFinSubalgebra_iff.mpr
    ⟨Clopens.comap (familyQuotientMap hXY) K, ?_⟩
  rw [← BoundedLatticeHom.comp_apply, ← clopensToFiniteQuotient_factor hXY]

/-- Canonical order isomorphism `Clopens (FamilySpace X) ≃o pwModFinSubalgebra X` induced by the
injective homomorphism `clopensToFiniteQuotient X`. -/
noncomputable def clopensIsoPwModFinSubalgebra
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    Clopens (FamilySpace X) ≃o pwModFinSubalgebra X where
  toEquiv := Equiv.ofBijective (clopensToFiniteQuotient X).rangeRestrict
    ⟨fun U V hUV ↦ clopensToFiniteQuotient_injective X <| by
        simpa only [BoundedLatticeHom.coe_rangeRestrict_apply] using congrArg Subtype.val hUV,
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨K, hK⟩ := mem_pwModFinSubalgebra_iff.mp hq
        exact ⟨K, Subtype.ext ((BoundedLatticeHom.coe_rangeRestrict_apply _ K).trans hK)⟩⟩
  map_rel_iff' {U V} := by
    refine ⟨fun h ↦ ?_,
      fun h ↦ OrderHomClass.mono (clopensToFiniteQuotient X).rangeRestrict h⟩
    change (clopensToFiniteQuotient X).rangeRestrict U ≤
      (clopensToFiniteQuotient X).rangeRestrict V at h
    have hinf : (clopensToFiniteQuotient X).rangeRestrict (U ⊓ V) =
        (clopensToFiniteQuotient X).rangeRestrict U := by
      rw [InfHomClass.map_inf, inf_eq_left.mpr h]
    refine inf_eq_left.mp (clopensToFiniteQuotient_injective X ?_)
    simpa only [BoundedLatticeHom.coe_rangeRestrict_apply] using congrArg Subtype.val hinf

/-- Definitional formula for `clopensIsoPwModFinSubalgebra`. -/
theorem clopensIsoPwModFinSubalgebra_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    (clopensIsoPwModFinSubalgebra X : Clopens (FamilySpace X) → pwModFinSubalgebra X) =
      (clopensToFiniteQuotient X).rangeRestrict := by rfl

@[simp, grind =]
theorem clopensIsoPwModFinSubalgebra_apply (X : Set Cardinal.continuum.{0}.ord.ToType)
    (K : Clopens (FamilySpace X)) :
    clopensIsoPwModFinSubalgebra X K = (clopensToFiniteQuotient X).rangeRestrict K := by rfl

@[simp, grind =]
theorem clopensIsoPwModFinSubalgebra_symm_apply
    (X : Set Cardinal.continuum.{0}.ord.ToType)
    (K : Clopens (FamilySpace X)) :
    (clopensIsoPwModFinSubalgebra X).symm
        ((clopensToFiniteQuotient X).rangeRestrict K) = K :=
  (clopensIsoPwModFinSubalgebra X).symm_apply_apply K

@[grind =]
theorem clopensIsoPwModFinSubalgebra_symm_apply_mk
    (X : Set Cardinal.continuum.{0}.ord.ToType)
    (K : Clopens (FamilySpace X))
    (hK : clopensToFiniteQuotient X K ∈ pwModFinSubalgebra X) :
    (clopensIsoPwModFinSubalgebra X).symm ⟨clopensToFiniteQuotient X K, hK⟩ = K :=
  (clopensIsoPwModFinSubalgebra X).symm_apply_eq.mpr
    (Subtype.ext (BoundedLatticeHom.coe_rangeRestrict_apply _ K).symm)

/-- Non-embeddability theorem: if `¬ X ⊆ Y`, there is no injective bounded lattice homomorphism
from `pwModFinSubalgebra Y` into `pwModFinSubalgebra X`. -/
theorem not_exists_injective_boundedLatticeHom_pwModFinSubalgebra
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : ¬ X ⊆ Y) :
    ¬ ∃ φ : BoundedLatticeHom (pwModFinSubalgebra Y) (pwModFinSubalgebra X),
      Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let eY : BoundedLatticeHom (Clopens (FamilySpace Y)) (pwModFinSubalgebra Y) :=
    (clopensIsoPwModFinSubalgebra Y : BoundedLatticeHom _ _)
  let eX : BoundedLatticeHom (pwModFinSubalgebra X) (Clopens (FamilySpace X)) :=
    ((clopensIsoPwModFinSubalgebra X).symm : BoundedLatticeHom _ _)
  let ψ : BoundedLatticeHom (Clopens (FamilySpace Y)) (Clopens (FamilySpace X)) :=
    (eX.comp φ).comp eY
  have hψ : Function.Injective ψ :=
    ((clopensIsoPwModFinSubalgebra X).symm.injective.comp hφ).comp
      (clopensIsoPwModFinSubalgebra Y).injective
  have hsurj : ∃ s : C(FamilySpace X, FamilySpace Y), Function.Surjective s :=
    (StoneSpectrum.exists_continuous_surjective_iff_exists_injective_boundedLatticeHom
      (X := FamilySpace X) (Y := FamilySpace Y)).mpr ⟨ψ, hψ⟩
  exact not_exists_continuous_surjective_familySpace hXY hsurj

/-- Exact embeddability characterization: `pwModFinSubalgebra Y` embeds into
`pwModFinSubalgebra X` as a Boolean algebra if and only if `X ⊆ Y`. -/
theorem exists_injective_boundedLatticeHom_pwModFinSubalgebra_iff
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} :
    (∃ φ : BoundedLatticeHom (pwModFinSubalgebra Y) (pwModFinSubalgebra X),
      Function.Injective φ) ↔ X ⊆ Y :=
  ⟨fun h ↦ by_contra fun hXY ↦
      not_exists_injective_boundedLatticeHom_pwModFinSubalgebra hXY h,
    fun hXY ↦ ⟨BooleanSubalgebra.inclusion (pwModFinSubalgebra_antitone hXY),
      BooleanSubalgebra.inclusion_injective _⟩⟩

/-! ### 3. Headline theorem, decreasing chains, and separation witness -/

/-- **Main Theorem**: $\mathcal{P}(\omega)/\mathit{fin}$ contains a continuum-indexed family
$\{\mathcal{B}_X : X \subseteq \mathfrak{c}\}$ of nontrivial Boolean subalgebras such that
$X \subseteq Y$ implies $\mathcal{B}_Y \le \mathcal{B}_X$, while $X \not\subseteq Y$ implies
$\mathcal{B}_Y$ is not embeddable into $\mathcal{B}_X$. -/
theorem exists_subalgebra_family_pwModFin :
    ∃ (I : Type) (_ : #I = 𝔠)
      (B : Set I → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient),
      (∀ X, Nontrivial (B X)) ∧
      (∀ X Y : Set I, X ⊆ Y → B Y ≤ B X) ∧
      (∀ X Y : Set I, ¬ X ⊆ Y →
        ¬ ∃ φ : BoundedLatticeHom (B Y) (B X), Function.Injective φ) :=
  ⟨Cardinal.continuum.{0}.ord.ToType, Cardinal.mk_ord_toType 𝔠, pwModFinSubalgebra,
    nontrivial_pwModFinSubalgebra, fun _ _ ↦ pwModFinSubalgebra_antitone,
    fun _ _ ↦ not_exists_injective_boundedLatticeHom_pwModFinSubalgebra⟩

/-- General decreasing-chain construction: any linear order `ι` of cardinality at most `𝔠`
indexes a family `B : ι → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient` of
nontrivial subalgebras such that `i < j` implies `B j ≤ B i` and `B i` is not embeddable into
`B j`. -/
theorem exists_decreasing_chain_pwModFin_of_card_le (ι : Type) [LinearOrder ι]
    (hι : #ι ≤ 𝔠) :
    ∃ B : ι → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      (∀ i, Nontrivial (B i)) ∧
      ∀ i j : ι, i < j →
        B j ≤ B i ∧ ¬ ∃ φ : BoundedLatticeHom (B i) (B j), Function.Injective φ := by
  have hle : #ι ≤ #(Cardinal.continuum.{0}.ord.ToType) :=
    hι.trans_eq (Cardinal.mk_ord_toType 𝔠).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let X : ι → Set Cardinal.continuum.{0}.ord.ToType := fun i ↦ e '' Set.Iio i
  refine ⟨fun i ↦ pwModFinSubalgebra (X i), fun i ↦ nontrivial_pwModFinSubalgebra (X i),
    fun i j hij ↦ ⟨?_, ?_⟩⟩
  · exact pwModFinSubalgebra_antitone (Set.image_mono (Set.Iio_subset_Iio hij.le))
  · refine not_exists_injective_boundedLatticeHom_pwModFinSubalgebra fun hsub ↦ ?_
    have hmem : e i ∈ X i := hsub ⟨i, hij, rfl⟩
    obtain ⟨k, hk, hke⟩ := hmem
    exact hk.ne (e.injective hke)

/-- Strictly decreasing $\omega$-chain of subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$:
$B_{n + 1} \le B_n$ while $B_n$ is not embeddable into $B_{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem exists_decreasing_nat_chain_pwModFin :
    ∃ B : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      (∀ n, Nontrivial (B n)) ∧
      ∀ n : ℕ, B (n + 1) ≤ B n ∧
        ¬ ∃ φ : BoundedLatticeHom (B n) (B (n + 1)), Function.Injective φ := by
  have hnat : #ℕ ≤ 𝔠 := by
    rw [Cardinal.mk_nat]
    exact Cardinal.aleph0_le_continuum
  obtain ⟨B, hnt, hchain⟩ := exists_decreasing_chain_pwModFin_of_card_le ℕ hnat
  exact ⟨B, hnt, fun n ↦ hchain n (n + 1) (Nat.lt_succ_self n)⟩

/-- Strictly decreasing continuum-length chain of subalgebras of
$\mathcal{P}(\omega)/\mathit{fin}$ indexed by `Cardinal.continuum.{0}.ord.ToType`. -/
theorem exists_decreasing_continuum_chain_pwModFin :
    ∃ B : Cardinal.continuum.{0}.ord.ToType →
        BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      (∀ α, Nontrivial (B α)) ∧
      ∀ α β : Cardinal.continuum.{0}.ord.ToType, α < β →
        B β ≤ B α ∧ ¬ ∃ φ : BoundedLatticeHom (B α) (B β), Function.Injective φ :=
  exists_decreasing_chain_pwModFin_of_card_le Cardinal.continuum.{0}.ord.ToType
    (Cardinal.mk_ord_toType 𝔠).le

/-- Strictly decreasing chain of subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ of order type
$\mathbb{R}$: $r < s$ implies $B_s \le B_r$ and $B_r$ is not embeddable into $B_s$. -/
theorem exists_decreasing_real_chain_pwModFin :
    ∃ B : ℝ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      (∀ r, Nontrivial (B r)) ∧
      ∀ r s : ℝ, r < s →
        B s ≤ B r ∧ ¬ ∃ φ : BoundedLatticeHom (B r) (B s), Function.Injective φ :=
  exists_decreasing_chain_pwModFin_of_card_le ℝ Cardinal.mk_real.le

/-- Positive and negative separation witness: for any `α : Cardinal.continuum.{0}.ord.ToType`,
both `pwModFinSubalgebra ∅` and `pwModFinSubalgebra {α}` are nontrivial,
`pwModFinSubalgebra {α} ≤ pwModFinSubalgebra ∅` (and embeds into it), while `pwModFinSubalgebra ∅`
is not embeddable into `pwModFinSubalgebra {α}`. -/
theorem pwModFinSubalgebra_empty_singleton_witness
    (α : Cardinal.continuum.{0}.ord.ToType) :
    Nontrivial (pwModFinSubalgebra ∅) ∧
      Nontrivial (pwModFinSubalgebra {α}) ∧
      pwModFinSubalgebra {α} ≤ pwModFinSubalgebra ∅ ∧
      (∃ φ : BoundedLatticeHom (pwModFinSubalgebra {α}) (pwModFinSubalgebra ∅),
        Function.Injective φ) ∧
      ¬ ∃ φ : BoundedLatticeHom (pwModFinSubalgebra ∅) (pwModFinSubalgebra {α}),
        Function.Injective φ :=
  ⟨nontrivial_pwModFinSubalgebra ∅,
    nontrivial_pwModFinSubalgebra {α},
    pwModFinSubalgebra_antitone (Set.empty_subset {α}),
    ⟨BooleanSubalgebra.inclusion (pwModFinSubalgebra_antitone (Set.empty_subset {α})),
      BooleanSubalgebra.inclusion_injective _⟩,
    not_exists_injective_boundedLatticeHom_pwModFinSubalgebra
      fun hsub ↦ Set.notMem_empty α (hsub rfl)⟩

end Papers.arxiv_2303_08491
