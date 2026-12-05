module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projective.TraceIdeal
public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import PaperLib.RingTheory.Depth.Bass
public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay
public import PaperLib.RingTheory.KrullDimension.SystemOfParameters
public import TauCeti.Algebra.Module.SpanRank

import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.Gorenstein.Ischebeck
import PaperLib.RingTheory.RegularLocalRing.Syzygy
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Regular

/-!
# Auslander's $\delta$-Invariant and Generalized Loewy Length (Foundations)

This module formalizes Section 1 of Richard F. Bartels, *Generalized Loewy length of
Cohen-Macaulay local and graded rings* (`arXiv:2308.14932v3`), under standard Lean axioms on
canonical commutative-algebraic carriers:

1. **Free direct summands and Auslander's $\delta$-invariant**:
   `HasNoFreeDirectSummand`, trace-ideal characterization over local rings,
   `IsMCMWithoutFreeSummand`, `IsAuslanderDeltaPresentation`, `auslanderDelta`, universe-independent
   presentation bridges, surjection monotonicity, minimal generator bound via `spanFinrank`,
   stabilization along `R ⧸ maximalIdeal R ^ n`, and evaluation on regular local rings.
2. **Auslander index and generalized Loewy length**:
   `HasFiniteAuslanderIndex`, `enatAuslanderIndex`, `auslanderIndex`, `IsGllWitnessAt`, `gll`,
   and `IsGllWitness`, together with Noetherian existence, threshold characterizations, ring
   isomorphism invariance, and one-dimensional parameter-witness criteria.
3. **One-dimensional parameter-ideal criterion and Ding's inequality**:
   Kobayashi's parameter-ideal criterion
   (`exists_span_singleton_isSystemOfParameters_of_auslanderDelta_pos`), canonical modules
   (`IsCMCanonicalModule`), Gorenstein self-duality
   (`isCMCanonicalModule_self_of_isIwanagaGorenstein`), and Ding's inequality
   `auslanderIndex R ≤ gll R` when `maximalIdeal R ≤ Module.traceIdeal R ω`
   (`hasFiniteAuslanderIndex_and_le_gll_of_maximalIdeal_le_traceIdeal`,
   `hasFiniteAuslanderIndex_and_le_gll_of_isIwanagaGorenstein`).

## Main declarations

- `Papers.arxiv_2308_14932.HasNoFreeDirectSummand`,
  `Papers.arxiv_2308_14932.hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal`,
  `Papers.arxiv_2308_14932.IsMCMWithoutFreeSummand`,
  `Papers.arxiv_2308_14932.IsAuslanderDeltaPresentation`,
  `Papers.arxiv_2308_14932.auslanderDelta`
- `Papers.arxiv_2308_14932.auslanderDelta_le_of_surjective`,
  `Papers.arxiv_2308_14932.auslanderDelta_le_spanFinrank`,
  `Papers.arxiv_2308_14932.auslanderDelta_quotient_maximalIdeal_pow_of_isRegularLocalRing`
- `Papers.arxiv_2308_14932.HasFiniteAuslanderIndex`,
  `Papers.arxiv_2308_14932.enatAuslanderIndex`,
  `Papers.arxiv_2308_14932.auslanderIndex`,
  `Papers.arxiv_2308_14932.IsGllWitnessAt`,
  `Papers.arxiv_2308_14932.gll`,
  `Papers.arxiv_2308_14932.IsGllWitness`
- `Papers.arxiv_2308_14932.exists_span_singleton_isSystemOfParameters_of_auslanderDelta_pos`,
  `Papers.arxiv_2308_14932.IsCMCanonicalModule`,
  `Papers.arxiv_2308_14932.isCMCanonicalModule_self_of_isIwanagaGorenstein`,
  `Papers.arxiv_2308_14932.hasFiniteAuslanderIndex_and_le_gll_of_maximalIdeal_le_traceIdeal`,
  `Papers.arxiv_2308_14932.hasFiniteAuslanderIndex_and_le_gll_of_isIwanagaGorenstein`

## Source correspondence

- Section 1 (`main.tex`, lines 121–133):
  - Auslander's $\delta$-invariant, properties (ii)–(iii), quotient chain, and regular local rings.
  - Auslander index, trace ideal, generalized Loewy length, and Ding's inequality
    ([6, Proposition 2.4] in dimension one).
- Definition 3.2 (`main.tex`, lines 168–170): `IsGllWitness`.
- Cited [10, Lemma 2.5] (proved in full):
  `exists_span_singleton_isSystemOfParameters_of_auslanderDelta_pos`.
-/

public section

namespace Papers.arxiv_2308_14932

open CategoryTheory Abelian IsLocalRing RingTheory.Sequence Pointwise

universe u v w

/-! ### 1. Free Direct Summands and Auslander's $\delta$-Invariant -/

section FreeSummand

/-- An `R`-module `X` has *no free direct summand* if `R` is not an `R`-linear retract of `X`. -/
@[expose] def HasNoFreeDirectSummand (R : Type u) [CommRing R] (X : Type v) [AddCommGroup X]
    [Module R X] : Prop :=
  ¬ ∃ (p : X →ₗ[R] R) (s : R →ₗ[R] X), p.comp s = LinearMap.id

/-- Definitional unfolding of `HasNoFreeDirectSummand`. -/
theorem hasNoFreeDirectSummand_def (R : Type u) [CommRing R] (X : Type v) [AddCommGroup X]
    [Module R X] :
    HasNoFreeDirectSummand R X =
      ¬ ∃ (p : X →ₗ[R] R) (s : R →ₗ[R] X), p.comp s = LinearMap.id := rfl

@[simp, grind =]
theorem hasNoFreeDirectSummand_iff {R : Type u} [CommRing R] {X : Type v} [AddCommGroup X]
    [Module R X] :
    HasNoFreeDirectSummand R X ↔
      ¬ ∃ (p : X →ₗ[R] R) (s : R →ₗ[R] X), p.comp s = LinearMap.id := Iff.rfl

/-- `HasNoFreeDirectSummand` is invariant under `R`-linear equivalences across universes. -/
theorem hasNoFreeDirectSummand_congr {R : Type u} [CommRing R] {X : Type v} {Y : Type w}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) :
    HasNoFreeDirectSummand R X ↔ HasNoFreeDirectSummand R Y := by
  rw [hasNoFreeDirectSummand_iff, hasNoFreeDirectSummand_iff]
  refine not_congr
    ⟨fun ⟨p, s, hps⟩ ↦ ⟨p.comp e.symm.toLinearMap, e.toLinearMap.comp s,
      LinearMap.ext fun r ↦ by simpa using LinearMap.congr_fun hps r⟩,
     fun ⟨p, s, hps⟩ ↦ ⟨p.comp e.toLinearMap, e.symm.toLinearMap.comp s,
      LinearMap.ext fun r ↦ by simpa using LinearMap.congr_fun hps r⟩⟩

/-- Over a nontrivial commutative ring `R`, every subsingleton module has no free direct summand. -/
theorem hasNoFreeDirectSummand_of_subsingleton (R : Type u) [CommRing R] [Nontrivial R]
    (X : Type v) [AddCommGroup X] [Module R X] [Subsingleton X] :
    HasNoFreeDirectSummand R X := by
  rw [hasNoFreeDirectSummand_iff]
  rintro ⟨p, s, hps⟩
  have h1 : p (s 1) = (1 : R) := LinearMap.congr_fun hps 1
  rw [Subsingleton.elim (s 1) 0, map_zero] at h1
  exact zero_ne_one h1

/-- Over a local ring `(R, 𝔪)`, `X` has no free direct summand iff `traceIdeal R X ≤ 𝔪`. -/
theorem hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] {X : Type v} [AddCommGroup X] [Module R X] :
    HasNoFreeDirectSummand R X ↔ Module.traceIdeal R X ≤ maximalIdeal R := by
  rw [hasNoFreeDirectSummand_iff, Module.traceIdeal_le_iff]
  refine ⟨fun h φ x ↦ ?_, fun h ⟨p, s, hps⟩ ↦ ?_⟩
  · by_contra hx
    obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hx
    refine h ⟨(LinearMap.mulLeft R ↑u⁻¹).comp φ, LinearMap.toSpanSingleton R X x, ?_⟩
    exact LinearMap.ext fun r ↦ by simp [LinearMap.toSpanSingleton_apply, ← hu, mul_comm]
  · have hmem : p (s 1) ∈ maximalIdeal R := h p (s 1)
    have h1 : p (s 1) = 1 := LinearMap.congr_fun hps 1
    rw [h1] at hmem
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)

/-- Over a local ring `R`, `X × Y` has no free direct summand iff both `X` and `Y` do. -/
theorem hasNoFreeDirectSummand_prod_iff {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Type v} {Y : Type w} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    HasNoFreeDirectSummand R (X × Y) ↔
      HasNoFreeDirectSummand R X ∧ HasNoFreeDirectSummand R Y := by
  rw [hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal,
    hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal,
    hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal, Module.traceIdeal_prod, sup_le_iff]

end FreeSummand

section AuslanderDelta

/-- An `R`-module `X` over a local ring `R` is *maximal Cohen-Macaulay without free direct
summands* if `Module.IsMaximalCohenMacaulay R X` and `HasNoFreeDirectSummand R X` hold. -/
@[expose] def IsMCMWithoutFreeSummand (R X : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup X]
    [Module R X] : Prop :=
  Module.IsMaximalCohenMacaulay R X ∧ HasNoFreeDirectSummand R X

/-- Definitional unfolding of `IsMCMWithoutFreeSummand`. -/
theorem isMCMWithoutFreeSummand_def (R X : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup X]
    [Module R X] :
    IsMCMWithoutFreeSummand R X =
      (Module.IsMaximalCohenMacaulay R X ∧ HasNoFreeDirectSummand R X) := rfl

@[simp, grind =]
theorem isMCMWithoutFreeSummand_iff {R X : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup X]
    [Module R X] :
    IsMCMWithoutFreeSummand R X ↔
      Module.IsMaximalCohenMacaulay R X ∧ HasNoFreeDirectSummand R X := Iff.rfl

/-- `IsMCMWithoutFreeSummand` is invariant under `R`-linear equivalences. -/
theorem isMCMWithoutFreeSummand_congr {R X Y : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) :
    IsMCMWithoutFreeSummand R X ↔ IsMCMWithoutFreeSummand R Y :=
  and_congr e.isMaximalCohenMacaulay_iff (hasNoFreeDirectSummand_congr e)

/-- Every subsingleton module over a local ring `R` satisfies `IsMCMWithoutFreeSummand R X`. -/
theorem isMCMWithoutFreeSummand_of_subsingleton (R X : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup X] [Module R X] [Subsingleton X] :
    IsMCMWithoutFreeSummand R X :=
  ⟨Module.isMaximalCohenMacaulay_of_subsingleton, hasNoFreeDirectSummand_of_subsingleton R X⟩

/-- The zero free module `Fin 0 → R` is maximal Cohen-Macaulay without free direct summands. -/
theorem isMCMWithoutFreeSummand_fin_zero (R : Type u) [CommRing R] [IsLocalRing R] :
    IsMCMWithoutFreeSummand R (Fin 0 → R) :=
  isMCMWithoutFreeSummand_of_subsingleton R (Fin 0 → R)

/-- Binary products preserve and reflect `IsMCMWithoutFreeSummand`. -/
theorem isMCMWithoutFreeSummand_prod_iff {R X Y : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    IsMCMWithoutFreeSummand R (X × Y) ↔
      IsMCMWithoutFreeSummand R X ∧ IsMCMWithoutFreeSummand R Y := by
  rw [isMCMWithoutFreeSummand_iff, isMCMWithoutFreeSummand_iff, isMCMWithoutFreeSummand_iff,
    Module.isMaximalCohenMacaulay_prod_iff, hasNoFreeDirectSummand_prod_iff]
  tauto

/-- An *Auslander $\delta$-presentation* of rank `n` for `M` is the existence of a maximal
Cohen-Macaulay module `X : Type u` without free direct summands and a surjective `R`-linear map
`X × (Fin n → R) →ₗ[R] M`. -/
@[expose] def IsAuslanderDeltaPresentation (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module R X),
    IsMCMWithoutFreeSummand R X ∧
      ∃ f : (X × (Fin n → R)) →ₗ[R] M, Function.Surjective f

/-- Definitional unfolding of `IsAuslanderDeltaPresentation`. -/
theorem isAuslanderDeltaPresentation_def (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    IsAuslanderDeltaPresentation R M n =
      ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module R X),
        IsMCMWithoutFreeSummand R X ∧
          ∃ f : (X × (Fin n → R)) →ₗ[R] M, Function.Surjective f := rfl

@[simp, grind =]
theorem isAuslanderDeltaPresentation_iff {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {n : ℕ} :
    IsAuslanderDeltaPresentation R M n ↔
      ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module R X),
        IsMCMWithoutFreeSummand R X ∧
          ∃ f : (X × (Fin n → R)) →ₗ[R] M, Function.Surjective f := Iff.rfl

/-- Auslander's $\delta$-invariant $\delta_R(M) \in \mathbb{N}$ of an `R`-module `M`. -/
@[expose] noncomputable def auslanderDelta (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] : ℕ :=
  sInf {n : ℕ | IsAuslanderDeltaPresentation R M n}

/-- Definitional unfolding of `auslanderDelta`. -/
theorem auslanderDelta_def (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    auslanderDelta R M = sInf {n : ℕ | IsAuslanderDeltaPresentation R M n} := rfl

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Upward closure of `IsAuslanderDeltaPresentation` in the free rank `n`. -/
theorem IsAuslanderDeltaPresentation.mono {M : Type v} [AddCommGroup M] [Module R M] {n m : ℕ}
    (hn : IsAuslanderDeltaPresentation R M n) (hnm : n ≤ m) :
    IsAuslanderDeltaPresentation R M m := by
  obtain ⟨X, _, _, hX, f, hf⟩ := hn
  let projFin : (Fin m → R) →ₗ[R] (Fin n → R) :=
    LinearMap.pi fun i : Fin n ↦ LinearMap.proj ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩
  have hproj_surj : Function.Surjective projFin := fun v ↦
    ⟨fun j ↦ if h : j.1 < n then v ⟨j.1, h⟩ else 0, by ext i; simp [projFin, i.2]⟩
  refine ⟨X, inferInstance, inferInstance, hX, f.comp (LinearMap.prodMap LinearMap.id projFin), ?_⟩
  exact hf.comp (Prod.map_surjective.mpr ⟨Function.surjective_id, hproj_surj⟩)

/-- Every `R`-linear surjection `g : M →ₗ[R] N` pushes forward Auslander $\delta$-presentations. -/
theorem IsAuslanderDeltaPresentation.of_surjective {M : Type v} {N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}
    (hn : IsAuslanderDeltaPresentation R M n) (g : M →ₗ[R] N) (hg : Function.Surjective g) :
    IsAuslanderDeltaPresentation R N n := by
  obtain ⟨X, _, _, hX, f, hf⟩ := hn
  exact ⟨X, inferInstance, inferInstance, hX, g.comp f, hg.comp hf⟩

/-- `IsAuslanderDeltaPresentation` is invariant under `R`-linear equivalences across universes. -/
theorem isAuslanderDeltaPresentation_congr {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ) :
    IsAuslanderDeltaPresentation R M n ↔ IsAuslanderDeltaPresentation R N n :=
  ⟨fun h ↦ h.of_surjective e.toLinearMap e.surjective,
    fun h ↦ h.of_surjective e.symm.toLinearMap e.symm.surjective⟩

/-- Every finitely generated `R`-module `M` admits an Auslander $\delta$-presentation of free rank
`(⊤ : Submodule R M).spanFinrank`. -/
theorem isAuslanderDeltaPresentation_spanFinrank (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsAuslanderDeltaPresentation R M (⊤ : Submodule R M).spanFinrank := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (Module.Finite.fg_top (R := R) (M := M))
  let eqv : Fin (⊤ : Submodule R M).spanFinrank ≃ s :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let φ : (Fin (⊤ : Submodule R M).spanFinrank → R) →ₗ[R] M :=
    ∑ i, (LinearMap.proj i).smulRight (eqv i : M)
  have hφ_surj : Function.Surjective φ := fun m ↦ by
    have hm : m ∈ Submodule.span R (s : Set M) := hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_set'] at hm
    obtain ⟨k, c, g, rfl⟩ := hm
    refine ⟨fun i ↦ ∑ j : Fin k, if eqv i = g j then c j else 0, ?_⟩
    simp only [φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    calc
      ∑ i, (∑ j : Fin k, if eqv i = g j then c j else 0) • (eqv i : M)
          = ∑ j : Fin k, ∑ i, (if eqv i = g j then c j else 0) • (eqv i : M) := by
            simp_rw [Finset.sum_smul]; exact Finset.sum_comm
      _ = ∑ j : Fin k, c j • (g j : M) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single (eqv.symm (g j))]
            · simp
            · intro i _ hi
              have hne : eqv i ≠ g j := fun h ↦ hi (eqv.injective (by simp [h]))
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact ⟨Fin 0 → R, inferInstance, inferInstance, isMCMWithoutFreeSummand_fin_zero R,
    φ.comp (LinearMap.snd R (Fin 0 → R) _), hφ_surj.comp LinearMap.snd_surjective⟩

/-- Every finitely generated `R`-module `M` admits an Auslander $\delta$-presentation. -/
theorem exists_isAuslanderDeltaPresentation (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ n : ℕ, IsAuslanderDeltaPresentation R M n :=
  ⟨(⊤ : Submodule R M).spanFinrank, isAuslanderDeltaPresentation_spanFinrank M⟩

/-- Any Auslander $\delta$-presentation of rank `n` bounds `auslanderDelta R M` above by `n`. -/
theorem auslanderDelta_le_of_isAuslanderDeltaPresentation {M : Type v} [AddCommGroup M]
    [Module R M] {n : ℕ} (h : IsAuslanderDeltaPresentation R M n) :
    auslanderDelta R M ≤ n :=
  Nat.sInf_le h

/-- For a finitely generated `R`-module `M`, `auslanderDelta R M` admits a $\delta$-presentation. -/
theorem isAuslanderDeltaPresentation_auslanderDelta (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsAuslanderDeltaPresentation R M (auslanderDelta R M) :=
  Nat.sInf_mem (s := {n : ℕ | IsAuslanderDeltaPresentation R M n})
    (exists_isAuslanderDeltaPresentation (R := R) M)

@[simp, grind =]
theorem auslanderDelta_le_iff {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {n : ℕ} :
    auslanderDelta R M ≤ n ↔ IsAuslanderDeltaPresentation R M n :=
  ⟨fun h ↦ (isAuslanderDeltaPresentation_auslanderDelta M).mono h,
    auslanderDelta_le_of_isAuslanderDeltaPresentation⟩

/-- Universe-independence bridge: any maximal Cohen-Macaulay `X : Type w` (`[Small.{w} R]`) without
free direct summands with `(X × (Fin n → R)) ↠ M` yields `IsAuslanderDeltaPresentation R M n` via
a quotient `(Fin k → R) ⧸ K` in `Type u`. -/
theorem isAuslanderDeltaPresentation_of_surjective_univ {M : Type v} [AddCommGroup M] [Module R M]
    {X : Type w} [Small.{w} R] [AddCommGroup X] [Module R X]
    (hMCM : Module.IsMaximalCohenMacaulay R X) (hNoFree : HasNoFreeDirectSummand R X) {n : ℕ}
    (f : (X × (Fin n → R)) →ₗ[R] M) (hf : Function.Surjective f) :
    IsAuslanderDeltaPresentation R M n := by
  have : Module.Finite R X := hMCM.finite
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R X
  let X₀ : Type u := (Fin k → R) ⧸ LinearMap.ker π
  let e : X₀ ≃ₗ[R] X := LinearMap.quotKerEquivOfSurjective π hπ
  have hX₀ : IsMCMWithoutFreeSummand R X₀ :=
    ⟨e.isMaximalCohenMacaulay_iff.mpr hMCM, (hasNoFreeDirectSummand_congr e).mpr hNoFree⟩
  refine ⟨X₀, inferInstance, inferInstance, hX₀,
    f.comp (LinearMap.prodMap e.toLinearMap LinearMap.id), ?_⟩
  exact hf.comp (Prod.map_surjective.mpr ⟨e.surjective, Function.surjective_id⟩)

/-- Universe-independence upper bound for `auslanderDelta`. -/
theorem auslanderDelta_le_of_surjective_univ {M : Type v} [AddCommGroup M] [Module R M]
    {X : Type w} [Small.{w} R] [AddCommGroup X] [Module R X]
    (hMCM : Module.IsMaximalCohenMacaulay R X) (hNoFree : HasNoFreeDirectSummand R X) {n : ℕ}
    (f : (X × (Fin n → R)) →ₗ[R] M) (hf : Function.Surjective f) :
    auslanderDelta R M ≤ n :=
  auslanderDelta_le_of_isAuslanderDeltaPresentation
    (isAuslanderDeltaPresentation_of_surjective_univ hMCM hNoFree f hf)

/-- If a maximal Cohen-Macaulay module `X : Type w` (`[Small.{w} R]`) without free direct summands
maps surjectively onto `M`, then `auslanderDelta R M = 0`. -/
theorem auslanderDelta_eq_zero_of_surjective {M : Type v} [AddCommGroup M] [Module R M]
    {X : Type w} [Small.{w} R] [AddCommGroup X] [Module R X]
    (hMCM : Module.IsMaximalCohenMacaulay R X) (hNoFree : HasNoFreeDirectSummand R X)
    (f : X →ₗ[R] M) (hf : Function.Surjective f) :
    auslanderDelta R M = 0 :=
  Nat.eq_zero_of_le_zero <|
    auslanderDelta_le_of_surjective_univ hMCM hNoFree
      (f.comp (LinearMap.fst R X (Fin 0 → R))) (hf.comp LinearMap.fst_surjective)

/-- Auslander's $\delta$-invariant is invariant under `R`-linear equivalences across universes. -/
theorem auslanderDelta_congr {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    auslanderDelta R M = auslanderDelta R N := by
  rw [auslanderDelta_def, auslanderDelta_def]
  congr 1; ext n; exact isAuslanderDeltaPresentation_congr e n

/-- Every subsingleton `R`-module has Auslander $\delta$-invariant `0`. -/
@[simp]
theorem auslanderDelta_eq_zero_of_subsingleton (M : Type v) [AddCommGroup M] [Module R M]
    [Subsingleton M] :
    auslanderDelta R M = 0 :=
  auslanderDelta_eq_zero_of_surjective (X := Fin 0 → R)
    (isMCMWithoutFreeSummand_fin_zero R).1 (isMCMWithoutFreeSummand_fin_zero R).2
    0 (fun m ↦ ⟨0, Subsingleton.elim _ m⟩)

/-- Subadditivity of `auslanderDelta` on binary direct sums `M × N` of finite modules. -/
theorem auslanderDelta_prod_le {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] :
    auslanderDelta R (M × N) ≤ auslanderDelta R M + auslanderDelta R N := by
  set m := auslanderDelta R M
  set n := auslanderDelta R N
  have hm_pres : IsAuslanderDeltaPresentation R M m := isAuslanderDeltaPresentation_auslanderDelta M
  have hn_pres : IsAuslanderDeltaPresentation R N n := isAuslanderDeltaPresentation_auslanderDelta N
  rcases hm_pres with ⟨X₁, iG₁, iM₁, hX₁, f₁, hf₁⟩
  rcases hn_pres with ⟨X₂, iG₂, iM₂, hX₂, f₂, hf₂⟩
  let splitFin : (Fin (m + n) → R) →ₗ[R] (Fin m → R) × (Fin n → R) :=
    LinearMap.prod
      (LinearMap.pi fun i ↦ LinearMap.proj (Fin.castAdd n i))
      (LinearMap.pi fun j ↦ LinearMap.proj (Fin.natAdd m j))
  have hsplit_surj : Function.Surjective splitFin := fun ⟨u, v⟩ ↦
    ⟨Fin.append u v, by ext i <;> simp [splitFin, Fin.append_left, Fin.append_right]⟩
  let rear : ((X₁ × X₂) × (Fin (m + n) → R)) →ₗ[R]
      (X₁ × (Fin m → R)) × (X₂ × (Fin n → R)) :=
    LinearMap.prod
      (LinearMap.prod ((LinearMap.fst R X₁ X₂).comp (LinearMap.fst R _ _))
        ((LinearMap.fst R _ _).comp (splitFin.comp (LinearMap.snd R _ _))))
      (LinearMap.prod ((LinearMap.snd R X₁ X₂).comp (LinearMap.fst R _ _))
        ((LinearMap.snd R _ _).comp (splitFin.comp (LinearMap.snd R _ _))))
  have hcomb_surj : Function.Surjective ((f₁.prodMap f₂).comp rear) := fun ⟨y₁, y₂⟩ ↦ by
    obtain ⟨⟨x₁, u⟩, rfl⟩ := hf₁ y₁
    obtain ⟨⟨x₂, v⟩, rfl⟩ := hf₂ y₂
    obtain ⟨w, hw⟩ := hsplit_surj (u, v)
    refine ⟨((x₁, x₂), w), ?_⟩
    have hu : (splitFin w).1 = u := congrArg Prod.fst hw
    have hv : (splitFin w).2 = v := congrArg Prod.snd hw
    ext <;> simp [rear, hu, hv]
  exact auslanderDelta_le_of_isAuslanderDeltaPresentation
    ⟨X₁ × X₂, inferInstance, inferInstance, isMCMWithoutFreeSummand_prod_iff.mpr ⟨hX₁, hX₂⟩,
      (f₁.prodMap f₂).comp rear, hcomb_surj⟩

/-- Surjection monotonicity: if `M` is finitely generated and `g : M →ₗ[R] N` is surjective, then
`auslanderDelta R N ≤ auslanderDelta R M`. -/
theorem auslanderDelta_le_of_surjective {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Surjective g) :
    auslanderDelta R N ≤ auslanderDelta R M :=
  auslanderDelta_le_of_isAuslanderDeltaPresentation
    ((isAuslanderDeltaPresentation_auslanderDelta M).of_surjective g hg)

/-- Generator bound: for finite `M`, `auslanderDelta R M ≤ (⊤ : Submodule R M).spanFinrank`. -/
theorem auslanderDelta_le_spanFinrank (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    auslanderDelta R M ≤ (⊤ : Submodule R M).spanFinrank :=
  auslanderDelta_le_of_isAuslanderDeltaPresentation (isAuslanderDeltaPresentation_spanFinrank M)

/-- Monotonicity of `auslanderDelta` on cyclic quotients: if `I ≤ J`, then
`auslanderDelta R (R ⧸ J) ≤ auslanderDelta R (R ⧸ I)`. -/
theorem auslanderDelta_quotient_le_of_le {I J : Ideal R} (h : I ≤ J) :
    auslanderDelta R (R ⧸ J) ≤ auslanderDelta R (R ⧸ I) :=
  auslanderDelta_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- For every ideal `I : Ideal R`, `auslanderDelta R (R ⧸ I) ≤ 1`. -/
theorem auslanderDelta_quotient_le_one (I : Ideal R) :
    auslanderDelta R (R ⧸ I) ≤ 1 := by
  let f : ((Fin 0 → R) × (Fin 1 → R)) →ₗ[R] R ⧸ I :=
    I.mkQ.comp ((LinearMap.proj 0).comp (LinearMap.snd R (Fin 0 → R) (Fin 1 → R)))
  have hf : Function.Surjective f := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨(0, fun _ ↦ r), rfl⟩
  exact auslanderDelta_le_of_isAuslanderDeltaPresentation
    ⟨Fin 0 → R, inferInstance, inferInstance, isMCMWithoutFreeSummand_fin_zero R, f, hf⟩

variable (R) in
/-- For every `n : ℕ`, `auslanderDelta R (R ⧸ maximalIdeal R ^ n) ≤ 1`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_le_one (n : ℕ) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ n) ≤ 1 :=
  auslanderDelta_quotient_le_one (maximalIdeal R ^ n)

variable (R) in
/-- Monotonicity of `auslanderDelta R (R ⧸ maximalIdeal R ^ n)` along `n ↦ n + 1`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_mono_succ (n : ℕ) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ n) ≤
      auslanderDelta R (R ⧸ maximalIdeal R ^ (n + 1)) :=
  auslanderDelta_quotient_le_of_le (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- Monotonicity of `auslanderDelta R (R ⧸ maximalIdeal R ^ n)` for `m ≤ n`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_mono {m n : ℕ} (hmn : m ≤ n) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ m) ≤ auslanderDelta R (R ⧸ maximalIdeal R ^ n) :=
  auslanderDelta_quotient_le_of_le (Ideal.pow_le_pow_right hmn)

/-- Stabilization: once `auslanderDelta R (R ⧸ maximalIdeal R ^ n₀) = 1`, it equals `1` for all
`n ≥ n₀`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_eq_one_of_le {n₀ n : ℕ}
    (hn₀ : auslanderDelta R (R ⧸ maximalIdeal R ^ n₀) = 1) (hle : n₀ ≤ n) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 :=
  le_antisymm (auslanderDelta_quotient_maximalIdeal_pow_le_one R n)
    (hn₀ ▸ auslanderDelta_quotient_maximalIdeal_pow_mono hle)

/-- Dichotomy for `auslanderDelta` on `R ⧸ maximalIdeal R ^ n`: positivity iff equality with `1`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_pos_iff {n : ℕ} :
    0 < auslanderDelta R (R ⧸ maximalIdeal R ^ n) ↔
      auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 := by
  have hle := auslanderDelta_quotient_maximalIdeal_pow_le_one R n
  omega

end AuslanderDelta

/-- Over a regular local ring `R`, `auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1` for `n ≥ 1`. -/
theorem auslanderDelta_quotient_maximalIdeal_pow_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] {n : ℕ} (hn : 1 ≤ n) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 := by
  rw [← auslanderDelta_quotient_maximalIdeal_pow_pos_iff]
  by_contra hnot
  have h0 : auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 0 := by omega
  rcases h0 ▸ isAuslanderDeltaPresentation_auslanderDelta (R := R) (R ⧸ maximalIdeal R ^ n) with
    ⟨X, iGX, iMX, ⟨hMCM, hNoFree⟩, f, hf⟩
  have : Module.Finite R X := hMCM.finite
  have : Module.Free R X := IsRegularLocalRing.isMaximalCohenMacaulay_iff_free.mp hMCM
  have hpow_ne_top : maximalIdeal R ^ n ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (Ideal.pow_le_self (Nat.ne_zero_of_lt hn))
  have : Nontrivial (R ⧸ maximalIdeal R ^ n) := Ideal.Quotient.nontrivial_iff.mpr hpow_ne_top
  let π : X →ₗ[R] R ⧸ maximalIdeal R ^ n := f.comp (LinearMap.inl R X (Fin 0 → R))
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨⟨x, v⟩, hxv⟩ := hf q
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv] at hxv
    exact ⟨x, hxv⟩
  have : Nontrivial X := hπ.nontrivial
  let b := Module.Free.chooseBasis R X
  have : Nonempty (Module.Free.ChooseBasisIndex R X) := b.index_nonempty
  let idx := Classical.arbitrary (Module.Free.ChooseBasisIndex R X)
  exact hasNoFreeDirectSummand_iff.mp hNoFree
    ⟨b.coord idx, LinearMap.toSpanSingleton R X (b idx),
      LinearMap.ext fun r ↦ by simp [LinearMap.toSpanSingleton_apply]⟩

/-! ### 2. Auslander Index and Generalized Loewy Length -/

section IndexAndGll

/-- A local ring `(R, 𝔪)` has *finite Auslander index* if
`auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1` for some `n ≥ 1`. -/
@[expose] def HasFiniteAuslanderIndex (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ n ≥ 1, auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1

/-- Definitional unfolding of `HasFiniteAuslanderIndex`. -/
theorem hasFiniteAuslanderIndex_def (R : Type u) [CommRing R] [IsLocalRing R] :
    HasFiniteAuslanderIndex R = ∃ n ≥ 1, auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 := rfl

@[simp, grind =]
theorem hasFiniteAuslanderIndex_iff {R : Type u} [CommRing R] [IsLocalRing R] :
    HasFiniteAuslanderIndex R ↔ ∃ n ≥ 1, auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 := Iff.rfl

/-- Extended-natural Auslander index $\mathrm{index}(R) \in \mathbb{N}_\infty$ (`⊤` if infinite). -/
@[expose] noncomputable def enatAuslanderIndex (R : Type u) [CommRing R] [IsLocalRing R] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1})

/-- Definitional unfolding of `enatAuslanderIndex`. -/
theorem enatAuslanderIndex_def (R : Type u) [CommRing R] [IsLocalRing R] :
    enatAuslanderIndex R =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {n : ℕ | 1 ≤ n ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1}) := rfl

/-- Natural-valued Auslander index $\mathrm{index}(R) \in \mathbb{N}$. -/
@[expose] noncomputable def auslanderIndex (R : Type u) [CommRing R] [IsLocalRing R] : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1}

/-- Definitional unfolding of `auslanderIndex`. -/
theorem auslanderIndex_def (R : Type u) [CommRing R] [IsLocalRing R] :
    auslanderIndex R = sInf {n : ℕ | 1 ≤ n ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1} := rfl

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- When `HasFiniteAuslanderIndex R` holds, `1 ≤ auslanderIndex R`. -/
theorem one_le_auslanderIndex (h : HasFiniteAuslanderIndex R) :
    1 ≤ auslanderIndex R := by
  obtain ⟨n, hn1, hn⟩ := h
  exact (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ k) = 1})
    ⟨n, hn1, hn⟩).1

/-- When `HasFiniteAuslanderIndex R` holds,
`auslanderDelta R (R ⧸ maximalIdeal R ^ auslanderIndex R) = 1`. -/
theorem auslanderDelta_quotient_pow_auslanderIndex (h : HasFiniteAuslanderIndex R) :
    auslanderDelta R (R ⧸ maximalIdeal R ^ auslanderIndex R) = 1 := by
  obtain ⟨n, hn1, hn⟩ := h
  exact (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ k) = 1})
    ⟨n, hn1, hn⟩).2

/-- Upper-bound characterization of `auslanderIndex` under `HasFiniteAuslanderIndex R`. -/
theorem auslanderIndex_le_iff (h : HasFiniteAuslanderIndex R) {n : ℕ} :
    auslanderIndex R ≤ n ↔ 1 ≤ n ∧ auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 :=
  ⟨fun hle ↦ ⟨(one_le_auslanderIndex h).trans hle,
      auslanderDelta_quotient_maximalIdeal_pow_eq_one_of_le
        (auslanderDelta_quotient_pow_auslanderIndex h) hle⟩,
    fun hn ↦ Nat.sInf_le hn⟩

/-- Exact equality characterization of `auslanderIndex` for `n ≥ 1`. -/
theorem auslanderIndex_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    (HasFiniteAuslanderIndex R ∧ auslanderIndex R = n) ↔
      auslanderDelta R (R ⧸ maximalIdeal R ^ n) = 1 ∧
        ∀ m : ℕ, 1 ≤ m → m < n → auslanderDelta R (R ⧸ maximalIdeal R ^ m) = 0 := by
  refine ⟨fun ⟨hfin, heq⟩ ↦ ⟨heq ▸ auslanderDelta_quotient_pow_auslanderIndex hfin,
    fun m hm1 hmn ↦ ?_⟩, fun ⟨hn_eq, hmin⟩ ↦ ?_⟩
  · have hnot : ¬ auslanderIndex R ≤ m := by omega
    rw [auslanderIndex_le_iff hfin, not_and] at hnot
    have hle1 := auslanderDelta_quotient_maximalIdeal_pow_le_one R m
    have hne1 := hnot hm1
    omega
  · have hfin : HasFiniteAuslanderIndex R := ⟨n, hn, hn_eq⟩
    refine ⟨hfin, le_antisymm ((auslanderIndex_le_iff hfin).mpr ⟨hn, hn_eq⟩) ?_⟩
    by_contra hlt
    have h0 := hmin (auslanderIndex R) (one_le_auslanderIndex hfin) (Nat.lt_of_not_ge hlt)
    exact zero_ne_one (h0.symm.trans (auslanderDelta_quotient_pow_auslanderIndex hfin))

/-- Under `HasFiniteAuslanderIndex R`, `enatAuslanderIndex R = (auslanderIndex R : ℕ∞)`. -/
theorem enatAuslanderIndex_eq_coe (h : HasFiniteAuslanderIndex R) :
    enatAuslanderIndex R = (auslanderIndex R : ℕ∞) := by
  rw [enatAuslanderIndex_def]
  refine le_antisymm
    (sInf_le ⟨auslanderIndex R,
      ⟨one_le_auslanderIndex h, auslanderDelta_quotient_pow_auslanderIndex h⟩, rfl⟩)
    (le_sInf fun _ ⟨n, hn, h_eq⟩ ↦ h_eq ▸ Nat.cast_le.mpr (Nat.sInf_le hn))

/-- `enatAuslanderIndex R = ⊤` iff `R` does not have finite Auslander index. -/
theorem enatAuslanderIndex_eq_top_iff :
    enatAuslanderIndex R = ⊤ ↔ ¬ HasFiniteAuslanderIndex R := by
  refine ⟨fun htop hfin ↦ ENat.natCast_ne_top (auslanderIndex R)
    ((enatAuslanderIndex_eq_coe hfin).symm.trans htop), fun hnot ↦ ?_⟩
  rw [enatAuslanderIndex_def, sInf_eq_top]
  rintro _ ⟨n, ⟨hn1, hn_eq⟩, rfl⟩
  exact (hnot ⟨n, hn1, hn_eq⟩).elim

end IndexAndGll

/-- Every regular local ring `R` has finite Auslander index. -/
theorem hasFiniteAuslanderIndex_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] :
    HasFiniteAuslanderIndex R :=
  ⟨1, le_rfl, auslanderDelta_quotient_maximalIdeal_pow_of_isRegularLocalRing R le_rfl⟩

/-- Over a regular local ring `R`, `auslanderIndex R = 1`. -/
@[simp]
theorem auslanderIndex_eq_one_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] :
    auslanderIndex R = 1 := by
  have hfin := hasFiniteAuslanderIndex_of_isRegularLocalRing R
  exact le_antisymm
    ((auslanderIndex_le_iff hfin).mpr
      ⟨le_rfl, auslanderDelta_quotient_maximalIdeal_pow_of_isRegularLocalRing R le_rfl⟩)
    (one_le_auslanderIndex hfin)

section GeneralizedLoewyLength

/-- `xs : List R` is a *generalized Loewy length witness at exponent `n`* if `xs` is a list system
of parameters of `R` with `maximalIdeal R ^ n ≤ Ideal.ofList xs`. -/
@[expose] def IsGllWitnessAt (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ)
    (xs : List R) : Prop :=
  IsListSystemOfParameters R xs ∧ maximalIdeal R ^ n ≤ Ideal.ofList xs

/-- Definitional unfolding of `IsGllWitnessAt`. -/
theorem isGllWitnessAt_def (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) (xs : List R) :
    IsGllWitnessAt R n xs =
      (IsListSystemOfParameters R xs ∧ maximalIdeal R ^ n ≤ Ideal.ofList xs) := rfl

@[simp, grind =]
theorem isGllWitnessAt_iff {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} {xs : List R} :
    IsGllWitnessAt R n xs ↔
      IsListSystemOfParameters R xs ∧ maximalIdeal R ^ n ≤ Ideal.ofList xs := Iff.rfl

/-- Upward monotonicity of `IsGllWitnessAt` in the exponent `n`. -/
theorem IsGllWitnessAt.mono {R : Type u} [CommRing R] [IsLocalRing R] {m n : ℕ} {xs : List R}
    (h : IsGllWitnessAt R m xs) (hmn : m ≤ n) :
    IsGllWitnessAt R n xs :=
  ⟨h.1, (Ideal.pow_le_pow_right hmn).trans h.2⟩

/-- The *generalized Loewy length* $\mathrm{g\ell\ell}(R) \in \mathbb{N}$ of `(R, 𝔪)`. -/
@[expose] noncomputable def gll (R : Type u) [CommRing R] [IsLocalRing R] : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ xs : List R, IsGllWitnessAt R n xs}

/-- Definitional unfolding of `gll`. -/
theorem gll_def (R : Type u) [CommRing R] [IsLocalRing R] :
    gll R = sInf {n : ℕ | 1 ≤ n ∧ ∃ xs : List R, IsGllWitnessAt R n xs} := rfl

/-- `xs : List R` is a *witness to the generalized Loewy length* `gll R` if
`IsGllWitnessAt R (gll R) xs` holds. -/
@[expose] def IsGllWitness (R : Type u) [CommRing R] [IsLocalRing R] (xs : List R) : Prop :=
  IsGllWitnessAt R (gll R) xs

/-- Definitional unfolding of `IsGllWitness`. -/
theorem isGllWitness_def (R : Type u) [CommRing R] [IsLocalRing R] (xs : List R) :
    IsGllWitness R xs = IsGllWitnessAt R (gll R) xs := rfl

@[simp, grind =]
theorem isGllWitness_iff {R : Type u} [CommRing R] [IsLocalRing R] {xs : List R} :
    IsGllWitness R xs ↔ IsGllWitnessAt R (gll R) xs := Iff.rfl

/-- Any `IsGllWitnessAt R n xs` with `1 ≤ n` bounds `gll R` above by `n`. -/
theorem gll_le_of_isGllWitnessAt {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} {xs : List R}
    (hn : 1 ≤ n) (hxs : IsGllWitnessAt R n xs) :
    gll R ≤ n :=
  Nat.sInf_le ⟨hn, xs, hxs⟩

private lemma isGllWitnessAt_map {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {n : ℕ} {xs : List R}
    (hxs : IsGllWitnessAt R n xs) :
    IsGllWitnessAt S n (xs.map e) := by
  refine ⟨(e.isListSystemOfParameters_iff xs).mp hxs.1, ?_⟩
  have hmap : Ideal.ofList (xs.map (e : R → S)) = (Ideal.ofList xs).map (e : R →+* S) :=
    (Ideal.map_ofList (e : R →+* S) xs).symm
  change maximalIdeal S ^ n ≤ Ideal.ofList (xs.map (e : R → S))
  rw [hmap, ← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
  exact Ideal.map_mono hxs.2

/-- Ring isomorphisms between local rings preserve `gll`. -/
theorem gll_congr {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) :
    gll R = gll S := by
  rw [gll_def, gll_def]
  congr 1; ext n
  exact and_congr_right fun _ ↦
    ⟨fun ⟨xs, hxs⟩ ↦ ⟨xs.map e, isGllWitnessAt_map e hxs⟩,
      fun ⟨ys, hys⟩ ↦ ⟨ys.map e.symm, isGllWitnessAt_map e.symm hys⟩⟩

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

variable (R) in
/-- Over any Noetherian local ring `R`, there exist `n ≥ 1` and `xs` with `IsGllWitnessAt R n xs`.
-/
theorem exists_isGllWitnessAt : ∃ n ≥ 1, ∃ xs : List R, IsGllWitnessAt R n xs := by
  obtain ⟨xs, hxs⟩ := exists_isListSystemOfParameters R
  have hprim : IsMaximalPrimary (Ideal.ofList xs) := hxs.isMaximalPrimary_ofList
  obtain ⟨k, hk⟩ := (isMaximalPrimary_iff_exists_maximalIdeal_pow_le hprim.ne_top).mp hprim
  exact ⟨max k 1, le_max_right k 1, xs, hxs,
    (Ideal.pow_le_pow_right (le_max_left k 1)).trans hk⟩

variable (R) in
/-- Over a Noetherian local ring `R`, `1 ≤ gll R`. -/
theorem one_le_gll : 1 ≤ gll R := by
  obtain ⟨n, hn1, xs, hxs⟩ := exists_isGllWitnessAt R
  exact (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∃ ys : List R, IsGllWitnessAt R m ys})
    ⟨n, hn1, xs, hxs⟩).1

variable (R) in
/-- Every Noetherian local ring `R` admits a system of parameters witnessing `gll R`. -/
theorem exists_isGllWitness : ∃ xs : List R, IsGllWitness R xs := by
  obtain ⟨n, hn1, xs, hxs⟩ := exists_isGllWitnessAt R
  exact (Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∃ ys : List R, IsGllWitnessAt R m ys})
    ⟨n, hn1, xs, hxs⟩).2

/-- Upper-bound characterization of `gll` over a Noetherian local ring. -/
theorem gll_le_iff {n : ℕ} :
    gll R ≤ n ↔ 1 ≤ n ∧ ∃ xs : List R, IsGllWitnessAt R n xs :=
  ⟨fun hle ↦ by
      obtain ⟨xs, hxs⟩ := exists_isGllWitness R
      exact ⟨(one_le_gll R).trans hle, xs, hxs.mono hle⟩,
    fun hn ↦ Nat.sInf_le hn⟩

/-- Over a one-dimensional Noetherian local ring `R`, any `z ∈ maximalIdeal R` with
`maximalIdeal R ^ n ≤ Ideal.span {z}` forms a singleton list system of parameters `[z]`. -/
theorem isListSystemOfParameters_singleton_of_maximalIdeal_pow_le (hd : ringKrullDim R = 1)
    {z : R} {n : ℕ} (hz : z ∈ maximalIdeal R) (hpow : maximalIdeal R ^ n ≤ Ideal.span {z}) :
    IsListSystemOfParameters R [z] := by
  have hne_top : Ideal.span {z} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  have hprim : IsMaximalPrimary (Ideal.span {z}) :=
    (isMaximalPrimary_iff_exists_maximalIdeal_pow_le hne_top).mpr ⟨n, hpow⟩
  rw [isListSystemOfParameters_iff_ofList, Ideal.ofList_singleton, List.length_singleton,
    Nat.cast_one]
  exact ⟨inferInstance, isMaximalPrimary_iff.mp hprim, hd.symm⟩

/-- Over a one-dimensional Noetherian local ring `R`, if `1 ≤ n`, `z ∈ maximalIdeal R`, and
`maximalIdeal R ^ n ≤ Ideal.span {z}`, then `gll R ≤ n`. -/
theorem gll_le_of_maximalIdeal_pow_le_span_singleton (hd : ringKrullDim R = 1) {z : R} {n : ℕ}
    (hn : 1 ≤ n) (hz : z ∈ maximalIdeal R) (hpow : maximalIdeal R ^ n ≤ Ideal.span {z}) :
    gll R ≤ n :=
  gll_le_of_isGllWitnessAt hn
    ⟨isListSystemOfParameters_singleton_of_maximalIdeal_pow_le hd hz hpow, by
      rwa [Ideal.ofList_singleton]⟩

/-- Over a one-dimensional Noetherian local ring `R`, there exists `y ∈ maximalIdeal R` with
`IsGllWitness R [y]`. -/
theorem exists_singleton_isGllWitness_of_ringKrullDim_eq_one (hd : ringKrullDim R = 1) :
    ∃ y ∈ maximalIdeal R, IsGllWitness R [y] := by
  obtain ⟨xs, hxs⟩ := exists_isGllWitness R
  have hlen : xs.length = 1 := by
    have h1 : (xs.length : WithBot ℕ∞) = (1 : ℕ) := hxs.1.length_eq_ringKrullDim.trans hd
    exact_mod_cast h1
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨y, hxs.1.mem_maximalIdeal (List.mem_singleton.mpr rfl), hxs⟩

end GeneralizedLoewyLength

/-- Over a regular local ring `R`, `gll R = 1`. -/
@[simp]
theorem gll_eq_one_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    gll R = 1 := by
  obtain ⟨xs, hxs, hspan⟩ :=
    (isRegularLocalRing_iff_exists_isListSystemOfParameters_span_eq (R := R)).mp inferInstance
  refine le_antisymm (gll_le_of_isGllWitnessAt le_rfl ⟨hxs, ?_⟩) (one_le_gll R)
  rw [pow_one, hspan]

/-! ### 3. One-Dimensional Parameter-Ideal Criterion and Canonical-Module Bounds -/

/-- Parameter-ideal criterion for ideals of positive $\delta$-invariant over a one-dimensional
Cohen-Macaulay local ring: if `I ≤ maximalIdeal R` satisfies `0 < auslanderDelta R I`, then `I` is
generated by an `R`-regular element `y ∈ maximalIdeal R` forming a singleton system of parameters.
-/
theorem exists_span_singleton_isSystemOfParameters_of_auslanderDelta_pos
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hd : ringKrullDim R = 1) {I : Ideal R} (hI : I ≤ maximalIdeal R)
    (hpos : 0 < auslanderDelta R I) :
    ∃ y ∈ maximalIdeal R, IsSMulRegular R y ∧
      IsListSystemOfParameters R [y] ∧ I = Ideal.span {y} := by
  have : Module.Finite R I := Module.Finite.of_fg (IsNoetherian.noetherian I)
  have hR_cm : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hdepthR : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = (1 : ℕ) :=
    hR_cm.depth_eq.trans ((Module.supportDim_self_eq_ringKrullDim R).trans hd)
  have h1_le_R : 1 ≤ (maximalIdeal R).depth (ModuleCat.of R R) := by
    change 1 ≤ IsLocalRing.depth (ModuleCat.of R R)
    exact WithBot.coe_le_coe.mp hdepthR.ge
  obtain ⟨a, ha_max, ha_reg⟩ :=
    ((maximalIdeal R).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of R R)).mp h1_le_R
  have ha_I : IsSMulRegular I a := fun x y hxy ↦
    Subtype.ext (ha_reg (congrArg Subtype.val hxy))
  have h1_le_I : 1 ≤ IsLocalRing.depth (ModuleCat.of R I) :=
    ((maximalIdeal R).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of R I)).mpr
      ⟨a, ha_max, ha_I⟩
  have hI_MCM : Module.IsMaximalCohenMacaulay R I :=
    ⟨inferInstance, hd.trans_le (WithBot.coe_le_coe.mpr h1_le_I)⟩
  have hFreeSum : ¬ HasNoFreeDirectSummand R I := fun hno ↦
    Nat.ne_of_gt hpos
      (auslanderDelta_eq_zero_of_surjective hI_MCM hno LinearMap.id Function.surjective_id)
  rw [hasNoFreeDirectSummand_iff, not_not] at hFreeSum
  obtain ⟨p, s, hps⟩ := hFreeSum
  have hp1 : p (s 1) = 1 := LinearMap.congr_fun hps 1
  let y : R := (s 1).1
  have hy_I : y ∈ I := (s 1).2
  have hy_max : y ∈ maximalIdeal R := hI hy_I
  have hy_reg : IsSMulRegular R y := fun r₁ r₂ hr ↦ by
    have hsub : (r₁ - r₂) • s 1 = 0 := Subtype.ext (by
      change (r₁ - r₂) * y = 0
      rw [sub_mul, mul_comm r₁ y, mul_comm r₂ y]
      exact sub_eq_zero.mpr hr)
    have hp_sub : p ((r₁ - r₂) • s 1) = 0 := by rw [hsub, map_zero]
    rw [p.map_smul, hp1, smul_eq_mul, mul_one] at hp_sub
    exact sub_eq_zero.mp hp_sub
  have hI_eq : I = Ideal.span {y} := le_antisymm (fun z hz ↦ by
      let zI : I := ⟨z, hz⟩
      let c : R := p zI
      let w : I := zI - c • s 1
      have hpw : p w = 0 := by simp [w, c, hp1]
      have hcomm : y • w = w.1 • s 1 := Subtype.ext (mul_comm y w.1)
      have hw0 : w.1 = 0 := by
        have h1 := congrArg p hcomm
        rw [p.map_smul, hpw, smul_zero, p.map_smul, hp1, smul_eq_mul, mul_one] at h1
        exact h1.symm
      have hz_eq : y * c = z := by
        have hsub0 : z - c * y = 0 := hw0
        rw [mul_comm y c]
        exact (sub_eq_zero.mp hsub0).symm
      exact Ideal.mem_span_singleton.mpr ⟨c, hz_eq.symm⟩)
    ((Ideal.span_singleton_le_iff_mem _).mpr hy_I)
  have hq_dim : ringKrullDim (R ⧸ Ideal.span {y}) = 0 := by
    have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hy_reg hy_max
    rw [hd] at hdrop
    exact ENat.WithBot.add_one_cancel.mp (hdrop.trans (zero_add 1).symm)
  have hy_sop : IsListSystemOfParameters R [y] :=
    (isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero [y]).mpr
      ⟨List.forall_mem_singleton.mpr hy_max, by rwa [Ideal.ofList_singleton], by simp [hd]⟩
  exact ⟨y, hy_max, hy_reg, hy_sop, hI_eq⟩

/-- An `R`-module `ω` over a local ring `R` is a *Cohen-Macaulay canonical module* if `ω` is
maximal Cohen-Macaulay of finite injective dimension and module type `1`. -/
@[expose] def IsCMCanonicalModule (R : Type u) [CommRing R] [IsLocalRing R] (ω : Type u)
    [AddCommGroup ω] [Module R ω] : Prop :=
  Module.IsMaximalCohenMacaulay R ω ∧
    injectiveDimension (ModuleCat.of R ω) < ⊤ ∧
    IsLocalRing.moduleType (ModuleCat.of R ω) = 1

/-- Definitional unfolding of `IsCMCanonicalModule`. -/
theorem isCMCanonicalModule_def (R : Type u) [CommRing R] [IsLocalRing R] (ω : Type u)
    [AddCommGroup ω] [Module R ω] :
    IsCMCanonicalModule R ω =
      (Module.IsMaximalCohenMacaulay R ω ∧
        injectiveDimension (ModuleCat.of R ω) < ⊤ ∧
        IsLocalRing.moduleType (ModuleCat.of R ω) = 1) := rfl

@[simp, grind =]
theorem isCMCanonicalModule_iff {R : Type u} [CommRing R] [IsLocalRing R] {ω : Type u}
    [AddCommGroup ω] [Module R ω] :
    IsCMCanonicalModule R ω ↔
      Module.IsMaximalCohenMacaulay R ω ∧
        injectiveDimension (ModuleCat.of R ω) < ⊤ ∧
        IsLocalRing.moduleType (ModuleCat.of R ω) = 1 := Iff.rfl

/-- Over an Iwanaga-Gorenstein local ring `R`, `R` is a canonical module over itself. -/
theorem isCMCanonicalModule_self_of_isIwanagaGorenstein (R : Type u) [CommRing R] [IsLocalRing R]
    [TauCeti.IsIwanagaGorenstein R] :
    IsCMCanonicalModule R R := by
  have : IsNoetherianRing R := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  refine ⟨TauCeti.IsIwanagaGorenstein.isMaximalCohenMacaulay_self R, ?_,
    (IsLocalRing.isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp
      inferInstance).2⟩
  exact lt_top_iff_ne_top.mpr
    (CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top.mp inferInstance)

private lemma exists_lift_to_canonical_of_subsingleton_ext {R X ω : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup ω] [Module R ω]
    {y : R} (hy_ω : IsSMulRegular ω y)
    (hExt1 : Subsingleton (Ext (ModuleCat.of R X) (ModuleCat.of R ω) 1))
    (π : X →ₗ[R] R ⧸ Ideal.span {y}) (w : ω) :
    ∃ h : X →ₗ[R] ω, ∀ (x : X) (r : R),
      π x = Ideal.Quotient.mk (Ideal.span {y}) r →
      ∃ u : ω, h x = r • w + y • u := by
  let X₀ := ModuleCat.of R X
  let ω₀ := ModuleCat.of R ω
  let N_y : Submodule R ω := y • (⊤ : Submodule R ω)
  let q : ω →ₗ[R] QuotSMulTop y ω := N_y.mkQ
  have hker :
      Ideal.span {y} ≤ LinearMap.ker (LinearMap.toSpanSingleton R (QuotSMulTop y ω) (q w)) := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change y • N_y.mkQ w = 0
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul w y ⊤ Submodule.mem_top
  let g₀ : R ⧸ Ideal.span {y} →ₗ[R] QuotSMulTop y ω :=
    Submodule.liftQ (Ideal.span {y}) (LinearMap.toSpanSingleton R (QuotSMulTop y ω) (q w)) hker
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (y • 𝟙 ω₀) (ModuleCat.ofHom N_y.mkQ) (ω₀.smulShortComplex y).zero
  have hS_eq : ω₀.smulShortComplex y = S := rfl
  have hSE : S.ShortExact := hS_eq ▸ hy_ω.smulShortComplex_shortExact
  let uHom : X₀ ⟶ S.X₃ := ModuleCat.ofHom (g₀.comp π)
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X₀ hSE (Ext.mk₀ uHom) (zero_add 1)
    (hExt1.elim _ 0)
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective X₀ S.X₂).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx₂
  have hv_comp : v ≫ S.g = uHom := (Ext.mk₀_bijective X₀ S.X₃).1 hx₂
  refine ⟨v.hom, fun x r hπx ↦ ?_⟩
  have hqx : N_y.mkQ (v.hom x) = g₀ (π x) :=
    congrArg (fun k : X₀ ⟶ S.X₃ ↦ k.hom x) hv_comp
  rw [hπx] at hqx
  have hg₀r : g₀ (Ideal.Quotient.mk (Ideal.span {y}) r) = N_y.mkQ (r • w) := by
    change Submodule.liftQ (Ideal.span {y}) _ hker (Submodule.Quotient.mk r) = N_y.mkQ (r • w)
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smul]
  have hsub0 : N_y.mkQ (v.hom x - r • w) = 0 := by rw [map_sub, hqx, hg₀r, sub_self]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub0
  obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hsub0
  exact ⟨u, eq_add_of_sub_eq' hu.symm⟩

/-- Over a one-dimensional Cohen-Macaulay local ring `(R, 𝔪)` admitting a canonical module `ω`
with `𝔪 ≤ Module.traceIdeal R ω`, `R` has finite Auslander index and
`auslanderIndex R ≤ gll R`. -/
theorem hasFiniteAuslanderIndex_and_le_gll_of_maximalIdeal_le_traceIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hd : ringKrullDim R = 1) {ω : Type u} [AddCommGroup ω] [Module R ω]
    (hω : IsCMCanonicalModule R ω) (htrace : maximalIdeal R ≤ Module.traceIdeal R ω) :
    HasFiniteAuslanderIndex R ∧ auslanderIndex R ≤ gll R := by
  set g := gll R
  have hg1 : 1 ≤ g := one_le_gll R
  obtain ⟨y, hy_max, hy_wit⟩ := exists_singleton_isGllWitness_of_ringKrullDim_eq_one hd
  have hy_sop : IsListSystemOfParameters R [y] := hy_wit.1
  have hy_pow : maximalIdeal R ^ g ≤ Ideal.span {y} := by
    simpa [Ideal.ofList_singleton] using hy_wit.2
  have hy_reg : IsSMulRegular R y := ((isRegular_cons_iff R y []).mp hy_sop.isRegular).1
  have : Module.Finite R ω := hω.1.finite
  have : Nontrivial ω :=
    (IsLocalRing.moduleType_pos_iff (ModuleCat.of R ω)).mp (hω.2.2 ▸ Nat.zero_lt_one)
  have hω_supp : Module.supportDim R ω = 1 := hω.1.supportDim_eq_ringKrullDim.trans hd
  have hy_ω : IsSMulRegular ω y := by
    have hreg_seq := hω.1.isCohenMacaulay.isRegular_of_le_radical (rs := [y])
      (List.forall_mem_singleton.mpr hy_max)
      (hy_sop.radical_ofList_eq_maximalIdeal ▸ Ideal.radical_mono le_sup_left)
      (by simp [hω_supp])
    exact ((isRegular_cons_iff ω y []).mp hreg_seq).1
  have hdepthR : IsLocalRing.depth (ModuleCat.of R R) = (1 : ℕ) :=
    WithBot.coe_eq_coe.mp
      ((TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance).depth_eq.trans
        ((Module.supportDim_self_eq_ringKrullDim R).trans hd))
  have hinj_ω : injectiveDimension (ModuleCat.of R ω) = (1 : ℕ) := by
    rw [IsLocalRing.injectiveDimension_eq_depth_self (ModuleCat.of R ω) (ne_of_lt hω.2.1),
      hdepthR]
    rfl
  suffices hdelta_y : 0 < auslanderDelta R (R ⧸ Ideal.span {y}) by
    have hle_g := auslanderDelta_quotient_le_of_le hy_pow
    have hdelta_g : auslanderDelta R (R ⧸ maximalIdeal R ^ g) = 1 :=
      auslanderDelta_quotient_maximalIdeal_pow_pos_iff.mp (lt_of_lt_of_le hdelta_y hle_g)
    have hfin : HasFiniteAuslanderIndex R := ⟨g, hg1, hdelta_g⟩
    exact ⟨hfin, (auslanderIndex_le_iff hfin).mpr ⟨hg1, hdelta_g⟩⟩
  by_contra hnot_pos
  have h0 : auslanderDelta R (R ⧸ Ideal.span {y}) = 0 := by omega
  rcases h0 ▸ isAuslanderDeltaPresentation_auslanderDelta (R := R) (R ⧸ Ideal.span {y}) with
    ⟨X, iGX, iMX, ⟨hXMCM, hXNoFree⟩, f, hf⟩
  let π : X →ₗ[R] R ⧸ Ideal.span {y} := f.comp (LinearMap.inl R X (Fin 0 → R))
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨⟨x, v⟩, hxv⟩ := hf q
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv] at hxv
    exact ⟨x, hxv⟩
  have hy_ne_top : Ideal.span {y} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hy_max)
  have : Nontrivial (R ⧸ Ideal.span {y}) := Ideal.Quotient.nontrivial_iff.mpr hy_ne_top
  have : Module.Finite R X := hXMCM.finite
  have : Nontrivial X := hπ.nontrivial
  have hdepthX : IsLocalRing.depth (ModuleCat.of R X) = (1 : ℕ) :=
    WithBot.coe_eq_coe.mp (hXMCM.depth_eq_ringKrullDim.trans hd)
  have hExt1 : Subsingleton (Ext (ModuleCat.of R X) (ModuleCat.of R ω) 1) :=
    ModuleCat.subsingleton_ext_of_depth_eq hinj_ω hdepthX (by omega)
  obtain ⟨e, he⟩ := hπ 1
  have hπe : π e = Ideal.Quotient.mk (Ideal.span {y}) 1 := he
  by_cases htop : Module.traceIdeal R ω = ⊤
  · have h1_mem : (1 : R) ∈ Module.traceIdeal R ω := htop ▸ Submodule.mem_top
    obtain ⟨k, φ, w, hsum⟩ := Module.mem_traceIdeal_iff.mp h1_mem
    choose h hh using fun i : Fin k ↦
      exists_lift_to_canonical_of_subsingleton_ext hy_ω hExt1 π (w i)
    let α : X →ₗ[R] R := ∑ i : Fin k, (φ i).comp (h i)
    choose u hu using fun i : Fin k ↦ hh i e 1 hπe
    have hαe : α e = 1 + y * ∑ i : Fin k, φ i (u i) := by
      simp only [α, LinearMap.sum_apply, LinearMap.comp_apply]
      calc
        ∑ i : Fin k, φ i (h i e)
            = ∑ i : Fin k, (φ i (w i) + y * φ i (u i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hu i, one_smul, map_add, LinearMap.map_smul, smul_eq_mul]
        _ = (∑ i : Fin k, φ i (w i)) + y * ∑ i : Fin k, φ i (u i) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 1 + y * ∑ i : Fin k, φ i (u i) := by rw [hsum]
    have hαe_mem : α e ∈ maximalIdeal R :=
      (hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal.mp hXNoFree)
        (Module.apply_mem_traceIdeal α e)
    have hy_term_mem : y * ∑ i : Fin k, φ i (u i) ∈ maximalIdeal R :=
      Ideal.mul_mem_right _ _ hy_max
    have h1_max : (1 : R) ∈ maximalIdeal R := by
      have hsub := (maximalIdeal R).sub_mem hαe_mem hy_term_mem
      rwa [hαe, add_sub_cancel_right] at hsub
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
  · have htr_eq : Module.traceIdeal R ω = maximalIdeal R :=
      ((maximalIdeal.isMaximal R).eq_of_le htop htrace).symm
    obtain ⟨k, φ, w, hsum⟩ := Module.mem_traceIdeal_iff.mp (htrace hy_max)
    choose h hh using fun i : Fin k ↦
      exists_lift_to_canonical_of_subsingleton_ext hy_ω hExt1 π (w i)
    let α : X →ₗ[R] R := ∑ i : Fin k, (φ i).comp (h i)
    have hdiv : ∀ x : X, ∃ q : R, y * q = α x := fun x ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (π x)
      choose u hu using fun i : Fin k ↦ hh i x r hr.symm
      refine ⟨r + ∑ i : Fin k, φ i (u i), ?_⟩
      simp only [α, LinearMap.sum_apply, LinearMap.comp_apply]
      calc
        y * (r + ∑ i : Fin k, φ i (u i))
            = r * (∑ i : Fin k, φ i (w i)) + y * ∑ i : Fin k, φ i (u i) := by
              rw [mul_add, hsum, mul_comm y r]
        _ = ∑ i : Fin k, (r * φ i (w i) + y * φ i (u i)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
        _ = ∑ i : Fin k, φ i (h i x) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hu i, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    choose qFun hqFun using hdiv
    let α' : X →ₗ[R] R :=
      { toFun := qFun
        map_add' := fun x₁ x₂ ↦ hy_reg (by
          change y * qFun (x₁ + x₂) = y * (qFun x₁ + qFun x₂)
          rw [mul_add, hqFun, hqFun, hqFun, α.map_add])
        map_smul' := fun r x ↦ hy_reg (by
          change y * qFun (r • x) = y * (r * qFun x)
          rw [← mul_assoc, mul_comm y r, mul_assoc, hqFun, hqFun, α.map_smul, smul_eq_mul]) }
    choose ue hue using fun i : Fin k ↦ hh i e 1 hπe
    have hαe : y * α' e = y * (1 + ∑ i : Fin k, φ i (ue i)) := by
      change y * qFun e = _
      rw [hqFun e]
      simp only [α, LinearMap.sum_apply, LinearMap.comp_apply]
      calc
        ∑ i : Fin k, φ i (h i e)
            = ∑ i : Fin k, (φ i (w i) + y * φ i (ue i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hue i, one_smul, map_add, LinearMap.map_smul, smul_eq_mul]
        _ = (∑ i : Fin k, φ i (w i)) + y * ∑ i : Fin k, φ i (ue i) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = y * (1 + ∑ i : Fin k, φ i (ue i)) := by rw [hsum, mul_add, mul_one]
    have hα'e_eq : α' e = 1 + ∑ i : Fin k, φ i (ue i) := hy_reg hαe
    have hα'e_mem : α' e ∈ maximalIdeal R :=
      (hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal.mp hXNoFree)
        (Module.apply_mem_traceIdeal α' e)
    have hsum_mem : ∑ i : Fin k, φ i (ue i) ∈ maximalIdeal R := by
      rw [← htr_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Module.apply_mem_traceIdeal (φ i) (ue i)
    have h1_max : (1 : R) ∈ maximalIdeal R := by
      have hsub := (maximalIdeal R).sub_mem hα'e_mem hsum_mem
      rwa [hα'e_eq, add_sub_cancel_right] at hsub
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)

/-- Gorenstein specialization of Ding's inequality in dimension one. -/
theorem hasFiniteAuslanderIndex_and_le_gll_of_isIwanagaGorenstein
    {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.IsIwanagaGorenstein R]
    (hd : ringKrullDim R = 1) :
    HasFiniteAuslanderIndex R ∧ auslanderIndex R ≤ gll R := by
  have : IsNoetherianRing R := TauCeti.IsIwanagaGorenstein.isNoetherianRing (A := R)
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
      (TauCeti.IsIwanagaGorenstein.isCohenMacaulayModule_self (R := R))
  exact hasFiniteAuslanderIndex_and_le_gll_of_maximalIdeal_le_traceIdeal hd
    (isCMCanonicalModule_self_of_isIwanagaGorenstein R)
    (by rw [Module.traceIdeal_self]; exact le_top)

end Papers.arxiv_2308_14932
