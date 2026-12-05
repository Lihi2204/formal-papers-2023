module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep K. Rai, "Bogomolov multiplier of
   Lie algebras", arXiv:2301.01963, https://arxiv.org/abs/2301.01963, DOI:
   https://doi.org/10.1016/j.laa.2023.04.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01963.HopfFormula

/-!
# Exact Sequence for the Bogomolov Multiplier (`arXiv:2301.01963`, Theorem `\ref{thm0}`)

This module formalizes Theorem `\ref{thm0}` from Section 3 of Pradeep K. Rai,
*Bogomolov multiplier of Lie Algebras* (`main.tex`):

* **Unconditional Hopf-quotient exact sequence**
  (`Papers.arxiv_2301_01963.bogomolovHopf_exact_sequence`):
  exactness of `0 → (R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ → (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩ →
  (F' ∩ T) ⧸ ⟨K(F) ∩ T⟩ → (M ∩ L') ⧸ ⟨K(L) ∩ M⟩ → 0` for any Lie algebra `L` over a field `Ω`
  (Rostami--Parvizi--Niroomand Proposition 4.3).
* **Repaired Theorem `\ref{thm0}`** (`Papers.arxiv_2301_01963.bogomolovExactSequence_repaired`,
  `Papers.arxiv_2301_01963.bogomolovQuotEquivRightOfSubsingleton`): exactness of
  `0 → (R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ → B₀(L) → B₀(L ⧸ M) → (M ∩ L') ⧸ ⟨K(L) ∩ M⟩ → 0` under
  the repaired finite-dimensionality hypothesis `[FiniteDimensional Ω L]`, and the resulting
  quotient isomorphism `B₀(L ⧸ M) ≃ₗ[Ω] (M ∩ L') ⧸ ⟨K(L) ∩ M⟩` when `B₀(L) = 0`.

## Main declarations

* `Papers.arxiv_2301_01963.bogomolovExactLeftNum`,
  `Papers.arxiv_2301_01963.BogomolovExactLeftQuot`,
  `Papers.arxiv_2301_01963.BogomolovExactRightQuot`.
* `Papers.arxiv_2301_01963.bogomolovHopfMap₁`,
  `Papers.arxiv_2301_01963.bogomolovHopfMap₂`,
  `Papers.arxiv_2301_01963.bogomolovHopfMap₃`,
  `Papers.arxiv_2301_01963.bogomolovHopf_exact_sequence`.
* `Papers.arxiv_2301_01963.bogomolovExactMap₁`,
  `Papers.arxiv_2301_01963.bogomolovExactMap₂`,
  `Papers.arxiv_2301_01963.bogomolovExactMap₃`,
  `Papers.arxiv_2301_01963.bogomolovExactSequence_repaired`,
  `Papers.arxiv_2301_01963.bogomolovQuotEquivRightOfSubsingleton`.

## Source correspondence

* `main.tex`:
  Theorem `\ref{thm0}` (lines 358–363).

## Formalization Notes

* Theorem `\ref{thm0}` (`main.tex:358-363`) omits `[FiniteDimensional Ω L]`; see
  `README.md#formalization-notes` and `Papers/arxiv_2301_01963/Errata.lean`.
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Exact Sequence for the Bogomolov Multiplier (`\ref{thm0}`) -/

section ExactSequenceThm0

variable {Ω L : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L]

/-- Left term numerator `R ∩ ⟨K(F) ∩ T⟩`, where `R = π.ker` and `T = (M.mkQ.comp π).ker`. -/
noncomputable def bogomolovExactLeftNum {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) : Submodule Ω (FreeLieAlgebra Ω X) :=
  π.ker.toSubmodule ⊓ commutingBracketSubmodule (M.mkQ.comp π)

/-- Definitional expansion of `LieAlgebra.bogomolovExactLeftNum`. -/
theorem bogomolovExactLeftNum_def {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    bogomolovExactLeftNum π M =
      π.ker.toSubmodule ⊓ commutingBracketSubmodule (M.mkQ.comp π) := by rfl

@[simp, grind =]
theorem mem_bogomolovExactLeftNum_iff {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) (x : FreeLieAlgebra Ω X) :
    x ∈ bogomolovExactLeftNum π M ↔
      x ∈ π.ker ∧ x ∈ commutingBracketSubmodule (M.mkQ.comp π) := by
  exact Iff.rfl

/-- `bogomolovExactLeftNum π M` is contained in `hopfNum π`. -/
theorem bogomolovExactLeftNum_le_hopfNum {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    bogomolovExactLeftNum π M ≤ hopfNum π := by
  intro x ⟨hxR, hxT⟩
  rw [mem_hopfNum_iff]
  have hxT' := commutingBracketSubmodule_le_hopfNum (M.mkQ.comp π) hxT
  rw [mem_hopfNum_iff] at hxT'
  exact ⟨hxT'.1, hxR⟩

/-- `commutingBracketSubmodule π` is contained in `bogomolovExactLeftNum π M`. -/
theorem commutingBracketSubmodule_le_exactLeftNum {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    commutingBracketSubmodule π ≤ bogomolovExactLeftNum π M := by
  rw [commutingBracketSubmodule_def]
  refine le_inf (bracketSpanSubmodule_le_self _) ?_
  rw [commutingBracketSubmodule_def, bracketSpanSubmodule_def, bracketSpanSubmodule_def]
  apply Submodule.span_mono
  rintro x ⟨hxK, hxR⟩
  refine ⟨hxK, ?_⟩
  change M.mkQ (π x) = 0
  rw [LieHom.mem_ker.mp hxR, map_zero]

/-- Left quotient `(R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩` in the Bogomolov quotient exact sequence. -/
noncomputable abbrev BogomolovExactLeftQuot {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) : Type _ :=
  bogomolovExactLeftNum π M ⧸
    (commutingBracketSubmodule π).comap (bogomolovExactLeftNum π M).subtype

/-- Right quotient `(M ∩ L') ⧸ ⟨K(L) ∩ M⟩` in the Bogomolov quotient exact sequence. -/
noncomputable abbrev BogomolovExactRightQuot (M : LieIdeal Ω L) : Type _ :=
  ↥(M ⊓ derivedSeries Ω L 1) ⧸
    (bracketSpanSubmodule Ω L M.toSubmodule).comap (M ⊓ derivedSeries Ω L 1).toSubmodule.subtype

/-- Inclusion map `(R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ →ₗ[Ω] (F' ∩ R) ⧸ ⟨K(F) ∩ R⟩`. -/
noncomputable def bogomolovHopfMap₁ {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    BogomolovExactLeftQuot π M →ₗ[Ω] BogomolovHopfQuotient π :=
  Submodule.mapQ _ _ (Submodule.inclusion (bogomolovExactLeftNum_le_hopfNum π M)) fun x hx ↦ by
    simpa [Submodule.mem_comap] using hx

@[simp, grind =]
theorem bogomolovHopfMap₁_mk {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) (x : bogomolovExactLeftNum π M) :
    bogomolovHopfMap₁ π M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, bogomolovExactLeftNum_le_hopfNum π M x.2⟩ := by rfl

/-- Inclusion map `(F' ∩ R) ⧸ ⟨K(F) ∩ R⟩ →ₗ[Ω] (F' ∩ T) ⧸ ⟨K(F) ∩ T⟩`. -/
noncomputable def bogomolovHopfMap₂ {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    BogomolovHopfQuotient π →ₗ[Ω] BogomolovHopfQuotient (M.mkQ.comp π) :=
  have hnum : hopfNum π ≤ hopfNum (M.mkQ.comp π) := fun x hx ↦ by
    rw [mem_hopfNum_iff] at hx ⊢
    exact ⟨hx.1, by change M.mkQ (π x) = 0; rw [LieHom.mem_ker.mp hx.2, map_zero]⟩
  Submodule.mapQ _ _ (Submodule.inclusion hnum) <| by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion] at hx ⊢
    exact (commutingBracketSubmodule_le_exactLeftNum π M hx).2

@[simp, grind =]
theorem bogomolovHopfMap₂_mk {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) (x : hopfNum π) :
    bogomolovHopfMap₂ π M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨x.1, (mem_hopfNum_iff (M.mkQ.comp π) x.1).mpr
          ⟨((mem_hopfNum_iff π x.1).mp x.2).1, by
            change M.mkQ (π x.1) = 0
            rw [LieHom.mem_ker.mp ((mem_hopfNum_iff π x.1).mp x.2).2, map_zero]⟩⟩ := by
  rfl

private theorem map_commutingBracket_mem_bracketSpanSubmodule {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (M : LieIdeal Ω L)
    {z : FreeLieAlgebra Ω X} (hz : z ∈ commutingBracketSubmodule (M.mkQ.comp π)) :
    π z ∈ bracketSpanSubmodule Ω L M.toSubmodule := by
  rw [commutingBracketSubmodule_def, bracketSpanSubmodule_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨hK, huv⟩
    rw [LieAlgebra.mem_commutatorSet_iff] at hK
    obtain ⟨u, v, rfl⟩ := hK
    change ⁅u, v⁆ ∈ (M.mkQ.comp π).ker at huv
    rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, π.map_lie] at huv
    rw [π.map_lie]
    exact bracket_mem_bracketSpanSubmodule huv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Quotient projection `(F' ∩ T) ⧸ ⟨K(F) ∩ T⟩ →ₗ[Ω] (M ∩ L') ⧸ ⟨K(L) ∩ M⟩` induced by `π`. -/
noncomputable def bogomolovHopfMap₃ {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) :
    BogomolovHopfQuotient (M.mkQ.comp π) →ₗ[Ω] BogomolovExactRightQuot M :=
  let πSub : hopfNum (M.mkQ.comp π) →ₗ[Ω] ↥(M ⊓ derivedSeries Ω L 1) :=
    { toFun := fun x ↦
        ⟨π x.1, (LieIdeal.mkQ_eq_zero M).mp ((mem_hopfNum_iff _ _).mp x.2).2,
          (LieIdeal.derivedSeries_map_le (f := π) 1)
            (LieIdeal.mem_map ((mem_hopfNum_iff _ _).mp x.2).1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add π _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul π r _) }
  Submodule.mapQ _ _ πSub <| by
    intro ⟨x, _⟩ hxK
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hxK ⊢
    exact map_commutingBracket_mem_bracketSpanSubmodule π M hxK

@[simp, grind =]
theorem bogomolovHopfMap₃_mk {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) (x : hopfNum (M.mkQ.comp π)) :
    bogomolovHopfMap₃ π M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨π x.1, (LieIdeal.mkQ_eq_zero M).mp ((mem_hopfNum_iff _ _).mp x.2).2,
          (LieIdeal.derivedSeries_map_le (f := π) 1)
            (LieIdeal.mem_map ((mem_hopfNum_iff _ _).mp x.2).1)⟩ := by rfl

private theorem bogomolovHopfMap₁_injective {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (M : LieIdeal Ω L) : Function.Injective (bogomolovHopfMap₁ π M) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, bogomolovHopfMap₁, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  simpa [Submodule.mem_comap] using hq

private theorem range_bogomolovHopfMap₁_eq_ker_bogomolovHopfMap₂ {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (M : LieIdeal Ω L) :
    LinearMap.range (bogomolovHopfMap₁ π M) = LinearMap.ker (bogomolovHopfMap₂ π M) := by
  ext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨hxD, hxR⟩ := (mem_hopfNum_iff π x).mp hx
  simp only [LinearMap.mem_range, LinearMap.mem_ker, bogomolovHopfMap₁, bogomolovHopfMap₂,
    Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨q₀, hq₀⟩
    obtain ⟨⟨y, hyR, hyT⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hq₀
    have hdiff : x - y ∈ commutingBracketSubmodule π := by
      have hneg := Submodule.neg_mem _ hq₀
      simpa [Submodule.mem_comap, neg_sub] using hneg
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion]
    have hx_eq : x = (x - y) + y := by abel
    rw [hx_eq]
    exact Submodule.add_mem _ (commutingBracketSubmodule_le_exactLeftNum π M hdiff).2 hyT
  · intro hxT
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_inclusion] at hxT
    refine ⟨Submodule.Quotient.mk ⟨x, hxR, hxT⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    rfl

private theorem range_bogomolovHopfMap₂_eq_ker_bogomolovHopfMap₃ {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    LinearMap.range (bogomolovHopfMap₂ π M) = LinearMap.ker (bogomolovHopfMap₃ π M) := by
  ext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨hxD, hxT⟩ := (mem_hopfNum_iff (M.mkQ.comp π) x).mp hx
  simp only [LinearMap.mem_range, LinearMap.mem_ker, bogomolovHopfMap₂, bogomolovHopfMap₃,
    Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨q₀, hq₀⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨_, hyR⟩ := (mem_hopfNum_iff π y).mp hy
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hq₀
    have hdiff : x - y ∈ commutingBracketSubmodule (M.mkQ.comp π) := by
      have hneg := Submodule.neg_mem _ hq₀
      simpa [Submodule.mem_comap, neg_sub] using hneg
    simp only [Submodule.mem_comap]
    change π x ∈ bracketSpanSubmodule Ω L M.toSubmodule
    have hxy : π x - π y = π (x - y) := (map_sub π x y).symm
    have hy0 : π y = 0 := LieHom.mem_ker.mp hyR
    rw [hy0, sub_zero] at hxy
    rw [hxy]
    exact map_commutingBracket_mem_bracketSpanSubmodule π M hdiff
  · intro hπx
    simp only [Submodule.mem_comap] at hπx
    change π x ∈ bracketSpanSubmodule Ω L M.toSubmodule at hπx
    have hlift : ∀ z ∈ bracketSpanSubmodule Ω L M.toSubmodule,
        ∃ k ∈ commutingBracketSubmodule (M.mkQ.comp π), π k = z := by
      intro z hz
      rw [bracketSpanSubmodule_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨hK, hmM⟩
        rw [LieAlgebra.mem_commutatorSet_iff] at hK
        obtain ⟨m₁, m₂, rfl⟩ := hK
        obtain ⟨a, rfl⟩ := hπ m₁
        obtain ⟨b, rfl⟩ := hπ m₂
        refine ⟨⁅a, b⁆, ?_, π.map_lie a b⟩
        rw [commutingBracketSubmodule_def]
        refine bracket_mem_bracketSpanSubmodule ?_
        change M.mkQ (π ⁅a, b⁆) = 0
        rw [π.map_lie, LieIdeal.mkQ_eq_zero]
        exact hmM
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero π⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨k₁, hk₁, hπ₁⟩ := ha
        obtain ⟨k₂, hk₂, hπ₂⟩ := hb
        exact ⟨k₁ + k₂, Submodule.add_mem _ hk₁ hk₂, by rw [map_add, hπ₁, hπ₂]⟩
      | smul r _ _ ha =>
        obtain ⟨k₁, hk₁, hπ₁⟩ := ha
        exact ⟨r • k₁, Submodule.smul_mem _ r hk₁, by rw [map_smul, hπ₁]⟩
    obtain ⟨k, hkK, hπk⟩ := hlift (π x) hπx
    have hkD : k ∈ derivedSeries Ω (FreeLieAlgebra Ω X) 1 :=
      ((mem_hopfNum_iff _ _).mp (commutingBracketSubmodule_le_hopfNum (M.mkQ.comp π) hkK)).1
    have hxkR : x - k ∈ π.ker := by
      rw [LieHom.mem_ker, map_sub, hπk, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨x - k, (mem_hopfNum_iff π _).mpr ⟨sub_mem hxD hkD, hxkR⟩⟩, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
    simpa [Submodule.mem_comap, show (x - k) - x = -k by abel] using Submodule.neg_mem _ hkK

private theorem bogomolovHopfMap₃_surjective {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    Function.Surjective (bogomolovHopfMap₃ π M) := by
  intro y
  obtain ⟨⟨z, hzM, hzD⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← LieIdeal.derivedSeries_map_eq 1 hπ] at hzD
  obtain ⟨⟨x, hxD⟩, hxz⟩ := LieIdeal.mem_map_of_surjective hπ hzD
  have hxT : x ∈ (M.mkQ.comp π).ker := by
    rw [LieHom.mem_ker, LieHom.comp_apply, show π x = z from hxz, LieIdeal.mkQ_eq_zero]
    exact hzM
  refine ⟨Submodule.Quotient.mk ⟨x, (mem_hopfNum_iff (M.mkQ.comp π) x).mpr ⟨hxD, hxT⟩⟩, ?_⟩
  rw [bogomolovHopfMap₃, Submodule.mapQ_apply]
  congr 1
  exact Subtype.ext hxz

/-- Unconditional Hopf-quotient exact sequence (without assuming finite dimensionality). -/
theorem bogomolovHopf_exact_sequence {X : Type*} (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L)
    (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    Function.Injective (bogomolovHopfMap₁ π M) ∧
      LinearMap.range (bogomolovHopfMap₁ π M) = LinearMap.ker (bogomolovHopfMap₂ π M) ∧
      LinearMap.range (bogomolovHopfMap₂ π M) = LinearMap.ker (bogomolovHopfMap₃ π M) ∧
      Function.Surjective (bogomolovHopfMap₃ π M) :=
  ⟨bogomolovHopfMap₁_injective π M,
    range_bogomolovHopfMap₁_eq_ker_bogomolovHopfMap₂ π M,
    range_bogomolovHopfMap₂_eq_ker_bogomolovHopfMap₃ π hπ M,
    bogomolovHopfMap₃_surjective π hπ M⟩

/-- Left map `(R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ →ₗ[Ω] B₀(L)` in the cohomological Bogomolov exact
sequence. -/
noncomputable def bogomolovExactMap₁ [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    BogomolovExactLeftQuot π M →ₗ[Ω] bogomolovCohomology Ω L :=
  (bogomolovCohomologyEquivHopfQuotient π hπ).symm.toLinearMap.comp (bogomolovHopfMap₁ π M)

/-- Definitional expansion of `Papers.arxiv_2301_01963.bogomolovExactMap₁`. -/
theorem bogomolovExactMap₁_def [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    bogomolovExactMap₁ π hπ M =
      (bogomolovCohomologyEquivHopfQuotient π hπ).symm.toLinearMap.comp
        (bogomolovHopfMap₁ π M) := by rfl

/-- Middle map `B₀(L) →ₗ[Ω] B₀(L ⧸ M)` in the cohomological Bogomolov exact sequence. -/
noncomputable def bogomolovExactMap₂ [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    bogomolovCohomology Ω L →ₗ[Ω] bogomolovCohomology Ω (L ⧸ M) :=
  have _ : FiniteDimensional Ω (L ⧸ M) := Module.Finite.quotient Ω _
  (bogomolovCohomologyEquivHopfQuotient (M.mkQ.comp π)
      (M.surjective_mkQ.comp hπ)).symm.toLinearMap.comp
    ((bogomolovHopfMap₂ π M).comp (bogomolovCohomologyEquivHopfQuotient π hπ).toLinearMap)

/-- Definitional expansion of `Papers.arxiv_2301_01963.bogomolovExactMap₂`. -/
theorem bogomolovExactMap₂_def [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    bogomolovExactMap₂ π hπ M =
      have _ : FiniteDimensional Ω (L ⧸ M) := Module.Finite.quotient Ω _
      (bogomolovCohomologyEquivHopfQuotient (M.mkQ.comp π)
          (M.surjective_mkQ.comp hπ)).symm.toLinearMap.comp
        ((bogomolovHopfMap₂ π M).comp
          (bogomolovCohomologyEquivHopfQuotient π hπ).toLinearMap) := by rfl

/-- Right map `B₀(L ⧸ M) →ₗ[Ω] (M ∩ L') ⧸ ⟨K(L) ∩ M⟩` in the cohomological Bogomolov exact
sequence. -/
noncomputable def bogomolovExactMap₃ [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    bogomolovCohomology Ω (L ⧸ M) →ₗ[Ω] BogomolovExactRightQuot M :=
  have _ : FiniteDimensional Ω (L ⧸ M) := Module.Finite.quotient Ω _
  (bogomolovHopfMap₃ π M).comp
    (bogomolovCohomologyEquivHopfQuotient (M.mkQ.comp π)
      (M.surjective_mkQ.comp hπ)).toLinearMap

/-- Definitional expansion of `Papers.arxiv_2301_01963.bogomolovExactMap₃`. -/
theorem bogomolovExactMap₃_def [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    bogomolovExactMap₃ π hπ M =
      have _ : FiniteDimensional Ω (L ⧸ M) := Module.Finite.quotient Ω _
      (bogomolovHopfMap₃ π M).comp
        (bogomolovCohomologyEquivHopfQuotient (M.mkQ.comp π)
          (M.surjective_mkQ.comp hπ)).toLinearMap := by rfl

private lemma exact_transfer_of_equiv {A₁ A₂ A₃ A₄ B₂ B₃ : Type*}
    [AddCommGroup A₁] [Module Ω A₁] [AddCommGroup A₂] [Module Ω A₂]
    [AddCommGroup A₃] [Module Ω A₃] [AddCommGroup A₄] [Module Ω A₄]
    [AddCommGroup B₂] [Module Ω B₂] [AddCommGroup B₃] [Module Ω B₃]
    (h₁ : A₁ →ₗ[Ω] A₂) (h₂ : A₂ →ₗ[Ω] A₃) (h₃ : A₃ →ₗ[Ω] A₄)
    (hex : Function.Injective h₁ ∧ LinearMap.range h₁ = LinearMap.ker h₂ ∧
      LinearMap.range h₂ = LinearMap.ker h₃ ∧ Function.Surjective h₃)
    (e₂ : B₂ ≃ₗ[Ω] A₂) (e₃ : B₃ ≃ₗ[Ω] A₃) :
    Function.Injective (e₂.symm.toLinearMap.comp h₁) ∧
      LinearMap.range (e₂.symm.toLinearMap.comp h₁) =
        LinearMap.ker (e₃.symm.toLinearMap.comp (h₂.comp e₂.toLinearMap)) ∧
      LinearMap.range (e₃.symm.toLinearMap.comp (h₂.comp e₂.toLinearMap)) =
        LinearMap.ker (h₃.comp e₃.toLinearMap) ∧
      Function.Surjective (h₃.comp e₃.toLinearMap) := by
  obtain ⟨h1, h12, h23, h3⟩ := hex
  refine ⟨e₂.symm.injective.comp h1, ?_, ?_, h3.comp e₃.surjective⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨a, rfl⟩
      rw [e₂.apply_symm_apply]
      have hker : h₁ a ∈ LinearMap.ker h₂ := h12 ▸ LinearMap.mem_range_self _ a
      rw [LinearMap.mem_ker.mp hker, map_zero]
    · intro hx
      have hx' : h₂ (e₂ x) = 0 := e₃.symm.injective (hx.trans (map_zero _).symm)
      have hmem : e₂ x ∈ LinearMap.range h₁ := h12 ▸ hx'
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, e₂.injective (by rw [e₂.apply_symm_apply, ha])⟩
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      rw [e₃.apply_symm_apply]
      exact LinearMap.mem_ker.mp (h23 ▸ LinearMap.mem_range_self _ (e₂ x))
    · intro hy
      have hmem : e₃ y ∈ LinearMap.range h₂ := h23 ▸ hy
      obtain ⟨z, hz⟩ := hmem
      refine ⟨e₂.symm z, e₃.injective ?_⟩
      rw [e₃.apply_symm_apply, e₂.apply_symm_apply, hz]

/-- For a finite-dimensional Lie algebra `L` over `Ω` with free presentation
`π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L` (`R = π.ker`) and ideal `M` (`T = (M.mkQ.comp π).ker`), the
cohomological Bogomolov sequence
`0 → (R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ → B₀(L) → B₀(L ⧸ M) → (M ∩ L') ⧸ ⟨K(L) ∩ M⟩ → 0`
is exact. (See `README.md#formalization-notes` and `Errata.lean` for failure when
`[FiniteDimensional Ω L]` is
omitted.) -/
theorem bogomolovExactSequence_repaired [FiniteDimensional Ω L] {X : Type*}
    (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L) (hπ : Function.Surjective π) (M : LieIdeal Ω L) :
    Function.Injective (bogomolovExactMap₁ π hπ M) ∧
      LinearMap.range (bogomolovExactMap₁ π hπ M) = LinearMap.ker (bogomolovExactMap₂ π hπ M) ∧
      LinearMap.range (bogomolovExactMap₂ π hπ M) = LinearMap.ker (bogomolovExactMap₃ π hπ M) ∧
      Function.Surjective (bogomolovExactMap₃ π hπ M) := by
  have _ : FiniteDimensional Ω (L ⧸ M) := Module.Finite.quotient Ω _
  exact exact_transfer_of_equiv (bogomolovHopfMap₁ π M) (bogomolovHopfMap₂ π M)
    (bogomolovHopfMap₃ π M) (bogomolovHopf_exact_sequence π hπ M)
    (bogomolovCohomologyEquivHopfQuotient π hπ)
    (bogomolovCohomologyEquivHopfQuotient (M.mkQ.comp π) (M.surjective_mkQ.comp hπ))

/-- Quotient isomorphism from `bogomolovExactSequence_repaired` when `B₀(L) = 0`:
`B₀(L ⧸ M) ≃ₗ[Ω] (M ∩ L') ⧸ ⟨K(L) ∩ M⟩`. -/
noncomputable def bogomolovQuotEquivRightOfSubsingleton [FiniteDimensional Ω L]
    (hL : Subsingleton (bogomolovCohomology Ω L)) (M : LieIdeal Ω L) :
    bogomolovCohomology Ω (L ⧸ M) ≃ₗ[Ω] BogomolovExactRightQuot M := by
  let π : FreeLieAlgebra Ω L →ₗ⁅Ω⁆ L := FreeLieAlgebra.lift Ω id
  have hπ : Function.Surjective π := fun x ↦ ⟨FreeLieAlgebra.of Ω x, by simp [π]⟩
  obtain ⟨_, _, h23, h3⟩ := bogomolovExactSequence_repaired π hπ M
  have hrange : LinearMap.range (bogomolovExactMap₂ π hπ M) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  have hinj : Function.Injective (bogomolovExactMap₃ π hπ M) :=
    LinearMap.ker_eq_bot.mp (h23.symm.trans hrange)
  exact LinearEquiv.ofBijective (bogomolovExactMap₃ π hπ M) ⟨hinj, h3⟩

end ExactSequenceThm0

end Papers.arxiv_2301_01963
