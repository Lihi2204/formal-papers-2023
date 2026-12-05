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

public import Papers.arxiv_2301_01963.Applications

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-!
# Formalization Notes Counterexamples (`arXiv:2301.01963`, Theorems `\ref{thm9}` and `\ref{thm0}`)

This module provides compiling counterexamples under standard Lean axioms for the two omissions of
finite-dimensionality in Pradeep K. Rai, *Bogomolov multiplier of Lie Algebras*
(`main.tex`):

1. **Theorem `\ref{thm9}` (`main.tex:315-323`)**: claims without finite-dimensionality that
   `(L' ∩ H) ⧸ ⟨K(L) ∩ H⟩ ≅ range tra`, and `≅ B₀(L ⧸ H)` when `tra` is surjective.
   (`Papers.arxiv_2301_01963.erratum_thm9_false` constructs `L = FreeClassTwo ℚ ℕ` and
   `H = fourTupleIdeal ℚ errataIdx ≤ center ℚ L` where `tra` is surjective, `(L' ∩ H) ⧸ T` is
   countably infinite, and `range tra ≃ B₀(L ⧸ H) ≃ Module.Dual ℚ (ℕ →₀ ℚ)` is uncountable.)
2. **Theorem `\ref{thm0}` (`main.tex:358-363`)**: claims without finite-dimensionality that
   `0 → (R ∩ ⟨K(F) ∩ T⟩) ⧸ ⟨K(F) ∩ R⟩ → B₀(L) → B₀(L ⧸ M) → (M ∩ L') ⧸ ⟨K(L) ∩ M⟩ → 0` is exact.
   (`Papers.arxiv_2301_01963.erratum_thm0_false` shows for the same `L = FreeClassTwo ℚ ℕ` and
   `M = fourTupleIdeal ℚ errataIdx` that `B₀(L) = 0` forces any exact sequence into
   `0 → ... → B₀(L) → B₀(L ⧸ M) → (M ∩ L') ⧸ ⟨K(L) ∩ M⟩ → 0` to induce a bijection between
   uncountable `B₀(L ⧸ M)` and countable `(M ∩ L') ⧸ ⟨K(L) ∩ M⟩`, impossible.)

See `README.md#formalization-notes` for the errata summary and
`Papers/arxiv_2301_01963/HopfFormula.lean` (`Papers.arxiv_2301_01963.bogomolovTraRangeEquivQuot`)
and `Papers/arxiv_2301_01963/ExactSequence.lean`
(`Papers.arxiv_2301_01963.bogomolovExactSequence_repaired`) for the repaired theorems.

## Main declarations

* `Papers.arxiv_2301_01963.erratum_thm9_false`
* `Papers.arxiv_2301_01963.erratum_thm0_false`

## Source correspondence

* `main.tex`:
  Theorem `\ref{thm9}` (lines 315–323) and Theorem `\ref{thm0}` (lines 358–363).

## Formalization Notes

* Documents and refutes the missing finite-dimensionality hypotheses in `\ref{thm9}` and
  `\ref{thm0}`.
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra

private def errataIdx (p : ℕ × Fin 4) : ℕ := 4 * p.1 + p.2.1

private lemma errataIdx_injective : Function.Injective errataIdx := by
  rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h
  dsimp [errataIdx] at h
  have ha₁ := a₁.isLt
  have ha₂ := a₂.isLt
  exact Prod.ext (by dsimp only; omega) (Fin.ext (by dsimp only; omega))

private lemma errataIdx_ord (k : ℕ) :
    errataIdx (k, 0) < errataIdx (k, 1) ∧ errataIdx (k, 2) < errataIdx (k, 3) := by
  dsimp [errataIdx]
  exact ⟨by omega, by omega⟩

private noncomputable def errataLeftQuotEquivFinsupp :
    (↥(derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ fourTupleIdeal ℚ errataIdx) ⧸
      (bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ)
        (fourTupleIdeal ℚ errataIdx).toSubmodule).comap
        (derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓
          fourTupleIdeal ℚ errataIdx).toSubmodule.subtype) ≃ₗ[ℚ]
      (ℕ →₀ ℚ) :=
  let H := fourTupleIdeal ℚ errataIdx
  let hHD : H ≤ derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 :=
    fourTupleIdeal_le_derivedSeries_one errataIdx
  let hK_bot : bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ) H.toSubmodule = ⊥ :=
    bracketSpanSubmodule_fourTupleIdeal_eq_bot errataIdx errataIdx_injective errataIdx_ord
  let b := fourTupleIdealBasis errataIdx errataIdx_injective errataIdx_ord
  let e1 := Submodule.quotEquivOfEqBot _ (by
    rw [hK_bot, Submodule.comap_bot, Submodule.ker_subtype])
  let e2 : ↥(derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H) ≃ₗ[ℚ] ↥H :=
    LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule (inf_eq_right.mpr hHD))
  e1.trans (e2.trans b.repr)

private noncomputable def errataRightQuotEquivFinsupp :
    BogomolovExactRightQuot (fourTupleIdeal ℚ errataIdx) ≃ₗ[ℚ] (ℕ →₀ ℚ) :=
  let H := fourTupleIdeal ℚ errataIdx
  let hHD : H ≤ derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 :=
    fourTupleIdeal_le_derivedSeries_one errataIdx
  let hK_bot : bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ) H.toSubmodule = ⊥ :=
    bracketSpanSubmodule_fourTupleIdeal_eq_bot errataIdx errataIdx_injective errataIdx_ord
  let b := fourTupleIdealBasis errataIdx errataIdx_injective errataIdx_ord
  let e1 := Submodule.quotEquivOfEqBot _ (by
    rw [hK_bot, Submodule.comap_bot, Submodule.ker_subtype])
  let e2 : ↥(H ⊓ derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1) ≃ₗ[ℚ] ↥H :=
    LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule (inf_eq_left.mpr hHD))
  e1.trans (e2.trans b.repr)

private lemma not_countable_dual_finsupp_nat_rat : ¬ Countable (Module.Dual ℚ (ℕ →₀ ℚ)) := by
  intro _
  let φ : (ℕ → Bool) → Module.Dual ℚ (ℕ →₀ ℚ) := fun g ↦
    Finsupp.lsum ℚ fun n ↦ LinearMap.toSpanSingleton ℚ ℚ (if g n then (1 : ℚ) else 0)
  have hφ : Function.Injective φ := by
    intro g₁ g₂ h
    ext n
    have hev := LinearMap.congr_fun h (Finsupp.single n 1)
    simp only [φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul] at hev
    cases h1 : g₁ n <;> cases h2 : g₂ n <;> simp [h1, h2] at hev ⊢
  have _ : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k ↦ !(f k k)
  have hnn := congrFun hn n
  cases h : f n n <;> simp [h] at hnn

private lemma equiv_of_exact_of_subsingleton {Ω A B C D : Type*} [CommRing Ω]
    [AddCommGroup A] [Module Ω A] [AddCommGroup B] [Module Ω B]
    [AddCommGroup C] [Module Ω C] [AddCommGroup D] [Module Ω D]
    [Subsingleton B]
    (f₁ : A →ₗ[Ω] B) (f₂ : B →ₗ[Ω] C) (f₃ : C →ₗ[Ω] D)
    (_ : Function.Injective f₁) (_ : LinearMap.range f₁ = LinearMap.ker f₂)
    (h23 : LinearMap.range f₂ = LinearMap.ker f₃) (hf3_surj : Function.Surjective f₃) :
    Nonempty (C ≃ D) := by
  have hrange2 : LinearMap.range f₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero, Submodule.mem_bot]
  have hf3_inj : Function.Injective f₃ := by
    rw [← LinearMap.ker_eq_bot, ← h23, hrange2]
  exact ⟨(LinearEquiv.ofBijective f₃ ⟨hf3_inj, hf3_surj⟩).toEquiv⟩

private lemma bogomolovTra_surjective_of_subsingleton {Ω L : Type*} [Field Ω]
    [LieRing L] [LieAlgebra Ω L] [Subsingleton (bogomolovCohomology Ω L)]
    (H : LieIdeal Ω L) (hH : H ≤ center Ω L) :
    Function.Surjective (bogomolovTra H hH) := by
  rw [← LinearMap.range_eq_top, (bogomolov_five_term_exact H hH).2.2.2,
    LinearMap.ker_eq_top]
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- **Infinite-dimensional counterexample to unguarded transgression isomorphism**:
there exist a field `Ω = ℚ`, a `ℚ`-Lie algebra `L = FreeClassTwo ℚ ℕ`, and a central ideal
`H ≤ center ℚ L` such that `bogomolovTra H hH` is surjective, yet `(L' ∩ H) ⧸ ⟨K(L) ∩ H⟩` is
countable while both `range (bogomolovTra H hH)` and `B₀(L ⧸ H)` are uncountable (so neither
isomorphism holds even as a bare bijection). -/
theorem erratum_thm9_false :
    ∃ (Ω : Type) (_ : Field Ω) (L : Type) (_ : LieRing L) (_ : LieAlgebra Ω L)
      (H : LieIdeal Ω L) (hH : H ≤ center Ω L),
      Function.Surjective (bogomolovTra H hH) ∧
      IsEmpty
        ((↥(derivedSeries Ω L 1 ⊓ H) ⧸
          (bracketSpanSubmodule Ω L H.toSubmodule).comap
            (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃
          LinearMap.range (bogomolovTra H hH)) ∧
      IsEmpty
        ((↥(derivedSeries Ω L 1 ⊓ H) ⧸
          (bracketSpanSubmodule Ω L H.toSubmodule).comap
            (derivedSeries Ω L 1 ⊓ H).toSubmodule.subtype) ≃
          bogomolovCohomology Ω (L ⧸ H)) := by
  let H := fourTupleIdeal ℚ errataIdx
  have hH : H ≤ center ℚ (FreeClassTwo ℚ ℕ) := fourTupleIdeal_le_center errataIdx
  have _ : Subsingleton (bogomolovCohomology ℚ (FreeClassTwo ℚ ℕ)) :=
    subsingleton_bogomolovCohomology_freeClassTwo ℚ ℕ
  have htra_surj : Function.Surjective (bogomolovTra H hH) :=
    bogomolovTra_surjective_of_subsingleton H hH
  have _ : Countable (↥(derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H) ⧸
      (bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ) H.toSubmodule).comap
        (derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H).toSubmodule.subtype) :=
    Countable.of_equiv _ errataLeftQuotEquivFinsupp.symm.toEquiv
  have hne1 : IsEmpty
      ((↥(derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H) ⧸
        (bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ) H.toSubmodule).comap
          (derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H).toSubmodule.subtype) ≃
        LinearMap.range (bogomolovTra H hH)) := ⟨fun e ↦ by
    let eD : Module.Dual ℚ (ℕ →₀ ℚ) ≃ LinearMap.range (bogomolovTra H hH) :=
      (errataLeftQuotEquivFinsupp.dualMap.trans
        (bogomolovTraRangeEquivDualQuot H hH)).toEquiv
    have _ : Countable (LinearMap.range (bogomolovTra H hH)) := Countable.of_equiv _ e
    exact not_countable_dual_finsupp_nat_rat (Countable.of_equiv _ eD.symm)⟩
  have hne2 : IsEmpty
      ((↥(derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H) ⧸
        (bracketSpanSubmodule ℚ (FreeClassTwo ℚ ℕ) H.toSubmodule).comap
          (derivedSeries ℚ (FreeClassTwo ℚ ℕ) 1 ⊓ H).toSubmodule.subtype) ≃
        bogomolovCohomology ℚ (FreeClassTwo ℚ ℕ ⧸ H)) := ⟨fun e ↦ by
    let eD : Module.Dual ℚ (ℕ →₀ ℚ) ≃ bogomolovCohomology ℚ (FreeClassTwo ℚ ℕ ⧸ H) :=
      (errataLeftQuotEquivFinsupp.dualMap.trans
        (bogomolovCohomologyEquivDualQuotOfSurjective H hH htra_surj)).toEquiv
    have _ : Countable (bogomolovCohomology ℚ (FreeClassTwo ℚ ℕ ⧸ H)) :=
      Countable.of_equiv _ e
    exact not_countable_dual_finsupp_nat_rat (Countable.of_equiv _ eD.symm)⟩
  exact ⟨ℚ, inferInstance, FreeClassTwo ℚ ℕ, inferInstance, inferInstance, H, hH, htra_surj,
    hne1, hne2⟩

/-- **Infinite-dimensional counterexample to unguarded five-term `B₀` exactness**:
there exist a field `Ω = ℚ`, a `ℚ`-Lie algebra `L = FreeClassTwo ℚ ℕ`, a surjective free
presentation `π : FreeLieAlgebra ℚ L →ₗ⁅ℚ⁆ L`, and an ideal `M = fourTupleIdeal ℚ errataIdx`
for which **no** exact sequence
`0 → BogomolovExactLeftQuot π M → B₀(L) → B₀(L ⧸ M) → BogomolovExactRightQuot M → 0`
of `ℚ`-linear maps exists. -/
theorem erratum_thm0_false :
    ∃ (Ω : Type) (_ : Field Ω) (L : Type) (_ : LieRing L) (_ : LieAlgebra Ω L)
      (X : Type) (π : FreeLieAlgebra Ω X →ₗ⁅Ω⁆ L),
      Function.Surjective π ∧
      ∃ M : LieIdeal Ω L,
        ¬ ∃ (f₁ : BogomolovExactLeftQuot π M →ₗ[Ω] bogomolovCohomology Ω L)
          (f₂ : bogomolovCohomology Ω L →ₗ[Ω] bogomolovCohomology Ω (L ⧸ M))
          (f₃ : bogomolovCohomology Ω (L ⧸ M) →ₗ[Ω] BogomolovExactRightQuot M),
          Function.Injective f₁ ∧
          LinearMap.range f₁ = LinearMap.ker f₂ ∧
          LinearMap.range f₂ = LinearMap.ker f₃ ∧
          Function.Surjective f₃ := by
  let L := FreeClassTwo ℚ ℕ
  let π : FreeLieAlgebra ℚ L →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ id
  have hπ : Function.Surjective π := fun x ↦ ⟨FreeLieAlgebra.of ℚ x, by simp [π]⟩
  let M := fourTupleIdeal ℚ errataIdx
  refine ⟨ℚ, inferInstance, L, inferInstance, inferInstance, L, π, hπ, M, ?_⟩
  rintro ⟨f₁, f₂, f₃, hf1, h12, h23, hf3⟩
  have _ : Subsingleton (bogomolovCohomology ℚ L) :=
    subsingleton_bogomolovCohomology_freeClassTwo ℚ ℕ
  obtain ⟨eB⟩ := equiv_of_exact_of_subsingleton f₁ f₂ f₃ hf1 h12 h23 hf3
  have hM : M ≤ center ℚ L := fourTupleIdeal_le_center errataIdx
  have htra_surj : Function.Surjective (bogomolovTra M hM) :=
    bogomolovTra_surjective_of_subsingleton M hM
  have _ : Countable (BogomolovExactRightQuot M) :=
    Countable.of_equiv _ errataRightQuotEquivFinsupp.symm.toEquiv
  have _ : Countable (bogomolovCohomology ℚ (L ⧸ M)) := Countable.of_equiv _ eB.symm
  let eD : Module.Dual ℚ (ℕ →₀ ℚ) ≃ bogomolovCohomology ℚ (L ⧸ M) :=
    (errataLeftQuotEquivFinsupp.dualMap.trans
      (bogomolovCohomologyEquivDualQuotOfSurjective M hM htra_surj)).toEquiv
  exact not_countable_dual_finsupp_nat_rat (Countable.of_equiv _ eD.symm)

end Papers.arxiv_2301_01963
