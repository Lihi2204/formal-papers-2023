module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.IndexP2MatrixCounts
public import Papers.arxiv_2311_11049.RestrictionIndexP2Setup

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Restriction of Bilinear Projective Representations (`arXiv:2311.11049`, §4, Index `p²`)

This module formalizes the index-`p²` projective restriction theory of Section 4 of Sumana Hatui,
*On Projective representations of direct product of groups* (`arXiv:2311.11049`,
`lines 1029–1229`):

1. `Section4Errata`: standard-Lean-axioms non-vacuity and genuine-carrier counterexamples to the
   three Section 4 errata in `Proj_Abelian.tex` (`lines 1029–1089`): the omitted Form `(D)` and
   `r_i ≥ 2` guard on Form `(B)`, the `n = 0` non-trivial cocycle discrepancy, and the omitted
   multiplicity-`p` branch for Form `(C)`.
2. `RestrictsRepeatedIrrep` and the index-`p²` restriction-to-rank bridges
   (`primeSq_distinct_restriction_iff_rank`, `primeSq_middle_distinct_iff_rank`,
   `primeSq_middle_repeated_iff_rank`), together with radical-containment bridges for Forms
   `(A)`, `(C)`, `(D)`.
3. Repaired Theorem `\label{indexp2}`: all branch counting theorems for Forms `(A)`, `(B)`, `(C)`,
   `(D)` and the bundled theorem `indexp2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.indexp2_standing_hypotheses_nonempty`,
  `Papers.arxiv_2311_11049.indexp2_subgroup_classification_counterexample`,
  `Papers.arxiv_2311_11049.indexp2_nontrivial_n0_counterexample`,
  `Papers.arxiv_2311_11049.indexp2_formC_missing_multiplicity_p_counterexample`.
* `Papers.arxiv_2311_11049.RestrictsRepeatedIrrep`,
  `Papers.arxiv_2311_11049.restrictsRepeatedIrrep_def`,
  `Papers.arxiv_2311_11049.primeSq_distinct_restriction_iff_rank`,
  `Papers.arxiv_2311_11049.primeSq_middle_distinct_iff_rank`,
  `Papers.arxiv_2311_11049.primeSq_middle_repeated_iff_rank`.
* `Papers.arxiv_2311_11049.skewPairingRadical_le_formASubgroup_iff`,
  `Papers.arxiv_2311_11049.not_skewPairingRadical_le_formASubgroup_of_rank_add_one`,
  `Papers.arxiv_2311_11049.skewPairingRadical_le_formCSubgroup_iff`,
  `Papers.arxiv_2311_11049.skewPairingRadical_le_formDSubgroup_iff`,
  `Papers.arxiv_2311_11049.not_skewPairingRadical_le_formDSubgroup_of_rank_add_one`.
* `Papers.arxiv_2311_11049.indexp2_formA_irreducible`,
  `Papers.arxiv_2311_11049.indexp2_formA_split_p`,
  `Papers.arxiv_2311_11049.indexp2_formA_split_p2`,
  `Papers.arxiv_2311_11049.indexp2_formB_irreducible`,
  `Papers.arxiv_2311_11049.indexp2_formB_split_p`,
  `Papers.arxiv_2311_11049.indexp2_formB_no_multiplicity_p`,
  `Papers.arxiv_2311_11049.indexp2_formB_no_split_p2`,
  `Papers.arxiv_2311_11049.indexp2_formC_irreducible`,
  `Papers.arxiv_2311_11049.indexp2_formC_split_p`,
  `Papers.arxiv_2311_11049.indexp2_formC_multiplicity_p`,
  `Papers.arxiv_2311_11049.indexp2_formC_split_p2`,
  `Papers.arxiv_2311_11049.indexp2_formD_irreducible`,
  `Papers.arxiv_2311_11049.indexp2_formD_split_p`,
  `Papers.arxiv_2311_11049.indexp2_formD_split_p2`,
  `Papers.arxiv_2311_11049.indexp2`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 4 (`lines 1029–1037`): index-`p²` subgroup classification.
  - Section 4 (`lines 1039–1229`): Theorem `\label{indexp2}` and proof.

## Formalization Notes

* `Proj_Abelian.tex` (`lines 1029–1037`): omits Form `(D)` (`G₁ × ∏_{l ≠ j₁, j₂} ⟨y_l⟩`, which
  has index `p²` for `s ≥ 2` and `H ⊈ G₂` for `t ≥ 1`) and omits `r_i ≥ 2` in Form `(B)`.
* `Proj_Abelian.tex` (`lines 1040, 1052, 1069, 1078`): assumes `α` is non-trivial, whereas the
  `n = 0` formulas include the trivial cohomology class `[α] = 0` (leaving `0` non-trivial classes
  of degree `1`).
* `Proj_Abelian.tex` (`lines 1076–1086`): omits the multiplicity-`p` branch `ρ|_H ≃ p • σ₀` of
  size `p^(2n) * (p - 1) * Z(p, t - 1, s - 1, n)` in Form `(C)`.
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Standard-Lean-Axioms Disproofs and Non-Vacuity for Section 4 Errata -/

section Section4Errata

/-- Explicit standing-hypothesis non-vacuity witness `(p = 2, t = 2, s = 2, r = ![2, 1])`
together with a non-trivial bilinear cohomology class `[α] ≠ 0`. -/
theorem indexp2_standing_hypotheses_nonempty :
    let p : ℕ := 2
    let t : ℕ := 2
    let s : ℕ := 2
    let r : Fin t → ℕ := ![2, 1]
    ∃ (hp : Nat.Prime p) (_ht : 1 ≤ t) (_hs : 1 ≤ s) (_hr : ∀ k, 1 ≤ r k),
      let _ : Fact p.Prime := ⟨hp⟩
      ∃ c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s), c ≠ 0 := by
  intro p t s r
  have hr : ∀ k : Fin 2, 1 ≤ r k := fun k ↦ by fin_cases k <;> decide
  refine ⟨Nat.prime_two, by decide, by decide, hr, ?_⟩
  let C : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  refine ⟨(schurMultiplierBilinearMatrixEquiv 2 hr).symm C, fun h0 ↦ ?_⟩
  have hC0 := congrArg (schurMultiplierBilinearMatrixEquiv 2 hr) h0
  rw [AddEquiv.apply_symm_apply, map_zero] at hC0
  exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa [C] using congrFun (congrFun hC0 0) 0)

/-- Genuine-carrier counterexample to the index-`p^2` subgroup list (`Proj_Abelian.tex`,
lines 1029–1037):
1. On `AbelianPProd 2 ![2] 2` (`t = 1, s = 2`), `H := Subgroup.prod ⊤ ⊥` has `H.index = 2 ^ 2`
   and `H ⊈ Subgroup.prod ⊥ ⊤`, yet `H` is not isomorphic to any Form `(A)`, `(B)`, or `(C)`.
2. For any prime `p`, if `r i = 1`, the literal Form `(B)` subgroup `⟨x_i^{p^2}⟩ × ∏_{k ≠ i}
   ⟨x_k⟩ × G₂` coincides with `formXSubgroup p hr i` and has index `p ≠ p ^ 2`. -/
theorem indexp2_subgroup_classification_counterexample :
    (let r : Fin 1 → ℕ := ![2]
    let hr : ∀ k : Fin 1, 1 ≤ r k := fun k ↦ by fin_cases k; decide
    let H : Subgroup (AbelianPProd 2 r 2) := Subgroup.prod ⊤ ⊥
    H.index = 2 ^ 2 ∧
      ¬ (H ≤ Subgroup.prod (⊥ : Subgroup (G₁ 2 r)) (⊤ : Subgroup (G₂ 2 2))) ∧
      (¬ ∃ (i j : Fin 1), i ≠ j ∧ Nonempty (↥H ≃* ↥(formASubgroup (s := 2) 2 hr i j))) ∧
      (¬ ∃ (i : Fin 1) (hi : 2 ≤ r i), Nonempty (↥H ≃* ↥(formBSubgroup (s := 2) 2 i hi))) ∧
      (¬ ∃ (i : Fin 1) (j : Fin 2), Nonempty (↥H ≃* ↥(formCSubgroup 2 hr 2 i j)))) ∧
    (∀ (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
      {i : Fin t}, r i = 1 →
      let B₁ : Subgroup (AbelianPProd p r s) :=
        Subgroup.prod (Subgroup.pi Set.univ fun k ↦
          if k = i then Subgroup.zpowers ((xGen p r i ^ (p ^ 2)) k) else ⊤) ⊤
      B₁ = formXSubgroup (s := s) p hr i ∧ B₁.index = p ∧ B₁.index ≠ p ^ 2) := by
  refine ⟨?_, ?_⟩
  · let r : Fin 1 → ℕ := ![2]
    let hr : ∀ k : Fin 1, 1 ≤ r k := fun k ↦ by fin_cases k; decide
    let H : Subgroup (AbelianPProd 2 r 2) := Subgroup.prod ⊤ ⊥
    let g₀ : ↥H := ⟨(xGen 2 r 0, 1), ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩⟩
    have hg₀_sq : g₀ ^ 2 ≠ 1 := fun h1 ↦ by
      have hfst : ((xGen 2 r 0 ^ 2) 0).toAdd = 0 := by
        simpa [g₀] using congrArg (fun x : ↥H ↦ (x.1.1 0).toAdd) h1
      simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        mul_one] at hfst
      exact (by decide : (2 : ZMod 4) ≠ 0) hfst
    have hidx : H.index = 2 ^ 2 := by
      rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, natCard_G₂, one_mul]
    have hnot_le : ¬ (H ≤ Subgroup.prod (⊥ : Subgroup (G₁ 2 r)) (⊤ : Subgroup (G₂ 2 2))) := by
      intro hle
      have h1 : xGen 2 r 0 = 1 := Subgroup.mem_bot.mp (hle g₀.2).1
      have hfst := congrArg (fun x : G₁ 2 r ↦ (x 0).toAdd) h1
      simp only [xGen_apply, ↓reduceIte, toAdd_ofAdd, Pi.one_apply, toAdd_one] at hfst
      exact (by decide : (1 : ZMod 4) ≠ 0) hfst
    have hnoA : ¬ ∃ (i j : Fin 1), i ≠ j ∧
        Nonempty (↥H ≃* ↥(formASubgroup (s := 2) 2 hr i j)) := by
      rintro ⟨i, j, hij, _⟩; exact hij (Subsingleton.elim i j)
    have hnoB : ¬ ∃ (i : Fin 1) (hi : 2 ≤ r i),
        Nonempty (↥H ≃* ↥(formBSubgroup (s := 2) 2 i hi)) := by
      rintro ⟨i, hi, ⟨e⟩⟩; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      have hsq1 : e g₀ ^ 2 = 1 := by
        apply Subtype.ext; ext k
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
          have h0 := (mem_formBSubgroup_iff 2 0 hi).mp (e g₀).2
          have hval : ((e g₀).1.1 0).toAdd = 0 := by
            have h0'' : ((((e g₀).1.1 0).toAdd.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
              rw [← castToZModPSq_natCast 2 hi, ZMod.natCast_zmod_val]
              exact h0
            have h0' : ((((e g₀).1.1 0).toAdd.val : ℕ) : ZMod (2 ^ r 0)) = 0 := h0''
            rwa [ZMod.natCast_zmod_val] at h0'
          simp [hval]
        · apply Multiplicative.toAdd.injective
          simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
      exact hg₀_sq (e.injective (by rw [map_pow, hsq1, map_one]))
    have hnoC : ¬ ∃ (i : Fin 1) (j : Fin 2),
        Nonempty (↥H ≃* ↥(formCSubgroup 2 hr 2 i j)) := by
      rintro ⟨i, j, ⟨e⟩⟩; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      have hsq1 : e g₀ ^ 2 = 1 := by
        apply Subtype.ext; ext k
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
          have h0 := ((mem_formCSubgroup_iff 2 hr 2 0 j).mp (e g₀).2).1
          have hval0 : (((e g₀).1.1 0).toAdd.val : ZMod 2) = 0 := by
            rwa [← ZMod.natCast_zmod_val ((e g₀).1.1 0).toAdd, castToZModP_natCast] at h0
          obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff ((e g₀).1.1 0).toAdd.val 2).mp hval0
          apply Multiplicative.toAdd.injective
          simp only [Subgroup.coe_pow, Prod.pow_fst, Pi.pow_apply, toAdd_pow, nsmul_eq_mul]
          have h4 : (4 : ZMod (2 ^ r 0)) = 0 := by
            rw [show 2 ^ r 0 = 4 by rfl]; decide
          calc (2 : ZMod (2 ^ r 0)) * ((e g₀).1.1 0).toAdd
              = (2 : ZMod (2 ^ r 0)) * (((e g₀).1.1 0).toAdd.val : ZMod (2 ^ r 0)) := by
                rw [ZMod.natCast_zmod_val]
            _ = ((2 * (2 * q) : ℕ) : ZMod (2 ^ r 0)) := by rw [hq]; push_cast; ring
            _ = ((4 * q : ℕ) : ZMod (2 ^ r 0)) := by ring_nf
            _ = 0 := by push_cast; rw [h4, zero_mul]
        · apply Multiplicative.toAdd.injective
          simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
      exact hg₀_sq (e.injective (by rw [map_pow, hsq1, map_one]))
    exact ⟨hidx, hnot_le, hnoA, hnoB, hnoC⟩
  · intro p _ t s r hr i hri B₁
    have hp0 : (p : ZMod (p ^ r i)) = 0 := by rw [hri, pow_one, ZMod.natCast_self]
    have hx_p : (xGen p r i ^ p) i = 1 := by
      apply Multiplicative.toAdd.injective; simp [xGen_apply, ← ofAdd_nsmul, hp0]
    have hx_p2 : (xGen p r i ^ (p ^ 2)) i = 1 := by
      rw [show p ^ 2 = p * p by ring, pow_mul, Pi.pow_apply, hx_p, one_pow]
    have hB_eq : B₁ = formXSubgroup (s := s) p hr i := by
      ext ⟨a, b⟩
      simp only [B₁, Subgroup.mem_prod, Subgroup.mem_pi, Set.mem_univ, forall_const,
        Subgroup.mem_top, and_true, mem_formXSubgroup_iff_zpowers]
      refine ⟨fun h ↦ by simpa [hx_p, hx_p2] using h i, fun ha k ↦ ?_⟩
      split_ifs with hki
      · subst hki; simpa [hx_p, hx_p2] using ha
      · exact Subgroup.mem_top _
    refine ⟨hB_eq, hB_eq ▸ index_formXSubgroup p hr i, ?_⟩
    rw [hB_eq, index_formXSubgroup p hr i]
    have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_self (Nat.Prime.one_lt Fact.out)
    exact hlt.ne

/-- Counterexample for the `n = 0` non-trivial cocycle discrepancy (`Proj_Abelian.tex`,
lines 1040, 1052, 1069, 1078): restricting to `c ≠ 0` leaves `0` classes with
`RestrictsIrreducible p H (p ^ 0) c`, whereas `p ^ (2 * 0) * Z p a b 0 = 1` and
`p ^ 0 * Z p a b 0 = 1`. -/
theorem indexp2_nontrivial_n0_counterexample (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      c ≠ 0 ∧ RestrictsIrreducible p H (p ^ 0) c } = 0 ∧
    (∀ a b : ℕ, p ^ (2 * 0) * Z p a b 0 = 1 ∧ p ^ 0 * Z p a b 0 = 1) := by
  refine ⟨?_, fun a b ↦ by simp⟩
  have : IsEmpty { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      c ≠ 0 ∧ RestrictsIrreducible p H (p ^ 0) c } := ⟨fun ⟨c, hne, hirr_res⟩ ↦ hne <| by
    rw [restrictsIrreducible_def] at hirr_res
    let C := schurMultiplierBilinearMatrixEquiv p hr c
    let α₀ := bilinearCocycleOfMatrix p hr C
    have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    have hdim1 : Module.finrank ℂ (Fin d → ℂ) = p ^ 0 :=
      (hirr_res (cohomologyClass_bilinearCocycleOfMatrix p hr c) hρ₀ hirr₀).2
    rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ₀ hirr₀] at hdim1
    have hrk0 : C.rank = 0 := Nat.pow_right_injective (Nat.Prime.one_lt Fact.out) hdim1
    have hC0 : C = 0 := by
      have hbot : LinearMap.range C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk0
      ext i j
      have hmem : C.mulVecLin (Pi.single j 1) ∈ LinearMap.range C.mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i
    exact (schurMultiplierBilinearMatrixEquiv p hr).map_eq_zero_iff.mp hC0⟩
  exact Nat.card_of_isEmpty

/-- Counterexample for the missing multiplicity-`p` branch in Theorem `\ref{indexp2}` `(3)`
for Form `(C)` (`Proj_Abelian.tex`, lines 1076–1086): on `AbelianPProd 2 ![2] 1`,
`H := formCSubgroup 2 hr 1 0 0` satisfies `H.index = 2 ^ 2` and `H ⊈ G₂`, while for the
non-trivial class `c` of `C = Matrix.of fun _ _ ↦ (1 : ZMod 2)`, every `ρ ∈ Irr^α(G)` has
`dim ρ = 2`, `skewPairingRadical α ≤ H`, and `ρ|_H ≃ 2 • σ₀`, refuting all stated Form `(C)`
branches while `(3)(ii)` evaluates to `0` at `t = 1, s = 1, n = 0`. -/
theorem indexp2_formC_missing_multiplicity_p_counterexample :
    let r : Fin 1 → ℕ := ![2]
    let hr : ∀ k : Fin 1, 1 ≤ r k := fun k ↦ by fin_cases k; decide
    let H := formCSubgroup 2 hr 1 0 0
    let C : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    let c : schurMultiplierBilinear ℂ (G₁ 2 r) (G₂ 2 1) :=
      (schurMultiplierBilinearMatrixEquiv 2 hr).symm C
    H.index = 2 ^ 2 ∧
      ¬ (H ≤ Subgroup.prod (⊥ : Subgroup (G₁ 2 r)) (⊤ : Subgroup (G₂ 2 1))) ∧
      c ≠ 0 ∧
      (∀ {α : AbelianPProd 2 r 1 → AbelianPProd 2 r 1 → ℂˣ} [IsFactorSet α],
        (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
          (G := AbelianPProd 2 r 1) (M := ℂˣ))).cohomologyClass =
          (c : schurMultiplier ℂ (AbelianPProd 2 r 1)) →
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd 2 r 1 → V ≃ₗ[ℂ] V}
          (hρ : IsProjectiveRep ρ α), IsIrreducibleProjectiveRep ρ →
          Module.finrank ℂ V = 2 ∧ skewPairingRadical α ≤ H ∧
            ∃ (W₀ : Submodule ℂ V) (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀),
              let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
              Module.finrank ℂ W₀ = 1 ∧
                IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧
                IsIrreducibleProjectiveRep σ₀ ∧
                IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                  (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin 2 ↦ σ₀ h)) ∧
      (∀ d' : ℕ, ¬ RestrictsIrreducible 2 H d' c ∧
        ¬ RestrictsDistinctIrreps 2 H d' 2 c ∧
        ¬ RestrictsDistinctIrreps 2 H d' 4 c) ∧
      2 ^ (2 * 0 + 1) * ((2 ^ (1 - 0 - 1) - 1) + (2 ^ (1 - 0 - 1) - 1)) *
        Z 2 (1 - 1) (1 - 1) 0 = 0 := by
  intro r hr H C c
  have hidx : H.index = 2 ^ 2 := index_formCSubgroup 2 hr 1 0 0
  have hnot_le : ¬ (H ≤ Subgroup.prod (⊥ : Subgroup (G₁ 2 r)) (⊤ : Subgroup (G₂ 2 1))) := by
    intro hle
    have hmem : (xGen 2 r 0 ^ 2, (1 : G₂ 2 1)) ∈ H := by
      rw [mem_formCSubgroup_iff]
      refine ⟨?_, by simp⟩
      simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd,
        nsmul_eq_mul, mul_one, castToZModP_natCast]
      decide
    have hbot : xGen 2 r 0 ^ 2 = 1 := Subgroup.mem_bot.mp (hle hmem).1
    have hfst := congrArg (fun x : G₁ 2 r ↦ (x 0).toAdd) hbot
    simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
      mul_one, Pi.one_apply, toAdd_one] at hfst
    exact (by decide : (2 : ZMod 4) ≠ 0) hfst
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hC0 := congrArg (schurMultiplierBilinearMatrixEquiv 2 hr) h0
    rw [AddEquiv.apply_symm_apply, map_zero] at hC0
    exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa [C] using congrFun (congrFun hC0 0) 0)
  let α₀ := bilinearCocycleOfMatrix 2 hr C
  have hclass₀' : (IsFactorSet.toFactorSet α₀ (trivialMulDistribMulAction_smul
      (G := AbelianPProd 2 r 1) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd 2 r 1)) := by
    simp [α₀, c]
  have hrad₀ : skewPairingRadical α₀ = H := by
    ext ⟨a, b⟩; rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, mem_formCSubgroup_iff]
    constructor
    · intro h
      have h0 := congrFun h (Sum.inl 0); have h1 := congrFun h (Sum.inr 0)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        skewBlockMatrix_inl_inl, zero_mul, skewBlockMatrix_inl_inr, skewBlockMatrix_inr_inl,
        skewBlockMatrix_inr_inr, coordHom_apply, toAdd_ofAdd, Sum.elim_inl, Sum.elim_inr,
        C, Matrix.of_apply, one_mul, zero_add, add_zero, Pi.zero_apply, neg_mul, neg_eq_zero]
        at h0 h1
      exact ⟨h1, h0⟩
    · rintro ⟨ha, hb⟩; ext x; rcases x with i | j
      · fin_cases i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, C, hb]
      · fin_cases j; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, C, ha]
  have hchar : (Nat.card (AbelianPProd 2 r 1) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero 2 r 1
  have hmain : ∀ {α : AbelianPProd 2 r 1 → AbelianPProd 2 r 1 → ℂˣ} [IsFactorSet α],
      (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd 2 r 1) (M := ℂˣ))).cohomologyClass =
        (c : schurMultiplier ℂ (AbelianPProd 2 r 1)) →
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd 2 r 1 → V ≃ₗ[ℂ] V}
        (hρ : IsProjectiveRep ρ α), IsIrreducibleProjectiveRep ρ →
        Module.finrank ℂ V = 2 ∧ skewPairingRadical α ≤ H ∧
          ∃ (W₀ : Submodule ℂ V) (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀),
            let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
            Module.finrank ℂ W₀ = 1 ∧
              IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧
              IsIrreducibleProjectiveRep σ₀ ∧
              IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin 2 ↦ σ₀ h) := by
    intro α _ hα V _ _ ρ hρ hirr
    have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
    have hrad : skewPairingRadical α = H := by
      rw [← hrad₀]; ext g
      simp only [mem_skewPairingRadical, skewPairing_eq_of_class_eq α α₀ (hα.trans hclass₀'.symm)]
    have hdimV : Module.finrank ℂ V = 2 := by
      have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
      have hidx' : (let _ := hρ.isFactorSet; skewPairingRadical α).index = 2 ^ 2 := by
        convert hrad ▸ hidx
      rw [hidx'] at hsq; exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    have hrad_sub : skewPairingRadical (fun x y : H ↦ α x y) = ⊤ := by
      ext ⟨x, hx⟩; rw [mem_skewPairingRadical]
      refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ y ↦ ?_⟩
      have hsp : skewPairing (fun x y : H ↦ α x y) y ⟨x, hx⟩ = skewPairing α y.1 x := by
        rw [skewPairing_def, skewPairing_def]
      rw [hsp, mem_skewPairingRadical.mp (hrad ▸ hx) y.1]
    obtain ⟨d_H, W₀, hW₀, _, hσ₀, hirr_σ₀, hdimW, hd_sq, hcases⟩ :=
      abelian_restriction_of_prime_sq_index H hchar hρ hirr Nat.prime_two hidx
    have hd1 : d_H = 1 := (Nat.pow_eq_one.mp (hd_sq.trans
      (by convert Subgroup.index_top))).resolve_right (by decide)
    rcases hcases with ⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨_, heqv⟩ | ⟨hnot, _⟩⟩
    · exfalso; rw [hdimV, hd1] at hbad; omega
    · exfalso; rw [hdimV, hd1] at hbad; omega
    · exact ⟨hdimV, hrad.le, W₀, hW₀, hd1 ▸ hdimW, hσ₀, hirr_σ₀, heqv⟩
    · exfalso; exact hnot (by convert hrad.le)
  refine ⟨hidx, hnot_le, hc_ne, hmain, fun d' ↦ ?_, by simp⟩
  obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
  obtain ⟨hdim₀, -, W₀, hW₀, -, hσ₀, hirr_σ₀, heqv₀⟩ := hmain hclass₀' hρ₀ hirr₀
  have hno_irred : ¬ RestrictsIrreducible 2 H d' c := fun hirr_res ↦ by
    rw [restrictsIrreducible_def] at hirr_res
    obtain ⟨hirrH, _⟩ := hirr_res hclass₀' hρ₀ hirr₀
    have hsq := finrank_sq_eq_index_skewPairingRadical (hρ₀.comp H.subtype) hirrH
    have hrad_sub : (let _ := (hρ₀.comp H.subtype).isFactorSet
        skewPairingRadical (fun g₁ g₂ : H ↦ α₀ (H.subtype g₁) (H.subtype g₂))).index = 1 := by
      have _ : IsFactorSet (fun g₁ g₂ : H ↦ α₀ (H.subtype g₁) (H.subtype g₂)) :=
        (hρ₀.comp H.subtype).isFactorSet
      have : skewPairingRadical (fun g₁ g₂ : H ↦ α₀ (H.subtype g₁) (H.subtype g₂)) = ⊤ := by
        ext ⟨x, hx⟩; rw [mem_skewPairingRadical]
        refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ y ↦ ?_⟩
        have hsp : skewPairing (fun g₁ g₂ : H ↦ α₀ (H.subtype g₁) (H.subtype g₂)) y ⟨x, hx⟩ =
            skewPairing α₀ y.1 x := by
          rw [skewPairing_def, skewPairing_def]; rfl
        rw [hsp, mem_skewPairingRadical.mp (hrad₀ ▸ hx) y.1]
      convert Subgroup.index_top
    rw [hdim₀, hrad_sub] at hsq; omega
  have hno_2 : ¬ RestrictsDistinctIrreps 2 H d' 2 c := fun hsplit ↦ by
    rw [restrictsDistinctIrreps_def] at hsplit
    obtain ⟨_, W, _, _, ρ_i, hρi, hdist, heqv⟩ := hsplit hclass₀' hρ₀ hirr₀
    have _ : Module.Finite ℂ W := module_finite_of_isIrreducibleProjectiveRep (hρi 0).1 (hρi 0).2
    have _ : Module.Finite ℂ W₀ := module_finite_of_isIrreducibleProjectiveRep hσ₀ hirr_σ₀
    obtain ⟨Φ⟩ := isLinearlyProjectiveEquiv_iff.mp (heqv₀.symm.trans heqv)
    have hrad_sub : ∀ h : H, h ∈ (let _ := hσ₀.isFactorSet
        skewPairingRadical (fun x y : H ↦ α₀ x y)) := fun ⟨h, hh⟩ ↦ by
      rw [mem_skewPairingRadical]; intro y
      have hsp : skewPairing (fun x y : H ↦ α₀ x y) y ⟨h, hh⟩ = skewPairing α₀ y.1 h := by
        rw [skewPairing_def, skewPairing_def]
      rw [hsp]
      exact mem_skewPairingRadical.mp (hrad₀ ▸ hh) y.1
    have hscalar_eq : IsLinearlyProjectiveEquiv (ρ_i 0) (ρ_i 1) := by
      rw [isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical
        (hρi 0).1 (hρi 0).2 (hρi 1).1 (hρi 1).2]
      intro h _
      obtain ⟨u, hu, -⟩ := existsUnique_unit_smul_of_mem_skewPairingRadical hσ₀ hirr_σ₀ (hrad_sub h)
      have hact (k : Fin 2) (w : W) : ρ_i k h w = (u : ℂ) • w := by
        let v : Fin 2 → W := fun j ↦ if j = k then w else 0
        have hmap := Φ.map_apply h (Φ.symm v)
        have hact₀ : (LinearEquiv.piCongrRight fun _ : Fin 2 ↦
            projectiveSubrep (hρ₀.comp H.subtype) hW₀ h) (Φ.symm v) =
            (u : ℂ) • Φ.symm v := funext fun j ↦ hu (Φ.symm v j)
        have hL : Φ (LinearEquiv.piCongrRight (fun _ : Fin 2 ↦
            projectiveSubrep (hρ₀.comp H.subtype) hW₀ h) (Φ.symm v)) =
            (u : ℂ) • v := by
          rw [hact₀, ← Φ.coe_toLinearEquiv, Φ.toLinearEquiv.map_smul, Φ.coe_toLinearEquiv,
            Φ.apply_symm_apply]
        rw [Φ.apply_symm_apply v] at hmap
        simpa [v] using (congrFun (hL.symm.trans hmap) k).symm
      exact ⟨u, hact 0, hact 1⟩
    exact hdist 0 1 (by decide) hscalar_eq
  have hno_4 : ¬ RestrictsDistinctIrreps 2 H d' 4 c := fun hsplit ↦ by
    rw [restrictsDistinctIrreps_def] at hsplit
    obtain ⟨_, W, _, _, ρ_i, hρi, _, heqv⟩ := hsplit hclass₀' hρ₀ hirr₀
    have _ : Module.Finite ℂ W := module_finite_of_isIrreducibleProjectiveRep (hρi 0).1 (hρi 0).2
    have hW_pos : 0 < Module.finrank ℂ W := let _ := (hρi 0).2.nontrivial; Module.finrank_pos
    obtain ⟨Φ⟩ := isLinearlyProjectiveEquiv_iff.mp heqv
    have hdim_eq : Module.finrank ℂ (Fin d → ℂ) = 4 * Module.finrank ℂ W := by
      rw [Φ.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hdim₀] at hdim_eq; omega
  exact ⟨hno_irred, hno_2, hno_4⟩

end Section4Errata

/-! ### 2. `RestrictsRepeatedIrrep` and Index-`p²` Restriction/Radical Bridges -/

section IndexP2Bridges

/-- A bilinear cohomology class `c` on `AbelianPProd p r s` restricts on `H` to `k` copies of a
single irreducible representation with `G`-degree `d` if for every representative factor set `α`
of `c` and every irreducible `α`-projective representation `ρ` of `G` on `V`,
`Module.finrank ℂ V = d` and `ρ|_H` is linearly projectively equivalent to the `k`-fold direct sum
of a single irreducible `α|_{H×H}`-representation `σ₀` on a space `W`. -/
def RestrictsRepeatedIrrep (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d k : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) : Prop :=
  ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
    (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
      Module.finrank ℂ V = d ∧
        ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
          (σ₀ : H → W ≃ₗ[ℂ] W),
          IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧
            IsIrreducibleProjectiveRep σ₀ ∧
            IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
              (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin k ↦ σ₀ h)

/-- Definitional unfolding of `RestrictsRepeatedIrrep`. -/
theorem restrictsRepeatedIrrep_def (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (H : Subgroup (AbelianPProd p r s)) (d k : ℕ)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    RestrictsRepeatedIrrep p H d k c ↔
      ∀ {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α],
        (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
            (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
          (c : schurMultiplier ℂ (AbelianPProd p r s)) →
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
          IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
          Module.finrank ℂ V = d ∧
            ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ₀ : H → W ≃ₗ[ℂ] W),
              IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧
                IsIrreducibleProjectiveRep σ₀ ∧
                IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                  (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin k ↦ σ₀ h) :=
  Iff.rfl

private theorem not_isLinearlyProjectiveEquiv_repeated_of_distinct
    {G W W₁ : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₁] [Module ℂ W₁]
    {m : ℕ} (hm : 2 ≤ m) {σ₀ : G → W ≃ₗ[ℂ] W} (hirr₀ : IsIrreducibleProjectiveRep σ₀)
    {τ : Fin m → G → W₁ ≃ₗ[ℂ] W₁} (hτ : ∀ j, IsIrreducibleProjectiveRep (τ j))
    (hdist : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ IsLinearlyProjectiveEquiv (τ j₁) (τ j₂)) :
    ¬ IsLinearlyProjectiveEquiv (fun g : G ↦ LinearEquiv.piCongrRight fun _ : Fin m ↦ σ₀ g)
      (fun g : G ↦ LinearEquiv.piCongrRight fun j : Fin m ↦ τ j g) := by
  intro heqv
  obtain ⟨Φ⟩ := isLinearlyProjectiveEquiv_iff.mp heqv
  have hproj (j : Fin m) : IsLinearlyProjectiveEquiv σ₀ (τ j) := by
    let f : Fin m → (W →ₗ[ℂ] W₁) := fun i ↦
      (LinearMap.proj j).comp
        (Φ.toLinearEquiv.toLinearMap.comp (LinearMap.single ℂ (fun _ : Fin m ↦ W) i))
    have hne_exists : ∃ i : Fin m, f i ≠ 0 := by
      by_contra hall; push Not at hall
      have hnt := (hτ j).nontrivial
      obtain ⟨w₁, hw₁⟩ := exists_ne (0 : W₁)
      let y : Fin m → W₁ := Pi.single j w₁
      let x := Φ.symm y
      have hx : x = ∑ i : Fin m, LinearMap.single ℂ (fun _ : Fin m ↦ W) i (x i) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hzero : Φ x j = 0 := by
        calc Φ x j = (LinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ W₁) j)
              (Φ.toLinearEquiv.toLinearMap
                (∑ i : Fin m, LinearMap.single ℂ (fun _ : Fin m ↦ W) i (x i))) := by
                  rw [← Φ.coe_toLinearEquiv]; exact congrFun (congrArg Φ.toLinearEquiv hx) j
          _ = ∑ i : Fin m, f i (x i) := by
                simp only [map_sum, LinearMap.proj_apply, LinearMap.comp_apply, f]
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      have hyj : Φ x j = w₁ := by simp [x, y, Φ.apply_symm_apply]
      exact hw₁ (hyj.symm.trans hzero)
    obtain ⟨i, hi⟩ := hne_exists
    have hint : IsProjectiveIntertwining σ₀ (τ j) (f i) := by
      rw [isProjectiveIntertwining_iff]
      intro g w
      have hsin : (LinearEquiv.piCongrRight fun _ : Fin m ↦ σ₀ g)
          (LinearMap.single ℂ (fun _ : Fin m ↦ W) i w) =
          LinearMap.single ℂ (fun _ : Fin m ↦ W) i (σ₀ g w) := by
        ext k; simp [LinearMap.single_apply, Pi.single_apply]; split_ifs <;> simp
      have hmap := congrFun (Φ.map_apply g (LinearMap.single ℂ (fun _ : Fin m ↦ W) i w)) j
      dsimp only [f, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
      rw [← hsin]; exact hmap
    exact isLinearlyProjectiveEquiv_iff.mpr
      ⟨hirr₀.projectiveLinearEquivOfNeZero (hτ j) hint hi⟩
  have h01 : IsLinearlyProjectiveEquiv (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩) :=
    (hproj ⟨0, by omega⟩).symm.trans (hproj ⟨1, by omega⟩)
  exact hdist ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) h01

private theorem finrank_eq_of_class_eq (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s))
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)))
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V}
    (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ) :
    Module.finrank ℂ V = p ^ (schurMultiplierBilinearMatrixEquiv p hr c).rank := by
  let C := schurMultiplierBilinearMatrixEquiv p hr c
  let α₀ := bilinearCocycleOfMatrix p hr C
  have hclass₀ := cohomologyClass_bilinearCocycleOfMatrix p hr c
  have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
  have hradG : skewPairingRadical α = skewPairingRadical α₀ := by
    ext g
    simp only [mem_skewPairingRadical, skewPairing_eq_of_class_eq α α₀ (hα.trans hclass₀.symm)]
  have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
  have hidxG : (let _ := hρ.isFactorSet; skewPairingRadical α).index = p ^ (2 * C.rank) := by
    convert (by rw [hradG, index_skewPairingRadical_bilinearCocycleOfMatrix] :
      (skewPairingRadical α).index = p ^ (2 * C.rank))
  rw [hidxG, mul_comm 2 C.rank, pow_mul] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

private theorem rank_eq_of_pi_equiv (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n k m : ℕ} (hm : 0 < m)
    (hm_eq : m = p ^ k)
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH))
    {d : ℕ} {ρ₀ : AbelianPProd p r s → (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ}
    (hρ₀ : IsProjectiveRep ρ₀
      (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)))
    (hirr₀ : IsIrreducibleProjectiveRep ρ₀)
    (hdim : Module.finrank ℂ (Fin d → ℂ) = p ^ (n + k))
    {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Fin m → H → W ≃ₗ[ℂ] W)
    (hσ : ∀ j, IsProjectiveRep (σ j)
      (fun x y : H ↦ bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y) ∧
      IsIrreducibleProjectiveRep (σ j))
    (heqv : IsLinearlyProjectiveEquiv (fun h : H ↦ ρ₀ h)
      (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin m ↦ σ j h)) :
    rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n + k := by
  let C := schurMultiplierBilinearMatrixEquiv p hr c
  let α₀ := bilinearCocycleOfMatrix p hr C
  have hp_lt : 1 < p := Nat.Prime.one_lt Fact.out
  have hfin := finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ₀ hirr₀
  have hCn : C.rank = n + k := Nat.pow_right_injective hp_lt (hfin.symm.trans hdim)
  have _ : Module.Finite ℂ W :=
    module_finite_of_isIrreducibleProjectiveRep (hσ ⟨0, hm⟩).1 (hσ ⟨0, hm⟩).2
  have hW_sq := finrank_sq_eq_index_skewPairingRadical (hσ ⟨0, hm⟩).1 (hσ ⟨0, hm⟩).2
  have hidxH : (let _ := (hσ ⟨0, hm⟩).1.isFactorSet
      skewPairingRadical (fun x y : H ↦ α₀ x y)).index = p ^ (2 * rH) := by convert hrH
  rw [hidxH, mul_comm 2 rH, pow_mul] at hW_sq
  have hW_dim : Module.finrank ℂ W = p ^ rH := Nat.pow_left_injective (by decide : 2 ≠ 0) hW_sq
  obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heqv
  have hdim_sum : Module.finrank ℂ (Fin d → ℂ) = p ^ k * Module.finrank ℂ W := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm_eq]
  have hpow_eq : p ^ (rH + k) = p ^ (n + k) := by
    rw [pow_add, mul_comm (p ^ rH), ← hW_dim, ← hdim_sum, hdim]
  exact ⟨by have := Nat.pow_right_injective hp_lt hpow_eq; omega, hCn⟩

private theorem finrank_subrep_of_prime_sq (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH d_H : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH))
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)))
    {α_sub_inst : IsFactorSet (fun x y : H ↦ α x y)}
    (hd_sq : d_H ^ 2 = (let _ := α_sub_inst; skewPairingRadical (fun x y : H ↦ α x y)).index) :
    d_H = p ^ rH := by
  let α₀ := bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)
  have hradH := skewPairingRadical_subtype_eq_of_class_eq H α α₀
    (hα.trans (cohomologyClass_bilinearCocycleOfMatrix p hr c).symm)
  have hidxH : (let _ := α_sub_inst
      skewPairingRadical (fun x y : H ↦ α x y)).index = p ^ (2 * rH) := by
    convert (by rw [hradH, hrH] : (skewPairingRadical (fun x y : H ↦ α x y)).index = p ^ (2 * rH))
  rw [hidxH, mul_comm 2 rH, pow_mul] at hd_sq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hd_sq

private theorem abelian_restriction_of_prime_sq_finrank (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p ^ 2)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH k : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH))
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : (IsFactorSet.toFactorSet α (trivialMulDistribMulAction_smul
        (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (c : schurMultiplier ℂ (AbelianPProd p r s)))
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V}
    (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ)
    (hdimV : Module.finrank ℂ V = p ^ (rH + k)) :
    ∃ (W₀ : Submodule ℂ V) (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀),
      let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
      IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧ IsIrreducibleProjectiveRep σ₀ ∧
        ((k = 0 ∧ IsIrreducibleProjectiveRep (fun h : H ↦ ρ h)) ∨
         (k = 2 ∧ ∃ g : Fin (p ^ 2) → AbelianPProd p r s,
            (∀ j₁ j₂ : Fin (p ^ 2), j₁ ≠ j₂ →
              ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
                (conjProjectiveRep α σ₀ (g j₂))) ∧
            IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
              (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin (p ^ 2) ↦
                conjProjectiveRep α σ₀ (g j) h)) ∨
         (k = 1 ∧
           ((skewPairingRadical
              (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)) ≤ H ∧
              IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin p ↦ σ₀ h)) ∨
            (¬ skewPairingRadical
              (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)) ≤ H ∧
              ∃ g : Fin p → AbelianPProd p r s,
                (∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
                  ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
                    (conjProjectiveRep α σ₀ (g j₂))) ∧
                IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                  (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin p ↦
                    conjProjectiveRep α σ₀ (g j) h))))) := by
  have (i : Fin t) : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  have hp_lt : 1 < p := Nat.Prime.one_lt Fact.out
  have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
  obtain ⟨d_H, W₀, hW₀, _, hσ₀, hirr_σ₀, _, hd_sq, hcases⟩ :=
    abelian_restriction_of_prime_sq_index H hchar hρ hirr Fact.out hH
  have hd_eq : d_H = p ^ rH := finrank_subrep_of_prime_sq p hr H c hrH hα hd_sq
  let α₀ := bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)
  have hradG : skewPairingRadical α = skewPairingRadical α₀ := by
    ext x
    simp only [mem_skewPairingRadical, skewPairing_eq_of_class_eq α α₀
      (hα.trans (cohomologyClass_bilinearCocycleOfMatrix p hr c).symm)]
  refine ⟨W₀, hW₀, hσ₀, hirr_σ₀, ?_⟩
  rcases hcases with ⟨hirrH, hfin, _⟩ | ⟨hfin, g, hg_dist, heqv⟩ |
      ⟨hfin, ⟨hle, heqv⟩ | ⟨hnot, g, hg_dist, heqv⟩⟩
  · rw [hdimV, hd_eq] at hfin
    have hk : k = 0 := by have := Nat.pow_right_injective hp_lt hfin; omega
    exact Or.inl ⟨hk, hirrH⟩
  · rw [hdimV, hd_eq, ← pow_add, add_comm 2 rH] at hfin
    have hk : k = 2 := by have := Nat.pow_right_injective hp_lt hfin; omega
    exact Or.inr (Or.inl ⟨hk, g, hg_dist, heqv⟩)
  · rw [hdimV, hd_eq, ← pow_succ'] at hfin
    have hk : k = 1 := by have := Nat.pow_right_injective hp_lt hfin; omega
    exact Or.inr (Or.inr ⟨hk, Or.inl ⟨by convert hle using 1; exact hradG.symm, heqv⟩⟩)
  · rw [hdimV, hd_eq, ← pow_succ'] at hfin
    have hk : k = 1 := by have := Nat.pow_right_injective hp_lt hfin; omega
    exact Or.inr (Or.inr ⟨hk, Or.inr ⟨fun hle ↦ hnot (by convert hle using 1), g, hg_dist, heqv⟩⟩)

/-- Rank characterization of `RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c` for an
index-`p^2` subgroup `H` with restricted radical index `p ^ (2 * rH)`. -/
theorem primeSq_distinct_restriction_iff_rank (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p ^ 2)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH)) :
    RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c ↔
      (rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n + 2) := by
  have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  constructor
  · intro hall
    rw [restrictsDistinctIrreps_def] at hall
    let α₀ := bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    obtain ⟨hdim, W, _, _, ρ_i, hρi, _, heqv⟩ :=
      hall (cohomologyClass_bilinearCocycleOfMatrix p hr c) hρ₀ hirr₀
    exact rank_eq_of_pi_equiv p hr H c (pow_pos (Nat.Prime.pos Fact.out) 2) rfl hrH hρ₀ hirr₀
      hdim ρ_i hρi heqv
  · rintro ⟨rfl, hCn⟩
    rw [restrictsDistinctIrreps_def]
    intro α _ hα V _ _ ρ hρ hirr
    have hdimV : Module.finrank ℂ V = p ^ (rH + 2) := by
      rw [finrank_eq_of_class_eq p hr c hα hρ hirr, hCn]
    obtain ⟨W₀, hW₀, hσ₀, hirr_σ₀, hcases⟩ :=
      abelian_restriction_of_prime_sq_finrank p hr H hH c hrH hα hρ hirr hdimV
    rcases hcases with ⟨hbad, _⟩ | ⟨_, g, hg_dist, heqv⟩ | ⟨hbad, _⟩
    · omega
    · exact ⟨hdimV, W₀, inferInstance, inferInstance,
        fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g j),
        fun j ↦ ⟨isProjectiveRep_conjProjectiveRep hσ₀ (g j),
          (isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g j)).mpr hirr_σ₀⟩,
        hg_dist, heqv⟩
    · omega

/-- Rank characterization of `RestrictsDistinctIrreps p H (p ^ (n + 1)) p c` for an
index-`p^2` subgroup `H` with restricted radical index `p ^ (2 * rH)`. -/
theorem primeSq_middle_distinct_iff_rank (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p ^ 2)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH)) :
    RestrictsDistinctIrreps p H (p ^ (n + 1)) p c ↔
      (rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n + 1 ∧
        ¬ skewPairingRadical
          (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)) ≤ H) := by
  have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  have hp_two : 2 ≤ p := Nat.Prime.two_le Fact.out
  let α₀ := bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)
  have hclass₀ := cohomologyClass_bilinearCocycleOfMatrix p hr c
  constructor
  · intro hall
    rw [restrictsDistinctIrreps_def] at hall
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    obtain ⟨hdim, W, _, _, ρ_i, hρi, hdist, heqv⟩ := hall hclass₀ hρ₀ hirr₀
    obtain ⟨hrHn, hCn⟩ := rank_eq_of_pi_equiv p hr H c (Nat.Prime.pos Fact.out)
      (pow_one p).symm hrH hρ₀ hirr₀ hdim ρ_i hρi heqv
    refine ⟨hrHn, hCn, fun hle ↦ ?_⟩
    obtain ⟨W₀, hW₀, _, hirr_σ₀, hcases⟩ := abelian_restriction_of_prime_sq_finrank p hr H hH c
      hrH hclass₀ hρ₀ hirr₀ (by rw [hdim, hrHn])
    rcases hcases with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨_, heqv₀⟩ | ⟨hnot, _⟩⟩
    · omega
    · omega
    · exact not_isLinearlyProjectiveEquiv_repeated_of_distinct hp_two hirr_σ₀
        (fun j ↦ (hρi j).2) hdist (heqv₀.symm.trans heqv)
    · exact hnot hle
  · rintro ⟨rfl, hCn, hnot_le⟩
    rw [restrictsDistinctIrreps_def]
    intro α _ hα V _ _ ρ hρ hirr
    have hdimV : Module.finrank ℂ V = p ^ (rH + 1) := by
      rw [finrank_eq_of_class_eq p hr c hα hρ hirr, hCn]
    obtain ⟨W₀, hW₀, hσ₀, hirr_σ₀, hcases⟩ :=
      abelian_restriction_of_prime_sq_finrank p hr H hH c hrH hα hρ hirr hdimV
    rcases hcases with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨hle, _⟩ | ⟨_, g, hg_dist, heqv⟩⟩
    · omega
    · omega
    · exact absurd hle hnot_le
    · exact ⟨hdimV, W₀, inferInstance, inferInstance,
        fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g j),
        fun j ↦ ⟨isProjectiveRep_conjProjectiveRep hσ₀ (g j),
          (isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g j)).mpr hirr_σ₀⟩,
        hg_dist, heqv⟩

/-- Rank characterization of `RestrictsRepeatedIrrep p H (p ^ (n + 1)) p c` for an
index-`p^2` subgroup `H` with restricted radical index `p ^ (2 * rH)`. -/
theorem primeSq_middle_repeated_iff_rank (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s)) (hH : H.index = p ^ 2)
    (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) {rH n : ℕ}
    (hrH : (skewPairingRadical
      (fun x y : H ↦
        bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c) x y)).index =
      p ^ (2 * rH)) :
    RestrictsRepeatedIrrep p H (p ^ (n + 1)) p c ↔
      (rH = n ∧ (schurMultiplierBilinearMatrixEquiv p hr c).rank = n + 1 ∧
        skewPairingRadical
          (bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)) ≤ H) := by
  have (k : Fin t) : NeZero (p ^ r k) := ⟨pow_ne_zero (r k) (NeZero.ne p)⟩
  have hchar : (Nat.card (AbelianPProd p r s) : ℂ) ≠ 0 := natCard_AbelianPProd_cast_ne_zero p r s
  have hp_two : 2 ≤ p := Nat.Prime.two_le Fact.out
  let α₀ := bilinearCocycleOfMatrix p hr (schurMultiplierBilinearMatrixEquiv p hr c)
  have hclass₀ := cohomologyClass_bilinearCocycleOfMatrix p hr c
  constructor
  · intro hall
    obtain ⟨d, ρ₀, hρ₀, hirr₀⟩ := exists_isIrreducibleProjectiveRep_finite α₀ hchar
    obtain ⟨hdim, W, _, _, σ, hσ, hirr_σ, heqv⟩ := hall hclass₀ hρ₀ hirr₀
    obtain ⟨hrHn, hCn⟩ := rank_eq_of_pi_equiv p hr H c (Nat.Prime.pos Fact.out)
      (pow_one p).symm hrH hρ₀ hirr₀ hdim (fun _ ↦ σ) (fun _ ↦ ⟨hσ, hirr_σ⟩) heqv
    refine ⟨hrHn, hCn, ?_⟩
    by_contra hnot_le
    obtain ⟨W₀, hW₀, _, hirr_σ₀, hcases⟩ := abelian_restriction_of_prime_sq_finrank p hr H hH c
      hrH hclass₀ hρ₀ hirr₀ (by rw [hdim, hrHn])
    rcases hcases with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨hle, _⟩ | ⟨_, g, hg_dist, heqv₀⟩⟩
    · omega
    · omega
    · exact hnot_le hle
    · exact not_isLinearlyProjectiveEquiv_repeated_of_distinct hp_two hirr_σ
        (fun j ↦ (isIrreducibleProjectiveRep_conjProjectiveRep_iff α₀ _ (g j)).mpr hirr_σ₀)
        hg_dist (heqv.symm.trans heqv₀)
  · rintro ⟨rfl, hCn, hle⟩ α _ hα V _ _ ρ hρ hirr
    have hdimV : Module.finrank ℂ V = p ^ (rH + 1) := by
      rw [finrank_eq_of_class_eq p hr c hα hρ hirr, hCn]
    obtain ⟨W₀, hW₀, hσ₀, hirr_σ₀, hcases⟩ :=
      abelian_restriction_of_prime_sq_finrank p hr H hH c hrH hα hρ hirr hdimV
    rcases hcases with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨_, heqv⟩ | ⟨hnot, _⟩⟩
    · omega
    · omega
    · exact ⟨hdimV, W₀, inferInstance, inferInstance,
        projectiveSubrep (hρ.comp H.subtype) hW₀, hσ₀, hirr_σ₀, heqv⟩
    · exact absurd hle hnot

private theorem skewBlockMatrix_mulVec_eq_zero_iff {p t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) (v : Fin t → ZMod p) (w : Fin s → ZMod p) :
    skewBlockMatrix C *ᵥ Sum.elim v w = 0 ↔ Cᵀ *ᵥ v = 0 ∧ C *ᵥ w = 0 := by
  have hL (i : Fin t) : (skewBlockMatrix C *ᵥ Sum.elim v w) (Sum.inl i) = (C *ᵥ w) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hR (j : Fin s) : (skewBlockMatrix C *ᵥ Sum.elim v w) (Sum.inr j) = -(Cᵀ *ᵥ v) j := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib, mul_comm]
  constructor
  · intro h
    exact ⟨funext fun j ↦ neg_eq_zero.mp (by simpa [hR] using congrFun h (Sum.inr j)),
      funext fun i ↦ by simpa [hL] using congrFun h (Sum.inl i)⟩
  · rintro ⟨hv, hw⟩; ext x; rcases x with i | j
    · rw [hL, hw]; rfl
    · rw [hR, hv]; simp

private theorem mem_skewPairingRadical_bilinearCocycleOfMatrix_coords (p : ℕ) [NeZero p]
    {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (C : Matrix (Fin t) (Fin s) (ZMod p))
    {g : AbelianPProd p r s} (hg : g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C)) :
    Cᵀ *ᵥ (fun k ↦ castToZModP p (hr k) (g.1 k).toAdd) = 0 ∧
      C *ᵥ (fun l ↦ (g.2 l).toAdd) = 0 := by
  rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff] at hg
  have hvw : (coordHom p hr g).toAdd =
      Sum.elim (fun k ↦ castToZModP p (hr k) (g.1 k).toAdd) (fun l ↦ (g.2 l).toAdd) := by
    ext x; rcases x with k | l <;> simp [coordHom_def]
  rwa [hvw, skewBlockMatrix_mulVec_eq_zero_iff] at hg

/-- Radical-containment characterization for Form `(A)`: `skewPairingRadical` lies in
`formASubgroup p hr i j` iff every vector in `ker Cᵀ` vanishes at `i` and `j`. -/
theorem skewPairingRadical_le_formASubgroup_iff (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i j : Fin t) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formASubgroup (s := s) p hr i j ↔
      ∀ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 → v i = 0 ∧ v j = 0 := by
  constructor
  · intro hle v hv
    obtain ⟨g, hg⟩ := coordHom_surjective p hr (s := s) (Multiplicative.ofAdd (Sum.elim v 0))
    have hg_rad : g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
      rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hg, toAdd_ofAdd,
        skewBlockMatrix_mulVec_eq_zero_iff]
      exact ⟨hv, Matrix.mulVec_zero C⟩
    have hg_H := (mem_formASubgroup_iff p hr i j).mp (hle hg_rad)
    have hvi : castToZModP p (hr i) (g.1 i).toAdd = v i := by
      simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inl i)) hg
    have hvj : castToZModP p (hr j) (g.1 j).toAdd = v j := by
      simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inl j)) hg
    exact ⟨hvi ▸ hg_H.1, hvj ▸ hg_H.2⟩
  · intro h g hg
    exact (mem_formASubgroup_iff p hr i j).mpr
      (h _ (mem_skewPairingRadical_bilinearCocycleOfMatrix_coords p hr C hg).1)

/-- For Form `(A)`, a rank increase from `(C.submatrix (skipTwo ht hij) id).rank = n` to
`C.rank = n + 1` prevents `skewPairingRadical` from lying inside `formASubgroup p hr i j`. -/
theorem not_skewPairingRadical_le_formASubgroup_of_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (ht : 2 ≤ t) {i j : Fin t} (hij : i ≠ j)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {n : ℕ}
    (hsub : (C.submatrix (skipTwo ht hij) id).rank = n) (hC : C.rank = n + 1) :
    ¬ skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formASubgroup (s := s) p hr i j := by
  intro hle
  rw [skewPairingRadical_le_formASubgroup_iff] at hle
  obtain ⟨v, hv, hne⟩ := exists_transpose_mulVec_eq_zero_ne_of_twoRow_rank_add_one ht
    (skipTwo ht hij) hij (skipTwo_ne_left ht hij) (skipTwo_ne_right ht hij) C hsub hC
  exact hne.elim (fun h ↦ h (hle v hv).1) (fun h ↦ h (hle v hv).2)

/-- Radical-containment characterization for Form `(C)`: `skewPairingRadical` lies in
`formCSubgroup p hr s i j` iff `ker Cᵀ` vanishes at `i` and `ker C` vanishes at `j`. -/
theorem skewPairingRadical_le_formCSubgroup_iff (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i : Fin t) (j : Fin s)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formCSubgroup p hr s i j ↔
      (∀ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 → v i = 0) ∧
        (∀ w : Fin s → ZMod p, C *ᵥ w = 0 → w j = 0) := by
  constructor
  · intro hle
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨g, hg⟩ := coordHom_surjective p hr (s := s) (Multiplicative.ofAdd (Sum.elim v 0))
      have hg_rad : g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
        rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hg, toAdd_ofAdd,
          skewBlockMatrix_mulVec_eq_zero_iff]
        exact ⟨hv, Matrix.mulVec_zero C⟩
      have hvi : castToZModP p (hr i) (g.1 i).toAdd = v i := by
        simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inl i)) hg
      exact hvi ▸ ((mem_formCSubgroup_iff p hr s i j).mp (hle hg_rad)).1
    · obtain ⟨g, hg⟩ := coordHom_surjective p hr (s := s) (Multiplicative.ofAdd (Sum.elim 0 w))
      have hg_rad : g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
        rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hg, toAdd_ofAdd,
          skewBlockMatrix_mulVec_eq_zero_iff]
        exact ⟨Matrix.mulVec_zero Cᵀ, hw⟩
      have hwj : (g.2 j).toAdd = w j := by
        simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inr j)) hg
      exact hwj ▸ ((mem_formCSubgroup_iff p hr s i j).mp (hle hg_rad)).2
  · rintro ⟨hv0, hw0⟩ g hg
    have hcoords := mem_skewPairingRadical_bilinearCocycleOfMatrix_coords p hr C hg
    exact (mem_formCSubgroup_iff p hr s i j).mpr ⟨hv0 _ hcoords.1, hw0 _ hcoords.2⟩

/-- Radical-containment characterization for Form `(D)`: `skewPairingRadical` lies in
`formDSubgroup p r s j₁ j₂` iff every vector in `ker C` vanishes at `j₁` and `j₂`. -/
theorem skewPairingRadical_le_formDSubgroup_iff (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (j₁ j₂ : Fin s)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formDSubgroup p r s j₁ j₂ ↔
      ∀ w : Fin s → ZMod p, C *ᵥ w = 0 → w j₁ = 0 ∧ w j₂ = 0 := by
  constructor
  · intro hle w hw
    obtain ⟨g, hg⟩ := coordHom_surjective p hr (s := s) (Multiplicative.ofAdd (Sum.elim 0 w))
    have hg_rad : g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
      rw [mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, hg, toAdd_ofAdd,
        skewBlockMatrix_mulVec_eq_zero_iff]
      exact ⟨Matrix.mulVec_zero Cᵀ, hw⟩
    have hg_H := (mem_formDSubgroup_iff p r s j₁ j₂).mp (hle hg_rad)
    have hw1 : (g.2 j₁).toAdd = w j₁ := by
      simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inr j₁)) hg
    have hw2 : (g.2 j₂).toAdd = w j₂ := by
      simpa [coordHom_def] using congrArg (fun x ↦ x.toAdd (Sum.inr j₂)) hg
    exact ⟨hw1 ▸ hg_H.1, hw2 ▸ hg_H.2⟩
  · intro h g hg
    exact (mem_formDSubgroup_iff p r s j₁ j₂).mpr
      (h _ (mem_skewPairingRadical_bilinearCocycleOfMatrix_coords p hr C hg).2)

/-- For Form `(D)`, a rank increase from `(C.submatrix id (skipTwo hs hj)).rank = n` to
`C.rank = n + 1` prevents `skewPairingRadical` from lying inside `formDSubgroup p r s j₁ j₂`. -/
theorem not_skewPairingRadical_le_formDSubgroup_of_rank_add_one (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (hs : 2 ≤ s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) {n : ℕ}
    (hsub : (C.submatrix id (skipTwo hs hj)).rank = n) (hC : C.rank = n + 1) :
    ¬ skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formDSubgroup p r s j₁ j₂ := by
  intro hle
  rw [skewPairingRadical_le_formDSubgroup_iff] at hle
  obtain ⟨w, hw, hne⟩ := exists_mulVec_eq_zero_ne_of_twoCol_rank_add_one hs
    (skipTwo hs hj) hj (skipTwo_ne_left hs hj) (skipTwo_ne_right hs hj) C hsub hC
  exact hne.elim (fun h ↦ h (hle w hw).1) (fun h ↦ h (hle w hw).2)

end IndexP2Bridges

/-! ### 3. Repaired Theorem `\label{indexp2}` (`Proj_Abelian.tex`, lines 1039–1089) -/

section IndexP2Counting

/-- **Theorem `\label{indexp2}` (1)(i)** (Form `(A)`, irreducible restriction): for `2 ≤ t`,
distinct `i, j : Fin t`, and `n ≤ t - 2`, there are `p ^ (2 * n) * Z p (t - 2) s n` bilinear
cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to
`formASubgroup p hr i j` with dimension `p ^ n`. -/
theorem indexp2_formA_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 2 ≤ t) {i j : Fin t} (hij : i ≠ j) {n : ℕ} (hn : n ≤ t - 2) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formASubgroup (s := s) p hr i j) (p ^ n) c } =
      p ^ (2 * n) * Z p (t - 2) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipTwo ht hij) id).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formASubgroup (s := s) p hr i j) c
      (index_skewPairingRadical_formASubgroup p hr ht hij _)]
  exact natCard_matrix_twoRow_rank_eq p ht (skipTwo ht hij) hij
    (skipTwo_ne_left ht hij) (skipTwo_ne_right ht hij) n hn

/-- **Theorem `\label{indexp2}` (1)(ii)** (Form `(A)`, `p`-splitting): for `2 ≤ t`, distinct
`i, j : Fin t`, and `n ≤ t - 2`, there are `p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1) *
Z p (t - 2) s n` bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension
`p ^ (n + 1)` and `ρ|_H` splits into `p` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formA_split_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 2 ≤ t) {i j : Fin t} (hij : i ≠ j) {n : ℕ} (hn : n ≤ t - 2) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formASubgroup (s := s) p hr i j) (p ^ (n + 1)) p c } =
      p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1) * Z p (t - 2) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipTwo ht hij) id).rank = n ∧ C.rank = n + 1) fun c ↦ by
      rw [primeSq_middle_distinct_iff_rank p hr (formASubgroup (s := s) p hr i j)
        (index_formASubgroup p hr hij) c (index_skewPairingRadical_formASubgroup p hr ht hij _)]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, not_skewPairingRadical_le_formASubgroup_of_rank_add_one p hr ht hij _ h1 h2⟩⟩]
  exact natCard_matrix_twoRow_rank_add_one p ht (skipTwo ht hij) hij
    (skipTwo_ne_left ht hij) (skipTwo_ne_right ht hij) n hn

/-- **Theorem `\label{indexp2}` (1)(iii)** (Form `(A)`, `p²`-splitting): for `2 ≤ t`, distinct
`i, j : Fin t`, and `n ≤ t - 2`, there are `p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p) *
Z p (t - 2) s n` bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension
`p ^ (n + 2)` and `ρ|_H` splits into `p²` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formA_split_p2 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 2 ≤ t) {i j : Fin t} (hij : i ≠ j) {n : ℕ} (hn : n ≤ t - 2) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formASubgroup (s := s) p hr i j) (p ^ (n + 2)) (p ^ 2) c } =
      p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p) * Z p (t - 2) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipTwo ht hij) id).rank = n ∧ C.rank = n + 2)
    fun c ↦ primeSq_distinct_restriction_iff_rank p hr (formASubgroup (s := s) p hr i j)
      (index_formASubgroup p hr hij) c (index_skewPairingRadical_formASubgroup p hr ht hij _)]
  exact natCard_matrix_twoRow_rank_add_two p ht (skipTwo ht hij) hij
    (skipTwo_ne_left ht hij) (skipTwo_ne_right ht hij) n hn

/-- **Theorem `\label{indexp2}` (2)(i)** (Form `(B)`, irreducible restriction): for `1 ≤ t`,
`i : Fin t` with `2 ≤ r i`, and `n ≤ t - 1`, there are `p ^ n * Z p (t - 1) s n` bilinear
cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to
`formBSubgroup p i hi` with dimension `p ^ n`. -/
theorem indexp2_formB_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) (hi : 2 ≤ r i) {n : ℕ} (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formBSubgroup (s := s) p i hi) (p ^ n) c } =
      p ^ n * Z p (t - 1) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) id).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formBSubgroup (s := s) p i hi) c
      (index_skewPairingRadical_formBSubgroup p hr ht i hi _)]
  exact natCard_matrix_skipRow_rank_eq p ht i n hn

/-- **Theorem `\label{indexp2}` (2)(ii)** (Form `(B)`, `p`-splitting): for `1 ≤ t`, `i : Fin t`
with `2 ≤ r i`, and `n ≤ t - 1`, there are `p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n`
bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and
`ρ|_H` splits into `p` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formB_split_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) (hi : 2 ≤ r i) {n : ℕ} (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formBSubgroup (s := s) p i hi) (p ^ (n + 1)) p c } =
      p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) id).rank = n ∧ C.rank = n + 1) fun c ↦ by
      rw [primeSq_middle_distinct_iff_rank p hr (formBSubgroup (s := s) p i hi)
        (index_formBSubgroup p i hi) c (index_skewPairingRadical_formBSubgroup p hr ht i hi _)]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, not_skewPairingRadical_le_formBSubgroup p hr i hi _⟩⟩]
  exact natCard_matrix_skipRow_rank_add_one p ht i n hn

/-- For Form `(B)`, no bilinear cohomology class has multiplicity-`p` restriction (`R_α ≰ H`). -/
theorem indexp2_formB_no_multiplicity_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) (hi : 2 ≤ r i) (n : ℕ) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsRepeatedIrrep p (formBSubgroup (s := s) p i hi) (p ^ (n + 1)) p c } = 0 := by
  have : IsEmpty { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsRepeatedIrrep p (formBSubgroup (s := s) p i hi) (p ^ (n + 1)) p c } :=
    ⟨fun ⟨c, hc⟩ ↦ by
      have h := (primeSq_middle_repeated_iff_rank p hr (formBSubgroup (s := s) p i hi)
        (index_formBSubgroup p i hi) c
        (index_skewPairingRadical_formBSubgroup p hr ht i hi _)).mp hc
      exact not_skewPairingRadical_le_formBSubgroup p hr i hi _ h.2.2⟩
  exact Nat.card_of_isEmpty

/-- For Form `(B)`, no bilinear cohomology class splits into `p²` distinct irreps on `H`. -/
theorem indexp2_formB_no_split_p2 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) (hi : 2 ≤ r i) (n : ℕ) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formBSubgroup (s := s) p i hi) (p ^ (n + 2)) (p ^ 2) c } = 0 := by
  have : IsEmpty { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formBSubgroup (s := s) p i hi) (p ^ (n + 2)) (p ^ 2) c } :=
    ⟨fun ⟨c, hc⟩ ↦ by
      obtain ⟨hsub, hC⟩ := (primeSq_distinct_restriction_iff_rank p hr
        (formBSubgroup (s := s) p i hi) (index_formBSubgroup p i hi) c
        (index_skewPairingRadical_formBSubgroup p hr ht i hi _)).mp hc
      let C := schurMultiplierBilinearMatrixEquiv p hr c
      let eT : Fin t ≃ Fin (t - 1 + 1) := finCongr (by omega)
      let C' : Matrix (Fin (t - 1 + 1)) (Fin s) (ZMod p) := C.submatrix eT.symm id
      have hC'_rk : C'.rank = C.rank := Matrix.rank_submatrix C eT.symm (Equiv.refl (Fin s))
      have hsub' : C'.submatrix (eT i).succAbove id = C.submatrix (skipFin ht i) id := by
        ext k l; simp [C', eT, skipFin_apply]
      have hcases := matrix_rank_eq_or_add_one_of_succAbove_row (eT i) C'
      rw [hC'_rk, hsub', hsub, hC] at hcases
      omega⟩
  exact Nat.card_of_isEmpty

/-- **Theorem `\label{indexp2}` (3)(i)** (Form `(C)`, irreducible restriction): for `1 ≤ t`,
`1 ≤ s`, `i : Fin t`, `j : Fin s`, and `n ≤ t - 1`, there are `p ^ (2 * n) * Z p (t - 1) (s - 1) n`
bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to
`formCSubgroup p hr s i j` with dimension `p ^ n`. -/
theorem indexp2_formC_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) {n : ℕ}
    (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formCSubgroup p hr s i j) (p ^ n) c } =
      p ^ (2 * n) * Z p (t - 1) (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formCSubgroup p hr s i j) c
      (index_skewPairingRadical_formCSubgroup p hr ht hs i j _)]
  exact natCard_matrix_skipRowCol_rank_eq p ht hs i j n hn

/-- **Theorem `\label{indexp2}` (3)(ii)** (Form `(C)`, `p`-splitting): for `1 ≤ t`, `1 ≤ s`,
`i : Fin t`, `j : Fin s`, and `n ≤ t - 1`, there are
`p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1)) * Z p (t - 1) (s - 1) n`
bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and
`ρ|_H` splits into `p` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formC_split_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) {n : ℕ}
    (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formCSubgroup p hr s i j) (p ^ (n + 1)) p c } =
      p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1)) *
        Z p (t - 1) (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 1 ∧
      ((∃ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 ∧ v i ≠ 0) ∨
       (∃ w : Fin s → ZMod p, C *ᵥ w = 0 ∧ w j ≠ 0)))
    fun c ↦ by
      rw [primeSq_middle_distinct_iff_rank p hr (formCSubgroup p hr s i j)
        (index_formCSubgroup p hr s i j) c
        (index_skewPairingRadical_formCSubgroup p hr ht hs i j _),
        skewPairingRadical_le_formCSubgroup_iff, not_and_or]
      push Not; rfl]
  exact natCard_matrix_skipRowCol_rank_add_one_ker_ne p ht hs i j n hn

/-- **Theorem `\label{indexp2}` (3)(ii')** (Form `(C)`, omitted multiplicity-`p` branch): for
`1 ≤ t`, `1 ≤ s`, `i : Fin t`, `j : Fin s`, and `n ≤ t - 1`, there are
`p ^ (2 * n) * (p - 1) * Z p (t - 1) (s - 1) n` bilinear cohomology classes `[α]` such that
every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and `ρ|_H ≃ p • σ₀`. -/
theorem indexp2_formC_multiplicity_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) {n : ℕ}
    (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsRepeatedIrrep p (formCSubgroup p hr s i j) (p ^ (n + 1)) p c } =
      p ^ (2 * n) * (p - 1) * Z p (t - 1) (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 1 ∧
      (∀ v : Fin t → ZMod p, Cᵀ *ᵥ v = 0 → v i = 0) ∧
      (∀ w : Fin s → ZMod p, C *ᵥ w = 0 → w j = 0))
    fun c ↦ by
      rw [primeSq_middle_repeated_iff_rank p hr (formCSubgroup p hr s i j)
        (index_formCSubgroup p hr s i j) c
        (index_skewPairingRadical_formCSubgroup p hr ht hs i j _),
        skewPairingRadical_le_formCSubgroup_iff]]
  exact natCard_matrix_skipRowCol_rank_add_one_ker_zero p ht hs i j n hn

/-- **Theorem `\label{indexp2}` (3)(iii)** (Form `(C)`, `p²`-splitting): for `1 ≤ t`, `1 ≤ s`,
`i : Fin t`, `j : Fin s`, and `n ≤ t - 1`, there are
`p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1) * Z p (t - 1) (s - 1) n`
bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 2)` and
`ρ|_H` splits into `p²` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formC_split_p2 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s) {n : ℕ}
    (hn : n ≤ t - 1) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formCSubgroup p hr s i j) (p ^ (n + 2)) (p ^ 2) c } =
      p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1) *
        Z p (t - 1) (s - 1) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix (skipFin ht i) (skipFin hs j)).rank = n ∧ C.rank = n + 2)
    fun c ↦ primeSq_distinct_restriction_iff_rank p hr (formCSubgroup p hr s i j)
      (index_formCSubgroup p hr s i j) c
      (index_skewPairingRadical_formCSubgroup p hr ht hs i j _)]
  exact natCard_matrix_skipRowCol_rank_add_two p ht hs i j n hn

/-- **Theorem `\label{indexp2}` (4)(i)** (omitted Form `(D)`, irreducible restriction): for
`2 ≤ s`, distinct `j₁, j₂ : Fin s`, and `n ≤ t`, there are `p ^ (2 * n) * Z p t (s - 2) n`
bilinear cohomology classes `[α]` such that every `ρ ∈ Irr^α(G)` restricts irreducibly to
`formDSubgroup p r s j₁ j₂` with dimension `p ^ n`. -/
theorem indexp2_formD_irreducible (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (hs : 2 ≤ s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) {n : ℕ} (hn : n ≤ t) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsIrreducible p (formDSubgroup p r s j₁ j₂) (p ^ n) c } =
      p ^ (2 * n) * Z p t (s - 2) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix id (skipTwo hs hj)).rank = n ∧ C.rank = n)
    fun c ↦ irred_restriction_iff_rank p hr (formDSubgroup p r s j₁ j₂) c
      (index_skewPairingRadical_formDSubgroup p hr hs hj _)]
  exact natCard_matrix_twoCol_rank_eq p hs (skipTwo hs hj) hj
    (skipTwo_ne_left hs hj) (skipTwo_ne_right hs hj) n hn

/-- **Theorem `\label{indexp2}` (4)(ii)** (omitted Form `(D)`, `p`-splitting): for `2 ≤ s`,
distinct `j₁, j₂ : Fin s`, and `n ≤ t`, there are
`p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1) * Z p t (s - 2) n` bilinear cohomology classes `[α]`
such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 1)` and `ρ|_H` splits into `p` pairwise
inequivalent irreducible constituents. -/
theorem indexp2_formD_split_p (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (hs : 2 ≤ s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) {n : ℕ} (hn : n ≤ t) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formDSubgroup p r s j₁ j₂) (p ^ (n + 1)) p c } =
      p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1) * Z p t (s - 2) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix id (skipTwo hs hj)).rank = n ∧ C.rank = n + 1) fun c ↦ by
      rw [primeSq_middle_distinct_iff_rank p hr (formDSubgroup p r s j₁ j₂)
        (index_formDSubgroup p r s hj) c (index_skewPairingRadical_formDSubgroup p hr hs hj _)]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, not_skewPairingRadical_le_formDSubgroup_of_rank_add_one p hr hs hj _ h1 h2⟩⟩]
  exact natCard_matrix_twoCol_rank_add_one p hs (skipTwo hs hj) hj
    (skipTwo_ne_left hs hj) (skipTwo_ne_right hs hj) n hn

/-- **Theorem `\label{indexp2}` (4)(iii)** (omitted Form `(D)`, `p²`-splitting): for `2 ≤ s`,
distinct `j₁, j₂ : Fin s`, and `n ≤ t`, there are
`p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p) * Z p t (s - 2) n` bilinear cohomology
classes `[α]` such that every `ρ ∈ Irr^α(G)` has dimension `p ^ (n + 2)` and `ρ|_H` splits into
`p²` pairwise inequivalent irreducible constituents. -/
theorem indexp2_formD_split_p2 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ k, 1 ≤ r k) (hs : 2 ≤ s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) {n : ℕ} (hn : n ≤ t) :
    Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
      RestrictsDistinctIrreps p (formDSubgroup p r s j₁ j₂) (p ^ (n + 2)) (p ^ 2) c } =
      p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p) * Z p t (s - 2) n := by
  rw [natCard_bilinear_eq_matrix p hr _
    (fun C ↦ (C.submatrix id (skipTwo hs hj)).rank = n ∧ C.rank = n + 2)
    fun c ↦ primeSq_distinct_restriction_iff_rank p hr (formDSubgroup p r s j₁ j₂)
      (index_formDSubgroup p r s hj) c (index_skewPairingRadical_formDSubgroup p hr hs hj _)]
  exact natCard_matrix_twoCol_rank_add_two p hs (skipTwo hs hj) hj
    (skipTwo_ne_left hs hj) (skipTwo_ne_right hs hj) n hn

/-- **Repaired Theorem `\label{indexp2}`** (`Proj_Abelian.tex`, lines 1039–1089): combined
branch-counting statement for index-`p²` subgroups of Forms `(A)`, `(B)` (with `2 ≤ r i`), `(C)`
(including the omitted multiplicity-`p` branch), and `(D)` (omitted from the paper), without the
spurious `c ≠ 0` restriction that fails at `n = 0`. -/
theorem indexp2 (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) :
    (2 ≤ t → ∀ (i j : Fin t), i ≠ j →
      let H := formASubgroup (s := s) p hr i j
      ∀ n ≤ t - 2,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ (2 * n) * Z p (t - 2) s n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ (2 * n) * (p + 1) * (p ^ (s - n) - 1) * Z p (t - 2) s n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c } =
          p ^ (2 * n) * (p ^ (s - n) - 1) * (p ^ (s - n) - p) * Z p (t - 2) s n) ∧
    (1 ≤ t → ∀ (i : Fin t) (hi : 2 ≤ r i),
      let H := formBSubgroup (s := s) p i hi
      ∀ n ≤ t - 1,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ n * Z p (t - 1) s n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ n * (p ^ (s - n) - 1) * Z p (t - 1) s n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsRepeatedIrrep p H (p ^ (n + 1)) p c } = 0 ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c } = 0) ∧
    (1 ≤ t → 1 ≤ s → ∀ (i : Fin t) (j : Fin s),
      let H := formCSubgroup p hr s i j
      ∀ n ≤ t - 1,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ (2 * n) * Z p (t - 1) (s - 1) n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ (2 * n + 1) * ((p ^ (t - n - 1) - 1) + (p ^ (s - n - 1) - 1)) *
            Z p (t - 1) (s - 1) n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsRepeatedIrrep p H (p ^ (n + 1)) p c } =
          p ^ (2 * n) * (p - 1) * Z p (t - 1) (s - 1) n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c } =
          p ^ (2 * n + 1) * (p ^ (t - n - 1) - 1) * (p ^ (s - n - 1) - 1) *
            Z p (t - 1) (s - 1) n) ∧
    (2 ≤ s → ∀ (j₁ j₂ : Fin s), j₁ ≠ j₂ →
      let H := formDSubgroup p r s j₁ j₂
      ∀ n ≤ t,
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsIrreducible p H (p ^ n) c } = p ^ (2 * n) * Z p t (s - 2) n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 1)) p c } =
          p ^ (2 * n) * (p + 1) * (p ^ (t - n) - 1) * Z p t (s - 2) n ∧
        Nat.card { c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) //
          RestrictsDistinctIrreps p H (p ^ (n + 2)) (p ^ 2) c } =
          p ^ (2 * n) * (p ^ (t - n) - 1) * (p ^ (t - n) - p) * Z p t (s - 2) n) :=
  ⟨fun ht2 _ _ hij _ hn ↦ ⟨indexp2_formA_irreducible p hr ht2 hij hn,
      indexp2_formA_split_p p hr ht2 hij hn, indexp2_formA_split_p2 p hr ht2 hij hn⟩,
   fun ht1 i hi n hn ↦ ⟨indexp2_formB_irreducible p hr ht1 i hi hn,
      indexp2_formB_split_p p hr ht1 i hi hn, indexp2_formB_no_multiplicity_p p hr ht1 i hi n,
      indexp2_formB_no_split_p2 p hr ht1 i hi n⟩,
   fun ht1 hs1 i j _ hn ↦ ⟨indexp2_formC_irreducible p hr ht1 hs1 i j hn,
      indexp2_formC_split_p p hr ht1 hs1 i j hn,
      indexp2_formC_multiplicity_p p hr ht1 hs1 i j hn,
      indexp2_formC_split_p2 p hr ht1 hs1 i j hn⟩,
   fun hs2 _ _ hj _ hn ↦ ⟨indexp2_formD_irreducible p hr hs2 hj hn,
      indexp2_formD_split_p p hr hs2 hj hn, indexp2_formD_split_p2 p hr hs2 hj hn⟩⟩

end IndexP2Counting

end Papers.arxiv_2311_11049
