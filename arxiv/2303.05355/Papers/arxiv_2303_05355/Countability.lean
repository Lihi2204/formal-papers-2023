module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v2),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.BaireContinuity
public import PaperLib.Logic.ReverseMathematics.HigherOrderConservativity
public import Papers.arxiv_2303_05355.Introduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Countability Principles for Cantor Space in Higher-Order Arithmetic

This module formalizes all propositions and corollaries of Section 2 ("Countability") of
Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v2`, lines 236–329):

1. **Refutation of $\mathsf{C}_{\mathrm{enum}}$ in $\mathsf{RCA}_0^2$**: Cantor diagonalization
   $g(m) = 1 \mathbin{\dot{-}} f_m(m)$ refutes countable binary enumeration both in second-order
   models of $\mathsf{RCA}_0^*$ / $\mathsf{RCA}_0$ (`not_codedBinEnum_of_modelsRCA0Star`,
   `not_codedBinEnum_of_modelsRCA0`) and in finite-type structures
   (`not_modelsCEnum_of_rca02`, `not_modelsCEnum_of_isRCA0Omega`).
2. **Nonexistence of binary injection range characteristic functions
   (`Proposition \ref{p:norange}`)**: in $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$, no
   injection $\Phi : 2^{\mathbb{N}} \to \mathbb{N}$ admits a characteristic function for its binary
   range
   (`not_exists_binRangePosChar_of_inj`, `not_exists_binRangeChar_of_inj`), and consequently
   $\neg \mathsf{C}_{\mathrm{bij}}$ holds (`not_modelsCBij_of_qfac01`).
3. **Unprovability of $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$**: combining
   Normann--Sanders consistency of $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} +
   \mathsf{C}_{\mathrm{inj}}$ with $\neg \mathsf{C}_{\mathrm{bij}}$ shows that
   $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$ fails in a model of
   $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$
   (`exists_z2Omega_qfac01_cInj_not_cBij`, `not_provable_cInj_imp_cBij_z2Omega_qfac01`).
4. **Refutation of $\mathsf{C}_{\mathrm{inj}}$ from $\Sigma^1_1$ comprehension with type-$2$
   parameters**: `ModelsSigma11CA2` (inhabited on `TypeStructure.full`) together with
   $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$ refutes $\mathsf{C}_{\mathrm{inj}}$
   (`not_modelsCInj_of_qfac01_sigma11CA2`).
5. **$\mathsf{C}_{\mathrm{inj}}$ implies $(\exists^2)$ over $\mathsf{RCA}_0^\omega$
   (`Proposition \ref{prop:injaca}`)**: any injection $\Phi : 2^{\mathbb{N}} \to \mathbb{N}$ yields
   a sequentially discontinuous type-$2$ functional and hence $(\exists^2)$
   (`modelsExists2_of_modelsCInj`).

## Main declarations

- `IsCodedBinEnum`, `isCodedBinEnum_def`, `isCodedBinEnum_iff`, `ModelsCodedBinEnum`,
  `modelsCodedBinEnum_def`, `modelsCodedBinEnum_iff`, `not_codedBinEnum_of_modelsRCA0Star`,
  `not_codedBinEnum_of_modelsRCA0`, `not_modelsCodedBinEnum_of_modelsRCA0`,
  `not_modelsCEnum_of_rca02`, `not_modelsCEnum_of_isRCA0Omega`.
- `not_exists_binRangePosChar_of_inj`, `not_exists_binRangeChar_of_inj`,
  `not_modelsCBij_of_qfac01`.
- `exists_z2Omega_qfac01_cInj_not_cBij`, `not_provable_cInj_imp_cBij_z2Omega_qfac01`.
- `ModelsSigma11CA2`, `modelsSigma11CA2_def`, `modelsSigma11CA2_iff`, `modelsSigma11CA2_full`,
  `not_modelsCInj_of_qfac01_sigma11CA2`.
- `modelsExists2_of_modelsCInj`.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v2`, Section 2):
  - `Proposition` (lines 257–266): `not_codedBinEnum_of_modelsRCA0`,
    `not_modelsCodedBinEnum_of_modelsRCA0`, `not_modelsCEnum_of_rca02`,
    `not_modelsCEnum_of_isRCA0Omega`.
  - `Proposition \ref{p:norange}` (lines 275–289): `not_exists_binRangePosChar_of_inj`,
    `not_exists_binRangeChar_of_inj`, `not_modelsCBij_of_qfac01`.
  - `Corollary` (lines 297–301): `exists_z2Omega_qfac01_cInj_not_cBij`,
    `not_provable_cInj_imp_cBij_z2Omega_qfac01`.
  - `Corollary` (lines 308–315): `ModelsSigma11CA2`, `modelsSigma11CA2_full`,
    `not_modelsCInj_of_qfac01_sigma11CA2`.
  - `Proposition \ref{prop:injaca}` (lines 320–325): `modelsExists2_of_modelsCInj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

open scoped SimpleType
open TypeStructure

section Helpers

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hne.symm))

private theorem mPair_le_bound {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (x y : M₀) :
    ExpArith.mPair x y ≤ (x + y) * (x + y + 1) + y := by
  rw [ExpArith.mPair_def]
  have h2 : (0 : M₀) < 2 := by
    rw [← one_add_one_eq_two]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one 1)
  exact add_le_add (ExpArith.divM_le hI0 h2) le_rfl

/-- Binary clamping functional `toBinOp f x = opBool (f x)` projecting $0 \to 0$ onto
$2^{\mathbb{N}}$ while fixing all binary sequences. -/
private noncomputable def toBinOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  M.app (combB hC .base .base .base) (opBool hC hA)

private theorem isBinSeq_app_toBinOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (f : M.carrier (.base ⇒ .base)) :
    M.IsBinSeq (M.app (toBinOp hC hA) f) := fun x ↦ by
  rw [M.evalNat1_def, toBinOp, app_combB, ← M.ofNat_toNat (M.app f (M.ofNat x)), ← M.evalNat1_def]
  exact evalNat1_opBool_le hC hA _

private theorem app_toBinOp_eq_self {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) {g : M.carrier (.base ⇒ .base)} (hg : M.IsBinSeq g) :
    M.app (toBinOp hC hA) g = g := by
  refine M.ext_evalNat1 fun x ↦ ?_
  have hg_rw : M.app g (M.ofNat x) = M.ofNat (M.evalNat1 g x) :=
    (M.ofNat_toNat (M.app g (M.ofNat x))).symm
  rw [M.evalNat1_def (M.app (toBinOp hC hA) g) x, toBinOp, app_combB, hg_rw, ← M.evalNat1_def]
  by_cases h0 : M.evalNat1 g x = 0
  · rw [h0, (evalNat1_opBool_eq_zero_iff hC hA 0).mpr rfl]
  · have h1 : M.evalNat1 g x = 1 := eq_one_of_le_one_of_ne_zero (hg x) h0
    rw [(evalNat1_opBool_eq_one_iff hC hA _).mpr h0, h1]

end Helpers

section EnumerationRefutation

/-- Predicate asserting that a coded function $F : M_0 \to M_0$ enumerates all coded binary
sequences $g : M_0 \to \{0, 1\}$ via $f_n(m) = F(\langle n, m \rangle)$. -/
@[expose] def IsCodedBinEnum (M₀ : Type*) [ExpArith M₀] (𝒮 : Set (Set M₀))
    (F : M₀ → M₀) : Prop :=
  IsCodedFun M₀ 𝒮 F ∧
    ∀ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g → (∀ m : M₀, g m ≤ 1) →
      ∃ n : M₀, ∀ m : M₀, F (ExpArith.mPair n m) = g m

/-- Definitional unfolding of `IsCodedBinEnum`. -/
theorem isCodedBinEnum_def (M₀ : Type*) [ExpArith M₀] (𝒮 : Set (Set M₀)) (F : M₀ → M₀) :
    IsCodedBinEnum M₀ 𝒮 F =
      (IsCodedFun M₀ 𝒮 F ∧
        ∀ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g → (∀ m : M₀, g m ≤ 1) →
          ∃ n : M₀, ∀ m : M₀, F (ExpArith.mPair n m) = g m) := rfl

@[simp, grind =]
theorem isCodedBinEnum_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} {F : M₀ → M₀} :
    IsCodedBinEnum M₀ 𝒮 F ↔
      IsCodedFun M₀ 𝒮 F ∧
        ∀ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g → (∀ m : M₀, g m ≤ 1) →
          ∃ n : M₀, ∀ m : M₀, F (ExpArith.mPair n m) = g m := Iff.rfl

/-- Second-order countable binary enumeration principle $\mathsf{C}_{\mathrm{enum}}$ on
$(M_0, \mathcal{S})$. -/
@[expose] def ModelsCodedBinEnum (M₀ : Type*) [ExpArith M₀] (𝒮 : Set (Set M₀)) : Prop :=
  ∃ F : M₀ → M₀, IsCodedBinEnum M₀ 𝒮 F

/-- Definitional unfolding of `ModelsCodedBinEnum`. -/
theorem modelsCodedBinEnum_def (M₀ : Type*) [ExpArith M₀] (𝒮 : Set (Set M₀)) :
    ModelsCodedBinEnum M₀ 𝒮 = (∃ F : M₀ → M₀, IsCodedBinEnum M₀ 𝒮 F) := rfl

@[simp, grind =]
theorem modelsCodedBinEnum_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} :
    ModelsCodedBinEnum M₀ 𝒮 ↔ ∃ F : M₀ → M₀, IsCodedBinEnum M₀ 𝒮 F := Iff.rfl

/-- Cantor diagonalization in $\mathsf{RCA}_0^*$: for every coded function $F : M_0 \to M_0$, the
diagonal sequence $g(m) = 1 \mathbin{\dot{-}} F(\langle m, m \rangle)$ is coded and binary yet
differs from every row $m \mapsto F(\langle n, m \rangle)$. -/
theorem not_codedBinEnum_of_modelsRCA0Star {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0Star M₀ 𝒮) (F : M₀ → M₀) (hF : IsCodedFun M₀ 𝒮 F) :
    ¬ ∀ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g → (∀ m : M₀, g m ≤ 1) →
      ∃ n : M₀, ∀ m : M₀, F (ExpArith.mPair n m) = g m := by
  intro henum
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1
  let g : M₀ → M₀ := fun m ↦ ExpArith.subM 1 (F (ExpArith.mPair m m))
  have hg_zero_one : ∀ m : M₀, (F (ExpArith.mPair m m) = 0 → g m = 1) ∧
      (F (ExpArith.mPair m m) ≠ 0 → g m = 0) := fun m ↦ by
    refine ⟨fun h0 ↦ ?_, fun hnz ↦ ?_⟩
    · dsimp only [g]; rw [h0]
      exact (ExpArith.subM_eq_iff (zero_le : (0 : M₀) ≤ 1)).mpr (zero_add 1)
    · dsimp only [g]
      have h1 : (1 : M₀) ≤ F (ExpArith.mPair m m) := by
        simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hnz.symm)
      exact ExpArith.subM_eq_zero_of_le h1
  have hg_bin : ∀ m : M₀, g m ≤ 1 := fun m ↦ by
    by_cases h0 : F (ExpArith.mPair m m) = 0
    · rw [(hg_zero_one m).1 h0]
    · rw [(hg_zero_one m).2 h0]; exact zero_le
  let GF : Set M₀ := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (F x)}
  have hS : ∀ j : Fin 1, (![GF] j) ∈ 𝒮 := fun j ↦ by fin_cases j; exact hF
  let tm : L2Term 2 := .var ⟨0, by omega⟩
  let ty : L2Term 2 := .var ⟨1, by omega⟩
  let bnd : L2Term 2 := .add (.mul (.add tm tm) (.add (.add tm tm) .one)) tm
  let diagZero : L2Formula 2 1 :=
    L2Formula.bdExLe bnd (.and (ExpArith.mPairEqFormula tm.lift tm.lift (.var ⟨2, by omega⟩))
      (ExpArith.mPairMemFormula 0 (.var ⟨2, by omega⟩) .zero))
  let gr : L2Formula 2 1 :=
    (diagZero.and (.eq ty .one)).or (diagZero.not.and (.eq ty .zero))
  have hdiag_sigma0 : diagZero.IsSigma0 :=
    .bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (ExpArith.isSigma0_mPairMemFormula _ _ _))
  have hgr_sigma0 : gr.IsSigma0 :=
    .or (.and hdiag_sigma0 (.eq _ _)) (.and hdiag_sigma0.not (.eq _ _))
  have hdiag_iff : ∀ m y : M₀,
      diagZero.Holds (Fin.snoc (Fin.snoc Fin.elim0 m) y) ![GF] ↔
        F (ExpArith.mPair m m) = 0 := fun m y ↦ by
    simp only [diagZero, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, ExpArith.holds_mPairMemFormula_iff hI0]
    have hbnd : bnd.eval (Fin.snoc (Fin.snoc Fin.elim0 m) y) =
        (m + m) * (m + m + 1) + m := rfl
    rw [hbnd]
    refine ⟨fun ⟨q, _, hqm, hmem⟩ ↦ ?_, fun hF0 ↦ ⟨ExpArith.mPair m m, mPair_le_bound hI0 m m, ?_⟩⟩
    · have h1 : (tm.lift.eval (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) q)) = m := rfl
      have h2 : ((L2Term.var ⟨2, by omega⟩).eval
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) q)) = q := rfl
      have h3 : (L2Term.zero.eval (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) q)) = 0 := rfl
      have hS0 : (![GF] : Fin 1 → Set M₀) 0 = GF := rfl
      rw [h1, h2] at hqm
      rw [h2, h3, hS0, ← hqm] at hmem
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨rfl, hFx⟩ := ExpArith.mPair_injective hI0 hx
      exact hFx.symm
    · have h1 : (tm.lift.eval
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) (ExpArith.mPair m m))) = m := rfl
      have h2 : ((L2Term.var ⟨2, by omega⟩).eval
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) (ExpArith.mPair m m))) =
          ExpArith.mPair m m := rfl
      have h3 : (L2Term.zero.eval
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 m) y) (ExpArith.mPair m m))) = 0 := rfl
      have hS0 : (![GF] : Fin 1 → Set M₀) 0 = GF := rfl
      rw [h1, h2, h3, hS0]
      exact ⟨rfl, ExpArith.mPair m m, by rw [hF0]⟩
  have hg_coded : IsCodedFun M₀ 𝒮 g := by
    refine hRCA.isCodedFun_of_isSigma0 gr hgr_sigma0 Fin.elim0 ![GF] hS g fun m y ↦ ?_
    simp only [gr, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_not,
      L2Formula.holds_eq, hdiag_iff]
    have hty : ty.eval (Fin.snoc (Fin.snoc Fin.elim0 m) y) = y := rfl
    have h1 : (L2Term.one.eval (Fin.snoc (Fin.snoc Fin.elim0 m) y)) = 1 := rfl
    have h0 : (L2Term.zero.eval (Fin.snoc (Fin.snoc Fin.elim0 m) y)) = 0 := rfl
    rw [hty, h1, h0]
    by_cases hz : F (ExpArith.mPair m m) = 0
    · have hgm : g m = 1 := (hg_zero_one m).1 hz
      rw [hgm]; exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2.symm) (fun h' ↦ absurd hz h'.1),
        fun hy ↦ Or.inl ⟨hz, hy.symm⟩⟩
    · have hgm : g m = 0 := (hg_zero_one m).2 hz
      rw [hgm]; exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 hz) (fun h' ↦ h'.2.symm),
        fun hy ↦ Or.inr ⟨hz, hy.symm⟩⟩
  obtain ⟨n, hn⟩ := henum g hg_coded hg_bin
  have hdiag := hn n
  by_cases hz : F (ExpArith.mPair n n) = 0
  · have h1 := (hg_zero_one n).1 hz
    rw [← hdiag, hz] at h1
    exact zero_ne_one h1
  · have h0 := (hg_zero_one n).2 hz
    rw [← hdiag] at h0
    exact hz h0

/-- In any second-order model of $\mathsf{RCA}_0$, no coded function $F$ enumerates all coded
binary sequences. -/
theorem not_codedBinEnum_of_modelsRCA0 {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0 M₀ 𝒮) (F : M₀ → M₀) (hF : IsCodedFun M₀ 𝒮 F) :
    ¬ ∀ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g → (∀ m : M₀, g m ≤ 1) →
      ∃ n : M₀, ∀ m : M₀, F (ExpArith.mPair n m) = g m :=
  not_codedBinEnum_of_modelsRCA0Star hRCA.1 F hF

/-- Second-order $\mathsf{RCA}_0$ refutes `ModelsCodedBinEnum`. -/
theorem not_modelsCodedBinEnum_of_modelsRCA0 {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0 M₀ 𝒮) : ¬ ModelsCodedBinEnum M₀ 𝒮 :=
  fun ⟨F, hF, henum⟩ ↦ not_codedBinEnum_of_modelsRCA0 hRCA F hF henum

/-- Finite-type Cantor diagonalization: over $\mathsf{E\text{-}PRA}^\omega$ (`HasCombinators`,
`HasArithOps`, `ModelsQFIA`, hence in $\mathsf{RCA}_0^2$), $\neg \mathsf{C}_{\mathrm{enum}}$ holds
via $g(m) = 1 \mathbin{\dot{-}} f_m(m)$. -/
theorem not_modelsCEnum_of_rca02 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) : ¬ M.ModelsCEnum := by
  rintro ⟨Φ, hΦ⟩
  let g : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opSub hC hA)) (.val (M.ofNat 1)))
      (.app (.app (.val Φ) .here) .here)).compile
  have hg_eval : ∀ m : M.natCarrier,
      M.evalNat1 g m = ExpArith.subM 1 (M.evalNat1 (M.app Φ (M.ofNat m)) m) := fun m ↦ by
    rw [M.evalNat1_def]
    simp only [g, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    rw [← M.ofNat_toNat (M.app (M.app Φ (M.ofNat m)) (M.ofNat m)),
      toNat_app_opSub_eq_subM hC hA hQF, ← M.evalNat1_def]
  have hg_bin : M.IsBinSeq g := fun m ↦ by
    rw [hg_eval]
    by_cases h0 : M.evalNat1 (M.app Φ (M.ofNat m)) m = 0
    · rw [h0, (ExpArith.subM_eq_iff (zero_le : (0 : M.natCarrier) ≤ 1)).mpr (zero_add 1)]
    · have h1 : (1 : M.natCarrier) ≤ M.evalNat1 (M.app Φ (M.ofNat m)) m := by
        simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm h0))
      rw [ExpArith.subM_eq_zero_of_le h1]; exact zero_le
  obtain ⟨k, hk⟩ := hΦ g hg_bin
  have hgk : M.evalNat1 (M.app Φ (M.ofNat k)) k = M.evalNat1 g k :=
    congrArg (fun h ↦ M.evalNat1 h k) hk
  have hsub := hg_eval k
  rw [hgk] at hsub
  by_cases h0 : M.evalNat1 g k = 0
  · rw [h0, (ExpArith.subM_eq_iff (zero_le : (0 : M.natCarrier) ≤ 1)).mpr (zero_add 1)] at hsub
    exact zero_ne_one hsub
  · have h1 : (1 : M.natCarrier) ≤ M.evalNat1 g k := by
      simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le (Ne.symm h0))
    rw [ExpArith.subM_eq_zero_of_le h1] at hsub
    exact h0 hsub

/-- Every model of $\mathsf{RCA}_0^\omega$ refutes $\mathsf{C}_{\mathrm{enum}}$. -/
theorem not_modelsCEnum_of_isRCA0Omega {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ¬ M.ModelsCEnum := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact not_modelsCEnum_of_rca02 hC hA hQF

end EnumerationRefutation

section NoRangeAndBijection

/-- In $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$, there is no functional
$\Phi : (0 \to 0) \to 0$ injective on $2^{\mathbb{N}}$ whose binary range admits a positivity
characteristic function $\chi : 0 \to 0$ ($\exists g \in 2^{\mathbb{N}},\, \Phi(g) = n \iff
\chi(n) > 0$). -/
theorem not_exists_binRangePosChar_of_inj {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hAC01 : M.ModelsQFAC01) {Φ : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hinj : ∀ f g, M.IsBinSeq f → M.IsBinSeq g → M.app Φ f = M.app Φ g → f = g)
    (χ : M.carrier (.base ⇒ .base))
    (hχ : ∀ n : M.natCarrier,
      (∃ g, M.IsBinSeq g ∧ M.evalApp2 Φ g = n) ↔ 0 < M.evalNat1 χ n) :
    False := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let tb := toBinOp hC hA
  let P : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opImp01 hC hA)) (.app (.val χ) CombTerm.v1))
          (.app (.app (.val (opEqInd hA))
            (.app (.val Φ) (.app (.val tb) .here))) CombTerm.v1))).compile
  have hP_iff : ∀ (n : M.natCarrier) (h : M.carrier (.base ⇒ .base)),
      M.toNat (M.app (M.app P (M.ofNat n)) h) = 0 ↔
        (M.evalNat1 χ n ≠ 0 → M.evalApp2 Φ (M.app tb h) = n) := fun n h ↦ by
    simp only [P, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1]
    have hχ_rw : M.app χ (M.ofNat n) = M.ofNat (M.evalNat1 χ n) :=
      (M.ofNat_toNat (M.app χ (M.ofNat n))).symm
    have hΦ_rw : M.app Φ (M.app tb h) = M.ofNat (M.evalApp2 Φ (M.app tb h)) :=
      (M.ofNat_toNat (M.app Φ (M.app tb h))).symm
    rw [hχ_rw, hΦ_rw, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _),
      ← M.ofNat_toNat (M.app (M.app (opImp01 hC hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    have hnz_iff : ∀ a : M.natCarrier, a ≤ 1 → (a ≠ 0 ↔ a = 1) := fun a ha ↦
      ⟨eq_one_of_le_one_of_ne_zero ha, fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hnz_iff _ (toNat_app_opImp01_le hC hA _ _), toNat_app_opImp01_eq_one_iff hC hA,
      hnz_iff _ (eval_opEqInd_le hA _ _), eval_opEqInd_eq_one_iff hA]
  obtain ⟨F₀, hF₀⟩ := hAC01 P fun n ↦ by
    by_cases hpos : 0 < M.evalNat1 χ n
    · obtain ⟨g, hg_bin, hg_eq⟩ := (hχ n).mpr hpos
      refine ⟨g, (hP_iff n g).mpr fun _ ↦ ?_⟩
      rwa [app_toBinOp_eq_self hC hA hg_bin]
    · refine ⟨M.app (combK hC .base .base) (M.ofNat 0), (hP_iff n _).mpr fun hnz ↦ ?_⟩
      exact absurd (lt_of_le_of_ne zero_le hnz.symm) hpos
  let F : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base (.base ⇒ .base) (.base ⇒ .base)) tb) F₀
  refine not_modelsCEnum_of_isRCA0Omega hRCA ⟨F, fun g hg_bin ↦ ?_⟩
  let n := M.evalApp2 Φ g
  have hpos : 0 < M.evalNat1 χ n := (hχ n).mp ⟨g, hg_bin, rfl⟩
  have hFn_eq : M.evalApp2 Φ (M.app F (M.ofNat n)) = n := by
    rw [show M.app F (M.ofNat n) = M.app tb (M.app F₀ (M.ofNat n)) from app_combB hC _ _ _]
    exact (hP_iff n (M.app F₀ (M.ofNat n))).mp (hF₀ n) (ne_of_gt hpos)
  have happ_eq : M.app Φ (M.app F (M.ofNat n)) = M.app Φ g := by
    refine M.toNat_inj.mp ?_
    rw [← M.evalApp2_def, ← M.evalApp2_def, hFn_eq]
  have hFn_bin : M.IsBinSeq (M.app F (M.ofNat n)) := by
    rw [show M.app F (M.ofNat n) = M.app tb (M.app F₀ (M.ofNat n)) from app_combB hC _ _ _]
    exact isBinSeq_app_toBinOp hC hA _
  exact ⟨n, hinj _ _ hFn_bin hg_bin happ_eq⟩

/-- In $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$, there is no functional
$\Phi : (0 \to 0) \to 0$ injective on $2^{\mathbb{N}}$ whose binary range admits a $\{0, 1\}$-valued
characteristic function $\chi : 0 \to 0$ ($\exists g \in 2^{\mathbb{N}},\, \Phi(g) = n \iff
\chi(n) = 1$). -/
theorem not_exists_binRangeChar_of_inj {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hAC01 : M.ModelsQFAC01) {Φ : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hinj : ∀ f g, M.IsBinSeq f → M.IsBinSeq g → M.app Φ f = M.app Φ g → f = g)
    (χ : M.carrier (.base ⇒ .base))
    (hχ : ∀ n : M.natCarrier,
      (∃ g, M.IsBinSeq g ∧ M.evalApp2 Φ g = n) ↔ M.evalNat1 χ n = 1) :
    False := by
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let χ' : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opEqInd hA)) (.app (.val χ) .here))
      (.val (M.ofNat 1))).compile
  refine not_exists_binRangePosChar_of_inj hRCA hAC01 hinj χ' fun n ↦ (hχ n).trans ?_
  rw [M.evalNat1_def χ' n]
  simp only [χ', CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
  have hχ_rw : M.app χ (M.ofNat n) = M.ofNat (M.evalNat1 χ n) :=
    (M.ofNat_toNat (M.app χ (M.ofNat n))).symm
  rw [hχ_rw]
  have hle := eval_opEqInd_le hA (M.evalNat1 χ n) 1
  exact (eval_opEqInd_eq_one_iff hA (M.evalNat1 χ n) 1).symm.trans
    ⟨fun h1 ↦ by rw [h1]; exact zero_lt_one,
      fun hpos ↦ eq_one_of_le_one_of_ne_zero hle (ne_of_gt hpos)⟩

/-- $\mathsf{C}_{\mathrm{bij}}$ is refutable in $\mathsf{RCA}_0^\omega +
\mathsf{QF\text{-}AC}^{0,1}$. -/
theorem not_modelsCBij_of_qfac01 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hAC01 : M.ModelsQFAC01) : ¬ M.ModelsCBij := by
  rintro ⟨Φ, hinj, hsurj⟩
  obtain ⟨hC, _, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let χ : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 1)
  refine not_exists_binRangeChar_of_inj hRCA hAC01 hinj χ fun n ↦ ?_
  have hχ1 : M.evalNat1 χ n = 1 := by rw [M.evalNat1_def, app_combK, M.toNat_ofNat]
  refine ⟨fun _ ↦ hχ1, fun _ ↦ ?_⟩
  obtain ⟨f, hf_bin, hf_eq⟩ := hsurj n
  exact ⟨f, hf_bin, by rw [M.evalApp2_def, hf_eq, M.toNat_ofNat]⟩

/-- Unprovability witness for $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$: there
exists a model of $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$ satisfying
$\mathsf{C}_{\mathrm{inj}}$ and $\neg \mathsf{C}_{\mathrm{bij}}$. -/
theorem exists_z2Omega_qfac01_cInj_not_cBij :
    ∃ M : TypeStructure, M.IsZ2Omega ∧ M.ModelsQFAC01 ∧ M.ModelsCInj ∧ ¬ M.ModelsCBij := by
  obtain ⟨M, hZ2, hAC01, hCInj⟩ :=
    PaperLib.TypeStructure.normannSanders_z2Omega_models_qfac01_cInj
  have hRCA : M.IsRCA0Omega := (M.isACA0Omega_iff.mp (M.isZ2Omega_iff.mp hZ2).1).1
  exact ⟨M, hZ2, hAC01, hCInj, not_modelsCBij_of_qfac01 hRCA hAC01⟩

/-- The Schroeder--Bernstein instance $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$ does
not hold across all models of $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$. -/
theorem not_provable_cInj_imp_cBij_z2Omega_qfac01 :
    ¬ (∀ M : TypeStructure, M.IsZ2Omega → M.ModelsQFAC01 → (M.ModelsCInj → M.ModelsCBij)) := by
  intro hall
  obtain ⟨M, hZ2, hAC01, hInj, hnotBij⟩ := exists_z2Omega_qfac01_cInj_not_cBij
  exact hnotBij (hall M hZ2 hAC01 hInj)

end NoRangeAndBijection

section Sigma11ComprehensionAndExists2

/-- $\Sigma^1_1$ comprehension with type-$2$ functional parameters on a `TypeStructure`: for every
matrix $R$ and parameter $\Phi : (0 \to 0) \to 0$, the subset
$\{n \mid \exists g : 0 \to 0,\, \forall k,\, R(\Phi, n, g, k) = 0\}$ belongs to `M.omegaModel`. -/
@[expose] def ModelsSigma11CA2 (M : TypeStructure) : Prop :=
  ∀ R : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base),
    ∀ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
      {n : M.natCarrier | ∃ g : M.carrier (.base ⇒ .base), ∀ k : M.natCarrier,
        M.evalNat1 (M.app (M.app (M.app R Φ) (M.ofNat n)) g) k = 0} ∈ M.omegaModel

/-- Definitional unfolding of `ModelsSigma11CA2`. -/
theorem modelsSigma11CA2_def (M : TypeStructure) :
    ModelsSigma11CA2 M =
      (∀ R : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base),
        ∀ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
          {n : M.natCarrier | ∃ g : M.carrier (.base ⇒ .base), ∀ k : M.natCarrier,
            M.evalNat1 (M.app (M.app (M.app R Φ) (M.ofNat n)) g) k = 0} ∈ M.omegaModel) := rfl

@[simp, grind =]
theorem modelsSigma11CA2_iff {M : TypeStructure} :
    ModelsSigma11CA2 M ↔
      ∀ R : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base),
        ∀ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
          {n : M.natCarrier | ∃ g : M.carrier (.base ⇒ .base), ∀ k : M.natCarrier,
            M.evalNat1 (M.app (M.app (M.app R Φ) (M.ofNat n)) g) k = 0} ∈ M.omegaModel := Iff.rfl

/-- The full standard type structure `TypeStructure.full` satisfies `ModelsSigma11CA2`. -/
theorem modelsSigma11CA2_full : ModelsSigma11CA2 TypeStructure.full := by
  intro R Φ
  rw [full_omegaModel]
  exact Set.mem_univ _

/-- $\mathsf{C}_{\mathrm{inj}}$ is refutable from $\mathsf{RCA}_0^\omega +
\mathsf{QF\text{-}AC}^{0,1}$ together with $\Sigma^1_1$ comprehension with type-$2$ parameters. -/
theorem not_modelsCInj_of_qfac01_sigma11CA2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hAC01 : M.ModelsQFAC01) (hS11 : ModelsSigma11CA2 M) : ¬ M.ModelsCInj := by
  rintro ⟨Φ, hinj⟩
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let R : M.carrier (((.base ⇒ .base) ⇒ .base) ⇒ .base ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opAnd01 hC hA))
          (.app (.app (.val (opLeInd hA)) (.app CombTerm.v1 .here)) (.val (M.ofNat 1))))
          (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 CombTerm.v1)) CombTerm.v2))).compile
  have hR_iff : ∀ (n : M.natCarrier) (g : M.carrier (.base ⇒ .base)),
      (∀ k : M.natCarrier, M.evalNat1 (M.app (M.app (M.app R Φ) (M.ofNat n)) g) k = 0) ↔
        M.IsBinSeq g ∧ M.evalApp2 Φ g = n := fun n g ↦ by
    have hk_iff : ∀ k : M.natCarrier,
        M.evalNat1 (M.app (M.app (M.app R Φ) (M.ofNat n)) g) k = 0 ↔
          M.evalNat1 g k ≤ 1 ∧ M.evalApp2 Φ g = n := fun k ↦ by
      rw [M.evalNat1_def]
      simp only [R, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, CombTerm.eval_v3]
      have hg_rw : M.app g (M.ofNat k) = M.ofNat (M.evalNat1 g k) :=
        (M.ofNat_toNat (M.app g (M.ofNat k))).symm
      have hΦ_rw : M.app Φ g = M.ofNat (M.evalApp2 Φ g) :=
        (M.ofNat_toNat (M.app Φ g)).symm
      rw [hg_rw, hΦ_rw,
        ← M.ofNat_toNat (M.app (M.app (opLeInd hA) _) _),
        ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _),
        ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) _) _),
        ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
      have hnz_iff : ∀ a : M.natCarrier, a ≤ 1 → (a ≠ 0 ↔ a = 1) := fun a ha ↦
        ⟨eq_one_of_le_one_of_ne_zero ha, fun h1 ↦ h1 ▸ one_ne_zero⟩
      rw [hnz_iff _ (toNat_app_opAnd01_le hC hA _ _), toNat_app_opAnd01_eq_one_iff hC hA,
        hnz_iff _ (eval_opLeInd_le hA _ _), eval_opLeInd_eq_one_iff hA,
        hnz_iff _ (eval_opEqInd_le hA _ _), eval_opEqInd_eq_one_iff hA]
    simp only [hk_iff, M.isBinSeq_iff]
    exact ⟨fun hall ↦ ⟨fun k ↦ (hall k).1, (hall 0).2⟩, fun ⟨hbin, heq⟩ k ↦ ⟨hbin k, heq⟩⟩
  obtain ⟨χ, hχ⟩ := M.mem_omegaModel_iff.mp (hS11 R Φ)
  refine not_exists_binRangeChar_of_inj hRCA hAC01 hinj χ fun n ↦ ?_
  rw [← hχ n, Set.mem_ofPred_eq]
  exact exists_congr fun g ↦ (hR_iff n g).symm

/-- Over $\mathsf{RCA}_0^\omega$, the countable-injection principle $\mathsf{C}_{\mathrm{inj}}$
implies Kleene's $(\exists^2)$ because any injection $\Phi : 2^{\mathbb{N}} \to \mathbb{N}$ induces
a sequentially discontinuous functional on Baire space. -/
theorem modelsExists2_of_modelsCInj {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hInj : M.ModelsCInj) : M.ModelsExists2 := by
  obtain ⟨Φ, hinj⟩ := hInj
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let tb := toBinOp hC hA
  let C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val Φ) (.app (.val tb) CombTerm.v1)).compile
  have hC_eval : ∀ (f : M.carrier (.base ⇒ .base)) (j : M.natCarrier),
      M.evalNat1 (M.app C f) j = M.evalApp2 Φ (M.app tb f) := fun f j ↦ by
    rw [M.evalNat1_def, M.evalApp2_def]
    simp only [C, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_v1]
  let g : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 0)
  have hg_eval : ∀ i : M.natCarrier, M.evalNat1 g i = 0 := fun i ↦ by
    rw [M.evalNat1_def, app_combK, M.toNat_ofNat]
  have hg_bin : M.IsBinSeq g := fun i ↦ by rw [hg_eval]; exact zero_le
  let G : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (opEqInd hA)) .here)
        (.app (.app (.val (opAdd hA)) CombTerm.v1) (.val (M.ofNat 1)))).compile
  have hG_bin : ∀ n : M.natCarrier, M.IsBinSeq (M.app G (M.ofNat n)) := fun n i ↦ by
    rw [M.evalNat1_def]
    simp only [G, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1, app_opAdd]
    exact eval_opEqInd_le hA i (n + 1)
  have hG_ne_g : ∀ n : M.natCarrier, M.app G (M.ofNat n) ≠ g := fun n heq ↦ by
    have hval := congrArg (fun h ↦ M.evalNat1 h (n + 1)) heq
    rw [hg_eval] at hval
    rw [M.evalNat1_def] at hval
    simp only [G, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1, app_opAdd] at hval
    rw [(eval_opEqInd_eq_one_iff hA (n + 1) (n + 1)).mpr rfl] at hval
    exact one_ne_zero hval
  have hTendsto : M.TendstoBaire G g := fun k ↦ ⟨k, fun n hn i hik ↦ by
    have hne : i ≠ n + 1 := ne_of_lt (lt_trans (lt_of_lt_of_le hik hn) (ExpArith.lt_add_one n))
    rw [hg_eval, M.evalNat1_def]
    simp only [G, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1, app_opAdd]
    exact eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA i (n + 1))
      (mt (eval_opEqInd_eq_one_iff hA i (n + 1)).mp hne)⟩
  refine hRCA.modelsExists2_iff_exists_not_isSeqCont.mpr ⟨C, fun hSeq ↦ ?_⟩
  obtain ⟨N, hN⟩ := hSeq g G hTendsto 1
  have heq0 := hN N le_rfl 0 zero_lt_one
  rw [hC_eval, hC_eval, app_toBinOp_eq_self hC hA (hG_bin N),
    app_toBinOp_eq_self hC hA hg_bin, M.evalApp2_def, M.evalApp2_def, M.toNat_inj] at heq0
  exact hG_ne_g N (hinj _ _ (hG_bin N) hg_bin heq0)

end Sigma11ComprehensionAndExists2

end Papers.arxiv_2303_05355
