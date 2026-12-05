module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.HigherOrderConservativity
public import Papers.arxiv_2303_05355.SimpsonContinuousCode

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The Second-Order Theory of $\mathsf{RCA}_0^\omega + (\mathsf{M})$

This module formalizes Proposition 7.5 (`\label{7F1}`, `main.tex` lines 1615–1629) of Jeffry L.
Hirst and Carl Mummert, *Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v1`), over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$:

1. **Reversal $(\mathsf{M}) \to \mathsf{WKL}_0$ (`modelsWKL0_of_modelsModulusM`)**: every
   `TypeStructure` modeling $\mathsf{RCA}_0^\omega + (\mathsf{M})$ has second-order part
   `(M.natCarrier, M.omegaModel)` modeling Weak König's Lemma $\mathsf{WKL}_0$, proved by applying
   Lemma 7.4 (`exists_contFun_of_isSimpsonContCode`) and $(\mathsf{M})$ to the locally constant
   tree-exit-bit Simpson code $\Phi_T$ on $2^{\mathbb{N}} \to \mathbb{R}$.
2. **Proposition 7.5 (`\label{7F1}`, `secondOrder_holds_rca0Omega_modulusM_iff_wkl0`)**: combining
   `modelsWKL0_of_modelsModulusM` with $(\mathsf{MUC}) \to (\mathsf{M})$
   (`modelsModulusM_of_modelsMUC`) and Kohlenbach's $\mathcal{L}_2$-conservativity of
   $\mathsf{RCA}_0^\omega + (\mathsf{MUC})$ over $\mathsf{WKL}_0$
   (`TypeStructure.kohlenbach_muc_conservative_over_wkl0`) shows that the closed second-order
   sentences holding across all models of $\mathsf{RCA}_0^\omega + (\mathsf{M})$ are exactly those
   holding across all models of $\mathsf{WKL}_0$.

## Main declarations

- `modelsWKL0_of_modelsModulusM`: $(\mathsf{M}) \to \mathsf{WKL}_0$ over $\mathsf{RCA}_0^\omega$.
- `secondOrder_holds_rca0Omega_modulusM_iff_wkl0`: Proposition 7.5, proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 7, lines 1615–1629):
  - `Proposition \ref{7F1}`: `modelsWKL0_of_modelsModulusM`,
    `secondOrder_holds_rca0Omega_modulusM_iff_wkl0`.

## Formalization Notes

None in Proposition 7.5.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 eval_lam eval_app eval_val eval_here
  eval_v1 v1)
open ExpArith (exp2 exp2_pos exp2_mono exp2_add exp2_succ_eq_two_mul mPair mUnpair1 mUnpair2
  mUnpair1_mPair mUnpair2_mPair mPair_mUnpair subM add_one_le_iff)

section ModulusMToWKL0

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem qLt_qZero_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q : M₀) : qLt qZero q ↔ 0 < qNum q := by
  rw [qLt_iff, qZero_def, qNum_qMake hI0, qDen_qMake hI0, zero_mul, zero_add, mul_one]

private theorem qLt_qZero_qPow2Neg {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (k : M₀) : qLt qZero (qPow2Neg k) := by
  rw [qLt_qZero_iff hI0, qNum_qPow2Neg hI0]; exact zero_lt_one

private theorem qLe_refl {M₀ : Type*} [ExpArith M₀] (q : M₀) : qLe q q :=
  qLe_iff.mpr le_rfl

private theorem qLe_of_qLt {M₀ : Type*} [ExpArith M₀] {q₁ q₂ : M₀} (h : qLt q₁ q₂) : qLe q₁ q₂ :=
  qLe_iff.mpr (le_of_lt (qLt_iff.mp h))

private theorem qLe_qAdd_left {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q₁ q₂ : M₀) : qLe q₁ (qAdd q₁ q₂) := by
  rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0]
  calc qNum q₁ * (qDen q₁ * qDen q₂) = (qNum q₁ * qDen q₂) * qDen q₁ := by ring
    _ ≤ (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) * qDen q₁ :=
      mul_le_mul_of_nonneg_right le_self_add zero_le

private theorem qLe_qAdd_right {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q₁ q₂ : M₀) : qLe q₂ (qAdd q₁ q₂) := by
  rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0]
  calc qNum q₂ * (qDen q₁ * qDen q₂) = (qNum q₂ * qDen q₁) * qDen q₂ := by ring
    _ ≤ (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) * qDen q₂ :=
      mul_le_mul_of_nonneg_right le_add_self zero_le

private theorem distLt_of_distLt_of_qLe {M : TypeStructure} (X : CodedCSMS M)
    {x y : M.carrier (.base ⇒ .base)} {r₁ r₂ : M.natCarrier}
    (h : X.DistLt x y r₁) (hle : qLe r₁ r₂) : X.DistLt x y r₂ := by
  obtain ⟨k, hk⟩ := (X.distLt_iff).mp h
  rw [qLe_iff] at hle
  refine (X.distLt_iff).mpr ⟨k, lt_of_mul_lt_pos_right (c := qDen r₁) ?_⟩
  calc (X.dNum x y k + 8) * qDen r₂ * qDen r₁
      = ((X.dNum x y k + 8) * qDen r₁) * qDen r₂ := by ring
    _ < (qNum r₁ * exp2 (k + 3)) * qDen r₂ := mul_lt_mul_of_pos_right hk (qDen_pos r₂)
    _ = (qNum r₁ * qDen r₂) * exp2 (k + 3) := by ring
    _ ≤ (qNum r₂ * qDen r₁) * exp2 (k + 3) := mul_le_mul_of_nonneg_right hle zero_le
    _ = (qNum r₂ * exp2 (k + 3)) * qDen r₁ := by ring

private theorem mul_divM_le' {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (A : M₀) {D : M₀} (hD : 0 < D) : D * ExpArith.divM A D ≤ A :=
  le_trans le_self_add (le_of_eq (ExpArith.mul_divM_add_modM hI0 hD))

private theorem isCodedFun_evalNat1 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (b : M.carrier (.base ⇒ .base)) :
    IsCodedFun M.natCarrier M.omegaModel (M.evalNat1 b) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  rw [isCodedFun_iff]
  let χ : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let x := .app (.val (opMUnpair1 hC hA)) .here
      .app (.app (.val (opEqInd hA)) .here)
        (.app (.app (.val (opMPair hC hA)) x) (.app (.val b) x))).compile
  refine M.mem_omegaModel_iff.mpr ⟨χ, fun p ↦ ?_⟩
  conv_rhs => rw [M.evalNat1_def]
  simp only [χ, compile_lam, eval_app, eval_val, eval_here,
    app_opMUnpair1 hC hA hQF hI0, app_base_b b, app_opMPair hC hA hQF,
    eval_opEqInd_eq_one_iff, M.toNat_ofNat]
  constructor
  · rintro ⟨x, rfl⟩; rw [mUnpair1_mPair hI0]
  · intro hp; exact ⟨mUnpair1 p, hp⟩

private theorem cantorCSMS_distLtPow2_ofBase_iff {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (a₁ a₂ k : M.natCarrier) :
    (cantorCSMS hRCA).DistLtPow2 ((cantorCSMS hRCA).ofBase hRCA.1 hRCA.2.1 a₁)
      ((cantorCSMS hRCA).ofBase hRCA.1 hRCA.2.1 a₂) k ↔
      ∀ i < k, ExpArith.bitM a₁ i = ExpArith.bitM a₂ i := by
  let hC := hRCA.1; let hA := hRCA.2.1; let hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let X := cantorCSMS hRCA
  let s₁ := M.app (fromCantorPoint hC hA) (X.ofBase hC hA a₁)
  let s₂ := M.app (fromCantorPoint hC hA) (X.ofBase hC hA a₂)
  have hs₁_bin : M.IsBinSeq s₁ := isBinSeq_fromCantorPoint hC hA hQF hI0 _
  have hs₂_bin : M.IsBinSeq s₂ := isBinSeq_fromCantorPoint hC hA hQF hI0 _
  have hs₁_ev (i : M.natCarrier) : M.evalNat1 s₁ i = ExpArith.bitM a₁ i := by
    dsimp only [s₁]
    rw [evalNat1_app_fromCantorPoint hC hA hQF hI0,
      X.evalNat1_ofBase_of_inBase hC hA (cantorCSMS_inBase hRCA a₁)]
  have hs₂_ev (i : M.natCarrier) : M.evalNat1 s₂ i = ExpArith.bitM a₂ i := by
    dsimp only [s₂]
    rw [evalNat1_app_fromCantorPoint hC hA hQF hI0,
      X.evalNat1_ofBase_of_inBase hC hA (cantorCSMS_inBase hRCA a₂)]
  have hp₁ := toCantorPoint_fromCantorPoint_pointEq hRCA (X.isPoint_ofBase hC hA a₁)
  have hp₂ := toCantorPoint_fromCantorPoint_pointEq hRCA (X.isPoint_ofBase hC hA a₂)
  have hcongr : X.DistLtPow2 (M.app (toCantorPoint hC hA) s₁) (M.app (toCantorPoint hC hA) s₂) k ↔
      X.DistLtPow2 (X.ofBase hC hA a₁) (X.ofBase hC hA a₂) k :=
    ⟨fun h ↦ X.distLtPow2_congr_right (X.isPoint_ofBase hC hA a₁) (isPoint_toCantorPoint hRCA s₂)
        (X.isPoint_ofBase hC hA a₂) hp₂
        (X.distLtPow2_congr_left (isPoint_toCantorPoint hRCA s₁) (X.isPoint_ofBase hC hA a₁)
          (isPoint_toCantorPoint hRCA s₂) hp₁ h),
      fun h ↦ X.distLtPow2_congr_right (isPoint_toCantorPoint hRCA s₁) (X.isPoint_ofBase hC hA a₂)
        (isPoint_toCantorPoint hRCA s₂)
        (X.pointEq_symm (isPoint_toCantorPoint hRCA s₂) (X.isPoint_ofBase hC hA a₂) hp₂)
        (X.distLtPow2_congr_left (X.isPoint_ofBase hC hA a₁) (isPoint_toCantorPoint hRCA s₁)
          (X.isPoint_ofBase hC hA a₂)
          (X.pointEq_symm (isPoint_toCantorPoint hRCA s₁) (X.isPoint_ofBase hC hA a₁) hp₁) h)⟩
  rw [← hcongr, cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hs₁_bin hs₂_bin k]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by rw [hs₁_ev, hs₂_ev]

private theorem cantorCSMS_distLtPow2_toCantorPoint_ofBase_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) {b : M.carrier (.base ⇒ .base)} (hb : M.IsBinSeq b)
    (a k : M.natCarrier) :
    (cantorCSMS hRCA).DistLtPow2 (M.app (toCantorPoint hRCA.1 hRCA.2.1) b)
      ((cantorCSMS hRCA).ofBase hRCA.1 hRCA.2.1 a) k ↔
      ∀ i < k, M.evalNat1 b i = ExpArith.bitM a i := by
  let hC := hRCA.1; let hA := hRCA.2.1; let hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let X := cantorCSMS hRCA
  let sa := M.app (fromCantorPoint hC hA) (X.ofBase hC hA a)
  have hsa_bin : M.IsBinSeq sa := isBinSeq_fromCantorPoint hC hA hQF hI0 _
  have hsa_ev (i : M.natCarrier) : M.evalNat1 sa i = ExpArith.bitM a i := by
    dsimp only [sa]
    rw [evalNat1_app_fromCantorPoint hC hA hQF hI0,
      X.evalNat1_ofBase_of_inBase hC hA (cantorCSMS_inBase hRCA a)]
  have hpa := toCantorPoint_fromCantorPoint_pointEq hRCA (X.isPoint_ofBase hC hA a)
  have hcongr : X.DistLtPow2 (M.app (toCantorPoint hC hA) b) (M.app (toCantorPoint hC hA) sa) k ↔
      X.DistLtPow2 (M.app (toCantorPoint hC hA) b) (X.ofBase hC hA a) k :=
    ⟨fun h ↦ X.distLtPow2_congr_right (isPoint_toCantorPoint hRCA b)
        (isPoint_toCantorPoint hRCA sa) (X.isPoint_ofBase hC hA a) hpa h,
      fun h ↦ X.distLtPow2_congr_right (isPoint_toCantorPoint hRCA b)
        (X.isPoint_ofBase hC hA a) (isPoint_toCantorPoint hRCA sa)
        (X.pointEq_symm (isPoint_toCantorPoint hRCA sa) (X.isPoint_ofBase hC hA a) hpa) h⟩
  rw [← hcongr, cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hb hsa_bin k]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by rw [hsa_ev]

private noncomputable def absBitRealDiff {M₀ : Type*} [ExpArith M₀] (bit b : M₀) : M₀ :=
  subM (bit * sDen b + sNumNeg b) (sNumPos b) + subM (sNumPos b) (bit * sDen b + sNumNeg b)

private theorem absBitRealDiff_def {M₀ : Type*} [ExpArith M₀] (bit b : M₀) :
    absBitRealDiff bit b =
      subM (bit * sDen b + sNumNeg b) (sNumPos b) +
        subM (sNumPos b) (bit * sDen b + sNumNeg b) := rfl

private theorem realCSMS_distLt_sBit_of_lt {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {bit b s : M.natCarrier} (hbit : bit ≤ 1)
    (hlt : absBitRealDiff bit b * qDen s < qNum s * sDen b) :
    (realCSMS hRCA).DistLt
      ((realCSMS hRCA).ofBase hRCA.1 hRCA.2.1 (if bit = 0 then sZero else sOne))
      ((realCSMS hRCA).ofBase hRCA.1 hRCA.2.1 b) s := by
  let hC := hRCA.1; let hA := hRCA.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let Y := realCSMS hRCA
  set sb := if bit = 0 then (sZero : M.natCarrier) else sOne
  have hsb_pos : sNumPos sb = bit := by
    dsimp only [sb]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ bit) with h0 | hpos
    · rw [← h0, ite_eq_left rfl, sZero_def, sNumPos_sMake hI0]
    · have hb1 := eq_one_of_le_one_of_ne_zero hbit (ne_of_gt hpos)
      rw [hb1, ite_eq_right one_ne_zero, sOne_def, sNumPos_sMake hI0]
  have hsb_neg : sNumNeg sb = 0 := by
    dsimp only [sb]
    by_cases h0 : bit = 0
    · rw [ite_eq_left h0, sZero_def, sNumNeg_sMake hI0]
    · rw [ite_eq_right h0, sOne_def, sNumNeg_sMake hI0]
  have hsb_den : sDen sb = 1 := by
    dsimp only [sb]
    by_cases h0 : bit = 0
    · rw [ite_eq_left h0, sZero_def, sDen_sMake hI0, zero_add]
    · rw [ite_eq_right h0, sOne_def, sDen_sMake hI0, zero_add]
  set k := 8 * qDen s * sDen b
  have hk_lt : 8 * qDen s * sDen b < exp2 (k + 3) :=
    lt_of_le_of_lt (le_self_add : k ≤ k + 3) (ExpArith.lt_exp2 _)
  have hd_eq : Y.dNum (Y.ofBase hC hA sb) (Y.ofBase hC hA b) k =
      ExpArith.divM (exp2 (k + 3) * absBitRealDiff bit b) (sDen b) := by
    rw [Y.dNum_def, Y.evalNat1_ofBase_of_inBase hC hA (realCSMS_inBase hRCA sb),
      Y.evalNat1_ofBase_of_inBase hC hA (realCSMS_inBase hRCA b), realCSMS_u_eq hRCA,
      hsb_pos, hsb_neg, hsb_den]
    simp only [absBitRealDiff_def, one_mul, mul_one, zero_mul, add_zero]
  have hmul_le : sDen b * Y.dNum (Y.ofBase hC hA sb) (Y.ofBase hC hA b) k ≤
      exp2 (k + 3) * absBitRealDiff bit b := by
    rw [hd_eq]; exact mul_divM_le' hI0 _ (sDen_pos b)
  have hgap := add_one_le_iff.mpr hlt
  refine (Y.distLt_iff).mpr ⟨k, lt_of_mul_lt_pos_right (c := sDen b) ?_⟩
  calc (Y.dNum (Y.ofBase hC hA sb) (Y.ofBase hC hA b) k + 8) * qDen s * sDen b
      = (sDen b * Y.dNum (Y.ofBase hC hA sb) (Y.ofBase hC hA b) k) * qDen s +
          8 * qDen s * sDen b := by ring
    _ ≤ (exp2 (k + 3) * absBitRealDiff bit b) * qDen s + 8 * qDen s * sDen b :=
      add_le_add_left (mul_le_mul_of_nonneg_right hmul_le zero_le) _
    _ < (exp2 (k + 3) * absBitRealDiff bit b) * qDen s + exp2 (k + 3) :=
      add_lt_add_right hk_lt _
    _ = (absBitRealDiff bit b * qDen s + 1) * exp2 (k + 3) := by ring
    _ ≤ (qNum s * sDen b) * exp2 (k + 3) := mul_le_mul_of_nonneg_right hgap zero_le
    _ = qNum s * exp2 (k + 3) * sDen b := by ring

private def ExitAt {M : TypeStructure} (T : Set M.natCarrier) (a k : M.natCarrier) : Prop :=
  1 ≤ k ∧ mPair k (ExpArith.seqPrefix 1 a k) ∉ T ∧
    mPair (subM k 1) (ExpArith.seqPrefix 1 a (subM k 1)) ∈ T

private theorem exitAt_unique {M : TypeStructure} (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel)
    {T : Set M.natCarrier} (hT : IsInfPrefixClosedTreeM M.natCarrier M.omegaModel 2 1 T)
    {a k₁ k₂ : M.natCarrier} (h₁ : ExitAt T a k₁) (h₂ : ExitAt T a k₂) : k₁ = k₂ := by
  obtain ⟨_, _, hT_pref, _⟩ := isInfPrefixClosedTreeM_iff.mp hT
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk₁_le : k₁ ≤ subM k₂ 1 := not_lt.mp fun hgt' ↦
      not_le_of_gt hlt (by
        have hge := add_one_le_iff.mpr hgt'
        rwa [ExpArith.subM_add_cancel h₂.1] at hge)
    have hpr := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 (n := k₁)
      (p := mPair (subM k₂ 1) (ExpArith.seqPrefix 1 a (subM k₂ 1)))
      (by rw [mUnpair1_mPair hI0]; exact hk₁_le)
    have hin := hT_pref _ _ hpr.1 h₂.2.2 hpr.2
    rw [mUnpair2_mPair hI0, ExpArith.seqPrefix_seqPrefix hI0 hk₁_le] at hin
    exact h₁.2.1 hin
  · have hk₂_le : k₂ ≤ subM k₁ 1 := not_lt.mp fun hgt' ↦
      not_le_of_gt hgt (by
        have hge := add_one_le_iff.mpr hgt'
        rwa [ExpArith.subM_add_cancel h₁.1] at hge)
    have hpr := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 (n := k₂)
      (p := mPair (subM k₁ 1) (ExpArith.seqPrefix 1 a (subM k₁ 1)))
      (by rw [mUnpair1_mPair hI0]; exact hk₂_le)
    have hin := hT_pref _ _ hpr.1 h₁.2.2 hpr.2
    rw [mUnpair2_mPair hI0, ExpArith.seqPrefix_seqPrefix hI0 hk₂_le] at hin
    exact h₂.2.1 hin

private def treeSimpsonSet {M : TypeStructure} (T : Set M.natCarrier) : Set M.natCarrier :=
  {q : M.natCarrier | qLt qZero (quintR q) ∧ qLt qZero (quintS q) ∧
    ∃ k ≤ quintN q, ExitAt T (quintA q) k ∧ qLe (quintR q) (qPow2Neg k) ∧
      absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) * qDen (quintS q) <
        qNum (quintS q) * sDen (quintB q)}

private theorem exists_treeBadOp {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {T : Set M.natCarrier} (hT_mem : T ∈ M.omegaModel) :
    ∃ kBadOp : M.carrier (.base ⇒ .base ⇒ .base), ∀ q k : M.natCarrier,
      M.evalNat1 (M.app kBadOp (M.ofNat q)) k = 0 ↔
        ¬ (ExitAt T (quintA q) k ∧ qLe (quintR q) (qPow2Neg k) ∧
          absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) * qDen (quintS q) <
            qNum (quintS q) * sDen (quintB q)) := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨χT, hχT⟩ := M.mem_omegaModel_iff.mp hT_mem
  obtain ⟨opQA, hQA⟩ : ∃ opQA : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQA (M.ofNat q) = M.ofNat (quintA q) :=
    ⟨(lam hC <| .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)).compile,
      fun q ↦ by simp only [quintA_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]⟩
  obtain ⟨opQR, hQR⟩ : ∃ opQR : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQR (M.ofNat q) = M.ofNat (quintR q) :=
    ⟨(lam hC <| .app (.val (opMUnpair1 hC hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here))).compile,
      fun q ↦ by simp only [quintR_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]⟩
  obtain ⟨opQB, hQB⟩ : ∃ opQB : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQB (M.ofNat q) = M.ofNat (quintB q) :=
    ⟨(lam hC <| .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))).compile,
      fun q ↦ by simp only [quintB_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]⟩
  obtain ⟨opQS, hQS⟩ : ∃ opQS : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQS (M.ofNat q) = M.ofNat (quintS q) :=
    ⟨(lam hC <| .app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))).compile,
      fun q ↦ by simp only [quintS_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0]⟩
  obtain ⟨ltInd, hltInd⟩ : ∃ ltInd : M.carrier (.base ⇒ .base ⇒ .base),
      ∀ (a b : M.natCarrier) [Decidable (a < b)],
        M.app (M.app ltInd (M.ofNat a)) (M.ofNat b) = M.ofNat (if a < b then 1 else 0) :=
    ⟨(lam hC <| lam hC <| .app (.app (.val (opLeInd hA))
        (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))) .here).compile,
      fun a b _ ↦ by
        simp only [compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_opAdd]
        exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _)
          ((eval_opLeInd_eq_one_iff hA _ _).trans add_one_le_iff)⟩
  obtain ⟨absSubOp, habsSub⟩ : ∃ absSubOp : M.carrier (.base ⇒ .base ⇒ .base),
      ∀ a b : M.natCarrier,
        M.app (M.app absSubOp (M.ofNat a)) (M.ofNat b) = M.ofNat (subM a b + subM b a) :=
    ⟨(lam hC <| lam hC <| .app (.app (.val (opAdd hA))
        (.app (.app (.val (opSub hC hA)) v1) .here))
        (.app (.app (.val (opSub hC hA)) .here) v1)).compile,
      fun a b ↦ by simp only [compile_lam2, eval_app, eval_val, eval_here, eval_v1,
        app_opSub hC hA hQF, app_opAdd]⟩
  let kBadOp : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      let q := v1; let k := .here
      let a := .app (.val opQA) q; let r := .app (.val opQR) q
      let b := .app (.val opQB) q; let s := .app (.val opQS) q
      let km1 := .app (.app (.val (opSub hC hA)) k) (.val (M.ofNat 1))
      let nodeK := .app (.app (.val (opMPair hC hA)) k)
        (.app (.app (.app (.val (opSeqPrefix hC hA)) (.val (M.ofNat 1))) a) k)
      let nodeKm1 := .app (.app (.val (opMPair hC hA)) km1)
        (.app (.app (.app (.val (opSeqPrefix hC hA)) (.val (M.ofNat 1))) a) km1)
      let c1 := .app (.app (.val (opLeInd hA)) (.val (M.ofNat 1))) k
      let c2 := .app (.val (opNot01 hC hA))
        (.app (.app (.val (opEqInd hA)) (.app (.val χT) nodeK)) (.val (M.ofNat 1)))
      let c3 := .app (.app (.val (opEqInd hA)) (.app (.val χT) nodeKm1)) (.val (M.ofNat 1))
      let c4 := .app (.app (.val (opQLe hC hA)) r) (.app (.val (opQPow2Neg hC hA)) k)
      let bit := .app (.app (.app (.val (opSeqAt hC hA)) (.val (M.ofNat 1))) a) km1
      let sbPos := .app (.val (opMUnpair1 hC hA)) b
      let sbNeg := .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA)) b)
      let sbDen := .app (.app (.val (opAdd hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) b))) (.val (M.ofNat 1))
      let diff := .app (.app (.val absSubOp)
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) bit) sbDen)) sbNeg)) sbPos
      let c5 := .app (.app (.val ltInd)
        (.app (.app (.val (opMul hA)) diff) (.app (.val (opQDen hC hA)) s)))
        (.app (.app (.val (opMul hA)) (.app (.val (opQNum hC hA)) s)) sbDen)
      .app (.app (.val (opAnd01 hC hA)) c1)
        (.app (.app (.val (opAnd01 hC hA)) c2)
          (.app (.app (.val (opAnd01 hC hA)) c3)
            (.app (.app (.val (opAnd01 hC hA)) c4) c5)))).compile
  refine ⟨kBadOp, fun q k ↦ ?_⟩
  conv_lhs => rw [M.evalNat1_def]
  simp only [kBadOp, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    hQA, hQR, hQB, hQS, app_opSub hC hA hQF,
    app_opSeqPrefix hC hA hQF hI0, app_opMPair hC hA hQF,
    app_opLeInd_b, app_base_b χT,
    show M.app (opQPow2Neg hC hA) (M.ofNat k) = M.ofNat (qPow2Neg k) from
      ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def, evalNat1_opQPow2Neg hC hA hQF]),
    app_opSeqAt hC hA hQF hI0, ← ExpArith.bitM_eq_seqAt_one,
    app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, app_opAdd,
    app_opMul, habsSub,
    app_opQDen hC hA hQF hI0, app_opQNum hC hA hQF hI0, hltInd, M.toNat_ofNat]
  rw [← sNumNeg_def, ← sNumPos_def, ← sDen_def, ← absBitRealDiff_def]
  set u1 := if 1 ≤ k then (1 : M.natCarrier) else 0
  set nk := mPair k (ExpArith.seqPrefix 1 (quintA q) k)
  set nkm1 := mPair (subM k 1) (ExpArith.seqPrefix 1 (quintA q) (subM k 1))
  set eqK := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χT nk))) (M.ofNat 1))
  set u2 := M.evalNat1 (opNot01 hC hA) eqK
  set u3 := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χT nkm1))) (M.ofNat 1))
  set u4 := M.toNat (M.app (M.app (opQLe hC hA) (M.ofNat (quintR q))) (M.ofNat (qPow2Neg k)))
  set u5 := if absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) *
    qDen (quintS q) < qNum (quintS q) * sDen (quintB q) then (1 : M.natCarrier) else 0
  set a45 := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u4)) (M.ofNat u5))
  set a345 := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u3)) (M.ofNat a45))
  set a2345 := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u2)) (M.ofNat a345))
  rw [show M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χT nk))) (M.ofNat 1) =
      M.ofNat eqK from (M.ofNat_toNat _).symm,
    show M.app (opNot01 hC hA) (M.ofNat eqK) = M.ofNat u2 from (M.ofNat_toNat _).symm,
    show M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χT nkm1))) (M.ofNat 1) =
      M.ofNat u3 from (M.ofNat_toNat _).symm,
    show M.app (M.app (opQLe hC hA) (M.ofNat (quintR q))) (M.ofNat (qPow2Neg k)) =
      M.ofNat u4 from (M.ofNat_toNat _).symm,
    show M.app (M.app (opAnd01 hC hA) (M.ofNat u4)) (M.ofNat u5) = M.ofNat a45 from
      (M.ofNat_toNat _).symm,
    show M.app (M.app (opAnd01 hC hA) (M.ofNat u3)) (M.ofNat a45) = M.ofNat a345 from
      (M.ofNat_toNat _).symm,
    show M.app (M.app (opAnd01 hC hA) (M.ofNat u2)) (M.ofNat a345) = M.ofNat a2345 from
      (M.ofNat_toNat _).symm,
    ← not_iff_not, not_not, ← ne_eq,
    show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat a2345)) ≠ 0) ↔
      M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat a2345)) = 1 from
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
    toNat_app_opAnd01_eq_one_iff]
  have hu1 : u1 ≠ 0 ↔ 1 ≤ k := by dsimp only [u1]; by_cases h1 : 1 ≤ k <;> simp [h1]
  have hu2 : u2 ≠ 0 ↔ nk ∉ T := by
    have hne : u2 ≠ 0 ↔ u2 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (evalNat1_opNot01_le hC hA _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hne, evalNat1_opNot01_eq_one_iff, hχT nk]
    exact ⟨fun h0 heq ↦ one_ne_zero (((eval_opEqInd_eq_one_iff hA _ _).mpr heq).symm.trans h0),
      fun hne1 ↦ eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA _ _)
        (mt (eval_opEqInd_eq_one_iff hA _ _).mp hne1)⟩
  have hu3 : u3 ≠ 0 ↔ nkm1 ∈ T := by
    have hne : u3 ≠ 0 ↔ u3 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hne.trans ((eval_opEqInd_eq_one_iff hA _ _).trans (hχT nkm1).symm)
  have hu4 : u4 ≠ 0 ↔ qLe (quintR q) (qPow2Neg k) := by
    have hne : u4 ≠ 0 ↔ u4 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opQLe_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hne.trans (toNat_app_opQLe_eq_one_iff hC hA hQF hI0 _ _)
  have hu5 : u5 ≠ 0 ↔ absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) *
      qDen (quintS q) < qNum (quintS q) * sDen (quintB q) := by
    dsimp only [u5]
    by_cases h5 : absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) *
      qDen (quintS q) < qNum (quintS q) * sDen (quintB q) <;> simp [h5]
  have ha45 : a45 ≠ 0 ↔ u4 ≠ 0 ∧ u5 ≠ 0 := by
    have hne : a45 ≠ 0 ↔ a45 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hne.trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
  have ha345 : a345 ≠ 0 ↔ u3 ≠ 0 ∧ a45 ≠ 0 := by
    have hne : a345 ≠ 0 ↔ a345 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hne.trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
  have ha2345 : a2345 ≠ 0 ↔ u2 ≠ 0 ∧ a345 ≠ 0 := by
    have hne : a2345 ≠ 0 ↔ a2345 = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hne.trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
  rw [ha2345, ha345, ha45, hu1, hu2, hu3, hu4, hu5]
  dsimp only [ExitAt, nk, nkm1]
  simp only [and_assoc]

private theorem treeSimpsonSet_mem_omegaModel {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {T : Set M.natCarrier} (hT_mem : T ∈ M.omegaModel) :
    treeSimpsonSet T ∈ M.omegaModel := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨kBadOp, hkBad_iff⟩ := exists_treeBadOp hRCA hT_mem
  obtain ⟨opQR, hQR⟩ : ∃ opQR : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQR (M.ofNat q) = M.ofNat (quintR q) :=
    ⟨(lam hC <| .app (.val (opMUnpair1 hC hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here))).compile,
      fun q ↦ by simp only [quintR_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]⟩
  obtain ⟨opQS, hQS⟩ : ∃ opQS : M.carrier (.base ⇒ .base),
      ∀ q, M.app opQS (M.ofNat q) = M.ofNat (quintS q) :=
    ⟨(lam hC <| .app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA))
        (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))).compile,
      fun q ↦ by simp only [quintS_def, compile_lam, eval_app, eval_val, eval_here,
        app_opMUnpair2 hC hA hQF hI0]⟩
  let χΦ : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let rPos := .app (.app (.val (opQLt hC hA)) (.val (M.ofNat qZero))) (.app (.val opQR) .here)
      let sPos := .app (.app (.val (opQLt hC hA)) (.val (M.ofNat qZero))) (.app (.val opQS) .here)
      let exK := .app (.val (opNot01 hC hA))
        (.app (.app (.val (opBddAll hC hA)) (.app (.val kBadOp) .here))
          (.app (.val (opMUnpair1 hC hA)) .here))
      .app (.app (.val (opAnd01 hC hA)) rPos)
        (.app (.app (.val (opAnd01 hC hA)) sPos) exK)).compile
  refine M.mem_omegaModel_iff.mpr ⟨χΦ, fun q ↦ ?_⟩
  conv_rhs => rw [M.evalNat1_def]
  simp only [χΦ, compile_lam, eval_app, eval_val, eval_here, hQR, hQS,
    app_opMUnpair1 hC hA hQF hI0]
  rw [show mUnpair1 q = quintN q from rfl]
  set vR := M.toNat (M.app (M.app (opQLt hC hA) (M.ofNat qZero)) (M.ofNat (quintR q)))
  set vS := M.toNat (M.app (M.app (opQLt hC hA) (M.ofNat qZero)) (M.ofNat (quintS q)))
  set vAll := M.toNat (M.app (M.app (opBddAll hC hA) (M.app kBadOp (M.ofNat q)))
    (M.ofNat (quintN q)))
  set vEx := M.evalNat1 (opNot01 hC hA) vAll
  set v23 := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat vS)) (M.ofNat vEx))
  rw [show M.app (M.app (opQLt hC hA) (M.ofNat qZero)) (M.ofNat (quintR q)) = M.ofNat vR from
      (M.ofNat_toNat _).symm,
    show M.app (M.app (opQLt hC hA) (M.ofNat qZero)) (M.ofNat (quintS q)) = M.ofNat vS from
      (M.ofNat_toNat _).symm,
    show M.app (M.app (opBddAll hC hA) (M.app kBadOp (M.ofNat q))) (M.ofNat (quintN q)) =
      M.ofNat vAll from (M.ofNat_toNat _).symm,
    show M.app (opNot01 hC hA) (M.ofNat vAll) = M.ofNat vEx from (M.ofNat_toNat _).symm,
    show M.app (M.app (opAnd01 hC hA) (M.ofNat vS)) (M.ofNat vEx) = M.ofNat v23 from
      (M.ofNat_toNat _).symm,
    toNat_app_opAnd01_eq_one_iff]
  have hvR : vR ≠ 0 ↔ qLt qZero (quintR q) :=
    (⟨eq_one_of_le_one_of_ne_zero (toNat_app_opQLt_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩ :
      vR ≠ 0 ↔ vR = 1).trans (toNat_app_opQLt_eq_one_iff hC hA hQF hI0 _ _)
  have hvS : vS ≠ 0 ↔ qLt qZero (quintS q) :=
    (⟨eq_one_of_le_one_of_ne_zero (toNat_app_opQLt_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩ :
      vS ≠ 0 ↔ vS = 1).trans (toNat_app_opQLt_eq_one_iff hC hA hQF hI0 _ _)
  have hvEx : vEx ≠ 0 ↔ ∃ k ≤ quintN q, ExitAt T (quintA q) k ∧ qLe (quintR q) (qPow2Neg k) ∧
      absBitRealDiff (ExpArith.bitM (quintA q) (subM k 1)) (quintB q) * qDen (quintS q) <
        qNum (quintS q) * sDen (quintB q) := by
    have hne : vEx ≠ 0 ↔ vEx = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (evalNat1_opNot01_le hC hA _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hne, evalNat1_opNot01_eq_one_iff, ← not_iff_not, ← ne_eq,
      show (vAll ≠ 0) ↔ vAll = 1 from
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opBddAll_le hC hA _ _),
          fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opBddAll_eq_one_iff hC hA hQF]
    exact ⟨fun hall ⟨k, hk, hP⟩ ↦ (hkBad_iff q k).mp (hall k hk) hP,
      fun hno k hk ↦ (hkBad_iff q k).mpr fun hP ↦ hno ⟨k, hk, hP⟩⟩
  have hv23 : v23 ≠ 0 ↔ vS ≠ 0 ∧ vEx ≠ 0 :=
    (⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩ :
      v23 ≠ 0 ↔ v23 = 1).trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
  rw [hv23, hvR, hvS, hvEx]; rfl

private theorem isSimpsonContCode_treeSimpsonSet {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hC : M.HasCombinators) (hA : M.HasArithOps)
    {T : Set M.natCarrier} (hT : IsInfPrefixClosedTreeM M.natCarrier M.omegaModel 2 1 T)
    (hexit_min : ∀ {b : M.carrier (.base ⇒ .base)}, M.IsBinSeq b →
      ∃ k : M.natCarrier, ExitAt T (M.evalNat1 (M.app (toCantorPoint hC hA) b) (k + 1)) k) :
    IsSimpsonContCode (cantorCSMS hRCA) (realCSMS hRCA) hC hA (treeSimpsonSet T) := by
  have hQF : M.ModelsQFIA := (M.isRCA0Omega_iff.mp hRCA).2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨hT_mem, _, _, _⟩ := isInfPrefixClosedTreeM_iff.mp hT
  let X := cantorCSMS hRCA
  let Y := realCSMS hRCA
  refine ⟨treeSimpsonSet_mem_omegaModel hRCA hT_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a r b s hq
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintR_quintCode hI0, quintS_quintCode hI0] at hq
    exact ⟨cantorCSMS_inBase hRCA a, hq.1, realCSMS_inBase hRCA b, hq.2.1⟩
  · intro n₁ n₂ a r b₁ s₁ b₂ s₂ hq₁ hq₂
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0] at hq₁ hq₂
    obtain ⟨_, _, k₁, _, hex₁, _, hlt₁⟩ := hq₁
    obtain ⟨_, _, k₂, _, hex₂, _, hlt₂⟩ := hq₂
    have hk_eq : k₁ = k₂ := exitAt_unique hI0 hT hex₁ hex₂
    subst hk_eq
    set bit := ExpArith.bitM a (subM k₁ 1)
    have hbit_le : bit ≤ 1 := ExpArith.bitM_le_one hI0 _ _
    have hd₁ := realCSMS_distLt_sBit_of_lt hRCA hbit_le hlt₁
    have hd₂ := realCSMS_distLt_sBit_of_lt hRCA hbit_le hlt₂
    exact Y.distLe_of_distLt (Y.isPoint_ofBase hC hA b₁) (Y.isPoint_ofBase hC hA b₂)
      (Y.distLt_triangle hI0 (Y.isPoint_ofBase hC hA b₁) (Y.isPoint_ofBase hC hA _)
        (Y.isPoint_ofBase hC hA b₂)
        (Y.distLt_symm (Y.isPoint_ofBase hC hA _) (Y.isPoint_ofBase hC hA b₁) hd₁) hd₂)
  · intro n a r b s a' r' d hq _ hr' hd hsum
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0] at hq
    obtain ⟨_, hs_pos, k, hkn, hex, hr_le, hlt⟩ := hq
    have hd_le : qLe d (qPow2Neg k) := qLe_trans (qLe_qAdd_left hI0 d r') (qLe_trans hsum hr_le)
    have hr'_le : qLe r' (qPow2Neg k) :=
      qLe_trans (qLe_qAdd_right hI0 d r') (qLe_trans hsum hr_le)
    have hd_pow : X.DistLtPow2 (X.ofBase hC hA a) (X.ofBase hC hA a') k :=
      (X.distLtPow2_iff_distLt_qPow2Neg hI0 _ _ _).mpr (distLt_of_distLt_of_qLe X hd hd_le)
    have hbits := (cantorCSMS_distLtPow2_ofBase_iff hRCA a a' k).mp hd_pow
    have hpref_k : ExpArith.seqPrefix 1 a' k = ExpArith.seqPrefix 1 a k :=
      ExpArith.seqAt_ext hI0 (ExpArith.seqPrefix_lt hI0 1 a' k)
        (ExpArith.seqPrefix_lt hI0 1 a k) fun i hik ↦ by
        rw [ExpArith.seqAt_seqPrefix hI0 hik, ExpArith.seqAt_seqPrefix hI0 hik,
          ← ExpArith.bitM_eq_seqAt_one, ← ExpArith.bitM_eq_seqAt_one, hbits i hik]
    have hkm1_lt : subM k 1 < k := by
      calc subM k 1 < subM k 1 + 1 := ExpArith.lt_add_one (subM k 1)
        _ = k := ExpArith.subM_add_cancel hex.1
    have hpref_km1 : ExpArith.seqPrefix 1 a' (subM k 1) = ExpArith.seqPrefix 1 a (subM k 1) :=
      ExpArith.seqAt_ext hI0 (ExpArith.seqPrefix_lt hI0 1 a' _)
        (ExpArith.seqPrefix_lt hI0 1 a _) fun i hi ↦ by
        rw [ExpArith.seqAt_seqPrefix hI0 hi, ExpArith.seqAt_seqPrefix hI0 hi,
          ← ExpArith.bitM_eq_seqAt_one, ← ExpArith.bitM_eq_seqAt_one,
          hbits i (lt_trans hi hkm1_lt)]
    refine ⟨n, ?_⟩
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0]
    exact ⟨hr', hs_pos, k, hkn,
      ⟨hex.1, hpref_k ▸ hex.2.1, hpref_km1 ▸ hex.2.2⟩, hr'_le,
      (hbits (subM k 1) hkm1_lt) ▸ hlt⟩
  · intro n a r b s s' hq hss'
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0] at hq
    obtain ⟨hr_pos, hs_pos, k, hkn, hex, hr_le, hlt⟩ := hq
    have hs'_pos : qLt qZero s' := qLt_of_qLe_of_qLt (qLe_of_qLt hs_pos) hss'
    rw [qLt_iff] at hss'
    have hlt' : absBitRealDiff (ExpArith.bitM a (subM k 1)) b * qDen s' <
        qNum s' * sDen b := by
      refine lt_of_mul_lt_pos_right (c := qDen s) ?_
      calc absBitRealDiff (ExpArith.bitM a (subM k 1)) b * qDen s' * qDen s
          = (absBitRealDiff (ExpArith.bitM a (subM k 1)) b * qDen s) * qDen s' := by ring
        _ < (qNum s * sDen b) * qDen s' := mul_lt_mul_of_pos_right hlt (qDen_pos s')
        _ = (qNum s * qDen s') * sDen b := by ring
        _ < (qNum s' * qDen s) * sDen b := mul_lt_mul_of_pos_right hss' (sDen_pos b)
        _ = (qNum s' * sDen b) * qDen s := by ring
    refine ⟨n, ?_⟩
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0]
    exact ⟨hr_pos, hs'_pos, k, hkn, hex, hr_le, hlt'⟩
  · intro x hx s hs_pos
    set bx := M.app (fromCantorPoint hC hA) x
    have hbx_bin : M.IsBinSeq bx := isBinSeq_fromCantorPoint hC hA hQF hI0 x
    obtain ⟨k, hex⟩ := hexit_min hbx_bin
    set a := M.evalNat1 (M.app (toCantorPoint hC hA) bx) (k + 1)
    set bit := ExpArith.bitM a (subM k 1)
    set b := if bit = 0 then (sZero : M.natCarrier) else sOne
    set s' := qPow2Neg (qDen s)
    have hs'_lt : qLt s' s := by
      rw [qLt_iff, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]
      calc qDen s < exp2 (qDen s) := ExpArith.lt_exp2 _
        _ = 1 * exp2 (qDen s) := (one_mul _).symm
        _ ≤ qNum s * exp2 (qDen s) := mul_le_mul_of_nonneg_right
          (one_le_of_ne_zero (ne_of_gt ((qLt_qZero_iff hI0 s).mp hs_pos))) zero_le
    have hdiff0 : absBitRealDiff bit b = 0 := by
      rcases ExpArith.bitM_eq_zero_or_one hI0 a (subM k 1) with hb0 | hb1
      · have hb_eq : b = sZero := ite_eq_left hb0
        have hbit0 : bit = 0 := hb0
        rw [hb_eq, hbit0]; dsimp only [absBitRealDiff]
        rw [sZero_def, sNumPos_sMake hI0, sNumNeg_sMake hI0,
          sDen_sMake hI0, zero_mul, add_zero, ExpArith.subM_self, add_zero]
      · have hb_eq : b = sOne := by
          dsimp only [b]; exact ite_eq_right (hb1.trans_ne one_ne_zero)
        have hbit1 : bit = 1 := hb1
        rw [hb_eq, hbit1]; dsimp only [absBitRealDiff]
        rw [sOne_def, sNumPos_sMake hI0, sNumNeg_sMake hI0,
          sDen_sMake hI0, zero_add, one_mul, add_zero, ExpArith.subM_self, add_zero]
    have hx_a : X.DistLt x (X.ofBase hC hA a) (qPow2Neg k) := by
      rw [← X.distLtPow2_iff_distLt_qPow2Neg hI0]
      exact X.distLtPow2_congr_left (isPoint_toCantorPoint hRCA bx) hx (X.isPoint_ofBase hC hA a)
        (toCantorPoint_fromCantorPoint_pointEq hRCA hx)
        (X.distLtPow2_ofBase_eval_succ hC hA (isPoint_toCantorPoint hRCA bx) k)
    refine ⟨k, a, qPow2Neg k, b, s', hs'_lt, ?_, hx_a⟩
    simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
      quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0]
    refine ⟨qLt_qZero_qPow2Neg hI0 k, qLt_qZero_qPow2Neg hI0 _, k, le_rfl, hex, qLe_refl _, ?_⟩
    rw [hdiff0, zero_mul, qNum_qPow2Neg hI0, one_mul]; exact sDen_pos b

/-- **$(\mathsf{M}) \to \mathsf{WKL}_0$**: if `M : TypeStructure` models $\mathsf{RCA}_0^\omega +
(\mathsf{M})$, then its second-order part `(M.natCarrier, M.omegaModel)` models Weak König's Lemma
$\mathsf{WKL}_0$. -/
theorem modelsWKL0_of_modelsModulusM {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hM : M.ModelsModulusM) : ModelsWKL0 M.natCarrier M.omegaModel := by
  classical
  refine modelsWKL0_iff.mpr ⟨hRCA.modelsRCA0, fun T hT ↦ ?_⟩
  by_contra hno_branch
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨hT_mem, _, hT_pref, hT_inf⟩ := isInfPrefixClosedTreeM_iff.mp hT
  obtain ⟨χT, hχT⟩ := M.mem_omegaModel_iff.mp hT_mem
  let X := cantorCSMS hRCA
  let Y := realCSMS hRCA
  have hroot_in : mPair (0 : M.natCarrier) 0 ∈ T := by
    obtain ⟨p, hpT, _⟩ := hT_inf 0
    have hpr := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 (zero_le : 0 ≤ mUnpair1 p)
    have hp0 := hT_pref _ p hpr.1 hpT hpr.2
    rwa [ExpArith.seqPrefix_zero] at hp0
  have hexit_of_bin {b : M.carrier (.base ⇒ .base)} (hb : M.IsBinSeq b) :
      ∃ k₀ : M.natCarrier,
        mPair k₀ (ExpArith.seqPrefix 1
          (M.evalNat1 (M.app (toCantorPoint hC hA) b) (k₀ + 1)) k₀) ∉ T := by
    by_contra hall_in; push Not at hall_in
    refine hno_branch ⟨M.evalNat1 b, isCodedFun_evalNat1 hRCA b, fun i ↦ ?_, fun n ↦ ?_⟩
    · exact lt_of_le_of_lt (hb i) (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
    · set px := M.app (toCantorPoint hC hA) b
      set a := M.evalNat1 px (n + 1)
      set c := ExpArith.seqPrefix 1 a n
      have hc_lt : c < exp2 n := by simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 1 a n
      have hdist : X.DistLtPow2 px (X.ofBase hC hA a) n :=
        X.distLtPow2_ofBase_eval_succ hC hA (isPoint_toCantorPoint hRCA b) n
      have hbits := (cantorCSMS_distLtPow2_toCantorPoint_ofBase_iff hRCA hb a n).mp hdist
      refine ⟨c, hc_lt, fun i hin ↦ ?_, hall_in n⟩
      rw [ExpArith.seqAt_seqPrefix hI0 hin, ← ExpArith.bitM_eq_seqAt_one, hbits i hin]
  have hexit_min {b : M.carrier (.base ⇒ .base)} (hb : M.IsBinSeq b) :
      ∃ k : M.natCarrier, ExitAt T (M.evalNat1 (M.app (toCantorPoint hC hA) b) (k + 1)) k := by
    obtain ⟨k₀, hk₀_out⟩ := hexit_of_bin hb
    set px := M.app (toCantorPoint hC hA) b
    set a₀ := M.evalNat1 px (k₀ + 1)
    let pred : M.carrier (.base ⇒ .base) :=
      (lam hC <|
        let node := .app (.app (.val (opMPair hC hA)) .here)
          (.app (.app (.app (.val (opSeqPrefix hC hA)) (.val (M.ofNat 1))) (.val (M.ofNat a₀)))
            .here)
        .app (.app (.val (opEqInd hA)) (.app (.val χT) node)) (.val (M.ofNat 1))).compile
    have hpred_iff (t : M.natCarrier) :
        M.evalNat1 pred t = 0 ↔ mPair t (ExpArith.seqPrefix 1 a₀ t) ∉ T := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [pred, compile_lam, eval_app, eval_val, eval_here,
        app_opSeqPrefix hC hA hQF hI0, app_opMPair hC hA hQF, app_base_b χT, M.toNat_ofNat]
      rw [hχT]
      exact ⟨fun h0 heq ↦ one_ne_zero (((eval_opEqInd_eq_one_iff hA _ _).mpr heq).symm.trans h0),
        fun hne ↦ eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA _ _)
          (mt (eval_opEqInd_eq_one_iff hA _ _).mp hne)⟩
    set k := M.toNat (M.app (M.app (opBddMin hC hA) pred) (M.ofNat k₀))
    obtain ⟨hk_le, hk_lt, hk_iff, _⟩ := opBddMin_spec hC hA hQF pred k₀
    have hk_out : mPair k (ExpArith.seqPrefix 1 a₀ k) ∉ T :=
      (hpred_iff k).mp (hk_iff.mpr ⟨k₀, le_rfl, (hpred_iff k₀).mpr hk₀_out⟩)
    have hk_ne0 : k ≠ 0 := fun h0 ↦ hk_out (by rw [h0, ExpArith.seqPrefix_zero]; exact hroot_in)
    have hk_ge1 : 1 ≤ k := one_le_of_ne_zero hk_ne0
    have hkm1_in : mPair (subM k 1) (ExpArith.seqPrefix 1 a₀ (subM k 1)) ∈ T := by
      have hlt_k : subM k 1 < k := by
        conv_rhs => rw [← ExpArith.subM_add_cancel hk_ge1]
        exact ExpArith.lt_add_one _
      exact not_not.mp (mt (hpred_iff _).mpr (hk_lt _ hlt_k))
    set ak := M.evalNat1 px (k + 1)
    have hbits_a₀ := (cantorCSMS_distLtPow2_toCantorPoint_ofBase_iff hRCA hb a₀ k₀).mp
      (X.distLtPow2_ofBase_eval_succ hC hA (isPoint_toCantorPoint hRCA b) k₀)
    have hbits_ak := (cantorCSMS_distLtPow2_toCantorPoint_ofBase_iff hRCA hb ak k).mp
      (X.distLtPow2_ofBase_eval_succ hC hA (isPoint_toCantorPoint hRCA b) k)
    have hpref_eq (t : M.natCarrier) (ht : t ≤ k) :
        ExpArith.seqPrefix 1 ak t = ExpArith.seqPrefix 1 a₀ t :=
      ExpArith.seqAt_ext hI0 (ExpArith.seqPrefix_lt hI0 1 ak t)
        (ExpArith.seqPrefix_lt hI0 1 a₀ t) fun i hit ↦ by
        rw [ExpArith.seqAt_seqPrefix hI0 hit, ExpArith.seqAt_seqPrefix hI0 hit,
          ← ExpArith.bitM_eq_seqAt_one, ← ExpArith.bitM_eq_seqAt_one,
          ← hbits_ak i (lt_of_lt_of_le hit ht),
          ← hbits_a₀ i (lt_of_lt_of_le hit (le_trans ht hk_le))]
    have hkm1_le : subM k 1 ≤ k := by
      calc subM k 1 ≤ subM k 1 + 1 := le_self_add
        _ = k := ExpArith.subM_add_cancel hk_ge1
    exact ⟨k, hk_ge1, by rwa [hpref_eq k le_rfl], by rwa [hpref_eq (subM k 1) hkm1_le]⟩
  have hΦT_code : IsSimpsonContCode X Y hC hA (treeSimpsonSet T) :=
    isSimpsonContCode_treeSimpsonSet hRCA hC hA hT hexit_min
  obtain ⟨f, hf_cont, hf_match⟩ := exists_contFun_of_isSimpsonContCode hRCA X Y hΦT_code
  obtain ⟨ΦM, hΦM⟩ := (M.modelsModulusM_iff).mp hM X Y (isCompact_cantorCSMS hRCA)
  set h := M.app ΦM f
  have hMod := (X.isModulusUniformCont_iff Y).mp (hΦM f hf_cont)
  set N := M.evalNat1 h 2
  obtain ⟨p₀, hp₀_in, hp₀_len⟩ := hT_inf N
  set c := ExpArith.seqPrefix 1 (mUnpair2 p₀) N
  have hc_in : mPair N c ∈ T := by
    have hpr := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0 hp₀_len
    exact hT_pref _ p₀ hpr.1 hp₀_in hpr.2
  let mkBranch (val : M.natCarrier) : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.app (.app (.val (opIte01 hC hA))
      (.app (.app (.val (opLeInd hA))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))) (.val (M.ofNat N))))
      (.app (.app (.app (.val (opSeqAt hC hA)) (.val (M.ofNat 1))) (.val (M.ofNat c))) .here))
      (.val (M.ofNat val))).compile
  have hmk_ev (val i : M.natCarrier) :
      M.evalNat1 (mkBranch val) i = if i < N then ExpArith.bitM c i else val := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [mkBranch, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
      app_opSeqAt hC hA hQF hI0, ← ExpArith.bitM_eq_seqAt_one, app_opLeInd_b, app_opIte01_b,
      M.toNat_ofNat]
    by_cases hi : i < N
    · simp [hi, add_one_le_iff.mpr hi]
    · simp [hi, mt add_one_le_iff.mp hi]
  have hmk_bin {val : M.natCarrier} (hval : val ≤ 1) : M.IsBinSeq (mkBranch val) := fun i ↦ by
    rw [hmk_ev]; split_ifs <;> [exact ExpArith.bitM_le_one hI0 _ _; exact hval]
  have hbranch_val {val : M.natCarrier} (hval : val ≤ 1) :
      ∃ a : M.natCarrier,
        (∀ i < N, ExpArith.bitM a i = ExpArith.bitM c i) ∧
        Y.DistLtPow2 (M.app f (X.ofBase hC hA a))
          (Y.ofBase hC hA (if val = 0 then sZero else sOne)) 2 := by
    obtain ⟨k, hex⟩ := hexit_min (hmk_bin hval)
    set a := M.evalNat1 (M.app (toCantorPoint hC hA) (mkBranch val)) (k + 1)
    have hbits_a := (cantorCSMS_distLtPow2_toCantorPoint_ofBase_iff hRCA (hmk_bin hval) a k).mp
      (X.distLtPow2_ofBase_eval_succ hC hA (isPoint_toCantorPoint hRCA _) k)
    have hN_lt_k : N < k := by
      by_contra hle; have hkN := not_lt.mp hle
      have hpref_eq : ExpArith.seqPrefix 1 a k = ExpArith.seqPrefix 1 c k :=
        ExpArith.seqAt_ext hI0 (ExpArith.seqPrefix_lt hI0 1 a k)
          (ExpArith.seqPrefix_lt hI0 1 c k) fun i hik ↦ by
          rw [ExpArith.seqAt_seqPrefix hI0 hik, ExpArith.seqAt_seqPrefix hI0 hik,
            ← ExpArith.bitM_eq_seqAt_one, ← ExpArith.bitM_eq_seqAt_one,
            ← hbits_a i hik, hmk_ev val i, ite_eq_left (lt_of_lt_of_le hik hkN)]
      have hpr := ExpArith.isSeqPrefixM_mPair_seqPrefix hI0
        (n := k) (p := mPair N c) (by rw [mUnpair1_mPair hI0]; exact hkN)
      have hin := hT_pref _ (mPair N c) hpr.1 hc_in hpr.2
      rw [mUnpair2_mPair hI0, ← hpref_eq] at hin
      exact hex.2.1 hin
    have hkm1_ge_N : N ≤ subM k 1 := not_lt.mp fun hlt ↦
      not_le_of_gt hN_lt_k (by
        have hle1 : subM k 1 + 1 ≤ N := add_one_le_iff.mpr hlt
        rwa [ExpArith.subM_add_cancel hex.1] at hle1)
    have hkm1_lt : subM k 1 < k := by
      calc subM k 1 < subM k 1 + 1 := ExpArith.lt_add_one (subM k 1)
        _ = k := ExpArith.subM_add_cancel hex.1
    have hbit_eq : ExpArith.bitM a (subM k 1) = val := by
      rw [← hbits_a (subM k 1) hkm1_lt, hmk_ev val (subM k 1),
        ite_eq_right (not_lt_of_ge hkm1_ge_N)]
    set bTarget := if val = 0 then (sZero : M.natCarrier) else sOne
    have hdiff0 : absBitRealDiff (ExpArith.bitM a (subM k 1)) bTarget = 0 := by
      rw [hbit_eq]; dsimp only [absBitRealDiff, bTarget]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ val) with h0 | hpos
      · rw [← h0, ite_eq_left rfl, sZero_def, sNumPos_sMake hI0, sNumNeg_sMake hI0,
          sDen_sMake hI0, zero_mul, add_zero, ExpArith.subM_self, add_zero]
      · have hv1 := eq_one_of_le_one_of_ne_zero hval (ne_of_gt hpos)
        rw [hv1, ite_eq_right one_ne_zero, sOne_def, sNumPos_sMake hI0, sNumNeg_sMake hI0,
          sDen_sMake hI0, zero_add, one_mul, add_zero, ExpArith.subM_self, add_zero]
    have hq_mem : quintCode k a (qPow2Neg k) bTarget (qPow2Neg 3) ∈ treeSimpsonSet T := by
      simp only [treeSimpsonSet, Set.mem_ofPred_eq, quintN_quintCode hI0, quintA_quintCode hI0,
        quintR_quintCode hI0, quintB_quintCode hI0, quintS_quintCode hI0]
      refine ⟨qLt_qZero_qPow2Neg hI0 k, qLt_qZero_qPow2Neg hI0 3, k, le_rfl, hex, qLe_refl _, ?_⟩
      rw [hdiff0, zero_mul, qNum_qPow2Neg hI0, one_mul]; exact sDen_pos bTarget
    have hd_le := hf_match k a (qPow2Neg k) bTarget (qPow2Neg 3) hq_mem
    have hd_lt : Y.DistLtPow2 (M.app f (X.ofBase hC hA a)) (Y.ofBase hC hA bTarget) 2 := by
      refine Y.distLtPow2_of_distLePow2_succ ?_
      rw [Y.distLePow2_iff, show (2 : M.natCarrier) + 1 = 3 by ring,
        Y.distGtPow2_iff_distGt_qPow2Neg hI0]
      exact (Y.distLe_iff).mp hd_le
    refine ⟨a, fun i hiN ↦ ?_, hd_lt⟩
    rw [← hbits_a i (lt_trans hiN hN_lt_k), hmk_ev val i, ite_eq_left hiN]
  obtain ⟨a₀, hbits₀, hd₀⟩ := hbranch_val (zero_le : (0 : M.natCarrier) ≤ 1)
  obtain ⟨a₁, hbits₁, hd₁⟩ := hbranch_val (le_rfl : (1 : M.natCarrier) ≤ 1)
  rw [ite_eq_left rfl] at hd₀
  rw [ite_eq_right one_ne_zero] at hd₁
  have ha₀₁_close : X.DistLtPow2 (X.ofBase hC hA a₀) (X.ofBase hC hA a₁) (M.evalNat1 h 2) :=
    (cantorCSMS_distLtPow2_ofBase_iff hRCA a₀ a₁ N).mpr fun i hiN ↦
      (hbits₀ i hiN).trans (hbits₁ i hiN).symm
  have hfa_close : Y.DistLtPow2 (M.app f (X.ofBase hC hA a₀)) (M.app f (X.ofBase hC hA a₁)) 2 :=
    hMod 2 _ _ (X.isPoint_ofBase hC hA a₀) (X.isPoint_ofBase hC hA a₁) ha₀₁_close
  have hMP_f := (X.mapsPoints_iff Y).mp ((X.isCont_iff Y).mp hf_cont).1
  have h11_2 : (1 : M.natCarrier) + 1 = 2 := one_add_one_eq_two
  have h0_fa₁ : Y.DistLtPow2 (Y.ofBase hC hA sZero) (M.app f (X.ofBase hC hA a₁)) 1 :=
    Y.distLtPow2_triangle (Y.isPoint_ofBase hC hA sZero)
      (hMP_f _ (X.isPoint_ofBase hC hA a₀)) (hMP_f _ (X.isPoint_ofBase hC hA a₁))
      (h11_2.symm ▸ Y.distLtPow2_symm
        (hMP_f _ (X.isPoint_ofBase hC hA a₀)) (Y.isPoint_ofBase hC hA sZero) hd₀)
      (h11_2.symm ▸ hfa_close)
  have h01_lt : Y.DistLtPow2 (Y.ofBase hC hA sZero) (Y.ofBase hC hA sOne) 0 :=
    Y.distLtPow2_triangle (Y.isPoint_ofBase hC hA sZero)
      (hMP_f _ (X.isPoint_ofBase hC hA a₁)) (Y.isPoint_ofBase hC hA sOne)
      ((show (0 : M.natCarrier) + 1 = 1 by ring).symm ▸ h0_fa₁)
      (Y.distLtPow2_mono (by rw [← h11_2]; exact add_le_add_left zero_le 1) hd₁)
  -- Contradiction: in `realCSMS`, `dNum(0, 1, L) = exp2 (L + 3)` exceeds `exp2 (L + 3) - 8`.
  obtain ⟨L, hL⟩ := (Y.distLtPow2_iff).mp h01_lt
  rw [ExpArith.exp2_zero, mul_one, Y.dNum_def,
    Y.evalNat1_ofBase_of_inBase hC hA (realCSMS_inBase hRCA sZero),
    Y.evalNat1_ofBase_of_inBase hC hA (realCSMS_inBase hRCA sOne),
    realCSMS_u_eq hRCA, sZero_def, sOne_def,
    sNumPos_sMake hI0, sNumPos_sMake hI0, sNumNeg_sMake hI0, sNumNeg_sMake hI0,
    sDen_sMake hI0, sDen_sMake hI0, zero_add] at hL
  simp only [mul_one, add_zero, ExpArith.subM_eq_zero_of_le (zero_le : (0 : M.natCarrier) ≤ 1),
    zero_add, ExpArith.subM_zero,
    (ExpArith.divM_eq_and_modM_eq (q := exp2 (L + 3)) (r := 0) (by ring) zero_lt_one).1] at hL
  exact not_lt_of_ge le_self_add hL

end ModulusMToWKL0

/-- **Proposition 7.5**: the closed second-order sentences (`L2FullFormula 0 0`)
holding across all `TypeStructure` models of $\mathsf{RCA}_0^\omega + (\mathsf{M})$ are exactly
those holding across all two-sorted models `(M₀, 𝒮)` of $\mathsf{WKL}_0$. -/
theorem secondOrder_holds_rca0Omega_modulusM_iff_wkl0 (φ : L2FullFormula 0 0) :
    (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsModulusM →
      φ.Holds M.omegaModel Fin.elim0 Fin.elim0) ↔
    (∀ (M₀ : Type) [ExpArith M₀] (𝒮 : Set (Set M₀)),
      ModelsWKL0 M₀ 𝒮 → φ.Holds 𝒮 Fin.elim0 Fin.elim0) :=
  ⟨fun hModM _ _ _ hWKL ↦ PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0 hWKL φ
      fun M hRCA hMUC ↦ hModM M hRCA (modelsModulusM_of_modelsMUC hRCA hMUC),
    fun hWKL M hRCA hM ↦
      hWKL M.natCarrier M.omegaModel (modelsWKL0_of_modelsModulusM hRCA hM)⟩

end Papers.arxiv_2303_05355
