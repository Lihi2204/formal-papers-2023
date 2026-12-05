module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Liu, Peng Luo, Yan Ke, Dang Qian, Zhang
   Minqing, Mu Dejun, "Hiding Functions within Functions: Steganography by Implicit Neural
   Representations", arXiv:2312.04743, https://arxiv.org/abs/2312.04743. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04743.Training
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses, Paper Benchmarks, and Formalization-Note Counterexamples

This module provides unconditional non-degenerate intended-domain witnesses for all main
structures and theorems of `Papers.arxiv_2312_04743`, verifies the paper's Fig. 3(c)
Cardan-grille key (`main.tex:257`) and Table 1 architectures (`main.tex:353-371`), and proves two
source-note counterexamples clarifying literal Eq. (16) (`main.tex:295`) and literal Eq. (17)
(`main.tex:301`).

## Main definitions

* `Papers.arxiv_2312_04743.fig3cSecretSpec`, `fig3cStegoSpec`, and `fig3cKey`: the paper's
  mixed-expansion example `k = {00, 1010, 1010101, 1101, 000}` (`main.tex:257`).
* `Papers.arxiv_2312_04743.verticalSecretSpec`, `verticalStegoSpec`, and `verticalExampleKey`:
  concrete non-degenerate vertical-expansion ReLU MLP pair (`[2, 2, 3]` into `[2, 4, 3]`).
* `Papers.arxiv_2312_04743.imageMLP4` and `imageMLP5`: the four image-INR architecture pairs
  from Table 1 (`main.tex:353-371`).

## Main results

* `Papers.arxiv_2312_04743.rawRecoveredStructure_fig3c_ne_specStructure` and
  `recoveredStructure_fig3c_eq_specStructure`: counterexample showing literal Eq. (17) outputs
  `[0, 2, 4, 3, 0] ≠ [2, 4, 3]` on the Fig. 3(c) key, while filtering zero-count layers recovers
  `[2, 4, 3]`.
* `Papers.arxiv_2312_04743.weightOnlyRecover_ne_realize_of_nonzero_bias`: counterexample
  showing literal weight-only Eq. (16) fails to recover nonzero biases and changes the realized
  function, while bias-complete `recoverParams` succeeds losslessly.
* `Papers.arxiv_2312_04743.nonvacuity_stegainr_mixed`: unconditional joint witness on
  `fig3cKey` where secret parameters are nonzero, masked gradient descent genuinely updates the
  expanded parameters, secret recovery and message extraction remain exact, `BER = 0`, and
  `e = 94 / 27 > 1`.
* `Papers.arxiv_2312_04743.strict_clean_stego_fidelity_gap`: witnesses strict inequality in
  `sInf_cleanLoss_le_sInf_stegoLoss` (`main.tex:390`).
* `Papers.arxiv_2312_04743.table1_recover_and_capacity`: verifies exact parameter counts,
  `e > 1`, exact recovery, and `BER = 0` on all four Table 1 architecture pairs.
-/

public section

open Matrix Finset TauCeti.Neuromanifold

namespace Papers.arxiv_2312_04743

private theorem card_filter_lt_eq {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ decide (j.val < m) = true)).card = m := by
  have hbij :
      Finset.univ.filter (fun j : Fin n ↦ decide (j.val < m) = true) =
        Finset.univ.map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Fig. 3(c) Cardan-Grille Mixed-Expansion Example (`main.tex:257`) -/

/-- Secret MLP specification `[2, 4, 3]` with ReLU hidden activation for the Fig. 3(c) example
(`main.tex:257`). -/
@[expose]
def fig3cSecretSpec : MLPSpec ℝ 2 where
  width := ![2, 4, 3]
  activation _ := relu

/-- Stego MLP specification `[2, 4, 7, 4, 3]` with ReLU hidden activations for the Fig. 3(c)
example (`main.tex:257`). -/
@[expose]
def fig3cStegoSpec : MLPSpec ℝ 4 where
  width := ![2, 4, 7, 4, 3]
  activation _ := relu

/-- Exact Cardan-grille key `k = {00, 1010, 1010101, 1101, 000}` from Section V-B
(`main.tex:257`) embedding `fig3cSecretSpec` into `fig3cStegoSpec` at `layerOffset = 1`. -/
def fig3cKey : CardanKey fig3cSecretSpec fig3cStegoSpec where
  layerOffset := 1
  layerOffset_add_le := by omega
  mask l :=
    match l with
    | ⟨0, _⟩ => ![false, false]
    | ⟨1, _⟩ => ![true, false, true, false]
    | ⟨2, _⟩ => ![true, false, true, false, true, false, true]
    | ⟨3, _⟩ => ![true, true, false, true]
    | ⟨4, _⟩ => ![false, false, false]
  mask_eq_false_of_lt l hl j := by
    fin_cases l
    · fin_cases j <;> rfl
    all_goals simp at hl
  mask_eq_false_of_gt l hl j := by
    fin_cases l
    case «4» => fin_cases j <;> rfl
    all_goals simp at hl
  card_secretNeurons r := by
    fin_cases r <;> decide
  activation_eq j := by
    fin_cases j
    rfl

/-- All layers of `fig3cSecretSpec` have positive width. -/
theorem fig3cSecretSpec_width_pos : ∀ r : Fin 3, 0 < fig3cSecretSpec.width r := by
  intro r
  fin_cases r <;> decide

/-- Exact secret parameter count `N_secret = 27` for `fig3cSecretSpec`. -/
theorem fig3c_paramCount_secret : paramCount fig3cSecretSpec = 27 := by
  rw [paramCount_eq_sum, Fin.sum_univ_two]
  norm_num [fig3cSecretSpec]

/-- Exact stego parameter count `N_stego = 94` for `fig3cStegoSpec`. -/
theorem fig3c_paramCount_stego : paramCount fig3cStegoSpec = 94 := by
  rw [paramCount_eq_sum, Fin.sum_univ_four]
  norm_num [fig3cStegoSpec]

/-- Exact expansion rate `e = 94 / 27 > 1` for the Fig. 3(c) example. -/
theorem fig3c_expansionRate :
    expansionRate fig3cSecretSpec fig3cStegoSpec = (94 : ℝ) / 27 ∧
      1 < expansionRate fig3cSecretSpec fig3cStegoSpec := by
  rw [expansionRate_eq_div, fig3c_paramCount_secret, fig3c_paramCount_stego]
  exact ⟨rfl, by norm_num⟩

private theorem fig3cSecretSpec_structure_eq :
    CardanKey.specStructure fig3cSecretSpec = [2, 4, 3] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < 3 := by simpa using hi₁
    rw [CardanKey.getElem_specStructure fig3cSecretSpec i hi]
    interval_cases i <;> rfl

/-- **Formalization Note 1 Counterexample (Eq. (17), `main.tex:257, 301`)**: on the paper's own
Fig. 3(c) mixed-expansion key `{00, 1010, 1010101, 1101, 000}`, the raw count list
`{count_nonzero(k_i)}_{i=1:L_c}` evaluates to `[0, 2, 4, 3, 0]`, which differs from the true
secret structure `[2, 4, 3]`. -/
theorem rawRecoveredStructure_fig3c_ne_specStructure :
    fig3cKey.rawRecoveredStructure = [0, 2, 4, 3, 0] ∧
      fig3cKey.rawRecoveredStructure ≠ CardanKey.specStructure fig3cSecretSpec := by
  have hraw : fig3cKey.rawRecoveredStructure = [0, 2, 4, 3, 0] := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      have hi : i < 5 := by simpa using hi₁
      rw [fig3cKey.getElem_rawRecoveredStructure i hi]
      interval_cases i
      · exact fig3cKey.secretWidth_eq_zero_of_lt ⟨0, by omega⟩ (by change 0 < 1; omega)
      · exact fig3cKey.secretWidth_stegoNode 0
      · exact fig3cKey.secretWidth_stegoNode 1
      · exact fig3cKey.secretWidth_stegoNode 2
      · exact fig3cKey.secretWidth_eq_zero_of_gt ⟨4, by omega⟩ (by change 1 + 2 < 4; omega)
  refine ⟨hraw, ?_⟩
  rw [hraw, fig3cSecretSpec_structure_eq]
  decide

/-- **Formalization Note 1 Repair (Eq. (17))**: filtering out zero-count layers from Eq. (17)
recovers the exact secret structure `[2, 4, 3]` on the Fig. 3(c) key. -/
theorem recoveredStructure_fig3c_eq_specStructure :
    fig3cKey.recoveredStructure = [2, 4, 3] ∧
      fig3cKey.recoveredStructure = CardanKey.specStructure fig3cSecretSpec := by
  have hrec := fig3cKey.recoveredStructure_eq_specStructure fig3cSecretSpec_width_pos
  exact ⟨hrec.trans fig3cSecretSpec_structure_eq, hrec⟩

/-- Concrete nonzero affine parameters for `fig3cSecretSpec` (unit weights and nonzero biases). -/
def fig3cSampleParams : fig3cSecretSpec.Parameters :=
  fun _ ↦ (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun o ↦ (o.val : ℝ) + 1)

/-- **Formalization Note 2 Counterexample (Eq. (16), `main.tex:295`)**: literal weight-only
extraction (`weightOnlyRecoverParams`) discards the bias vectors of `fig3cSampleParams` and
therefore fails to recover either the secret parameters or the realized continuous function at
`x = 0`, whereas bias-complete `recoverParams` recovers both losslessly. -/
theorem weightOnlyRecover_ne_realize_of_nonzero_bias :
    let φ := fig3cKey.hideParams fig3cSampleParams (ofParamSpace fig3cStegoSpec 0)
    fig3cKey.weightOnlyRecoverParams φ ≠ fig3cSampleParams ∧
      fig3cSecretSpec.realize (fig3cKey.weightOnlyRecoverParams φ) 0 ≠
        fig3cSecretSpec.realize fig3cSampleParams 0 ∧
      fig3cKey.recoverParams φ = fig3cSampleParams ∧
      fig3cSecretSpec.realize (fig3cKey.recoverParams φ) =
        fig3cSecretSpec.realize fig3cSampleParams := by
  intro φ
  have hrec : fig3cKey.recoverParams φ = fig3cSampleParams :=
    fig3cKey.recoverParams_hideParams fig3cSampleParams _
  let o0 : Fin (fig3cSecretSpec.width (Fin.last 2)) := ⟨0, by decide⟩
  have hpref_orig : ∀ j : Fin (fig3cSecretSpec.width (Fin.last 1).castSucc),
      fig3cSecretSpec.evalPrefix fig3cSampleParams 0 (Fin.last 1).castSucc j = (j.val : ℝ) + 1 := by
    intro j
    change fig3cSecretSpec.evalPrefix fig3cSampleParams 0 (0 : Fin 2).succ j = (j.val : ℝ) + 1
    rw [fig3cSecretSpec.evalPrefix_succ]
    dsimp only
    have hz : fig3cSecretSpec.evalPrefix fig3cSampleParams 0 (0 : Fin 2).castSucc =
        (0 : Fin (fig3cSecretSpec.width (0 : Fin 2).castSucc) → ℝ) :=
      fig3cSecretSpec.evalPrefix_zero fig3cSampleParams 0
    rw [hz, fig3cSecretSpec.layerActivation_of_lt 0 (by decide), mulVec_zero]
    simp only [fig3cSecretSpec, fig3cSampleParams, Pi.zero_apply, zero_add]
    exact relu_of_nonneg (by positivity)
  have hval_orig : fig3cSecretSpec.realize fig3cSampleParams 0 o0 = 11 := by
    rw [fig3cSecretSpec.realize_succ, Pi.add_apply]
    simp only [mulVec, dotProduct]
    have hsum :
        ∑ j : Fin (fig3cSecretSpec.width (Fin.last 1).castSucc),
          (fig3cSampleParams (Fin.last 1)).1 o0 j *
            fig3cSecretSpec.evalPrefix fig3cSampleParams 0 (Fin.last 1).castSucc j = 10 := by
      have heq :
          ∑ j : Fin (fig3cSecretSpec.width (Fin.last 1).castSucc),
            (fig3cSampleParams (Fin.last 1)).1 o0 j *
              fig3cSecretSpec.evalPrefix fig3cSampleParams 0 (Fin.last 1).castSucc j =
          ∑ j : Fin (fig3cSecretSpec.width (Fin.last 1).castSucc), ((j.val : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpref_orig j]
        simp only [fig3cSampleParams, Matrix.of_apply, one_mul]
      rw [heq]
      change ∑ j : Fin 4, ((j.val : ℝ) + 1) = 10
      rw [Fin.sum_univ_four]
      norm_num
    rw [hsum]
    simp [fig3cSampleParams, o0]
    norm_num
  have hpref_wo : ∀ j : Fin (fig3cSecretSpec.width (Fin.last 1).castSucc),
      fig3cSecretSpec.evalPrefix (fig3cKey.weightOnlyRecoverParams φ) 0 (Fin.last 1).castSucc j =
        0 := by
    intro j
    change fig3cSecretSpec.evalPrefix (fig3cKey.weightOnlyRecoverParams φ) 0 (0 : Fin 2).succ j = 0
    rw [fig3cSecretSpec.evalPrefix_succ]
    dsimp only
    have hz : fig3cSecretSpec.evalPrefix (fig3cKey.weightOnlyRecoverParams φ) 0
        (0 : Fin 2).castSucc =
        (0 : Fin (fig3cSecretSpec.width (0 : Fin 2).castSucc) → ℝ) :=
      fig3cSecretSpec.evalPrefix_zero (fig3cKey.weightOnlyRecoverParams φ) 0
    rw [hz, fig3cSecretSpec.layerActivation_of_lt 0 (by decide),
      fig3cKey.weightOnlyRecoverParams_apply_snd, mulVec_zero]
    simp only [fig3cSecretSpec, Pi.zero_apply, add_zero, relu_zero]
  have hval_wo : fig3cSecretSpec.realize (fig3cKey.weightOnlyRecoverParams φ) 0 o0 = 0 := by
    rw [fig3cSecretSpec.realize_succ, Pi.add_apply, fig3cKey.weightOnlyRecoverParams_apply_snd]
    simp only [mulVec, dotProduct, Pi.zero_apply, add_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hpref_wo j, mul_zero]
  have hne_real : fig3cSecretSpec.realize (fig3cKey.weightOnlyRecoverParams φ) 0 ≠
      fig3cSecretSpec.realize fig3cSampleParams 0 := by
    intro heq
    have h0 := congrFun heq o0
    rw [hval_wo, hval_orig] at h0
    norm_num at h0
  have hne_param : fig3cKey.weightOnlyRecoverParams φ ≠ fig3cSampleParams := by
    intro heq
    exact hne_real (congrArg (fun p ↦ fig3cSecretSpec.realize p 0) heq)
  exact ⟨hne_param, hne_real, hrec, by rw [hrec]⟩

/-- **Unconditional Joint Non-Vacuity Witness (Mixed Expansion, `fig3cKey`)**: on the paper's
Fig. 3(c) key with nonzero secret parameters, nonzero cover gradient, step size `η = 1 / 10`,
and `T = 2` steps of masked gradient descent, the expanded parameters genuinely move during
training (`φ_trained ≠ φ_init`) while secret recovery, message extraction, `BER = 0`, structure
recovery, and `e > 1` all hold simultaneously. -/
theorem nonvacuity_stegainr_mixed :
    let φ_init := fig3cKey.hideParams fig3cSampleParams (ofParamSpace fig3cStegoSpec 0)
    let grad : ℕ → ParamSpace fig3cStegoSpec → ParamSpace fig3cStegoSpec :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let φ_trained := stegoTrainGD fig3cKey (fun _ ↦ (1 : ℝ) / 10) grad φ_init 2
    let coords : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, -1]]
    let enc : ℝ → Fin 1 → Bool := fun x _ ↦ decide (0 ≤ x)
    φ_trained ≠ φ_init ∧
      fig3cKey.recoverParams φ_trained = fig3cSampleParams ∧
      inrSample fig3cSecretSpec (fig3cKey.recoverParams φ_trained) coords =
        inrSample fig3cSecretSpec fig3cSampleParams coords ∧
      paramErrorRate fig3cSecretSpec fig3cSampleParams (fig3cKey.recoverParams φ_trained) = 0 ∧
      bitErrorRate enc fig3cSecretSpec fig3cSampleParams (fig3cKey.recoverParams φ_trained) = 0 ∧
      fig3cKey.recoveredStructure = CardanKey.specStructure fig3cSecretSpec ∧
      1 < expansionRate fig3cSecretSpec fig3cStegoSpec := by
  intro φ_init grad φ_trained coords enc
  have hpos : ∀ i : Fin 2, 0 < fig3cSecretSpec.width i.castSucc :=
    fun i ↦ fig3cSecretSpec_width_pos i.castSucc
  have hrec := recoverParams_stegoTrainGD fig3cKey hpos fig3cSampleParams
    (ofParamSpace fig3cStegoSpec 0) (fun _ ↦ (1 : ℝ) / 10) grad 2
  have hextract := inrSample_recover_stegoTrainGD fig3cKey hpos fig3cSampleParams
    (ofParamSpace fig3cStegoSpec 0) (fun _ ↦ (1 : ℝ) / 10) grad 2 coords
  have hper := paramErrorRate_recover_stegoTrainGD fig3cKey hpos fig3cSampleParams
    (ofParamSpace fig3cStegoSpec 0) (fun _ ↦ (1 : ℝ) / 10) grad 2
  have hber := bitErrorRate_recover_stegoTrainGD enc fig3cKey hpos fig3cSampleParams
    (ofParamSpace fig3cStegoSpec 0) (fun _ ↦ (1 : ℝ) / 10) grad 2
  let p0 : fig3cStegoSpec.ParameterIndex := ⟨0, Sum.inr ⟨0, by decide⟩⟩
  have hnot_mem : p0 ∉ Set.range fig3cKey.paramEmb := by
    rintro ⟨⟨i, y⟩, hy⟩
    have hfst : fig3cKey.stegoLayer i = 0 := by
      cases y with
      | inl oj =>
        rw [CardanKey.paramEmb_inl] at hy
        exact congrArg Sigma.fst hy
      | inr o =>
        rw [CardanKey.paramEmb_inr] at hy
        exact congrArg Sigma.fst hy
    have hv := congrArg Fin.val hfst
    rw [fig3cKey.val_stegoLayer i] at hv
    change 1 + i.val = 0 at hv
    omega
  have hmask1 : fig3cKey.maskVec p0 = 1 :=
    fig3cKey.maskVec_of_not_mem_range hpos hnot_mem
  have hinit0 : (toParamSpace fig3cStegoSpec φ_init).ofLp p0 = 0 := by
    rw [toParamSpace_apply, fig3cKey.hideParams_param_of_not_mem _ _ hnot_mem,
      ← toParamSpace_apply, toParamSpace_ofParamSpace]
    rfl
  have htr_val : (toParamSpace fig3cStegoSpec φ_trained).ofLp p0 = -((1 : ℝ) / 5) := by
    rw [toParamSpace_stegoTrainGD, maskedGD_succ, maskedGDStep_apply, maskedGD_succ,
      maskedGDStep_apply, maskedGD_zero, hinit0, hmask1]
    change 0 - 1 * ((1 : ℝ) / 10 * 1) - 1 * ((1 : ℝ) / 10 * 1) = -((1 : ℝ) / 5)
    norm_num
  have hne : φ_trained ≠ φ_init := by
    intro heq
    have h0 := congrArg (fun p ↦ (toParamSpace fig3cStegoSpec p).ofLp p0) heq
    rw [htr_val, hinit0] at h0
    norm_num at h0
  exact ⟨hne, hrec, hextract, hper, hber, recoveredStructure_fig3c_eq_specStructure.2,
    fig3c_expansionRate.2⟩

/-! ### Concrete Vertical Expansion, RFF Encoding, and Decoupled Residual Witness -/

/-- Secret ReLU MLP `[2, 2, 3]` (input width `2 = 2 * 1` compatible with `m = 1` RFF encoding). -/
@[expose]
def verticalSecretSpec : MLPSpec ℝ 2 where
  width := ![2, 2, 3]
  activation _ := relu

/-- Vertically expanded stego ReLU MLP `[2, 4, 3]`. -/
@[expose]
def verticalStegoSpec : MLPSpec ℝ 2 where
  width := ![2, 4, 3]
  activation _ := relu

/-- Vertical Cardan-grille key with hidden-layer mask `1010` (`main.tex:228-229`). -/
def verticalExampleKey : CardanKey verticalSecretSpec verticalStegoSpec :=
  CardanKey.verticalKey verticalSecretSpec verticalStegoSpec
    (fun l ↦
      match l with
      | ⟨0, _⟩ => ![true, true]
      | ⟨1, _⟩ => ![true, false, true, false]
      | ⟨2, _⟩ => ![true, true, true])
    (fun r ↦ by fin_cases r <;> decide)
    (fun j ↦ by fin_cases j; rfl)

/-- `verticalExampleKey` satisfies `CardanKey.IsVertical`. -/
theorem verticalExampleKey_isVertical : verticalExampleKey.IsVertical :=
  CardanKey.verticalKey_isVertical verticalSecretSpec verticalStegoSpec _ _ _
    (fun j ↦ by fin_cases j <;> rfl)
    (fun j ↦ by fin_cases j <;> rfl)

/-- Concrete non-degenerate Vertical Expansion + RFF witness verifying `rawRecoveredStructure`,
`rffEncode_norm_sq`, RFF secret recovery, and `e = 27 / 15 > 1`. -/
theorem nonvacuity_vertical_and_rff :
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ j ↦ (j.val : ℝ) + 1)
    let x : Fin 2 → ℝ := ![1 / 4, 0]
    let θ : verticalSecretSpec.Parameters :=
      fun _ ↦ (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (1 : ℝ))
    let φ_init := verticalExampleKey.hideParams θ (ofParamSpace verticalStegoSpec 0)
    let grad : ℕ → ParamSpace verticalStegoSpec → ParamSpace verticalStegoSpec :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let φ_trained := stegoTrainGD verticalExampleKey (fun _ ↦ (1 : ℝ) / 4) grad φ_init 1
    verticalExampleKey.IsVertical ∧
      verticalExampleKey.rawRecoveredStructure = [2, 2, 3] ∧
      ‖WithLp.toLp 2 (rffEncode B x)‖ ^ 2 = 1 ∧
      inrSampleRFF verticalSecretSpec rfl B (verticalExampleKey.recoverParams φ_trained) ![x] =
        inrSampleRFF verticalSecretSpec rfl B θ ![x] ∧
      expansionRate verticalSecretSpec verticalStegoSpec = (27 : ℝ) / 15 ∧
      1 < expansionRate verticalSecretSpec verticalStegoSpec := by
  intro B x θ φ_init grad φ_trained
  have hpos : ∀ i : Fin 2, 0 < verticalSecretSpec.width i.castSucc := by
    intro i; fin_cases i <;> decide
  have hraw : verticalExampleKey.rawRecoveredStructure = [2, 2, 3] := by
    rw [verticalExampleKey.rawRecoveredStructure_eq_of_isVertical verticalExampleKey_isVertical]
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      have hi : i < 3 := by simpa using hi₁
      rw [CardanKey.getElem_specStructure verticalSecretSpec i hi]
      interval_cases i <;> rfl
  have hn1 : paramCount verticalSecretSpec = 15 := by
    rw [paramCount_eq_sum, Fin.sum_univ_two]
    norm_num [verticalSecretSpec]
  have hn2 : paramCount verticalStegoSpec = 27 := by
    rw [paramCount_eq_sum, Fin.sum_univ_two]
    norm_num [verticalStegoSpec]
  have her : expansionRate verticalSecretSpec verticalStegoSpec = (27 : ℝ) / 15 := by
    rw [expansionRate_eq_div, hn1, hn2]
    norm_num
  refine ⟨verticalExampleKey_isVertical, hraw, ?_, ?_, her, by rw [her]; norm_num⟩
  · simpa using rffEncode_norm_sq B x
  · exact inrSampleRFF_recover_stegoTrainGD verticalExampleKey hpos rfl B θ
      (ofParamSpace verticalStegoSpec 0) (fun _ ↦ (1 : ℝ) / 4) grad 1 ![x]

/-! ### Concrete Horizontal Expansion Witness (`MLPSpec.append`) -/

/-- Base 1-layer secret specification `[2, 3]` for horizontal expansion. -/
@[expose]
def horizBaseSpec : MLPSpec ℝ 1 where
  width := ![2, 3]
  activation j := Fin.elim0 j

/-- Appended 1-layer cover head `[3, 2]` for horizontal expansion. -/
@[expose]
def horizExtraSpec : MLPSpec ℝ 1 where
  width := ![3, 2]
  activation j := Fin.elim0 j

/-- Non-degenerate Horizontal Expansion witness via `MLPSpec.append` confirming `IsHorizontal`,
exact composition `realize_horizontalAppendHide`, and `e = 17 / 9 > 1`. -/
theorem nonvacuity_horizontal_append :
    let k := CardanKey.horizontalAppendKey horizBaseSpec horizExtraSpec relu rfl
    let θ : horizBaseSpec.Parameters := fun _ ↦ (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (1 : ℝ))
    let η : horizExtraSpec.Parameters := fun _ ↦ (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (0 : ℝ))
    let φ := k.hideParams θ ((horizBaseSpec.appendParameterEquiv horizExtraSpec relu rfl).symm
      (ofParamSpace horizBaseSpec 0, η))
    let out0 : Fin ((horizBaseSpec.append horizExtraSpec relu).width (Fin.last 2)) :=
      ⟨0, by rw [horizBaseSpec.append_width_last]; decide⟩
    k.IsHorizontal ∧
      k.recoverParams φ = θ ∧
      (horizBaseSpec.append horizExtraSpec relu).realize φ (fun _ ↦ (0 : ℝ)) out0 = 3 ∧
      expansionRate horizBaseSpec (horizBaseSpec.append horizExtraSpec relu) = (17 : ℝ) / 9 := by
  intro k θ η φ out0
  have hh : k.IsHorizontal :=
    CardanKey.horizontalAppendKey_isHorizontal horizBaseSpec horizExtraSpec relu rfl
  have hrec : k.recoverParams φ = θ := k.recoverParams_hideParams θ _
  have hreal : (horizBaseSpec.append horizExtraSpec relu).realize φ (fun _ ↦ (0 : ℝ)) out0 = 3 := by
    rw [realize_horizontalAppendHide horizBaseSpec horizExtraSpec relu rfl θ _ η]
    rw [horizExtraSpec.realize_depth_one, Pi.add_apply]
    simp only [mulVec, dotProduct]
    have hinner : ∀ i : Fin (horizExtraSpec.width 0),
        relu (horizBaseSpec.realize θ ((fun _ ↦ (0 : ℝ)) ∘ Fin.cast
          (horizBaseSpec.append_width_zero horizExtraSpec relu).symm) (Fin.cast rfl i)) = 1 := by
      intro i
      rw [horizBaseSpec.realize_depth_one, Pi.add_apply]
      have hzero : ((fun _ ↦ (0 : ℝ)) ∘ Fin.cast
          (horizBaseSpec.append_width_zero horizExtraSpec relu).symm) = 0 := rfl
      rw [hzero, mulVec_zero, Pi.zero_apply, zero_add]
      change relu (1 : ℝ) = 1
      exact relu_of_nonneg (by norm_num)
    have hterm : ∀ i : Fin (horizExtraSpec.width 0),
        (η 0).1 (Fin.cast (horizBaseSpec.append_width_last horizExtraSpec relu) out0) i *
          relu (horizBaseSpec.realize θ ((fun _ ↦ (0 : ℝ)) ∘ Fin.cast
            (horizBaseSpec.append_width_zero horizExtraSpec relu).symm) (Fin.cast rfl i)) = 1 := by
      intro i
      rw [hinner i]
      simp only [η, Matrix.of_apply, mul_one]
    have hbias0 : (η 0).2 (Fin.cast (horizBaseSpec.append_width_last horizExtraSpec relu) out0) =
        0 := rfl
    rw [hbias0, add_zero]
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    change ∑ _ : Fin 3, (1 : ℝ) = 3
    rw [Fin.sum_univ_three]
    norm_num
  have hn1 : paramCount horizBaseSpec = 9 := by
    rw [paramCount_eq_sum, Fin.sum_univ_one]
    norm_num [horizBaseSpec]
  have hn2 : paramCount (horizBaseSpec.append horizExtraSpec relu) = 17 := by
    rw [paramCount_eq_sum, Fin.sum_univ_two]
    have hw0 : (horizBaseSpec.append horizExtraSpec relu).width 0 = 2 :=
      horizBaseSpec.append_width_zero horizExtraSpec relu
    have hw1 : (horizBaseSpec.append horizExtraSpec relu).width 1 = 3 :=
      horizBaseSpec.append_width_natAdd horizExtraSpec relu 0
    have hw2 : (horizBaseSpec.append horizExtraSpec relu).width 2 = 2 :=
      horizBaseSpec.append_width_last horizExtraSpec relu
    change (horizBaseSpec.append horizExtraSpec relu).width 1 *
        (horizBaseSpec.append horizExtraSpec relu).width 0 +
      (horizBaseSpec.append horizExtraSpec relu).width 1 +
      ((horizBaseSpec.append horizExtraSpec relu).width 2 *
        (horizBaseSpec.append horizExtraSpec relu).width 1 +
      (horizBaseSpec.append horizExtraSpec relu).width 2) = 17
    rw [hw0, hw1, hw2]
  have her : expansionRate horizBaseSpec (horizBaseSpec.append horizExtraSpec relu) =
      (17 : ℝ) / 9 := by
    rw [expansionRate_eq_div, hn1, hn2]
    norm_num
  exact ⟨hh, hrec, hreal, her⟩

/-! ### Strict Clean-vs-Stego Fidelity Gap Witness (Section VI-B-3, `main.tex:390`) -/

/-- **Strict Fidelity Gap Witness (`main.tex:390`)**: fixing secret parameters can strictly
increase the optimal cover fitting loss relative to an unconstrained clean model of the same
architecture (`sInf_cleanLoss = 0 < 3 = sInf_stegoLoss`). -/
theorem strict_clean_stego_fidelity_gap :
    let k : CardanKey horizBaseSpec horizBaseSpec :=
      CardanKey.verticalKey horizBaseSpec horizBaseSpec
        (fun _ _ ↦ true)
        (fun r ↦ by simp)
        (fun j ↦ Fin.elim0 j)
    let θ : horizBaseSpec.Parameters := fun _ ↦ (0, fun _ ↦ (1 : ℝ))
    let cover : CoordinateDataset (horizBaseSpec.width 0)
        (horizBaseSpec.width (Fin.last 1)) 1 :=
      { coord := fun _ ↦ 0, feature := fun _ ↦ 0 }
    let loss : horizBaseSpec.Parameters → ℝ :=
      fun φ ↦ squaredErrorLoss (horizBaseSpec.realize φ) cover
    sInf (loss '' Set.univ) = 0 ∧
      sInf (loss '' { φ | k.recoverParams φ = θ }) = 3 ∧
      sInf (loss '' Set.univ) < sInf (loss '' { φ | k.recoverParams φ = θ }) := by
  intro k θ cover loss
  have hloss_nonneg : ∀ φ, 0 ≤ loss φ := fun φ ↦ squaredErrorLoss_nonneg _ cover
  have hzero : loss (fun _ ↦ (0, 0)) = 0 := by
    change squaredErrorLoss (horizBaseSpec.realize (fun _ ↦ (0, 0))) cover = 0
    rw [squaredErrorLoss_eq_zero_iff]
    intro i
    ext j
    rw [horizBaseSpec.realize_depth_one]
    simp [cover]
  have hclean : sInf (loss '' Set.univ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact hloss_nonneg φ⟩
        ⟨fun _ ↦ (0, 0), Set.mem_univ _, hzero⟩
    · exact le_csInf ⟨0, fun _ ↦ (0, 0), Set.mem_univ _, hzero⟩
        (by rintro _ ⟨φ, _, rfl⟩; exact hloss_nonneg φ)
  have hrec_id : ∀ φ : horizBaseSpec.Parameters, k.recoverParams φ = φ :=
    fun φ ↦ recoverParams_eq_self_of_all_true k (CardanKey.verticalKey_layerOffset ..)
      (fun l j ↦ CardanKey.verticalKey_mask ..) φ
  have hset : { φ | k.recoverParams φ = θ } = {θ} := by
    ext φ
    simp [hrec_id]
  have hloss_θ : loss θ = 3 := by
    change squaredErrorLoss (horizBaseSpec.realize θ) cover = 3
    rw [squaredErrorLoss_eq_sum]
    have hreal : ∀ j, horizBaseSpec.realize θ 0 j = 1 := by
      intro j
      rw [horizBaseSpec.realize_depth_one]
      simp [θ]
    simp only [cover, hreal, Pi.zero_apply, sub_zero, one_pow, Fin.sum_univ_one]
    change ∑ _ : Fin 3, (1 : ℝ) = 3
    rw [Fin.sum_univ_three]
    norm_num
  have hstego : sInf (loss '' { φ | k.recoverParams φ = θ }) = 3 := by
    rw [hset, Set.image_singleton, csInf_singleton, hloss_θ]
  exact ⟨hclean, hstego, by linarith⟩

/-! ### Table 1 Architectures: Parameter Counts, Recovery, and Zero BER (`main.tex:353-371`) -/

/-- Helper constructing a 4-layer (`L = 4`) image-INR ReLU MLP with widths `[2, h₁, h₂, h₃, 3]`
(Section VI-A, `main.tex:319`, Table 1 rows 1–3). -/
@[expose]
def imageMLP4 (h₁ h₂ h₃ : ℕ) : MLPSpec ℝ 4 where
  width := ![2, h₁, h₂, h₃, 3]
  activation _ := relu

/-- Helper constructing a 5-layer (`L = 5`) image-INR ReLU MLP with widths
`[2, h₁, h₂, h₃, h₄, 3]` (Table 1 row 4, `main.tex:366`). -/
@[expose]
def imageMLP5 (h₁ h₂ h₃ h₄ : ℕ) : MLPSpec ℝ 5 where
  width := ![2, h₁, h₂, h₃, h₄, 3]
  activation _ := relu

/-- Prefix vertical expansion key for any two same-depth ReLU MLPs with `A.width r ≤ S.width r`
and equal input/output widths. -/
def prefixVerticalKey {L : ℕ} (A S : MLPSpec ℝ L)
    (hle : ∀ r : Fin (L + 1), A.width r ≤ S.width r)
    (hact : ∀ j : Fin (L - 1), S.activation j = A.activation j) :
    CardanKey A S :=
  CardanKey.verticalKey A S
    (fun r j ↦ decide (j.val < A.width r))
    (fun r ↦ card_filter_lt_eq (hle r))
    hact

/-- Exact parameter counts for all four secret/stego image-INR architecture pairs in Table 1
(`main.tex:353-371`), together with `e > 1`, exact lossless recovery, and `BER = 0` under
arbitrary masked gradient descent training. -/
theorem table1_recover_and_capacity :
    paramCount (imageMLP4 64 64 64) = 8707 ∧
      paramCount (imageMLP4 128 128 128) = 33795 ∧
      paramCount (imageMLP4 256 128 256) = 67459 ∧
      paramCount (imageMLP4 512 256 512) = 265987 ∧
      paramCount (imageMLP4 1024 512 512) = 792067 ∧
      paramCount (imageMLP5 256 128 128 256) = 83971 ∧
      paramCount (imageMLP5 512 256 256 512) = 331779 ∧
      1 < expansionRate (imageMLP4 64 64 64) (imageMLP4 128 128 128) ∧
      1 < expansionRate (imageMLP4 256 128 256) (imageMLP4 512 256 512) ∧
      1 < expansionRate (imageMLP4 512 256 512) (imageMLP4 1024 512 512) ∧
      1 < expansionRate (imageMLP5 256 128 128 256) (imageMLP5 512 256 256 512) ∧
      (∀ (θ : (imageMLP4 64 64 64).Parameters) (φ₀ : (imageMLP4 128 128 128).Parameters)
          (η : ℕ → ℝ) (grad : ℕ → ParamSpace (imageMLP4 128 128 128) →
            ParamSpace (imageMLP4 128 128 128)) (T : ℕ) (b : ℕ) (enc : ℝ → Fin b → Bool),
        let k := prefixVerticalKey (imageMLP4 64 64 64) (imageMLP4 128 128 128)
          (fun r ↦ by fin_cases r <;> decide) (fun _ ↦ rfl)
        k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T) = θ ∧
          bitErrorRate enc (imageMLP4 64 64 64) θ
            (k.recoverParams (stegoTrainGD k η grad (k.hideParams θ φ₀) T)) = 0) := by
  have hc1 : paramCount (imageMLP4 64 64 64) = 8707 := by
    rw [paramCount_eq_sum, Fin.sum_univ_four]; norm_num [imageMLP4]
  have hc2 : paramCount (imageMLP4 128 128 128) = 33795 := by
    rw [paramCount_eq_sum, Fin.sum_univ_four]; norm_num [imageMLP4]
  have hc3 : paramCount (imageMLP4 256 128 256) = 67459 := by
    rw [paramCount_eq_sum, Fin.sum_univ_four]; norm_num [imageMLP4]
  have hc4 : paramCount (imageMLP4 512 256 512) = 265987 := by
    rw [paramCount_eq_sum, Fin.sum_univ_four]; norm_num [imageMLP4]
  have hc5 : paramCount (imageMLP4 1024 512 512) = 792067 := by
    rw [paramCount_eq_sum, Fin.sum_univ_four]; norm_num [imageMLP4]
  have hc6 : paramCount (imageMLP5 256 128 128 256) = 83971 := by
    rw [paramCount_eq_sum, Fin.sum_univ_five]; norm_num [imageMLP5]
  have hc7 : paramCount (imageMLP5 512 256 256 512) = 331779 := by
    rw [paramCount_eq_sum, Fin.sum_univ_five]; norm_num [imageMLP5]
  refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [expansionRate_eq_div, hc1, hc2]; norm_num
  · rw [expansionRate_eq_div, hc3, hc4]; norm_num
  · rw [expansionRate_eq_div, hc4, hc5]; norm_num
  · rw [expansionRate_eq_div, hc6, hc7]; norm_num
  · intro θ φ₀ η grad T b enc
    let k := prefixVerticalKey (imageMLP4 64 64 64) (imageMLP4 128 128 128)
      (fun r ↦ by fin_cases r <;> decide) (fun _ ↦ rfl)
    have hpos : ∀ i : Fin 4, 0 < (imageMLP4 64 64 64).width i.castSucc := by
      intro i; fin_cases i <;> decide
    exact ⟨recoverParams_stegoTrainGD k hpos θ φ₀ η grad T,
      bitErrorRate_recover_stegoTrainGD enc k hpos θ φ₀ η grad T⟩

end Papers.arxiv_2312_04743
