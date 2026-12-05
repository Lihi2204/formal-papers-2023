module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Papers.arxiv_2309_02014.Algorithms
public import Papers.arxiv_2309_02014.EffectiveDimension
public import Papers.arxiv_2309_02014.HessianDissimilarity
public import Papers.arxiv_2309_02014.LocalNeighborhood
public import Papers.arxiv_2309_02014.SketchySVRGLocal
public import Papers.arxiv_2309_02014.SketchySVRGLocalLemmas

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.PosDef

/-!
# Local SketchySVRG Erratum Counterexamples and `Fin 2` Witness

Compiled-source erratum counterexamples and the concrete `Fin 2` non-vacuity witness for
local SketchySVRG (`SketchySVRGLocal.lean`, `arXiv:2309.02014`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Omitted initial suboptimality factor (`thm:sksvrg_loc_con` & `cor:sksvrg_fast_glm`)**:
  `thmSksvrgLocCon_counterexample` and `corSksvrgFastGlm_counterexample`.
* **Concrete `Fin 2` witness**: `exists_sketchy_svrg_local_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Compiled-Source Erratum Counterexamples and Concrete `Fin 2` Witness -/

section ErratumAndWitness

private lemma sketchySVRGInnerStateSeq_zero {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ 0 =
      { w := wHat, precond := P₀, η := η₀ } := rfl

private lemma sketchySVRGInnerStep_eq {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gBar wHat : EuclideanSpace ℝ (Fin p)) (B : Finset (Fin n)) (globalIdx : ℕ)
    (st : SketchySVRGState p) :
    sketchySVRGInnerStep U updP getLR gF gBar wHat B globalIdx st =
      let P' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (updP globalIdx st.w) st.precond
      let η' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (getLR globalIdx P') st.η
      { w := st.w - η' • P'⁻¹.toEuclideanLin (svrgGradEst gF (fun _ ↦ gBar) B st.w wHat),
        precond := P', η := η' } := rfl

private lemma sketchySVRGInnerStateSeq_succ_of_lt {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) {k : ℕ} (hk : k < m) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ (k + 1) =
      sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat (B ⟨k, hk⟩) (m * s + k)
        (sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k) := by
  change (if hk' : k < m then sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat
    (B ⟨k, hk'⟩) (m * s + k) (sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k)
    else sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k) = _
  simp only [hk, ↓reduceDIte]

private lemma sketchySVRGInnerStateSeq_succ_of_ge {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) {k : ℕ} (hk : ¬ k < m) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ (k + 1) =
      sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k := by
  change (if hk' : k < m then sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat
    (B ⟨k, hk'⟩) (m * s + k) (sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k)
    else sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k) = _
  simp only [hk, ↓reduceDIte]

private lemma innerStateSeq_const_seven {n p : ℕ} (hn : 0 < n) (U : Set ℕ) (m s : ℕ)
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (hB : ∀ j, (B j).Nonempty) (k : ℕ) :
    let P_c : Matrix (Fin p) (Fin p) ℝ := (7 / 6 : ℝ) • 1
    let g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun _ x ↦ x
    let g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun x ↦ x
    let st := sketchySVRGInnerStateSeq U (fun _ _ ↦ P_c) (fun _ _ ↦ 1) g_comp m s g_full
      wHat B P_c 1 k
    st.w = (1 / 7 : ℝ) ^ (min k m) • wHat ∧ st.precond = P_c ∧ st.η = 1 := by
  intro P_c g_comp g_full
  have _ := hn
  have hPc_inv : P_c⁻¹ = (6 / 7 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simpa [P_c] using
      inv_smul_posDef_real (PosDef.one (n := Fin p) (R := ℝ)) (by norm_num : (0 : ℝ) < 7 / 6)
  induction k with
  | zero =>
    rw [sketchySVRGInnerStateSeq_zero]
    exact ⟨by simp, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨ih_w, ih_P, ih_η⟩ := ih
    by_cases hj : j < m
    · rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj, sketchySVRGInnerStep_eq]
      simp only [ih_P, ih_η, ih_w]
      have hP' : (@ite _ (m * s + j ∈ U) (Classical.propDecidable _) P_c P_c) = P_c := by
        split_ifs <;> rfl
      have hη' : (@ite _ (m * s + j ∈ U) (Classical.propDecidable _) (1 : ℝ) 1) = 1 := by
        split_ifs <;> rfl
      have hcard : ((B ⟨j, hj⟩).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hB ⟨j, hj⟩)).ne'
      have hsv : svrgGradEst g_comp (fun _ ↦ g_full wHat) (B ⟨j, hj⟩)
          ((1 / 7 : ℝ) ^ min j m • wHat) wHat = (1 / 7 : ℝ) ^ min j m • wHat := by
        rw [svrgGradEst_def, minibatchGrad_def, minibatchGrad_def, miniBatchAvg_def,
          miniBatchAvg_def]
        simp only [g_comp, g_full, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          ← mul_assoc, inv_mul_cancel₀ hcard, one_smul, one_mul]
        abel
      have hlin (v : EuclideanSpace ℝ (Fin p)) : P_c⁻¹.toEuclideanLin v = (6 / 7 : ℝ) • v := by
        rw [hPc_inv]; ext l; simp [Matrix.toEuclideanLin]
      rw [hP', hη', hsv, one_smul, hlin, show min (j + 1) m = min j m + 1 by omega, pow_succ']
      refine ⟨?_, rfl, rfl⟩
      calc ((1 / 7 : ℝ) ^ min j m) • wHat - (6 / 7 : ℝ) • (((1 / 7 : ℝ) ^ min j m) • wHat)
          = (1 : ℝ) • (((1 / 7 : ℝ) ^ min j m) • wHat) -
              (6 / 7 : ℝ) • (((1 / 7 : ℝ) ^ min j m) • wHat) := by rw [one_smul]
        _ = (1 - 6 / 7 : ℝ) • (((1 / 7 : ℝ) ^ min j m) • wHat) := (sub_smul _ _ _).symm
        _ = ((1 / 7 : ℝ) * (1 / 7 : ℝ) ^ min j m) • wHat := by rw [smul_smul]; norm_num
    · rw [sketchySVRGInnerStateSeq_succ_of_ge _ _ _ _ _ _ _ _ _ _ _ hj,
        show min (j + 1) m = min j m by omega]
      exact ⟨ih_w, ih_P, ih_η⟩

private lemma multiEpochStateSeq_const_seven {n p : ℕ} (hn : 0 < n) (U : Set ℕ) (S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin 6 → Finset (Fin n))
    (hB : ∀ s k, (B s k).Nonempty) (s : ℕ) (hs : s ≤ S) :
    let P_c : Matrix (Fin p) (Fin p) ℝ := (7 / 6 : ℝ) • 1
    let g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun _ x ↦ x
    let g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun x ↦ x
    let st := sketchySVRGMultiEpochStateSeq U (fun _ _ ↦ P_c) (fun _ _ ↦ 1) g_comp g_full 6 S
      w₀ B P_c 1 s
    st.w = (1 / 7 : ℝ) ^ (6 * s) • w₀ ∧ st.precond = P_c ∧ st.η = 1 := by
  intro P_c g_comp g_full
  induction s with
  | zero => simp [sketchySVRGMultiEpochStateSeq_zero]
  | succ j ih =>
    have hj : j < S := Nat.lt_of_succ_le hs
    obtain ⟨ih_w, ih_P, ih_η⟩ := ih hj.le
    rw [sketchySVRGMultiEpochStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj]
    dsimp only
    rw [ih_w, ih_P, ih_η]
    have hseq := innerStateSeq_const_seven hn U 6 j ((1 / 7 : ℝ) ^ (6 * j) • w₀)
      (B ⟨j, hj⟩) (hB ⟨j, hj⟩) 6
    refine ⟨?_, hseq.2.1, hseq.2.2⟩
    rw [hseq.1, show min 6 6 = 6 by decide, smul_smul, ← pow_add,
      show 6 + 6 * j = 6 * (j + 1) by ring]

/-- **Compiled-source counterexample for `thm:sksvrg_loc_con`** (`theory.tex:657-663`,
`arXiv:2309.02014`): omitting `F(w₀) - F(w_⋆)` from `S = ⌈2 * log(1 / ε)⌉` fails for every
`ε ∈ (0, 1)` when `F(w₀) - F(w_⋆)` is sufficiently large, even with all hypotheses of
`thm_sksvrg_loc_con` (`m = 6`, `η = 1`, `U = {0}`, `b_g ≥ 911 * τ * log(784 * S / δ)`,
`w₀ ∈ localNbhd`) satisfied. -/
theorem thmSksvrgLocCon_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n b_g : ℕ)
        (_ : 0 < n) (_ : 0 < b_g) (e : Fin b_g ↪ Fin n) (π : Ω → Equiv.Perm (Fin n))
        (F_comp : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
        (g_comp : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ wStar : EuclideanSpace ℝ (Fin 2))
        (updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ) (M : ℝ),
        0 < M ∧ IsUniformFintype π μ ∧
          (∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x) ∧
          (∀ i x, g_comp i x = gradient (F_comp i) x) ∧
          (∀ x, g_full x = gradient F x) ∧
          (∀ i, StrongConvexOn univ 1 (F_comp i)) ∧
          (∀ i, PaperLib.Optimization.HasLipschitzHessian M (F_comp i)) ∧
          gradient F wStar = 0 ∧
          hessianDissim F_comp (localNbhd F wStar 1 M (1 / 6)) ≤ 1 ∧
          w₀ ∈ localNbhd F wStar 1 M (1 / 6) ∧
          (updP 0 w₀).PosDef ∧
          IsSpectralApprox (1 / 6) (updP 0 w₀) (Optimization.hessianMatrix F w₀) ∧
          getLR 0 (updP 0 w₀) = 1 ∧
          let S := Nat.ceil (2 * Real.log (1 / ε))
          let δ : ℝ := 1 / 2
          911 * (1 : ℝ) * Real.log (784 * (S : ℝ) / δ) ≤ b_g ∧
          let μ_outer : Measure (Fin S → Fin 6 → Ω) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
          μ_outer.real {ωss |
            F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
              (fun s k ↦ permBatch e (π (ωss s k))) (updP 0 w₀) 1) - F wStar ≤ ε} <
            1 - δ := by
  intro ε hε0 hε1
  let S : ℕ := Nat.ceil (2 * Real.log (1 / ε))
  let δ : ℝ := 1 / 2
  let n : ℕ := max 2 (Nat.ceil (911 * (1 : ℝ) * Real.log (784 * (S : ℝ) / δ)))
  have hn : 0 < n := by omega
  let mSpace : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  let e : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  let F_comp : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ quadraticObj 1 0 0
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj 1 0 0
  let g_comp : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  let P_c : Matrix (Fin 2) (Fin 2) ℝ := (7 / 6 : ℝ) • 1
  let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ P_c
  let getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ ↦ 1
  let R : ℝ := Real.sqrt (4 * ε) * (7 : ℝ) ^ (6 * S)
  have hR_pos : 0 < R := by positivity
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 R
  let M : ℝ := 1 / (12 * R)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hF_eq (w : EuclideanSpace ℝ (Fin 2)) : F w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    simp [F, quadraticObj_def]
  have hF_avg (x : EuclideanSpace ℝ (Fin 2)) : F x = (n : ℝ)⁻¹ * ∑ _i : Fin n, F_comp _i x := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [F_comp, F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn_ne]
  have hg_comp_eq (i : Fin n) (x : EuclideanSpace ℝ (Fin 2)) :
      g_comp i x = gradient (F_comp i) x := by
    simp [g_comp, F_comp, gradient_quadraticObj Matrix.isSymm_one]
  have hg_full_eq (x : EuclideanSpace ℝ (Fin 2)) : g_full x = gradient F x := by
    simp [g_full, F, gradient_quadraticObj Matrix.isSymm_one]
  have hsc_comp (i : Fin n) : StrongConvexOn univ 1 (F_comp i) := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun w : EuclideanSpace ℝ (Fin 2) ↦ F_comp i w - 1 / 2 * ‖w‖ ^ 2) = 0 := by
      ext w; simp [F_comp, quadraticObj_def]
    rw [hzero]; exact convexOn_const 0 convex_univ
  have hHlip_comp (i : Fin n) : PaperLib.Optimization.HasLipschitzHessian M (F_comp i) := by
    have hdiff : Differentiable ℝ (F_comp i) := fun x ↦
      (hasFDerivAt_quadraticObj Matrix.isSymm_one 0 0 x).differentiableAt
    have hgdiff : Differentiable ℝ (gradient (F_comp i)) := by
      rw [show gradient (F_comp i) = fun x ↦ x from
        funext fun x ↦ (hg_comp_eq i x).symm]
      exact differentiable_id
    refine ⟨hM_pos.le, hdiff, hgdiff, fun x y ↦ ?_⟩
    have h0 :
        ‖TauCeti.hessianOperator (F_comp i) x - TauCeti.hessianOperator (F_comp i) y‖ = 0 := by
      simp [F_comp, hessianOperator_quadraticObj Matrix.isSymm_one]
    rw [h0]; exact mul_nonneg hM_pos.le (norm_nonneg _)
  have hgrad0 : gradient F 0 = 0 := by
    simp [F, gradient_quadraticObj Matrix.isSymm_one]
  have hw0_mem : w₀ ∈ localNbhd F 0 1 M (1 / 6) := by
    dsimp only [F]
    rw [mem_localNbhd_iff, sub_zero, hessianMatrix_quadraticObj Matrix.isSymm_one,
      ← sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (by positivity),
      ← quadNormSq_eq_weightedNorm_sq Matrix.PosSemidef.one, quadNormSq_one]
    have hnorm : ‖w₀‖ = R := by simp [w₀, Real.norm_of_nonneg hR_pos.le]
    have hrhs : (1 / 6 : ℝ) * (1 : ℝ) ^ ((3 : ℝ) / 2) / (2 * M) = R := by
      dsimp only [M]; norm_num; field_simp [hR_pos.ne']; norm_num
    rw [hnorm, hrhs]
  have hdiss : hessianDissim F_comp (localNbhd F 0 1 M (1 / 6)) ≤ 1 := by
    have h0_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) :=
      fun _ ↦ convexOn_const 0 convex_univ
    have h0_sm : ∀ i : Fin n,
        TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
          (gradient fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := fun _ ↦ by
      rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
      refine ⟨le_rfl, differentiable_const 0, fun _ _ ↦ by simp⟩
    have hb := (hessianDissim_le_min (fun _ _ ↦ (0 : ℝ)) (localNbhd F 0 1 M (1 / 6)) (ν := 1)
      (L_max := 0) (L := fun _ ↦ 0) hn (by decide) ⟨0, self_mem_localNbhd 0 (by norm_num)
      hM_pos.le (by norm_num)⟩ one_pos h0_conv h0_sm (fun _ ↦ le_rfl)
      (fun _ _ _ ↦ by simp)).2
    have heq : (fun (i : Fin n) (w : EuclideanSpace ℝ (Fin 2)) ↦
        (0 : ℝ) + (1 / 2 : ℝ) * ‖w‖ ^ 2) = F_comp := by
      ext i w; simp [F_comp, quadraticObj_def]
    rw [heq] at hb
    exact hb.trans (min_le_right _ _ |>.trans (by norm_num))
  have hP_pd : (updP 0 w₀).PosDef := (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have happrox : IsSpectralApprox (1 / 6) (updP 0 w₀) (Optimization.hessianMatrix F w₀) := by
    dsimp only [F]
    rw [hessianMatrix_quadraticObj Matrix.isSymm_one, isSpectralApprox_iff]
    refine ⟨by norm_num, by norm_num, Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - 1 / 6 : ℝ) • P_c = (1 / 36 : ℝ) • 1 by
        dsimp only [P_c]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [show (1 + 1 / 6 : ℝ) • P_c - (1 : Matrix (Fin 2) (Fin 2) ℝ) = (13 / 36 : ℝ) • 1 by
        dsimp only [P_c]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
      exact Matrix.PosSemidef.one.smul (by norm_num)
  have hbg_le : 911 * (1 : ℝ) * Real.log (784 * (S : ℝ) / δ) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hne_evt : ∀ ωss : Fin S → Fin 6 → Equiv.Perm (Fin n),
      ε < F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1) - F 0 := by
    intro ωss
    have hB : ∀ (s : Fin S) (k : Fin 6), (permBatch e (id (ωss s k))).Nonempty := fun s k ↦
      ⟨e (ωss s k ⟨0, hn⟩), mem_permBatch_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩
    have hm := multiEpochStateSeq_const_seven hn ({0} : Set ℕ) S w₀
      (fun s k ↦ permBatch e (id (ωss s k))) hB S le_rfl
    have hw_out : sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1 = (1 / 7 : ℝ) ^ (6 * S) • w₀ :=
      hm.1
    rw [hw_out, hF_eq, hF_eq, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity),
      show ‖w₀‖ = R by simp [w₀, Real.norm_of_nonneg hR_pos.le]]
    have hprod : (1 / 7 : ℝ) ^ (6 * S) * R = Real.sqrt (4 * ε) := by
      dsimp only [R]; rw [← mul_assoc, mul_comm ((1 / 7 : ℝ) ^ (6 * S)), mul_assoc, ← mul_pow]
      norm_num
    rw [hprod, Real.sq_sqrt (by linarith)]; linarith
  have hempty : {ωss : Fin S → Fin 6 → Equiv.Perm (Fin n) |
      F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1) - F 0 ≤ ε} = ∅ := by
    ext ωss; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hne_evt ωss
  refine ⟨Equiv.Perm (Fin n), mSpace, μ, n, n, hn, hn, e, id, F_comp, F, g_comp, g_full,
    w₀, 0, updP, getLR, M, hM_pos, hπ, hF_avg, hg_comp_eq, hg_full_eq, hsc_comp, hHlip_comp,
    hgrad0, hdiss, hw0_mem, hP_pd, happrox, rfl, hbg_le, ?_⟩
  dsimp only
  rw [hempty, measureReal_empty]
  norm_num [δ]

private lemma split_block_matrix_props (m n : ℕ) (hm : 0 < m) (hn_eq : n = m + m) :
    let A : Matrix (Fin n) (Fin 2) ℝ := fun i j ↦ if (i.val < m ↔ j.val = 0) then 1 else 0
    (∀ w : EuclideanSpace ℝ (Fin 2), ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 = (m : ℝ) * ‖w‖ ^ 2) ∧
      (Aᵀ * A = (m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ j : Fin 2, (toEuclideanLin A).singularValues j ^ 2 = (m : ℝ)) ∧
      (effectiveDim A 1 = 2 / 3) ∧
      (ridgeLeverageCoherence A 1 = 1) := by
  intro A
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : 0 < n := by omega
  let eSum : Fin m ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hn_eq.symm)
  have heL (a : Fin m) : (eSum (Sum.inl a)).val = a.val := by
    change (Fin.cast hn_eq.symm (finSumFinEquiv (Sum.inl a))).val = a.val
    rw [Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
  have heR (a : Fin m) : (eSum (Sum.inr a)).val = m + a.val := by
    change (Fin.cast hn_eq.symm (finSumFinEquiv (Sum.inr a))).val = m + a.val
    rw [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
  have hsum_A (w : EuclideanSpace ℝ (Fin 2)) :
      ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 = (m : ℝ) * ‖w‖ ^ 2 := by
    have heq : ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 =
        ∑ x : Fin m ⊕ Fin m, ((A *ᵥ w.ofLp) (eSum x)) ^ 2 :=
      (Equiv.sum_comp eSum fun i ↦ ((A *ᵥ w.ofLp) i) ^ 2).symm
    have hmul0 (a : Fin m) : (A *ᵥ w.ofLp) (eSum (Sum.inl a)) = w.ofLp 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, A, heL, a.isLt]
      simp
    have hmul1 (a : Fin m) : (A *ᵥ w.ofLp) (eSum (Sum.inr a)) = w.ofLp 1 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, A, heR]
      have hnlt : ¬ (m + a.val < m) := by omega
      simp [hnlt]
    rw [heq, Fintype.sum_sum_type]
    simp_rw [hmul0, hmul1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hgram : Aᵀ * A = (m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k
    rw [Matrix.mul_apply]
    simp_rw [transpose_apply]
    have heq : ∑ i : Fin n, A i j * A i k =
        ∑ x : Fin m ⊕ Fin m, A (eSum x) j * A (eSum x) k :=
      (Equiv.sum_comp eSum fun i ↦ A i j * A i k).symm
    rw [heq, Fintype.sum_sum_type]
    have hl (a : Fin m) : A (eSum (Sum.inl a)) j = if j.val = 0 then 1 else 0 := by
      simp [A, heL, a.isLt]
    have hr (a : Fin m) : A (eSum (Sum.inr a)) j = if j.val = 1 then 1 else 0 := by
      have hnlt : ¬ (m + a.val < m) := by omega
      fin_cases j <;> simp [A, heR, hnlt]
    have hlk (a : Fin m) : A (eSum (Sum.inl a)) k = if k.val = 0 then 1 else 0 := by
      simp [A, heL, a.isLt]
    have hrk (a : Fin m) : A (eSum (Sum.inr a)) k = if k.val = 1 then 1 else 0 := by
      have hnlt : ¬ (m + a.val < m) := by omega
      fin_cases k <;> simp [A, heR, hnlt]
    simp_rw [hl, hr, hlk, hrk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    fin_cases j <;> fin_cases k <;> simp
  have hsv (j : Fin 2) : (toEuclideanLin A).singularValues j ^ 2 = (m : ℝ) := by
    have hG : (Aᵀ * A).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
    have hadj : LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A =
        toEuclideanLin (Aᵀ * A) := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      ext x i; simp [toLpLin_apply, mulVec_mulVec]
    have hsym_cast : ∀ {T₁ T₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
        (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) (_hT : T₁ = T₂) {m₁ m₂ : ℕ}
        (hm₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = m₁)
        (hm₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = m₂) (h12 : m₁ = m₂) (idx : Fin m₁),
        h₁.eigenvalues hm₁ idx = h₂.eigenvalues hm₂ (Fin.cast h12 idx) := by
      rintro T₁ _ h₁ h₂ rfl m₁ _ hm₁ hm₂ rfl idx; rfl
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    let e2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
    let e1 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
    have hsq_j : (toEuclideanLin A).singularValues j ^ 2 = hG.eigenvalues (e1.symm (e2 j)) := by
      rw [(toEuclideanLin A).sq_singularValues_fin hfin j]
      refine (hsym_cast _ (isSymmetric_toEuclideanLin_iff.mpr hG) hadj hfin
        finrank_euclideanSpace (Fintype.card_fin 2).symm j).trans ?_
      change hG.eigenvalues₀ (e2 j) = hG.eigenvalues₀ (e1 (e1.symm (e2 j)))
      rw [e1.apply_symm_apply]
    have heig_val : hG.eigenvalues (e1.symm (e2 j)) = (m : ℝ) := by
      set k := e1.symm (e2 j)
      set v : Fin 2 → ℝ := ⇑(hG.eigenvectorBasis k)
      have hv1 : v ⬝ᵥ v = 1 := by
        have h1 : ⟪hG.eigenvectorBasis k, hG.eigenvectorBasis k⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hG.eigenvectorBasis.orthonormal.1 k, one_pow]
        simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h1
      have hGv : v ⬝ᵥ (Aᵀ * A) *ᵥ v = hG.eigenvalues k := by
        rw [hG.mulVec_eigenvectorBasis k, dotProduct_smul, hv1, smul_eq_mul, mul_one]
      rw [← hGv, hgram, smul_mulVec, one_mulVec, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    rw [hsq_j, heig_val]
  have hG : Aᵀ * A + ((n : ℝ) * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (3 * (m : ℝ)) • 1 := by
    rw [hgram, ← add_smul, hn_eq]; push_cast
    rw [show (m : ℝ) + ((m : ℝ) + (m : ℝ)) * 1 = 3 * (m : ℝ) by ring]
  have hG_inv : (Aᵀ * A + ((n : ℝ) * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (3 * (m : ℝ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hG, inv_smul_posDef_real (PosDef.one (n := Fin 2) (R := ℝ)) (by positivity), inv_one]
  have hrow (i : Fin n) : ridgeLeverageScore A 1 i = (3 * (m : ℝ))⁻¹ := by
    rw [ridgeLeverageScore_eq_inv hn one_pos i, hG_inv, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (A i) (A i) = 1 := by
      rw [dotProduct, Fin.sum_univ_two]
      by_cases hi : i.val < m <;> simp [A, hi]
    rw [hdot, mul_one]
  have heff : effectiveDim A 1 = 2 / 3 := by
    rw [effectiveDim_def]
    calc ∑ i : Fin n, ridgeLeverageScore A 1 i
        = ∑ _i : Fin n, (3 * (m : ℝ))⁻¹ := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = (n : ℝ) * (3 * (m : ℝ))⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 / 3 := by
        rw [hn_eq]; push_cast; field_simp [hm_pos.ne']; ring
  have hmax : maxRidgeLeverageScore A 1 = (3 * (m : ℝ))⁻¹ :=
    le_antisymm ((maxRidgeLeverageScore_le_iff hn).mpr fun i ↦ (hrow i).le)
      ((hrow ⟨0, hn⟩).symm.trans_le (ridgeLeverageScore_le_maxRidgeLeverageScore A 1 ⟨0, hn⟩))
  have hrc : ridgeLeverageCoherence A 1 = 1 := by
    rw [ridgeLeverageCoherence_def, heff, hmax, hn_eq]
    push_cast; field_simp [hm_pos.ne']; ring
  exact ⟨hsum_A, hgram, hsv, heff, hrc⟩

/-- **Concrete `Fin 2` non-vacuity witness** verifying `thm_sksvrg_loc_con` and
`cor_sksvrg_fast_glm` jointly on a genuine heterogeneous `Fin 30000 × Fin 2` ridge-GLM
(`n = b_g = 30000`, `ν = 1`, `B = 1`, `β = 1`, `C = 60000`, `K = 2 / 30000`, `ε₀ = 1 / 6`,
`δ = 1 / 2`, `S = 1`, `w₀ ≠ wStar`). -/
theorem exists_sketchy_svrg_local_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let n : ℕ := 30000
      let A : Matrix (Fin n) (Fin 2) ℝ := fun i j ↦ if (i.val < 15000 ↔ j.val = 0) then 1 else 0
      let φ : Fin n → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * t ^ 2
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := glmObjective A φ 1
      let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 24)
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Optimization.hessianMatrix F w₀
      let ε : ℝ := (F w₀ - F 0) / Real.exp (1 / 3 : ℝ)
      let S : ℕ := Nat.ceil (3 * Real.log ((F w₀ - F 0) / ε))
      w₀ ≠ 0 ∧ S = 1 ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → Equiv.Perm (Fin n)),
          IsUniformFintype π μ ∧
          let g_comp : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
            fun i x ↦ gradient (fun w ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) x
          let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ gradient F x
          let μ_outer : Measure (Fin S → Fin 6 → Ω) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
          1 - (1 / 2 : ℝ) ≤ μ_outer.real {ωss |
            F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) (fun _ _ ↦ P₀) (fun _ _ ↦ 1)
              g_comp g_full 6 S w₀ (fun s k ↦ permBatch (Function.Embedding.refl (Fin n))
                (π (ωss s k))) P₀ 1) - F 0 ≤ ε} ∧
            sketchySVRGOptionIGradQueries S 6 n n = S * (n + 12 * n) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  intro n A φ F w₀ P₀ ε S
  have hn : 0 < n := by dsimp only [n]; positivity
  have hw0_ne : w₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [w₀] at h0
  obtain ⟨hsum_A, _hgram, hsv, _heff, hrc⟩ :=
    split_block_matrix_props 15000 n (by positivity) (by norm_num [n])
  have h1lin (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
    ext j; simp [Matrix.toEuclideanLin]
  have hF_quad : F = quadraticObj ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
    ext w
    rw [show F w = glmObjective A φ 1 w from rfl, glmObjective_def, glmLoss_def,
      show (∑ i : Fin n, φ i ((A *ᵥ w.ofLp) i)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 by
        simp only [φ, Finset.mul_sum], hsum_A,
      quadraticObj_def, map_smul, LinearMap.smul_apply, h1lin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
    rw [show (n : ℝ) = 30000 by norm_num [n]]
    norm_num; ring
  have hFw0 : F w₀ = 1 / 768 := by
    have hnw : ‖w₀‖ = 1 / 24 := by simp [w₀]
    rw [hF_quad, quadraticObj_def, map_smul, LinearMap.smul_apply, h1lin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnw]
    norm_num
  have hF0 : F 0 = 0 := by rw [hF_quad, quadraticObj_def]; simp
  have hdiff_pos : 0 < F w₀ - F 0 := by rw [hFw0, hF0]; norm_num
  have hε_pos : 0 < ε := div_pos hdiff_pos (Real.exp_pos _)
  have hS1 : S = 1 := by
    dsimp only [S, ε]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hdiff_pos.ne', Real.log_exp]
    norm_num
  refine ⟨hw0_ne, hS1, ?_⟩
  let mSpace : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  have hdecay : ∀ j : Fin 2, (1 : ℝ) * (toEuclideanLin A).singularValues j ^ 2 ≤
      60000 * ((j : ℕ) + 1 : ℝ) ^ (-(2 * (1 : ℝ))) := fun j ↦ by
    rw [hsv j]; fin_cases j <;> norm_num
  have hcomp_quad (i : Fin n) :
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        quadraticObj (if i.val < 15000 then diagonal ![2, 1] else diagonal ![1, 2]) 0 0 := by
    ext w
    by_cases hi : i.val < 15000
    · have hmul : (A *ᵥ w.ofLp) i = w.ofLp 0 := by simp [mulVec, dotProduct, A, hi]
      dsimp only [φ]
      rw [hmul]
      simp only [hi, ↓reduceIte, quadraticObj_def, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, mulVec,
        dotProduct, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero, EuclideanSpace.real_norm_sq_eq]
      rw [show (![2, 1] : Fin 2 → ℝ) 0 = 2 from rfl, show (![2, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
      ring
    · have hmul : (A *ᵥ w.ofLp) i = w.ofLp 1 := by simp [mulVec, dotProduct, A, hi]
      dsimp only [φ]
      rw [hmul]
      simp only [hi, ↓reduceIte, quadraticObj_def, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, mulVec,
        dotProduct, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero, EuclideanSpace.real_norm_sq_eq]
      rw [show (![1, 2] : Fin 2 → ℝ) 0 = 1 from rfl, show (![1, 2] : Fin 2 → ℝ) 1 = 2 from rfl]
      ring
  have hHlip_comp (i : Fin n) : PaperLib.Optimization.HasLipschitzHessian 1
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
    rw [hcomp_quad i]
    set Q_i : Matrix (Fin 2) (Fin 2) ℝ :=
      if i.val < 15000 then diagonal ![2, 1] else diagonal ![1, 2]
    have hQ_sym : Q_i.IsSymm := by dsimp only [Q_i]; split_ifs <;> exact isSymm_diagonal _
    have hdiff : Differentiable ℝ (quadraticObj Q_i 0 0) := fun x ↦
      (hasFDerivAt_quadraticObj hQ_sym 0 0 x).differentiableAt
    have hgdiff : Differentiable ℝ (gradient (quadraticObj Q_i 0 0)) := by
      rw [show gradient (quadraticObj Q_i 0 0) = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Q_i x from
        funext fun x ↦ by simp [gradient_quadraticObj hQ_sym]]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q_i).differentiable
    refine ⟨zero_le_one, hdiff, hgdiff, fun x y ↦ ?_⟩
    simp [hessianOperator_quadraticObj hQ_sym]
  have hgrad0 : gradient F 0 = 0 := by
    rw [hF_quad, gradient_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ))]; simp
  have hcoh : glmCoherence A (fun _ _ ↦ (1 : ℝ)) 1 (localNbhd F 0 1 1 (1 / 6)) ≤ 1 := by
    have hM_eq : diagonal (fun _ : Fin n ↦ Real.sqrt (1 : ℝ)) * A = A := by
      simp only [Real.sqrt_one, Matrix.diagonal_one, Matrix.one_mul]
    have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ localNbhd F 0 1 1 (1 / 6) := by
      rw [mem_localNbhd_iff, sub_self, Matrix.weightedNorm_zero]; norm_num
    have himg : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ridgeLeverageCoherence A 1) ''
        localNbhd F 0 1 1 (1 / 6) = {1} := by
      rw [Set.Nonempty.image_const ⟨0, hmem0⟩, hrc]
    rw [glmCoherence_def]
    simp_rw [hM_eq]
    rw [himg, csSup_singleton]
  have hw0_mem : w₀ ∈ localNbhd F 0 1 1 (1 / 6) := by
    rw [mem_localNbhd_iff, sub_zero, hF_quad,
      hessianMatrix_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ)),
      ← sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (by norm_num),
      ← quadNormSq_eq_weightedNorm_sq (Matrix.PosSemidef.one.smul (by norm_num)),
      quadNormSq_smul_left, quadNormSq_one, show ‖w₀‖ = 1 / 24 by simp [w₀]]
    norm_num
  have hP_eq : P₀ = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [P₀]
    rw [hF_quad, hessianMatrix_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ))]
  have hP_pd : P₀.PosDef := hP_eq ▸ (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have happrox : IsSpectralApprox (1 / 6) P₀ (Optimization.hessianMatrix F w₀) := by
    change IsSpectralApprox (1 / 6) P₀ P₀
    rw [isSpectralApprox_iff]
    refine ⟨by norm_num, by norm_num, Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · rw [show P₀ - (1 - 1 / 6 : ℝ) • P₀ = (1 / 6 : ℝ) • P₀ by rw [sub_smul, one_smul]; abel]
      exact hP_pd.posSemidef.smul (by norm_num)
    · rw [show (1 + 1 / 6 : ℝ) • P₀ - P₀ = (1 / 6 : ℝ) • P₀ by rw [add_smul, one_smul]; abel]
      exact hP_pd.posSemidef.smul (by norm_num)
  have hbg : 911 * (1 + (1 : ℝ) * ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
      Real.sqrt (2 / 30000) * Real.sqrt n) * Real.log (784 * (S : ℝ) / (1 / 2)) ≤ n := by
    have hpi_le : Real.pi / (2 * (1 : ℝ)) / Real.sin (Real.pi / (2 * 1)) ≤ 2 := by
      rw [mul_one, Real.sin_pi_div_two, div_one]; linarith [Real.pi_lt_four]
    have hsqrt_le : Real.sqrt (2 / 30000 : ℝ) * Real.sqrt n ≤ 3 / 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; dsimp only [n]
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hexp8 : (1568 : ℝ) ≤ Real.exp 8 := by
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h27 8
      rw [← Real.exp_nat_mul] at hpow
      exact (by norm_num : (1568 : ℝ) ≤ (2.7 : ℝ) ^ 8).trans (by simpa using hpow)
    have hlog_le : Real.log (784 * (S : ℝ) / (1 / 2 : ℝ)) ≤ 8 := by
      rw [hS1]; push_cast
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log (784 * (S : ℝ) / (1 / 2 : ℝ)) := by
      rw [hS1]; push_cast; exact Real.log_nonneg (by norm_num)
    have hprod_le : 1 + (1 : ℝ) * ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
        Real.sqrt (2 / 30000) * Real.sqrt n ≤ 4 := by
      have h23 : ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
          (Real.sqrt (2 / 30000 : ℝ) * Real.sqrt n) ≤ 2 * (3 / 2) :=
        mul_le_mul hpi_le hsqrt_le (by positivity) (by positivity)
      linarith
    have h911 := mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 911))
      hlog_le hlog_nn (by norm_num : (0 : ℝ) ≤ 911 * 4)
    exact h911.trans (by norm_num [n])
  have hres := @cor_sksvrg_fast_glm _ mSpace μ n n 2 hn hn (Function.Embedding.refl (Fin n))
    id hπ A φ (fun _ t ↦ t) (fun _ _ ↦ 1) F _ _ 0 w₀ (fun _ _ ↦ P₀) (fun _ _ ↦ 1) P₀ 1
    1 1 1 60000 1 (2 / 30000) 1 (1 / 6) ε (1 / 2) S one_pos one_pos one_pos (by norm_num)
    le_rfl (by norm_num) (by norm_num [n]) (by norm_num) (by norm_num) hε_pos (by norm_num)
    (by norm_num) (by norm_num [n])
    (fun _ t ↦ by simpa [φ] using ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ))
    (fun _ t ↦ hasDerivAt_id t) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hdecay (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) hHlip_comp hgrad0 hcoh hw0_mem hP_pd happrox rfl
    rfl hbg
  exact ⟨Equiv.Perm (Fin n), mSpace, μ, id, hπ, hres.1, hres.2⟩

/-- **Compiled-source counterexample for `cor:sksvrg_fast_glm`** (`theory.tex:681-686`,
`arXiv:2309.02014`): even for a genuine `ν`-regularized quadratic GLM `F = glmObjective A φ ν`
(`φ i t = (1 / 2) * t ^ 2`, `φ'' = 1`, `ν = 1`, `p = 2`, `n = 2 * k_sc`, `b_g = n`, split-block
`A` with singular-value decay `C = 4 * k_sc`, `β = 1`, `K = 2 / n`,
`w₀ ∈ localNbhd F 0 1 M (1 / 6)`), omitting `F(w₀) - F(w_⋆)` inside the outer iteration count
`S = Nat.ceil (2 * Real.log (1 / ε))` fails with probability `1` for every `ε ∈ (0, 1)` when `w₀`
and `M` are chosen so that `F(w₀) - F(0)` is large enough. -/
theorem corSksvrgFastGlm_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n b_g : ℕ)
        (_ : 0 < n) (_ : 0 < b_g) (e : Fin b_g ↪ Fin n) (π : Ω → Equiv.Perm (Fin n))
        (A : Matrix (Fin n) (Fin 2) ℝ) (φ φ' φ'' : Fin n → ℝ → ℝ)
        (F : EuclideanSpace ℝ (Fin 2) → ℝ)
        (g_comp : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ wStar : EuclideanSpace ℝ (Fin 2))
        (updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ) (ν M B C β K χ_max : ℝ),
        0 < ν ∧ 0 < M ∧ 0 < B ∧ 0 < C ∧ 1 ≤ β ∧ 0 < K ∧ 1 ≤ K * n ∧
          C / ((n : ℝ) * ν) ≤ K * n ∧ IsUniformFintype π μ ∧
          (∀ i t, HasDerivAt (φ i) (φ' i t) t) ∧
          (∀ i t, HasDerivAt (φ' i) (φ'' i t) t) ∧
          (∀ i t, 0 ≤ φ'' i t ∧ φ'' i t ≤ B) ∧
          (∀ j : Fin 2,
            B * (toEuclideanLin A).singularValues j ^ 2 ≤ C * ((j : ℕ) + 1 : ℝ) ^ (-(2 * β))) ∧
          (∀ x, F x = glmObjective A φ ν x) ∧
          (∀ i x, g_comp i x = gradient (fun w ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2) x) ∧
          (∀ x, g_full x = gradient F x) ∧
          (∀ i, PaperLib.Optimization.HasLipschitzHessian M
            (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2)) ∧
          gradient F wStar = 0 ∧
          glmCoherence A φ'' ν (localNbhd F wStar ν M (1 / 6)) ≤ χ_max ∧
          w₀ ∈ localNbhd F wStar ν M (1 / 6) ∧
          (updP 0 w₀).PosDef ∧
          IsSpectralApprox (1 / 6) (updP 0 w₀) (Optimization.hessianMatrix F w₀) ∧
          getLR 0 (updP 0 w₀) = 1 ∧
          let S := Nat.ceil (2 * Real.log (1 / ε))
          let δ : ℝ := 1 / 2
          911 * (1 + χ_max * ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
            Real.sqrt K * Real.sqrt n) * Real.log (784 * (S : ℝ) / δ) ≤ b_g ∧
          let μ_outer : Measure (Fin S → Fin 6 → Ω) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
          μ_outer.real {ωss |
            F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
              (fun s k ↦ permBatch e (π (ωss s k))) (updP 0 w₀) 1) - F wStar ≤ ε} <
            1 - δ := by
  intro ε hε0 hε1
  let S : ℕ := Nat.ceil (2 * Real.log (1 / ε))
  let δ : ℝ := 1 / 2
  let χ_max : ℝ := 2
  let T : ℝ := 911 * (1 + χ_max * 4) * Real.log (784 * (S : ℝ) / δ)
  let k_sc : ℕ := max 1 (Nat.ceil (T ^ 2))
  let n : ℕ := k_sc + k_sc
  have hk_pos : 0 < k_sc := by positivity
  have hn : 0 < n := by omega
  let mSpace : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  let e : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  let A : Matrix (Fin n) (Fin 2) ℝ := fun i j ↦ if (i.val < k_sc ↔ j.val = 0) then 1 else 0
  let φ : Fin n → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * t ^ 2
  let φ' : Fin n → ℝ → ℝ := fun _ t ↦ t
  let φ'' : Fin n → ℝ → ℝ := fun _ _ ↦ 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := glmObjective A φ 1
  let g_comp : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ gradient (fun w ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) x
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ gradient F x
  let P_c : Matrix (Fin 2) (Fin 2) ℝ := (7 / 6 : ℝ) • ((3 / 2 : ℝ) • 1)
  let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ P_c
  let getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ ↦ 1
  let R : ℝ := Real.sqrt (4 * ε) * (7 : ℝ) ^ (6 * S)
  have hR_pos : 0 < R := by positivity
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 R
  let M : ℝ := 1 / (12 * Real.sqrt (3 / 2 : ℝ) * R)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  obtain ⟨hsum_A, _hgram, hsv, _heff, hrc⟩ := split_block_matrix_props k_sc n hk_pos rfl
  have h1lin (v : EuclideanSpace ℝ (Fin 2)) :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
    ext j; simp [Matrix.toEuclideanLin]
  have hF_quad : F = quadraticObj ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
    ext w
    rw [show F w = glmObjective A φ 1 w from rfl, glmObjective_def, glmLoss_def,
      show (∑ i : Fin n, φ i ((A *ᵥ w.ofLp) i)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 by simp only [φ, Finset.mul_sum],
      hsum_A, quadraticObj_def, map_smul, LinearMap.smul_apply, h1lin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
    have hk_ne : (k_sc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hn_eq : (n : ℝ) = 2 * (k_sc : ℝ) := by simp [n, two_mul]
    rw [hn_eq]; field_simp [hk_ne]; ring
  have hF_eq (w : EuclideanSpace ℝ (Fin 2)) : F w = (3 / 4 : ℝ) * ‖w‖ ^ 2 := by
    rw [hF_quad, quadraticObj_def, map_smul, LinearMap.smul_apply, h1lin, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
    ring
  have hdecay : ∀ j : Fin 2, (1 : ℝ) * (toEuclideanLin A).singularValues j ^ 2 ≤
      (4 * (k_sc : ℝ)) * ((j : ℕ) + 1 : ℝ) ^ (-(2 * (1 : ℝ))) := fun j ↦ by
    rw [hsv j]; fin_cases j <;> norm_num <;> linarith [show (0 : ℝ) ≤ k_sc by positivity]
  have hcomp_quad (i : Fin n) :
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        quadraticObj (if i.val < k_sc then diagonal ![2, 1] else diagonal ![1, 2]) 0 0 := by
    ext w
    by_cases hi : i.val < k_sc
    · have hmul : (A *ᵥ w.ofLp) i = w.ofLp 0 := by simp [mulVec, dotProduct, A, hi]
      dsimp only [φ]; rw [hmul]
      simp only [hi, ↓reduceIte, quadraticObj_def, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, mulVec,
        dotProduct, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero, EuclideanSpace.real_norm_sq_eq]
      rw [show (![2, 1] : Fin 2 → ℝ) 0 = 2 from rfl, show (![2, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
      ring
    · have hmul : (A *ᵥ w.ofLp) i = w.ofLp 1 := by simp [mulVec, dotProduct, A, hi]
      dsimp only [φ]; rw [hmul]
      simp only [hi, ↓reduceIte, quadraticObj_def, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, mulVec,
        dotProduct, Fin.sum_univ_two, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, one_ne_zero, EuclideanSpace.real_norm_sq_eq]
      rw [show (![1, 2] : Fin 2 → ℝ) 0 = 1 from rfl, show (![1, 2] : Fin 2 → ℝ) 1 = 2 from rfl]
      ring
  have hg_comp_eq (i : Fin n) (x : EuclideanSpace ℝ (Fin 2)) :
      g_comp i x = gradient (fun w ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) x := rfl
  have hg_full_eq (x : EuclideanSpace ℝ (Fin 2)) : g_full x = gradient F x := rfl
  have hHlip_comp (i : Fin n) : PaperLib.Optimization.HasLipschitzHessian M
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
    rw [hcomp_quad i]
    set Q_i : Matrix (Fin 2) (Fin 2) ℝ :=
      if i.val < k_sc then diagonal ![2, 1] else diagonal ![1, 2]
    have hQ_sym : Q_i.IsSymm := by dsimp only [Q_i]; split_ifs <;> exact isSymm_diagonal _
    have hdiff : Differentiable ℝ (quadraticObj Q_i 0 0) := fun x ↦
      (hasFDerivAt_quadraticObj hQ_sym 0 0 x).differentiableAt
    have hgdiff : Differentiable ℝ (gradient (quadraticObj Q_i 0 0)) := by
      rw [show gradient (quadraticObj Q_i 0 0) = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Q_i x from
        funext fun x ↦ by simp [gradient_quadraticObj hQ_sym]]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Q_i).differentiable
    refine ⟨hM_pos.le, hdiff, hgdiff, fun x y ↦ ?_⟩
    rw [hessianOperator_quadraticObj hQ_sym, hessianOperator_quadraticObj hQ_sym, sub_self,
      norm_zero]
    exact mul_nonneg hM_pos.le (norm_nonneg _)
  have hgrad0 : gradient F 0 = 0 := by
    rw [hF_quad, gradient_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ))]; simp
  have hcoh : glmCoherence A φ'' 1 (localNbhd F 0 1 M (1 / 6)) ≤ χ_max := by
    have hM_eq : diagonal (fun _ : Fin n ↦ Real.sqrt (1 : ℝ)) * A = A := by
      simp only [Real.sqrt_one, Matrix.diagonal_one, Matrix.one_mul]
    have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ localNbhd F 0 1 M (1 / 6) := by
      rw [mem_localNbhd_iff, sub_self, Matrix.weightedNorm_zero]
      exact div_nonneg (by norm_num) (by positivity)
    have himg : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ridgeLeverageCoherence A 1) ''
        localNbhd F 0 1 M (1 / 6) = {1} := by
      rw [Set.Nonempty.image_const ⟨0, hmem0⟩, hrc]
    rw [glmCoherence_def]
    simp_rw [φ'', hM_eq]
    rw [himg, csSup_singleton]; norm_num [χ_max]
  have hw0_mem : w₀ ∈ localNbhd F 0 1 M (1 / 6) := by
    rw [mem_localNbhd_iff, sub_zero, hF_quad,
      hessianMatrix_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ)),
      ← sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (by positivity),
      ← quadNormSq_eq_weightedNorm_sq (Matrix.PosSemidef.one.smul (by norm_num)),
      quadNormSq_smul_left, quadNormSq_one]
    have hnorm : ‖w₀‖ = R := by simp [w₀, Real.norm_of_nonneg hR_pos.le]
    have hrhs : (1 / 6 : ℝ) * (1 : ℝ) ^ ((3 : ℝ) / 2) / (2 * M) = Real.sqrt (3 / 2 : ℝ) * R := by
      dsimp only [M]; field_simp [hR_pos.ne']; norm_num
    rw [hrhs, mul_pow, Real.sq_sqrt (by norm_num), hnorm]
  have hP_pd : P_c.PosDef :=
    ((PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)).smul (by norm_num)
  have happrox : IsSpectralApprox (1 / 6) P_c (Optimization.hessianMatrix F w₀) := by
    rw [hF_quad, hessianMatrix_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ)),
      isSpectralApprox_iff]
    refine ⟨by norm_num, by norm_num, Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · rw [show ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - (1 - 1 / 6 : ℝ) • P_c =
          (1 / 24 : ℝ) • 1 by
        dsimp only [P_c]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [show (1 + 1 / 6 : ℝ) • P_c - ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          (13 / 24 : ℝ) • 1 by
        dsimp only [P_c]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
      exact Matrix.PosSemidef.one.smul (by norm_num)
  have hK_pos : 0 < (2 / (n : ℝ)) := by positivity
  have hKn1 : 1 ≤ (2 / (n : ℝ)) * n := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_mul_cancel₀ _ hn_ne]; norm_num
  have hratio : (4 * (k_sc : ℝ)) / ((n : ℝ) * 1) ≤ (2 / (n : ℝ)) * n := by
    have hk_ne : (k_sc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hn_eq : (n : ℝ) = 2 * (k_sc : ℝ) := by simp [n, two_mul]
    rw [hn_eq]; field_simp [hk_ne]; norm_num
  have hbg : 911 * (1 + χ_max * ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
      Real.sqrt (2 / (n : ℝ)) * Real.sqrt n) * Real.log (784 * (S : ℝ) / δ) ≤ n := by
    have hpi_le : Real.pi / (2 * (1 : ℝ)) / Real.sin (Real.pi / (2 * 1)) ≤ 2 := by
      rw [mul_one, Real.sin_pi_div_two, div_one]; linarith [Real.pi_lt_four]
    have hS1 : 1 ≤ S :=
      Nat.ceil_pos.mpr (mul_pos zero_lt_two (Real.log_pos ((one_lt_div hε0).mpr hε1)))
    have hlog_nn : 0 ≤ Real.log (784 * (S : ℝ) / δ) := by
      have : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS1
      exact Real.log_nonneg (by dsimp only [δ]; linarith)
    have hT_nn : 0 ≤ T := mul_nonneg (by norm_num [χ_max]) hlog_nn
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsqrt_eq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt n = Real.sqrt 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn_ne]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpi_sqrt_le : ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
        Real.sqrt (2 / (n : ℝ)) * Real.sqrt n ≤ 4 := by
      rw [mul_assoc, hsqrt_eq]
      exact (mul_le_mul hpi_le hsqrt2_le (Real.sqrt_nonneg _) (by positivity)).trans (by norm_num)
    have hLHS_le_T : 911 * (1 + χ_max * ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
        Real.sqrt (2 / (n : ℝ)) * Real.sqrt n) * Real.log (784 * (S : ℝ) / δ) ≤ T := by
      dsimp only [T]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hlog_nn
      have hmul : χ_max * ((Real.pi / (2 * 1)) / Real.sin (Real.pi / (2 * 1))) *
          Real.sqrt (2 / (n : ℝ)) * Real.sqrt n ≤ χ_max * 4 := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpi_sqrt_le (by norm_num [χ_max])
      linarith
    have hk_ge : T ^ 2 ≤ (k_sc : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hT_le_n : T ≤ (n : ℝ) := by
      rcases le_or_gt (1 : ℝ) T with h1 | h1
      · calc T = T * 1 := (mul_one T).symm
          _ ≤ T * T := mul_le_mul_of_nonneg_left h1 hT_nn
          _ = T ^ 2 := (sq T).symm
          _ ≤ (k_sc : ℝ) := hk_ge
          _ ≤ (n : ℝ) := by exact_mod_cast (by omega : k_sc ≤ n)
      · exact h1.le.trans (by linarith)
    exact hLHS_le_T.trans hT_le_n
  have hg_batch (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin 2)) :
      minibatchGrad g_comp (permBatch e σ) x = g_full x := by
    have huniv : permBatch e σ = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [card_permBatch]; simp
    rw [huniv, minibatchGrad_def, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]
    have hgrad_sum : gradient F x = (n : ℝ)⁻¹ • ∑ i : Fin n, g_comp i x := by
      have hd_i (i : Fin n) : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin 2) ↦ φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2)
          (innerSL ℝ (g_comp i x)) x := by
        rw [hg_comp_eq, hcomp_quad i, gradient_quadraticObj]
        · exact hasFDerivAt_quadraticObj (by split_ifs <;> exact isSymm_diagonal _) 0 0 x
        · split_ifs <;> exact isSymm_diagonal _
      have hF_avg : F = fun w ↦ (n : ℝ)⁻¹ *
          ∑ i : Fin n, (φ i ((A *ᵥ w.ofLp) i) + (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
        ext w
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [show F w = glmObjective A φ 1 w from rfl, glmObjective_def, glmLoss_def,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      have hd_F : HasFDerivAt F (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, g_comp i x)) x := by
        rw [hF_avg]
        exact ((HasFDerivAt.fun_sum fun i _ ↦ hd_i i).const_mul (n : ℝ)⁻¹).congr_fderiv
          (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
      exact (hasGradientAt_iff_hasFDerivAt.2 (hd_F.congr_fderiv (by ext v; simp))).gradient
    exact hgrad_sum.symm
  have hF_grad (x : EuclideanSpace ℝ (Fin 2)) : g_full x = (3 / 2 : ℝ) • x := by
    rw [hg_full_eq, hF_quad, gradient_quadraticObj (Matrix.isSymm_one.smul (3 / 2 : ℝ))]
    ext j; simp [Matrix.toEuclideanLin]
  have hPinv_grad (x : EuclideanSpace ℝ (Fin 2)) :
      P_c⁻¹.toEuclideanLin (g_full x) = (6 / 7 : ℝ) • x := by
    have hPinv : P_c⁻¹ = ((6 / 7 : ℝ) * (2 / 3 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp [P_c, Matrix.mul_apply] <;> norm_num
    rw [hPinv, hF_grad]
    ext j; simp [Matrix.toEuclideanLin]; ring
  have hne_evt : ∀ ωss : Fin S → Fin 6 → Equiv.Perm (Fin n),
      ε < F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1) - F 0 := by
    have hinner_eq (U : Set ℕ) (s : ℕ) (wHat : EuclideanSpace ℝ (Fin 2))
        (B : Fin 6 → Finset (Fin n)) (hB_univ : ∀ j, B j = Finset.univ) (k : ℕ) :
        let st := sketchySVRGInnerStateSeq U updP getLR g_comp 6 s g_full wHat B P_c 1 k
        st.w = (1 / 7 : ℝ) ^ (min k 6) • wHat ∧ st.precond = P_c ∧ st.η = 1 := by
      induction k with
      | zero => rw [sketchySVRGInnerStateSeq_zero]; exact ⟨by simp, rfl, rfl⟩
      | succ j ih =>
        obtain ⟨ih_w, ih_P, ih_η⟩ := ih
        by_cases hj : j < 6
        · rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj, sketchySVRGInnerStep_eq]
          simp only [ih_P, ih_η, ih_w]
          have hP' : (@ite _ (6 * s + j ∈ U) (Classical.propDecidable _) P_c P_c) = P_c := by
            split_ifs <;> rfl
          have hη' : (@ite _ (6 * s + j ∈ U) (Classical.propDecidable _) (1 : ℝ) 1) = 1 := by
            split_ifs <;> rfl
          have hsv : svrgGradEst g_comp (fun _ ↦ g_full wHat) (B ⟨j, hj⟩)
              ((1 / 7 : ℝ) ^ min j 6 • wHat) wHat =
              g_full ((1 / 7 : ℝ) ^ min j 6 • wHat) := by
            have heq_univ (x : EuclideanSpace ℝ (Fin 2)) :
                minibatchGrad g_comp (B ⟨j, hj⟩) x = g_full x := by
              have hperm1 : permBatch e (1 : Equiv.Perm (Fin n)) = Finset.univ := by
                apply Finset.eq_univ_of_card; rw [card_permBatch]; simp
              rw [hB_univ ⟨j, hj⟩, ← hperm1]
              exact hg_batch 1 x
            rw [svrgGradEst_def, heq_univ, heq_univ]; abel
          rw [hP', hη', hsv, one_smul, hPinv_grad,
            show min (j + 1) 6 = min j 6 + 1 by omega, pow_succ']
          refine ⟨?_, rfl, rfl⟩
          calc ((1 / 7 : ℝ) ^ min j 6) • wHat -
                (6 / 7 : ℝ) • (((1 / 7 : ℝ) ^ min j 6) • wHat)
              = (1 - 6 / 7 : ℝ) • (((1 / 7 : ℝ) ^ min j 6) • wHat) := by
                rw [sub_smul, one_smul]
            _ = ((1 / 7 : ℝ) * (1 / 7 : ℝ) ^ min j 6) • wHat := by rw [smul_smul]; norm_num
        · rw [sketchySVRGInnerStateSeq_succ_of_ge _ _ _ _ _ _ _ _ _ _ _ hj,
            show min (j + 1) 6 = min j 6 by omega]
          exact ⟨ih_w, ih_P, ih_η⟩
    have hmulti_eq (s : ℕ) (hs : s ≤ S) (B : Fin S → Fin 6 → Finset (Fin n))
        (hB_univ : ∀ s' k', B s' k' = Finset.univ) :
        let st := sketchySVRGMultiEpochStateSeq ({0} : Set ℕ) updP getLR g_comp g_full 6 S
          w₀ B P_c 1 s
        st.w = (1 / 7 : ℝ) ^ (6 * s) • w₀ ∧ st.precond = P_c ∧ st.η = 1 := by
      induction s with
      | zero => simp [sketchySVRGMultiEpochStateSeq_zero]
      | succ j ih =>
        have hj : j < S := Nat.lt_of_succ_le hs
        obtain ⟨ih_w, ih_P, ih_η⟩ := ih hj.le
        rw [sketchySVRGMultiEpochStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj]
        dsimp only
        rw [ih_w, ih_P, ih_η]
        have hseq := hinner_eq ({0} : Set ℕ) j ((1 / 7 : ℝ) ^ (6 * j) • w₀)
          (B ⟨j, hj⟩) (hB_univ ⟨j, hj⟩) 6
        refine ⟨?_, hseq.2.1, hseq.2.2⟩
        rw [hseq.1, show min 6 6 = 6 by decide, smul_smul, ← pow_add,
          show 6 + 6 * j = 6 * (j + 1) by ring]
    intro ωss
    have hB_univ : ∀ s' k', permBatch e (id (ωss s' k')) = Finset.univ := fun s' k' ↦ by
      apply Finset.eq_univ_of_card; rw [card_permBatch]; simp
    have hm := hmulti_eq S le_rfl (fun s k ↦ permBatch e (id (ωss s k))) hB_univ
    have hw_out : sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1 = (1 / 7 : ℝ) ^ (6 * S) • w₀ :=
      hm.1
    rw [hw_out, hF_eq, hF_eq, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity),
      show ‖w₀‖ = R by simp [w₀, Real.norm_of_nonneg hR_pos.le]]
    have hprod : (1 / 7 : ℝ) ^ (6 * S) * R = Real.sqrt (4 * ε) := by
      dsimp only [R]; rw [← mul_assoc, mul_comm ((1 / 7 : ℝ) ^ (6 * S)), mul_assoc, ← mul_pow]
      norm_num
    rw [mul_pow, ← mul_pow, hprod, Real.sq_sqrt (by linarith)]; linarith
  have hempty : {ωss : Fin S → Fin 6 → Equiv.Perm (Fin n) |
      F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (id (ωss s k))) (updP 0 w₀) 1) - F 0 ≤ ε} = ∅ := by
    ext ωss; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hne_evt ωss
  refine ⟨Equiv.Perm (Fin n), mSpace, μ, n, n, hn, hn, e, id, A, φ, φ', φ'', F,
    g_comp, g_full, w₀, 0, updP, getLR, 1, M, 1, 4 * (k_sc : ℝ), 1, 2 / (n : ℝ), χ_max,
    one_pos, hM_pos, one_pos, by positivity, le_rfl, hK_pos, hKn1, hratio, hπ,
    fun _ t ↦ by simpa [φ] using ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ),
    fun _ t ↦ hasDerivAt_id t, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, hdecay, fun _ ↦ rfl,
    hg_comp_eq, hg_full_eq, hHlip_comp, hgrad0, hcoh, hw0_mem, hP_pd, happrox, rfl, hbg, ?_⟩
  dsimp only
  rw [hempty, measureReal_empty]
  norm_num [δ]

end ErratumAndWitness

end Papers.arxiv_2309_02014

end
