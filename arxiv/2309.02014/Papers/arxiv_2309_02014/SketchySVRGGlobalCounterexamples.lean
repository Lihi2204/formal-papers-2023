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

public import Papers.arxiv_2309_02014.SketchySVRGGlobal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global SketchySVRG Erratum Counterexamples and `Fin 2` Witness

Compiled-source erratum counterexamples and the concrete `Fin 2` non-vacuity witness for
global SketchySVRG (`SketchySVRGGlobal.lean`, `arXiv:2309.02014`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Omitted initial suboptimality factor (`thm:conv_SketchySVRG` & ridge corollary)**:
  `thmConvSketchySVRG_counterexample` (`m = 57`), `convSketchySVRGQuadratic_counterexample`
  (`m = 144`).
* **Concrete `Fin 2` witness**: `exists_sketchy_svrg_global_witness_fin_two`.

See `SketchySVRGGlobalMidEpochCounterexamples.lean` for the mid-epoch preconditioner update
counterexamples (`U = Set.univ`).
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Shared Quadratic Helpers and Omitted-Suboptimality Counterexamples -/

section InitialSuboptimalityCounterexamples

private lemma global_innerSeq_zero {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ 0 =
      { w := wHat, precond := P₀, η := η₀ } := rfl

private lemma global_innerSeq_succ {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) (k : ℕ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ (k + 1) =
      let prev := sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k
      if hk : k < m then
        let P' := @ite _ (m * s + k ∈ U) (Classical.propDecidable _)
          (updP (m * s + k) prev.w) prev.precond
        let η' := @ite _ (m * s + k ∈ U) (Classical.propDecidable _)
          (getLR (m * s + k) P') prev.η
        { w := prev.w - η' • P'⁻¹.toEuclideanLin
            (svrgGradEst gF (fun _ ↦ gFull wHat) (B ⟨k, hk⟩) prev.w wHat),
          precond := P', η := η' }
      else prev := rfl

private lemma innerStep_precond_const {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (P₀ : Matrix (Fin p) (Fin p) ℝ) (η : ℝ)
    (hU : ∀ k, k ∉ U) (hP₀ : P₀.PosDef)
    (B : Fin m → Finset (Fin n))
    (hg_batch : ∀ (k : Fin m) (x : EuclideanSpace ℝ (Fin p)),
      minibatchGrad g (B k) x = P₀.toEuclideanLin x)
    (hg_full : ∀ x : EuclideanSpace ℝ (Fin p), g_full x = P₀.toEuclideanLin x) (k : ℕ) :
    ∀ w₀ : EuclideanSpace ℝ (Fin p),
      (sketchySVRGInnerStateSeq U updP getLR g m s g_full w₀ B P₀ η k).w =
        (1 - η) ^ (min k m) • w₀ ∧
      (sketchySVRGInnerStateSeq U updP getLR g m s g_full w₀ B P₀ η k).precond = P₀ ∧
      (sketchySVRGInnerStateSeq U updP getLR g m s g_full w₀ B P₀ η k).η = η := by
  intro w₀
  induction k with
  | zero =>
    rw [global_innerSeq_zero]
    exact ⟨by simp, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih_w, ih_P, ih_η⟩ := ih
    rw [global_innerSeq_succ]
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte]
      simp only [hU (m * s + k), ↓reduceIte, ih_P, ih_η, ih_w]
      have hsv : svrgGradEst g (fun _ ↦ g_full w₀) (B ⟨k, hk⟩)
          ((1 - η) ^ (min k m) • w₀) w₀ = P₀.toEuclideanLin ((1 - η) ^ (min k m) • w₀) := by
        rw [svrgGradEst_def, hg_batch, hg_batch, hg_full]; abel
      have hP_cancel (v : EuclideanSpace ℝ (Fin p)) :
          P₀⁻¹.toEuclideanLin (P₀.toEuclideanLin v) = v := by
        ext j
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit),
          Matrix.one_mulVec]
      rw [hsv, hP_cancel, show min (k + 1) m = min k m + 1 by omega, pow_succ', mul_smul]
      exact ⟨by rw [sub_smul, one_smul], trivial, trivial⟩
    · simp only [hk, ↓reduceDIte, show min (k + 1) m = min k m by omega]
      exact ⟨ih_w, ih_P, ih_η⟩

private lemma isUniformFintype_pi_counter {ι α Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω] {π : Ω → α} {μ : Measure Ω}
    (hπ : IsUniformFintype π μ) :
    IsUniformFintype (fun (ωs : ι → Ω) (i : ι) ↦ π (ωs i)) (Measure.pi fun _ : ι ↦ μ) := by
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  refine isUniformFintype_iff.mpr ⟨fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    have hpre : (fun (ωs : ι → Ω) i ↦ π (ωs i)) ⁻¹' {f} =
        Set.univ.pi fun i : ι ↦ π ⁻¹' {f i} := by ext ωs; simp [funext_iff]
  · rw [hpre]; exact MeasurableSet.univ_pi fun i ↦ hπ.measurable_preimage_singleton (f i)
  · rw [hpre, Measure.pi_pi]
    simp_rw [hπ.measure_preimage_singleton, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]

private lemma const_precond_expectation_lb {n p m : ℕ} [Nonempty (EpochSample n m)]
    {ε η : ℝ} (hε0 : 0 < ε)
    (e : Fin n ↪ Fin n) (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (hP₀ : P₀.PosDef)
    (hg_batch : ∀ (s : EpochSample n m) (j : Fin m) (x : EuclideanSpace ℝ (Fin p)),
      minibatchGrad g (permBatch e (s.1 j)) x = P₀.toEuclideanLin x)
    (hg_full : ∀ x : EuclideanSpace ℝ (Fin p), g_full x = P₀.toEuclideanLin x)
    (F : EuclideanSpace ℝ (Fin p) → ℝ) (w₀ : EuclideanSpace ℝ (Fin p))
    (hF_step : ∀ k : ℕ, k ≤ m * Nat.ceil (10 * Real.log (1 / ε)) →
      2 * ε ≤ F ((1 - η) ^ k • w₀) - F 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample n m),
      IsUniformFintype π μ ∧
      let S := Nat.ceil (10 * Real.log (1 / ε))
      let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
      ε < ∫ ωs, F ((sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full
        e { w := w₀, precond := P₀, η := η } S (fun s ↦ π (ωs s))).w) ∂μ_S - F 0 := by
  let mSpace : MeasurableSpace (EpochSample n m) := ⊤
  let mSing : MeasurableSingletonClass (EpochSample n m) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  let S : ℕ := Nat.ceil (10 * Real.log (1 / ε))
  have hstep_pt : ∀ (k : ℕ) (traj : Fin k → EpochSample n m),
      (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
          { w := w₀, precond := P₀, η := η } k traj).precond = P₀ ∧
        (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
          { w := w₀, precond := P₀, η := η } k traj).η = η ∧
        ∃ m_k : ℕ, m_k ≤ m * k ∧
          (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
            { w := w₀, precond := P₀, η := η } k traj).w = (1 - η) ^ m_k • w₀ := by
    intro k traj
    induction k with
    | zero => exact ⟨rfl, rfl, 0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨ih_P, ih_η, m_k, hm_le, ih_w⟩ := ih (Fin.init traj)
      set prev := sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
        { w := w₀, precond := P₀, η := η } k (Fin.init traj)
      have hseq := innerStep_precond_const ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g g_full m k P₀ η
        (fun _ ↦ Set.notMem_empty _) hP₀
        (fun j ↦ permBatch e ((traj (Fin.last k)).1 j)) (hg_batch (traj (Fin.last k))) hg_full
      let idx := (traj (Fin.last k)).2.val
      obtain ⟨h_w, _, _⟩ := hseq idx prev.w
      obtain ⟨_, h_P, h_η⟩ := hseq m prev.w
      have hP_goal : (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
          { w := w₀, precond := P₀, η := η } (k + 1) traj).precond = P₀ := by
        rw [sketchySVRGMultiEpochOptionII_succ, sketchySVRGOneEpochOptionII_precond]
        change (sketchySVRGInnerStateSeq ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m k g_full prev.w
          (fun j ↦ permBatch e ((traj (Fin.last k)).1 j)) prev.precond prev.η m).precond = P₀
        rw [ih_P, ih_η, h_P]
      have hη_goal : (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
          { w := w₀, precond := P₀, η := η } (k + 1) traj).η = η := by
        rw [sketchySVRGMultiEpochOptionII_succ, sketchySVRGOneEpochOptionII_η]
        change (sketchySVRGInnerStateSeq ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m k g_full prev.w
          (fun j ↦ permBatch e ((traj (Fin.last k)).1 j)) prev.precond prev.η m).η = η
        rw [ih_P, ih_η, h_η]
      have hw_goal : (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
          { w := w₀, precond := P₀, η := η } (k + 1) traj).w =
          (1 - η) ^ (m_k + min idx m) • w₀ := by
        rw [sketchySVRGMultiEpochOptionII_succ, sketchySVRGOneEpochOptionII_w]
        change (sketchySVRGInnerStateSeq ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m k g_full prev.w
          (fun j ↦ permBatch e ((traj (Fin.last k)).1 j)) prev.precond prev.η idx).w = _
        rw [ih_P, ih_η, h_w, ih_w, ← mul_smul, ← pow_add, add_comm]
      have hm_succ : m_k + min idx m ≤ m * (k + 1) := by
        have hmin : min idx m ≤ m := Nat.min_le_right idx m
        have hmul : m * (k + 1) = m * k + m := by ring
        linarith
      exact ⟨hP_goal, hη_goal, m_k + min idx m, hm_succ, hw_goal⟩
  have hlow (traj : Fin S → EpochSample n m) :
      2 * ε ≤ F ((sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
        { w := w₀, precond := P₀, η := η } S traj).w) - F 0 := by
    obtain ⟨_, _, m_S, hm_le, hw_eq⟩ := hstep_pt S traj
    rw [hw_eq]
    exact hF_step m_S hm_le
  have hprob : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hpi_S := @isUniformFintype_pi_counter (Fin S) (EpochSample n m) (EpochSample n m)
    _ _ _ _ mSpace id μ hπ
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin S ↦ μ) := inferInstance
  let fn : (Fin S → EpochSample n m) → ℝ := fun traj ↦
    F ((sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full e
      { w := w₀, precond := P₀, η := η } S traj).w)
  have hint1 : Integrable fn (Measure.pi fun _ : Fin S ↦ μ) := hpi_S.integrable_comp fn
  have hconst_int : 2 * ε ≤ ∫ ωs, (fn ωs - F 0) ∂(Measure.pi fun _ : Fin S ↦ μ) := by
    have him := integral_mono (integrable_const (2 * ε)) (hint1.sub (integrable_const (F 0)))
      (fun ωs ↦ hlow ωs)
    rwa [integral_const, probReal_univ, one_smul] at him
  have hsub_int : ∫ ωs, (fn ωs - F 0) ∂(Measure.pi fun _ : Fin S ↦ μ) =
      ∫ ωs, fn ωs ∂(Measure.pi fun _ : Fin S ↦ μ) - F 0 := by
    rw [integral_sub hint1 (integrable_const (F 0)), integral_const, probReal_univ, one_smul]
  refine ⟨EpochSample n m, mSpace, μ, id, hπ, ?_⟩
  dsimp only
  change ε < ∫ ωs, fn ωs ∂(Measure.pi fun _ : Fin S ↦ μ) - F 0
  rw [← hsub_int]
  linarith

private lemma ridge_comp_eq_quad {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (ν : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2 =
      quadraticObj (vecMulVec (A i) (A i) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(y i) • WithLp.toLp 2 (A i)) ((1 / 2 : ℝ) * y i ^ 2) w := by
  have h1 : quadNormSq (vecMulVec (A i) (A i)) w = ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct]
    have hmul : vecMulVec (A i) (A i) *ᵥ w.ofLp = (A i ⬝ᵥ w.ofLp) • A i := by
      ext j
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm w.ofLp (A i), ← sq]; rfl
  have h2 : ⟪-(y i) • WithLp.toLp 2 (A i), w⟫_ℝ = -(y i * (A *ᵥ w.ofLp) i) := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [mulVec, dotProduct, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_one, h1, h2]; ring

private lemma ridge_full_eq_quad {n p : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (ν : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2) =
      quadraticObj ((n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) ((2 * (n : ℝ))⁻¹ * (y ⬝ᵥ y)) w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : quadNormSq (Aᵀ * A) w = ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, mulVec, sq]
  have h2 : ⟪-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y), w⟫_ℝ =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_mulVec, vecMul_transpose, neg_mul]
    simp [dotProduct, mulVec, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_smul_left, quadNormSq_one, h1, h2]
  simp only [sub_sq, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, dotProduct]
  have h2sum : ∑ i : Fin n, 2 * (A *ᵥ w.ofLp) i * y i =
      2 * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hysq : ∑ i : Fin n, y i * y i = ∑ i : Fin n, y i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
  rw [h2sum, hysq]; field_simp [hn_ne]; ring

/-- **Compiled-source counterexample for `thm:conv_SketchySVRG`** (`theory.tex:595-604`,
compiled `\preprintfalse` revision of `arXiv:2309.02014`): for `n = 2, b_g = 2, ζ = 1 / 2`,
`q̄ = weightedQuadRegRatio 2 2 1 1 1 1 (1 / 2) = 3 / 2`, and
`m = ⌈19 q̄ / (1 - ζ)⌉ = 57`, omitting `F(w₀) - F(wStar)` from `s = 10 log(1 / ε)` fails for
every `ε ∈ (0, 1)` when `‖w₀‖` is sufficiently large. -/
theorem thmConvSketchySVRG_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample 2 57)
        (e : Fin 2 ↪ Fin 2) (F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (F : EuclideanSpace ℝ (Fin 2) → ℝ)
        (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ wStar : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
        IsUniformFintype π μ ∧ P₀.PosDef ∧
          IsSpectralApprox (1 / 2) P₀ (Optimization.hessianMatrix F w₀) ∧
          (∀ x, F x = (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i x) ∧
          (∀ i x, g i x = gradient (F_comp i) x) ∧
          (∀ x, g_full x = gradient F x) ∧
          (∀ i, StrongConvexOn Set.univ 1 (F_comp i)) ∧
          IsQuadRegular F Set.univ 1 1 ∧
          (∀ i, IsUpperQuadRegular (F_comp i) Set.univ 1) ∧
          hessianDissim F_comp Set.univ ≤ 1 ∧
          IsMinOn F Set.univ wStar ∧
          57 = Nat.ceil (19 / (1 - (1 / 2 : ℝ)) * weightedQuadRegRatio 2 2 1 1 1 1 (1 / 2)) ∧
          let L_P := precondSmoothConst 2 2 1 1 1 (1 / 2)
          let η := 1 / (8 * L_P)
          let S := Nat.ceil (10 * Real.log (1 / ε))
          let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
          ε < ∫ ωs, F ((sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g 57 g_full
            e { w := w₀, precond := P₀, η := η } S (fun s ↦ π (ωs s))).w) ∂μ_S - F wStar := by
  intro ε hε0 _
  let e : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ w ↦ quadraticObj 1 0 0 w
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L_P : ℝ := precondSmoothConst 2 2 1 1 1 (1 / 2)
  let η : ℝ := 1 / (8 * L_P)
  let S : ℕ := Nat.ceil (10 * Real.log (1 / ε))
  have hL_eq : L_P = 3 / 2 := by norm_num [L_P, precondSmoothConst_def]
  have hη_eq : η = 1 / 12 := by dsimp only [η]; rw [hL_eq]; norm_num
  have h1mη : 1 - η = 11 / 12 := by rw [hη_eq]; norm_num
  have hm_eq :
      57 = Nat.ceil (19 / (1 - (1 / 2 : ℝ)) * weightedQuadRegRatio 2 2 1 1 1 1 (1 / 2)) := by
    have hval : 19 / (1 - (1 / 2 : ℝ)) * weightedQuadRegRatio 2 2 1 1 1 1 (1 / 2) = (57 : ℕ) := by
      norm_num [weightedQuadRegRatio_def, precondSmoothConst_def]
    rw [hval, Nat.ceil_natCast]
  let R : ℝ := Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (57 * S)
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 R
  have hF_comp_eq (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
      F_comp i w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    simp [F_comp, quadraticObj_def]
  have hF_eq (w : EuclideanSpace ℝ (Fin 2)) : F w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    simp [F, hF_comp_eq]
  have hF_obj : F = quadraticObj 1 0 0 := funext fun w ↦ by
    rw [hF_eq, ← hF_comp_eq 0]
  have hH_eq : Optimization.hessianMatrix F w₀ = P₀ := by
    rw [hF_obj]; exact hessianMatrix_quadraticObj Matrix.isSymm_one 0 0 w₀
  have happrox : IsSpectralApprox (1 / 2) P₀ (Optimization.hessianMatrix F w₀) := by
    rw [hH_eq, isSpectralApprox_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - 1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 by
        rw [sub_smul, one_smul]; abel]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [show (1 + 1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (1 / 2 : ℝ) • 1 by
        rw [add_smul, one_smul]; abel]
      exact Matrix.PosSemidef.one.smul (by norm_num)
  have hg_link : ∀ i x, g i x = gradient (F_comp i) x := fun _ x ↦ by
    dsimp only [g, F_comp]; rw [gradient_quadraticObj Matrix.isSymm_one, add_zero]
  have hg_full_link : ∀ x, g_full x = gradient F x := fun x ↦ by
    dsimp only [g_full]; rw [hF_obj, gradient_quadraticObj Matrix.isSymm_one, add_zero]
  have hqr_id : IsQuadRegular (quadraticObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) Set.univ 1 1 :=
    (isQuadRegular_quadratic PosDef.one 0 0).1
  have hsc_comp : ∀ i, StrongConvexOn Set.univ 1 (F_comp i) := fun _ ↦ by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hF_comp_eq]
    exact le_of_eq (by ring)
  have hdiss : hessianDissim F_comp Set.univ ≤ 1 := by
    have hf_diff (i : Fin 2) : Differentiable ℝ (F_comp i) := fun x ↦
      (hasFDerivAt_quadraticObj Matrix.isSymm_one 0 0 x).differentiableAt
    have hg_diff (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
        DifferentiableAt ℝ (gradient (F_comp i)) w := by
      rw [show gradient (F_comp i) = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) x from
        funext fun x ↦ by simp [F_comp, gradient_quadraticObj Matrix.isSymm_one]]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).differentiableAt
    have hH_comp (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
        Optimization.hessianMatrix (F_comp i) w = 1 :=
      hessianMatrix_quadraticObj Matrix.isSymm_one 0 0 w
    rw [hessianDissim_def]
    refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨w, _, rfl⟩
    rw [hessianDissimAt_eq_matrixDissim F_comp hf_diff (fun i ↦ hg_diff i w)]
    have h1 := matrixDissim_le_one_add_div (n := 2) (p := 2)
      (H_comp := fun i ↦ Optimization.hessianMatrix (F_comp i) w) (ν := 1) (L_max := 0)
      (by decide) zero_lt_one le_rfl (fun i ↦ by rw [hH_comp i w]; exact Matrix.isSymm_one)
      (by
        have havg : ((2 : ℝ)⁻¹ • ∑ i : Fin 2, Optimization.hessianMatrix (F_comp i) w) = 1 := by
          simp only [hH_comp, Fin.sum_univ_two, ← two_smul ℝ, smul_smul]
          norm_num
        rw [one_smul]
        exact havg.ge)
      (fun i ↦ by simp [hH_comp])
    linarith
  have hg_batch (s : EpochSample 2 57) (j : Fin 57) (x : EuclideanSpace ℝ (Fin 2)) :
      minibatchGrad g (permBatch e (s.1 j)) x = P₀.toEuclideanLin x := by
    have hB : (permBatch e (s.1 j)).Nonempty :=
      ⟨e ((s.1 j) 0), mem_permBatch_iff.mpr ⟨0, rfl⟩⟩
    have hcard : ((permBatch e (s.1 j)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
    rw [minibatchGrad_def, miniBatchAvg_def]
    simp only [g, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul, P₀]
  have hF_step (k : ℕ) (hk : k ≤ 57 * S) : 2 * ε ≤ F ((1 - η) ^ k • w₀) - F 0 := by
    rw [hF_eq, hF_eq, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by rw [h1mη]; positivity) _),
      show ‖w₀‖ = R by simp [w₀, Real.norm_of_nonneg (by positivity : 0 ≤ R)]]
    have hpow_ge : (11 / 12 : ℝ) ^ (57 * S) ≤ (11 / 12 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hprod_ge : Real.sqrt (4 * ε) ≤ (11 / 12 : ℝ) ^ k * R := by
      have hid : (11 / 12 : ℝ) ^ (57 * S) * (12 / 11 : ℝ) ^ (57 * S) = 1 := by
        rw [← mul_pow]; norm_num
      dsimp only [R]
      calc Real.sqrt (4 * ε)
          = (11 / 12 : ℝ) ^ (57 * S) * (Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (57 * S)) := by
            rw [mul_left_comm, hid, mul_one]
        _ ≤ (11 / 12 : ℝ) ^ k * (Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (57 * S)) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    rw [h1mη, mul_pow]
    have hsq : 4 * ε ≤ ((11 / 12 : ℝ) ^ k * R) ^ 2 := by
      simpa only [Real.sq_sqrt (by linarith : 0 ≤ 4 * ε)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg (4 * ε)) hprod_ge 2
    nlinarith
  obtain ⟨Ω, mSpace, μ, π, hπ, hlt⟩ := const_precond_expectation_lb (η := η) hε0
    e g g_full P₀ PosDef.one hg_batch (fun _ ↦ rfl) F w₀ hF_step
  refine ⟨Ω, mSpace, μ, π, e, F_comp, F, g, g_full, w₀, 0, P₀, hπ,
    PosDef.one, happrox, fun _ ↦ rfl, hg_link, hg_full_link, hsc_comp,
    hF_obj ▸ hqr_id, fun _ ↦ hqr_id.2, hdiss,
    fun x _ ↦ by change F 0 ≤ F x; rw [hF_eq, hF_eq]; simp, hm_eq, ?_⟩
  simpa [F, F_comp, quadraticObj_def, L_P, η, S] using hlt

/-- **Compiled-source counterexample for the fast ridge regression corollary**
(`theory.tex:635-643`, compiled `\preprintfalse` revision of `arXiv:2309.02014`): on
`A = diag(1, 0) : Matrix (Fin 2) (Fin 2) ℝ` with `y = 0, ν = 1 / 2, ζ = 1 / 2`, where
`b_g = min 2 ⌈1 + χ^{1/2}(A) d_eff^{1/2}(A)⌉ = 2` and `m = ⌈48 (1 + ζ) / (1 - ζ)⌉ = 144`, omitting
`F(w₀) - F(wStar)` from `s = 10 log(1 / ε)` fails for every `ε ∈ (0, 1)`. -/
theorem convSketchySVRGQuadratic_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample 2 144)
        (e : Fin 2 ↪ Fin 2)
        (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
        let y : Fin 2 → ℝ := 0
        let ν : ℝ := 1 / 2
        let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
          (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2
        let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w
        let τ_star : ℝ := 1 + ridgeLeverageCoherence A ν * effectiveDim A ν
        let L_P : ℝ := precondSmoothConst 2 2 1 1 τ_star (1 / 2)
        let η : ℝ := 1 / (8 * L_P)
        let S : ℕ := Nat.ceil (10 * Real.log (1 / ε))
        let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
        IsUniformFintype π μ ∧ P₀.PosDef ∧
          IsSpectralApprox (1 / 2) P₀ (Optimization.hessianMatrix F w₀) ∧
          (∀ i x, g i x = gradient (F_comp i) x) ∧
          (∀ x, g_full x = gradient F x) ∧
          IsMinOn F Set.univ 0 ∧
          2 = min 2 (Nat.ceil τ_star) ∧
          144 = Nat.ceil (48 * (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ∧
          ε < ∫ ωs, F ((sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g 144 g_full
            e { w := w₀, precond := P₀, η := η } S (fun s ↦ π (ωs s))).w) ∂μ_S - F 0 := by
  intro ε hε0 _
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let y : Fin 2 → ℝ := 0
  let ν : ℝ := 1 / 2
  let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
    (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
  let τ_star : ℝ := 1 + ridgeLeverageCoherence A ν * effectiveDim A ν
  let L_P : ℝ := precondSmoothConst 2 2 1 1 τ_star (1 / 2)
  let η : ℝ := 1 / (8 * L_P)
  let S : ℕ := Nat.ceil (10 * Real.log (1 / ε))
  let e : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ gradient (F_comp i) x
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ gradient F x
  have hP₀_pd : P₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_eq : (Aᵀ * A + (((2 : ℕ) : ℝ) * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, ν]; norm_num
  have hMinv : (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.diagonal ![1 / 2, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : ridgeLeverageScore A ν 0 = 1 / 2 := by
    rw [ridgeLeverageScore_eq_inv (by decide) (by norm_num [ν]), hM_eq, hMinv]
    simp [A, mulVec, dotProduct]
  have h1 : ridgeLeverageScore A ν 1 = 0 := by
    rw [ridgeLeverageScore_eq_inv (by decide) (by norm_num [ν]), hM_eq, hMinv]
    simp [A, mulVec, dotProduct]
  have heff : effectiveDim A ν = 1 / 2 := by
    rw [effectiveDim_def, Fin.sum_univ_two, h0, h1]; norm_num
  have hmax_le : maxRidgeLeverageScore A ν ≤ 1 / 2 := by
    rw [maxRidgeLeverageScore_le_iff (by decide)]
    intro i; fin_cases i <;> simp [h0, h1]
  have hmax_ge : (1 / 2 : ℝ) ≤ maxRidgeLeverageScore A ν := by
    rw [← h0]; exact ridgeLeverageScore_le_maxRidgeLeverageScore A ν 0
  have hmax : maxRidgeLeverageScore A ν = 1 / 2 := le_antisymm hmax_le hmax_ge
  have hco : ridgeLeverageCoherence A ν = 2 := by
    rw [ridgeLeverageCoherence_def, heff, hmax]; norm_num
  have hτ_eq : τ_star = 2 := by dsimp only [τ_star]; rw [hco, heff]; norm_num
  have hb_eq : 2 = min 2 (Nat.ceil τ_star) := by
    rw [hτ_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast, min_self]
  have hm_eq : 144 = Nat.ceil (48 * (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) := by
    have hval : 48 * (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = (144 : ℕ) := by norm_num
    rw [hval, Nat.ceil_natCast]
  have hL_eq : L_P = 3 / 2 := by dsimp only [L_P]; rw [hτ_eq]; norm_num [precondSmoothConst_def]
  have hη_eq : η = 1 / 12 := by dsimp only [η]; rw [hL_eq]; norm_num
  have h1mη : 1 - η = 11 / 12 := by rw [hη_eq]; norm_num
  let R : ℝ := Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (144 * S)
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 R
  have hF_quad : F = quadraticObj P₀ 0 0 := by
    have h1 := funext (ridge_full_eq_quad (by decide) A y ν)
    simp only [y, Pi.zero_apply] at h1
    have hQ : (2 : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin 2) (Fin 2) ℝ) = P₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, P₀, ν]; norm_num
    have hb : -(2 : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ (0 : Fin 2 → ℝ)) = 0 := by ext i; simp
    simpa [F, F_comp, y, hQ, hb] using h1
  have hH_eq (w : EuclideanSpace ℝ (Fin 2)) : Optimization.hessianMatrix F w = P₀ := by
    rw [hF_quad]; exact hessianMatrix_quadraticObj hP₀_pd.isHermitian.isSymm 0 0 w
  have hg_full_eq (x : EuclideanSpace ℝ (Fin 2)) : g_full x = P₀.toEuclideanLin x := by
    dsimp only [g_full]; rw [hF_quad, gradient_quadraticObj hP₀_pd.isHermitian.isSymm, add_zero]
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      (2 : ℝ)⁻¹ • ∑ i : Fin 2, g i x = g_full x := by
    intro x
    have hcomp_quad (i : Fin 2) :
        F_comp i = quadraticObj (Matrix.vecMulVec (A i) (A i) + ν • 1)
          (-(y i) • WithLp.toLp 2 (A i)) ((1 / 2 : ℝ) * y i ^ 2) :=
      funext (ridge_comp_eq_quad A y ν i)
    have hF_sum : F = fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w := rfl
    have hgrad_sum : gradient F x = (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradient (F_comp i) x := by
      have hd_i (i : Fin 2) :
          HasFDerivAt (F_comp i) (innerSL ℝ (gradient (F_comp i) x)) x := by
        rw [hcomp_quad i, gradient_quadraticObj]
        · exact hasFDerivAt_quadraticObj (by
            rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_one,
              Matrix.transpose_vecMulVec]) _ _ x
        · rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_one,
            Matrix.transpose_vecMulVec]
      have hd_F : HasFDerivAt F
          (innerSL ℝ ((2 : ℝ)⁻¹ • ∑ i : Fin 2, gradient (F_comp i) x)) x := by
        rw [hF_sum]
        exact ((HasFDerivAt.fun_sum fun i _ ↦ hd_i i).const_mul (2 : ℝ)⁻¹).congr_fderiv
          (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
      exact (hasGradientAt_iff_hasFDerivAt.2 (hd_F.congr_fderiv (by ext v; simp))).gradient
    exact hgrad_sum.symm
  have happrox : IsSpectralApprox (1 / 2) P₀ (Optimization.hessianMatrix F w₀) := by
    rw [hH_eq, isSpectralApprox_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · rw [show P₀ - (1 - 1 / 2 : ℝ) • P₀ = (1 / 2 : ℝ) • P₀ by rw [sub_smul, one_smul]; abel]
      exact hP₀_pd.posSemidef.smul (by norm_num)
    · rw [show (1 + 1 / 2 : ℝ) • P₀ - P₀ = (1 / 2 : ℝ) • P₀ by rw [add_smul, one_smul]; abel]
      exact hP₀_pd.posSemidef.smul (by norm_num)
  have hF_eval (w : EuclideanSpace ℝ (Fin 2)) :
      F w = (1 / 2 : ℝ) * w.ofLp 0 ^ 2 + (1 / 4 : ℝ) * w.ofLp 1 ^ 2 := by
    rw [hF_quad, quadraticObj_def, inner_zero_left, add_zero, add_zero]
    simp [P₀, Matrix.toEuclideanLin, PiLp.inner_apply, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  have hg_batch (s : EpochSample 2 144) (j : Fin 144) (x : EuclideanSpace ℝ (Fin 2)) :
      minibatchGrad g (permBatch e (s.1 j)) x = P₀.toEuclideanLin x := by
    have huniv : permBatch e (s.1 j) = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [card_permBatch]; simp
    rw [huniv, minibatchGrad_def, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]
    exact (hg_eq x).trans (hg_full_eq x)
  have hF_step (k : ℕ) (hk : k ≤ 144 * S) : 2 * ε ≤ F ((1 - η) ^ k • w₀) - F 0 := by
    rw [hF_eval, hF_eval]
    have hw0_0 : w₀.ofLp 0 = R := by simp [w₀]
    have hw0_1 : w₀.ofLp 1 = 0 := by simp [w₀]
    simp only [PiLp.smul_apply, smul_eq_mul, hw0_0, hw0_1, mul_zero, zero_pow two_ne_zero,
      add_zero, PiLp.zero_apply, sub_zero]
    have hpow_ge : (11 / 12 : ℝ) ^ (144 * S) ≤ (11 / 12 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hprod_ge : Real.sqrt (4 * ε) ≤ (11 / 12 : ℝ) ^ k * R := by
      have hid : (11 / 12 : ℝ) ^ (144 * S) * (12 / 11 : ℝ) ^ (144 * S) = 1 := by
        rw [← mul_pow]; norm_num
      dsimp only [R]
      calc Real.sqrt (4 * ε)
          = (11 / 12 : ℝ) ^ (144 * S) * (Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (144 * S)) := by
            rw [mul_left_comm, hid, mul_one]
        _ ≤ (11 / 12 : ℝ) ^ k * (Real.sqrt (4 * ε) * (12 / 11 : ℝ) ^ (144 * S)) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    rw [h1mη, mul_pow]
    have hsq : 4 * ε ≤ ((11 / 12 : ℝ) ^ k * R) ^ 2 := by
      simpa only [Real.sq_sqrt (by linarith : 0 ≤ 4 * ε)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg (4 * ε)) hprod_ge 2
    nlinarith
  obtain ⟨Ω, mSpace, μ, π, hπ, hlt⟩ := const_precond_expectation_lb (η := η) hε0
    e g g_full P₀ hP₀_pd hg_batch hg_full_eq F w₀ hF_step
  refine ⟨Ω, mSpace, μ, π, e, g, g_full, w₀, P₀, hπ, hP₀_pd, happrox,
    fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun x _ ↦ by
      change F 0 ≤ F x; rw [hF_eval, hF_eval, PiLp.zero_apply, PiLp.zero_apply]
      linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)],
    hb_eq, hm_eq, ?_⟩
  simpa [F, F_comp, A, y, ν, P₀, τ_star, L_P, η, S] using hlt

end InitialSuboptimalityCounterexamples

/-! ### 2. Concrete `Fin 2` Witness for Global Convergence -/

section GlobalWitness

/-- **Concrete `Fin 2` non-vacuity witness** verifying `conv_sketchySVRG` and
`conv_sketchySVRG_quadratic` jointly on `A = diag(2, 1) : Matrix (Fin 2) (Fin 2) ℝ` with
`P₀ = H_F = diag(3, 3 / 2)`, `ζ = 1 / 2`, `ν = 1`, `b_g = 2`, `S = 1`, `w₀ ≠ wStar`. -/
theorem exists_sketchy_svrg_global_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
      let y : Fin 2 → ℝ := 0
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2)
      let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Optimization.hessianMatrix F 0
      let τ_star : ℝ := 1 + ridgeLeverageCoherence A 1 * effectiveDim A 1
      let m : ℕ := Nat.ceil (48 * (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)))
      let η : ℝ := 1 / (8 * precondSmoothConst 2 2 1 1 τ_star (1 / 2))
      let ε : ℝ := F w₀ / Real.exp (1 / 10 : ℝ)
      let S : ℕ := Nat.ceil (10 * Real.log ((F w₀ - F 0) / ε))
      w₀ ≠ 0 ∧ S = 1 ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (ep : Ω → EpochSample 2 m),
        IsUniformFintype ep μ ∧
        let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
          gradient (fun w ↦ (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2) x
        let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ gradient F x
        let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
        let w_out := fun ωs : Fin S → Ω ↦
          (sketchySVRGMultiEpochOptionII ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) g m g_full
            (Function.Embedding.refl (Fin 2)) { w := w₀, precond := P₀, η := η } S
            (fun s ↦ ep (ωs s))).w
        ∫ ωs, F (w_out ωs) ∂μ_S - F 0 ≤ ε ∧
          sketchySVRGGradQueries 2 2 m S = (S : ℝ) * (2 + 2 * (m : ℝ)) := by
  refine ⟨inferInstance, ?_⟩
  intro A y F w₀ P₀ τ_star m η ε S
  have hw0_ne : w₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [w₀] at h0
  have hF0 : F 0 = 0 := by simp [F, y]
  have hFw0_pos : 0 < F w₀ := by
    have hsum : (A *ᵥ w₀.ofLp) 0 = 2 ∧ (A *ᵥ w₀.ofLp) 1 = 0 := by
      simp [A, w₀, mulVec, dotProduct]
    have hnorm : ‖w₀‖ = 1 := by simp [w₀]
    dsimp only [F]; rw [Fin.sum_univ_two, hsum.1, hsum.2, hnorm]; norm_num
  have hε_pos : 0 < ε := div_pos hFw0_pos (Real.exp_pos _)
  have hS1 : S = 1 := by
    dsimp only [S, ε]
    rw [hF0, sub_zero, div_div_eq_mul_div, mul_div_cancel_left₀ _ hFw0_pos.ne',
      Real.log_exp, show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Nat.ceil_one]
  refine ⟨hw0_ne, hS1, ?_⟩
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by norm_num)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let mSpace : MeasurableSpace (EpochSample 2 m) := ⊤
  let mSing : MeasurableSingletonClass (EpochSample 2 m) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  have hmin : IsMinOn F Set.univ 0 := fun x _ ↦ by
    rw [hF0]; change 0 ≤ F x; dsimp only [F]; positivity
  have hPd : P₀.PosDef := by
    have hFeq : F = quadraticObj ((2 : ℝ)⁻¹ • (Aᵀ * A) + (1 : ℝ) • 1)
        (-(2 : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) ((2 * (2 : ℝ))⁻¹ * (y ⬝ᵥ y)) :=
      funext (ridge_full_eq_quad (by decide) A y 1)
    have hH : ((2 : ℝ)⁻¹ • (Aᵀ * A) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
      rw [add_comm]
      exact ((PosDef.one (n := Fin 2) (R := ℝ)).smul one_pos).add_posSemidef
        ((by simpa using Matrix.posSemidef_conjTranspose_mul_self A : (Aᵀ * A).PosSemidef).smul
          (by norm_num))
    have hP_eq : P₀ = (2 : ℝ)⁻¹ • (Aᵀ * A) + (1 : ℝ) • 1 := by
      dsimp only [P₀]; rw [hFeq, hessianMatrix_quadraticObj hH.isHermitian.isSymm]
    rw [hP_eq]; exact hH
  have happrox : IsSpectralApprox (1 / 2) P₀ (Optimization.hessianMatrix F 0) := by
    change IsSpectralApprox (1 / 2) P₀ P₀
    rw [isSpectralApprox_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · rw [show P₀ - (1 - 1 / 2 : ℝ) • P₀ = (1 / 2 : ℝ) • P₀ by
        rw [sub_smul, one_smul]; abel]
      exact hPd.posSemidef.smul (by norm_num)
    · rw [show (1 + 1 / 2 : ℝ) • P₀ - P₀ = (1 / 2 : ℝ) • P₀ by
        rw [add_smul, one_smul]; abel]
      exact hPd.posSemidef.smul (by norm_num)
  have h_tau : 1 < ridgeLeverageCoherence A 1 * effectiveDim A 1 := by
    have hle : (1 : ℝ) + ridgeLeverageCoherence A 1 * effectiveDim A 1 > 2 := by
      have hM : (Aᵀ * A + (((2 : ℕ) : ℝ) * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          diagonal ![6, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
      have hMinv : (diagonal ![6, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
          diagonal ![1 / 6, 1 / 3] := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h0 : ridgeLeverageScore A 1 0 = 2 / 3 := by
        rw [ridgeLeverageScore_eq_inv (by decide) one_pos, hM, hMinv]
        simp [A, mulVec, dotProduct]; norm_num
      have h1 : ridgeLeverageScore A 1 1 = 1 / 3 := by
        rw [ridgeLeverageScore_eq_inv (by decide) one_pos, hM, hMinv]
        simp [A, mulVec, dotProduct]
      have heff : effectiveDim A 1 = 1 := by
        rw [effectiveDim_def, Fin.sum_univ_two, h0, h1]; norm_num
      have hmax : (2 / 3 : ℝ) ≤ maxRidgeLeverageScore A 1 := by
        rw [← h0]; exact ridgeLeverageScore_le_maxRidgeLeverageScore A 1 0
      have hco : (4 / 3 : ℝ) ≤ ridgeLeverageCoherence A 1 := by
        rw [ridgeLeverageCoherence_def, heff, div_one]
        have hmul : (4 / 3 : ℝ) = ((2 : ℕ) : ℝ) * (2 / 3) := by norm_num
        rw [hmul]; exact mul_le_mul_of_nonneg_left hmax (by positivity)
      rw [heff]; nlinarith
    linarith
  have hb_eq : 2 = min 2 (Nat.ceil τ_star) := by
    have hle_r : (2 : ℝ) ≤ (Nat.ceil τ_star : ℝ) :=
      (by linarith : (2 : ℝ) ≤ τ_star).trans (Nat.le_ceil _)
    have hceil : 2 ≤ Nat.ceil τ_star := by exact_mod_cast hle_r
    rw [min_eq_left hceil]
  have hres := @conv_sketchySVRG_quadratic _ mSpace μ 2 2 m S 2 le_rfl (by decide) A y 1 one_pos
    hb_eq (Function.Embedding.refl (Fin 2)) id hπ ∅ (fun _ _ ↦ P₀) (fun _ _ ↦ η) _ _
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) _ hmin w₀ P₀ (1 / 2) η ε hε_pos ⟨0, happrox⟩
    (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))
    (fun _ _ _ _ _ hmem ↦ Set.notMem_empty _ hmem)
    (fun _ _ ↦ rfl) rfl rfl (by simp [S, F])
  exact ⟨EpochSample 2 m, mSpace, μ, id, hπ, hres.1, by simpa using hres.2.1⟩

end GlobalWitness

end Papers.arxiv_2309_02014

end
