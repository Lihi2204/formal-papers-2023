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
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import Papers.arxiv_2309_02014.Algorithms
public import Papers.arxiv_2309_02014.EffectiveDimension
public import Papers.arxiv_2309_02014.HessianDissimilarity
public import Papers.arxiv_2309_02014.LocalNeighborhood
public import Papers.arxiv_2309_02014.SketchySVRGLocalLemmas
public import Papers.arxiv_2309_02014.VectorBernstein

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
# Local Linear Convergence of SketchySVRG and Fast GLM Corollary

Formalizes the local convergence analysis of SketchySVRG (Section 4.3, `thm:sksvrg_loc_con`,
`cor:sksvrg_fast_glm`, and `lem:sksvrg_local_one_stage_bnd` building on `SketchySVRGLocalLemmas`)
from Zachary Frangella, Pratik Rathore, Shipu Zhao, and Madeleine Udell, *PROMISE: Preconditioned
Stochastic Optimization Methods by Incorporating Scalable Curvature Estimates*, `arXiv:2309.02014`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `sketchySVRGMultiEpochStateSeq`, `sketchySVRGMultiEpochOptionI`,
  `sketchySVRGOptionIGradQueries`.
* `sksvrg_local_one_stage_bnd` (`lem:sksvrg_local_one_stage_bnd`).
* `thm_sksvrg_loc_con` (`thm:sksvrg_loc_con`) and `cor_sksvrg_fast_glm` (`cor:sksvrg_fast_glm`).

## Source notes and errata

* Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
  (dated `2023-09-05`; distinct from `arXiv:2309.02014v3` cited in `main.tex:131`), including
  compiled Appendix A (`proofs_appendix.tex` lines 866–922).
* In `theory.tex` (`\label{thm:sksvrg_loc_con}`, lines 657–663, and `\label{cor:sksvrg_fast_glm}`,
  lines 683–687, `arXiv:2309.02014`), the outer iteration count omits `F(w₀) - F(w_⋆)` inside
  `log(·)` and `⌈·⌉`, and prints `2 log(1/ε)` instead of `3 log((F(w₀) - F(w_⋆)) / ε)`. Also
  `cor:sksvrg_fast_glm` inherits the missing lower bound `ν = Ω(1 / n)` from `lemma:EffDimBnd`.
  `thm_sksvrg_loc_con` and `cor_sksvrg_fast_glm` formalize the repaired statements, while
  `SketchySVRGLocalCounterexamples.lean` constructs counterexamples to the unguarded claims
  (`thmSksvrgLocCon_counterexample`, `corSksvrgFastGlm_counterexample`) and a joint `Fin 2` witness.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. One-Stage Analysis, Multi-Epoch Local Convergence, and GLM Specialization -/

section MultiEpochAndGLM

/-- Multi-epoch state sequence for SketchySVRG Option I (`alg:sksvrg`), threading snapshot `w`,
active preconditioner `precond`, and step size `η` across `S` outer epochs of `m` inner steps. -/
def sketchySVRGMultiEpochStateSeq {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) : ℕ → SketchySVRGState p
  | 0 => { w := w₀, precond := P₀, η := η₀ }
  | s + 1 =>
    let prev := sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ s
    if hs : s < S then
      sketchySVRGInnerStateSeq U updP getLR gF m s gFull prev.w (B ⟨s, hs⟩) prev.precond prev.η m
    else prev

theorem sketchySVRGMultiEpochStateSeq_zero {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ 0 =
      { w := w₀, precond := P₀, η := η₀ } := rfl

theorem sketchySVRGMultiEpochStateSeq_succ_of_lt {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) {s : ℕ} (hs : s < S) :
    sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ (s + 1) =
      let prev := sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ s
      sketchySVRGInnerStateSeq U updP getLR gF m s gFull prev.w (B ⟨s, hs⟩)
        prev.precond prev.η m := by simp only [sketchySVRGMultiEpochStateSeq, hs, ↓reduceDIte]

/-- Multi-epoch output iterate of SketchySVRG Option I after `S` outer epochs. -/
def sketchySVRGMultiEpochOptionI {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) : EuclideanSpace ℝ (Fin p) :=
  (sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ S).w

theorem sketchySVRGMultiEpochOptionI_def {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGMultiEpochOptionI U updP getLR gF gFull m S w₀ B P₀ η₀ =
      (sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B P₀ η₀ S).w := rfl

/-- Total component stochastic gradient queries across `S` outer epochs of `m` inner steps with
minibatch size `b_g` (`n` full-gradient queries plus `2 m b_g` minibatch queries per epoch). -/
def sketchySVRGOptionIGradQueries (S m n b_g : ℕ) : ℕ := S * (n + 2 * m * b_g)

theorem sketchySVRGOptionIGradQueries_def (S m n b_g : ℕ) :
    sketchySVRGOptionIGradQueries S m n b_g = S * (n + 2 * m * b_g) := rfl

private lemma isUniformFintype_pi {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [Fintype α] [Nonempty α] {μ : Measure Ω} {π : Ω → α}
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

private lemma pi_markov_chain_prob {α X : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {S : ℕ} (x₀ : X) (step : ℕ → α → X → X)
    (Inv : ℕ → X → Prop) (StepGood : ℕ → X → α → Prop)
    (hInv0 : Inv 0 x₀) (δ : Fin S → ℝ) (hδ_nn : ∀ s : Fin S, 0 ≤ δ s)
    (seq : (Fin S → α) → ℕ → X) (hseq0 : ∀ a, seq a 0 = x₀)
    (hseq_succ : ∀ a (s : Fin S), seq a (s.val + 1) = step s.val (a s) (seq a s.val))
    (hseq_pref : ∀ (a b : Fin S → α) (k : ℕ),
      (∀ j : Fin S, j.val < k → a j = b j) → seq a k = seq b k)
    (hstep_prob : ∀ (s : Fin S) (x : X), Inv s.val x → 1 - δ s ≤ ν.real {ω | StepGood s.val x ω})
    (hstep_inv : ∀ (s : Fin S) (x : X) (ω : α),
      Inv s.val x → StepGood s.val x ω → Inv (s.val + 1) (step s.val ω x))
    (hmeas : ∀ s : Fin S, MeasurableSet {a : Fin S → α |
      Inv s.val (seq a s.val) ∧ ¬ StepGood s.val (seq a s.val) (a s)}) :
    1 - ∑ s : Fin S, δ s ≤ (Measure.pi fun _ : Fin S ↦ ν).real {a | Inv S (seq a S)} := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin S ↦ ν) := inferInstance
  cases S with
  | zero =>
    have huniv : {a : Fin 0 → α | Inv 0 (seq a 0)} = Set.univ := by ext a; simp [hseq0, hInv0]
    simp [huniv, probReal_univ]
  | succ N =>
    set μ_pi : Measure (Fin (N + 1) → α) := Measure.pi fun _ ↦ ν
    have hne : Nonempty α := by
      by_contra hne
      have h0 : ν Set.univ = 0 := by
        rw [Set.eq_empty_of_forall_notMem (s := Set.univ) fun x _ ↦ hne ⟨x⟩, measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
    obtain ⟨ω₀⟩ := hne
    let Bad (s : Fin (N + 1)) : Set (Fin (N + 1) → α) :=
      {a | Inv s.val (seq a s.val) ∧ ¬ StepGood s.val (seq a s.val) (a s)}
    have hBad_le (s : Fin (N + 1)) : μ_pi (Bad s) ≤ ENNReal.ofReal (δ s) := by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) s).trans
        MeasurableEquiv.prodComm
      have hswap : MeasurePreserving MeasurableEquiv.prodComm
          (ν.prod (Measure.pi fun _ : Fin N ↦ ν)) ((Measure.pi fun _ : Fin N ↦ ν).prod ν) :=
        ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
      have hmp : MeasurePreserving e μ_pi ((Measure.pi fun _ : Fin N ↦ ν).prod ν) :=
        hswap.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) s)
      have hm_pre : MeasurableSet (e.symm ⁻¹' Bad s) := e.symm.measurable (hmeas s)
      rw [← hmp.symm.measure_preimage (hmeas s).nullMeasurableSet, Measure.prod_apply hm_pre]
      have hpt (rest : Fin N → α) :
          ν (Prod.mk rest ⁻¹' (e.symm ⁻¹' Bad s)) ≤ ENNReal.ofReal (δ s) := by
        let x := seq (s.insertNth ω₀ rest) s.val
        have hseq_eq (ω : α) : seq (s.insertNth ω rest) s.val = x :=
          hseq_pref _ _ s.val fun j hj ↦ by
            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hj)
            simp only [Fin.insertNth_apply_succAbove]
        by_cases hx : Inv s.val x
        · have hsub : Prod.mk rest ⁻¹' (e.symm ⁻¹' Bad s) = {ω | ¬ StepGood s.val x ω} := by
            ext ω
            change (Inv s.val (seq (s.insertNth ω rest) s.val) ∧
              ¬ StepGood s.val (seq (s.insertNth ω rest) s.val)
                (Fin.insertNth (α := fun _ ↦ α) s ω rest s)) ↔ ¬ StepGood s.val x ω
            rw [@Fin.insertNth_apply_same _ (fun _ ↦ α) s ω rest, hseq_eq ω]
            exact and_iff_right hx
          have hmeas_bad : MeasurableSet {ω | ¬ StepGood s.val x ω} :=
            hsub ▸ measurable_prodMk_left hm_pre
          have hmeas_good : MeasurableSet {ω | StepGood s.val x ω} := by
            simpa only [Set.compl_ofPred, not_not] using hmeas_bad.compl
          have hcompl : ν.real {ω | ¬ StepGood s.val x ω} ≤ δ s := by
            rw [show {ω | ¬ StepGood s.val x ω} = {ω | StepGood s.val x ω}ᶜ from rfl,
              measureReal_compl hmeas_good, probReal_univ]
            linarith [hstep_prob s x hx]
          rw [hsub, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal hcompl
        · have hem : Prod.mk rest ⁻¹' (e.symm ⁻¹' Bad s) = ∅ := by
            ext ω; change (Inv s.val (seq (s.insertNth ω rest) s.val) ∧ _) ↔ False
            simp [hseq_eq, hx]
          rw [hem, measure_empty]; simp
      exact (lintegral_mono hpt).trans_eq (by simp [measure_univ])
    have hUnion_real : μ_pi.real (⋃ s : Fin (N + 1), Bad s) ≤ ∑ s : Fin (N + 1), δ s := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
        (((measure_iUnion_le Bad).trans_eq (tsum_fintype _)).trans
          (Finset.sum_le_sum fun s _ ↦ hBad_le s))).trans_eq ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_ofReal (hδ_nn s)
    have hgood_prob : 1 - ∑ s : Fin (N + 1), δ s ≤ μ_pi.real (⋃ s : Fin (N + 1), Bad s)ᶜ := by
      rw [measureReal_compl (MeasurableSet.iUnion hmeas), probReal_univ]; linarith
    refine hgood_prob.trans (measureReal_mono fun a ha ↦ ?_)
    have ha' (s : Fin (N + 1)) (hs : Inv s.val (seq a s.val)) :
        StepGood s.val (seq a s.val) (a s) := by
      by_contra hc; exact ha (Set.mem_iUnion.mpr ⟨s, hs, hc⟩)
    have hind : ∀ k : ℕ, k ≤ N + 1 → Inv k (seq a k) := fun k hk ↦ by
      induction k with
      | zero => rw [hseq0]; exact hInv0
      | succ j ih =>
        have hj : j < N + 1 := Nat.lt_of_succ_le hk
        rw [hseq_succ a ⟨j, hj⟩]
        exact hstep_inv ⟨j, hj⟩ _ _ (ih hj.le) (ha' ⟨j, hj⟩ (ih hj.le))
    exact hind (N + 1) le_rfl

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

private lemma sketchySVRGInnerRun_last {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGInnerRun U updP getLR gF m s gFull wHat B P₀ η₀ (Fin.last m) =
      (sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ m).w := rfl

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

private lemma sketchySVRGInnerStateSeq_congr_lt {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B₁ B₂ : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) (k : ℕ)
    (hB : ∀ j : Fin m, j.val < k → B₁ j = B₂ j) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B₁ P₀ η₀ k =
      sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B₂ P₀ η₀ k := by
  induction k with
  | zero => rfl
  | succ l ih =>
    by_cases hl : l < m
    · rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hl,
        sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hl,
        ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)), hB ⟨l, hl⟩ (Nat.lt_succ_self l)]
    · rw [sketchySVRGInnerStateSeq_succ_of_ge _ _ _ _ _ _ _ _ _ _ _ hl,
        sketchySVRGInnerStateSeq_succ_of_ge _ _ _ _ _ _ _ _ _ _ _ hl,
        ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))]

private lemma sketchySVRGMultiEpochStateSeq_congr_lt {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m S : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B₁ B₂ : Fin S → Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) (k : ℕ)
    (hB : ∀ j : Fin S, j.val < k → B₁ j = B₂ j) :
    sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B₁ P₀ η₀ k =
      sketchySVRGMultiEpochStateSeq U updP getLR gF gFull m S w₀ B₂ P₀ η₀ k := by
  induction k with
  | zero => rfl
  | succ l ih =>
    by_cases hl : l < S
    · simp only [sketchySVRGMultiEpochStateSeq, hl, ↓reduceDIte,
        ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)), hB ⟨l, hl⟩ (Nat.lt_succ_self l)]
    · simp only [sketchySVRGMultiEpochStateSeq, hl, ↓reduceDIte,
        ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))]

private lemma sketchySVRGInnerStateSeq_fixed {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) (hk : k ≤ m)
    (hU : ∀ j : Fin m, m * s + j.val ∉ U) :
    let st := sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P 1 k
    st.precond = P ∧ st.η = 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hj : j < m := Nat.lt_of_succ_le hk
    obtain ⟨hP, hη⟩ := ih hj.le
    rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj, sketchySVRGInnerStep_eq]
    simp only [hU ⟨j, hj⟩, ↓reduceIte]; exact ⟨hP, hη⟩

private lemma sketchySVRGInnerStateSeq_at_zero {n p : ℕ}
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m : ℕ) (hm : 0 < m)
    (w₀ : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P_init : Matrix (Fin p) (Fin p) ℝ) (η_init : ℝ)
    (hLR : getLR 0 (updP 0 w₀) = 1) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    sketchySVRGInnerStateSeq ({0} : Set ℕ) updP getLR gF m 0 gFull w₀ B P_init η_init k =
      sketchySVRGInnerStateSeq ∅ updP getLR gF m 0 gFull w₀ B (updP 0 w₀) 1 k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
  induction k' with
  | zero =>
    rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hm,
      sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hm,
      sketchySVRGInnerStateSeq_zero, sketchySVRGInnerStateSeq_zero,
      sketchySVRGInnerStep_eq, sketchySVRGInnerStep_eq]
    simp only [mul_zero, add_zero, Set.mem_singleton, Set.notMem_empty, ↓reduceIte, hLR]
  | succ j ih =>
    have hj : j + 1 < m := Nat.lt_of_succ_le hkm
    have ih' := ih (Nat.succ_pos _) hj.le
    have hfix := sketchySVRGInnerStateSeq_fixed ∅ updP getLR gF gFull m 0 w₀ B (updP 0 w₀)
      (j + 1) hj.le (fun _ ↦ Set.notMem_empty _)
    rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj,
      sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ hj, ih',
      sketchySVRGInnerStep_eq, sketchySVRGInnerStep_eq]
    simp only [mul_zero, zero_add, Set.mem_singleton_iff,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Set.notMem_empty, ↓reduceIte, hfix.1, hfix.2]

private def svrgC : ℕ → ℝ
  | 0 => 1
  | k + 1 => (7 / 12 : ℝ) * svrgC k + 1 / 4

/-- **One-stage local contraction (`lem:sksvrg_local_one_stage_bnd`)**:
with `m = 6`, `η = 1`, fixed active `P` (`IsSpectralApprox ε₀ P (H_F w₀)`), `wHat ∈ localNbhd`,
and `911 * τ * log(784 / δ) ≤ b_g`, after one outer epoch (`Option I`) with probability at least
`1 - δ`, `wHat' ∈ localNbhd F wStar ν M ((2 / 3) * ε₀)` and
`F wHat' - F wStar ≤ (2 / 3) * (F wHat - F wStar)`. -/
theorem sksvrg_local_one_stage_bnd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w₀ wHat : EuclideanSpace ℝ (Fin p)} {P : Matrix (Fin p) (Fin p) ℝ}
    {ν M ε₀ δ τ : ℝ} (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x)
    (hg_full : ∀ x, g_full x = gradient F x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hP : P.PosDef)
    (happrox : IsSpectralApprox ε₀ P (Optimization.hessianMatrix F w₀))
    (hwHat : wHat ∈ localNbhd F wStar ν M ε₀) (hbg : 911 * τ * Real.log (784 / δ) ≤ b_g)
    (s : ℕ) (U : Set ℕ) (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ) (hU : ∀ k : Fin 6, 6 * s + k.val ∉ U) :
    let μ_stage : Measure (Fin 6 → Ω) := Measure.pi fun _ ↦ μ
    let wHat' := fun ωs : Fin 6 → Ω ↦ sketchySVRGOuterOptionI (sketchySVRGInnerRun U updP getLR
      g_comp 6 s g_full wHat (fun k ↦ permBatch e (π (ωs k))) P 1)
    1 - δ ≤ μ_stage.real {ωs |
      wHat' ωs ∈ localNbhd F wStar ν M ((2 / 3) * ε₀) ∧
      F (wHat' ωs) - F wStar ≤ (2 / 3 : ℝ) * (F wHat - F wStar)} := by
  intro μ_stage wHat'
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure μ_stage := inferInstance
  obtain ⟨hscF, hHlipF⟩ := local_finite_sum_props hn hM.le hF hsc_comp hHlip_comp
  have hH_star_lo := hessian_smul_one_le hscF hHlipF wStar
  set Hstar := Optimization.hessianMatrix F wStar
  have hHstar_pd : Hstar.PosDef := posDef_of_smul_one_le hν hH_star_lo
  have hpi := isUniformFintype_pi (ι := Fin 6) hπ
  let step : ℕ → Ω → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun _ ω w ↦ w - P⁻¹.toEuclideanLin (svrgGradEst g_comp g_full (permBatch e (π ω)) w wHat)
  let Inv (k : ℕ) (w : EuclideanSpace ℝ (Fin p)) : Prop :=
    w ∈ localNbhd F wStar ν M ε₀ ∧
      Matrix.weightedNorm Hstar (w - wStar) ≤ svrgC k * Matrix.weightedNorm Hstar (wHat - wStar)
  let StepGood (_ : ℕ) (w : EuclideanSpace ℝ (Fin p)) (ω : Ω) : Prop :=
    Matrix.weightedNorm Hstar (step 0 ω w - wStar) ≤
      (7 / 12 : ℝ) * Matrix.weightedNorm Hstar (w - wStar) +
        (1 / 4 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) ∧
      step 0 ω w ∈ localNbhd F wStar ν M ε₀
  let seq (ωs : Fin 6 → Ω) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
    (sketchySVRGInnerStateSeq U updP getLR g_comp 6 s g_full wHat
      (fun j ↦ permBatch e (π (ωs j))) P 1 k).w
  have hseq_succ (ωs : Fin 6 → Ω) (k : Fin 6) :
      seq ωs (k.val + 1) = step k.val (ωs k) (seq ωs k.val) := by
    have hfix := sketchySVRGInnerStateSeq_fixed U updP getLR g_comp g_full 6 s wHat
      (fun j ↦ permBatch e (π (ωs j))) P k.val k.isLt.le hU
    dsimp only [seq, step]
    rw [sketchySVRGInnerStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ k.isLt, sketchySVRGInnerStep_eq]
    simp only [hU k, ↓reduceIte, hfix.1, hfix.2, one_smul, Fin.eta, svrgGradEst_def]
  have hseq_pref (a b : Fin 6 → Ω) (k : ℕ) (hk : ∀ j : Fin 6, j.val < k → a j = b j) :
      seq a k = seq b k :=
    congrArg SketchySVRGState.w (sketchySVRGInnerStateSeq_congr_lt U updP getLR g_comp 6 s g_full
      wHat _ _ P 1 k fun j hj ↦ by rw [hk j hj])
  let δ_k : Fin 6 → ℝ := fun _ ↦ δ / 49
  have hstep_prob (k : Fin 6) (x : EuclideanSpace ℝ (Fin p)) (hx : Inv k.val x) :
      1 - δ_k k ≤ μ.real {ω | StepGood k.val x ω} := by
    set δk' := δ * ((k.val : ℝ) + 1) ^ 2 / 49
    have hk_le6 : (k.val : ℝ) + 1 ≤ 6 := by exact_mod_cast k.isLt
    have hδk'1 : δk' ≤ 1 := by
      dsimp only [δk']; have hsq : ((k.val : ℝ) + 1) ^ 2 ≤ 49 := by nlinarith
      nlinarith
    have hbg' : 911 * τ * Real.log (16 * ((k.val : ℝ) + 1) ^ 2 / δk') ≤ b_g := by
      rwa [show 16 * ((k.val : ℝ) + 1) ^ 2 / δk' = 784 / δ by
        dsimp only [δk']; field_simp [(by positivity : (k.val : ℝ) + 1 ≠ 0), hδ0.ne']; ring]
    have hb := sksvrg_local_next_iterate_bound hn hb_pos e hπ k.val hν hM hε0 hε6 (by positivity)
      hδk'1 hτ1 hF hg_comp hg_full hsc_comp hHlip_comp hgrad0 hτ hw₀ hP happrox hx.1 hwHat hbg'
    rwa [show δk' / ((k.val : ℝ) + 1) ^ 2 = δ_k k by
      dsimp only [δk', δ_k]; field_simp [(by positivity : (k.val : ℝ) + 1 ≠ 0)]] at hb
  have hstep_inv (k : Fin 6) (x : EuclideanSpace ℝ (Fin p)) (ω : Ω)
      (hx : Inv k.val x) (hg : StepGood k.val x ω) : Inv (k.val + 1) (step k.val ω x) := by
    refine ⟨hg.2, hg.1.trans ?_⟩
    rw [show svrgC (k.val + 1) = (7 / 12 : ℝ) * svrgC k.val + 1 / 4 from rfl]
    linarith [mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0 : ℝ) ≤ 7 / 12)]
  have hmeas (k : Fin 6) : MeasurableSet {ωs : Fin 6 → Ω |
      Inv k.val (seq ωs k.val) ∧ ¬ StepGood k.val (seq ωs k.val) (ωs k)} := by
    let seq_p (σs : Fin 6 → Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin p) :=
      (sketchySVRGInnerStateSeq U updP getLR g_comp 6 s g_full wHat
        (fun j ↦ permBatch e (σs j)) P 1 k.val).w
    have hpre : {ωs : Fin 6 → Ω | Inv k.val (seq ωs k.val) ∧
        ¬ StepGood k.val (seq ωs k.val) (ωs k)} = (fun ωs j ↦ π (ωs j)) ⁻¹' {σs |
          Inv k.val (seq_p σs) ∧ ¬ (Matrix.weightedNorm Hstar ((seq_p σs - P⁻¹.toEuclideanLin
            (svrgGradEst g_comp g_full (permBatch e (σs k)) (seq_p σs) wHat)) - wStar) ≤
            (7 / 12 : ℝ) * Matrix.weightedNorm Hstar (seq_p σs - wStar) +
              (1 / 4 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) ∧
            (seq_p σs - P⁻¹.toEuclideanLin (svrgGradEst g_comp g_full (permBatch e (σs k))
              (seq_p σs) wHat)) ∈ localNbhd F wStar ν M ε₀)} := rfl
    rw [hpre]; exact hpi.measurable_preimage _
  have hchain := pi_markov_chain_prob wHat step Inv StepGood ⟨hwHat, by simp [svrgC]⟩ δ_k
    (fun _ ↦ by positivity) seq (fun _ ↦ rfl) hseq_succ hseq_pref hstep_prob hstep_inv hmeas
  have hsum_δ : ∑ k : Fin 6, δ_k k ≤ δ := by
    simp only [δ_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  have hc6 : svrgC 6 ≤ 2 / 3 := by norm_num [svrgC]
  have hqr := isQuadRegular_on_localNbhd hν hM hε0.le hH_star_lo hscF hHlipF
  have hwStar_mem := self_mem_localNbhd (F := F) wStar hν.le hM.le hε0.le
  refine (by linarith : 1 - δ ≤ 1 - ∑ k : Fin 6, δ_k k).trans
    (hchain.trans (measureReal_mono fun ωs hωs ↦ ?_))
  dsimp only [Set.mem_ofPred_eq] at hωs ⊢
  have hw6_eq : wHat' ωs = seq ωs 6 := rfl
  rw [hw6_eq]
  have hwn6 : Matrix.weightedNorm Hstar (seq ωs 6 - wStar) ≤
      (2 / 3 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) :=
    hωs.2.trans (mul_le_mul_of_nonneg_right hc6 (Matrix.weightedNorm_nonneg _ _))
  have hmem_23 := mem_localNbhd_of_weightedNorm_le (by norm_num) hwHat hwn6
  refine ⟨hmem_23, ?_⟩
  have hmem_1 := two_thirds_localNbhd_subset wStar hν.le hM.le hε0.le hmem_23
  have hupp := hqr.2.2 wStar hwStar_mem wStar hwStar_mem (seq ωs 6) hmem_1
  have hlow := hqr.1.2 wStar hwStar_mem wStar hwStar_mem wHat hwHat
  rw [hgrad0, inner_zero_left, add_zero, quadNormSq_eq_weightedNorm_sq hHstar_pd.posSemidef]
    at hupp hlow
  have hsq6 : Matrix.weightedNorm Hstar (seq ωs 6 - wStar) ^ 2 ≤
      (4 / 9 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) ^ 2 :=
    (pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hwn6 2).trans_eq (by ring)
  have hpos_diff : 0 ≤ F wHat - F wStar := by
    have hlow_nn : 0 ≤ (1 + ε₀)⁻¹ / 2 * Matrix.weightedNorm Hstar (wHat - wStar) ^ 2 := by
      positivity
    linarith
  have hcoeff : ((1 + ε₀) / 2) * (4 / 9 : ℝ) * (2 * (1 + ε₀)) ≤ 2 / 3 := by nlinarith
  have hquad_hat : Matrix.weightedNorm Hstar (wHat - wStar) ^ 2 ≤
      2 * (1 + ε₀) * (F wHat - F wStar) := by
    have hsub_le : (1 + ε₀)⁻¹ / 2 * Matrix.weightedNorm Hstar (wHat - wStar) ^ 2 ≤
        F wHat - F wStar := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_le (show (0 : ℝ) ≤ 2 * (1 + ε₀) by positivity)
    have hinv_c : (2 * (1 + ε₀)) * ((1 + ε₀)⁻¹ / 2 *
        Matrix.weightedNorm Hstar (wHat - wStar) ^ 2) =
        Matrix.weightedNorm Hstar (wHat - wStar) ^ 2 := by
      field_simp [show (1 + ε₀ : ℝ) ≠ 0 by linarith]
    nlinarith
  calc F (seq ωs 6) - F wStar
      ≤ ((1 + ε₀) / 2) * Matrix.weightedNorm Hstar (seq ωs 6 - wStar) ^ 2 := by linarith
    _ ≤ ((1 + ε₀) / 2) * ((4 / 9 : ℝ) * Matrix.weightedNorm Hstar (wHat - wStar) ^ 2) := by
        gcongr
    _ ≤ ((1 + ε₀) / 2) * ((4 / 9 : ℝ) * (2 * (1 + ε₀) * (F wHat - F wStar))) := by gcongr
    _ = ((1 + ε₀) / 2 * (4 / 9 : ℝ) * (2 * (1 + ε₀))) * (F wHat - F wStar) := by ring
    _ ≤ (2 / 3 : ℝ) * (F wHat - F wStar) := mul_le_mul_of_nonneg_right hcoeff hpos_diff

/-- **Local linear convergence of SketchySVRG (`thm:sksvrg_loc_con`, `theory.tex` lines 651–665)**:
for `0 < ε₀ ≤ 1 / 6`, `w₀ ∈ localNbhd F wStar ν M ε₀`, `S = ⌈3 log((F w₀ - F wStar) / ε)⌉`,
`911 * τ * log(784 * S / δ) ≤ b_g`, `Option I` with `U = {0}`, `m = 6`, `η = 1`, and
`IsSpectralApprox ε₀ (updP 0 w₀) (H_F w₀)` achieves `F w_out - F wStar ≤ ε` with probability at
least `1 - δ` using `S * (n + 12 * b_g)` component gradient queries. -/
theorem thm_sksvrg_loc_con {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w₀ : EuclideanSpace ℝ (Fin p)}
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (P_init : Matrix (Fin p) (Fin p) ℝ) (η_init : ℝ) {ν M ε₀ ε δ τ : ℝ} {S : ℕ}
    (hν : 0 < ν) (hM : 0 < M) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ1 : 1 ≤ τ)
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hg_comp : ∀ i x, g_comp i x = gradient (F_comp i) x) (hg_full : ∀ x, g_full x = gradient F x)
    (hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i))
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M (F_comp i))
    (hgrad0 : gradient F wStar = 0) (hτ : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤ τ)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hP : (updP 0 w₀).PosDef)
    (happrox : IsSpectralApprox ε₀ (updP 0 w₀) (Optimization.hessianMatrix F w₀))
    (hLR : getLR 0 (updP 0 w₀) = 1)
    (hS : S = Nat.ceil (3 * Real.log ((F w₀ - F wStar) / ε)))
    (hbg : 911 * τ * Real.log (784 * (S : ℝ) / δ) ≤ b_g) :
    let μ_outer : Measure (Fin S → Fin 6 → Ω) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
    1 - δ ≤ μ_outer.real {ωss |
      F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (π (ωss s k))) P_init η_init) - F wStar ≤ ε} ∧
      sketchySVRGOptionIGradQueries S 6 n b_g = S * (n + 12 * b_g) := by
  intro μ_outer
  refine ⟨?_, by rw [sketchySVRGOptionIGradQueries_def]⟩
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 6 ↦ μ) := inferInstance
  have : IsProbabilityMeasure μ_outer := inferInstance
  obtain ⟨hscF, hHlipF⟩ := local_finite_sum_props hn hM.le hF hsc_comp hHlip_comp
  have hH_star_lo := hessian_smul_one_le hscF hHlipF wStar
  have hHstar_pd := posDef_of_smul_one_le hν hH_star_lo
  have hw0_ge : 0 ≤ F w₀ - F wStar := by
    have hlow := (isQuadRegular_on_localNbhd hν hM hε0.le hH_star_lo hscF hHlipF).1.2
      wStar (self_mem_localNbhd wStar hν.le hM.le hε0.le)
      wStar (self_mem_localNbhd wStar hν.le hM.le hε0.le) w₀ hw₀
    rw [hgrad0, inner_zero_left, add_zero, quadNormSq_eq_weightedNorm_sq hHstar_pd.posSemidef]
      at hlow
    have hnn : 0 ≤ (1 + ε₀)⁻¹ / 2 *
        Matrix.weightedNorm (Optimization.hessianMatrix F wStar) (w₀ - wStar) ^ 2 := by positivity
    linarith
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · have hlog_le : Real.log ((F w₀ - F wStar) / ε) ≤ 0 := by linarith [Nat.ceil_eq_zero.mp hS.symm]
    have hw0_le : F w₀ - F wStar ≤ ε := by
      rcases hw0_ge.eq_or_lt with h0 | hpos
      · linarith
      · have hle1 := (Real.log_le_iff_le_exp (div_pos hpos hε)).mp hlog_le
        rw [Real.exp_zero, div_le_one hε] at hle1; exact hle1
    have huniv : {ωss : Fin 0 → Fin 6 → Ω |
        F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 0 w₀
          (fun s k ↦ permBatch e (π (ωss s k))) P_init η_init) - F wStar ≤ ε} = Set.univ := by
      ext ωss; simp [sketchySVRGMultiEpochOptionI_def, sketchySVRGMultiEpochStateSeq_zero, hw0_le]
    rw [huniv, probReal_univ]; linarith
  · have hceil_pos : 0 < 3 * Real.log ((F w₀ - F wStar) / ε) := by
      by_contra hc; push Not at hc; exact hS_pos.ne' (hS.trans (Nat.ceil_eq_zero.mpr hc))
    have hlog_pos : 0 < Real.log ((F w₀ - F wStar) / ε) := by linarith
    have hw0_pos : 0 < F w₀ - F wStar := by
      by_contra hle; have h0 : F w₀ - F wStar = 0 := le_antisymm (not_lt.mp hle) hw0_ge
      rw [h0, zero_div, Real.log_zero] at hlog_pos; exact lt_irrefl 0 hlog_pos
    have hS_ge : 3 * Real.log ((F w₀ - F wStar) / ε) ≤ (S : ℝ) := hS ▸ Nat.le_ceil _
    have hexp_le : Real.exp (-(S : ℝ) / 3) ≤ ε / (F w₀ - F wStar) := by
      have h1 : -(S : ℝ) / 3 ≤ Real.log (ε / (F w₀ - F wStar)) := by
        rw [Real.log_div hε.ne' hw0_pos.ne', Real.log_div hw0_pos.ne' hε.ne'] at *; linarith
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hε hw0_pos))
    have h23_exp : (2 / 3 : ℝ) ^ S ≤ Real.exp (-(S : ℝ) / 3) :=
      calc (2 / 3 : ℝ) ^ S ≤ (Real.exp (-1 / 3 : ℝ)) ^ S :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]) S
        _ = Real.exp (-(S : ℝ) / 3) := by rw [← Real.exp_nat_mul]; ring_nf
    have hfinal_eps : (2 / 3 : ℝ) ^ S * (F w₀ - F wStar) ≤ ε :=
      (mul_le_mul_of_nonneg_right (h23_exp.trans hexp_le) hw0_pos.le).trans_eq
        (div_mul_cancel₀ ε hw0_pos.ne')
    set P := updP 0 w₀
    have hpi_outer := isUniformFintype_pi (ι := Fin S) (isUniformFintype_pi (ι := Fin 6) hπ)
    let step : ℕ → (Fin 6 → Ω) → SketchySVRGState p → SketchySVRGState p := fun s ωs st ↦
      sketchySVRGInnerStateSeq ({0} : Set ℕ) updP getLR g_comp 6 s g_full st.w
        (fun k ↦ permBatch e (π (ωs k))) st.precond st.η 6
    let Inv (s : ℕ) (st : SketchySVRGState p) : Prop :=
      st.w ∈ localNbhd F wStar ν M ε₀ ∧
        (s = 0 → st.w = w₀ ∧ st.precond = P_init ∧ st.η = η_init) ∧
        (1 ≤ s → st.precond = P ∧ st.η = 1) ∧ F st.w - F wStar ≤ (2 / 3 : ℝ) ^ s * (F w₀ - F wStar)
    let StepGood (s : ℕ) (st : SketchySVRGState p) (ωs : Fin 6 → Ω) : Prop :=
      (step s ωs st).w ∈ localNbhd F wStar ν M ((2 / 3) * ε₀) ∧
        F (step s ωs st).w - F wStar ≤ (2 / 3 : ℝ) * (F st.w - F wStar)
    let seq (ωss : Fin S → Fin 6 → Ω) (k : ℕ) : SketchySVRGState p :=
      sketchySVRGMultiEpochStateSeq ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k' ↦ permBatch e (π (ωss s k'))) P_init η_init k
    have hstep_prob (s : Fin S) (st : SketchySVRGState p) (hx : Inv s.val st) :
        1 - δ / (S : ℝ) ≤ (Measure.pi fun _ : Fin 6 ↦ μ).real {ωs | StepGood s.val st ωs} := by
      have hS1 : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS_pos
      have hδs0 : 0 < δ / S := by positivity
      have hδs1 : δ / S ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hbg' : 911 * τ * Real.log (784 / (δ / S)) ≤ b_g := by
        rwa [div_div_eq_mul_div]
      rcases Nat.eq_zero_or_pos s.val with hs0 | hs_pos
      · have hw_eq : st.w = w₀ := (hx.2.1 hs0).1
        have hstep_eq (ωs : Fin 6 → Ω) : (step s.val ωs st).w = sketchySVRGOuterOptionI
            (sketchySVRGInnerRun ∅ updP getLR g_comp 6 0 g_full w₀
              (fun k ↦ permBatch e (π (ωs k))) P 1) := by
          dsimp only [step]
          rw [sketchySVRGOuterOptionI_def, sketchySVRGInnerRun_last, hs0, hw_eq,
            (hx.2.1 hs0).2.1, (hx.2.1 hs0).2.2,
            sketchySVRGInnerStateSeq_at_zero _ _ _ _ 6 (by decide) w₀ _ P_init η_init hLR 6
              (by decide) le_rfl]
        simpa only [StepGood, hstep_eq, hw_eq] using sksvrg_local_one_stage_bnd hn hb_pos e hπ
          hν hM hε0 hε6 hδs0 hδs1 hτ1 hF hg_comp hg_full hsc_comp hHlip_comp hgrad0 hτ hw₀ hP
          happrox hw₀ hbg' 0 ∅ updP getLR (fun _ ↦ Set.notMem_empty _)
      · have hst := hx.2.2.1 hs_pos
        have hU : ∀ k : Fin 6, 6 * s.val + k.val ∉ ({0} : Set ℕ) := fun k ↦ by simp; omega
        have hstep_eq (ωs : Fin 6 → Ω) : (step s.val ωs st).w = sketchySVRGOuterOptionI
            (sketchySVRGInnerRun ({0} : Set ℕ) updP getLR g_comp 6 s.val g_full st.w
              (fun k ↦ permBatch e (π (ωs k))) P 1) := by
          dsimp only [step]
          rw [sketchySVRGOuterOptionI_def, sketchySVRGInnerRun_last, hst.1, hst.2]
        simpa only [StepGood, hstep_eq] using sksvrg_local_one_stage_bnd hn hb_pos e hπ
          hν hM hε0 hε6 hδs0 hδs1 hτ1 hF hg_comp hg_full hsc_comp hHlip_comp hgrad0 hτ hw₀ hP
          happrox hx.1 hbg' s.val {0} updP getLR hU
    have hstep_inv (s : Fin S) (st : SketchySVRGState p) (ωs : Fin 6 → Ω) (hx : Inv s.val st)
        (hg : StepGood s.val st ωs) : Inv (s.val + 1) (step s.val ωs st) := by
      refine ⟨two_thirds_localNbhd_subset wStar hν.le hM.le hε0.le hg.1,
        fun h ↦ absurd h (Nat.succ_ne_zero _), fun _ ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos s.val with hs0 | hs_pos
        · have heq : step s.val ωs st = sketchySVRGInnerStateSeq ∅ updP getLR g_comp 6 0 g_full w₀
              (fun k ↦ permBatch e (π (ωs k))) P 1 6 := by
            dsimp only [step]; rw [hs0, (hx.2.1 hs0).1, (hx.2.1 hs0).2.1, (hx.2.1 hs0).2.2,
              sketchySVRGInnerStateSeq_at_zero _ _ _ _ 6 (by decide) w₀ _ P_init η_init hLR 6
                (by decide) le_rfl]
          rw [heq]; exact sketchySVRGInnerStateSeq_fixed ∅ _ _ _ _ 6 0 w₀ _ P 6 le_rfl
            (fun _ ↦ Set.notMem_empty _)
        · have heq : step s.val ωs st = sketchySVRGInnerStateSeq ({0} : Set ℕ) updP getLR g_comp 6
              s.val g_full st.w (fun k ↦ permBatch e (π (ωs k))) P 1 6 := by
            dsimp only [step]; rw [(hx.2.2.1 hs_pos).1, (hx.2.2.1 hs_pos).2]
          rw [heq]; exact sketchySVRGInnerStateSeq_fixed {0} _ _ _ _ 6 s.val st.w _ P 6 le_rfl
            (fun k ↦ by simp; omega)
      · exact hg.2.trans ((mul_le_mul_of_nonneg_left hx.2.2.2 (by norm_num)).trans_eq
          (by rw [← mul_assoc, pow_succ']))
    have hmeas (s : Fin S) : MeasurableSet {ωss : Fin S → Fin 6 → Ω |
        Inv s.val (seq ωss s.val) ∧ ¬ StepGood s.val (seq ωss s.val) (ωss s)} := by
      let seq_p (σss : Fin S → Fin 6 → Equiv.Perm (Fin n)) : SketchySVRGState p :=
        sketchySVRGMultiEpochStateSeq ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
          (fun s' k' ↦ permBatch e (σss s' k')) P_init η_init s.val
      let step_p (σs : Fin 6 → Equiv.Perm (Fin n)) (st : SketchySVRGState p) :
          SketchySVRGState p :=
        sketchySVRGInnerStateSeq ({0} : Set ℕ) updP getLR g_comp 6 s.val g_full st.w
          (fun k ↦ permBatch e (σs k)) st.precond st.η 6
      have hpre : {ωss : Fin S → Fin 6 → Ω |
          Inv s.val (seq ωss s.val) ∧ ¬ StepGood s.val (seq ωss s.val) (ωss s)} =
          (fun ωss s' k' ↦ π (ωss s' k')) ⁻¹' {σss | Inv s.val (seq_p σss) ∧
            ¬ ((step_p (σss s) (seq_p σss)).w ∈ localNbhd F wStar ν M ((2 / 3) * ε₀) ∧
              F (step_p (σss s) (seq_p σss)).w - F wStar ≤
                (2 / 3 : ℝ) * (F (seq_p σss).w - F wStar))} := rfl
      rw [hpre]; exact hpi_outer.measurable_preimage _
    have hchain := pi_markov_chain_prob { w := w₀, precond := P_init, η := η_init } step Inv
      StepGood ⟨hw₀, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ by omega, by simp⟩
      (fun _ : Fin S ↦ δ / S) (fun _ ↦ by positivity) seq (fun _ ↦ rfl)
      (fun a s ↦ sketchySVRGMultiEpochStateSeq_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ s.isLt)
      (fun a b k hk ↦ sketchySVRGMultiEpochStateSeq_congr_lt _ _ _ _ _ _ _ _ _ _ _ _ _
        fun j hj ↦ by ext k'; simp [hk j hj])
      hstep_prob hstep_inv hmeas
    have hsum_eq : ∑ _s : Fin S, δ / (S : ℝ) = δ := by
      simp [Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := ℝ)).mpr hS_pos.ne')]
    rw [hsum_eq] at hchain
    exact hchain.trans (measureReal_mono fun ωss hωss ↦ hωss.2.2.2.trans hfinal_eps)

private lemma effectiveDim_const_smul_sqrt {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {ν B : ℝ} (hn : 0 < n) (hν : 0 < ν) (hB : 0 < B) :
    effectiveDim (diagonal (fun _ : Fin n ↦ Real.sqrt B) * A) ν = effectiveDim A (ν / B) := by
  set M_B : Matrix (Fin n) (Fin p) ℝ := diagonal (fun _ : Fin n ↦ Real.sqrt B) * A
  have hM_row (i : Fin n) : M_B i = Real.sqrt B • A i := by ext j; simp [M_B, diagonal_mul]
  have hgram : M_Bᵀ * M_B = B • (Aᵀ * A) := by
    ext j k
    simp only [Matrix.mul_apply, transpose_apply, hM_row, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply]
    simp_rw [mul_mul_mul_comm (Real.sqrt B) (A _ j) (Real.sqrt B) (A _ k),
      Real.mul_self_sqrt hB.le, ← Finset.mul_sum]
  set G : Matrix (Fin p) (Fin p) ℝ := Aᵀ * A + ((n : ℝ) * (ν / B)) • 1
  have hG_eq : M_Bᵀ * M_B + ((n : ℝ) * ν) • 1 = B • G := by
    dsimp only [G]; rw [hgram, smul_add, smul_smul, mul_left_comm, mul_div_cancel₀ _ hB.ne']
  have hG_pd : G.PosDef :=
    posDef_transpose_mul_self_add_smul_one A (mul_pos (Nat.cast_pos.mpr hn) (div_pos hν hB))
  have hinv_eq : (M_Bᵀ * M_B + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = B⁻¹ • G⁻¹ := by
    rw [hG_eq, inv_smul_posDef_real hG_pd hB]
  rw [effectiveDim_def, effectiveDim_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ridgeLeverageScore_eq_inv hn hν i, ridgeLeverageScore_eq_inv hn (div_pos hν hB) i,
    hinv_eq, hM_row]
  dsimp only [G]
  simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp [hB.ne']; rw [Real.sq_sqrt hB.le]

/-- **Fast local convergence for bounded GLMs (`cor:sksvrg_fast_glm`, `theory.tex` lines 679–688)**:
when `F` is a bounded `ν`-regularized GLM (`0 ≤ φ'' ≤ B`) with polynomially decaying singular
values, `ν = Θ(1 / n)`, and `glmCoherence ≤ χ_max`, running SketchySVRG Option I with
`b_g ≥ 911 * (1 + χ_max * (π / (2 β) / sin(π / (2 β))) * √K * √n) * log(784 * S / δ)` achieves
`F w_out - F wStar ≤ ε` with probability at least `1 - δ`. -/
theorem cor_sksvrg_fast_glm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 0 < n) (hb_pos : 0 < b_g) (e : Fin b_g ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' φ'' : Fin n → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {wStar w₀ : EuclideanSpace ℝ (Fin p)}
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (P_init : Matrix (Fin p) (Fin p) ℝ) (η_init : ℝ)
    {ν M B C β K χ_max ε₀ ε δ : ℝ} {S : ℕ}
    (hν : 0 < ν) (hM : 0 < M) (hB : 0 < B) (hC : 0 < C) (hβ : 1 ≤ β) (hK : 0 < K)
    (hKn1 : 1 ≤ K * n) (hε0 : 0 < ε₀) (hε6 : ε₀ ≤ 1 / 6) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hratio : C / ((n : ℝ) * ν) ≤ K * n)
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ' i) (φ'' i t) t)
    (hφ'' : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ φ'' i t ∧ φ'' i t ≤ B)
    (hdecay : ∀ j : Fin p,
      B * (toEuclideanLin A).singularValues j ^ 2 ≤ C * ((j : ℕ) + 1 : ℝ) ^ (-(2 * β)))
    (hF : ∀ x, F x = glmObjective A φ ν x)
    (hg_comp : ∀ i x,
      g_comp i x = gradient (fun w ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2) x)
    (hg_full : ∀ x, g_full x = gradient F x)
    (hHlip_comp : ∀ i : Fin n, PaperLib.Optimization.HasLipschitzHessian M
      (fun w : EuclideanSpace ℝ (Fin p) ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2))
    (hgrad0 : gradient F wStar = 0)
    (hχ : glmCoherence A φ'' ν (localNbhd F wStar ν M ε₀) ≤ χ_max)
    (hw₀ : w₀ ∈ localNbhd F wStar ν M ε₀) (hP : (updP 0 w₀).PosDef)
    (happrox : IsSpectralApprox ε₀ (updP 0 w₀) (Optimization.hessianMatrix F w₀))
    (hLR : getLR 0 (updP 0 w₀) = 1)
    (hS : S = Nat.ceil (3 * Real.log ((F w₀ - F wStar) / ε)))
    (hbg : 911 * (1 + χ_max * ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
      Real.sqrt K * Real.sqrt n) * Real.log (784 * (S : ℝ) / δ) ≤ b_g) :
    let μ_outer : Measure (Fin S → Fin 6 → Ω) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
    1 - δ ≤ μ_outer.real {ωss |
      F (sketchySVRGMultiEpochOptionI ({0} : Set ℕ) updP getLR g_comp g_full 6 S w₀
        (fun s k ↦ permBatch e (π (ωss s k))) P_init η_init) - F wStar ≤ ε} ∧
      sketchySVRGOptionIGradQueries S 6 n b_g = S * (n + 12 * b_g) := by
  let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun i w ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hF' : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x := fun x ↦ by
    rw [hF x, glmObjective_def, glmLoss_def]
    simp only [F_comp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hsc_comp : ∀ i : Fin n, StrongConvexOn univ ν (F_comp i) := fun i ↦ by
    have hφ_conv : ConvexOn ℝ univ (φ i) := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun t _ ↦ (hφ i t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ i t).hasDerivWithinAt) (fun t _ ↦ (hφ' i t).hasDerivWithinAt)
      (fun t _ ↦ (hφ'' i t).1)
    have hlin : (fun w : EuclideanSpace ℝ (Fin p) ↦ φ i ((A *ᵥ w.ofLp) i)) =
        φ i ∘ ⇑(innerSL ℝ (WithLp.toLp 2 (A i))).toLinearMap := by
      ext w; simp [EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct, mul_comm]
    rw [strongConvexOn_iff_convex]
    simpa [F_comp, hlin] using
      hφ_conv.comp_linearMap (innerSL ℝ (WithLp.toLp 2 (A i))).toLinearMap
  have hdeff_le : effectiveDim A (ν / B) ≤
      ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) * Real.sqrt K * Real.sqrt n := by
    rw [← effectiveDim_const_smul_sqrt A hn hν hB]
    exact effectiveDim_glm_le_sqrt_samples A (φ'' := fun _ _ ↦ B) 0 hn hν hB hC hβ hK hKn1
      hratio (fun _ ↦ ⟨hB.le, le_rfl⟩) hdecay
  have hχ_nn : 0 ≤ χ_max := (glmCoherence_nonneg A φ'' hν.le _).trans hχ
  have hdiss : hessianDissim F_comp (localNbhd F wStar ν M ε₀) ≤
      1 + χ_max * ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
        Real.sqrt K * Real.sqrt n := by
    refine (hessianDissim_glm_le A (localNbhd F wStar ν M ε₀) hn hν hB hφ hφ' hφ'').trans ?_
    have h1 := mul_le_mul hχ hdeff_le (effectiveDim_nonneg A (div_pos hν hB).le) hχ_nn
    linarith [mul_assoc χ_max (((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
      Real.sqrt K) (Real.sqrt n)]
  have hβ_pos : 0 < 2 * β := by linarith
  have hsin : 0 < Real.sin (Real.pi / (2 * β)) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos hβ_pos) ((div_lt_iff₀ hβ_pos).mpr (by nlinarith [Real.pi_pos]))
  have hτ1 : 1 ≤ 1 + χ_max * ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
      Real.sqrt K * Real.sqrt n := by
    have hterm : 0 ≤ χ_max * ((Real.pi / (2 * β)) / Real.sin (Real.pi / (2 * β))) *
        Real.sqrt K * Real.sqrt n := by positivity
    linarith
  exact thm_sksvrg_loc_con hn hb_pos e hπ updP getLR P_init η_init hν hM hε0 hε6 hε hδ0 hδ1
    hτ1 hF' hg_comp hg_full hsc_comp hHlip_comp hgrad0 hdiss hw₀ hP happrox hLR hS hbg

end MultiEpochAndGLM

end Papers.arxiv_2309_02014

end
