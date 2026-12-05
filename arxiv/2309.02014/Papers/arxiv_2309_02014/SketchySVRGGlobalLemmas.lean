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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_02014.Algorithms
public import Papers.arxiv_2309_02014.ExpectedSmoothness
public import Papers.arxiv_2309_02014.HessianDissimilarity

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global SketchySVRG Lemmas: Execution, Second-Moment, and One-Step Descent

Formalizes the multi-epoch Option II machinery and preliminary descent lemmas for SketchySVRG
(`alg:sksvrg`) from Section 4 (`theory.tex` lines 55–75, 588–645, 788–840) of Zachary Frangella,
Pratik Rathore, Shipu Zhao, and Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization
Methods by Incorporating Scalable Curvature Estimates*, `arXiv:2309.02014` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multi-epoch Option II execution**: `EpochSample`, `sketchySVRGOneEpochOptionII`,
   `sketchySVRGMultiEpochOptionII`, `sketchySVRGGradQueries`, lazy preconditioner constancy, and
   `assmSmoothSC_implies_quadRegular_and_dissim` (`assm:SmoothSC`, `assm:GoodPrecond`).
2. **Preconditioned SVRG variance bound (`lemma:second_mom_bound`)**: `svrg_second_moment_bound`
   and `svrg_second_moment_bound_quadRegular`.
3. **One-step bound (`lem:sksvrg_one_step`)**: `svrg_one_step_bound` and the compiled-source
   erratum counterexample `lemSksvrgOneStep_counterexample` for `\hat w^{(s-1)}` vs. `\hat w^{(s)}`.

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`).
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Multi-Epoch Option II Execution and Structural Bridges -/

section MultiEpoch

/-- One outer epoch's independent stochastic draw `(π, t)` for Option II of SketchySVRG
(`alg:sksvrg`): `m` inner minibatch permutations `Fin m → Equiv.Perm (Fin n)` and a uniformly
chosen snapshot index `t : Fin m`. -/
abbrev EpochSample (n m : ℕ) : Type := (Fin m → Equiv.Perm (Fin n)) × Fin m

/-- One `m`-step outer epoch `s` of SketchySVRG (`alg:sksvrg` lines 112–129) using Option II. -/
def sketchySVRGOneEpochOptionII {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st : SketchySVRGState p) (ep : EpochSample n m) : SketchySVRGState p :=
  let seq := sketchySVRGInnerStateSeq U updP getLR gF m s gFull st.w
    (fun k ↦ permBatch e (ep.1 k)) st.precond st.η
  { w := sketchySVRGOuterOptionII (fun k : Fin (m + 1) ↦ (seq k.val).w) ep.2,
    precond := (seq m).precond, η := (seq m).η }

/-- Definitional unfolding of `sketchySVRGOneEpochOptionII`. -/
theorem sketchySVRGOneEpochOptionII_def {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st : SketchySVRGState p) (ep : EpochSample n m) :
    sketchySVRGOneEpochOptionII U updP getLR gF m s gFull e st ep =
      let seq := sketchySVRGInnerStateSeq U updP getLR gF m s gFull st.w
        (fun k ↦ permBatch e (ep.1 k)) st.precond st.η
      { w := sketchySVRGOuterOptionII (fun k : Fin (m + 1) ↦ (seq k.val).w) ep.2,
        precond := (seq m).precond, η := (seq m).η } := rfl

@[simp] theorem sketchySVRGOneEpochOptionII_w {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st : SketchySVRGState p) (ep : EpochSample n m) :
    (sketchySVRGOneEpochOptionII U updP getLR gF m s gFull e st ep).w =
      (sketchySVRGInnerStateSeq U updP getLR gF m s gFull st.w
        (fun k ↦ permBatch e (ep.1 k)) st.precond st.η ep.2.val).w := by
  dsimp only [sketchySVRGOneEpochOptionII]; rw [sketchySVRGOuterOptionII_def]; rfl

@[simp] theorem sketchySVRGOneEpochOptionII_precond {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st : SketchySVRGState p) (ep : EpochSample n m) :
    (sketchySVRGOneEpochOptionII U updP getLR gF m s gFull e st ep).precond =
      (sketchySVRGInnerStateSeq U updP getLR gF m s gFull st.w
        (fun k ↦ permBatch e (ep.1 k)) st.precond st.η m).precond := rfl

@[simp] theorem sketchySVRGOneEpochOptionII_η {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st : SketchySVRGState p) (ep : EpochSample n m) :
    (sketchySVRGOneEpochOptionII U updP getLR gF m s gFull e st ep).η =
      (sketchySVRGInnerStateSeq U updP getLR gF m s gFull st.w
        (fun k ↦ permBatch e (ep.1 k)) st.precond st.η m).η := rfl

/-- Multi-epoch Option II execution of SketchySVRG across `S` outer epochs (`alg:sksvrg`). -/
def sketchySVRGMultiEpochOptionII {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st₀ : SketchySVRGState p) : ∀ S : ℕ, (Fin S → EpochSample n m) → SketchySVRGState p
  | 0, _ => st₀
  | S + 1, traj => sketchySVRGOneEpochOptionII U updP getLR gF m S gFull e
      (sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ S (Fin.init traj))
      (traj (Fin.last S))

@[simp] theorem sketchySVRGMultiEpochOptionII_zero {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st₀ : SketchySVRGState p) (traj : Fin 0 → EpochSample n m) :
    sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ 0 traj = st₀ := rfl

@[simp] theorem sketchySVRGMultiEpochOptionII_succ {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st₀ : SketchySVRGState p) (S : ℕ) (traj : Fin (S + 1) → EpochSample n m) :
    sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ (S + 1) traj =
      sketchySVRGOneEpochOptionII U updP getLR gF m S gFull e
        (sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ S (Fin.init traj))
        (traj (Fin.last S)) := rfl

/-- Snoc decomposition for `sketchySVRGMultiEpochOptionII`. -/
theorem sketchySVRGMultiEpochOptionII_snoc {n b_g p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (e : Fin b_g ↪ Fin n)
    (st₀ : SketchySVRGState p) (S : ℕ) (traj : Fin S → EpochSample n m) (ep : EpochSample n m) :
    sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ (S + 1) (Fin.snoc traj ep) =
      sketchySVRGOneEpochOptionII U updP getLR gF m S gFull e
        (sketchySVRGMultiEpochOptionII U updP getLR gF m gFull e st₀ S traj) ep := by
  rw [sketchySVRGMultiEpochOptionII_succ, Fin.init_snoc, Fin.snoc_last]

/-- Stochastic gradient query complexity `(S : ℝ) * (n + b_g * m)` of `S` epochs of
SketchySVRG (`thm:conv_SketchySVRG`). -/
def sketchySVRGGradQueries (n b_g m S : ℕ) : ℝ := (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * (m : ℝ))

/-- Definitional unfolding of `sketchySVRGGradQueries`. -/
theorem sketchySVRGGradQueries_def (n b_g m S : ℕ) :
    sketchySVRGGradQueries n b_g m S = (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * (m : ℝ)) := rfl

private lemma sketchySVRGInnerStep_eq {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gBar wHat : EuclideanSpace ℝ (Fin p)) (B : Finset (Fin n)) (globalIdx : ℕ)
    (st : SketchySVRGState p) :
    sketchySVRGInnerStep U updP getLR gF gBar wHat B globalIdx st =
      let P' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (updP globalIdx st.w)
        st.precond
      let η' := @ite _ (globalIdx ∈ U) (Classical.propDecidable _) (getLR globalIdx P') st.η
      { w := st.w - η' • P'⁻¹.toEuclideanLin (svrgGradEst gF (fun _ ↦ gBar) B st.w wHat),
        precond := P', η := η' } := rfl

private lemma sketchySVRGInnerStateSeq_succ {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (wHat : EuclideanSpace ℝ (Fin p))
    (B : Fin m → Finset (Fin n)) (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) (k : ℕ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ (k + 1) =
      let prev := sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k
      if hk : k < m then
        sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat (B ⟨k, hk⟩) (m * s + k) prev
      else prev := rfl

/-- Prefix congruence: the state of `sketchySVRGInnerStateSeq` at step `k` depends only on the
minibatches `B j` for `j.val < k`. -/
theorem sketchySVRGInnerStateSeq_congr_lt {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (wHat : EuclideanSpace ℝ (Fin p))
    {B₁ B₂ : Fin m → Finset (Fin n)} (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) {k : ℕ}
    (hB : ∀ j : Fin m, j.val < k → B₁ j = B₂ j) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B₁ P₀ η₀ k =
      sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B₂ P₀ η₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [sketchySVRGInnerStateSeq_succ, sketchySVRGInnerStateSeq_succ,
        ih fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)]
      by_cases hk : k < m <;> simp [hk, fun h ↦ hB ⟨k, h⟩ (Nat.lt_succ_self k)]

/-- Lazy intra-epoch preconditioner constancy: if no index `m * s + k` (`0 < k < m`) lies in `U`,
`getLR` constantly equals `η`, and `η₀ = η`, then throughout inner steps `1 ≤ k ≤ m` the active
preconditioner remains `P_s` and the step size remains `η`. -/
theorem sketchySVRGInnerStateSeq_const_precond {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (m s : ℕ)
    (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (wHat : EuclideanSpace ℝ (Fin p))
    (B : Fin m → Finset (Fin n)) (P₀ : Matrix (Fin p) (Fin p) ℝ) {η₀ η : ℝ} (hη₀ : η₀ = η)
    (hU : ∀ k : ℕ, 0 < k → k < m → m * s + k ∉ U)
    (hLR : ∀ j : ℕ, ∀ P' : Matrix (Fin p) (Fin p) ℝ, getLR j P' = η) :
    let P_s := @ite _ (m * s ∈ U) (Classical.propDecidable _) (updP (m * s) wHat) P₀
    let seq := sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀
    (∀ k : ℕ, 1 ≤ k → k ≤ m → (seq k).precond = P_s ∧ (seq k).η = η) ∧
      ∀ k : ℕ, (hk : k < m) → (seq (k + 1)).w = (seq k).w -
        η • P_s⁻¹.toEuclideanLin (svrgGradEst gF (fun _ ↦ gFull wHat) (B ⟨k, hk⟩)
          (seq k).w wHat) := by
  classical
  intro P_s seq
  have hseq0_w : (seq 0).w = wHat := rfl
  have hstep0 (hm : 0 < m) : (seq 1).precond = P_s ∧ (seq 1).η = η ∧
      (seq 1).w = (seq 0).w - η • P_s⁻¹.toEuclideanLin
        (svrgGradEst gF (fun _ ↦ gFull wHat) (B ⟨0, hm⟩) (seq 0).w wHat) := by
    rw [hseq0_w, show seq 1 = sketchySVRGInnerStep U updP getLR gF (gFull wHat) wHat (B ⟨0, hm⟩)
      (m * s + 0) { w := wHat, precond := P₀, η := η₀ } by
        dsimp only [seq]; rw [sketchySVRGInnerStateSeq_succ]; simp [hm]; rfl,
      sketchySVRGInnerStep_eq]
    by_cases h0U : m * s ∈ U <;> simp [P_s, h0U, hLR, hη₀]
  have hconst : ∀ k : ℕ, 1 ≤ k → k ≤ m → (seq k).precond = P_s ∧ (seq k).η = η := by
    intro k hk1 hkm
    induction k, hk1 using Nat.le_induction with
    | base => exact ⟨(hstep0 hkm).1, (hstep0 hkm).2.1⟩
    | succ k hk1 ih =>
        have hk_lt : k < m := hkm
        obtain ⟨hP_k, hη_k⟩ := ih (Nat.le_of_succ_le hkm)
        dsimp only [seq] at hP_k hη_k ⊢
        rw [sketchySVRGInnerStateSeq_succ]; simp only [hk_lt, ↓reduceDIte]
        rw [sketchySVRGInnerStep_eq]; simp [hU k hk1 hk_lt, hP_k, hη_k]
  refine ⟨hconst, fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact (hstep0 hk).2.2
  · obtain ⟨hP_k, hη_k⟩ := hconst k hk_pos hk.le
    dsimp only [seq] at hP_k hη_k ⊢
    rw [sketchySVRGInnerStateSeq_succ]; simp only [hk, ↓reduceDIte]
    rw [sketchySVRGInnerStep_eq]
    simp only [hU k hk_pos hk, ↓reduceIte]
    rw [hP_k, hη_k]

/-- A `ζ`-spectral approximation `P` to a positive definite matrix `H` is automatically symmetric
positive definite (`assm:GoodPrecond`). -/
theorem posDef_of_isSpectralApprox {p : ℕ} {ζ : ℝ} {P H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosDef) (happrox : IsSpectralApprox ζ P H) : P.PosDef := by
  have hP_herm : P.IsHermitian := by
    have hT : H - (1 - ζ) • Pᵀ = H - (1 - ζ) • P := by
      have h1 := (Matrix.le_iff.mp happrox.lower).isHermitian.eq
      have h2 : Hᵀ = H := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, h2] using h1
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact smul_right_injective (Matrix (Fin p) (Fin p) ℝ) happrox.one_sub_pos.ne'
      (sub_right_inj.mp hT)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun x hx ↦ ?_
  have hupp := (Matrix.le_iff.mp happrox.upper).dotProduct_mulVec_nonneg x
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hupp
  exact pos_of_mul_pos_right ((hH.dotProduct_mulVec_pos hx).trans_le hupp) happrox.one_add_pos.le

private lemma hasLipschitzGrad_add_half_norm_sq {p : ℕ} {L ν : ℝ} (hν : 0 < ν)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) :
    TauCeti.HasLipschitzGrad (L + ν) (fun w ↦ f w + (ν / 2) * ‖w‖ ^ 2)
      (gradient (fun w ↦ f w + (ν / 2) * ‖w‖ ^ 2)) := by
  have hdiff : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin p) ↦ f w + (ν / 2) * ‖w‖ ^ 2) :=
    (PaperLib.Optimization.HasLipschitzGrad.differentiable hsmooth).add
      (Differentiable.const_mul (fun w ↦ (hasStrictFDerivAt_norm_sq w).differentiableAt) _)
  have hgrad (w : EuclideanSpace ℝ (Fin p)) :
      gradient (fun u ↦ f u + (ν / 2) * ‖u‖ ^ 2) w = gradient f w + ν • w := by
    have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ (ν / 2) * ‖u‖ ^ 2)
        (innerSL ℝ (ν • w)) w :=
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (ν / 2)).congr_fderiv
        (by ext v; simp [smul_apply, innerSL_apply_apply]; ring)
    exact (hasGradientAt_iff_hasFDerivAt.2
      (((hsmooth.hasFDerivAt w).add hq).congr_fderiv (by ext v; simp))).gradient
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨by linarith [hsmooth.nonneg], hdiff, fun x y ↦ ?_⟩
  rw [hgrad x, hgrad y, show gradient f x + ν • x - (gradient f y + ν • y) =
    (gradient f x - gradient f y) + ν • (x - y) by rw [smul_sub]; abel]
  calc ‖(gradient f x - gradient f y) + ν • (x - y)‖
      ≤ ‖gradient f x - gradient f y‖ + ‖ν • (x - y)‖ := norm_add_le _ _
    _ ≤ L * ‖x - y‖ + ν * ‖x - y‖ :=
        add_le_add (hsmooth.lipschitz x y) (by rw [norm_smul, Real.norm_of_nonneg hν.le])
    _ = (L + ν) * ‖x - y‖ := by ring

/-- Bridge from `assm:SmoothSC` (`L_i`-smooth convex `f_i` with `L_i ≤ L_max` and `ν > 0`) to
global quadratic regularity and Hessian dissimilarity (`proposition:QuadRegConds` item 1 and
`lem:hess_sim`). -/
theorem assmSmoothSC_implies_quadRegular_and_dissim {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {ν L_max : ℝ} (hν : 0 < ν) {f_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {L : Fin n → ℝ}
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f_comp i))
    (hf_c2 : ∀ i : Fin n, ContDiff ℝ 2 (f_comp i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f_comp i) (gradient (f_comp i)))
    (hL_le : ∀ i : Fin n, L i ≤ L_max) :
    let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun i w ↦ f_comp i w + (ν / 2) * ‖w‖ ^ 2
    let F : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i w
    IsQuadRegular F Set.univ (ν / (L_max + ν)) ((L_max + ν) / ν) ∧
      (∀ i : Fin n, IsQuadRegular (F_comp i) Set.univ (ν / (L_max + ν)) ((L_max + ν) / ν)) ∧
      1 ≤ hessianDissim F_comp Set.univ ∧
      hessianDissim F_comp Set.univ ≤ min (n : ℝ) (1 + L_max / ν) := by
  intro F_comp F
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hνL : ν ≤ L_max + ν :=
    le_add_of_nonneg_left ((hf_smooth ⟨0, hn⟩).nonneg.trans (hL_le ⟨0, hn⟩))
  have hComp_sc (i : Fin n) : StrongConvexOn Set.univ ν (F_comp i) :=
    strongConvexOn_iff_convex.2 (by simpa [F_comp] using hf_conv i)
  have hComp_sm (i : Fin n) :
      TauCeti.HasLipschitzGrad (L_max + ν) (F_comp i) (gradient (F_comp i)) :=
    hasLipschitzGrad_add_half_norm_sq hν ((hf_smooth i).mono (hL_le i))
  have hComp_c2 (i : Fin n) : ContDiff ℝ 2 (F_comp i) := by
    have hq : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin p) ↦ (ν / 2) * ‖w‖ ^ 2) := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
    exact (hf_c2 i).add hq
  have hF_eq : F = fun w ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i w) + (ν / 2) * ‖w‖ ^ 2 := by
    ext w; simp only [F, F_comp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hF_sc : StrongConvexOn Set.univ ν F := by
    have hca : ConvexOn ℝ Set.univ (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i w) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab)
        (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq ?_
      simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hF_eq]; exact strongConvexOn_iff_convex.2 (by simpa using hca)
  have hF_c2 : ContDiff ℝ 2 F := (ContDiff.sum fun i _ ↦ hComp_c2 i).const_smul (n : ℝ)⁻¹
  have hF_sm : TauCeti.HasLipschitzGrad (L_max + ν) F (gradient F) := by
    have hgrad (w : EuclideanSpace ℝ (Fin p)) :
        gradient F w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F_comp i) w := by
      have h1 : HasFDerivAt F (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F_comp i) w)) w :=
        ((HasFDerivAt.fun_sum fun i _ ↦ (hComp_sm i).hasFDerivAt w).const_mul
          (n : ℝ)⁻¹).congr_fderiv (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
      exact (hasGradientAt_iff_hasFDerivAt.2 (h1.congr_fderiv (by ext v; simp))).gradient
    rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
    refine ⟨by linarith, hF_c2.differentiable (by decide), fun x y ↦ ?_⟩
    rw [hgrad x, hgrad y, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradient (F_comp i) x - gradient (F_comp i) y)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (F_comp i) x - gradient (F_comp i) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L_max + ν) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hComp_sm i).lipschitz x y)
            (by positivity)
      _ = (L_max + ν) * ‖x - y‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hdiss := hessianDissim_le_min f_comp Set.univ hn hp ⟨0, Set.mem_univ 0⟩ hν hf_conv
    hf_smooth hL_le fun w _ i ↦
      ((hf_c2 i).gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero w
  exact ⟨isQuadRegular_of_smooth_strongConvex convex_univ hν hνL
      (fun w _ ↦ (hF_c2.differentiable (by decide)) w)
      (fun w _ ↦ ((hF_c2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero) w)
      (by
        have heq : (fun w ↦ TauCeti.hessianOperator F w) = fderiv ℝ (gradient F) :=
          funext fun w ↦ (TauCeti.fderiv_gradient F w).symm
        rw [heq]
        exact ((hF_c2.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).continuousOn)
      (fun x _ y _ ↦ hF_sm.lipschitz x y) hF_sc,
    fun i ↦ isQuadRegular_of_smooth_strongConvex convex_univ hν hνL
      (fun w _ ↦ ((hComp_c2 i).differentiable (by decide)) w)
      (fun w _ ↦ (((hComp_c2 i).gradient_right (m := 1) le_rfl).differentiable one_ne_zero) w)
      (by
        have heq : (fun w ↦ TauCeti.hessianOperator (F_comp i) w) =
            fderiv ℝ (gradient (F_comp i)) :=
          funext fun w ↦ (TauCeti.fderiv_gradient (F_comp i) w).symm
        rw [heq]
        exact (((hComp_c2 i).gradient_right (m := 1) le_rfl).continuous_fderiv
          one_ne_zero).continuousOn)
      (fun x _ y _ ↦ (hComp_sm i).lipschitz x y) (hComp_sc i),
    hdiss.1, hdiss.2⟩

end MultiEpoch

/-! ### 2. Preconditioned SVRG Variance Bound (`lemma:second_mom_bound`) -/

section SecondMomentBound

private lemma hasFDerivAt_eq_zero_of_isMin {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {v wStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn F Set.univ wStar) (hd : HasFDerivAt F (innerSL ℝ v) wStar) : v = 0 := by
  have hloc : IsLocalMin (fun t : ℝ ↦ F (wStar + t • v)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (mem_univ (wStar + t • v))
  have hd0 : HasFDerivAt F (innerSL ℝ v) (wStar + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd
  have hline : HasDerivAt (fun t : ℝ ↦ wStar + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add wStar
  have hφ : HasDerivAt (fun t : ℝ ↦ F (wStar + t • v)) (‖v‖ ^ 2) 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      hd0.comp_hasDerivAt (0 : ℝ) hline
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hloc.hasDerivAt_eq_zero hφ))

private lemma grad_eq_avg_local {n p : ℕ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (x : EuclideanSpace ℝ (Fin p)) : g_full x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := by
  have hsum : HasFDerivAt F (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, g i x)) x := by
    rw [funext hF]
    exact ((HasFDerivAt.fun_sum fun i _ ↦ hd_comp i x).const_mul (n : ℝ)⁻¹).congr_fderiv
      (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
  set d := g_full x - (n : ℝ)⁻¹ • ∑ i : Fin n, g i x
  have hv := ContinuousLinearMap.ext_iff.mp ((hd_full x).unique hsum) d
  simp only [innerSL_apply_apply] at hv
  have hz : ⟪d, d⟫_ℝ = 0 := by dsimp only [d]; rw [inner_sub_left, hv, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

private lemma preconditioned_expected_smoothness_prob_psd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n)
    (hp : 0 < p) {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {P H₀ : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (hH₀ : H₀.PosDef) {ζ : ℝ}
    (happrox : IsSpectralApprox ζ P H₀)
    {H_comp_0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hH_comp : ∀ i, (H_comp_0 i).PosSemidef)
    {τ_star : ℝ} (hτ_pos : 0 < τ_star) (hH_dissim : ∀ i, H_comp_0 i ≤ τ_star • H₀)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u : ℝ} (hγ_i_pos : ∀ i, 0 < γ_u_i i)
    (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hub_comp : ∀ i u h, F_comp i (u + h) ≤
      F_comp i u + ⟪g i u, h⟫_ℝ + (γ_u_i i / 2) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ)
    (hγ_u_pos : 0 < γ_u)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (γ_u / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, Matrix.weightedNorm P⁻¹
        (minibatchGrad g (permBatch e (π ω)) w - minibatchGrad g (permBatch e (π ω)) w') ^ 2 ∂μ ≤
      2 * precondSmoothConst n b_g γ_u γ_max τ_star ζ *
        (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
  let breg := F w - F w' - ⟪g_full w', w - w'⟫_ℝ
  let c_rem := 2 * ((((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) *
    γ_max * (1 + ζ)) * breg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (|c_rem| + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let H_comp_δ : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ H_comp_0 i + δ • H₀
  have hH_comp_δ (i : Fin n) : (H_comp_δ i).PosDef := by
    dsimp only [H_comp_δ]; rw [add_comm]
    exact (hH₀.smul hδ_pos).add_posSemidef (hH_comp i)
  have hH_dissim_δ (i : Fin n) : H_comp_δ i ≤ (τ_star + δ) • H₀ := by
    have h1 := hH_dissim i; rw [Matrix.le_iff] at h1 ⊢
    simpa only [H_comp_δ, add_smul, add_sub_add_right_eq_sub] using h1
  have hub_comp_δ (i : Fin n) (u h : EuclideanSpace ℝ (Fin p)) :
      F_comp i (u + h) ≤ F_comp i u + ⟪g i u, h⟫_ℝ +
        (γ_u_i i / 2) * ⟪h, (H_comp_δ i).toEuclideanLin h⟫_ℝ := by
    have hnn := quadNormSq_nonneg_of_posSemidef hH₀.posSemidef h
    rw [quadNormSq_def] at hnn
    have hexp : ⟪h, (H_comp_δ i).toEuclideanLin h⟫_ℝ =
        ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ + δ * ⟪h, H₀.toEuclideanLin h⟫_ℝ := by
      simp [H_comp_δ, Matrix.toEuclideanLin, inner_add_right, real_inner_smul_right]
    rw [hexp]
    linarith [hub_comp i u h, mul_nonneg (half_pos (hγ_i_pos i)).le (mul_nonneg hδ_pos.le hnn)]
  have heps := preconditioned_expected_smoothness_prob hn hb_pos e hp hπ hP hH₀ happrox
    hH_comp_δ (by linarith) hH_dissim_δ hF hf_conv hd_comp hd_full hγ_i_pos hγ_i_le hub_comp_δ
    hγ_u_pos hub_full w w'
  have hconst_eq : 2 * precondSmoothConst n b_g γ_u γ_max (τ_star + δ) ζ * breg =
      2 * precondSmoothConst n b_g γ_u γ_max τ_star ζ * breg + δ * c_rem := by
    simp only [precondSmoothConst_def, c_rem, breg]; ring
  have hδ_le : δ * c_rem ≤ ε :=
    (mul_le_mul_of_nonneg_left ((le_abs_self c_rem).trans (le_add_of_nonneg_right zero_le_one))
      hδ_pos.le).trans_eq (div_mul_cancel₀ ε (by positivity))
  linarith

/-- **Preconditioned SVRG second-moment bound (`lemma:second_mom_bound`)**: for `2 ≤ n`,
`1 ≤ b_g ≤ n`, `0 < p`, global minimizer `wStar`, and `IsSpectralApprox ζ P H₀` with
`H_comp_0 i ≤ τ_star • H₀`,
`E [‖svrgGradEst g g_full (permBatch e (π ω)) w wHat‖_{P⁻¹}^2] ≤
  4 * precondSmoothConst n b_g γ_u γ_max τ_star ζ * ((F w - F wStar) + (F wHat - F wStar))`. -/
theorem svrg_second_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {P H₀ : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (hH₀ : H₀.PosDef) {ζ : ℝ}
    (happrox : IsSpectralApprox ζ P H₀)
    {H_comp_0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hH_comp : ∀ i, (H_comp_0 i).PosSemidef)
    {τ_star : ℝ} (hτ_pos : 0 < τ_star) (hH_dissim : ∀ i, H_comp_0 i ≤ τ_star • H₀)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u : ℝ} (hγ_i_pos : ∀ i, 0 < γ_u_i i)
    (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hub_comp : ∀ i u h, F_comp i (u + h) ≤
      F_comp i u + ⟪g i u, h⟫_ℝ + (γ_u_i i / 2) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ)
    (hγ_u_pos : 0 < γ_u)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (γ_u / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ)
    (w wHat : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, Matrix.weightedNorm P⁻¹
        (svrgGradEst g g_full (permBatch e (π ω)) w wHat) ^ 2 ∂μ ≤
      4 * precondSmoothConst n b_g γ_u γ_max τ_star ζ *
        ((F w - F wStar) + (F wHat - F wStar)) := by
  have hg_star : g_full wStar = 0 := hasFDerivAt_eq_zero_of_isMin hmin (hd_full wStar)
  let a : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin p) := fun σ ↦
    minibatchGrad g (permBatch e σ) w - minibatchGrad g (permBatch e σ) wStar
  let X : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin p) := fun σ ↦
    minibatchGrad g (permBatch e σ) wHat - minibatchGrad g (permBatch e σ) wStar
  have hsplit (σ : Equiv.Perm (Fin n)) :
      Matrix.weightedNorm P⁻¹ (svrgGradEst g g_full (permBatch e σ) w wHat) ^ 2 ≤
        2 * Matrix.weightedNorm P⁻¹ (a σ) ^ 2 +
          2 * Matrix.weightedNorm P⁻¹ (X σ - g_full wHat) ^ 2 := by
    rw [show svrgGradEst g g_full (permBatch e σ) w wHat = a σ + -(X σ - g_full wHat) by
      dsimp only [a, X]; rw [svrgGradEst_def]; abel]
    simpa only [Matrix.weightedNorm_neg, mul_add] using
      weightedNorm_add_sq_le_two_mul hP.inv.posSemidef (a σ) (-(X σ - g_full wHat))
  have hint_split :
      ∫ ω, Matrix.weightedNorm P⁻¹ (svrgGradEst g g_full (permBatch e (π ω)) w wHat) ^ 2 ∂μ ≤
        2 * (∫ ω, Matrix.weightedNorm P⁻¹ (a (π ω)) ^ 2 ∂μ) +
          2 * (∫ ω, Matrix.weightedNorm P⁻¹ (X (π ω) - g_full wHat) ^ 2 ∂μ) := by
    have hi1 := hπ.integrable_comp (fun σ ↦ Matrix.weightedNorm P⁻¹ (a σ) ^ 2)
    have hi2 := hπ.integrable_comp (fun σ ↦ Matrix.weightedNorm P⁻¹ (X σ - g_full wHat) ^ 2)
    have him := integral_mono (hπ.integrable_comp (fun σ ↦ Matrix.weightedNorm P⁻¹
      (svrgGradEst g g_full (permBatch e σ) w wHat) ^ 2))
      ((hi1.const_mul 2).add (hi2.const_mul 2)) (fun ω ↦ hsplit (π ω))
    have had := integral_add (hi1.const_mul 2) (hi2.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at had; exact him.trans_eq had
  have hmean : ∫ ω, X (π ω) ∂μ = g_full wHat := by
    simp_rw [show ∀ ω : Ω, X (π ω) =
      miniBatchAvg (fun i ↦ g i wHat - g i wStar) (permBatch e (π ω)) from
        fun ω ↦ minibatchGrad_sub_apply g (permBatch e (π ω)) wHat wStar]
    rw [integral_miniBatchAvg_permBatch_eq hb_pos e hπ, Finset.sum_sub_distrib, smul_sub,
      ← grad_eq_avg_local hF hd_comp hd_full wHat, ← grad_eq_avg_local hF hd_comp hd_full wStar,
      hg_star, sub_zero]
  have hvar : ∫ ω, Matrix.weightedNorm P⁻¹ (X (π ω) - g_full wHat) ^ 2 ∂μ ≤
      ∫ ω, Matrix.weightedNorm P⁻¹ (X (π ω)) ^ 2 ∂μ :=
    hmean ▸ weightedNorm_variance_le_second_moment_prob hπ hP.inv.posSemidef X
  have hes_w := preconditioned_expected_smoothness_prob_psd hn hb_pos e hp hπ hP hH₀ happrox
    hH_comp hτ_pos hH_dissim hF hf_conv hd_comp hd_full hγ_i_pos hγ_i_le hub_comp hγ_u_pos
    hub_full w wStar
  have hes_wHat := preconditioned_expected_smoothness_prob_psd hn hb_pos e hp hπ hP hH₀ happrox
    hH_comp hτ_pos hH_dissim hF hf_conv hd_comp hd_full hγ_i_pos hγ_i_le hub_comp hγ_u_pos
    hub_full wHat wStar
  rw [hg_star, inner_zero_left, sub_zero] at hes_w hes_wHat; linarith

/-- Bridge from quadratic regularity and Hessian dissimilarity to `svrg_second_moment_bound`
with `H₀ = Optimization.hessianMatrix F w_a` and
`H_comp_0 i = Optimization.hessianMatrix (F_comp i) w_a`. -/
theorem quadRegular_bridge {n p : ℕ} (hn : 0 < n)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (hF_gdiff : ∀ u, ∀ i, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hComp_psd : ∀ u, ∀ i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    {γ_u_i : Fin n → ℝ} {γ_u τ_star : ℝ}
    (hqrC : ∀ i, IsUpperQuadRegular (F_comp i) Set.univ (γ_u_i i))
    (hqrF : IsUpperQuadRegular F Set.univ γ_u)
    (hdissim : hessianDissim F_comp Set.univ ≤ τ_star) (w_a : EuclideanSpace ℝ (Fin p)) :
    (∀ i, Optimization.hessianMatrix (F_comp i) w_a ≤
        τ_star • Optimization.hessianMatrix F w_a) ∧
      (∀ i u h, F_comp i (u + h) ≤ F_comp i u + ⟪g i u, h⟫_ℝ +
        (γ_u_i i / 2) * ⟪h, (Optimization.hessianMatrix (F_comp i) w_a).toEuclideanLin h⟫_ℝ) ∧
      (∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ +
        (γ_u / 2) * ⟪h, (Optimization.hessianMatrix F w_a).toEuclideanLin h⟫_ℝ) := by
  have hgC (i : Fin n) (u : EuclideanSpace ℝ (Fin p)) : gradient (F_comp i) u = g i u :=
    (hasGradientAt_iff_hasFDerivAt.2 ((hd_comp i u).congr_fderiv (by ext v; simp))).gradient
  have hgF (u : EuclideanSpace ℝ (Fin p)) : gradient F u = g_full u :=
    (hasGradientAt_iff_hasFDerivAt.2 ((hd_full u).congr_fderiv (by ext v; simp))).gradient
  refine ⟨fun i ↦ hessianMatrix_le_of_hessianDissim_le hn hF
      (fun i x ↦ (hd_comp i x).differentiableAt) (fun u _ j ↦ hF_gdiff u j)
      (fun u _ j ↦ hComp_psd u j) (fun u _ ↦ hF_pd u) hdissim (mem_univ w_a) i,
    fun i u h ↦ ?_, fun u h ↦ ?_⟩
  · simpa only [add_sub_cancel_left, hgC i u, quadNormSq_def] using
      (hqrC i).2 w_a (mem_univ _) u (mem_univ _) (u + h) (mem_univ _)
  · simpa only [add_sub_cancel_left, hgF u, quadNormSq_def] using
      hqrF.2 w_a (mem_univ _) u (mem_univ _) (u + h) (mem_univ _)

/-- Quadratic-regularity and Hessian-dissimilarity specialization of `svrg_second_moment_bound`
with `H₀ = Optimization.hessianMatrix F w_a` and
`H_comp_0 i = Optimization.hessianMatrix (F_comp i) w_a`. -/
theorem svrg_second_moment_bound_quadRegular {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (w_a : EuclideanSpace ℝ (Fin p)) {ζ : ℝ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (hF_gdiff : ∀ u, ∀ i, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hComp_psd : ∀ u, ∀ i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    (happrox : IsSpectralApprox ζ P (Optimization.hessianMatrix F w_a))
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u τ_star : ℝ}
    (hγ_i_pos : ∀ i, 0 < γ_u_i i) (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hqrC : ∀ i, IsUpperQuadRegular (F_comp i) Set.univ (γ_u_i i))
    (hγ_u_pos : 0 < γ_u) (hqrF : IsUpperQuadRegular F Set.univ γ_u)
    (hτ_pos : 0 < τ_star) (hdissim : hessianDissim F_comp Set.univ ≤ τ_star)
    (w wHat : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, Matrix.weightedNorm P⁻¹
        (svrgGradEst g g_full (permBatch e (π ω)) w wHat) ^ 2 ∂μ ≤
      4 * precondSmoothConst n b_g γ_u γ_max τ_star ζ *
        ((F w - F wStar) + (F wHat - F wStar)) := by
  obtain ⟨hH_dissim, hub_comp, hub_full⟩ := quadRegular_bridge (by omega) hF hd_comp hd_full
    hF_gdiff hComp_psd hF_pd hqrC hqrF hdissim w_a
  exact svrg_second_moment_bound hn hb_pos e hp hπ hP (hF_pd w_a) happrox (hComp_psd w_a)
    hτ_pos hH_dissim hF hf_conv hd_comp hd_full hmin hγ_i_pos hγ_i_le hub_comp hγ_u_pos
    hub_full w wHat

end SecondMomentBound

/-! ### 3. One-Step Bound (`lem:sksvrg_one_step`) -/

section OneStepBound

private lemma convexOn_avg_local {n p : ℕ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (F_comp i)) : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [hF, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab)
    (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq ?_
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Exact symmetric positive-semidefinite quadratic objectives are globally convex. -/
theorem convexOn_quadraticObj {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosSemidef)
    (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) : ConvexOn ℝ Set.univ (quadraticObj Q b c) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hnn := mul_nonneg (by positivity : 0 ≤ s * t * (1 / 2 : ℝ))
    (quadNormSq_nonneg_of_posSemidef hQ (x - y))
  have hsym : ⟪x, Q.toEuclideanLin y⟫_ℝ = ⟪y, Q.toEuclideanLin x⟫_ℝ := by
    rw [real_inner_comm]; exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian) y x
  simp only [quadraticObj_def, quadNormSq_def, smul_eq_mul, map_add, map_smul, map_sub,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at hnn ⊢
  rw [hsym, show s = 1 - t by linarith] at hnn ⊢; nlinarith

private lemma weightedNorm_sub_step_sq {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (η : ℝ) (w wStar v : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm P ((w - η • P⁻¹.toEuclideanLin v) - wStar) ^ 2 =
      Matrix.weightedNorm P (w - wStar) ^ 2 - 2 * η * ⟪v, w - wStar⟫_ℝ +
        η ^ 2 * Matrix.weightedNorm P⁻¹ v ^ 2 := by
  set d := w - wStar; set u := P⁻¹.toEuclideanLin v
  have hP_sym (a b : EuclideanSpace ℝ (Fin p)) :
      ⟪a, P.toEuclideanLin b⟫_ℝ = ⟪P.toEuclideanLin a, b⟫_ℝ :=
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian) a b).symm
  have hPPinv : P.toEuclideanLin u = v := by
    simpa only [u, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hP.det_pos.ne' v
  have h1 : ⟪d, P.toEuclideanLin u⟫_ℝ = ⟪v, d⟫_ℝ := by rw [hPPinv, real_inner_comm]
  have h2 : ⟪u, P.toEuclideanLin d⟫_ℝ = ⟪v, d⟫_ℝ := by rw [hP_sym, hPPinv]
  have h3 : ⟪u, P.toEuclideanLin u⟫_ℝ = ⟪v, u⟫_ℝ := by rw [hP_sym, hPPinv]
  rw [show (w - η • u) - wStar = d - η • u by dsimp only [d]; abel,
    ← quadNormSq_eq_weightedNorm_sq hP.posSemidef, ← quadNormSq_eq_weightedNorm_sq hP.posSemidef,
    ← quadNormSq_eq_weightedNorm_sq hP.inv.posSemidef, quadNormSq_def, quadNormSq_def,
    quadNormSq_def]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2, h3]
  ring

/-- **One-step preconditioned SVRG descent bound (`lem:sksvrg_one_step`, corrected `wHat`)**:
under `0 ≤ η` and the hypotheses of `svrg_second_moment_bound`,
`E[‖w_next - wStar‖_P^2] ≤ ‖w - wStar‖_P^2 + 2 η (2 η L_P - 1) (F w - F wStar) +
  4 η^2 L_P (F wHat - F wStar)`. -/
theorem svrg_one_step_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {P H₀ : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (hH₀ : H₀.PosDef) {ζ : ℝ}
    (happrox : IsSpectralApprox ζ P H₀)
    {H_comp_0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hH_comp : ∀ i, (H_comp_0 i).PosSemidef)
    {τ_star : ℝ} (hτ_pos : 0 < τ_star) (hH_dissim : ∀ i, H_comp_0 i ≤ τ_star • H₀)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u : ℝ} (hγ_i_pos : ∀ i, 0 < γ_u_i i)
    (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hub_comp : ∀ i u h, F_comp i (u + h) ≤
      F_comp i u + ⟪g i u, h⟫_ℝ + (γ_u_i i / 2) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ)
    (hγ_u_pos : 0 < γ_u)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (γ_u / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ)
    {η : ℝ} (hη : 0 ≤ η) (w wHat : EuclideanSpace ℝ (Fin p)) :
    let L_P := precondSmoothConst n b_g γ_u γ_max τ_star ζ
    let w_next : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      w - η • P⁻¹.toEuclideanLin (svrgGradEst g g_full (permBatch e (π ω)) w wHat)
    ∫ ω, Matrix.weightedNorm P (w_next ω - wStar) ^ 2 ∂μ ≤
      Matrix.weightedNorm P (w - wStar) ^ 2 +
        2 * η * (2 * η * L_P - 1) * (F w - F wStar) +
        4 * η ^ 2 * L_P * (F wHat - F wStar) := by
  intro L_P w_next
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hprob : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  let v : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun σ ↦ svrgGradEst g g_full (permBatch e σ) w wHat
  have hint_eq : ∫ ω, Matrix.weightedNorm P (w_next ω - wStar) ^ 2 ∂μ =
      Matrix.weightedNorm P (w - wStar) ^ 2 - 2 * η * ∫ ω, ⟪v (π ω), w - wStar⟫_ℝ ∂μ +
        η ^ 2 * ∫ ω, Matrix.weightedNorm P⁻¹ (v (π ω)) ^ 2 ∂μ := by
    simp_rw [show ∀ ω, Matrix.weightedNorm P (w_next ω - wStar) ^ 2 =
      Matrix.weightedNorm P (w - wStar) ^ 2 - 2 * η * ⟪v (π ω), w - wStar⟫_ℝ +
        η ^ 2 * Matrix.weightedNorm P⁻¹ (v (π ω)) ^ 2 from
      fun ω ↦ weightedNorm_sub_step_sq hP η w wStar (v (π ω))]
    have hc := integrable_const (μ := μ) (Matrix.weightedNorm P (w - wStar) ^ 2)
    have hi_in := hπ.integrable_comp (fun σ ↦ 2 * η * ⟪v σ, w - wStar⟫_ℝ)
    have hi_v2 := hπ.integrable_comp (fun σ ↦ η ^ 2 * Matrix.weightedNorm P⁻¹ (v σ) ^ 2)
    have hadd := integral_add (hc.sub hi_in) hi_v2
    have hsub := integral_sub hc hi_in
    rw [integral_const, probReal_univ, one_smul] at hsub
    have hcm1 := integral_const_mul (μ := μ) (2 * η) (fun ω ↦ ⟪v (π ω), w - wStar⟫_ℝ)
    have hcm2 := integral_const_mul (μ := μ) (η ^ 2)
      (fun ω ↦ Matrix.weightedNorm P⁻¹ (v (π ω)) ^ 2)
    dsimp only [Function.comp_def, Pi.sub_apply, Pi.add_apply] at hadd hsub; linarith
  have hunbiased : ∫ ω, ⟪v (π ω), w - wStar⟫_ℝ ∂μ = ⟪g_full w, w - wStar⟫_ℝ := by
    rw [hπ.integral_comp (fun σ ↦ ⟪v σ, w - wStar⟫_ℝ), smul_eq_mul, ← sum_inner,
      ← real_inner_smul_left,
      avg_permBatch_eq_avg_powersetCard e (fun B ↦ svrgGradEst g g_full B w wHat),
      svrgGradEst_avg_powersetCard_eq hb_pos hb_le g g_full w wHat
        (grad_eq_avg_local hF hd_comp hd_full wHat),
      ← grad_eq_avg_local hF hd_comp hd_full w]
  have hconv_ineq : F w - F wStar ≤ ⟪g_full w, w - wStar⟫_ℝ := by
    have h1 := (convexOn_avg_local hF hf_conv).add_inner_le_of_hasFDerivAt (hd_full w) wStar
    rw [show wStar - w = -(w - wStar) by abel, inner_neg_right] at h1; linarith
  have hsec := svrg_second_moment_bound hn hb_pos e hp hπ hP hH₀ happrox hH_comp hτ_pos hH_dissim
    hF hf_conv hd_comp hd_full hmin hγ_i_pos hγ_i_le hub_comp hγ_u_pos hub_full w wHat
  rw [hint_eq, hunbiased]
  nlinarith [mul_le_mul_of_nonneg_left hsec (sq_nonneg η)]

/-- **Compiled-source counterexample for `lem:sksvrg_one_step`** (`theory.tex:833`,
`arXiv:2309.02014`): when `w = wStar = wHat_prev = 0` and `wHat ≠ 0`, the printed last term
`4 η² L_P [F(wHat_prev) - F(wStar)]` makes the RHS equal `0`, strictly smaller than the
strictly positive LHS expected squared error. -/
theorem lemSksvrgOneStep_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → Equiv.Perm (Fin 2))
      (e : Fin 1 ↪ Fin 2) (P H₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (H_comp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w wStar wHat wHat_prev : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      IsUniformFintype π μ ∧ P.PosDef ∧ H₀.PosDef ∧ IsSpectralApprox (1 / 2) P H₀ ∧
        H_comp 0 ≠ H_comp 1 ∧ (∀ i, (H_comp i).PosDef) ∧
        (∀ i, H_comp i ≤ (3 / 2 : ℝ) • H₀) ∧
        (∀ x, F x = (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i x) ∧
        (∀ i, ConvexOn ℝ Set.univ (F_comp i)) ∧
        (∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x) ∧
        (∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x) ∧
        H₀ = Optimization.hessianMatrix F wStar ∧
        (∀ i, H_comp i = Optimization.hessianMatrix (F_comp i) wStar) ∧
        IsQuadRegular F Set.univ 1 1 ∧
        (∀ i, IsQuadRegular (F_comp i) Set.univ 1 1) ∧
        (∀ i u h, F_comp i (u + h) ≤
          F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, (H_comp i).toEuclideanLin h⟫_ℝ) ∧
        (∀ u h, F (u + h) ≤
          F u + ⟪g_full u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, H₀.toEuclideanLin h⟫_ℝ) ∧
        IsMinOn F Set.univ wStar ∧ 0 < η ∧
        2 * η * precondSmoothConst 2 1 1 1 (3 / 2) (1 / 2) < 1 ∧
        Matrix.weightedNorm P (w - wStar) ^ 2 +
            2 * η * (2 * η * precondSmoothConst 2 1 1 1 (3 / 2) (1 / 2) - 1) * (F w - F wStar) +
            4 * η ^ 2 * precondSmoothConst 2 1 1 1 (3 / 2) (1 / 2) * (F wHat_prev - F wStar) <
          ∫ ω, Matrix.weightedNorm P
            ((w - η • P⁻¹.toEuclideanLin
              (svrgGradEst g g_full (permBatch e (π ω)) w wHat)) - wStar) ^ 2 ∂μ := by
  let mSpace : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let H_comp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![3, 1], diagonal ![1, 3]]
  let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ quadraticObj (H_comp i) 0 0
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i x
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ (H_comp i).toEuclideanLin x
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
  let wHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let η : ℝ := 1 / 16
  have hP : P.PosDef := (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have happrox : IsSpectralApprox (1 / 2) P P := by
    rw [isSpectralApprox_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · rw [show P - (1 - 1 / 2 : ℝ) • P = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        dsimp only [P]; rw [smul_smul, ← sub_smul]; norm_num]; exact PosSemidef.one
    · rw [show (1 + 1 / 2 : ℝ) • P - P = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        dsimp only [P]; rw [smul_smul, ← sub_smul]; norm_num]; exact PosSemidef.one
  have hH_comp (i : Fin 2) : (H_comp i).PosDef := by
    fin_cases i <;> exact PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hH_dissim (i : Fin 2) : H_comp i ≤ (3 / 2 : ℝ) • P := by
    rw [Matrix.le_iff, show (3 / 2 : ℝ) • P - H_comp i =
        diagonal (if i = 0 then ![0, 2] else ![2, 0]) by
      fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [P, H_comp] <;> norm_num]
    fin_cases i <;> exact PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hF_eq (u : EuclideanSpace ℝ (Fin 2)) : F u = ‖u‖ ^ 2 := by
    have hsum : H_comp 0 + H_comp 1 = (4 : ℝ) • 1 := by
      ext j k; fin_cases j <;> fin_cases k <;> simp [H_comp] <;> norm_num
    dsimp only [F, F_comp, quadraticObj_def]; simp only [inner_zero_left, add_zero]
    rw [Fin.sum_univ_two, ← mul_add, ← quadNormSq_def, ← quadNormSq_def, ← quadNormSq_add_left,
      hsum, quadNormSq_smul_left, quadNormSq_one]; ring
  have hF_quad : F = quadraticObj P 0 0 := by
    ext u
    rw [hF_eq, quadraticObj_def, inner_zero_left, add_zero, ← quadNormSq_def,
      show P = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      quadNormSq_smul_left, quadNormSq_one]
    ring
  have hd_comp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x := by
    simpa [F_comp, g] using hasFDerivAt_quadraticObj (hH_comp i).isHermitian.isSymm 0 0 x
  have hub_comp (i : Fin 2) (u h : EuclideanSpace ℝ (Fin 2)) :
      F_comp i (u + h) ≤
        F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, (H_comp i).toEuclideanLin h⟫_ℝ := by
    have hsym := (hH_comp i).isHermitian.isSymm
    have htay := quadraticObj_taylor_exact hsym 0 0 u (u + h)
    have hgrad : gradient (quadraticObj (H_comp i) 0 0) u = g i u := by
      rw [gradient_quadraticObj hsym, add_zero]
    rw [add_sub_cancel_left, hgrad, quadNormSq_def] at htay
    exact le_of_eq htay
  have hub_full (u h : EuclideanSpace ℝ (Fin 2)) :
      F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, P.toEuclideanLin h⟫_ℝ := by
    have hsym := hP.isHermitian.isSymm
    have htay := quadraticObj_taylor_exact hsym 0 0 u (u + h)
    have hgrad : gradient (quadraticObj P 0 0) u = g_full u := by
      rw [gradient_quadraticObj hsym, add_zero]
      ext j
      simp [P, g_full]
    rw [hF_quad]
    rw [add_sub_cancel_left, hgrad, quadNormSq_def] at htay
    exact le_of_eq htay
  have hL : precondSmoothConst 2 1 1 1 (3 / 2) (1 / 2) = 9 / 4 := by
    norm_num [precondSmoothConst_def]
  have hP_inv : P⁻¹ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using inv_smul_posDef_real (PosDef.one (n := Fin 2) (R := ℝ)) (by norm_num : (0 : ℝ) < 2)
  have hlow (σ : Equiv.Perm (Fin 2)) : η ^ 2 / 2 ≤ Matrix.weightedNorm P
      ((0 - η • P⁻¹.toEuclideanLin (svrgGradEst g g_full (permBatch e σ) 0 wHat)) - 0) ^ 2 := by
    set u := 0 - η • P⁻¹.toEuclideanLin (svrgGradEst g g_full (permBatch e σ) 0 wHat)
    have hu_wn : Matrix.weightedNorm P (u - 0) ^ 2 = 2 * ‖u‖ ^ 2 := by
      rw [sub_zero, ← quadNormSq_eq_weightedNorm_sq hP.posSemidef,
        show P = (2 : ℝ) • 1 from rfl, quadNormSq_smul_left, quadNormSq_one]
    have hsvrg : svrgGradEst g g_full (permBatch e σ) 0 wHat = -g (σ 0) wHat + g_full wHat := by
      have hg0 (i : Fin 2) : g i 0 = 0 := by simp [g]
      simp [svrgGradEst_def, minibatchGrad_permBatch, e, hg0]
    have hu_eq : u = -((η / 2) • (-g (σ 0) wHat + g_full wHat)) := by
      ext j; simp [u, hsvrg, hP_inv, Matrix.toEuclideanLin]; ring
    have hu0 : |u.ofLp 0| = η / 2 := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hu_eq
      simp only [g, g_full, wHat, Matrix.toEuclideanLin, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.add_apply, Matrix.toLpLin_apply, Fin.isValue] at h0
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ <;>
        (rw [hσ] at h0; simp [H_comp, mulVec, dotProduct] at h0)
      · rw [show u.ofLp 0 = η / 2 by linarith, abs_of_nonneg (by norm_num [η])]
      · rw [show u.ofLp 0 = -(η / 2) by linarith, abs_neg, abs_of_nonneg (by norm_num [η])]
    have hsq_ge : (η / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← hu0, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [hu_wn]; linarith
  have hpos_int : 0 < ∫ ω, Matrix.weightedNorm P ((0 - η • P⁻¹.toEuclideanLin
      (svrgGradEst g g_full (permBatch e (id ω)) 0 wHat)) - 0) ^ 2 ∂μ := by
    rw [hπ.integral_comp (fun σ ↦ Matrix.weightedNorm P ((0 - η • P⁻¹.toEuclideanLin
      (svrgGradEst g g_full (permBatch e σ) 0 wHat)) - 0) ^ 2), smul_eq_mul]
    exact mul_pos (by positivity) (Finset.sum_pos (fun σ _ ↦ lt_of_lt_of_le (by norm_num [η])
      (hlow σ)) Finset.univ_nonempty)
  refine ⟨Equiv.Perm (Fin 2), mSpace, μ, id, e, P, P, H_comp, F_comp, F, g, g_full,
    0, 0, wHat, 0, η, hπ, hP, hP, happrox,
    fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [H_comp] at h00,
    hH_comp, hH_dissim, fun _ ↦ rfl, fun i ↦ convexOn_quadraticObj (hH_comp i).posSemidef 0 0,
    hd_comp,
    fun x ↦ (funext hF_eq ▸ (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv
      (by ext v; simp [g_full]),
    by rw [hF_quad, hessianMatrix_quadraticObj hP.isHermitian.isSymm],
    fun i ↦ (hessianMatrix_quadraticObj (hH_comp i).isHermitian.isSymm 0 0 0).symm,
    by rw [hF_quad]; exact (isQuadRegular_quadratic hP 0 0).1,
    fun i ↦ (isQuadRegular_quadratic (hH_comp i) 0 0).1,
    hub_comp, hub_full,
    fun x _ ↦ by change F 0 ≤ F x; rw [hF_eq, hF_eq]; simp,
    by norm_num [η], by rw [hL]; norm_num [η], ?_⟩
  simpa using hpos_int

end OneStepBound

end Papers.arxiv_2309_02014

end
