/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.WeightedSpace

/-!
# Original RCMC Method and Equivalence with Type A Contraction

Formalizes Section B of
`supplement.tex` (arXiv:2312.05470):

1. **Original RCMC algorithm (, lines 122–171)**: `origSigma`,
   `origUpdateOmega`, `origUpdateP`, `origOutputQ`, `origUpdateK`, `OrigRCMCState`,
   arbitrary-tie-breaking `r`-step execution trace `OrigRCMCTrace`, and deterministic greedy
   procedure `algOriginalRun` on `[LinearOrder ι]`.
2. **Schur-complement representation & rank bound (, lines 178–222)**:
   `lem_original_K_schur`, `lem_original_K_schur_part1`, `origRCMCTrace_steps_le_rank`,
   `origRCMCTrace_steps_eq_rank_of_offDiag_le_zero`, and `exists_tmax_algOriginalRun_steps_eq_rank`.
3. **Elimination matrices and `Ω^{(k)}, p^{(k)}` formulas (,
   lines 226–315)**: `origElimMatrix`, `origRCMCTrace_omega_eq_elimProd`,
   `origRCMCTrace_elimProd_mul_K`, and `lem_original_omega_p`.
4. **Equivalence with Type A RCMC (, lines 323–357)**:
   `rcmcOmega_mulVec_pi`, `diagonal_rcmcOmega_mulVec_pi`, `origOutputQ_eq_matrix_mulVec`,
   `thm_original_equivalence`, and concrete `Fin 3` witness `originalRCMC_pos_witness_fin_three`.

## Formalization notes

* `supplement.tex:182, 202`: `σ^{(k)} = -(K^{(k-1)}_{jj})⁻¹ > 0` (missing minus sign; used with
  minus on lines 211 and 253).
* `supplement.tex:212, 217`: `s^{(k)}_i` has `s^{(k-1)}_i / s^{(k-1)}_j` multiplying
  `D^{(k-1)}_{j i} / D^{(k-1)}_{j j}` in the denominator, and line 254 cancels `s^{(k-1)}_j`
  rather than `s^{(k)}_j`.
* `supplement.tex:352, 356`: `diag(Ω π) = (V_{TT})⁻¹ Π_T` (missing inverse on `V_{TT}`), and
  `q^{(k)} = V p` (rather than `V p^{(k)}`).
-/

public section
noncomputable section
open scoped Matrix

namespace Papers.arxiv_2312_05470

/-! ### 1. Original RCMC Iteration Step, Trace, and Greedy Procedure -/

/-- Reindex a complement-block index along a set equality `S₁ = S₂`. -/
def complCast {ι : Type*} [Fintype ι] [DecidableEq ι] {S₁ S₂ : Finset ι} (h : S₁ = S₂)
    (x : (S₁ᶜ : Finset ι)) : (S₂ᶜ : Finset ι) := ⟨x.1, h ▸ x.2⟩
@[simp] theorem complCast_val {ι : Type*} [Fintype ι] [DecidableEq ι] {S₁ S₂ : Finset ι}
    (h : S₁ = S₂) (x : (S₁ᶜ : Finset ι)) : (complCast h x : ι) = x.1 := by
  dsimp [complCast]

/-- Inclusion `((insert j.1 S)ᶜ : Finset ι) → (Sᶜ : Finset ι)` dropping `j` from `Sᶜ`. -/
def complInsertIncl {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (j : (Sᶜ : Finset ι))
    (x : ((insert j.1 S)ᶜ : Finset ι)) : (Sᶜ : Finset ι) :=
  ⟨x.1, Finset.mem_compl.mpr fun hx ↦ Finset.mem_compl.mp x.2 (Finset.mem_insert_of_mem hx)⟩
@[simp, grind =] theorem complInsertIncl_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (j : (Sᶜ : Finset ι)) (x : ((insert j.1 S)ᶜ : Finset ι)) :
    (complInsertIncl S j x : ι) = x.1 := by rfl
theorem complInsertIncl_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (j : (Sᶜ : Finset ι)) (x : ((insert j.1 S)ᶜ : Finset ι)) : complInsertIncl S j x ≠ j :=
  fun h ↦ Finset.mem_compl.mp x.2 <| by
    have hv := congrArg (Subtype.val : (Sᶜ : Finset ι) → ι) h
    simp only [complInsertIncl_val] at hv; rw [hv]; exact Finset.mem_insert_self j.1 S

/-- Normalization factor `σ^{(k)} = (∑_{i ∈ T^{(k)}} K^{(k-1)}_{i j})⁻¹` (`\eqref{def:sigma}`). -/
def origSigma {τ : Type*} [Fintype τ] [DecidableEq τ] (K_prev : Matrix τ τ ℝ) (j : τ) : ℝ :=
  (∑ i : {x : τ // x ≠ j}, K_prev i.1 j)⁻¹
theorem origSigma_def {τ : Type*} [Fintype τ] [DecidableEq τ] (K_prev : Matrix τ τ ℝ) (j : τ) :
    origSigma K_prev j = (∑ i : {x : τ // x ≠ j}, K_prev i.1 j)⁻¹ := by rfl

/-- Output distribution `q^{(k)}` from `Ω^{(k)}`, `p^{(k)}`, `π` (`line:original-q`). -/
def origOutputQ {ι τ : Type*} [Fintype ι] [Fintype τ] (Ω_cur : Matrix τ ι ℝ) (p_cur : τ → ℝ)
    (π : ι → ℝ) (j : ι) : ℝ := ∑ i : τ, p_cur i * (Ω_cur i j * π j) / (∑ l : ι, Ω_cur i l * π l)
theorem origOutputQ_def {ι τ : Type*} [Fintype ι] [Fintype τ] (Ω_cur : Matrix τ ι ℝ)
    (p_cur : τ → ℝ) (π : ι → ℝ) (j : ι) : origOutputQ Ω_cur p_cur π j =
      ∑ i : τ, p_cur i * (Ω_cur i j * π j) / (∑ l : ι, Ω_cur i l * π l) := by rfl

/-- Internal state `(S^{(k)}, K^{(k)}, Ω^{(k)}, p^{(k)})` of . -/
structure OrigRCMCState (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Current contracted (steady) state set `S^{(k)}`. -/
  S : Finset ι
  /-- Current super-state rate constant matrix `K^{(k)} ∈ ℝ^{T^{(k)} × T^{(k)}}`. -/
  K_cur : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ
  /-- Current super-state contribution matrix `Ω^{(k)} ∈ ℝ^{T^{(k)} × ι}`. -/
  Omega : Matrix (Sᶜ : Finset ι) ι ℝ
  /-- Current super-state population vector `p^{(k)} ∈ ℝ^{T^{(k)}}`. -/
  p_cur : (Sᶜ : Finset ι) → ℝ

/-- Valid argmax step condition (`line:original-argmax`, `line:original-t`). -/
def IsOrigArgmaxStep {τ : Type*} (K_prev : Matrix τ τ ℝ) (t_max : ℝ) (i j : τ) : Prop :=
  i ≠ j ∧ 0 < K_prev i j ∧ (K_prev i j)⁻¹ ≤ t_max ∧ ∀ a b : τ, a ≠ b → K_prev a b ≤ K_prev i j
theorem isOrigArgmaxStep_def {τ : Type*} (K_prev : Matrix τ τ ℝ) (t_max : ℝ) (i j : τ) :
    IsOrigArgmaxStep K_prev t_max i j ↔
      i ≠ j ∧ 0 < K_prev i j ∧ (K_prev i j)⁻¹ ≤ t_max ∧
        ∀ a b : τ, a ≠ b → K_prev a b ≤ K_prev i j := Iff.rfl

/-- Off-diagonal index pairs `{(a, b) | a ≠ b}` on a finite type `τ`. -/
def offDiagPairs (τ : Type*) [Fintype τ] [DecidableEq τ] : Finset (τ × τ) :=
  Finset.univ.filter fun x ↦ x.1 ≠ x.2
private def lexMinPair {τ : Type*} [LinearOrder τ] (A : Finset (τ × τ)) (hA : A.Nonempty) :
    τ × τ := ofLex ((A.image (toLex : τ × τ → τ ×ₗ τ)).min' (hA.image toLex))
private lemma lexMinPair_mem {τ : Type*} [LinearOrder τ] {A : Finset (τ × τ)} (hA : A.Nonempty) :
    lexMinPair A hA ∈ A := by
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (toLex : τ × τ → τ ×ₗ τ)))
  change ofLex ((A.image (toLex : τ × τ → τ ×ₗ τ)).min' (hA.image toLex)) ∈ A
  rw [← hfx, ofLex_toLex]; exact hx

section StepUpdates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step update of `Ω` (`line:original-omega`, `supplement.tex:136`). -/
def origUpdateOmega (S : Finset ι) (Ω_prev : Matrix (Sᶜ : Finset ι) ι ℝ)
    (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι)) :
    Matrix ((insert j.1 S)ᶜ : Finset ι) ι ℝ := Matrix.of fun i l ↦
  Ω_prev (complInsertIncl S j i) l +
    origSigma K_prev j * K_prev (complInsertIncl S j i) j * Ω_prev j l
@[simp, grind =] theorem origUpdateOmega_apply (S : Finset ι)
    (Ω_prev : Matrix (Sᶜ : Finset ι) ι ℝ) (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ)
    (j : (Sᶜ : Finset ι)) (i : ((insert j.1 S)ᶜ : Finset ι)) (l : ι) :
    origUpdateOmega S Ω_prev K_prev j i l = Ω_prev (complInsertIncl S j i) l +
      origSigma K_prev j * K_prev (complInsertIncl S j i) j * Ω_prev j l := by rfl

/-- One-step update of super-state population `p` (`line:original-p`, `supplement.tex:137`). -/
def origUpdateP (S : Finset ι) (p_prev : (Sᶜ : Finset ι) → ℝ)
    (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι)) :
    ((insert j.1 S)ᶜ : Finset ι) → ℝ := fun i ↦
  p_prev (complInsertIncl S j i) +
    origSigma K_prev j * K_prev (complInsertIncl S j i) j * p_prev j
@[simp, grind =] theorem origUpdateP_apply (S : Finset ι) (p_prev : (Sᶜ : Finset ι) → ℝ)
    (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι))
    (i : ((insert j.1 S)ᶜ : Finset ι)) :
    origUpdateP S p_prev K_prev j i = p_prev (complInsertIncl S j i) +
      origSigma K_prev j * K_prev (complInsertIncl S j i) j * p_prev j := by rfl

/-- One-step update of `K^{(k)}` (`line:original-K`, `supplement.tex:139`). -/
def origUpdateK (S : Finset ι) (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ)
    (j : (Sᶜ : Finset ι)) : Matrix ((insert j.1 S)ᶜ : Finset ι) ((insert j.1 S)ᶜ : Finset ι) ℝ :=
  Matrix.of fun i l ↦
    (K_prev (complInsertIncl S j i) (complInsertIncl S j l) +
      origSigma K_prev j * K_prev (complInsertIncl S j i) j * K_prev j (complInsertIncl S j l)) /
      (1 + origSigma K_prev j * K_prev j (complInsertIncl S j l))
@[simp, grind =] theorem origUpdateK_apply (S : Finset ι)
    (K_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι))
    (i l : ((insert j.1 S)ᶜ : Finset ι)) : origUpdateK S K_prev j i l =
      (K_prev (complInsertIncl S j i) (complInsertIncl S j l) +
        origSigma K_prev j * K_prev (complInsertIncl S j i) j * K_prev j (complInsertIncl S j l)) /
        (1 + origSigma K_prev j * K_prev j (complInsertIncl S j l)) := by rfl

/-- Initial state `S^{(0)} = ∅`, `K^{(0)} = K`, `Ω^{(0)} = I`, `p^{(0)} = p`. -/
def origInitState (K : Matrix ι ι ℝ) (p : ι → ℝ) : OrigRCMCState ι where
  S := ∅
  K_cur := K.submatrix (Subtype.val : ((∅ : Finset ι)ᶜ : Finset ι) → ι) Subtype.val
  Omega := Matrix.of fun i j ↦ if i.1 = j then 1 else 0
  p_cur := fun i ↦ p i.1
@[simp, grind =] theorem origInitState_S (K : Matrix ι ι ℝ) (p : ι → ℝ) :
    (origInitState K p).S = ∅ := by simp [origInitState]
@[simp] theorem origInitState_K_cur (K : Matrix ι ι ℝ) (p : ι → ℝ)
    (i j : ((origInitState K p).Sᶜ : Finset ι)) : (origInitState K p).K_cur i j = K i.1 j.1 := by
  dsimp [origInitState]; rfl
@[simp] theorem origInitState_Omega (K : Matrix ι ι ℝ) (p : ι → ℝ)
    (i : ((origInitState K p).Sᶜ : Finset ι)) (j : ι) :
    (origInitState K p).Omega i j = if i.1 = j then 1 else 0 := by dsimp [origInitState]; rfl
@[simp] theorem origInitState_p_cur (K : Matrix ι ι ℝ) (p : ι → ℝ)
    (i : ((origInitState K p).Sᶜ : Finset ι)) : (origInitState K p).p_cur i = p i.1 := by
  dsimp [origInitState]

/-- One state transition of  contracting `j : (st.Sᶜ : Finset ι)`. -/
def origStepState (st : OrigRCMCState ι) (j : (st.Sᶜ : Finset ι)) : OrigRCMCState ι where
  S := insert j.1 st.S; K_cur := origUpdateK st.S st.K_cur j
  Omega := origUpdateOmega st.S st.Omega st.K_cur j; p_cur := origUpdateP st.S st.p_cur st.K_cur j
@[simp, grind =] theorem origStepState_S (st : OrigRCMCState ι) (j : (st.Sᶜ : Finset ι)) :
    (origStepState st j).S = insert j.1 st.S := by simp [origStepState]
@[simp] theorem origStepState_K_cur (st : OrigRCMCState ι) (j : (st.Sᶜ : Finset ι))
    (r c : ((origStepState st j).Sᶜ : Finset ι)) : (origStepState st j).K_cur r c =
      origUpdateK st.S st.K_cur j (complCast (origStepState_S st j) r)
        (complCast (origStepState_S st j) c) := by dsimp [origStepState]; rfl
@[simp] theorem origStepState_Omega (st : OrigRCMCState ι) (j : (st.Sᶜ : Finset ι))
    (r : ((origStepState st j).Sᶜ : Finset ι)) (c : ι) : (origStepState st j).Omega r c =
      origUpdateOmega st.S st.Omega st.K_cur j (complCast (origStepState_S st j) r) c := by
  dsimp [origStepState]; rfl
@[simp] theorem origStepState_p_cur (st : OrigRCMCState ι) (j : (st.Sᶜ : Finset ι))
    (r : ((origStepState st j).Sᶜ : Finset ι)) : (origStepState st j).p_cur r =
      origUpdateP st.S st.p_cur st.K_cur j (complCast (origStepState_S st j) r) := by
  dsimp [origStepState, complCast]; rfl

/-- Output vector `q^{(k)}` computed at `st` (`line:original-q`, `supplement.tex:138`). -/
def OrigRCMCState.outputQ (st : OrigRCMCState ι) (π : ι → ℝ) : ι → ℝ :=
  origOutputQ st.Omega st.p_cur π
theorem OrigRCMCState.outputQ_def (st : OrigRCMCState ι) (π : ι → ℝ) :
    st.outputQ π = origOutputQ st.Omega st.p_cur π := by rfl

/-- At initialization `k = 0`, `outputQ` equals `p` whenever `π ≠ 0` (`supplement.tex:127`). -/
theorem origInitState_outputQ {K : Matrix ι ι ℝ} {p π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) :
    (origInitState K p).outputQ π = p := by
  ext j; simp only [OrigRCMCState.outputQ_def, origOutputQ_def, origInitState_Omega,
    origInitState_p_cur, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩]
  · simp [mul_div_cancel_right₀ _ (hπ j)]
  · intro i _ hi; simp [show i.1 ≠ j from fun h ↦ hi (Subtype.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive `k`-step execution trace of  for arbitrary tie-broken argmax
choices `(i^{(m)}, j^{(m)}) ∈ argmax` (`1 ≤ m ≤ k`). -/
inductive OrigRCMCTrace (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) :
    ℕ → OrigRCMCState ι → Type _
  /-- Base trace at iteration `k = 0`. -/
  | zero : OrigRCMCTrace K p t_max 0 (origInitState K p)
  /-- Valid greedy step extending a `k`-step trace to `k + 1` steps. -/
  | step {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st)
      (i j : (st.Sᶜ : Finset ι)) (hstep : IsOrigArgmaxStep st.K_cur t_max i j) :
      OrigRCMCTrace K p t_max (k + 1) (origStepState st j)

/-- Output time `t^{(k)}` at step `k` (`t^{(0)} = 0`, `t^{(k)} = (K^{(k-1)}_{i_k j_k})⁻¹`). -/
def OrigRCMCTrace.time {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ} :
    ∀ {k : ℕ} {st : OrigRCMCState ι}, OrigRCMCTrace K p t_max k st → ℝ
  | _, _, .zero => 0
  | _, _, .step (st := st) _ i j _ => (st.K_cur i j)⁻¹

/-- For every positive step (`k ≥ 1`), `0 < t^{(k)} ≤ t_max`. -/
theorem OrigRCMCTrace.step_time_pos_le {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st)
    (i j : (st.Sᶜ : Finset ι)) (hstep : IsOrigArgmaxStep st.K_cur t_max i j) :
    0 < (OrigRCMCTrace.step tr i j hstep).time ∧
      (OrigRCMCTrace.step tr i j hstep).time ≤ t_max := ⟨inv_pos.mpr hstep.2.1, hstep.2.2.1⟩

/-- After `k` steps of , `S^{(k)}` has cardinality `k`. -/
theorem OrigRCMCTrace.card_S {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st) : st.S.card = k := by
  induction tr with
  | zero => simp
  | @step _ _ _ _ j _ ih => simp [Finset.card_insert_of_notMem (Finset.mem_compl.mp j.2), ih]

/-- For every valid trace on nonempty `ι`, `T^{(k)} = Sᶜ` remains nonempty. -/
theorem OrigRCMCTrace.nonempty_compl {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    [Nonempty ι] {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st) :
    Nonempty (st.Sᶜ : Finset ι) := by
  cases tr with
  | zero => obtain ⟨x⟩ := ‹Nonempty ι›; exact ⟨⟨x, Finset.mem_compl.mpr (Finset.notMem_empty x)⟩⟩
  | @step _ _ _ i _ hstep =>
    refine ⟨⟨i.1, Finset.mem_compl.mpr fun hi ↦ ?_⟩⟩
    rw [origStepState_S] at hi
    rcases Finset.mem_insert.mp hi with hij | hS
    · exact hstep.1 (Subtype.ext hij)
    · exact Finset.mem_compl.mp i.2 hS

/-- Deterministic lexicographically tie-broken greedy selection for . -/
def origGreedyPick [LinearOrder ι] (st : OrigRCMCState ι) (t_max : ℝ) :
    Option ((st.Sᶜ : Finset ι) × (st.Sᶜ : Finset ι)) :=
  let P := offDiagPairs (st.Sᶜ : Finset ι)
  if hP : P.Nonempty then
    let M := P.sup' hP fun x ↦ st.K_cur x.1 x.2
    let A := P.filter fun x ↦ st.K_cur x.1 x.2 = M
    have hA : A.Nonempty :=
      let ⟨x, hxP, hxM⟩ := Finset.exists_mem_eq_sup' hP fun x ↦ st.K_cur x.1 x.2
      ⟨x, Finset.mem_filter.mpr ⟨hxP, hxM.symm⟩⟩
    let p₀ := lexMinPair A hA
    if 0 < st.K_cur p₀.1 p₀.2 ∧ (st.K_cur p₀.1 p₀.2)⁻¹ ≤ t_max then some p₀ else none
  else none

private lemma origGreedyPick_mem [LinearOrder ι] {st : OrigRCMCState ι}
    (hP : (offDiagPairs (st.Sᶜ : Finset ι)).Nonempty) :
    let P := offDiagPairs (st.Sᶜ : Finset ι); let M := P.sup' hP fun x ↦ st.K_cur x.1 x.2
    let A := P.filter fun x ↦ st.K_cur x.1 x.2 = M
    have hA : A.Nonempty :=
      let ⟨x, hxP, hxM⟩ := Finset.exists_mem_eq_sup' hP fun x ↦ st.K_cur x.1 x.2
      ⟨x, Finset.mem_filter.mpr ⟨hxP, hxM.symm⟩⟩
    let p₀ := lexMinPair A hA
    p₀.1 ≠ p₀.2 ∧ st.K_cur p₀.1 p₀.2 = M := by
  dsimp only; set P := offDiagPairs (st.Sᶜ : Finset ι)
  set M := P.sup' hP fun x ↦ st.K_cur x.1 x.2; set A := P.filter fun x ↦ st.K_cur x.1 x.2 = M
  have hA : A.Nonempty :=
    let ⟨x, hxP, hxM⟩ := Finset.exists_mem_eq_sup' hP fun x ↦ st.K_cur x.1 x.2
    ⟨x, Finset.mem_filter.mpr ⟨hxP, hxM.symm⟩⟩
  obtain ⟨hxP, hxM⟩ := Finset.mem_filter.mp (lexMinPair_mem hA)
  exact ⟨(Finset.mem_filter.mp hxP).2, hxM⟩

/-- Every pair returned by `origGreedyPick` satisfies `IsOrigArgmaxStep`. -/
theorem origGreedyPick_isOrigArgmaxStep [LinearOrder ι] {st : OrigRCMCState ι} {t_max : ℝ}
    {i j : (st.Sᶜ : Finset ι)} (h : origGreedyPick st t_max = some (i, j)) :
    IsOrigArgmaxStep st.K_cur t_max i j := by
  dsimp only [origGreedyPick] at h; split_ifs at h with hP hcond
  have heq := Option.some.inj h; obtain ⟨hne, hM⟩ := origGreedyPick_mem hP
  rw [heq] at hne hM hcond; refine ⟨hne, hcond.1, hcond.2, fun a b hab ↦ ?_⟩
  rw [hM]; exact Finset.le_sup' (f := fun y : _ × _ ↦ st.K_cur y.1 y.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

/-- Characterization of termination (`origGreedyPick st t_max = none`). -/
theorem origGreedyPick_eq_none_iff [LinearOrder ι] (st : OrigRCMCState ι) (t_max : ℝ) :
    origGreedyPick st t_max = none ↔ ∀ a b : (st.Sᶜ : Finset ι), a ≠ b →
      st.K_cur a b ≤ 0 ∨ t_max < (st.K_cur a b)⁻¹ := by
  constructor
  · intro h a b hab; by_contra hnot; push Not at hnot; obtain ⟨hpos, hle⟩ := hnot
    dsimp only [origGreedyPick] at h
    have hP : (offDiagPairs (st.Sᶜ : Finset ι)).Nonempty :=
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    rw [dite_eq_left hP] at h
    obtain ⟨_, hM⟩ := origGreedyPick_mem hP
    split_ifs at h with hcond
    apply hcond
    have hge : st.K_cur a b ≤
        (offDiagPairs (st.Sᶜ : Finset ι)).sup' hP fun x ↦ st.K_cur x.1 x.2 :=
      Finset.le_sup' (f := fun y : _ × _ ↦ st.K_cur y.1 y.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
    rw [← hM] at hge
    exact ⟨hpos.trans_le hge, (inv_anti₀ hpos hge).trans hle⟩
  · intro hall; by_cases hnone : origGreedyPick st t_max = none
    · exact hnone
    · obtain ⟨⟨i, j⟩, hij⟩ := Option.ne_none_iff_exists'.mp hnone
      have hs := origGreedyPick_isOrigArgmaxStep hij
      rcases hall i j hs.1 with hle | hgt <;> linarith [hs.2.1, hs.2.2.1]

/-- Strict unique off-diagonal maximizer selection lemma for `origGreedyPick`. -/
theorem origGreedyPick_eq_some_of_unique_max [LinearOrder ι] {st : OrigRCMCState ι} {t_max : ℝ}
    {i₀ j₀ : (st.Sᶜ : Finset ι)} (hne : i₀ ≠ j₀) (hpos : 0 < st.K_cur i₀ j₀)
    (hle : (st.K_cur i₀ j₀)⁻¹ ≤ t_max) (huniq : ∀ a b : (st.Sᶜ : Finset ι), a ≠ b →
      (a, b) ≠ (i₀, j₀) → st.K_cur a b < st.K_cur i₀ j₀) :
    origGreedyPick st t_max = some (i₀, j₀) := by
  have hnotnone : origGreedyPick st t_max ≠ none := fun h ↦ by
    rcases (origGreedyPick_eq_none_iff st t_max).mp h i₀ j₀ hne with h1 | h2 <;> linarith
  obtain ⟨⟨i, j⟩, hij⟩ := Option.ne_none_iff_exists'.mp hnotnone
  have hstep := origGreedyPick_isOrigArgmaxStep hij
  have heq : (i, j) = (i₀, j₀) := by
    by_contra hne'; exact (huniq i j hstep.1 hne').not_ge (hstep.2.2.2 i₀ j₀ hne)
  rwa [heq] at hij

/-- Bundled result of running `algOriginalRun`, carrying step count, state, and certified trace. -/
structure OrigRCMCRunResult (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) where
  /-- Number of completed iterations `r`. -/
  steps : ℕ
  /-- Final algorithm state at step `r`. -/
  state : OrigRCMCState ι
  /-- Certified valid trace witnessing the `r` greedy steps. -/
  trace : OrigRCMCTrace K p t_max steps state

/-- Fuel-bounded greedy execution loop for . -/
def algOriginalRunAux [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) :
    ℕ → OrigRCMCRunResult K p t_max → OrigRCMCRunResult K p t_max
  | 0, res => res
  | fuel + 1, res => match h : origGreedyPick res.state t_max with
    | none => res
    | some (i, j) => algOriginalRunAux K p t_max fuel
        ⟨res.steps + 1, origStepState res.state j,
          .step res.trace i j (origGreedyPick_isOrigArgmaxStep h)⟩

/-- Executable deterministic greedy run of  with fuel `Fintype.card ι`. -/
def algOriginalRun [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) :
    OrigRCMCRunResult K p t_max :=
  algOriginalRunAux K p t_max (Fintype.card ι) ⟨0, origInitState K p, .zero⟩

private lemma algOriginalRunAux_step_of_some [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ)
    (t_max : ℝ) (fuel : ℕ) (res : OrigRCMCRunResult K p t_max) {i j : (res.state.Sᶜ : Finset ι)}
    (h : origGreedyPick res.state t_max = some (i, j)) :
    algOriginalRunAux K p t_max (fuel + 1) res = algOriginalRunAux K p t_max fuel
      ⟨res.steps + 1, origStepState res.state j,
        .step res.trace i j (origGreedyPick_isOrigArgmaxStep h)⟩ := by
  dsimp only [algOriginalRunAux]; split
  · next h0 => rw [h0] at h; cases h
  · next i' j' h0 => rw [h0] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

private lemma algOriginalRunAux_step_of_none [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ)
    (t_max : ℝ) (fuel : ℕ) (res : OrigRCMCRunResult K p t_max)
    (h : origGreedyPick res.state t_max = none) :
    algOriginalRunAux K p t_max (fuel + 1) res = res := by
  dsimp only [algOriginalRunAux]; split
  · rfl
  · next _ _ h0 => rw [h0] at h; cases h

private lemma card_compl_insert_lt (S : Finset ι) (j : (Sᶜ : Finset ι)) :
    (((insert j.1 S)ᶜ : Finset ι)).card < (Sᶜ : Finset ι).card := by
  have h1 := Finset.card_compl_add_card S; have h2 := Finset.card_compl_add_card (insert j.1 S)
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp j.2)] at h2; omega

private lemma algOriginalRunAux_halted [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) :
    ∀ (fuel : ℕ) (res : OrigRCMCRunResult K p t_max), (res.state.Sᶜ : Finset ι).card ≤ fuel →
      origGreedyPick (algOriginalRunAux K p t_max fuel res).state t_max = none
  | 0, res, hcard => by
    dsimp only [algOriginalRunAux]; rw [origGreedyPick_eq_none_iff]
    intro a; exact absurd (Finset.card_pos.mpr ⟨a.1, a.2⟩) (by omega)
  | fuel + 1, res, hcard => by
    by_cases hnone : origGreedyPick res.state t_max = none
    · rw [algOriginalRunAux_step_of_none _ _ _ _ _ hnone, hnone]
    · obtain ⟨⟨i, j⟩, hij⟩ := Option.ne_none_iff_exists'.mp hnone
      rw [algOriginalRunAux_step_of_some _ _ _ _ _ hij]
      refine algOriginalRunAux_halted K p t_max fuel _ ?_
      have hlt := card_compl_insert_lt res.state.S j
      change (((origStepState res.state j).Sᶜ : Finset ι)).card ≤ fuel
      rw [origStepState_S]; omega

/-- `algOriginalRun` always terminates at the stopping condition of . -/
theorem algOriginalRun_halted [LinearOrder ι] (K : Matrix ι ι ℝ) (p : ι → ℝ) (t_max : ℝ) :
    origGreedyPick (algOriginalRun K p t_max).state t_max = none :=
  algOriginalRunAux_halted K p t_max (Fintype.card ι) _ (by simp)
end StepUpdates

/-! ### 2. Schur Complement Recursion, Scaling, and Lemma B.1 -/

/-- Normalized inverse-scaled distribution `(μ_i / s_i) / ∑_l (μ_l / s_l)` (`supplement.tex:198`).
-/
def scaledDist {τ : Type*} [Fintype τ] (μ s : τ → ℝ) (i : τ) : ℝ :=
  (μ i / s i) / ∑ l : τ, μ l / s l
theorem scaledDist_def {τ : Type*} [Fintype τ] (μ s : τ → ℝ) (i : τ) :
    scaledDist μ s i = (μ i / s i) / ∑ l : τ, μ l / s l := by rfl
theorem scaledDist_pos {τ : Type*} [Fintype τ] [Nonempty τ] {μ s : τ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hs : ∀ i, 0 < s i) (i : τ) : 0 < scaledDist μ s i :=
  div_pos (div_pos (hμ i) (hs i))
    (Finset.sum_pos (fun l _ ↦ div_pos (hμ l) (hs l)) Finset.univ_nonempty)
theorem sum_scaledDist_eq_one {τ : Type*} [Fintype τ] [Nonempty τ] {μ s : τ → ℝ}
    (hμ : ∀ i, 0 < μ i) (hs : ∀ i, 0 < s i) : ∑ i : τ, scaledDist μ s i = 1 := by
  have hZ : 0 < ∑ l : τ, μ l / s l :=
    Finset.sum_pos (fun l _ ↦ div_pos (hμ l) (hs l)) Finset.univ_nonempty
  simp only [scaledDist_def, ← Finset.sum_div]; exact div_self hZ.ne'

/-- Right diagonal scaling by `s > 0` preserves `IsRateConstantMatrix` (`supplement.tex:198, 222`).
-/
theorem IsRateConstantMatrix.mul_diagonal_scaledDist {τ : Type*} [Fintype τ] [DecidableEq τ]
    {D : Matrix τ τ ℝ} {μ : τ → ℝ} (hD : IsRateConstantMatrix D μ) {s : τ → ℝ}
    (hs : ∀ i, 0 < s i) : IsRateConstantMatrix (D * Matrix.diagonal s) (scaledDist μ s) := by
  have _ : Nonempty τ := hD.nonempty
  refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun j ↦ ?_,
    scaledDist_pos hD.pi_pos hs, sum_scaledDist_eq_one hD.pi_pos hs,
    (isPiSelfAdjoint_def _ _).mpr fun i j ↦ ?_⟩
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (hD.isMetzler.offDiag hij) (hs j).le
  · simp only [Matrix.mul_diagonal, ← Finset.sum_mul, hD.colSum_eq_zero j, zero_mul]
  · simp only [Matrix.mul_diagonal, scaledDist_def]
    have hsi := (hs i).ne'; have hsj := (hs j).ne'
    have hZ : (∑ l : τ, μ l / s l) ≠ 0 :=
      (Finset.sum_pos (fun l _ ↦ div_pos (hD.pi_pos l) (hs l)) Finset.univ_nonempty).ne'
    have hsa := hD.isPiSelfAdjoint.apply i j; field_simp [hsi, hsj, hZ]; linarith

theorem scaledDist_normalizedSubweight {ι : Type*} {T : Finset ι} [Nonempty T] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (s : T → ℝ) :
    scaledDist (normalizedSubweight π T) s = scaledDist (π ∘ Subtype.val) s := by
  have hC : (∑ k : T, π k.1) ≠ 0 := (Finset.sum_pos (fun k _ ↦ hπ k.1) Finset.univ_nonempty).ne'
  ext i; simp only [scaledDist_def, normalizedSubweight_def, Function.comp_apply,
    div_right_comm _ _ (s _), ← Finset.sum_div, div_div_div_cancel_right₀ hC]

/-- **Repaired Lemma B.1(1) identity (`supplement.tex:182, 202`)**: `K_prev j j < 0` and
`origSigma K_prev j = -(K_prev j j)⁻¹ > 0`. -/
theorem origSigma_eq_neg_inv_diag {τ : Type*} [Fintype τ] [DecidableEq τ]
    {K_prev : Matrix τ τ ℝ} (hM : K_prev.IsMetzler) (hcol : ∀ c, ∑ r, K_prev r c = 0)
    {i j : τ} (hij : i ≠ j) (hpos : 0 < K_prev i j) :
    K_prev j j < 0 ∧ origSigma K_prev j = -(K_prev j j)⁻¹ ∧ 0 < origSigma K_prev j := by
  have hsum_split : K_prev j j + ∑ x : {x : τ // x ≠ j}, K_prev x.1 j = 0 := by
    have h1 := hcol j
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ K_prev r j) (Finset.mem_univ j)] at h1
    have h2 : ∑ x ∈ Finset.univ.erase j, K_prev x j = ∑ x : {x : τ // x ≠ j}, K_prev x.1 j :=
      Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    linarith
  have hsum_pos : 0 < ∑ x : {x : τ // x ≠ j}, K_prev x.1 j :=
    Finset.sum_pos' (fun x _ ↦ hM.offDiag x.2) ⟨⟨i, hij⟩, Finset.mem_univ _, hpos⟩
  have hdiag : K_prev j j < 0 := by linarith
  have hsig : origSigma K_prev j = -(K_prev j j)⁻¹ := by
    rw [origSigma_def, show (∑ x : {x : τ // x ≠ j}, K_prev x.1 j) = -K_prev j j by linarith,
      inv_neg]
  exact ⟨hdiag, hsig, by rw [hsig]; exact neg_pos.mpr (inv_neg''.mpr hdiag)⟩

section SchurRecursion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant factorization `det K_{insert j S, insert j S} = det K_{S, S} * D_{j, j}`. -/
theorem det_subblock_insert (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (j : (Sᶜ : Finset ι)) :
    K⟦insert j.1 S, insert j.1 S⟧.det = K⟦S, S⟧.det * schurComplement K S j j := by
  have hjS : j.1 ∉ S := Finset.mem_compl.mp j.2
  let e : ↥S ⊕ Unit ≃ ↥(insert j.1 S) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        (fun _ ↦ ⟨j.1, Finset.mem_insert_self j.1 S⟩)
      invFun := fun y ↦ if hy : y.1 ∈ S then Sum.inl ⟨y.1, hy⟩ else Sum.inr ()
      left_inv := fun | Sum.inl x => by simp [x.2] | Sum.inr () => by simp [hjS]
      right_inv := fun y ↦ by
        by_cases hy : y.1 ∈ S
        · simp [hy]
        · exact Subtype.ext (by simp [hy, ((Finset.mem_insert.mp y.2).resolve_right hy).symm]) }
  let B : Matrix S Unit ℝ := Matrix.of fun s _ ↦ K s.1 j.1
  let C : Matrix Unit S ℝ := Matrix.of fun _ s ↦ K j.1 s.1
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ K j.1 j.1
  have hsub : K⟦insert j.1 S, insert j.1 S⟧.submatrix e e =
      Matrix.fromBlocks K⟦S, S⟧ B C D := by ext (r | r) (c | c) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e, hsub,
    Matrix.det_fromBlocks_eq_mul_schurComplement₁₁ _ _ _ _ hS]
  congr 1; rw [Matrix.det_unique]; change (D - C * K⟦S, S⟧⁻¹ * B) () () = _
  rw [schurComplement_def, Matrix.finsetSchurComplement_apply]
  simp only [D, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply]; congr 1

/-- Invertibility criterion `IsUnit K⟦insert j.1 S, insert j.1 S⟧ ↔ D_{jj} ≠ 0`
(`supplement.tex:205`). -/
theorem isUnit_subblock_insert_iff (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    (j : (Sᶜ : Finset ι)) : IsUnit K⟦insert j.1 S, insert j.1 S⟧ ↔ schurComplement K S j j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_subblock_insert K hS j, mul_ne_zero_iff]
  exact and_iff_right (((Matrix.isUnit_iff_isUnit_det _).mp hS).ne_zero)

private lemma schurComplement_congr (K : Matrix ι ι ℝ) {S₁ S₂ : Finset ι} (h : S₁ = S₂)
    (a b : (S₁ᶜ : Finset ι)) :
    schurComplement K S₁ a b = schurComplement K S₂ (complCast h a) (complCast h b) := by
  subst h; rfl

/-- One-pivot Schur complement recursion (`supplement.tex:216`). -/
theorem schurComplement_insert_apply (K : Matrix ι ι ℝ) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {j : (Sᶜ : Finset ι)} (hj : schurComplement K S j j ≠ 0)
    (a b : ((insert j.1 S)ᶜ : Finset ι)) : schurComplement K (insert j.1 S) a b =
      schurComplement K S (complInsertIncl S j a) (complInsertIncl S j b) -
        schurComplement K S (complInsertIncl S j a) j *
          schurComplement K S j (complInsertIncl S j b) / schurComplement K S j j := by
  have hU : S ∪ {j.1} = insert j.1 S := Finset.union_singleton j.1 S
  have hSJ : IsUnit K⟦insert j.1 S, insert j.1 S⟧ := (isUnit_subblock_insert_iff K hS j).mpr hj
  let eU : ↥(S ∪ {j.1}) ≃ ↥(insert j.1 S) :=
    { toFun := fun x ↦ ⟨x.1, hU ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hU.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hquot := Matrix.finsetSchurComplement_finsetSchurComplement K hS
    ((Matrix.isUnit_submatrix_equiv eU eU).mpr hSJ)
  let J' : Finset (Sᶜ : Finset ι) := ({j.1} : Finset ι).subtype (· ∈ (Sᶜ : Finset ι))
  let j' : J' := ⟨j, Finset.mem_subtype.mpr (Finset.mem_singleton_self j.1)⟩
  let _ : Unique J' := ⟨⟨j'⟩, fun x ↦ Subtype.ext (Subtype.ext (Finset.mem_singleton.mp
    (Finset.mem_subtype.mp x.2)))⟩
  let a' : ((S ∪ {j.1})ᶜ : Finset ι) := ⟨a.1, hU.symm ▸ a.2⟩
  let b' : ((S ∪ {j.1})ᶜ : Finset ι) := ⟨b.1, hU.symm ▸ b.2⟩
  let eC := Matrix.complSubtypeComplEquiv S {j.1}; let x := eC.symm a'; let y := eC.symm b'
  have hx : x.1 = complInsertIncl S j a := Subtype.ext <| by
    have hv := congrArg (Subtype.val : ((S ∪ {j.1})ᶜ : Finset ι) → ι) (eC.apply_symm_apply a')
    rwa [Matrix.complSubtypeComplEquiv_apply_val] at hv
  have hy : y.1 = complInsertIncl S j b := Subtype.ext <| by
    have hv := congrArg (Subtype.val : ((S ∪ {j.1})ᶜ : Finset ι) → ι) (eC.apply_symm_apply b')
    rwa [Matrix.complSubtypeComplEquiv_apply_val] at hv
  have hxy := congrFun (congrFun hquot x) y
  simp only [Matrix.submatrix_apply] at hxy
  rw [eC.apply_symm_apply a', eC.apply_symm_apply b'] at hxy
  have htarget : schurComplement K (insert j.1 S) a b =
      Matrix.finsetSchurComplement K (S ∪ {j.1}) a' b' := by
    rw [schurComplement_congr K hU.symm a b, schurComplement_def]; rfl
  rw [htarget, ← hxy, Matrix.finsetSchurComplement_apply, ← schurComplement_def]
  have hinv_j : ((schurComplement K S).submatrix (Subtype.val : J' → _) Subtype.val)⁻¹ j' j' =
      (schurComplement K S j j)⁻¹ := by
    have h11 := congrFun (congrFun (Matrix.mul_nonsing_inv
      ((schurComplement K S).submatrix (Subtype.val : J' → _) Subtype.val)
      (by rw [Matrix.det_unique, Subsingleton.elim (default : J') j']; exact hj.isUnit)) j') j'
    simp only [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim (default : J') j',
      Matrix.submatrix_apply, Matrix.one_apply_eq] at h11
    exact eq_inv_of_mul_eq_one_right h11
  simp only [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim (default : J') j',
    Matrix.submatrix_apply]
  rw [hx, hy, hinv_j, show (j' : (Sᶜ : Finset ι)) = j from rfl, div_eq_mul_inv]; ring

/-- Explicit strictly positive scaling vector `s^{(k)} : (S^{(k)}ᶜ : Finset ι) → ℝ`
(`supplement.tex:217` repaired with `s^{(k-1)}_i / s^{(k-1)}_j`). -/
def OrigRCMCTrace.scaleVec {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ} :
    ∀ {k : ℕ} {st : OrigRCMCState ι}, OrigRCMCTrace K p t_max k st → ((st.Sᶜ : Finset ι) → ℝ)
  | _, _, .zero => fun _ ↦ 1
  | _, _, .step (st := st) tr _ j _ =>
    let s_prev := tr.scaleVec; let D_prev := schurComplement K st.S
    fun l ↦
      let l' := complInsertIncl st.S j (complCast (origStepState_S st j) l)
      s_prev l' / (1 - (D_prev j l' * s_prev l') / (D_prev j j * s_prev j))

@[simp] theorem OrigRCMCTrace.scaleVec_zero {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    (l : ((origInitState K p).Sᶜ : Finset ι)) :
    (OrigRCMCTrace.zero (K := K) (p := p) (t_max := t_max)).scaleVec l = 1 := by
  dsimp [OrigRCMCTrace.scaleVec]

@[simp] theorem OrigRCMCTrace.scaleVec_step {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st)
    (i j : (st.Sᶜ : Finset ι)) (hstep : IsOrigArgmaxStep st.K_cur t_max i j)
    (l : ((origStepState st j).Sᶜ : Finset ι)) :
    (OrigRCMCTrace.step tr i j hstep).scaleVec l =
      let l' := complInsertIncl st.S j (complCast (origStepState_S st j) l)
      tr.scaleVec l' /
        (1 - (schurComplement K st.S j l' * tr.scaleVec l') /
          (schurComplement K st.S j j * tr.scaleVec j)) := by
  dsimp [OrigRCMCTrace.scaleVec]

/-- **Lemma B.1 (, `supplement.tex:178-222`, with repaired signs and
ratios)**. -/
theorem lem_original_K_schur {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {p : ι → ℝ} {t_max : ℝ} {k : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max k st) :
    IsUnit K⟦st.S, st.S⟧ ∧ (∀ l : (st.Sᶜ : Finset ι), 0 < tr.scaleVec l) ∧
      st.K_cur = schurComplement K st.S * Matrix.diagonal tr.scaleVec ∧
      IsRateConstantMatrix st.K_cur (scaledDist (π ∘ Subtype.val) tr.scaleVec) := by
  have _ : Nonempty ι := hK.nonempty
  induction tr with
  | zero =>
    have hS0 : IsUnit K⟦(∅ : Finset ι), (∅ : Finset ι)⟧ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [Matrix.det_isEmpty])
    have hS_init : IsUnit K⟦(origInitState K p).S, (origInitState K p).S⟧ := by
      rw [origInitState_S]; exact hS0
    have hK0 : (origInitState K p).K_cur = schurComplement K (origInitState K p).S *
        Matrix.diagonal (OrigRCMCTrace.zero (K := K) (p := p) (t_max := t_max)).scaleVec := by
      ext a b; rw [origInitState_K_cur, Matrix.mul_diagonal, OrigRCMCTrace.scaleVec_zero, mul_one,
        schurComplement_congr K (origInitState_S K p) a b,
        schurComplement_def, Matrix.finsetSchurComplement_empty]; rfl
    have _ : Nonempty ((origInitState K p).Sᶜ : Finset ι) :=
      OrigRCMCTrace.nonempty_compl (.zero (K := K) (p := p) (t_max := t_max))
    refine ⟨hS_init, fun _ ↦ zero_lt_one, hK0, ?_⟩
    rw [hK0, ← scaledDist_normalizedSubweight hK.pi_pos]
    exact (hK.schurComplement_isRateConstantMatrix (origInitState K p).S
      hS_init).mul_diagonal_scaledDist fun _ ↦ zero_lt_one
  | @step _ st' tr' i j hstep ih =>
    obtain ⟨hS_prev, hs_pos, hK_prev, hRCM_prev⟩ := ih
    obtain ⟨hdiag_neg, hsig_eq, hsig_pos⟩ :=
      origSigma_eq_neg_inv_diag hRCM_prev.isMetzler hRCM_prev.colSum_eq_zero hstep.1 hstep.2.1
    have hKjj : st'.K_cur j j = schurComplement K st'.S j j * tr'.scaleVec j := by
      rw [hK_prev, Matrix.mul_diagonal]
    have hDjj_ne : schurComplement K st'.S j j ≠ 0 :=
      (neg_of_mul_neg_left (hKjj ▸ hdiag_neg) (hs_pos j).le).ne
    have hS_ins : IsUnit K⟦insert j.1 st'.S, insert j.1 st'.S⟧ :=
      (isUnit_subblock_insert_iff K hS_prev j).mpr hDjj_ne
    have hS_next : IsUnit K⟦(origStepState st' j).S, (origStepState st' j).S⟧ := by
      rw [origStepState_S]; exact hS_ins
    have hden_eq (l : ((origStepState st' j).Sᶜ : Finset ι)) :
        1 + origSigma st'.K_cur j *
            st'.K_cur j (complInsertIncl st'.S j (complCast (origStepState_S st' j) l)) =
          1 - (schurComplement K st'.S j
              (complInsertIncl st'.S j (complCast (origStepState_S st' j) l)) *
            tr'.scaleVec (complInsertIncl st'.S j (complCast (origStepState_S st' j) l))) /
            (schurComplement K st'.S j j * tr'.scaleVec j) := by
      rw [hsig_eq, hK_prev, Matrix.mul_diagonal, Matrix.mul_diagonal]; ring
    have hden_pos (l : ((origStepState st' j).Sᶜ : Finset ι)) :
        0 < 1 - (schurComplement K st'.S j
            (complInsertIncl st'.S j (complCast (origStepState_S st' j) l)) *
            tr'.scaleVec (complInsertIncl st'.S j (complCast (origStepState_S st' j) l))) /
          (schurComplement K st'.S j j * tr'.scaleVec j) := by
      rw [← hden_eq l]
      linarith [mul_nonneg hsig_pos.le
        (hRCM_prev.isMetzler.offDiag (complInsertIncl_ne st'.S j
          (complCast (origStepState_S st' j) l)).symm)]
    have hs_next_pos : ∀ l : ((origStepState st' j).Sᶜ : Finset ι),
        0 < (OrigRCMCTrace.step tr' i j hstep).scaleVec l := fun l ↦
      div_pos (hs_pos _) (hden_pos l)
    have hK_next : (origStepState st' j).K_cur = schurComplement K (origStepState st' j).S *
        Matrix.diagonal (OrigRCMCTrace.step tr' i j hstep).scaleVec := by
      ext r c
      rw [origStepState_K_cur, origUpdateK_apply, Matrix.mul_diagonal, OrigRCMCTrace.scaleVec_step,
        hden_eq c, schurComplement_congr K (origStepState_S st' j) r c,
        schurComplement_insert_apply K hS_prev hDjj_ne _ _, hsig_eq, hK_prev]
      simp only [Matrix.mul_diagonal]
      have hsj := (hs_pos j).ne'; have hden := (hden_pos c).ne'
      field_simp [hDjj_ne, hsj, hden]; ring
    have _ : Nonempty ((origStepState st' j).Sᶜ : Finset ι) :=
      OrigRCMCTrace.nonempty_compl (OrigRCMCTrace.step tr' i j hstep)
    refine ⟨hS_next, hs_next_pos, hK_next, ?_⟩
    rw [hK_next, ← scaledDist_normalizedSubweight hK.pi_pos]
    exact (hK.schurComplement_isRateConstantMatrix (origStepState st' j).S
      hS_next).mul_diagonal_scaledDist hs_next_pos

/-- **Repaired Lemma B.1(1) (, `supplement.tex:182`)**. -/
theorem lem_original_K_schur_part1 {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {p : ι → ℝ} {t_max : ℝ} {k : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max k st) (i j : (st.Sᶜ : Finset ι))
    (hstep : IsOrigArgmaxStep st.K_cur t_max i j) :
    st.K_cur j j < 0 ∧ origSigma st.K_cur j = -(st.K_cur j j)⁻¹ ∧ 0 < origSigma st.K_cur j ∧
      0 < (OrigRCMCTrace.step tr i j hstep).time ∧
      (OrigRCMCTrace.step tr i j hstep).time ≤ t_max := by
  have hRCM := (lem_original_K_schur hK tr).2.2.2
  obtain ⟨h1, h2, h3⟩ :=
    origSigma_eq_neg_inv_diag hRCM.isMetzler hRCM.colSum_eq_zero hstep.1 hstep.2.1
  obtain ⟨h4, h5⟩ := tr.step_time_pos_le i j hstep; exact ⟨h1, h2, h3, h4, h5⟩

/-- Any invertible principal subblock `K⟦S, S⟧` gives `S.card ≤ K.rank`. -/
theorem rank_ge_card_of_isUnit_subblock (K : Matrix ι ι ℝ) {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) : S.card ≤ K.rank := by
  have h1 : K⟦S, S⟧.rank = Fintype.card S := Matrix.rank_of_isUnit K⟦S, S⟧ hS
  rw [Fintype.card_coe] at h1
  exact h1 ▸ Matrix.rank_submatrix_le K (Subtype.val : S → ι) (Subtype.val : S → ι)

/-- If `K⟦S, S⟧` is invertible and `schurComplement K S = 0`, then `K.rank = S.card`. -/
theorem rank_eq_card_of_schurComplement_eq_zero (K : Matrix ι ι ℝ) {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) (hD0 : schurComplement K S = 0) : K.rank = S.card := by
  refine le_antisymm ?_ (rank_ge_card_of_isUnit_subblock K hS)
  have hdet : IsUnit K⟦S, S⟧.det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hKTT : K⟦Sᶜ, Sᶜ⟧ = K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ := by
    rw [schurComplement_def, Matrix.finsetSchurComplement_def] at hD0; exact sub_eq_zero.mp hD0
  let e := Matrix.finsetComplEquiv S
  let L : Matrix (↥S ⊕ ↥(Sᶜ : Finset ι)) ↥S ℝ := Matrix.fromRows K⟦S, S⟧ K⟦Sᶜ, S⟧
  let U : Matrix ↥S (↥S ⊕ ↥(Sᶜ : Finset ι)) ℝ := Matrix.fromCols 1 (K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧)
  have hfac : K.submatrix e e = L * U := by
    rw [Matrix.submatrix_finsetComplEquiv, show L * U = _ from Matrix.fromRows_mul_fromCols _ _ _ _,
      Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc K⟦S, S⟧, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, ← Matrix.mul_assoc, ← hKTT]
  rw [← Matrix.rank_submatrix K e e, hfac]
  exact (Matrix.rank_mul_le_left L U).trans ((Matrix.rank_le_card_width L).trans (by simp))

/-- **Rank bound corollary (`supplement.tex:220`)**: `r ≤ K.rank`. -/
theorem origRCMCTrace_steps_le_rank {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {p : ι → ℝ} {t_max : ℝ} {r : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max r st) : r ≤ K.rank :=
  tr.card_S ▸ rank_ge_card_of_isUnit_subblock K (lem_original_K_schur hK tr).1

/-- **Rank attainment corollary (`supplement.tex:221`)**: if all off-diagonal entries of `K^{(r)}`
are `≤ 0`, then `D^{(r)} = 0` and `r = K.rank`. -/
theorem origRCMCTrace_steps_eq_rank_of_offDiag_le_zero {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {p : ι → ℝ} {t_max : ℝ} {r : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max r st)
    (hoff : ∀ a b : (st.Sᶜ : Finset ι), a ≠ b → st.K_cur a b ≤ 0) :
    schurComplement K st.S = 0 ∧ r = K.rank := by
  obtain ⟨hS, hs_pos, hK_eq, hRCM⟩ := lem_original_K_schur hK tr
  have hK0 : st.K_cur = 0 := by
    ext a b; rw [Matrix.zero_apply]; by_cases hab : a = b
    · subst hab; have hcol := hRCM.colSum_eq_zero a
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ st.K_cur c a) (Finset.mem_univ a)] at hcol
      have hrest : ∑ c ∈ Finset.univ.erase a, st.K_cur c a = 0 := Finset.sum_eq_zero fun c hc ↦
        le_antisymm (hoff c a (Finset.mem_erase.mp hc).1)
          (hRCM.isMetzler.offDiag (Finset.mem_erase.mp hc).1)
      linarith
    · exact le_antisymm (hoff a b hab) (hRCM.isMetzler.offDiag hab)
  have hD0 : schurComplement K st.S = 0 := by
    ext a b; have h0 := congrFun (congrFun (hK0.symm.trans hK_eq) a) b
    simp only [Matrix.zero_apply, Matrix.mul_diagonal] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right (hs_pos b).ne'
  exact ⟨hD0, (tr.card_S ▸ (rank_eq_card_of_schurComplement_eq_zero K hS hD0)).symm⟩

private lemma exists_tmax_algOriginalRunAux_offDiag_le_zero [LinearOrder ι]
    (K : Matrix ι ι ℝ) (p : ι → ℝ) :
    ∀ (fuel : ℕ) (st : OrigRCMCState ι), (st.Sᶜ : Finset ι).card ≤ fuel →
      ∃ T₀ : ℝ, ∀ t_max ≥ T₀, ∀ (k : ℕ) (tr : OrigRCMCTrace K p t_max k st),
        let final := algOriginalRunAux K p t_max fuel ⟨k, st, tr⟩
        ∀ a b : (final.state.Sᶜ : Finset ι), a ≠ b → final.state.K_cur a b ≤ 0
  | 0, st, hcard => ⟨0, fun t_max _ k tr a _ _ ↦ by
      dsimp only [algOriginalRunAux] at a; exact absurd (Finset.card_pos.mpr ⟨a.1, a.2⟩) (by omega)⟩
  | fuel + 1, st, hcard => by
    by_cases hex : ∃ a b : (st.Sᶜ : Finset ι), a ≠ b ∧ 0 < st.K_cur a b
    · obtain ⟨a₀, b₀, hab₀, hpos₀⟩ := hex
      have hne_none : origGreedyPick st (st.K_cur a₀ b₀)⁻¹ ≠ none := fun h ↦ by
        rcases (origGreedyPick_eq_none_iff st _).mp h a₀ b₀ hab₀ with hle | hgt <;> linarith
      obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Option.ne_none_iff_exists'.mp hne_none
      have hstep₀ := origGreedyPick_isOrigArgmaxStep hij₀
      have hcard' : (((origStepState st j₀).Sᶜ : Finset ι)).card ≤ fuel := by
        have hlt := card_compl_insert_lt st.S j₀; rw [origStepState_S]; omega
      obtain ⟨T₁, hT₁⟩ :=
        exists_tmax_algOriginalRunAux_offDiag_le_zero K p fuel (origStepState st j₀) hcard'
      refine ⟨max (st.K_cur a₀ b₀)⁻¹ T₁, fun t_max ht k tr ↦ ?_⟩
      have hle_t : (st.K_cur i₀ j₀)⁻¹ ≤ t_max :=
        (inv_anti₀ hpos₀ (hstep₀.2.2.2 a₀ b₀ hab₀)).trans ((le_max_left _ _).trans ht)
      have hpick : origGreedyPick st t_max = some (i₀, j₀) := by
        dsimp only [origGreedyPick] at hij₀ ⊢; split_ifs at hij₀ with hP
        have heq := Option.some.inj hij₀
        rw [dite_eq_left hP,
          ite_eq_left (by rw [heq]; exact ⟨hstep₀.2.1, hle_t⟩), heq]
      dsimp only
      rw [algOriginalRunAux_step_of_some K p t_max fuel ⟨k, st, tr⟩ hpick]
      exact hT₁ t_max ((le_max_right _ _).trans ht) (k + 1) _
    · push Not at hex; refine ⟨0, fun t_max _ k tr ↦ ?_⟩
      have hnone := (origGreedyPick_eq_none_iff st t_max).mpr fun a b hab ↦ Or.inl (hex a b hab)
      dsimp only
      rw [algOriginalRunAux_step_of_none K p t_max fuel ⟨k, st, tr⟩ hnone]; exact hex

/-- **Large-`t_max` rank equality (`supplement.tex:221`)**: for all `t_max ≥ T₀`, `algOriginalRun`
performs `K.rank` steps. -/
theorem exists_tmax_algOriginalRun_steps_eq_rank [LinearOrder ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (p : ι → ℝ) :
    ∃ T₀ : ℝ, ∀ t_max ≥ T₀, (algOriginalRun K p t_max).steps = K.rank := by
  obtain ⟨T₀, hT₀⟩ := exists_tmax_algOriginalRunAux_offDiag_le_zero K p (Fintype.card ι)
    (origInitState K p) (by simp)
  exact ⟨T₀, fun t_max ht ↦ (origRCMCTrace_steps_eq_rank_of_offDiag_le_zero hK
    (algOriginalRun K p t_max).trace (hT₀ t_max ht 0 .zero)).2⟩
end SchurRecursion

/-! ### 3. Elimination Matrices and Lemma B.2 -/

section LemmaOriginalOmegaP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step Gaussian elimination matrix `E^{(k)} ∈ ℝ^{T^{(k)} × T^{(k-1)}}`
(`\eqref{def:P}`, `supplement.tex:259-266`). -/
def origElimMatrix (S : Finset ι) (D_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ)
    (j : (Sᶜ : Finset ι)) : Matrix ((insert j.1 S)ᶜ : Finset ι) (Sᶜ : Finset ι) ℝ :=
  Matrix.of fun i m ↦ if m = j then -(D_prev (complInsertIncl S j i) j / D_prev j j)
    else if complInsertIncl S j i = m then 1 else 0
@[simp, grind =] theorem origElimMatrix_apply (S : Finset ι)
    (D_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι))
    (i : ((insert j.1 S)ᶜ : Finset ι)) (m : (Sᶜ : Finset ι)) : origElimMatrix S D_prev j i m =
      if m = j then -(D_prev (complInsertIncl S j i) j / D_prev j j)
      else if complInsertIncl S j i = m then 1 else 0 := by rfl

/-- Left multiplication by `origElimMatrix` applies the rank-1 row elimination operation. -/
theorem origElimMatrix_mul_apply {κ : Type*} (S : Finset ι)
    (D_prev : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ) (j : (Sᶜ : Finset ι))
    (M : Matrix (Sᶜ : Finset ι) κ ℝ) (i : ((insert j.1 S)ᶜ : Finset ι)) (c : κ) :
    (origElimMatrix S D_prev j * M) i c = M (complInsertIncl S j i) c -
      (D_prev (complInsertIncl S j i) j / D_prev j j) * M j c := by
  have hne : complInsertIncl S j i ≠ j := complInsertIncl_ne S j i
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase j).erase (complInsertIncl S j i),
      origElimMatrix S D_prev j i x * M x c = 0 := Finset.sum_eq_zero fun x hx ↦ by
    have hx1 : x ≠ complInsertIncl S j i := (Finset.mem_erase.mp hx).1
    have hx2 : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx2, hx1.symm]
  rw [hrest, add_zero]; simp only [origElimMatrix_apply, ↓reduceIte, hne, one_mul]; ring

/-- Cumulative product `E^{(k)} E^{(k-1)} ⋯ E^{(1)} ∈ ℝ^{T^{(k)} × ι}` (`supplement.tex:275, 301`).
-/
def OrigRCMCTrace.elimProd {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ} :
    ∀ {k : ℕ} {st : OrigRCMCState ι}, OrigRCMCTrace K p t_max k st → Matrix (st.Sᶜ : Finset ι) ι ℝ
  | _, _, .zero => Matrix.of fun i l ↦ if i.1 = l then 1 else 0
  | _, _, .step (st := st) tr _ j _ =>
      (origElimMatrix st.S (schurComplement K st.S) j * tr.elimProd).submatrix
        (complCast (origStepState_S st j)) id

@[simp] theorem OrigRCMCTrace.elimProd_zero_apply {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    (i : ((origInitState K p).Sᶜ : Finset ι)) (l : ι) :
    (OrigRCMCTrace.zero (K := K) (p := p) (t_max := t_max)).elimProd i l =
      if i.1 = l then 1 else 0 := by dsimp [OrigRCMCTrace.elimProd]

@[simp] theorem OrigRCMCTrace.elimProd_step {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st)
    (i j : (st.Sᶜ : Finset ι)) (hstep : IsOrigArgmaxStep st.K_cur t_max i j)
    (r : ((origStepState st j).Sᶜ : Finset ι)) (c : ι) :
    (OrigRCMCTrace.step tr i j hstep).elimProd r c =
      (origElimMatrix st.S (schurComplement K st.S) j * tr.elimProd)
        (complCast (origStepState_S st j) r) c := by dsimp [OrigRCMCTrace.elimProd]

/-- Linear transport identity `p^{(k)} = Ω^{(k)} *ᵥ p` (`supplement.tex:238`). -/
theorem origRCMCTrace_p_cur_eq_mulVec {K : Matrix ι ι ℝ} {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st) :
    st.p_cur = st.Omega *ᵥ p := by
  induction tr with
  | zero => ext i; simp [Matrix.mulVec, dotProduct]
  | @step _ st' _ _ j _ ih =>
    ext i; rw [origStepState_p_cur, origUpdateP_apply, ih]
    simp only [Matrix.mulVec, dotProduct, origStepState_Omega, origUpdateOmega_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Elimination factorization (`eq:original-omega-lem-3`, `supplement.tex:271-275`)**:
`Ω^{(k)} = E^{(k)} E^{(k-1)} ⋯ E^{(1)}` (independent of `s^{(k)}`). -/
theorem origRCMCTrace_omega_eq_elimProd {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st) :
    st.Omega = tr.elimProd := by
  induction tr with
  | zero => ext i j; rw [origInitState_Omega, OrigRCMCTrace.elimProd_zero_apply]
  | @step _ st' tr' i j hstep ih =>
    obtain ⟨_, hs_pos, hK_eq, _⟩ := lem_original_K_schur hK tr'
    obtain ⟨hdiag_neg, hsig_eq, _⟩ := lem_original_K_schur_part1 hK tr' i j hstep
    have hDjj_ne : schurComplement K st'.S j j ≠ 0 := fun h0 ↦ by
      rw [hK_eq, Matrix.mul_diagonal, h0, zero_mul] at hdiag_neg; linarith
    ext r c; rw [origStepState_Omega, origUpdateOmega_apply, OrigRCMCTrace.elimProd_step,
      origElimMatrix_mul_apply, ← ih, hsig_eq, hK_eq, Matrix.mul_diagonal, Matrix.mul_diagonal]
    have hsj := (hs_pos j).ne'; field_simp [hDjj_ne, hsj]; ring

/-- Block elimination identity `E^{(k)} ⋯ E^{(1)} K = [0 | D^{(k)}]` (`eq:original-omega-PPP`,
`supplement.tex:301-306`) and slow-block identity `Ω^{(k)}_{T, T} = I_T`. -/
theorem origRCMCTrace_elimProd_mul_K {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {p : ι → ℝ} {t_max : ℝ}
    {k : ℕ} {st : OrigRCMCState ι} (tr : OrigRCMCTrace K p t_max k st) :
    (∀ (i : (st.Sᶜ : Finset ι)) (c : ι), (tr.elimProd * K) i c =
        if hc : c ∈ st.S then 0 else schurComplement K st.S i ⟨c, Finset.mem_compl.mpr hc⟩) ∧
      tr.elimProd.submatrix id (Subtype.val : (st.Sᶜ : Finset ι) → ι) = 1 := by
  induction tr with
  | zero =>
    refine ⟨fun i c ↦ ?_, ?_⟩
    · simp only [Matrix.mul_apply, OrigRCMCTrace.elimProd_zero_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, origInitState_S, Finset.notMem_empty,
        ↓reduceDIte]
      rw [schurComplement_congr K (origInitState_S K p), schurComplement_def,
        Matrix.finsetSchurComplement_empty]; rfl
    · ext i c; rw [Matrix.submatrix_apply, id_eq, OrigRCMCTrace.elimProd_zero_apply]
      by_cases hic : i = c
      · subst hic; simp
      · simp [hic, show i.1 ≠ c.1 from fun h ↦ hic (Subtype.ext h)]
  | @step _ st' tr' i j hstep ih =>
    obtain ⟨ihK, ihT⟩ := ih; obtain ⟨hS_prev, _, hK_eq, _⟩ := lem_original_K_schur hK tr'
    obtain ⟨hdiag_neg, _, _⟩ := lem_original_K_schur_part1 hK tr' i j hstep
    have hDjj_ne : schurComplement K st'.S j j ≠ 0 := fun h0 ↦ by
      rw [hK_eq, Matrix.mul_diagonal, h0, zero_mul] at hdiag_neg; linarith
    refine ⟨fun r c ↦ ?_, ?_⟩
    · have hmul : ((OrigRCMCTrace.step tr' i j hstep).elimProd * K) r c =
          ((origElimMatrix st'.S (schurComplement K st'.S) j * tr'.elimProd) * K)
            (complCast (origStepState_S st' j) r) c := by
        simp only [Matrix.mul_apply, OrigRCMCTrace.elimProd_step]
      rw [hmul, Matrix.mul_assoc, origElimMatrix_mul_apply, ihK, ihK]
      by_cases hc : c ∈ (origStepState st' j).S
      · rw [dite_eq_left hc]; rw [origStepState_S] at hc
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · have hjS := Finset.mem_compl.mp j.2
          rw [dite_eq_right hjS, dite_eq_right hjS,
            show (⟨j.1, Finset.mem_compl.mpr hjS⟩ : (st'.Sᶜ : Finset ι)) = j from Subtype.ext rfl,
            div_mul_cancel₀ _ hDjj_ne, sub_self]
        · rw [dite_eq_left hcS, dite_eq_left hcS, mul_zero, sub_zero]
      · rw [dite_eq_right hc]
        have hc' : c ∉ insert j.1 st'.S := by simpa [origStepState_S] using hc
        have hcS : c ∉ st'.S := fun h ↦ hc' (Finset.mem_insert_of_mem h)
        rw [dite_eq_right hcS, dite_eq_right hcS]
        have hrec := schurComplement_insert_apply K hS_prev hDjj_ne
          (complCast (origStepState_S st' j) r) ⟨c, Finset.mem_compl.mpr hc'⟩
        rw [show complInsertIncl st'.S j ⟨c, Finset.mem_compl.mpr hc'⟩ =
            ⟨c, Finset.mem_compl.mpr hcS⟩ from Subtype.ext rfl] at hrec
        rw [schurComplement_congr K (origStepState_S st' j) r ⟨c, Finset.mem_compl.mpr hc⟩]
        have hce : complCast (origStepState_S st' j) ⟨c, Finset.mem_compl.mpr hc⟩ =
            ⟨c, Finset.mem_compl.mpr hc'⟩ := Subtype.ext rfl
        rw [hce, hrec]; ring
    · ext r c
      rw [Matrix.submatrix_apply, id_eq, OrigRCMCTrace.elimProd_step, origElimMatrix_mul_apply]
      have h1 : tr'.elimProd (complInsertIncl st'.S j (complCast (origStepState_S st' j) r)) c.1 =
          (tr'.elimProd.submatrix id (Subtype.val : (st'.Sᶜ : Finset ι) → ι))
            (complInsertIncl st'.S j (complCast (origStepState_S st' j) r))
            (complInsertIncl st'.S j (complCast (origStepState_S st' j) c)) := rfl
      have h2 : tr'.elimProd j c.1 =
          (tr'.elimProd.submatrix id (Subtype.val : (st'.Sᶜ : Finset ι) → ι))
            j (complInsertIncl st'.S j (complCast (origStepState_S st' j) c)) := rfl
      rw [h1, h2, ihT, Matrix.one_apply_ne (complInsertIncl_ne st'.S j _).symm, mul_zero, sub_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne_sub : complInsertIncl st'.S j (complCast (origStepState_S st' j) r) ≠
            complInsertIncl st'.S j (complCast (origStepState_S st' j) c) := fun h ↦
          hrc (Subtype.ext (congrArg (Subtype.val : (st'.Sᶜ : Finset ι) → ι) h))
        rw [Matrix.one_apply_ne hne_sub, Matrix.one_apply_ne hrc]

/-- **Lemma B.2 (, `supplement.tex:226-235`)**:
`Ω^{(k)} = rcmcOmega K S^{(k)}` and `p^{(k)} = rcmcOmega K S^{(k)} *ᵥ p`. -/
theorem lem_original_omega_p {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {p : ι → ℝ} {t_max : ℝ} {k : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max k st) :
    st.Omega = rcmcOmega K st.S ∧ st.p_cur = rcmcOmega K st.S *ᵥ p := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (lem_original_K_schur hK tr).1
  have hOmE := origRCMCTrace_omega_eq_elimProd hK tr
  obtain ⟨hEK, hET⟩ := origRCMCTrace_elimProd_mul_K hK tr
  have hOmS : tr.elimProd.submatrix id (Subtype.val : st.S → ι) =
      -(K⟦st.Sᶜ, st.S⟧ * K⟦st.S, st.S⟧⁻¹) := by
    have hzero : tr.elimProd.submatrix id (Subtype.val : st.S → ι) * K⟦st.S, st.S⟧ +
        K⟦st.Sᶜ, st.S⟧ = 0 := by
      ext r c; rw [Matrix.zero_apply]; have hrc := hEK r c.1
      rw [dite_eq_left c.2] at hrc; rw [← hrc]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp (Matrix.finsetComplEquiv st.S), Fintype.sum_sum_type]; congr 1
      have hTmul : ∑ x : (st.Sᶜ : Finset ι), tr.elimProd r x.1 * K x.1 c.1 =
          ((tr.elimProd.submatrix id (Subtype.val : (st.Sᶜ : Finset ι) → ι)) *
            K⟦st.Sᶜ, st.S⟧) r c := rfl
      rw [show (∑ a₂ : (st.Sᶜ : Finset ι),
          tr.elimProd r (Matrix.finsetComplEquiv st.S (Sum.inr a₂)) *
            K (Matrix.finsetComplEquiv st.S (Sum.inr a₂)) c.1) =
          ∑ x : (st.Sᶜ : Finset ι), tr.elimProd r x.1 * K x.1 c.1 from rfl,
        hTmul, hET, Matrix.one_mul]; rfl
    have hmul := congrArg (· * K⟦st.S, st.S⟧⁻¹) hzero
    rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one] at hmul; exact eq_neg_of_add_eq_zero_left hmul
  have hOm : st.Omega = rcmcOmega K st.S := by
    rw [hOmE]; ext r c; rw [rcmcOmega_apply]; by_cases hc : c ∈ st.S
    · rw [dite_eq_left hc]; exact congrFun (congrFun hOmS r) ⟨c, hc⟩
    · rw [dite_eq_right hc]; have hT := congrFun (congrFun hET r) ⟨c, Finset.mem_compl.mpr hc⟩
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hT; rw [hT]
      by_cases hrc : r.1 = c
      · simp [show r = ⟨c, Finset.mem_compl.mpr hc⟩ from Subtype.ext hrc]
      · simp [show r ≠ ⟨c, Finset.mem_compl.mpr hc⟩ from fun h ↦ hrc (congrArg Subtype.val h), hrc]
  exact ⟨hOm, (origRCMCTrace_p_cur_eq_mulVec tr).trans (hOm ▸ rfl)⟩
end LemmaOriginalOmegaP

/-! ### 4. Equivalence with Type A RCMC — Theorem B.3 -/

section TheoremOriginalEquivalence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equilibrium contraction identity `Ω *ᵥ π = M *ᵥ π_T` (`supplement.tex:341-344`). -/
theorem rcmcOmega_mulVec_pi {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    rcmcOmega K S *ᵥ π = rcmcM K S *ᵥ (fun i : (Sᶜ : Finset ι) ↦ π i.1) := by
  have hπS := (mem_qssaSubspace_iff_submatrix_eq hS π).mp (hK.pi_mem_qssaSubspace S)
  rw [rcmcOmega_mulVec, hπS, Matrix.mulVec_neg, neg_neg, rcmcM_def, Matrix.add_mulVec,
    Matrix.one_mulVec, add_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1; congr 1; simp only [Matrix.mul_assoc]

/-- Diagonal-matrix identity `diag(Ω *ᵥ π) = (V_{TT, A})⁻¹ * diag(π_T)` (repairing the missing
inverse on `V_{TT}` in `supplement.tex:352`). -/
theorem diagonal_rcmcOmega_mulVec_pi {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) :
    Matrix.diagonal (rcmcOmega K S *ᵥ π) =
      (rcmcVTT .typeA K S)⁻¹ * Matrix.diagonal (fun i : (Sᶜ : Finset ι) ↦ π i.1) := by
  rw [rcmcOmega_mulVec_pi hK hS, rcmcVTT_typeA_inv hK hS, Matrix.diagonal_mul_diagonal]
  congr 1; ext j; have hsa := rcmcM_isPiSelfAdjoint hK.pi_pos hK.isPiSelfAdjoint S
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa [Function.comp_apply, mul_comm] using hsa.apply j i

/-- Strict positivity of every denominator `∑ l, Ω_{i l} π_l` in `line:original-q`. -/
theorem rcmcOmega_mulVec_pi_pos {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) (i : (Sᶜ : Finset ι)) :
    0 < ∑ l : ι, rcmcOmega K S i l * π l := by
  have hdiag := congrFun (congrFun (diagonal_rcmcOmega_mulVec_pi hK hS) i) i
  rw [rcmcVTT_typeA_inv hK hS, Matrix.diagonal_mul_diagonal] at hdiag
  simp only [Matrix.diagonal_apply_eq] at hdiag; change 0 < (rcmcOmega K S *ᵥ π) i
  rw [hdiag]; exact mul_pos (colSum_rcmcM_pos hK hS i) (hK.pi_pos i.1)

/-- Matrix form of `line:original-q` (`\eqref{eq:original-q-1}`, `supplement.tex:333`). -/
theorem origOutputQ_eq_matrix_mulVec {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Ω : Matrix τ ι ℝ) (p_cur : τ → ℝ) (π : ι → ℝ) (hΩπ : ∀ i : τ, (Ω *ᵥ π) i ≠ 0) :
    origOutputQ Ω p_cur π =
      (Matrix.diagonal π * Ωᵀ * (Matrix.diagonal (Ω *ᵥ π))⁻¹) *ᵥ p_cur := by
  have hinv : (Matrix.diagonal (Ω *ᵥ π))⁻¹ = Matrix.diagonal (fun i ↦ ((Ω *ᵥ π) i)⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ (Ω *ᵥ π) i * ((Ω *ᵥ π) i)⁻¹) = fun _ ↦ 1
        from funext fun i ↦ mul_inv_cancel₀ (hΩπ i), Matrix.diagonal_one]
  rw [hinv]; ext j; simp only [origOutputQ_def, Matrix.mulVec, dotProduct, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring

/-- **Theorem B.3 (, `supplement.tex:323-357`)**:
`q^{(k)} = rcmcMatrix .typeA K S^{(k)} *ᵥ p` for every valid execution trace and every `p`. -/
theorem thm_original_equivalence {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {p : ι → ℝ} {t_max : ℝ} {k : ℕ} {st : OrigRCMCState ι}
    (tr : OrigRCMCTrace K p t_max k st) :
    st.outputQ π = rcmcMatrix .typeA K st.S *ᵥ p := by
  have hS : IsUnit K⟦st.S, st.S⟧ := (lem_original_K_schur hK tr).1
  obtain ⟨hOm, hp⟩ := lem_original_omega_p hK tr
  have hpos : ∀ i : (st.Sᶜ : Finset ι), (rcmcOmega K st.S *ᵥ π) i ≠ 0 :=
    fun i ↦ (rcmcOmega_mulVec_pi_pos hK hS i).ne'
  rw [OrigRCMCState.outputQ_def, hOm, hp, origOutputQ_eq_matrix_mulVec _ _ _ hpos,
    diagonal_rcmcOmega_mulVec_pi hK hS, rcmcMatrix_eq_piAdjoint_rcmcOmega_mul hK.pi_ne_zero
      hK.isPiSelfAdjoint .typeA st.S, Matrix.mulVec_mulVec]; congr 1
  have hV_inv : ((rcmcVTT .typeA K st.S)⁻¹ *
      Matrix.diagonal (fun i : (st.Sᶜ : Finset ι) ↦ π i.1))⁻¹ =
      Matrix.diagonal (fun i : (st.Sᶜ : Finset ι) ↦ (π i.1)⁻¹) * rcmcVTT .typeA K st.S := by
    refine Matrix.inv_eq_right_inv ?_
    rw [rcmcVTT_typeA_inv hK hS, rcmcVTT_typeA, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      show (fun i : (st.Sᶜ : Finset ι) ↦
        (∑ r, rcmcM K st.S r i) * π i.1 * ((π i.1)⁻¹ * (∑ r, rcmcM K st.S r i)⁻¹)) =
        fun _ ↦ 1 from funext fun i ↦ by
          have h1 := (colSum_rcmcM_pos hK hS i).ne'; have h2 := hK.pi_ne_zero i.1
          field_simp [h1, h2], Matrix.diagonal_one]
  rw [hV_inv, ← Matrix.mul_assoc]; congr 1
  ext j i; simp only [Matrix.mul_apply, Matrix.transpose_apply, piAdjoint_apply,
    Function.comp_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxi : x = i
  · subst hxi
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · simp [hxi]

/-- Corollary of Theorem B.3 for the deterministic greedy run `algOriginalRun`. -/
theorem algOriginalRun_outputQ_eq_rcmcMatrix [LinearOrder ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (p : ι → ℝ) (t_max : ℝ) :
    (algOriginalRun K p t_max).state.outputQ π =
      rcmcMatrix .typeA K (algOriginalRun K p t_max).state.S *ᵥ p :=
  thm_original_equivalence hK (algOriginalRun K p t_max).trace
end TheoremOriginalEquivalence

/-! ### 5. Concrete `Fin 3` Positive Witness -/

/-- Concrete `Fin 3` positive witness running `algOriginalRun` for `k = 1` (`t_max = 1 / 4`) and
`k = 2` (`t_max = 1`) steps and verifying Theorem B.3, `r ≤ K.rank`, `r = K.rank`, and the
repaired `σ^{(k)}` and `s^{(k)}` formulas (`1 / 2` vs un-repaired `27 / 50`). -/
theorem originalRCMC_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
    let p : Fin 3 → ℝ := ![1, 0, 0]; let run1 := algOriginalRun K p (1 / 4)
    let run2 := algOriginalRun K p 1; let st1 := origStepState (origInitState K p) ⟨0, by decide⟩
    IsRateConstantMatrix K π ∧ K.rank = 2 ∧
      run1.steps = 1 ∧ run1.state = st1 ∧ run1.state.S = ({0} : Finset (Fin 3)) ∧
      run1.steps ≤ K.rank ∧ run1.state.outputQ π = rcmcMatrix .typeA K run1.state.S *ᵥ p ∧
      run2.steps = 2 ∧ run2.state.S = ({0, 1} : Finset (Fin 3)) ∧ run2.steps = K.rank ∧
      run2.state.outputQ π = rcmcMatrix .typeA K run2.state.S *ᵥ p ∧
      origSigma (origInitState K p).K_cur ⟨0, by decide⟩ = 1 / 9 ∧
      origSigma (origInitState K p).K_cur ⟨0, by decide⟩ ≠
        ((origInitState K p).K_cur ⟨0, by decide⟩ ⟨0, by decide⟩)⁻¹ ∧
      origSigma st1.K_cur ⟨1, by decide⟩ = 1 / 3 ∧
      (∀ x : (run2.state.Sᶜ : Finset (Fin 3)), run2.trace.scaleVec x = 1 / 2) ∧
      (∃ tr1 : OrigRCMCTrace K p (1 / 4) 1 st1, tr1.scaleVec ⟨2, by decide⟩ /
        (1 - schurComplement K ({0} : Finset (Fin 3)) ⟨1, by decide⟩ ⟨2, by decide⟩ /
          schurComplement K ({0} : Finset (Fin 3)) ⟨1, by decide⟩ ⟨1, by decide⟩) = 27 / 50) := by
  dsimp only; let π : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-9 : ℝ), 3, 1], ![6, -6, 2], ![3, 3, -3]]
  let p : Fin 3 → ℝ := ![1, 0, 0]
  have hK : IsRateConstantMatrix K π := by
    refine isRateConstantMatrix_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
      fun j ↦ by fin_cases j <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [K]
  let i0 : ((origInitState K p).Sᶜ : Finset (Fin 3)) := ⟨0, by rw [origInitState_S]; decide⟩
  let i1 : ((origInitState K p).Sᶜ : Finset (Fin 3)) := ⟨1, by rw [origInitState_S]; decide⟩
  let st0 := origInitState K p
  have hpick0 (t : ℝ) (ht : (1 / 6 : ℝ) ≤ t) : origGreedyPick st0 t = some (i1, i0) := by
    refine origGreedyPick_eq_some_of_unique_max (by intro h; cases Subtype.ext_iff.mp h)
      (by change 0 < (origInitState K p).K_cur i1 i0
          rw [origInitState_K_cur]; norm_num [i1, i0, K])
      (by change ((origInitState K p).K_cur i1 i0)⁻¹ ≤ t
          rw [origInitState_K_cur]; norm_num [i1, i0, K]; linarith)
      fun ⟨a, ha⟩ ⟨b, hb⟩ hab hne ↦ ?_
    change (origInitState K p).K_cur ⟨a, ha⟩ ⟨b, hb⟩ < (origInitState K p).K_cur i1 i0
    rw [origInitState_K_cur, origInitState_K_cur]; fin_cases a <;> fin_cases b <;>
      first | exact absurd (Subtype.ext rfl) hab | exact absurd rfl hne | norm_num [i1, i0, K]
  have hsig0 : origSigma st0.K_cur i0 = 1 / 9 := by
    have hs := (lem_original_K_schur_part1 hK (.zero (K := K) (p := p) (t_max := 1 / 4)) i1 i0
      (origGreedyPick_isOrigArgmaxStep (hpick0 (1 / 4) (by norm_num)))).2.1
    change origSigma (origInitState K p).K_cur i0 = _
    rw [hs, origInitState_K_cur]; norm_num [i0, K]
  let st1 := origStepState st0 i0
  have hS1_eq : st1.S = ({0} : Finset (Fin 3)) := by
    rw [show st1 = origStepState st0 i0 from rfl, origStepState_S]
    exact congrArg (insert (0 : Fin 3)) (origInitState_S K p)
  let j1 : (st1.Sᶜ : Finset (Fin 3)) := ⟨1, by rw [hS1_eq]; decide⟩
  let j2 : (st1.Sᶜ : Finset (Fin 3)) := ⟨2, by rw [hS1_eq]; decide⟩
  have hK1_vals : st1.K_cur j1 j1 = -3 ∧ st1.K_cur j2 j1 = 3 ∧
      st1.K_cur j1 j2 = 12 / 5 ∧ st1.K_cur j2 j2 = -12 / 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change (origStepState st0 i0).K_cur _ _ = _
        rw [origStepState_K_cur, origUpdateK_apply, hsig0]
        dsimp only [st0]
        simp only [origInitState_K_cur, complInsertIncl_val, complCast_val]
        norm_num [i0, j1, j2, K]
  have hpick1_none : origGreedyPick st1 (1 / 4) = none := by
    rw [origGreedyPick_eq_none_iff]; intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have ha0 : a ≠ 0 := fun h ↦ by subst h; rw [hS1_eq] at ha; exact absurd ha (by decide)
    have hb0 : b ≠ 0 := fun h ↦ by subst h; rw [hS1_eq] at hb; exact absurd hb (by decide)
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl ha0 | exact absurd rfl hb0 | exact absurd (Subtype.ext rfl) hab |
        (right; change (1 / 4 : ℝ) < (st1.K_cur j1 j2)⁻¹; rw [hK1_vals.2.2.1]; norm_num) |
        (right; change (1 / 4 : ℝ) < (st1.K_cur j2 j1)⁻¹; rw [hK1_vals.2.1]; norm_num)
  have hpick1_some : origGreedyPick st1 1 = some (j2, j1) := by
    refine origGreedyPick_eq_some_of_unique_max (by intro h; cases Subtype.ext_iff.mp h)
      (by rw [hK1_vals.2.1]; norm_num) (by rw [hK1_vals.2.1]; norm_num)
      fun ⟨a, ha⟩ ⟨b, hb⟩ hab hne ↦ ?_
    have ha0 : a ≠ 0 := fun h ↦ by subst h; rw [hS1_eq] at ha; exact absurd ha (by decide)
    have hb0 : b ≠ 0 := fun h ↦ by subst h; rw [hS1_eq] at hb; exact absurd hb (by decide)
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl ha0 | exact absurd rfl hb0 | exact absurd (Subtype.ext rfl) hab |
        exact absurd rfl hne |
        (change st1.K_cur j1 j2 < st1.K_cur j2 j1; rw [hK1_vals.2.1, hK1_vals.2.2.1]; norm_num)
  let st2 := origStepState st1 j1
  have hS2_eq : st2.S = ({0, 1} : Finset (Fin 3)) := by
    rw [show st2 = origStepState st1 j1 from rfl, origStepState_S]
    exact (congrArg (insert (1 : Fin 3)) hS1_eq).trans (by decide)
  have huniq2 (a : (st2.Sᶜ : Finset (Fin 3))) : a.1 = 2 := by
    have ha' : a.1 ∉ ({0, 1} : Finset (Fin 3)) := hS2_eq ▸ Finset.mem_compl.mp a.2
    rcases a with ⟨v, _⟩; fin_cases v <;> simp_all
  have hpick2_none : origGreedyPick st2 1 = none :=
    (origGreedyPick_eq_none_iff st2 1).mpr fun a b hab ↦
      absurd (Subtype.ext ((huniq2 a).trans (huniq2 b).symm)) hab
  let tr1_q : OrigRCMCTrace K p (1 / 4) 1 st1 :=
    .step .zero i1 i0 (origGreedyPick_isOrigArgmaxStep (hpick0 (1 / 4) (by norm_num)))
  have hrun1 : algOriginalRun K p (1 / 4) = ⟨1, st1, tr1_q⟩ := by
    change algOriginalRunAux K p (1 / 4) 3 ⟨0, st0, .zero⟩ = _
    rw [algOriginalRunAux_step_of_some K p (1 / 4) 2 ⟨0, st0, .zero⟩
        (hpick0 (1 / 4) (by norm_num))]
    exact algOriginalRunAux_step_of_none K p (1 / 4) 1 ⟨1, st1, tr1_q⟩ hpick1_none
  let tr1_1 : OrigRCMCTrace K p 1 1 st1 :=
    .step .zero i1 i0 (origGreedyPick_isOrigArgmaxStep (hpick0 1 (by norm_num)))
  let tr2_1 : OrigRCMCTrace K p 1 2 st2 :=
    .step tr1_1 j2 j1 (origGreedyPick_isOrigArgmaxStep hpick1_some)
  have hrun2 : algOriginalRun K p 1 = ⟨2, st2, tr2_1⟩ := by
    change algOriginalRunAux K p 1 3 ⟨0, st0, .zero⟩ = _
    rw [algOriginalRunAux_step_of_some K p 1 2 ⟨0, st0, .zero⟩ (hpick0 1 (by norm_num)),
      algOriginalRunAux_step_of_some K p 1 1 ⟨1, st1, tr1_1⟩ hpick1_some]
    exact algOriginalRunAux_step_of_none K p 1 0 ⟨2, st2, tr2_1⟩ hpick2_none
  have hrank : K.rank = 2 := by
    have heq := (origRCMCTrace_steps_eq_rank_of_offDiag_le_zero hK (algOriginalRun K p 1).trace
      (by rw [hrun2]; exact fun a b hab ↦
        absurd (Subtype.ext ((huniq2 a).trans (huniq2 b).symm)) hab)).2
    rw [hrun2] at heq; exact heq.symm
  have hsig1 : origSigma st1.K_cur j1 = 1 / 3 := by
    rw [(lem_original_K_schur_part1 hK tr1_1 j2 j1
      (origGreedyPick_isOrigArgmaxStep hpick1_some)).2.1, hK1_vals.1]; norm_num
  have hD1_vals : schurComplement K ({0} : Finset (Fin 3)) ⟨1, by decide⟩ ⟨1, by decide⟩ = -4 ∧
      schurComplement K ({0} : Finset (Fin 3)) ⟨1, by decide⟩ ⟨2, by decide⟩ = 8 / 3 := by
    have hS0 : IsUnit K⟦(∅ : Finset (Fin 3)), (∅ : Finset (Fin 3))⟧ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [Matrix.det_isEmpty])
    have hD0_00 : schurComplement K (∅ : Finset (Fin 3)) ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
      rw [schurComplement_def, Matrix.finsetSchurComplement_empty]; norm_num [K]
    have h11 := schurComplement_insert_apply K hS0 hD0_00 (j := ⟨0, by decide⟩)
      ⟨1, by decide⟩ ⟨1, by decide⟩
    have h12 := schurComplement_insert_apply K hS0 hD0_00 (j := ⟨0, by decide⟩)
      ⟨1, by decide⟩ ⟨2, by decide⟩
    simp only [schurComplement_def, Matrix.finsetSchurComplement_empty, Matrix.submatrix_apply,
      complInsertIncl_val] at h11 h12
    exact ⟨by rw [schurComplement_def]; exact h11.trans (by norm_num [K]),
      by rw [schurComplement_def]; exact h12.trans (by norm_num [K])⟩
  have hsc1 : ∀ y : (st1.Sᶜ : Finset (Fin 3)), tr1_1.scaleVec y =
      if y.1 = 1 then 3 / 4 else 9 / 10 := fun ⟨y, hy⟩ ↦ by
    have hy0 : y ≠ 0 := fun h ↦ by subst h; rw [hS1_eq] at hy; exact absurd hy (by decide)
    change (OrigRCMCTrace.step .zero i1 i0 _).scaleVec _ = _
    rw [OrigRCMCTrace.scaleVec_step]; dsimp only
    simp only [OrigRCMCTrace.scaleVec_zero, schurComplement_congr K (origInitState_S K p),
      schurComplement_def, Matrix.finsetSchurComplement_empty, Matrix.submatrix_apply,
      complInsertIncl_val, complCast_val]
    fin_cases y <;> first | exact absurd rfl hy0 | norm_num [i0, K]
  have hsc2 : ∀ x : (st2.Sᶜ : Finset (Fin 3)), tr2_1.scaleVec x = 1 / 2 := fun x ↦ by
    change (OrigRCMCTrace.step tr1_1 j2 j1 _).scaleVec x = 1 / 2
    rw [OrigRCMCTrace.scaleVec_step]; dsimp only
    rw [show complInsertIncl st1.S j1 (complCast (origStepState_S st1 j1) x) = j2 from
      Subtype.ext (huniq2 x), hsc1 j2, hsc1 j1, schurComplement_congr K hS1_eq j1 j2,
      schurComplement_congr K hS1_eq j1 j1,
      show complCast hS1_eq j1 = ⟨1, by decide⟩ from Subtype.ext (complCast_val _ _),
      show complCast hS1_eq j2 = ⟨2, by decide⟩ from Subtype.ext (complCast_val _ _),
      hD1_vals.1, hD1_vals.2]
    norm_num [j1, j2]
  refine ⟨hK, hrank, congrArg OrigRCMCRunResult.steps hrun1,
    congrArg OrigRCMCRunResult.state hrun1, (congrArg OrigRCMCState.S (congrArg
      OrigRCMCRunResult.state hrun1)).trans hS1_eq,
    origRCMCTrace_steps_le_rank hK (algOriginalRun K p (1 / 4)).trace,
    algOriginalRun_outputQ_eq_rcmcMatrix hK p (1 / 4),
    congrArg OrigRCMCRunResult.steps hrun2, (congrArg OrigRCMCState.S (congrArg
      OrigRCMCRunResult.state hrun2)).trans hS2_eq,
    (congrArg OrigRCMCRunResult.steps hrun2).trans hrank.symm,
    algOriginalRun_outputQ_eq_rcmcMatrix hK p 1, hsig0, ?_, hsig1, ?_, ⟨tr1_q, ?_⟩⟩
  · have hk00 : st0.K_cur i0 i0 = -9 := by
      dsimp only [st0]; rw [origInitState_K_cur]; norm_num [i0, K]
    change origSigma st0.K_cur i0 ≠ (st0.K_cur i0 i0)⁻¹
    rw [hsig0, hk00]; norm_num
  · rw [hrun2]; exact hsc2
  · have hsc1_2 : tr1_q.scaleVec ⟨2, by rw [hS1_eq]; decide⟩ = 9 / 10 := by
      change (OrigRCMCTrace.step .zero i1 i0 _).scaleVec _ = _
      rw [OrigRCMCTrace.scaleVec_step]; dsimp only
      simp only [OrigRCMCTrace.scaleVec_zero, schurComplement_congr K (origInitState_S K p),
        schurComplement_def, Matrix.finsetSchurComplement_empty, Matrix.submatrix_apply,
        complInsertIncl_val, complCast_val]
      norm_num [i0, K]
    change tr1_q.scaleVec ⟨2, by rw [hS1_eq]; decide⟩ / _ = 27 / 50
    rw [hsc1_2, hD1_vals.1, hD1_vals.2]; norm_num

end Papers.arxiv_2312_05470
