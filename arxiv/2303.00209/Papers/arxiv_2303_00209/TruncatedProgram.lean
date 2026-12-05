module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Truncated Hybrid-Memory Branching Program and Section 4.3 Bounds

This module formalizes Sections 4.2–4.3 (`main.tex:463-672`) of `arXiv:2303.00209`:

* **Section 4.2**: truncation properties `propG2`, `propGInf`, `propGt`, `propGa`, indicator
  `indicatorG`, one-step truncated operators (`tauStarOf`, `tauCircOf`, `tauInfOf`, `tauAOf`,
  `tauABOf`), and the truncated branching program states `truncTau`, `truncTauStar`,
  `truncTauCirc`, `truncTauInf`, `truncTauA`, `truncTauAB`.
* **Section 4.3 bounds**: `lemma_cinfty`, `cor_g_inf1`, `lemma_g_inf_weight`, `cor_g_inf2`,
  `lemma_2norm`, `lemma_g_a`, `cor_g_a`, and `lemma_evol`.
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Truncated Branching Program Definitions (Section 4.2) -/

section TruncatedDefs

variable {X A V W : Type*}

/-- Small $L_2$-norm property `G_2(v, w)`:
`‖P^ρ_{X|v,w}‖₂ ≤ 2^ℓ · 2^{-n/2}` (`main.tex:466-467`). -/
def propG2 [Fintype X] [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (ℓ : ℝ) (v : EuclideanSpace ℂ V) (w : W) : Prop :=
  vecL2Norm (inducedDist ρ v w) ≤
    (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)

/-- Small $L_\infty$-norm property `G_∞(v, w)`: `‖P^ρ_{X|v,w}‖_∞ ≤ 2^{2ℓ + 9r} · 2^{-n}`
(`main.tex:468`). -/
def propGInf [Fintype X] [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (ℓ r : ℝ) (v : EuclideanSpace ℂ V) (w : W) : Prop :=
  lInfNorm (inducedDist ρ v w) ≤
    (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))

/-- Even-division property `G_a(v, w)`: `|⟨M a, P^ρ_{X|v,w}⟩| ≤ 2^{-r}` (`main.tex:469`). -/
def propGa [Fintype X] [Fintype V] (M : A → X → ℝ)
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ) (a : A)
    (v : EuclideanSpace ℂ V) (w : W) : Prop :=
  |realInner (M a) (inducedDist ρ v w)| ≤ (2 : ℝ) ^ (-r)

/-- Weight-preservation property `G_t(v, w)` (`main.tex:480-481`):
`Tr[τ^{∘}_{X|v,w}] ≥ (1 - 2^{-r}) Tr[τ^{⋆}_{X|v,w}]`. -/
def propGt [Fintype X] [Fintype V]
    (τStar τCirc : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ)
    (v : EuclideanSpace ℂ V) (w : W) : Prop :=
  (1 - (2 : ℝ) ^ (-r)) * (condXOfVec τStar v w).trace.re ≤ (condXOfVec τCirc v w).trace.re

/-- Indicator `g(x, w)` (`main.tex:477-478`): holds iff `Tr[τ^{⋆}_{X|w}] > 0` and
`P^{τ^{⋆}}_{X|w}(x) ≤ 2^{2ℓ + 5r} · 2^{-n}`. -/
def indicatorG [Fintype X] [Fintype V] (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (ℓ r : ℝ) (x : X) (w : W) : Prop :=
  0 < (condXOfW τStar w).trace.re ∧
    inducedDistW τStar w x ≤
      (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))

theorem propG2_iff [Fintype X] [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (ℓ : ℝ) (v : EuclideanSpace ℂ V) (w : W) :
    propG2 ρ ℓ v w ↔
      vecL2Norm (inducedDist ρ v w) ≤
        (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by rfl

theorem propGInf_iff [Fintype X] [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (ℓ r : ℝ) (v : EuclideanSpace ℂ V) (w : W) :
    propGInf ρ ℓ r v w ↔
      lInfNorm (inducedDist ρ v w) ≤
        (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) := by rfl

theorem propGa_iff [Fintype X] [Fintype V] (M : A → X → ℝ)
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ) (a : A)
    (v : EuclideanSpace ℂ V) (w : W) :
    propGa M ρ r a v w ↔ |realInner (M a) (inducedDist ρ v w)| ≤ (2 : ℝ) ^ (-r) := by rfl

theorem propGt_iff [Fintype X] [Fintype V]
    (τStar τCirc : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ)
    (v : EuclideanSpace ℂ V) (w : W) :
    propGt τStar τCirc r v w ↔
      (1 - (2 : ℝ) ^ (-r)) * (condXOfVec τStar v w).trace.re ≤
        (condXOfVec τCirc v w).trace.re := by rfl

theorem indicatorG_iff [Fintype X] [Fintype V]
    (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) (x : X) (w : W) :
    indicatorG τStar ℓ r x w ↔
      0 < (condXOfW τStar w).trace.re ∧
        inducedDistW τStar w x ≤
          (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) := by rfl

/-- Step 1 truncation `τ^{⋆} = τ^{|G_2}` (`main.tex:474`). -/
noncomputable def tauStarOf [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ : ℝ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  truncateCQ τ (propG2 τ ℓ)

/-- Step 2a diagonal projection `τ^{∘}` zeroing out `(x, w)` blocks where `g(x, w) = 0`
(`main.tex:479, 538`). -/
noncomputable def tauCircOf [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq W]
    (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  cqOfBlocks fun x w =>
    @ite _ (indicatorG τStar ℓ r x w) (Classical.propDecidable _) (condV τStar x w) 0

/-- Step 2b truncation `τ^{∞} = τ^{∘ | G_∞ ∧ G_t}` (`main.tex:482`). -/
noncomputable def tauInfOf [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (τStar τCirc : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  truncateCQ τCirc (fun v w => propGInf τCirc ℓ r v w ∧ propGt τStar τCirc r v w)

/-- Step 3 truncation `τ^{a} = τ^{∞ | G_a}` (`main.tex:484`). -/
noncomputable def tauAOf [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (M : A → X → ℝ) (τInf : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ) (a : A) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  truncateCQ τInf (propGa M τInf r a)

/-- Sample-conditioned system `τ^{a, b} = (Diag 1_{a,b} ⊗ I_{VW}) τ^a` (`main.tex:698`),
where `b = true` represents `+1` and `b = false` represents `-1`. -/
noncomputable def tauABOf [DecidableEq X] [DecidableEq W]
    (M : A → X → ℝ) (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (a : A) (b : Bool) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  cqOfBlocks fun x w => if signToBool (M a x) = b then condV τA x w else 0

theorem tauStarOf_eq [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W] (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ : ℝ) :
    tauStarOf τ ℓ = truncateCQ τ (propG2 τ ℓ) := by rfl

theorem tauInfOf_eq [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (τStar τCirc : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) :
    tauInfOf τStar τCirc ℓ r =
      truncateCQ τCirc (fun v w => propGInf τCirc ℓ r v w ∧ propGt τStar τCirc r v w) := by rfl

theorem tauAOf_eq [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (M : A → X → ℝ) (τInf : Matrix (X × (V × W)) (X × (V × W)) ℂ) (r : ℝ) (a : A) :
    tauAOf M τInf r a = truncateCQ τInf (propGa M τInf r a) := by rfl

theorem tauABOf_apply [DecidableEq X] [DecidableEq W]
    (M : A → X → ℝ) (τA : Matrix (X × (V × W)) (X × (V × W)) ℂ) (a : A) (b : Bool)
    (p q : X × (V × W)) :
    tauABOf M τA a b p q =
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then
        (if signToBool (M a p.1) = b then condV τA p.1 p.2.2 else 0) p.2.1 q.2.1
      else 0 := by
  simp [tauABOf, cqOfBlocks_apply]

/-- Evolution step applying stage channels `Φ a (signToBool (M a x))` to an `a`-indexed family
of classical–quantum systems `ρa : A → Matrix`. -/
noncomputable def evolveStepFamily [DecidableEq X] [Fintype A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    (ρa : A → Matrix (X × (V × W)) (X × (V × W)) ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  ((Fintype.card A : ℂ)⁻¹) •
    ∑ a : A, cqOfVWBlocks fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x)

theorem evolveStepFamily_apply [DecidableEq X] [Fintype A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    (ρa : A → Matrix (X × (V × W)) (X × (V × W)) ℂ) (p q : X × (V × W)) :
    evolveStepFamily M Φ ρa p q =
      ((Fintype.card A : ℂ)⁻¹) *
        ∑ a : A, cqOfVWBlocks
          (fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x)) p q := by
  simp [evolveStepFamily, Matrix.smul_apply, Matrix.sum_apply]

/-- Truncated branching program state `τ^{(t)}_{XVW}` at stage `t ≤ T` (`main.tex:472-488`). -/
noncomputable def truncTau [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) :
    (t : ℕ) → t ≤ T →
      Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ
  | 0, _ => initialState X q m
  | t + 1, ht =>
      let τt := truncTau bp M ℓ r t (Nat.le_of_succ_le ht)
      let τStar := tauStarOf τt ℓ
      let τCirc := tauCircOf τStar ℓ r
      let τInf := tauInfOf τStar τCirc ℓ r
      evolveStepFamily M (bp.step ⟨t, ht⟩) (fun a => tauAOf M τInf r a)

/-- `τ^{(t, ⋆)}_{XVW}` at stage `t ≤ T`. -/
noncomputable def truncTauStar [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  tauStarOf (truncTau bp M ℓ r t ht) ℓ

/-- `τ^{(t, ∘)}_{XVW}` at stage `t ≤ T`. -/
noncomputable def truncTauCirc [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  tauCircOf (truncTauStar bp M ℓ r t ht) ℓ r

/-- `τ^{(t, ∞)}_{XVW}` at stage `t ≤ T`. -/
noncomputable def truncTauInf [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  tauInfOf (truncTauStar bp M ℓ r t ht) (truncTauCirc bp M ℓ r t ht) ℓ r

/-- `τ^{(t, a)}_{XVW}` at stage `t ≤ T` and sample `a : A`. -/
noncomputable def truncTauA [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T)
    (a : A) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  tauAOf M (truncTauInf bp M ℓ r t ht) r a

/-- `τ^{(t, a, b)}_{XVW}` at stage `t ≤ T`, sample `a : A`, and label `b : Bool`. -/
noncomputable def truncTauAB [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T)
    (a : A) (b : Bool) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  tauABOf M (truncTauA bp M ℓ r t ht a) a b

theorem truncTau_zero [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) :
    truncTau bp M ℓ r 0 (Nat.zero_le T) = initialState X q m := by rfl

theorem truncTau_succ [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) :
    truncTau bp M ℓ r (t + 1) ht =
      evolveStepFamily M (bp.step ⟨t, ht⟩)
        (fun a => truncTauA bp M ℓ r t (Nat.le_of_succ_le ht) a) := by rfl

theorem truncTauStar_eq [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    truncTauStar bp M ℓ r t ht = tauStarOf (truncTau bp M ℓ r t ht) ℓ := by rfl

theorem truncTauCirc_eq [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    truncTauCirc bp M ℓ r t ht = tauCircOf (truncTauStar bp M ℓ r t ht) ℓ r := by rfl

theorem truncTauInf_eq [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T) :
    truncTauInf bp M ℓ r t ht =
      tauInfOf (truncTauStar bp M ℓ r t ht) (truncTauCirc bp M ℓ r t ht) ℓ r := by rfl

theorem truncTauA_eq [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T)
    (a : A) :
    truncTauA bp M ℓ r t ht a = tauAOf M (truncTauInf bp M ℓ r t ht) r a := by rfl

theorem truncTauAB_eq [Fintype X] [DecidableEq X] [Fintype A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (t : ℕ) (ht : t ≤ T)
    (a : A) (b : Bool) :
    truncTauAB bp M ℓ r t ht a b = tauABOf M (truncTauA bp M ℓ r t ht a) a b := by rfl

theorem tauCircOf_condV [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq W]
    (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) (x : X) (w : W) :
    condV (tauCircOf τStar ℓ r) x w =
      @ite _ (indicatorG τStar ℓ r x w) (Classical.propDecidable _) (condV τStar x w) 0 := by
  ext i j
  simp [tauCircOf, condV_apply, cqOfBlocks_apply]

theorem condXOfVec_tauCircOf_diag [Fintype X] [DecidableEq X] [Fintype V]
    [DecidableEq W] (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ)
    (v : EuclideanSpace ℂ V) (w : W) (x : X) :
    condXOfVec (tauCircOf τStar ℓ r) v w x x =
      @ite _ (indicatorG τStar ℓ r x w) (Classical.propDecidable _)
        (condXOfVec τStar v w x x) 0 := by
  classical
  rw [condXOfVec_diag_eq_quadForm, condXOfVec_diag_eq_quadForm, tauCircOf_condV]
  split_ifs <;> simp

theorem condXOfW_tauCircOf_diag [Fintype X] [DecidableEq X] [Fintype V]
    [DecidableEq W] (τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ) (ℓ r : ℝ) (w : W) (x : X) :
    condXOfW (tauCircOf τStar ℓ r) w x x =
      @ite _ (indicatorG τStar ℓ r x w) (Classical.propDecidable _)
        (condXOfW τStar w x x) 0 := by
  classical
  simp only [condXOfW_apply, tauCircOf, cqOfBlocks_apply, and_self, ite_true]
  split_ifs with h
  · exact Finset.sum_congr rfl fun i _ => condV_apply τStar x w i i
  · simp

theorem tauCircOf_isCQSystem [Fintype X] [DecidableEq X] [Fintype V] [Fintype W] [DecidableEq W]
    {τStar : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τStar) (ℓ r : ℝ) :
    IsCQSystem (tauCircOf τStar ℓ r) := by
  classical
  have hsub_psd : ∀ w : W, (condXV τStar w - condXV (tauCircOf τStar ℓ r) w).PosSemidef := by
    intro w
    have hre : Matrix.reindex (Equiv.prodComm X V) (Equiv.prodComm X V)
        (condXV τStar w - condXV (tauCircOf τStar ℓ r) w) =
        blockDiagonal fun x : X => if indicatorG τStar ℓ r x w then 0 else condV τStar x w := by
      ext ⟨i, x⟩ ⟨j, x'⟩
      simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, condXV_apply, tauCircOf,
        cqOfBlocks_apply, blockDiagonal_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      by_cases hx : x = x'
      · subst hx
        simp only [ite_true, and_self]
        split_ifs <;> simp [condV_apply]
      · simp [hx, hτ.classicalXW.apply_eq_zero (Or.inl hx)]
    have hpsd : (Matrix.reindex (Equiv.prodComm X V) (Equiv.prodComm X V)
        (condXV τStar w - condXV (tauCircOf τStar ℓ r) w)).PosSemidef := by
      rw [hre]
      refine posSemidef_blockDiagonal fun x => ?_
      split_ifs
      · exact PosSemidef.zero
      · exact posSemidef_condV hτ.partialDensity.posSemidef x w
    simpa [Matrix.reindex_apply] using hpsd.submatrix (Equiv.prodComm X V)
  have hcirc_psd : (tauCircOf τStar ℓ r).PosSemidef := by
    let e : V × (X × W) ≃ X × (V × W) :=
      { toFun := fun ⟨v, x, w⟩ => ⟨x, v, w⟩
        invFun := fun ⟨x, v, w⟩ => ⟨v, x, w⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hre : Matrix.reindex e.symm e.symm (tauCircOf τStar ℓ r) =
        blockDiagonal fun p : X × W =>
          if indicatorG τStar ℓ r p.1 p.2 then condV τStar p.1 p.2 else 0 := by
      ext ⟨i, x, w⟩ ⟨j, x', w'⟩
      simp only [reindex_apply, submatrix_apply, tauCircOf, cqOfBlocks_apply, blockDiagonal_apply,
        e, Prod.mk.injEq]
      by_cases hxw : x = x' ∧ w = w'
      · rcases hxw with ⟨rfl, rfl⟩
        simp
      · simp [hxw]
    have hpsd : (Matrix.reindex e.symm e.symm (tauCircOf τStar ℓ r)).PosSemidef := by
      rw [hre]
      refine posSemidef_blockDiagonal fun p => ?_
      split_ifs
      · exact posSemidef_condV hτ.partialDensity.posSemidef p.1 p.2
      · exact PosSemidef.zero
    simpa [Matrix.reindex_apply] using hpsd.submatrix e.symm
  refine ⟨⟨hcirc_psd, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
  · have htr_le : (tauCircOf τStar ℓ r).trace.re ≤ τStar.trace.re := by
      rw [trace_eq_sum_condXV, trace_eq_sum_condXV τStar, Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hnn := (Complex.nonneg_iff.mp (hsub_psd w).trace_nonneg).1
      rw [trace_sub, Complex.sub_re] at hnn
      linarith
    exact htr_le.trans hτ.partialDensity.trace_le_one
  · intro x x' v v' w w' hne
    have hnot : ¬ (x = x' ∧ w = w') := fun ⟨hx, hw⟩ => hne.elim (· hx) (· hw)
    simp [tauCircOf, cqOfBlocks_apply, hnot]

theorem tauABOf_isCQSystem [Fintype X] [DecidableEq X] [Fintype V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) {τA : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τA)
    (a : A) (b : Bool) :
    IsCQSystem (tauABOf M τA a b) := by
  have hpsd : (tauABOf M τA a b).PosSemidef := by
    let e : V × (X × W) ≃ X × (V × W) :=
      { toFun := fun ⟨v, x, w⟩ => ⟨x, v, w⟩
        invFun := fun ⟨x, v, w⟩ => ⟨v, x, w⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hre : Matrix.reindex e.symm e.symm (tauABOf M τA a b) =
        blockDiagonal fun p : X × W =>
          if signToBool (M a p.1) = b then condV τA p.1 p.2 else 0 := by
      ext ⟨i, x, w⟩ ⟨j, x', w'⟩
      simp only [reindex_apply, submatrix_apply, tauABOf, cqOfBlocks_apply, blockDiagonal_apply,
        e, Prod.mk.injEq]
      by_cases hxw : x = x' ∧ w = w'
      · rcases hxw with ⟨rfl, rfl⟩; simp
      · simp [hxw]
    have h1 : (Matrix.reindex e.symm e.symm (tauABOf M τA a b)).PosSemidef := by
      rw [hre]
      refine posSemidef_blockDiagonal fun p => ?_
      split_ifs
      · exact posSemidef_condV hτ.partialDensity.posSemidef p.1 p.2
      · exact PosSemidef.zero
    simpa [Matrix.reindex_apply] using h1.submatrix e.symm
  refine ⟨⟨hpsd, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
  · have htr : (tauABOf M τA a b).trace.re ≤ τA.trace.re := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun w _ => ?_
      simp only [tauABOf, cqOfBlocks_apply, and_self, ite_true]
      split_ifs
      · rw [condV_apply]
      · simp only [Matrix.zero_apply, Complex.zero_re]
        have hdiag := (Complex.nonneg_iff.mp
          ((posSemidef_condV hτ.partialDensity.posSemidef x w).diag_nonneg (i := i))).1
        simpa only [condV_apply] using hdiag
    exact htr.trans hτ.partialDensity.trace_le_one
  · intro x x' v v' w w' hne
    have hnot : ¬ (x = x' ∧ w = w') := fun ⟨hx, hw⟩ => hne.elim (· hx) (· hw)
    simp [tauABOf, cqOfBlocks_apply, hnot]

theorem evolveStepFamily_preserves_isCQSystem [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    {ρa : A → Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρa : ∀ a, IsCQSystem (ρa a)) :
    IsCQSystem (evolveStepFamily M Φ ρa) := by
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hcqVW : ∀ (a : A) (x : X), IsCQVW (condVW (ρa a) x) := by
    intro a x
    refine ⟨⟨posSemidef_condVW (hρa a).partialDensity.posSemidef x, ?_⟩,
      IsClassicalOnSnd.of_forall fun v v' w w' hne => by
        rw [condVW_apply]; exact (hρa a).classicalXW.apply_eq_zero (Or.inr hne)⟩
    have hle : (condVW (ρa a) x).trace.re ≤ (ρa a).trace.re := by
      rw [trace_eq_sum_condVW, Complex.re_sum]
      exact Finset.single_le_sum (f := fun y => (condVW (ρa a) y).trace.re)
        (fun y _ => (Complex.nonneg_iff.mp
          (posSemidef_condVW (hρa a).partialDensity.posSemidef y).trace_nonneg).1)
        (Finset.mem_univ x)
    exact hle.trans (hρa a).partialDensity.trace_le_one
  have hterm_psd : ∀ a : A,
      (cqOfVWBlocks fun x =>
        (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x)).PosSemidef := by
    intro a
    let e : (V × W) × X ≃ X × (V × W) := Equiv.prodComm (V × W) X
    have hblk : Matrix.reindex e.symm e.symm
        (cqOfVWBlocks fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x)) =
        blockDiagonal fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x) := by
      ext ⟨p, x⟩ ⟨q, x'⟩
      simp only [reindex_apply, submatrix_apply, cqOfVWBlocks_apply, blockDiagonal_apply, e,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have hpsd : (Matrix.reindex e.symm e.symm
        (cqOfVWBlocks fun x =>
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x))).PosSemidef := by
      rw [hblk]
      exact posSemidef_blockDiagonal fun x =>
        (Φ a (signToBool (M a x))).toQuantumChannel.posSemidef
          (hcqVW a x).partialDensity.posSemidef
    simpa [Matrix.reindex_apply] using hpsd.submatrix e.symm
  have hreal : evolveStepFamily M Φ ρa =
      ((Fintype.card A : ℝ)⁻¹ : ℝ) •
        ∑ a : A, cqOfVWBlocks fun x =>
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x) := by
    ext p q
    simp [evolveStepFamily, Complex.real_smul]
  refine ⟨⟨?_, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
  · rw [hreal]
    exact (posSemidef_sum _ fun a _ => hterm_psd a).smul (inv_nonneg.mpr hcardA.le)
  · rw [hreal, trace_smul, trace_sum]
    have htr_a : ∀ a : A,
        (cqOfVWBlocks fun x =>
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x)).trace =
          (ρa a).trace := by
      intro a
      rw [trace_eq_sum_condVW, trace_eq_sum_condVW (ρa a)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcond : condVW
          (cqOfVWBlocks fun y =>
            (Φ a (signToBool (M a y))).toQuantumChannel (condVW (ρa a) y)) x =
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x) := by
        ext p q; simp [condVW_apply, cqOfVWBlocks_apply]
      rw [hcond, (Φ a (signToBool (M a x))).toQuantumChannel.trace_eq]
    simp_rw [htr_a, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ρa a).trace.re
        ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => (hρa a).partialDensity.trace_le_one)
            (inv_nonneg.mpr hcardA.le)
      _ = 1 := by simp [hcardA.ne']
  · intro x x' v v' w w' hne
    simp only [evolveStepFamily, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    simp only [cqOfVWBlocks_apply]
    rcases hne with hx | hw
    · simp [hx]
    · by_cases hx : x = x'
      · subst hx
        simp only [ite_true]
        exact ((Φ a (signToBool (M a x))).preserves_classical (condVW (ρa a) x)
          (hcqVW a x)).apply_eq_zero hw
      · simp [hx]

theorem truncTau_isCQSystem [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) :
    IsCQSystem (truncTau bp M ℓ r t ht) := by
  induction t with
  | zero => exact initialState_isCQSystem X q m
  | succ t ih =>
    rw [truncTau_succ]
    refine evolveStepFamily_preserves_isCQSystem M _ fun a => ?_
    exact truncateCQ_isCQSystem
      (truncateCQ_isCQSystem
        (tauCircOf_isCQSystem
          (truncateCQ_isCQSystem (ih (Nat.le_of_succ_le ht)) _) ℓ r) _) _

theorem truncTauStar_isCQSystem [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) : IsCQSystem (truncTauStar bp M ℓ r t ht) :=
  truncateCQ_isCQSystem (truncTau_isCQSystem bp M ℓ r t ht) _

theorem truncTauCirc_isCQSystem [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) : IsCQSystem (truncTauCirc bp M ℓ r t ht) :=
  tauCircOf_isCQSystem (truncTauStar_isCQSystem bp M ℓ r t ht) ℓ r

theorem truncTauInf_isCQSystem [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) : IsCQSystem (truncTauInf bp M ℓ r t ht) :=
  truncateCQ_isCQSystem (truncTauCirc_isCQSystem bp M ℓ r t ht) _

theorem truncTauA_isCQSystem [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t ≤ T) (a : A) : IsCQSystem (truncTauA bp M ℓ r t ht a) :=
  truncateCQ_isCQSystem (truncTauInf_isCQSystem bp M ℓ r t ht) _

end TruncatedDefs

/-! ### Section 4.3: Truncation Difference Lemmas and Corollaries -/

section TruncationBounds

variable {X A V W : Type*}

/-- **Lemma 4.6** (`lemma:cinfty`, `main.tex:517-520`): for any `IsCQSystem τ`, letting
`τ⋆ = tauStarOf τ ℓ`, the total `P^{τ⋆}_{X|w}` mass on `{x | ¬ indicatorG τ⋆ ℓ r x w}` is at
most `2^{-5r}`. -/
theorem lemma_cinfty [Fintype X] [DecidableEq X] [Nonempty X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) (ℓ r : ℝ) (w : W) :
    let τStar := tauStarOf τ ℓ
    ∑ x ∈ @Finset.filter X (fun x => ¬ indicatorG τStar ℓ r x w)
        (fun _ => @instDecidableNot _ (Classical.propDecidable _)) Finset.univ,
      inducedDistW τStar w x ≤ (2 : ℝ) ^ (-5 * r) := by
  classical
  intro τStar
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  by_cases htr : 0 < (condXOfW τStar w).trace.re
  · obtain ⟨s, α, v, hα_nn, hα_sum, hv_pos, hconv⟩ := claim_lotp hτStar w htr
    have hG2_each : ∀ i ∈ s,
        vecL2Norm (inducedDist τStar (v i) w) ≤
          (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
      intro i hi
      exact lemma_id_dist_of_distProp τ
        (fun p _ => vecL2Norm p ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
        (v i) w (hv_pos i hi).2
    have hG2_w : vecL2Norm (inducedDistW τStar w) ≤
        (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
      rw [hconv]
      exact vecL2Norm_convex_le s α (fun i => inducedDist τStar (v i) w) hα_nn hα_sum hG2_each
    have hsq_le : ∑ x : X, inducedDistW τStar w x ^ 2 ≤
        (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) := by
      have h1 := pow_le_pow_left₀ (vecL2Norm_nonneg _) hG2_w 2
      rw [vecL2Norm_sq, mul_pow, two_rpow_neg_half_logb_card_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      rw [two_rpow_neg_logb_card]
      simpa [mul_comm] using h1
    let T : ℝ := (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))
    have hT_pos : 0 < T := by positivity
    have hdist_nn : ∀ x : X, 0 ≤ inducedDistW τStar w x := fun x => by
      simp only [inducedDistW_apply]
      have hdiag_nn : 0 ≤ (condXOfW τStar w x x).re := by
        rw [condXOfW_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        have hd := (Complex.nonneg_iff.mp
          ((posSemidef_condV hτStar.partialDensity.posSemidef x w).diag_nonneg (i := i))).1
        simpa only [condV_apply] using hd
      exact div_nonneg hdiag_nn htr.le
    have hmarkov : T * ∑ x ∈ Finset.univ.filter (fun x => ¬ indicatorG τStar ℓ r x w),
          inducedDistW τStar w x ≤
        ∑ x : X, inducedDistW τStar w x ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ Finset.univ.filter (fun x => ¬ indicatorG τStar ℓ r x w),
              T * inducedDistW τStar w x
          ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ indicatorG τStar ℓ r x w),
              inducedDistW τStar w x ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, indicatorG, not_and,
              not_le] at hx
            have hgt : T < inducedDistW τStar w x := hx htr
            nlinarith [hdist_nn x]
        _ ≤ ∑ x : X, inducedDistW τStar w x ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _
    have hcomb := hmarkov.trans hsq_le
    rw [← le_div_iff₀' hT_pos] at hcomb
    refine hcomb.trans_eq ?_
    dsimp only [T]
    have h2n : (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) ≠ 0 := by positivity
    have hsplit : (2 : ℝ) ^ (2 * ℓ + 5 * r) = (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (5 * r) :=
      Real.rpow_add (by norm_num) _ _
    rw [hsplit, show (-5 * r : ℝ) = -(5 * r) by ring]
    have h2l : (2 : ℝ) ^ (2 * ℓ) ≠ 0 := by positivity
    have h2r : (2 : ℝ) ^ (5 * r) ≠ 0 := by positivity
    field_simp [h2n, h2l, h2r]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  · have htr0 : (condXOfW τStar w).trace.re = 0 := by
      have hnn : 0 ≤ (condXOfW τStar w).trace.re := by
        rw [trace_condXOfW_eq_trace_condXV]
        exact (Complex.nonneg_iff.mp
          (posSemidef_condXV hτStar.partialDensity.posSemidef w).trace_nonneg).1
      linarith
    have hzero : ∀ x : X, inducedDistW τStar w x = 0 := fun x => by
      simp [inducedDistW_apply, htr0]
    simp only [hzero, Finset.sum_const_zero]
    positivity

/-- **Corollary 4.7** (`cor:g_inf1`, `main.tex:531-535`):
`τ^{(t,⋆)}_{XV|w} - τ^{(t,∘)}_{XV|w}` is PSD,
`Tr[τ^{(t,∘)}_{XV|w}] ≥ (1 - 2^{-5r}) Tr[τ^{(t,⋆)}_{XV|w}]`, and
`‖τ^{(t,∘)}_{XVW} - τ^{(t,⋆)}_{XVW}‖_Tr ≤ 2^{-5r}`. -/
theorem cor_g_inf1 [Fintype X] [DecidableEq X] [Nonempty X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) (ℓ r : ℝ) :
    let τStar := tauStarOf τ ℓ
    let τCirc := tauCircOf τStar ℓ r
    (∀ w : W, (condXV τStar w - condXV τCirc w).PosSemidef) ∧
    (∀ w : W, (1 - (2 : ℝ) ^ (-5 * r)) * (condXV τStar w).trace.re ≤ (condXV τCirc w).trace.re) ∧
    (τCirc - τStar).traceNorm ≤ (2 : ℝ) ^ (-5 * r) := by
  classical
  intro τStar τCirc
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  have hsub_psd : ∀ w : W, (condXV τStar w - condXV τCirc w).PosSemidef := by
    intro w
    have hre : Matrix.reindex (Equiv.prodComm X V) (Equiv.prodComm X V)
        (condXV τStar w - condXV τCirc w) =
        blockDiagonal fun x : X => if indicatorG τStar ℓ r x w then 0 else condV τStar x w := by
      ext ⟨i, x⟩ ⟨j, x'⟩
      simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, condXV_apply, τCirc, tauCircOf,
        cqOfBlocks_apply, blockDiagonal_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk]
      by_cases hx : x = x'
      · subst hx
        simp only [ite_true, and_self]
        split_ifs <;> simp [condV_apply]
      · simp [hx, hτStar.classicalXW.apply_eq_zero (Or.inl hx)]
    have hpsd : (Matrix.reindex (Equiv.prodComm X V) (Equiv.prodComm X V)
        (condXV τStar w - condXV τCirc w)).PosSemidef := by
      rw [hre]
      refine posSemidef_blockDiagonal fun x => ?_
      split_ifs
      · exact PosSemidef.zero
      · exact posSemidef_condV hτStar.partialDensity.posSemidef x w
    simpa [Matrix.reindex_apply] using hpsd.submatrix (Equiv.prodComm X V)
  have htr_diff : ∀ w : W,
      (condXV τStar w).trace.re - (condXV τCirc w).trace.re ≤
        (2 : ℝ) ^ (-5 * r) * (condXV τStar w).trace.re := by
    intro w
    have heq : (condXV τStar w).trace.re - (condXV τCirc w).trace.re =
        ∑ x ∈ Finset.univ.filter (fun x => ¬ indicatorG τStar ℓ r x w),
          (condXOfW τStar w x x).re := by
      rw [← trace_condXOfW_eq_trace_condXV, ← trace_condXOfW_eq_trace_condXV]
      simp only [Matrix.trace, diag_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc := condXOfW_tauCircOf_diag τStar ℓ r w x
      change (condXOfW τStar w x x).re - (condXOfW (tauCircOf τStar ℓ r) w x x).re = _
      rw [hc]
      by_cases h : indicatorG τStar ℓ r x w <;> simp [h]
    rw [heq]
    by_cases hpos : 0 < (condXOfW τStar w).trace.re
    · have hterm : ∀ x : X,
          (condXOfW τStar w x x).re = inducedDistW τStar w x * (condXOfW τStar w).trace.re := by
        intro x
        simp only [inducedDistW_apply]
        exact (div_mul_cancel₀ _ hpos.ne').symm
      simp_rw [hterm, ← Finset.sum_mul, trace_condXOfW_eq_trace_condXV]
      exact mul_le_mul_of_nonneg_right (lemma_cinfty hτ ℓ r w)
        (by rw [← trace_condXOfW_eq_trace_condXV]; exact hpos.le)
    · have htr0 : (condXOfW τStar w).trace.re = 0 := by
        have hnn : 0 ≤ (condXOfW τStar w).trace.re := by
          rw [trace_condXOfW_eq_trace_condXV]
          exact (Complex.nonneg_iff.mp
            (posSemidef_condXV hτStar.partialDensity.posSemidef w).trace_nonneg).1
        linarith
      have hzero : ∀ x : X, (condXOfW τStar w x x).re = 0 := by
        have hsum0 : ∑ y : X, (condXOfW τStar w y y).re = 0 := by
          simpa [Matrix.trace, Complex.re_sum] using htr0
        exact fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
          rw [condXOfW_apply, Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          have hd := (Complex.nonneg_iff.mp
            ((posSemidef_condV hτStar.partialDensity.posSemidef y w).diag_nonneg (i := i))).1
          simpa only [condV_apply] using hd).mp hsum0 x (Finset.mem_univ x)
      simp only [hzero, Finset.sum_const_zero, ← trace_condXOfW_eq_trace_condXV, htr0, mul_zero,
        le_refl]
  refine ⟨hsub_psd, fun w => by linarith [htr_diff w], ?_⟩
  have hneg : (τCirc - τStar).traceNorm = (τStar - τCirc).traceNorm := by
    have h1 : τCirc - τStar = (-1 : ℂ) • (τStar - τCirc) := by ext p q; simp
    rw [h1, traceNorm_smul]
    simp
  rw [hneg]
  have hdiagW : ∀ x x' v v' w w', w ≠ w' → (τStar - τCirc) (x, v, w) (x', v', w') = 0 := by
    intro x x' v v' w w' hne
    simp only [Matrix.sub_apply, hτStar.classicalXW.apply_eq_zero (Or.inr hne),
      hτCirc.classicalXW.apply_eq_zero (Or.inr hne), sub_self]
  rw [traceNorm_eq_sum_condXV hdiagW]
  calc ∑ w : W, (condXV (τStar - τCirc) w).traceNorm
      = ∑ w : W, ((condXV τStar w).trace.re - (condXV τCirc w).trace.re) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [condXV_sub, traceNorm_of_posSemidef (hsub_psd w), trace_sub, Complex.sub_re]
    _ ≤ ∑ w : W, (2 : ℝ) ^ (-5 * r) * (condXV τStar w).trace.re :=
        Finset.sum_le_sum fun w _ => htr_diff w
    _ = (2 : ℝ) ^ (-5 * r) * τStar.trace.re := by
        rw [← Finset.mul_sum, trace_eq_sum_condXV, Complex.re_sum]
    _ ≤ (2 : ℝ) ^ (-5 * r) * 1 :=
        mul_le_mul_of_nonneg_left hτStar.partialDensity.trace_le_one (by positivity)
    _ = (2 : ℝ) ^ (-5 * r) := mul_one _

/-- **Lemma 4.8** (`main.tex:555-557`): for unit `v` and `w` with positive trace in `τ^{∘}`,
if either `G_∞(v, w)` or `G_t(v, w)` is violated (with `1 ≤ r`), then
`Tr[τ^{∘}_{X|v,w}] < 2 · 2^{-4r} · Tr[τ^{∘}_{X|w}]`. -/
theorem lemma_g_inf_weight [Fintype X] [DecidableEq X] [Nonempty X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) {ℓ r : ℝ} (hr : 1 ≤ r)
    {v : EuclideanSpace ℂ V} (hv : ‖v‖ = 1) (w : W)
    (hpos : 0 < (condXOfVec (tauCircOf (tauStarOf τ ℓ) ℓ r) v w).trace.re)
    (hviol : ¬ propGInf (tauCircOf (tauStarOf τ ℓ) ℓ r) ℓ r v w ∨
      ¬ propGt (tauStarOf τ ℓ) (tauCircOf (tauStarOf τ ℓ) ℓ r) r v w) :
    (condXOfVec (tauCircOf (tauStarOf τ ℓ) ℓ r) v w).trace.re <
      2 * (2 : ℝ) ^ (-4 * r) * (condXOfW (tauCircOf (tauStarOf τ ℓ) ℓ r) w).trace.re := by
  classical
  set τStar := tauStarOf τ ℓ
  set τCirc := tauCircOf τStar ℓ r
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  obtain ⟨hsub_psd, htr_ge, _⟩ := cor_g_inf1 hτ ℓ r
  have h2_5r : (2 : ℝ) ^ (-5 * r) ≤ 1 / 32 := by
    have h1 : -5 * r ≤ -5 := by linarith
    calc (2 : ℝ) ^ (-5 * r) ≤ (2 : ℝ) ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 1 / 32 := by norm_num
  have h1m5 : 1 / 2 < 1 - (2 : ℝ) ^ (-5 * r) := by linarith
  have htr_circ_pos : 0 < (condXOfW τCirc w).trace.re := by
    have hle : (condXOfVec τCirc v w).trace.re ≤ (condXOfW τCirc w).trace.re := by
      have hmarg : margVOfW τCirc w = partialTraceLeft (condXV τCirc w) := by
        ext i j; simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply]
      rw [trace_condXOfVec_eq_quadForm, trace_condXOfW_eq_trace_condXV,
        ← trace_margVOfW_eq_trace_condXV, hmarg]
      exact quadForm_re_le_trace_of_posSemidef
        (posSemidef_partialTraceLeft (posSemidef_condXV hτCirc.partialDensity.posSemidef w)) hv
    linarith
  rcases hviol with hGinf | hGt
  · unfold propGInf at hGinf
    rw [lInfNorm_le_iff (by positivity)] at hGinf
    push Not at hGinf
    obtain ⟨x, hx⟩ := hGinf
    have hpx_nn : 0 ≤ inducedDist τCirc v w x := by
      rw [inducedDist_apply]
      exact div_nonneg (condXOfVec_diag_nonneg hτCirc.partialDensity.posSemidef v w x) hpos.le
    rw [abs_of_nonneg hpx_nn] at hx
    have hpx_pos : 0 < inducedDist τCirc v w x := lt_of_le_of_lt (by positivity) hx
    have hdiag_pos : 0 < (condXOfVec τCirc v w x x).re := by
      simp only [inducedDist_apply] at hpx_pos
      exact (div_pos_iff_of_pos_right hpos).mp hpx_pos
    have hg : indicatorG τStar ℓ r x w := by
      by_contra hng
      have h0 : condXOfVec τCirc v w x x = 0 := by
        rw [condXOfVec_tauCircOf_diag]
        simp [hng]
      rw [h0, Complex.zero_re] at hdiag_pos
      exact lt_irrefl 0 hdiag_pos
    have hdiag_le : (condXOfVec τCirc v w x x).re ≤ (condXOfW τCirc w x x).re := by
      rw [condXOfVec_diag_eq_quadForm]
      have htr : (condV τCirc x w).trace.re = (condXOfW τCirc w x x).re := by
        simp [Matrix.trace, diag_apply, condV_apply, condXOfW_apply, Complex.re_sum]
      rw [← htr]
      exact quadForm_re_le_trace_of_posSemidef
        (posSemidef_condV hτCirc.partialDensity.posSemidef x w) hv
    have hstar_x : (condXOfW τCirc w x x).re =
        inducedDistW τStar w x * (condXOfW τStar w).trace.re := by
      rw [condXOfW_tauCircOf_diag]
      simp only [hg, ite_true, inducedDistW_apply]
      exact (div_mul_cancel₀ _ hg.1.ne').symm
    have htr_star_le : (condXOfW τStar w).trace.re < 2 * (condXOfW τCirc w).trace.re := by
      have h1 := htr_ge w
      rw [← trace_condXOfW_eq_trace_condXV, ← trace_condXOfW_eq_trace_condXV] at h1
      have hstar_pos : 0 < (condXOfW τStar w).trace.re := hg.1
      nlinarith
    have hnum : (condXOfVec τCirc v w).trace.re * inducedDist τCirc v w x <
        (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) *
          (2 * (condXOfW τCirc w).trace.re) := by
      have heq : (condXOfVec τCirc v w).trace.re * inducedDist τCirc v w x =
          (condXOfVec τCirc v w x x).re := by
        simp only [inducedDist_apply]
        exact mul_div_cancel₀ _ hpos.ne'
      rw [heq]
      calc (condXOfVec τCirc v w x x).re
          ≤ (condXOfW τCirc w x x).re := hdiag_le
        _ = inducedDistW τStar w x * (condXOfW τStar w).trace.re := hstar_x
        _ ≤ (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) *
              (condXOfW τStar w).trace.re :=
            mul_le_mul_of_nonneg_right hg.2 hg.1.le
        _ < (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) *
              (2 * (condXOfW τCirc w).trace.re) :=
            mul_lt_mul_of_pos_left htr_star_le (by positivity)
    have hden_pos :
        0 < (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) := by
      positivity
    have hmul : (condXOfVec τCirc v w).trace.re *
          ((2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))) <
        (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) *
          (2 * (condXOfW τCirc w).trace.re) :=
      lt_trans (mul_lt_mul_of_pos_left hx hpos) hnum
    have hsplit : (2 : ℝ) ^ (2 * ℓ + 5 * r) =
        (2 : ℝ) ^ (-4 * r) * (2 : ℝ) ^ (2 * ℓ + 9 * r) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hsplit] at hmul
    have hfac : (2 : ℝ) ^ (-4 * r) * (2 : ℝ) ^ (2 * ℓ + 9 * r) *
          (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) * (2 * (condXOfW τCirc w).trace.re) =
        (2 * (2 : ℝ) ^ (-4 * r) * (condXOfW τCirc w).trace.re) *
          ((2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)))) := by ring
    rw [hfac] at hmul
    exact lt_of_mul_lt_mul_right hmul hden_pos.le
  · unfold propGt at hGt
    push Not at hGt
    have hdiff_le : (condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re ≤
        (condXV τStar w).trace.re - (condXV τCirc w).trace.re := by
      have h1 : (condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re =
          (star v.ofLp ⬝ᵥ (partialTraceLeft (condXV τStar w - condXV τCirc w) *ᵥ v.ofLp)).re := by
        rw [trace_condXOfVec_eq_quadForm, trace_condXOfVec_eq_quadForm, ← Complex.sub_re]
        congr 1
        have hsub : margVOfW τStar w - margVOfW τCirc w =
            partialTraceLeft (condXV τStar w - condXV τCirc w) := by
          ext i j
          simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply, Finset.sum_sub_distrib]
        rw [← hsub, Matrix.sub_mulVec, dotProduct_sub]
      have h2 : (condXV τStar w).trace.re - (condXV τCirc w).trace.re =
          (partialTraceLeft (condXV τStar w - condXV τCirc w)).trace.re := by
        rw [trace_partialTraceLeft, trace_sub, Complex.sub_re]
      rw [h1, h2]
      exact quadForm_re_le_trace_of_posSemidef (posSemidef_partialTraceLeft (hsub_psd w)) hv
    have htr_star_le : (condXV τStar w).trace.re ≤ 2 * (condXV τCirc w).trace.re := by
      have h1 := htr_ge w
      have hnn : 0 ≤ (condXV τStar w).trace.re :=
        (Complex.nonneg_iff.mp
          (posSemidef_condXV hτStar.partialDensity.posSemidef w).trace_nonneg).1
      nlinarith
    have hdiff_bound : (condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re ≤
        2 * (2 : ℝ) ^ (-5 * r) * (condXOfW τCirc w).trace.re := by
      have h1 := htr_ge w
      rw [trace_condXOfW_eq_trace_condXV]
      have h2 : (condXV τStar w).trace.re - (condXV τCirc w).trace.re ≤
          (2 : ℝ) ^ (-5 * r) * (condXV τStar w).trace.re := by linarith
      have h3 : (2 : ℝ) ^ (-5 * r) * (condXV τStar w).trace.re ≤
          (2 : ℝ) ^ (-5 * r) * (2 * (condXV τCirc w).trace.re) :=
        mul_le_mul_of_nonneg_left htr_star_le (by positivity)
      linarith
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (-r) := by positivity
    have h2r_lt : (2 : ℝ) ^ (-r) < 1 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ < 1 := by norm_num
    have hstep1 : (2 : ℝ) ^ (-r) * (condXOfVec τCirc v w).trace.re <
        (1 - (2 : ℝ) ^ (-r)) *
          ((condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re) := by
      nlinarith
    have hstep2 : (1 - (2 : ℝ) ^ (-r)) *
          ((condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re) <
        2 * (2 : ℝ) ^ (-5 * r) * (condXOfW τCirc w).trace.re := by
      have h1 : (1 - (2 : ℝ) ^ (-r)) *
            ((condXOfVec τStar v w).trace.re - (condXOfVec τCirc v w).trace.re) ≤
          (1 - (2 : ℝ) ^ (-r)) * (2 * (2 : ℝ) ^ (-5 * r) * (condXOfW τCirc w).trace.re) :=
        mul_le_mul_of_nonneg_left hdiff_bound (by linarith)
      have h2 : (1 - (2 : ℝ) ^ (-r)) * (2 * (2 : ℝ) ^ (-5 * r) * (condXOfW τCirc w).trace.re) <
          1 * (2 * (2 : ℝ) ^ (-5 * r) * (condXOfW τCirc w).trace.re) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith
    have hcomb := lt_trans hstep1 hstep2
    have hsplit : (2 : ℝ) ^ (-5 * r) = (2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-4 * r) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hsplit] at hcomb
    have hfac : 2 * ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-4 * r)) * (condXOfW τCirc w).trace.re =
        (2 : ℝ) ^ (-r) * (2 * (2 : ℝ) ^ (-4 * r) * (condXOfW τCirc w).trace.re) := by ring
    rw [hfac] at hcomb
    exact lt_of_mul_lt_mul_left hcomb h2r_pos.le

/-- **Corollary 4.8** (`cor:g_inf2`, `main.tex:584-586`):
`‖τ^{(t,∞)}_{XVW} - τ^{(t,∘)}_{XVW}‖_Tr ≤ 5 · 2^{q - 2r}`. -/
theorem cor_g_inf2 [Fintype X] [DecidableEq X] [Nonempty X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) {q : ℕ}
    (hV : Fintype.card V ≤ 2 ^ q) {ℓ r : ℝ} (hr : 1 ≤ r) :
    let τStar := tauStarOf τ ℓ
    let τCirc := tauCircOf τStar ℓ r
    let τInf := tauInfOf τStar τCirc ℓ r
    (τInf - τCirc).traceNorm ≤ 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by
  intro τStar τCirc τInf
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  have hτInf : IsCQSystem τInf := truncateCQ_isCQSystem hτCirc _
  have hneg : (τInf - τCirc).traceNorm = (τCirc - τInf).traceNorm := by
    have h1 : τInf - τCirc = (-1 : ℂ) • (τCirc - τInf) := by ext p q; simp
    rw [h1, traceNorm_smul]; simp
  rw [hneg]
  have hdiagW : ∀ x x' v v' w w', w ≠ w' → (τCirc - τInf) (x, v, w) (x', v', w') = 0 := by
    intro x x' v v' w w' hne
    simp only [Matrix.sub_apply, hτCirc.classicalXW.apply_eq_zero (Or.inr hne),
      hτInf.classicalXW.apply_eq_zero (Or.inr hne), sub_self]
  rw [traceNorm_eq_sum_condXV hdiagW]
  have hw_bound : ∀ w : W,
      (condXV (τCirc - τInf) w).traceNorm ≤
        5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (condXV τCirc w).trace.re := by
    intro w
    rw [condXV_sub]
    let G := fun v w => propGInf τCirc ℓ r v w ∧ propGt τStar τCirc r v w
    let wt := chosenTruncationWitness (condXV τCirc w) (fun v => G v w)
    have htr_nn : 0 ≤ (condXV τCirc w).trace.re :=
      (Complex.nonneg_iff.mp (posSemidef_condXV hτCirc.partialDensity.posSemidef w).trace_nonneg).1
    have htraced := lemma_traced hτCirc G w
    have hterm : ∀ i : Fin wt.vecs.length,
        Real.sqrt ((condXOfVec τCirc wt.vecs[i] w).trace.re * (condXV τCirc w).trace.re) ≤
          Real.sqrt 2 * (2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re := by
      intro i
      have hviol_i : ¬ propGInf τCirc ℓ r wt.vecs[i] w ∨ ¬ propGt τStar τCirc r wt.vecs[i] w :=
        not_and_or.mp (wt.violated i).2
      have hpos_i : 0 < (condXOfVec τCirc wt.vecs[i] w).trace.re := by
        simpa [condXOfVec_eq_condXOfVecBip] using (wt.violated i).1
      have hwt_lt := lemma_g_inf_weight hτ hr (wt.orthonormal i).1 w hpos_i hviol_i
      rw [trace_condXOfW_eq_trace_condXV] at hwt_lt
      have hprod_le : (condXOfVec τCirc wt.vecs[i] w).trace.re * (condXV τCirc w).trace.re ≤
          2 * ((2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re) ^ 2 := by
        have hsq2 : ((2 : ℝ) ^ (-2 * r)) ^ 2 = (2 : ℝ) ^ (-4 * r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        rw [mul_pow, hsq2]
        nlinarith [hwt_lt, htr_nn]
      calc Real.sqrt ((condXOfVec τCirc wt.vecs[i] w).trace.re * (condXV τCirc w).trace.re)
          ≤ Real.sqrt (2 * ((2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re) ^ 2) :=
            Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt 2 * ((2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt 2 * (2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re := by ring
    have hlen : (wt.vecs.length : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
      have h1 : wt.vecs.length ≤ 2 ^ q := wt.length_le_card.trans hV
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    have h3sq2 : 3 * Real.sqrt 2 ≤ 5 := by
      have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    calc (condXV τCirc w - condXV τInf w).traceNorm
        ≤ 3 * ∑ i : Fin wt.vecs.length,
            Real.sqrt ((condXOfVec τCirc wt.vecs[i] w).trace.re * (condXV τCirc w).trace.re) :=
          htraced
      _ ≤ 3 * ∑ _i : Fin wt.vecs.length,
            Real.sqrt 2 * (2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
      _ = (3 * Real.sqrt 2) * (wt.vecs.length : ℝ) *
            ((2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 5 * (2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-2 * r) * (condXV τCirc w).trace.re) := by
          have h1 : (3 * Real.sqrt 2) * (wt.vecs.length : ℝ) ≤ 5 * (2 : ℝ) ^ (q : ℝ) :=
            mul_le_mul h3sq2 hlen (Nat.cast_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (condXV τCirc w).trace.re := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show -(2 * r) = -2 * r by ring]
          ring
  calc ∑ w : W, (condXV (τCirc - τInf) w).traceNorm
      ≤ ∑ w : W, 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * (condXV τCirc w).trace.re :=
        Finset.sum_le_sum fun w _ => hw_bound w
    _ = 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * τCirc.trace.re := by
        rw [← Finset.mul_sum, trace_eq_sum_condXV, Complex.re_sum]
    _ ≤ 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) * 1 :=
        mul_le_mul_of_nonneg_left hτCirc.partialDensity.trace_le_one (by positivity)
    _ = 5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := mul_one _

/-- **Lemma 4.9** (`lemma:2norm`, `main.tex:597-600`): for every `v` and `w` with positive trace
in `τ^{∞}` (and `1 ≤ r`), `‖P^{τ^{∞}}_{X|v,w}‖₂ ≤ (1 - 2^{-r})⁻¹ · 2^ℓ · 2^{-n/2}`. -/
theorem lemma_2norm [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) {ℓ r : ℝ} (hr : 1 ≤ r)
    (v : EuclideanSpace ℂ V) (w : W)
    (hpos : 0 < (condXOfVec (tauInfOf (tauStarOf τ ℓ)
      (tauCircOf (tauStarOf τ ℓ) ℓ r) ℓ r) v w).trace.re) :
    vecL2Norm (inducedDist (tauInfOf (tauStarOf τ ℓ)
      (tauCircOf (tauStarOf τ ℓ) ℓ r) ℓ r) v w) ≤
      (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ *
        (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
  classical
  set τStar := tauStarOf τ ℓ
  set τCirc := tauCircOf τStar ℓ r
  set τInf := tauInfOf τStar τCirc ℓ r
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  obtain ⟨v', _, _, hpos_circ, ⟨_, hGt⟩, hdist1, _⟩ :=
    lemma_id_dist τCirc (fun u w => propGInf τCirc ℓ r u w ∧ propGt τStar τCirc r u w) v w hpos
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    linarith
  have hdiag_le : ∀ x : X,
      (condXOfVec τCirc v' w x x).re ≤ (condXOfVec τStar v' w x x).re := by
    intro x
    rw [condXOfVec_tauCircOf_diag]
    split_ifs
    · exact le_rfl
    · simp only [Complex.zero_re]
      exact condXOfVec_diag_nonneg hτStar.partialDensity.posSemidef v' w x
  have htr_star_pos : 0 < (condXOfVec τStar v' w).trace.re := by
    have hle : (condXOfVec τCirc v' w).trace.re ≤ (condXOfVec τStar v' w).trace.re := by
      simp only [Matrix.trace, diag_apply, Complex.re_sum]
      exact Finset.sum_le_sum fun x _ => hdiag_le x
    linarith
  have hG2_star : vecL2Norm (inducedDist τStar v' w) ≤
      (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) :=
    lemma_id_dist_of_distProp τ
      (fun p _ => vecL2Norm p ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
      v' w htr_star_pos
  have hpt_le : ∀ x : X,
      inducedDist τCirc v' w x ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ * inducedDist τStar v' w x := by
    intro x
    simp only [inducedDist_apply]
    have hgt' : (1 - (2 : ℝ) ^ (-r)) * (condXOfVec τStar v' w).trace.re ≤
        (condXOfVec τCirc v' w).trace.re := hGt
    calc (condXOfVec τCirc v' w x x).re / (condXOfVec τCirc v' w).trace.re
        ≤ (condXOfVec τStar v' w x x).re / (condXOfVec τCirc v' w).trace.re :=
          div_le_div_of_nonneg_right (hdiag_le x) hpos_circ.le
      _ ≤ (condXOfVec τStar v' w x x).re /
            ((1 - (2 : ℝ) ^ (-r)) * (condXOfVec τStar v' w).trace.re) :=
          div_le_div_of_nonneg_left
            (condXOfVec_diag_nonneg hτStar.partialDensity.posSemidef v' w x)
            (mul_pos h1mr_pos htr_star_pos) hgt'
      _ = (1 - (2 : ℝ) ^ (-r))⁻¹ *
            ((condXOfVec τStar v' w x x).re / (condXOfVec τStar v' w).trace.re) := by
          field_simp [h1mr_pos.ne', htr_star_pos.ne']
  rw [show τInf = truncateCQ τCirc
        (fun u w => propGInf τCirc ℓ r u w ∧ propGt τStar τCirc r u w) from
      tauInfOf_eq τStar τCirc ℓ r, hdist1]
  have hnorm_le : vecL2Norm (inducedDist τCirc v' w) ≤
      (1 - (2 : ℝ) ^ (-r))⁻¹ * vecL2Norm (inducedDist τStar v' w) := by
    rw [← abs_of_pos (inv_pos.mpr h1mr_pos), ← vecL2Norm_smul, vecL2Norm_eq_sqrt, vecL2Norm_eq_sqrt]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
    have hnn : 0 ≤ inducedDist τCirc v' w x := by
      rw [inducedDist_apply]
      exact div_nonneg (condXOfVec_diag_nonneg hτCirc.partialDensity.posSemidef v' w x) hpos_circ.le
    exact pow_le_pow_left₀ hnn (hpt_le x) 2
  calc vecL2Norm (inducedDist τCirc v' w)
      ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ * vecL2Norm (inducedDist τStar v' w) := hnorm_le
    _ ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ *
          ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) :=
        mul_le_mul_of_nonneg_left hG2_star (inv_nonneg.mpr h1mr_pos.le)
    _ = (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ *
          (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by ring

/-- Sharper constant version of **Lemma 4.10** (`lemma:g_a`, `main.tex:610-613`), giving
`(5 / 8) · 2^{-2r}` fraction of bad `a` (which yields the exact constant `1 · 2^{-2r}` in
Corollary 4.11 via `(8 / 5) · (5 / 8) = 1`). -/
theorem lemma_g_a_sharp [Fintype X] [Fintype A] [Nonempty A] [Fintype V]
    {M : A → X → ℝ} {k' ℓ' r' r : ℝ} {q : ℕ}
    (hM : IsL2Extractor M k' ℓ' r')
    (hV : Fintype.card V ≤ 2 ^ q)
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hkr : 2 * r ≤ k' - 1)
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef)
    (hl2 : ∀ v : EuclideanSpace ℂ V, ‖v‖ = 1 → 0 < (condXOfVecBip τ v).trace.re →
      vecL2Norm (inducedDistBip τ v) ≤
        (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) :
    ((@Finset.filter A (fun a : A =>
      ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip τ v).trace.re ∧
        (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip τ v)|)
      (fun _ => Classical.propDecidable _) Finset.univ).card : ℝ) /
      (Fintype.card A : ℝ) ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r) := by
  classical
  let S := Finset.univ.filter fun a : A =>
    ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip τ v).trace.re ∧
      (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip τ v)|
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨V', hFV', hDV', Q, τ', hcardV', hτ'_psd, hpt, hcond, hsurj⟩ :=
    exists_whitening_of_posSemidef hτ
  by_cases hV'_empty : IsEmpty V'
  · have hS_empty : S = ∅ := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists]
      rintro v ⟨_, hpos, _⟩
      obtain ⟨u, hu, _⟩ := hsurj v hpos
      have hu0 : u = 0 := by ext j; exact hV'_empty.elim j
      rw [hu0, norm_zero] at hu
      norm_num at hu
    change (S.card : ℝ) / (Fintype.card A : ℝ) ≤ _
    simp only [hS_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  have : Nonempty V' := not_isEmpty_iff.mp hV'_empty
  have hl2' : ∀ u : EuclideanSpace ℂ V', ‖u‖ = 1 →
      vecL2Norm (inducedDistBip τ' u) ≤
        (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) := by
    intro u hu
    have htr1 : (condXOfVecBip τ' u).trace.re = 1 := by
      rw [trace_condXOfVecBip_eq_quadForm, hpt, one_mulVec]
      have hsq : ∑ i : V', ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
      have hterm (i : V') : star (u.ofLp i) * u.ofLp i = ((‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, Pi.star_apply, hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one,
        Complex.one_re]
    let w : EuclideanSpace ℂ V := WithLp.toLp 2 (Q *ᵥ u.ofLp)
    have hw_tr : (condXOfVecBip τ w).trace.re = 1 := by
      rw [← hcond u, htr1]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, trace_condXOfVecBip_eq_quadForm, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero,
        Complex.zero_re] at hw_tr
      norm_num at hw_tr
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let v : EuclideanSpace ℂ V := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_pos)]
      exact inv_mul_cancel₀ hw_pos.ne'
    have hc : (((‖w‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hw_pos.ne'
    have hdist_eq : inducedDistBip τ' u = inducedDistBip τ v := by
      have h1 : inducedDistBip τ' u = inducedDistBip τ w := by
        funext x; simp only [inducedDistBip_apply, hcond u, w]
      rw [h1]
      exact (inducedDistBip_smul τ w hc).symm
    have hv_tr : 0 < (condXOfVecBip τ v).trace.re := by
      have hsm : ∀ x : X,
          (condXOfVecBip τ v x x).re = (‖w‖⁻¹) ^ 2 * (condXOfVecBip τ w x x).re := by
        intro x
        have h1 : condXOfVecBip τ v x x = (((‖w‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * condXOfVecBip τ w x x := by
          simp only [condXOfVecBip_apply, v, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr : (condXOfVecBip τ v).trace.re = (‖w‖⁻¹) ^ 2 * (condXOfVecBip τ w).trace.re := by
        simp only [Matrix.trace, diag_apply, Complex.re_sum, hsm, ← Finset.mul_sum]
      rw [htr, hw_tr, mul_one]
      positivity
    rw [hdist_eq]
    exact hl2 v hv_norm hv_tr
  have hθ_ge : (2 : ℝ) ^ (-r') ≤ (2 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hδ : Fintype.card V' = 1 ∨
      4 * Real.sqrt ((Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / (2 : ℝ) ^ (-r))) +
        Real.exp (-(Fintype.card V' : ℝ)) ≤ 1 / 5 := by
    by_cases hc1 : Fintype.card V' = 1
    · exact Or.inl hc1
    · right
      have hc2 : 2 ≤ Fintype.card V' := by
        have := Fintype.card_pos (α := V')
        omega
      have hexp2 : Real.exp (-(Fintype.card V' : ℝ)) ≤ 729 / 4096 := by
        have hle : -(Fintype.card V' : ℝ) ≤ -2 := by
          have : (2 : ℝ) ≤ Fintype.card V' := by exact_mod_cast hc2
          linarith
        calc Real.exp (-(Fintype.card V' : ℝ))
            ≤ Real.exp (-2) := Real.exp_le_exp.mpr hle
          _ = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (27 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 2
          _ = 729 / 4096 := by norm_num
      have hrad : (Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / (2 : ℝ) ^ (-r)) ≤
          (1 / 256 : ℝ) ^ 2 := by
        have hcV : (Fintype.card V' : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
          have h1 : Fintype.card V' ≤ 2 ^ q := hcardV'.trans hV
          rw [Real.rpow_natCast]
          exact_mod_cast h1
        calc (Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / (2 : ℝ) ^ (-r))
            ≤ (2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-r') / (2 : ℝ) ^ (-r)) :=
              mul_le_mul_of_nonneg_right hcV (by positivity)
          _ = (2 : ℝ) ^ ((q : ℝ) + r - r') := by
              rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ (-21 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (1 / 256 : ℝ) ^ 2 := by
              rw [show (1 / 256 : ℝ) ^ 2 = (2 : ℝ) ^ (-16 : ℝ) by norm_num]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsqrt : 4 * Real.sqrt ((Fintype.card V' : ℝ) * ((2 : ℝ) ^ (-r') / (2 : ℝ) ^ (-r))) ≤
          4 * (1 / 256) := by
        have h1 := Real.sqrt_le_sqrt hrad
        rw [Real.sqrt_sq (by norm_num)] at h1
        linarith
      linarith
  have hS_tr : ∀ a ∈ S, ∃ u : EuclideanSpace ℂ V', ‖u‖ = 1 ∧
      (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip τ' u)| := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨v, _, hpos, hin⟩ := ha
    obtain ⟨u, hu, heq⟩ := hsurj v hpos
    exact ⟨u, hu, heq ▸ hin⟩
  have hmain := card_bad_rows_of_whitened_hermitian hM hτ'_psd hpt hl2' S
    (by positivity) hθ_ge (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1) hδ hS_tr
  have hk_bound : (2 : ℝ) ^ (-k') ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-2 * r) := by
    have h1 : (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ (-(2 * r + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine h1.trans_eq ?_
    rw [show -(2 * r + 1) = -1 + -2 * r by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [div_le_iff₀ hcardA]
  nlinarith

/-- **Lemma 4.10** (`lemma:g_a`, `main.tex:610-613`):
`Pr_{a ~ A}[∃ |v⟩ ∈ V, |⟨M_a, P^τ_{X|v}⟩| ≥ 2^{-r}] ≤ 2^{-2r}`. -/
theorem lemma_g_a [Fintype X] [Fintype A] [Nonempty A] [Fintype V]
    {M : A → X → ℝ} {k' ℓ' r' r : ℝ} {q : ℕ}
    (hM : IsL2Extractor M k' ℓ' r')
    (hV : Fintype.card V ≤ 2 ^ q)
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hkr : 2 * r ≤ k' - 1)
    {τ : Matrix (X × V) (X × V) ℂ} (hτ : τ.PosSemidef)
    (hl2 : ∀ v : EuclideanSpace ℂ V, ‖v‖ = 1 → 0 < (condXOfVecBip τ v).trace.re →
      vecL2Norm (inducedDistBip τ v) ≤
        (2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2)) :
    ((@Finset.filter A (fun a : A =>
      ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip τ v).trace.re ∧
        (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip τ v)|)
      (fun _ => Classical.propDecidable _) Finset.univ).card : ℝ) /
      (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (-2 * r) :=
  (lemma_g_a_sharp hM hV hr7 hqr hkr hτ hl2).trans (by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * r) := by positivity
    linarith)

/-- **Corollary 4.11** (`cor:g_a`, `main.tex:632-634`):
`𝔼_{a ~ A} ‖τ^{(t,a)}_{XVW} - τ^{(t,∞)}_{XVW}‖_Tr ≤ 2^{-2r}`. -/
theorem cor_g_a [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M : A → X → ℝ} {k' ℓ' r' ℓ r : ℝ} {q : ℕ}
    (hM : IsL2Extractor M k' ℓ' r')
    (hV : Fintype.card V ≤ 2 ^ q)
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hkr : 2 * r ≤ k' - 1)
    (hl_le : ℓ + 1 ≤ ℓ')
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ) :
    let τStar := tauStarOf τ ℓ
    let τCirc := tauCircOf τStar ℓ r
    let τInf := tauInfOf τStar τCirc ℓ r
    (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (tauAOf M τInf r a - τInf).traceNorm ≤
      (2 : ℝ) ^ (-2 * r) := by
  classical
  intro τStar τCirc τInf
  have hτStar : IsCQSystem τStar := truncateCQ_isCQSystem hτ _
  have hτCirc : IsCQSystem τCirc := tauCircOf_isCQSystem hτStar ℓ r
  have hτInf : IsCQSystem τInf := truncateCQ_isCQSystem hτCirc _
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h1mr : (1 - (2 : ℝ) ^ (-r))⁻¹ ≤ 2 := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hdiagW : ∀ a : A, ∀ x x' v v' w w', w ≠ w' →
      (tauAOf M τInf r a - τInf) (x, v, w) (x', v', w') = 0 := by
    intro a x x' v v' w w' hne
    have hτA := truncateCQ_isCQSystem hτInf (propGa M τInf r a)
    rw [Matrix.sub_apply, tauAOf_eq, hτA.classicalXW.apply_eq_zero (Or.inr hne),
      hτInf.classicalXW.apply_eq_zero (Or.inr hne), sub_self]
  have hsum_swap : (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (tauAOf M τInf r a - τInf).traceNorm =
      ∑ w : W, (Fintype.card A : ℝ)⁻¹ *
        ∑ a : A, (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm := by
    simp_rw [traceNorm_eq_sum_condXV (hdiagW _), condXV_sub]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hsum_swap]
  have hw_bound : ∀ w : W,
      (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm ≤
        (2 : ℝ) ^ (-2 * r) * (condXV τInf w).trace.re := by
    intro w
    let Sw := Finset.univ.filter fun a : A =>
      ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ 0 < (condXOfVecBip (condXV τInf w) v).trace.re ∧
        (2 : ℝ) ^ (-r) ≤ |realInner (M a) (inducedDistBip (condXV τInf w) v)|
    have hSw : (Sw.card : ℝ) / (Fintype.card A : ℝ) ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r) := by
      refine lemma_g_a_sharp hM hV hr7 hqr hkr
        (posSemidef_condXV hτInf.partialDensity.posSemidef w) fun v _ hpos => ?_
      have h2n := lemma_2norm hτ (by linarith : 1 ≤ r) v w
        (by rwa [condXOfVec_eq_condXOfVecBip])
      rw [← inducedDist_eq_inducedDistBip]
      have hpow : (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ' := by
        calc (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ ℓ
            ≤ 2 * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_right h1mr (by positivity)
          _ = (2 : ℝ) ^ (ℓ + 1) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
          _ ≤ (2 : ℝ) ^ ℓ' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl_le
      exact h2n.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    have ha_le : ∀ a : A,
        (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm ≤
          if a ∈ Sw then (8 / 5 : ℝ) * (condXV τInf w).trace.re else 0 := by
      intro a
      let wt := chosenTruncationWitness (condXV τInf w) (fun v => propGa M τInf r a v w)
      have hneg : (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm =
          (condXV τInf w - truncateBipOfWitness wt).traceNorm := by
        rw [tauAOf_eq, condXV_truncateCQ]
        have h1 : truncateBipOfWitness wt - condXV τInf w =
            (-1 : ℂ) • (condXV τInf w - truncateBipOfWitness wt) := by ext p q; simp
        rw [h1, traceNorm_smul]; simp
      rw [hneg]
      by_cases ha : a ∈ Sw
      · simp only [ha, ite_true]
        rw [truncateBipOfWitness_eq]
        exact traceNorm_sub_proj_le_eight_fifths
          (posSemidef_condXV hτInf.partialDensity.posSemidef w)
          (isOrthProj_one.kronecker wt.isOrthProj_projV)
      · simp only [ha, ite_false]
        have hnil : wt.vecs = [] := by
          cases hlist : wt.vecs with
          | nil => rfl
          | cons v0 rest =>
            exfalso
            let i0 : Fin wt.vecs.length := ⟨0, by simp [hlist]⟩
            have hv0_norm : ‖wt.vecs[i0]‖ = 1 := (wt.orthonormal i0).1
            have hv0_viol := wt.violated i0
            have hgt : (2 : ℝ) ^ (-r) <
                |realInner (M a) (inducedDistBip (condXV τInf w) wt.vecs[i0])| := by
              have hnv := hv0_viol.2
              rw [propGa_iff, inducedDist_eq_inducedDistBip] at hnv
              exact not_le.mp hnv
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a,
              ⟨wt.vecs[i0], hv0_norm, hv0_viol.1, hgt.le⟩⟩)
        have hproj1 : wt.projV = 1 := by
          rw [TruncationWitness.projV_eq, hnil, orthCompProj_nil]
        have heq : truncateBipOfWitness wt = condXV τInf w := by
          rw [truncateBipOfWitness_eq, hproj1, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
        rw [heq, sub_self, traceNorm_zero]
    have htr_nn : 0 ≤ (condXV τInf w).trace.re :=
      (Complex.nonneg_iff.mp (posSemidef_condXV hτInf.partialDensity.posSemidef w).trace_nonneg).1
    calc (Fintype.card A : ℝ)⁻¹ *
            ∑ a : A, (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm
        ≤ (Fintype.card A : ℝ)⁻¹ *
            ∑ a : A, (if a ∈ Sw then (8 / 5 : ℝ) * (condXV τInf w).trace.re else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_le a)
            (inv_nonneg.mpr hcardA.le)
      _ = ((Sw.card : ℝ) / (Fintype.card A : ℝ)) * ((8 / 5 : ℝ) * (condXV τInf w).trace.re) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]
          ring
      _ ≤ ((5 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r)) * ((8 / 5 : ℝ) * (condXV τInf w).trace.re) :=
          mul_le_mul_of_nonneg_right hSw (by positivity)
      _ = (2 : ℝ) ^ (-2 * r) * (condXV τInf w).trace.re := by ring
  calc ∑ w : W, (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (condXV (tauAOf M τInf r a) w - condXV τInf w).traceNorm
      ≤ ∑ w : W, (2 : ℝ) ^ (-2 * r) * (condXV τInf w).trace.re :=
        Finset.sum_le_sum fun w _ => hw_bound w
    _ = (2 : ℝ) ^ (-2 * r) * τInf.trace.re := by
        rw [← Finset.mul_sum, trace_eq_sum_condXV, Complex.re_sum]
    _ ≤ (2 : ℝ) ^ (-2 * r) * 1 :=
        mul_le_mul_of_nonneg_left hτInf.partialDensity.trace_le_one (by positivity)
    _ = (2 : ℝ) ^ (-2 * r) := mul_one _

/-- **Lemma 4.12 (General Form)** (`lemma:evol`, `main.tex:652-654`):
evolution under sample-dependent channels contracts trace distance on average over `a ~ A`. -/
theorem evolveStepFamily_sub_traceNorm_le [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    {ρa σa : A → Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hρa : ∀ a, IsCQSystem (ρa a)) (hσa : ∀ a, IsCQSystem (σa a)) :
    (evolveStepFamily M Φ ρa - evolveStepFamily M Φ σa).traceNorm ≤
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ρa a - σa a).traceNorm := by
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : evolveStepFamily M Φ ρa - evolveStepFamily M Φ σa =
      ((Fintype.card A : ℂ)⁻¹) • ∑ a : A, cqOfVWBlocks fun x =>
        (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x - condVW (σa a) x) := by
    apply Matrix.ext
    rintro ⟨x, p⟩ ⟨x', q⟩
    rw [Matrix.sub_apply, evolveStepFamily_apply, evolveStepFamily_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cqOfVWBlocks_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true]
      have hlin := map_sub (Φ a (signToBool (M a x))).toQuantumChannel.toLinearMap
        (condVW (ρa a) x) (condVW (σa a) x)
      exact (congrFun (congrFun hlin p) q).symm
    · simp [hx]
  rw [hsub, traceNorm_smul]
  have hnorm_inv : ‖((Fintype.card A : ℂ)⁻¹)‖ = (Fintype.card A : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnorm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcardA.le)
  let _ : DecidableEq A := Classical.decEq A
  have hsum_tri : ∀ (s : Finset A) (f : A → Matrix (X × (V × W)) (X × (V × W)) ℂ),
      (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [traceNorm_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)
  refine (hsum_tri Finset.univ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hdiagX_L : ∀ x x' p q, x ≠ x' →
      (cqOfVWBlocks fun y =>
        (Φ a (signToBool (M a y))).toQuantumChannel (condVW (ρa a) y - condVW (σa a) y))
        (x, p) (x', q) = 0 := by
    intro x x' p q hne; simp [cqOfVWBlocks_apply, hne]
  have hdiagX_R : ∀ x x' p q, x ≠ x' → (ρa a - σa a) (x, p) (x', q) = 0 := by
    intro x x' p q hne
    simp [Matrix.sub_apply, (hρa a).classicalXW.apply_eq_zero (Or.inl hne),
      (hσa a).classicalXW.apply_eq_zero (Or.inl hne)]
  rw [traceNorm_eq_sum_condVW hdiagX_L, traceNorm_eq_sum_condVW hdiagX_R]
  refine Finset.sum_le_sum fun x _ => ?_
  have hcondL : condVW (cqOfVWBlocks fun y =>
      (Φ a (signToBool (M a y))).toQuantumChannel (condVW (ρa a) y - condVW (σa a) y)) x =
      (Φ a (signToBool (M a x))).toQuantumChannel (condVW (ρa a) x - condVW (σa a) x) := by
    ext p q; simp [condVW_apply, cqOfVWBlocks_apply]
  have hcondR : condVW (ρa a - σa a) x = condVW (ρa a) x - condVW (σa a) x := by
    ext p q; simp [condVW_apply]
  rw [hcondL, hcondR]
  exact (Φ a (signToBool (M a x))).toQuantumChannel.traceNorm_le _

/-- **Lemma 4.12** (`lemma:evol`, `main.tex:652-654`) specialized to the truncated vs original
branching program states at stage `t < T`. -/
theorem lemma_evol [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) :
    (truncTau bp M ℓ r (t + 1) ht - bp.state M (t + 1) ht).traceNorm ≤
      (Fintype.card A : ℝ)⁻¹ *
        ∑ a : A, (truncTauA bp M ℓ r t (Nat.le_of_succ_le ht) a -
          bp.state M t (Nat.le_of_succ_le ht)).traceNorm := by
  have heq_bp : bp.state M (t + 1) ht =
      evolveStepFamily M (bp.step ⟨t, ht⟩) (fun _ => bp.state M t (Nat.le_of_succ_le ht)) := by
    ext p q'
    rw [HybridBranchingProgram.state_succ, evolveStep_apply, evolveStepFamily_apply]
  rw [truncTau_succ, heq_bp]
  exact evolveStepFamily_sub_traceNorm_le M (bp.step ⟨t, ht⟩)
    (fun a => truncTauA_isCQSystem bp M ℓ r t (Nat.le_of_succ_le ht) a)
    (fun _ => bp.state_isCQSystem M t (Nat.le_of_succ_le ht))

end TruncationBounds

end Papers.arxiv_2303_00209
