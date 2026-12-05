module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v1, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14818.ThomBoardman

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Morin Symbol Equivalence, Root Isolation, Fullness, and Errata Counterexamples

Formalization of the minor-vanishing and Morin-equivalence results of Sections
`\label{sec:morin}`, and `\label{sec:Gfull}` of Mike R. Jeffrey,
*Elementary catastrophes underlying bifurcations of vector fields and PDEs* (`arXiv:2310.14818v1`),
connecting underlying catastrophes to corank-one Morin Boardman symbols $\tau = (1, \dots, 1)$ on
$\mathbb{R}^n$, root isolation and fullness of $\mathcal{G}_{r, K}$, and smooth catastrophe
counterexamples for the errata in `\label{thm:Br}` and `\label{thm:TBB}` under standard Lean axioms.

## Main declarations

* `minor_jacobianMap_bDetSeq_eq_zero`, `minor_jacobianMap_bDetSeq_le_eq_zero`: vanishing of all
  $n \times n$ minors formed from $\nabla F_i$ and $\nabla \mathcal{B}_{m+1, K}$.
* `isBoardmanPrefixAt_replicate_one_iff`, `hasBoardmanSymbolAt_replicate_one_iff`: equivalence
  between vanishing of $\mathcal{B}_1, \dots, \mathcal{B}_r$ (with $\mathcal{B}_{r+1} \neq 0$ for
  termination) and the Boardman-Morin symbol $\tau = (1, \dots, 1)$.
* `isUnderlyingCatastropheAt_seq_iff_of_full`, `exists_nhds_unique_root_augSystem`,
  `gDetSeq_eq_zero_of_bDet_succ_eq_zero`, `hasBoardmanSymbolAt_of_isFullUnderlyingCatastropheAt`:
  permutation equivalence, local root isolation, $\mathcal{G}$-vanishing, and fullness.
* `exists_cusp_fderiv_bDetSeq_ne_zero`, `exists_underlyingCatastrophe_not_hasBoardmanSymbolAt`:
  smooth planar catastrophe counterexamples for `\label{thm:Br}` and `\label{thm:TBB}`.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v1`): Sections
  `\label{sec:morin}`, and `\label{sec:Gfull}`.

## Formalization Notes (`BG-TB-unifiedR.tex`, `arXiv:2310.14818v1`)

* `\label{thm:Br}` (L662-664, L723): writes $\nabla\mathcal{B}_{2,k}(0;0)=0$ where scalar
  vanishing $\mathcal{B}_{2,k}(0;0)=0$ is intended (`exists_cusp_fderiv_bDetSeq_ne_zero`).
* `\label{thm:TBB}` (L686-688, L817): equivalence with terminating $\tau=(1,\dots,1)$ of length $r$
  requires full subrank (for $r\ge 1$) and $\mathcal{B}_{r+1}(x_0)\neq 0$
  (`exists_underlyingCatastrophe_not_hasBoardmanSymbolAt`).
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Minor vanishing, Schwarz symmetry, and Morin symbol equivalence -/

section MorinEquivalence

private noncomputable def jacRowsDet {n : ℕ} (h : Fin n → (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (jacobianMap (fun z p ↦ h p z) y).det

private theorem contDiffAt_jacRowsDet {n : ℕ} {h : Fin n → (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    {k : WithTop ℕ∞} (hh : ∀ p, ContDiffAt ℝ (k + 1) (h p) x₀) :
    ContDiffAt ℝ k (jacRowsDet h) x₀ :=
  contDiffAt_matrix_det fun p q ↦ contDiffAt_jacobianMap_entry le_rfl (contDiffAt_pi.mpr hh) p q

private theorem fderiv_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {y v : E}
    (hM : ∀ i j, DifferentiableAt ℝ (fun z ↦ M z i j) y) : fderiv ℝ (fun z ↦ (M z).det) y v =
      ∑ p : ι, ((M y).updateRow p (fun q ↦ fderiv ℝ (fun z ↦ M z p q) y v)).det := by
  have hsum : HasFDerivAt (fun z ↦ (M z).det)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) • ∑ j : ι,
        (∏ k ∈ Finset.univ.erase j, M y (σ k) k) • fderiv ℝ (fun z ↦ M z (σ j) j) y) y := by
    simpa [Matrix.det_apply'] using HasFDerivAt.fun_sum fun σ _ ↦
      (HasFDerivAt.finsetProd fun j _ ↦ (hM (σ j) j).hasFDerivAt).const_mul _
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => simp only [Matrix.det_apply']; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm p))).symm,
    Equiv.apply_symm_apply, Matrix.updateRow_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun k hk ↦ congrFun (Matrix.updateRow_ne fun h ↦
    (Finset.mem_erase.mp hk).1 (σ.eq_symm_apply.mpr h)).symm k

private theorem dirDerivZero_jacRowsDet_eq_sub {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {h : Fin n → (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F x₀) (hh : ∀ p, ContDiffAt ℝ 2 (h p) x₀) :
    dirDerivZero F (jacRowsDet h) =ᶠ[𝓝 x₀]
      (fun y ↦ ∑ p : Fin n, jacRowsDet (Function.update h p (dirDerivZero F (h p))) y) -
        (fun y ↦ (jacobianMap (adjugateCol F 0) y).trace * jacRowsDet h y) := by
  have hc₀_nhds := contDiffAt_eventually_differentiableAt le_rfl
    (contDiffAt_adjugateCol (k := 1) le_rfl hF 0)
  have hh_nhds : ∀ᶠ y in 𝓝 x₀, ∀ p, ContDiffAt ℝ (2 : WithTop ℕ∞) (h p) y :=
    Filter.eventually_all.mpr fun p ↦ (hh p).eventually (by simp)
  filter_upwards [hc₀_nhds, hh_nhds] with y hc₀ hy
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun z ↦ jacobianMap (fun w p ↦ h p w) z
  let A := jacobianMap (adjugateCol F 0) y
  have hfd (p : Fin n) : DifferentiableAt ℝ (fderiv ℝ (h p)) y :=
    ((hy p).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hM (p q : Fin n) : DifferentiableAt ℝ (fun z ↦ M z p q) y := by
    simp only [M, jacobianMap_apply]; exact (hfd p).clm_apply (differentiableAt_const _)
  have htr : ∑ p : Fin n, ((M y).updateRow p ((M y * A) p)).det = A.trace * (M y).det := by
    simp_rw [Matrix.det_updateRow_eq_dotProduct_adjugate_col, dotProduct, Matrix.mul_apply,
      Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ q : Fin n, ∑ p : Fin n, ∑ j : Fin n, (M y).adjugate q p * (M y p j * A j q)
        = ∑ q : Fin n, ∑ j : Fin n, A j q * ∑ p : Fin n, (M y).adjugate q p * M y p j :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ q : Fin n, ∑ j : Fin n, A j q * (if q = j then (M y).det else 0) :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            have h := congr($((M y).adjugate_mul) q j)
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
            rw [h]; simp
      _ = A.trace * (M y).det := by simp [Matrix.trace, Finset.sum_mul]
  rw [dirDerivZero_def, dirDeriv_def, vecDerivOp_eq_fderiv]
  change fderiv ℝ (fun z ↦ (M z).det) y (adjugateCol F 0 y) = _
  dsimp only [Pi.sub_apply, jacRowsDet]; rw [fderiv_matrix_det hM, ← htr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrow : (fun q ↦ fderiv ℝ (fun z ↦ M z p q) y (adjugateCol F 0 y)) =
      (fun q ↦ fderiv ℝ (dirDerivZero F (h p)) y (Pi.single q 1)) - (M y * A) p := by
    ext q
    have hsnd : fderiv ℝ (fun z ↦ M z p q) y (adjugateCol F 0 y) =
        fderiv ℝ (fderiv ℝ (h p)) y (adjugateCol F 0 y) (Pi.single q 1) := by
      simpa [M, jacobianMap_apply] using congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦
        L (adjugateCol F 0 y)) (fderiv_clm_apply (hfd p) (differentiableAt_const (Pi.single q 1)))
    have hfD := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single q 1))
      (fderiv_clm_apply (hfd p) hc₀)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hfD
    have hmul : fderiv ℝ (h p) y (fderiv ℝ (adjugateCol F 0) y (Pi.single q 1)) =
        (M y * A) p q := by
      have hv : fderiv ℝ (adjugateCol F 0) y (Pi.single q 1) = ∑ j : Fin n,
          fderiv ℝ (fun z ↦ adjugateCol F 0 z j) y (Pi.single q 1) • Pi.single j 1 := by
        ext j; have hev := congrFun (congrArg DFunLike.coe
          ((hasFDerivAt_pi'.mp hc₀.hasFDerivAt j).fderiv)) (Pi.single q 1)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hev
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← hev]
      rw [hv, map_sum]
      simp only [M, A, Matrix.mul_apply, jacobianMap_apply, map_smul, smul_eq_mul, mul_comm]
    rw [hsnd, ((hy p).isSymmSndFDerivAt (by simp)).eq, show dirDerivZero F (h p) =
      fun z ↦ fderiv ℝ (h p) z (adjugateCol F 0 z) from funext fun z ↦ by
        rw [dirDerivZero_def, dirDeriv_def, vecDerivOp_eq_fderiv]]
    simp only [Pi.sub_apply]; linarith [hfD, hmul]
  have hupd : (M y).updateRow p (fun q ↦ fderiv ℝ (dirDerivZero F (h p)) y (Pi.single q 1)) =
      jacobianMap (fun z q ↦ Function.update h p (dirDerivZero F (h p)) q z) y := by
    rw [show (fun z q ↦ Function.update h p (dirDerivZero F (h p)) q z) =
        fun z ↦ Function.update (fun q ↦ h q z) p (dirDerivZero F (h p) z) from
      funext fun z ↦ funext fun q ↦ by by_cases hqp : q = p <;> simp [hqp], jacobianMap_updateRow]
  rw [hrow, sub_eq_add_neg, Matrix.det_updateRow_add, ← neg_one_smul ℝ _,
    Matrix.det_updateRow_smul, neg_one_mul, ← sub_eq_add_neg, hupd]

private theorem dirDerivZero_coord {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (y : Fin n → ℝ) :
    dirDerivZero F (fun z ↦ F z i) y = if i = 0 then bDet F 1 y else 0 := by
  have hdot := Matrix.dotProduct_row_adjugate_col (jacobianMap F y) i 0
  rw [dotProduct_comm] at hdot
  simpa [dirDerivZero_apply, adjugateCol_def, dotProduct, jacobianMap_apply, bDet_one] using hdot

private theorem det_jacRowsDet_eq_zero_of_range_or_vanishes {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hsub : HasFullSubrankAt F x₀) (hb1 : bDet F 1 x₀ = 0) (h : Fin n → (Fin n → ℝ) → ℝ)
    (hh : ∀ p : Fin n, (∃ i : Fin n, h p = fun y ↦ F y i) ∨ dirDerivZero F (h p) x₀ = 0) :
    jacRowsDet h x₀ = 0 := by
  let M := jacobianMap (fun z p ↦ h p z) x₀; let v := adjugateCol F 0 x₀
  have hv : v ≠ 0 := by
    rw [show v = fun i ↦ (jacobianMap F x₀).adjugate i 0 from adjugateCol_def F 0 x₀]
    exact (subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero F x₀).mp
      ((hasFullSubrankAt_iff F x₀).mp hsub) 0
  have hMv : M *ᵥ v = 0 := by
    ext p; rw [show (M *ᵥ v) p = dirDerivZero F (h p) x₀ by
      simp only [M, v, Matrix.mulVec, dotProduct_comm, dirDerivZero_apply, jacobianMap_apply]]
    rcases hh p with ⟨i, hi⟩ | hp
    · rw [hi, dirDerivZero_coord]; split_ifs <;> simp [hb1]
    · exact hp
  by_contra hdet; have hmul := congrArg (M.adjugate *ᵥ ·) hMv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hv (funext fun j ↦ (smul_eq_zero.mp (congrFun hmul j)).resolve_left hdet)

private theorem iterate_dirDerivZero_jacRowsDet_eq_zero {n s₀ : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((s₀ + 1 : ℕ) : WithTop ℕ∞) F x₀)
    (hsub : HasFullSubrankAt F x₀) (hB1 : VanishesOrder F s₀ (bDet F 1) x₀) :
    ∀ a : ℕ, ∀ {s : ℕ} {h : Fin n → (Fin n → ℝ) → ℝ},
      2 ≤ s → s ≤ s₀ → a + 1 < s → (∀ p, ContDiffAt ℝ (s : WithTop ℕ∞) (h p) x₀) →
      (∀ p, (∃ i : Fin n, h p = fun y ↦ F y i) ∨ VanishesOrder F s (h p) x₀) →
      (dirDerivZero F)^[a] (jacRowsDet h) x₀ = 0
  | 0, _, h, _, _, _, _, hh =>
    det_jacRowsDet_eq_zero_of_range_or_vanishes hsub
      (Iff.mp (vanishesOrder_iff _ _ _ _) hB1 0 (by omega)) h
      fun p ↦ (hh p).imp id fun hp ↦ Iff.mp (vanishesOrder_iff _ _ _ _) hp 1 (by omega)
  | a + 1, s, h, hs2, hss, has, hh_cd, hh => by
    have hc₀ := contDiffAt_adjugateCol (k := (a : WithTop ℕ∞)) (by norm_cast; omega) hF 0
    have hc₀1 := contDiffAt_adjugateCol (k := ((a + 1 : ℕ) : WithTop ℕ∞))
      (by norm_cast; omega) hF 0
    have hs1 : ((s - 1 : ℕ) : WithTop ℕ∞) + 1 = (s : WithTop ℕ∞) := by norm_cast; omega
    have ha1 : (a : WithTop ℕ∞) + 1 = ((a + 1 : ℕ) : WithTop ℕ∞) := by push_cast; rfl
    let h' (p : Fin n) := Function.update h p (dirDerivZero F (h p))
    have hh'_cd (p q : Fin n) : ContDiffAt ℝ ((s - 1 : ℕ) : WithTop ℕ∞) (h' p q) x₀ := by
      by_cases hqp : q = p
      · subst hqp
        rw [show h' q q = vecDerivOp (adjugateCol F 0) (h q) from
          (Function.update_self q _ h).trans (congrFun (dirDerivZero_eq_vecDerivOp F) (h q))]
        exact contDiffAt_vecDerivOp
          (contDiffAt_adjugateCol (by norm_cast; omega) hF 0) (hs1 ▸ hh_cd q)
      · rw [show h' p q = h q from Function.update_of_ne hqp _ h]
        exact (hh_cd q).of_le (by norm_cast; omega)
    have hsum_cd : ∀ p ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (a : WithTop ℕ∞) (jacRowsDet (h' p)) x₀ := fun p _ ↦
      contDiffAt_jacRowsDet fun q ↦ ha1 ▸ (hh'_cd p q).of_le (by norm_cast; omega)
    have htr_cd : ContDiffAt ℝ (a : WithTop ℕ∞)
        (fun y ↦ (jacobianMap (adjugateCol F 0) y).trace) x₀ :=
      ContDiffAt.sum fun i _ ↦ contDiffAt_jacobianMap_entry le_rfl hc₀1 i i
    have hdet_cd : ContDiffAt ℝ (a : WithTop ℕ∞) (jacRowsDet h) x₀ :=
      contDiffAt_jacRowsDet fun p ↦ ha1 ▸ (hh_cd p).of_le (by norm_cast; omega)
    have hterm1 : (dirDerivZero F)^[a] (fun y ↦ ∑ p : Fin n, jacRowsDet (h' p) y) x₀ = 0 := by
      rw [dirDerivZero_eq_vecDerivOp F, iterate_vecDerivOp_finset_sum Finset.univ hc₀ hsum_cd]
      refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [← dirDerivZero_eq_vecDerivOp F]
      refine iterate_dirDerivZero_jacRowsDet_eq_zero hF hsub hB1 a (s := s - 1) (h := h' p)
          (by omega) (by omega) (by omega) (hh'_cd p) fun q ↦ ?_
      by_cases hqp : q = p
      · subst hqp; refine Or.inr (Iff.mpr (vanishesOrder_iff _ _ _ _) fun b hb ↦ ?_)
        rw [show h' q q = dirDerivZero F (h q) from Function.update_self q _ h]
        rcases hh q with ⟨i, hi⟩ | hq
        · rw [show dirDerivZero F (h q) = if i = 0 then bDet F 1 else 0 from
            funext fun y ↦ by rw [hi, dirDerivZero_coord]; split_ifs <;> rfl]
          split_ifs
          · exact Iff.mp (vanishesOrder_iff _ _ _ _) hB1 b (by omega)
          · rw [dirDerivZero_eq_vecDerivOp F, iterate_vecDerivOp_zero]; rfl
        · rw [← Function.iterate_succ_apply]
          exact Iff.mp (vanishesOrder_iff _ _ _ _) hq (b + 1) (by omega)
      · rw [show h' p q = h q from Function.update_of_ne hqp _ h]
        exact (hh q).imp id fun hq ↦ Iff.mpr (vanishesOrder_iff _ _ _ _)
          fun b hb ↦ Iff.mp (vanishesOrder_iff _ _ _ _) hq b (by omega)
    have hterm2 : (dirDerivZero F)^[a]
        (fun y ↦ (jacobianMap (adjugateCol F 0) y).trace * jacRowsDet h y) x₀ = 0 := by
      rw [dirDerivZero_eq_vecDerivOp F]
      exact iterate_vecDerivOp_mul_eq_zero_of_vanishes hc₀ htr_cd hdet_cd fun b hb ↦ by
        rw [← dirDerivZero_eq_vecDerivOp F]
        exact iterate_dirDerivZero_jacRowsDet_eq_zero hF hsub hB1 b hs2 hss (by omega) hh_cd hh
    rw [Function.iterate_succ_apply]; nth_rw 1 [dirDerivZero_eq_vecDerivOp F]
    rw [(iterate_vecDerivOp_congr (adjugateCol F 0) a
        (dirDerivZero_jacRowsDet_eq_sub (hF.of_le (by norm_cast; omega))
          fun p ↦ (hh_cd p).of_le (by exact_mod_cast hs2))).eq_of_nhds,
      iterate_vecDerivOp_sub hc₀ (ContDiffAt.sum hsum_cd) (htr_cd.mul hdet_cd),
      ← dirDerivZero_eq_vecDerivOp F, hterm1, hterm2, sub_self]

private theorem tbHeight_rep_succ (n m : ℕ) : tbHeight n (fun _ : Fin (m + 1) ↦ 1) =
    tbHeight n (fun _ : Fin m ↦ 1) + tbStepCount n (tbHeight n (fun _ : Fin m ↦ 1)) 1 := rfl

private theorem tbSystem_rep_inl {n m : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (a : Fin (tbHeight n (fun _ : Fin m ↦ 1))) :
    tbSystem F (fun _ : Fin (m + 1) ↦ 1) y
      (Fin.cast (tbHeight_rep_succ n m).symm (finSumFinEquiv (Sum.inl a))) =
      tbSystem F (fun _ : Fin m ↦ 1) y a :=
  tbSystem_apply_inl F (fun _ : Fin (m + 1) ↦ 1) y a

private theorem tbSystem_rep_exists_inr {n m : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (s : Finset (Fin (tbHeight n (fun _ : Fin m ↦ 1)))) (hs : s.card = n + 1 - 1)
    (t : Finset (Fin n)) (ht : t.card = n + 1 - 1) :
    ∃ b : Fin (tbStepCount n (tbHeight n (fun _ : Fin m ↦ 1)) 1), ∀ y : Fin n → ℝ,
      tbSystem F (fun _ : Fin (m + 1) ↦ 1) y
        (Fin.cast (tbHeight_rep_succ n m).symm (finSumFinEquiv (Sum.inr b))) =
        ((jacobianMap (tbSystem F (fun _ : Fin m ↦ 1)) y).submatrix
          (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det :=
  exists_tbSystem_apply_inr_eq_minor F (fun _ : Fin (m + 1) ↦ 1) ⟨le_rfl, NeZero.pos n⟩ s hs t ht

private theorem tbSystem_rep_inr_minor {n m : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (b : Fin (tbStepCount n (tbHeight n (fun _ : Fin m ↦ 1)) 1)) :
    ∃ (s : Finset (Fin (tbHeight n (fun _ : Fin m ↦ 1)))) (hs : s.card = n + 1 - 1)
      (t : Finset (Fin n)) (ht : t.card = n + 1 - 1), ∀ y : Fin n → ℝ,
      tbSystem F (fun _ : Fin (m + 1) ↦ 1) y
        (Fin.cast (tbHeight_rep_succ n m).symm (finSumFinEquiv (Sum.inr b))) =
        ((jacobianMap (tbSystem F (fun _ : Fin m ↦ 1)) y).submatrix
          (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det :=
  tbSystem_apply_inr_eq_minor F (fun _ : Fin (m + 1) ↦ 1) ⟨le_rfl, NeZero.pos n⟩ b

private theorem tbSystem_replicate_one_mem_range_or_vanishes {n s₀ : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((s₀ + 1 : ℕ) : WithTop ℕ∞) F x₀)
    (hsub : HasFullSubrankAt F x₀) (hB1 : VanishesOrder F s₀ (bDet F 1) x₀) :
    ∀ {j : ℕ}, j ≤ s₀ → ∀ p : Fin (tbHeight n (fun _ : Fin j ↦ 1)),
      (∃ i : Fin n, (fun y ↦ tbSystem F (fun _ : Fin j ↦ 1) y p) = fun y ↦ F y i) ∨
        VanishesOrder F (s₀ + 1 - j) (fun y ↦ tbSystem F (fun _ : Fin j ↦ 1) y p) x₀
  | 0, _, p => Or.inl ⟨p, funext fun y ↦ by rw [tbSystem_zero]⟩
  | 1, _, p => by
    obtain ⟨a | b, rfl⟩ :=
      (finSumFinEquiv.trans (finCongr (tbHeight_rep_succ n 0).symm)).surjective p
    · simp only [Equiv.trans_apply, finCongr_apply]
      exact Or.inl ⟨a, funext fun y ↦ (tbSystem_rep_inl F y a).trans (by rw [tbSystem_zero])⟩
    · simp only [Equiv.trans_apply, finCongr_apply]
      have hb1_eq : (fun y ↦ tbSystem F (fun _ : Fin 1 ↦ 1) y
          (Fin.cast (tbHeight_rep_succ n 0).symm (finSumFinEquiv (Sum.inr b)))) = bDet F 1 :=
        funext fun y ↦ tbSystem_replicate_one_inr F y b
      exact Or.inr (hb1_eq ▸ by simpa using hB1)
  | j + 2, hj, p => by
    have ih := tbSystem_replicate_one_mem_range_or_vanishes hF hsub hB1 (Nat.le_of_succ_le hj)
    obtain ⟨a | b, rfl⟩ :=
      (finSumFinEquiv.trans (finCongr (tbHeight_rep_succ n (j + 1)).symm)).surjective p
    · simp only [Equiv.trans_apply, finCongr_apply]
      rw [show (fun y ↦ tbSystem F (fun _ : Fin (j + 2) ↦ 1) y _) =
          fun y ↦ tbSystem F (fun _ : Fin (j + 1) ↦ 1) y a from
        funext fun y ↦ tbSystem_rep_inl F y a]
      exact (ih a).imp id fun ha ↦ Iff.mpr (vanishesOrder_iff _ _ _ _)
        fun b hb ↦ Iff.mp (vanishesOrder_iff _ _ _ _) ha b (by omega)
    · simp only [Equiv.trans_apply, finCongr_apply]; refine Or.inr ?_
      obtain ⟨s, hs, t, ht, hmin⟩ := tbSystem_rep_inr_minor F b
      let e := finCongr (by omega : n + 1 - 1 = n)
      let h : Fin n → (Fin n → ℝ) → ℝ := fun u y ↦
        tbSystem F (fun _ : Fin (j + 1) ↦ 1) y (s.orderEmbOfFin hs (e.symm u))
      have ht_emb := orderEmb_fin_eq_finCongr (by omega : n + 1 - 1 = n) t ht
      have heq : (fun y ↦ tbSystem F (fun _ : Fin (j + 2) ↦ 1) y
            (Fin.cast (tbHeight_rep_succ n (j + 1)).symm (finSumFinEquiv (Sum.inr b)))) =
          fun y ↦ jacRowsDet h y := funext fun y ↦ by
        let J := jacobianMap (tbSystem F (fun _ : Fin (j + 1) ↦ 1)) y
        rw [hmin y, jacRowsDet, show J.submatrix (s.orderEmbOfFin hs) (t.orderEmbOfFin ht) =
            (jacobianMap (fun z u ↦ h u z) y).submatrix e e from by
          ext u v; simp only [J, Matrix.submatrix_apply, jacobianMap_apply, h, ht_emb,
            Equiv.symm_apply_apply]; rfl, Matrix.det_submatrix_equiv_self]
      rw [heq, vanishesOrder_iff]; intro a ha
      have hcd : ∀ u, ContDiffAt ℝ ((s₀ + 1 - (j + 1) : ℕ) : WithTop ℕ∞) (h u) x₀ := fun u ↦
        (contDiffAt_pi.mp (contDiffAt_tbSystem (k := ((s₀ + 1 - (j + 1) : ℕ) : WithTop ℕ∞))
          (fun _ : Fin (j + 1) ↦ 1) (hF.of_le (by norm_cast; omega)))) _
      exact iterate_dirDerivZero_jacRowsDet_eq_zero hF hsub hB1 a (s := s₀ + 1 - (j + 1))
        (by omega) (by omega) (by omega) hcd fun u ↦ ih (s.orderEmbOfFin hs (e.symm u))

private def topIdx (n : ℕ) : ∀ m : ℕ, Fin n → Fin (tbHeight n (fun _ : Fin m ↦ 1))
  | 0, a => a
  | m + 1, a => Fin.cast (tbHeight_rep_succ n m).symm (finSumFinEquiv (Sum.inl (topIdx n m a)))

private theorem topIdx_val (n : ℕ) : ∀ (m : ℕ) (a : Fin n), (topIdx n m a).val = a.val
  | 0, _ => rfl
  | m + 1, a => by rw [topIdx, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd, topIdx_val]

private theorem tbSystem_replicate_one_topIdx {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ (m : ℕ) (a : Fin n) (y : Fin n → ℝ),
      tbSystem F (fun _ : Fin m ↦ 1) y (topIdx n m a) = F y a
  | 0, _, _ => by rw [topIdx, tbSystem_zero]
  | m + 1, a, y => by rw [topIdx, tbSystem_rep_inl]; exact tbSystem_replicate_one_topIdx F m a y

private theorem exists_tbSystem_replicate_one_eq_pm_bDet {n : ℕ} [NeZero n]
    (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ k : ℕ, ∃ (b : Fin (tbStepCount n (tbHeight n (fun _ : Fin k ↦ 1)) 1)) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ ∀ y : Fin n → ℝ, tbSystem F (fun _ : Fin (k + 1) ↦ 1) y
        (Fin.cast (tbHeight_rep_succ n k).symm (finSumFinEquiv (Sum.inr b))) = ε * bDet F (k + 1) y
  | 0 => by
    have hn : 1 ≤ n := NeZero.pos n
    have hpos : 0 < tbStepCount n (tbHeight n (fun _ : Fin 0 ↦ 1)) 1 := by
      simp [tbStepCount_apply, hn]
    exact ⟨⟨0, hpos⟩, 1, Or.inl rfl, fun y ↦ by
      rw [one_mul]; exact tbSystem_replicate_one_inr F y ⟨0, hpos⟩⟩
  | k + 1 => by
    have hn : 1 ≤ n := NeZero.pos n
    obtain ⟨b_k, ε_k, hε_k, hk⟩ := exists_tbSystem_replicate_one_eq_pm_bDet F k
    let p_k : Fin (tbHeight n (fun _ : Fin (k + 1) ↦ 1)) :=
      Fin.cast (tbHeight_rep_succ n k).symm (finSumFinEquiv (Sum.inr b_k))
    have hp_val : n ≤ p_k.val := le_trans (le_tbHeight n (fun _ : Fin k ↦ 1))
      (by dsimp only [p_k]; rw [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega)
    let rest := (Finset.univ.erase (0 : Fin n)).image (topIdx n (k + 1))
    have hp_not : p_k ∉ rest := by
      simp only [rest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro ⟨a, _, ha⟩; have := congrArg Fin.val ha; rw [topIdx_val] at this; omega
    have hcard_rest : rest.card = n - 1 := by
      rw [Finset.card_image_of_injective _ fun a₁ a₂ ha ↦ Fin.ext (by
        have := congrArg Fin.val ha; simpa [topIdx_val] using this),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    let s : Finset (Fin (tbHeight n (fun _ : Fin (k + 1) ↦ 1))) := insert p_k rest
    have hs : s.card = n + 1 - 1 := by rw [Finset.card_insert_of_notMem hp_not, hcard_rest]; omega
    have ht : (Finset.univ : Finset (Fin n)).card = n + 1 - 1 := by simp
    obtain ⟨b, hb⟩ := tbSystem_rep_exists_inr F s hs Finset.univ ht
    let σ : Equiv.Perm (Fin n) := finRotate n
    let f : Fin n → Fin (tbHeight n (fun _ : Fin (k + 1) ↦ 1)) :=
      fun a ↦ if σ a = 0 then p_k else topIdx n (k + 1) (σ a)
    have hf_mem (a : Fin n) : f a ∈ s := by
      dsimp only [f]; split_ifs with h0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨σ a, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩, rfl⟩)
    have hσ_val (a : Fin n) : (σ a).val = (a.val + 1) % n := by
      simp [σ, finRotate_apply, Fin.val_add, Nat.add_mod]
    have hf_mono : StrictMono f := fun a₁ a₂ ha ↦ by
      dsimp only [f]
      have ha1 : a₁.val + 1 < n := by have := a₂.isLt; have : a₁.val < a₂.val := ha; omega
      have hσ1 : σ a₁ ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; rw [hσ_val, Nat.mod_eq_of_lt ha1, Fin.val_zero] at this; omega
      by_cases h2 : a₂.val + 1 < n
      · have hσ2 : σ a₂ ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [hσ_val, Nat.mod_eq_of_lt h2, Fin.val_zero] at this; omega
        simp only [hσ1, hσ2, ↓reduceIte, Fin.lt_def, topIdx_val]
        rw [hσ_val, hσ_val, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt h2]; exact Nat.succ_lt_succ ha
      · have hσ2 : σ a₂ = 0 := Fin.ext (by
          have := a₂.isLt; rw [hσ_val, show a₂.val + 1 = n by omega, Nat.mod_self, Fin.val_zero])
        simp only [hσ1, hσ2, ↓reduceIte, Fin.lt_def, topIdx_val]
        exact lt_of_lt_of_le (σ a₁).isLt hp_val
    have hs_eq : (s.orderEmbOfFin hs : Fin (n + 1 - 1) → _) = fun u ↦ f (finCongr (by omega) u) :=
      (Finset.orderEmbOfFin_unique hs (fun _ ↦ hf_mem _) (hf_mono.comp fun _ _ h ↦ h)).symm
    have hε : ((Equiv.Perm.sign σ : ℝ) * ε_k) = 1 ∨ ((Equiv.Perm.sign σ : ℝ) * ε_k) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rcases hε_k with rfl | rfl <;>
        simp [h]
    refine ⟨b, (Equiv.Perm.sign σ : ℝ) * ε_k, hε, fun y ↦ ?_⟩; rw [hb y]
    have ht_eq := orderEmb_fin_eq_finCongr (by omega : n + 1 - 1 = n) Finset.univ ht
    let G_upd : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun z ↦ Function.update (F z) 0 (ε_k * bDet F (k + 1) z)
    have hsub_eq : (jacobianMap (tbSystem F (fun _ : Fin (k + 1) ↦ 1)) y).submatrix
          (s.orderEmbOfFin hs) (Finset.univ.orderEmbOfFin ht) =
        ((jacobianMap G_upd y).submatrix σ id).submatrix
          (finCongr (by omega : n + 1 - 1 = n)) (finCongr (by omega : n + 1 - 1 = n)) := by
      ext u v; simp only [Matrix.submatrix_apply, hs_eq, ht_eq, jacobianMap_apply]
      rw [show (fun z ↦ tbSystem F (fun _ : Fin (k + 1) ↦ 1) z (f (finCongr (by omega) u))) =
          fun z ↦ G_upd z (σ (finCongr (by omega) u)) from funext fun z ↦ by
        dsimp only [f, G_upd]; split_ifs with h0
        · rw [h0, Function.update_self]; exact hk z
        · rw [Function.update_of_ne h0]; exact tbSystem_replicate_one_topIdx F (k + 1) _ z]; rfl
    have hdet_upd : (jacobianMap G_upd y).det = ε_k * bDet F (k + 2) y := by
      let _inst : Invertible ε_k := invertibleOfNonzero (by rcases hε_k with rfl | rfl <;> norm_num)
      have hderiv : (fun c ↦ fderiv ℝ (fun z ↦ ε_k * bDet F (k + 1) z) y (Pi.single c 1)) =
          ε_k • fun c ↦ fderiv ℝ (bDet F (k + 1)) y (Pi.single c 1) := funext fun c ↦ by
        simpa [Pi.smul_def, smul_eq_mul] using congrFun (congrArg DFunLike.coe
          (fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := bDet F (k + 1)) (x := y) ε_k))
          (Pi.single c 1)
      rw [show G_upd = fun z ↦ Function.update (F z) 0 (ε_k * bDet F (k + 1) z) from rfl,
        jacobianMap_updateRow, hderiv, Matrix.det_updateRow_smul, bDet_succ_eq_updateRow]
    rw [hsub_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute, hdet_upd, mul_assoc]

private theorem rank_and_minors_of_row_update {n N : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hsub : HasFullSubrankAt F x₀)
    (hdet : (jacobianMap F x₀).det = 0) (M : Matrix (Fin N) (Fin n) ℝ)
    (hrow : ∀ p : Fin N, ∃ k : Fin n, ((jacobianMap F x₀).updateRow k (M p)).det = 0) :
    M.rank ≤ n - 1 ∧ ∀ (ρ : Fin n → Fin N) (γ : Fin n → Fin n), (M.submatrix ρ γ).det = 0 := by
  have hmin := minRowRank_of_full hsub; let e := finCongr (Fintype.card_fin n)
  exact ⟨by simpa using Matrix.rank_le_of_forall_det_updateRow_eq_zero hmin hdet M hrow,
    fun ρ γ ↦ (Matrix.det_submatrix_equiv_self e (M.submatrix ρ γ)).symm.trans
      (Matrix.det_submatrix_eq_zero_of_forall_det_updateRow_eq_zero hmin hdet M hrow
        (ρ ∘ e) (γ ∘ e))⟩

/-- `\label{thm:minors}`: under `\mathrm{subrank}\,F(x₀) = n - 1`, `\mathcal{B}_1(x₀) = 0`, and
`\mathcal{B}_{r, K}(x₀) = 0` for all `K` (`1 < r`), any matrix formed from rows
`\nabla \mathcal{B}_{r-1, K'}(x₀)` has rank at most `n - 1` and all its `n × n` minors vanish. -/
theorem minor_jacobianMap_bDetSeq_eq_zero {n r N : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hsub : HasFullSubrankAt F x₀) (hb1 : bDet F 1 x₀ = 0) (hr : 1 < r)
    (hBr : ∀ K : Fin (r - 1) → Fin n, bDetSeq F K x₀ = 0) (K : Fin N → Fin (r - 2) → Fin n) :
    let M := Matrix.of fun p j ↦ fderiv ℝ (bDetSeq F (K p)) x₀ (Pi.single j 1)
    M.rank ≤ n - 1 ∧ ∀ (ρ : Fin n → Fin N) (γ : Fin n → Fin n), (M.submatrix ρ γ).det = 0 := by
  intro M; refine rank_and_minors_of_row_update hsub (by rwa [← bDet_one]) M fun p ↦ ⟨0, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [show ((jacobianMap F x₀).updateRow 0 (M p)).det = bDetSeq F (Fin.snoc (K p) 0) x₀ from by
    rw [bDetSeq_succ_eq_updateRow, Fin.init_snoc, Fin.snoc_last]; rfl]
  exact hBr (Fin.snoc (K p) 0)

/-- `\label{thm:minorsall}`: if `\mathrm{subrank}\,F(x₀) = n - 1` and
`\mathcal{B}_{m+1, K}(x₀) = 0` for all `m < r` and `K`, then any matrix whose rows are chosen from
`\nabla F_i(x₀)` and `\nabla \mathcal{B}_{m+1, K}(x₀)` (`m + 1 < r`) has rank at most `n - 1`
and all its `n × n` minors vanish. -/
theorem minor_jacobianMap_bDetSeq_le_eq_zero {n r N : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hsub : HasFullSubrankAt F x₀) (hr : 1 ≤ r)
    (hBall : ∀ {m : ℕ}, m < r → ∀ K : Fin m → Fin n, bDetSeq F K x₀ = 0)
    (M : Matrix (Fin N) (Fin n) ℝ)
    (hrows : ∀ p : Fin N, (∃ i : Fin n, M p = jacobianMap F x₀ i) ∨
      ∃ (m : ℕ) (_hm : m + 1 < r) (K : Fin m → Fin n),
        M p = fun j ↦ fderiv ℝ (bDetSeq F K) x₀ (Pi.single j 1)) :
    M.rank ≤ n - 1 ∧ ∀ (ρ : Fin n → Fin N) (γ : Fin n → Fin n), (M.submatrix ρ γ).det = 0 := by
  have hdet : (jacobianMap F x₀).det = 0 := by
    rw [← bDetSeq_zero F Fin.elim0]; exact hBall hr Fin.elim0
  refine rank_and_minors_of_row_update hsub hdet M fun p ↦ ?_
  rcases hrows p with ⟨i, hi⟩ | ⟨m, hm, K, hK⟩
  · exact ⟨i, by rw [show (jacobianMap F x₀).updateRow i (M p) = jacobianMap F x₀ from by
      ext a c; by_cases ha : a = i <;> simp [ha, hi], hdet]⟩
  · exact ⟨0, by rw [show ((jacobianMap F x₀).updateRow 0 (M p)).det = bDetSeq F (Fin.snoc K 0) x₀
      from by rw [bDetSeq_succ_eq_updateRow, Fin.init_snoc, Fin.snoc_last, hK],
      hBall hm (Fin.snoc K 0)]⟩

/-- Boardman-Morin prefix equivalence: under `HasFullSubrankAt F x₀` (for `r ≥ 1`) and
`ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F x₀`, `IsBoardmanPrefixAt F x₀ (fun _ : Fin r ↦ 1)`
holds if and only if `\mathcal{B}_1(x₀) = \dots = \mathcal{B}_r(x₀) = 0`. -/
theorem isBoardmanPrefixAt_replicate_one_iff {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F x₀) (hsub : 1 ≤ r → HasFullSubrankAt F x₀) :
    IsBoardmanPrefixAt F x₀ (fun _ : Fin r ↦ 1) ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet F i x₀ = 0 := by
  rw [isBoardmanPrefixAt_iff]; constructor
  · intro hpref i hi1 hir
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi1)
    have hminor_zero := (matCorank_ge_iff_forall_det_submatrix_eq_zero (NeZero.pos n) _).mp
      (le_of_eq (hpref ⟨m, Nat.lt_of_succ_le hir⟩).symm)
    obtain ⟨b, ε, hε, hb⟩ := exists_tbSystem_replicate_one_eq_pm_bDet F m
    obtain ⟨s, hs, t, ht, hmin⟩ := tbSystem_rep_inr_minor F b
    have hεb : ε * bDet F (m + 1) x₀ = 0 := (hb x₀).symm.trans ((hmin x₀).trans
      (hminor_zero (s.orderEmbOfFin hs).toEmbedding (t.orderEmbOfFin ht).toEmbedding))
    rcases hε with rfl | rfl <;> linarith
  · intro hB j
    have hr1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt; have hsub' := hsub hr1
    have hB1 : VanishesOrder F r (bDet F 1) x₀ := bDet_eq_zero_iff_vanishesOrder.mp hB
    have hge1 : 1 ≤ matCorank (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀) := by
      rw [matCorank_ge_iff_forall_det_submatrix_eq_zero (NeZero.pos n)]; intro ρ γ
      let σ := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp γ.injective)
      let e := finCongr (by omega : n + 1 - 1 = n)
      let h : Fin n → (Fin n → ℝ) → ℝ :=
        fun p y ↦ tbSystem F (fun _ : Fin j.val ↦ 1) y (ρ (e.symm p))
      rw [show (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).submatrix ρ γ =
          ((jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).submatrix ρ id).submatrix
            id σ from rfl, Matrix.det_permute',
        show ((jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).submatrix ρ id).det =
          jacRowsDet h x₀ from by
          rw [show (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).submatrix ρ id =
            (jacobianMap (fun z p ↦ h p z) x₀).submatrix e e from by ext u v; simp [h, e],
            Matrix.det_submatrix_equiv_self]; rfl,
        det_jacRowsDet_eq_zero_of_range_or_vanishes hsub' (hB 1 le_rfl hr1) h fun p ↦
          (tbSystem_replicate_one_mem_range_or_vanishes hF hsub' hB1 (Nat.le_of_lt j.isLt)
            (ρ (e.symm p))).imp id fun hp ↦ Iff.mp (vanishesOrder_iff _ _ _ _) hp 1 (by omega),
        mul_zero]
    have hle1 : matCorank (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀) ≤ 1 := by
      have hcor0 := corank_one_of_bDet_one_eq_zero_of_hasFullSubrankAt (hB 1 le_rfl hr1) hsub'
      have hrank : (jacobianMap F x₀).rank ≤
          (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).rank := by
        rw [show jacobianMap F x₀ =
            (jacobianMap (tbSystem F (fun _ : Fin j.val ↦ 1)) x₀).submatrix (topIdx n j.val) id
          from by ext a c; simp [tbSystem_replicate_one_topIdx]]
        exact Matrix.rank_submatrix_le _ _ id
      simp only [matCorank_apply] at hcor0 ⊢; omega
    exact le_antisymm hle1 hge1

/-- Repaired `\label{thm:TBB}`: under `HasFullSubrankAt F x₀` (when `1 ≤ r`; no subrank hypothesis
is needed when `r = 0`) and `ContDiffAt ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F x₀`,
`HasBoardmanSymbolAt F x₀ (fun _ : Fin r ↦ 1)` holds if and only if
`\mathcal{B}_1(x₀) = \dots = \mathcal{B}_r(x₀) = 0` and `\mathcal{B}_{r+1}(x₀) \neq 0`. -/
theorem hasBoardmanSymbolAt_replicate_one_iff {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F x₀) (hsub : 1 ≤ r → HasFullSubrankAt F x₀) :
    HasBoardmanSymbolAt F x₀ (fun _ : Fin r ↦ 1) ↔
      (∀ i : ℕ, 1 ≤ i → i ≤ r → bDet F i x₀ = 0) ∧ bDet F (r + 1) x₀ ≠ 0 := by
  rw [hasBoardmanSymbolAt_iff, isBoardmanPrefixAt_replicate_one_iff
    (hF.of_le (by norm_cast; omega)) hsub]
  cases r with
  | zero =>
    simp only [show (∀ i : ℕ, 1 ≤ i → i ≤ 0 → bDet F i x₀ = 0) ↔ True from
      iff_true_intro fun _ h1 h0 ↦ absurd (le_trans h1 h0) (by decide), true_and, zero_add]
    rw [tbSystem_replicate_zero, matCorank_eq_zero_iff_exists_det_submatrix_ne_zero, bDet_one]
    refine ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun h ↦ ⟨Function.Embedding.refl (Fin n), h⟩⟩
    let σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp ρ.injective)
    exact (mul_ne_zero_iff.mp (Matrix.det_permute σ (jacobianMap F x₀) ▸ hρ)).2
  | succ r' =>
    have hr1 : 1 ≤ r' + 1 := Nat.succ_pos r'; have hsub' := hsub hr1
    refine ⟨fun ⟨hB, hcor⟩ ↦ ⟨hB, fun hb_zero ↦ ?_⟩, fun ⟨hB, hne⟩ ↦ ⟨hB, ?_⟩⟩
    · have hvan : VanishesOrder F (r' + 2) (bDet F 1) x₀ :=
        bDet_eq_zero_iff_vanishesOrder.mp fun i hi1 hir ↦
          (Nat.eq_or_lt_of_le hir).elim (fun h ↦ h ▸ hb_zero) fun h ↦
            hB i hi1 (Nat.le_of_lt_succ h)
      obtain ⟨ρ, hρ⟩ := (matCorank_eq_zero_iff_exists_det_submatrix_ne_zero _).mp hcor
      have hdet : ((jacobianMap (tbSystem F (fun _ : Fin (r' + 1) ↦ 1)) x₀).submatrix ρ id).det =
          jacRowsDet (fun p y ↦ tbSystem F (fun _ : Fin (r' + 1) ↦ 1) y (ρ p)) x₀ := by
        congr 1; ext p q; simp [jacobianMap_apply]
      exact hρ (hdet.trans (det_jacRowsDet_eq_zero_of_range_or_vanishes hsub' (hB 1 le_rfl hr1) _
        fun p ↦ (tbSystem_replicate_one_mem_range_or_vanishes hF hsub' hvan (Nat.le_succ _)
          (ρ p)).imp id fun hp ↦ Iff.mp (vanishesOrder_iff _ _ _ _) hp 1 (by omega)))
    · rw [matCorank_eq_zero_iff_exists_det_submatrix_ne_zero]
      obtain ⟨b, ε, hε, hb⟩ := exists_tbSystem_replicate_one_eq_pm_bDet F (r' + 1)
      obtain ⟨s, hs, t, ht, hmin⟩ := tbSystem_rep_inr_minor F b
      have hsn : s.card = n := by omega
      have hs_eq : (s.orderEmbOfFin hs : Fin (n + 1 - 1) → _) =
          fun u ↦ s.orderEmbOfFin hsn (finCongr (by omega) u) :=
        (Finset.orderEmbOfFin_unique hs (fun _ ↦ Finset.orderEmbOfFin_mem _ _ _)
          ((s.orderEmbOfFin hsn).strictMono.comp fun _ _ h ↦ h)).symm
      have ht_emb := orderEmb_fin_eq_finCongr (by omega : n + 1 - 1 = n) t ht
      refine ⟨(s.orderEmbOfFin hsn).toEmbedding, ?_⟩
      have hmat : ((jacobianMap (tbSystem F (fun _ : Fin (r' + 1) ↦ 1)) x₀).submatrix
            (s.orderEmbOfFin hsn).toEmbedding id) =
          ((jacobianMap (tbSystem F (fun _ : Fin (r' + 1) ↦ 1)) x₀).submatrix
            (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).submatrix
            (finCongr (by omega : n = n + 1 - 1)) (finCongr (by omega : n = n + 1 - 1)) := by
        ext u v; dsimp only [Matrix.submatrix_apply, id_eq]; rw [hs_eq, ht_emb]; rfl
      rw [hmat, Matrix.det_submatrix_equiv_self, ← hmin x₀, hb x₀]
      exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hne

end MorinEquivalence

/-! ### 2. Uniqueness, root isolation, and `\mathcal{G}`-fullness -/

section UniquenessAndFullness

private theorem contDiffAt_paramSlice {n r : ℕ}
    {F : (Fin n → ℝ) × (Fin r → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α₀ : Fin r → ℝ}
    {N : WithTop ℕ∞} (hF : ContDiffAt ℝ N F (x₀, α₀)) : ContDiffAt ℝ N (paramSlice F α₀) x₀ :=
  (funext (paramSlice_apply F α₀)).symm ▸ hF.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)

/-- `\label{thm:Buni}` (equivalence across permutations): under
`HasFullSubrankAt (paramSlice F α₀) x₀` and `ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀)`,
`IsUnderlyingCatastropheAt F x₀ α₀` holds iff `F (x₀, α₀) = 0` and all
`\mathcal{B}_{j+1, K}(x₀; α₀)` vanish. -/
theorem isUnderlyingCatastropheAt_seq_iff_of_full {n m : ℕ} [NeZero n]
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀))
    (hsub : HasFullSubrankAt (paramSlice F α₀) x₀) :
    IsUnderlyingCatastropheAt F x₀ α₀ ↔ F (x₀, α₀) = 0 ∧
      ∀ (j : Fin (m + 1)) (K : Fin j.val → Fin n), bDetSeq (paramSlice F α₀) K x₀ = 0 := by
  rw [isUnderlyingCatastropheAt_iff]
  refine and_congr_right fun _ ↦ ⟨fun hB j K ↦
      bDetSeq_eq_zero_of_forall_bDet_eq_zero (contDiffAt_paramSlice hF) hsub hB j.isLt K,
    fun hall i hi1 hir ↦ ?_⟩
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi1)
  rw [bDet_succ_eq_bDetSeq_zero]; exact hall ⟨j', Nat.lt_of_succ_le hir⟩ (fun _ ↦ 0)

/-- Root isolation (`\label{thm:Buni}` and `\label{sec:Gfull}`): if
`augSystem F K (Sum.elim x₀ α₀) = 0` and `\mathcal{G}_{m+1, K}(x₀; α₀) \neq 0`, then `(x₀, α₀)`
is an isolated zero of `(x, α) ↦ augSystem F K (Sum.elim x α)` in a neighborhood in
`\mathbb{R}^n \times \mathbb{R}^{m + 1}`. -/
theorem exists_nhds_unique_root_augSystem {n m : ℕ}
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)} {K : Fin m → Fin n}
    {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀))
    (hroot : augSystem F K (Sum.elim x₀ α₀) = 0) (hG : gDetSeq F K x₀ α₀ ≠ 0) :
    ∃ U ∈ 𝓝 (x₀, α₀), ∀ p ∈ U, augSystem F K (Sum.elim p.1 p.2) = 0 → p = (x₀, α₀) := by
  have hcd : ContDiffAt ℝ 1 (augSystem F K) (Sum.elim x₀ α₀) :=
    contDiffAt_augSystem (by norm_cast) hF
  obtain ⟨e, he⟩ := isInvertible_fderiv_augSystem_of_gDetSeq_ne_zero hF hG
  have hfderiv : HasFDerivAt (augSystem F K) (e : (Fin n ⊕ Fin (m + 1) → ℝ) →L[ℝ] _)
      (Sum.elim x₀ α₀) := he ▸ (differentiableAt_augSystem hF).hasFDerivAt
  let φ := hcd.toOpenPartialHomeomorph (augSystem F K) hfderiv one_ne_zero
  have hmem := hcd.mem_toOpenPartialHomeomorph_source hfderiv one_ne_zero
  have hpre : (sumProdCLE n (m + 1)).symm ⁻¹' φ.source ∈ 𝓝 (x₀, α₀) :=
    (sumProdCLE n (m + 1)).symm.continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (by simpa [sumProdCLE_symm_apply] using hmem))
  have hpre_eq : ((sumProdCLE n (m + 1)).symm ⁻¹' φ.source) =
      ((fun p : (Fin n → ℝ) × (Fin (m + 1) → ℝ) ↦ Sum.elim p.1 p.2) ⁻¹' φ.source) := by
    ext ⟨x, α⟩; simp [sumProdCLE_symm_apply]
  refine ⟨_, hpre_eq ▸ hpre, fun p hp hzero ↦ ?_⟩
  have hinj := φ.injOn hp hmem (by simpa [φ, hroot] using hzero)
  exact Prod.ext (funext fun i ↦ congrFun hinj (Sum.inl i))
    (funext fun i ↦ congrFun hinj (Sum.inr i))

/-- `\label{sec:Gfull}`: if `HasFullSubrankAt (paramSlice F α₀) x₀` and
`\mathcal{B}_i(x₀; α₀) = 0` for all `1 \le i \le m + 2`, then `\mathcal{G}_{m+1, K}(x₀; α₀) = 0`
for every `K : Fin m → Fin n`. -/
theorem gDetSeq_eq_zero_of_bDet_succ_eq_zero {n m : ℕ} [NeZero n]
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀))
    (hsub : HasFullSubrankAt (paramSlice F α₀) x₀)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ m + 2 → bDet (paramSlice F α₀) i x₀ = 0) (K : Fin m → Fin n) :
    gDetSeq F K x₀ α₀ = 0 := by
  rw [gDetSeq_apply]
  by_contra hdet
  let M := jacobianMap (augSystem F K) (Sum.elim x₀ α₀)
  let M_L : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n) ℝ := M.submatrix id Sum.inl
  let M_R : Matrix (Fin n ⊕ Fin (m + 1)) (Fin (m + 1)) ℝ := M.submatrix id Sum.inr
  let A := jacobianMap (paramSlice F α₀) x₀; let B := M_L.submatrix Sum.inr id
  have hF_slice := contDiffAt_paramSlice hF
  have hB_le : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → bDet (paramSlice F α₀) i x₀ = 0 :=
    fun i hi1 him ↦ hB i hi1 (Nat.le_succ_of_le him)
  have hA_det : A.det = 0 := by rw [← bDet_one]; exact hB 1 le_rfl (Nat.succ_pos _)
  have hd_aug := differentiableAt_augSystem (K := K) hF
  let ι_L : (Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin (m + 1) → ℝ) :=
    (sumProdCLE n (m + 1)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (m + 1) → ℝ))
  have hφ : HasFDerivAt (fun y : Fin n → ℝ ↦ Sum.elim y α₀) ι_L x₀ := by
    have heq : (fun y : Fin n → ℝ ↦ Sum.elim y α₀) =
        fun y ↦ Sum.elim (0 : Fin n → ℝ) α₀ + ι_L y :=
      funext fun y ↦ funext fun p ↦ by rcases p with i | t <;> simp [ι_L]
    simpa [heq] using (hasFDerivAt_const (Sum.elim (0 : Fin n → ℝ) α₀) x₀).add ι_L.hasFDerivAt
  have hcomp (q : Fin n ⊕ Fin (m + 1)) (c : Fin n) :
      fderiv ℝ (fun y ↦ augSystem F K (Sum.elim y α₀) q) x₀ (Pi.single c 1) = M q (Sum.inl c) := by
    have hfc := (((differentiableAt_pi.mp hd_aug) q).hasFDerivAt.comp x₀ hφ).fderiv
    dsimp only [Function.comp_def] at hfc
    have hsing : ι_L (Pi.single c 1) = Pi.single (Sum.inl c) (1 : ℝ) := by
      ext (i | t) <;> simp [ι_L, Pi.single_apply]
    dsimp only [M]; rw [hfc, ContinuousLinearMap.comp_apply, hsing, jacobianMap_apply]
  have hM_L_eq : M_L = Matrix.fromRows A B := by
    ext (i | t) c
    · dsimp only [M_L, A]
      rw [Matrix.submatrix_apply, id_eq, Matrix.fromRows_apply_inl, ← hcomp (Sum.inl i) c,
        show (fun y ↦ augSystem F K (Sum.elim y α₀) (Sum.inl i)) = fun y ↦ paramSlice F α₀ y i from
          funext fun y ↦ by simp [augSystem_apply_inl, paramSlice_apply], jacobianMap_apply]
    · rfl
  have hB_row (t : Fin (m + 1)) : ∃ k : Fin n, (A.updateRow k (B t)).det = 0 := by
    refine ⟨0, ?_⟩
    let K_t : Fin t.val → Fin n :=
      fun s ↦ K ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt_succ t.isLt)⟩
    have hBt : B t = fun c ↦ fderiv ℝ (bDetSeq (paramSlice F α₀) K_t) x₀ (Pi.single c 1) :=
      funext fun c ↦ by simpa [B, M_L, augSystem_apply_inr, K_t] using (hcomp (Sum.inr t) c).symm
    rw [hBt, show (A.updateRow 0 fun c ↦ fderiv ℝ (bDetSeq (paramSlice F α₀) K_t) x₀
        (Pi.single c 1)).det = bDetSeq (paramSlice F α₀) (Fin.snoc K_t (0 : Fin n)) x₀ from by
      rw [bDetSeq_succ_eq_updateRow, Fin.init_snoc, Fin.snoc_last]]
    by_cases htm : t.val < m
    · exact bDetSeq_eq_zero_of_forall_bDet_eq_zero hF_slice hsub hB_le (by omega) _
    · have hcast : ∀ {a b : ℕ} (hab : a = b) (g : Fin a → Fin n), bDetSeq (paramSlice F α₀) g x₀ =
          bDetSeq (paramSlice F α₀) (g ∘ (finCongr hab).symm) x₀ := by rintro a _ rfl g; rfl
      rw [hcast (by omega : t.val + 1 = m + 1) (Fin.snoc K_t (0 : Fin n)),
        bDetSeq_eq_zero_iff_bDet_succ_eq_zero hF_slice (fun _ ↦ hsub) hB_le]
      exact hB (m + 2) (by omega) le_rfl
  have hML_rank : M_L.rank = n - 1 := by
    have hfr := Matrix.rank_fromRows_eq_of_forall_det_updateRow_eq_zero
      (minRowRank_of_full hsub) hA_det B hB_row
    rw [← hM_L_eq, Fintype.card_fin] at hfr; omega
  have hMR_rank : M_R.rank ≤ m + 1 := by simpa using M_R.rank_le_card_width
  have hM_le : M.rank ≤ M_L.rank + M_R.rank := by
    have hsubm : LinearMap.range M.mulVecLin ≤
        LinearMap.range M_L.mulVecLin ⊔ LinearMap.range M_R.mulVecLin := by
      rintro _ ⟨v, rfl⟩; change M *ᵥ v ∈ _
      rw [show M *ᵥ v = M_L *ᵥ (v ∘ Sum.inl) + M_R *ᵥ (v ∘ Sum.inr) from funext fun p ↦ by
        simp [M_L, M_R, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v ∘ Sum.inl, rfl⟩)
        (Submodule.mem_sup_right ⟨v ∘ Sum.inr, rfl⟩)
    simpa only [Matrix.rank] using (Submodule.finrank_mono hsubm).trans
      ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _))
  have hn : 1 ≤ n := NeZero.pos n
  let e := (Fintype.equivFin (Fin n ⊕ Fin (m + 1))).symm
  have hle : Fintype.card (Fin n ⊕ Fin (m + 1)) ≤ M.rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨e.toEmbedding, e.toEmbedding, by
        change (M.submatrix e e).det ≠ 0; rw [Matrix.det_submatrix_equiv_self]; exact hdet⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega

/-- `\label{sec:Gfull}`: if `F` has a full underlying catastrophe of codimension `m + 1` at
`(x₀, α₀)` with `HasFullSubrankAt (paramSlice F α₀) x₀` and
`ContDiffAt ℝ ((m + 3 : ℕ) : WithTop ℕ∞) F (x₀, α₀)`, then `\mathcal{B}_{m+2}(x₀; α₀) \neq 0`,
`paramSlice F α₀` has terminating Boardman-Morin symbol `(1, \dots, 1)` of length `m + 1` at `x₀`,
and `(x₀, α₀)` is an isolated zero of `augSystem F K` for every `K : Fin m → Fin n`. -/
theorem hasBoardmanSymbolAt_of_isFullUnderlyingCatastropheAt {n m : ℕ} [NeZero n]
    {F : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α₀ : Fin (m + 1) → ℝ}
    (hF : ContDiffAt ℝ ((m + 3 : ℕ) : WithTop ℕ∞) F (x₀, α₀))
    (hfull : IsFullUnderlyingCatastropheAt F x₀ α₀)
    (hsub : HasFullSubrankAt (paramSlice F α₀) x₀) :
    bDet (paramSlice F α₀) (m + 2) x₀ ≠ 0 ∧
      HasBoardmanSymbolAt (paramSlice F α₀) x₀ (fun _ : Fin (m + 1) ↦ 1) ∧
      ∀ K : Fin m → Fin n,
        ∃ U ∈ 𝓝 (x₀, α₀), ∀ p ∈ U, augSystem F K (Sum.elim p.1 p.2) = 0 → p = (x₀, α₀) := by
  rw [isFullUnderlyingCatastropheAt_iff, isUnderlyingCatastropheAt_iff] at hfull
  rcases hfull with ⟨⟨hF0, hBcat⟩, hg⟩
  have hF2 : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) F (x₀, α₀) := hF.of_le (by norm_cast; omega)
  have hbne : bDet (paramSlice F α₀) (m + 2) x₀ ≠ 0 := fun h0 ↦
    hg (fun _ ↦ 0) (gDetSeq_eq_zero_of_bDet_succ_eq_zero hF2 hsub (fun i hi1 hir ↦
      (Nat.eq_or_lt_of_le hir).elim (fun h ↦ h ▸ h0) fun h ↦ hBcat i hi1 (Nat.le_of_lt_succ h))
      (fun _ ↦ 0))
  have htb : HasBoardmanSymbolAt (paramSlice F α₀) x₀ (fun _ : Fin (m + 1) ↦ 1) :=
    (hasBoardmanSymbolAt_replicate_one_iff (contDiffAt_paramSlice
      (by simpa [show m + 1 + 2 = m + 3 by omega] using hF)) (fun _ ↦ hsub)).mpr ⟨hBcat, hbne⟩
  refine ⟨hbne, htb, fun K ↦ ?_⟩
  have hseq := (isUnderlyingCatastropheAt_seq_iff_of_full hF2 hsub).mp
    ((isUnderlyingCatastropheAt_iff F x₀ α₀).mpr ⟨hF0, hBcat⟩)
  have hroot : augSystem F K (Sum.elim x₀ α₀) = 0 :=
    funext fun p ↦ p.casesOn (fun i ↦ by simp [augSystem_apply_inl, hseq.1])
      (fun j ↦ by simp [augSystem_apply_inr, hseq.2 j])
  exact exists_nhds_unique_root_augSystem hF2 hroot (hg K)

end UniquenessAndFullness

/-! ### 3. Genuine-carrier counterexamples for source discrepancies -/

section ErrataCounterexamples

private def planarShearFam (d : ℕ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) : ℝ :=
  if i.val = 0 then p.1 0 ^ d + p.2 1 * p.1 0 + p.2 0 + p.1 1 else p.1 1

private theorem contDiff_planarShearFam (d : ℕ) : ContDiff ℝ ∞ (planarShearFam d) := by
  rw [contDiff_pi]; intro i
  let π (j : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  have hx (j : Fin 2) : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 j) :=
    (π j).contDiff.comp contDiff_fst
  have ha (j : Fin 2) : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 j) :=
    (π j).contDiff.comp contDiff_snd
  fin_cases i
  · simpa [planarShearFam] using ((((hx 0).pow d).add ((ha 1).mul (hx 0))).add (ha 0)).add (hx 1)
  · simpa [planarShearFam] using hx 1

private theorem hasFDerivAt_coord0_pow :
    ∀ (k : ℕ) (x : Fin 2 → ℝ), HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ k)
      (((k : ℝ) * x 0 ^ (k - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x
  | 0, x => by simpa using hasFDerivAt_const (1 : ℝ) x
  | k + 1, x => by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
    convert (hasFDerivAt_coord0_pow k x).mul h0 using 1
    · ext y; exact pow_succ (y 0) k
    · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ k' => push_cast; rw [pow_succ (x 0) k']; ring

private theorem jacobianMap_planarShearFam_zero (d : ℕ) (x : Fin 2 → ℝ) :
    jacobianMap (paramSlice (planarShearFam d) 0) x = Matrix.of fun i j : Fin 2 ↦
      if i.val = 0 then (if j.val = 0 then (d : ℝ) * x 0 ^ (d - 1) else 1)
      else (if j.val = 0 then 0 else 1) := by
  let π₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have h0_fn : (fun y : Fin 2 → ℝ ↦ paramSlice (planarShearFam d) 0 y 0) =
      (fun y ↦ y 0 ^ d) + ⇑π₁ := funext fun y ↦ by simp [paramSlice_apply, planarShearFam, π₁]
  have h1_fn : (fun y : Fin 2 → ℝ ↦ paramSlice (planarShearFam d) 0 y 1) = ⇑π₁ :=
    funext fun y ↦ by simp [paramSlice_apply, planarShearFam, π₁]
  ext i j; rw [jacobianMap_apply, Matrix.of_apply]
  fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [h0_fn, ((hasFDerivAt_coord0_pow d x).add π₁.hasFDerivAt).fderiv]; fin_cases j <;> simp [π₁]
  · rw [h1_fn, π₁.hasFDerivAt.fderiv]; fin_cases j <;> simp [π₁]

private theorem hasFullSubrankAt_planarShearFam (d : ℕ) (x : Fin 2 → ℝ) :
    HasFullSubrankAt (paramSlice (planarShearFam d) 0) x := by
  rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero]
  intro j hj; have h0 := congrFun hj 0
  have hadj : (jacobianMap (paramSlice (planarShearFam d) 0) x).adjugate 0 j =
      ((jacobianMap (paramSlice (planarShearFam d) 0) x).updateRow j (Pi.single 0 1)).det := by
    simpa [dotProduct_single] using (Matrix.det_updateRow_eq_dotProduct_adjugate_col
      (jacobianMap (paramSlice (planarShearFam d) 0) x) j (Pi.single 0 1)).symm
  rw [Pi.zero_apply, hadj, jacobianMap_planarShearFam_zero, Matrix.det_fin_two] at h0
  fin_cases j <;> simp at h0

private theorem bDet_one_planarShearFam (d : ℕ) :
    bDet (paramSlice (planarShearFam d) 0) 1 = fun x ↦ (d : ℝ) * x 0 ^ (d - 1) := by
  ext x; rw [bDet_one, jacobianMap_planarShearFam_zero, Matrix.det_fin_two]; simp

private theorem dirDerivZero_planarShearFam_monomial (d : ℕ) (c : ℝ) (k : ℕ) :
    dirDerivZero (paramSlice (planarShearFam d) 0) (fun y ↦ c * y 0 ^ k) =
      fun x ↦ (c * (k : ℝ)) * x 0 ^ (k - 1) := by
  ext x; have hadj (i : Fin 2) : adjugateCol (paramSlice (planarShearFam d) 0) 0 x i =
      ((jacobianMap (paramSlice (planarShearFam d) 0) x).updateRow 0 (Pi.single i 1)).det := by
    rw [adjugateCol_apply]; simpa [dotProduct_single] using
      (Matrix.det_updateRow_eq_dotProduct_adjugate_col
        (jacobianMap (paramSlice (planarShearFam d) 0) x) 0 (Pi.single i 1)).symm
  have ha0 : adjugateCol (paramSlice (planarShearFam d) 0) 0 x 0 = 1 := by
    rw [hadj 0, jacobianMap_planarShearFam_zero, Matrix.det_fin_two]; simp
  have ha1 : adjugateCol (paramSlice (planarShearFam d) 0) 0 x 1 = 0 := by
    rw [hadj 1, jacobianMap_planarShearFam_zero, Matrix.det_fin_two]; simp
  rw [dirDerivZero_apply, dotProduct, Fin.sum_univ_two, ha0, ha1,
    ((hasFDerivAt_coord0_pow k x).const_mul c).fderiv]; simp; ring

/-- Genuine-carrier counterexample to the literal gradient conclusion
`\nabla \mathcal{B}_{2, k}(0; 0) = 0` in `\label{thm:Br}`: a smooth planar cusp family
`F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ)` satisfying `F (0, 0) = 0`, full subrank,
`\mathcal{B}_1(0; 0) = 0`, and `\mathcal{B}_{2, 1}(0; 0) = \mathcal{B}_{2, 2}(0; 0) = 0`, while
`fderiv ℝ (bDetSeq (paramSlice F 0) ![0]) 0 ≠ 0`. -/
theorem exists_cusp_fderiv_bDetSeq_ne_zero :
    ∃ F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ ∞ F ∧ F (0, 0) = 0 ∧ HasFullSubrankAt (paramSlice F 0) 0 ∧
        bDet (paramSlice F 0) 1 0 = 0 ∧ bDetSeq (paramSlice F 0) ![0] 0 = 0 ∧
        bDetSeq (paramSlice F 0) ![1] 0 = 0 ∧
        fderiv ℝ (bDetSeq (paramSlice F 0) ![0]) 0 ≠ 0 := by
  have hb2 : bDetSeq (paramSlice (planarShearFam 3) 0) ![0] = fun x ↦ 6 * x 0 ^ 1 := by
    rw [show (![0] : Fin 1 → Fin 2) = fun _ ↦ 0 from funext fun t ↦ by fin_cases t; rfl,
      ← funext (bDet_succ_eq_bDetSeq_zero _ 1), bDet_succ_eq_dirDerivZero,
      bDet_one_planarShearFam, dirDerivZero_planarShearFam_monomial]; ext x; norm_num
  have hb1 : bDet (paramSlice (planarShearFam 3) 0) 1 0 = 0 := by
    rw [bDet_one_planarShearFam]; norm_num
  have hb20 : bDetSeq (paramSlice (planarShearFam 3) 0) ![0] 0 = 0 := by rw [hb2]; norm_num
  refine ⟨planarShearFam 3, contDiff_planarShearFam 3,
    by ext i; fin_cases i <;> simp [planarShearFam], hasFullSubrankAt_planarShearFam 3 0,
    hb1, hb20, bDetSeq_one_eq_zero_forall_of_exists
      (hasFullSubrankAt_planarShearFam 3 0) hb1 ⟨0, hb20⟩ 1, fun h0 ↦ ?_⟩
  have hev := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h0
  rw [hb2, ((hasFDerivAt_coord0_pow 1 0).const_mul 6).fderiv] at hev; simp at hev

/-- Genuine-carrier counterexample to the unguarded terminating Boardman symbol in
`\label{thm:TBB}`: a smooth codimension-2 planar catastrophe family satisfying full subrank,
`IsUnderlyingCatastropheAt F 0 0`, and `IsBoardmanPrefixAt (paramSlice F 0) 0 (fun _ : Fin 2 ↦ 1)`
with `\mathcal{B}_3(0; 0) = 0`, whose terminating Boardman symbol at `0` is `(1, 1, 1)` rather
than `(1, 1)`. -/
theorem exists_underlyingCatastrophe_not_hasBoardmanSymbolAt :
    ∃ F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ ∞ F ∧ HasFullSubrankAt (paramSlice F 0) 0 ∧
        IsUnderlyingCatastropheAt F 0 0 ∧
        IsBoardmanPrefixAt (paramSlice F 0) 0 (fun _ : Fin 2 ↦ 1) ∧
        bDet (paramSlice F 0) 3 0 = 0 ∧
        ¬ HasBoardmanSymbolAt (paramSlice F 0) 0 (fun _ : Fin 2 ↦ 1) ∧
        HasBoardmanSymbolAt (paramSlice F 0) 0 (fun _ : Fin 3 ↦ 1) := by
  let F := planarShearFam 4; have hsub := hasFullSubrankAt_planarShearFam 4 0
  have hslice_cd (m : ℕ) : ContDiffAt ℝ (m : WithTop ℕ∞) (paramSlice F 0) 0 :=
    contDiffAt_paramSlice
      ((contDiff_planarShearFam 4).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hb1_fn : bDet (paramSlice F 0) 1 = fun x ↦ 4 * x 0 ^ 3 := bDet_one_planarShearFam 4
  have hb2_fn : bDet (paramSlice F 0) 2 = fun x ↦ 12 * x 0 ^ 2 := by
    rw [bDet_succ_eq_dirDerivZero, hb1_fn, dirDerivZero_planarShearFam_monomial]; ext x; norm_num
  have hb3_fn : bDet (paramSlice F 0) 3 = fun x ↦ 24 * x 0 ^ 1 := by
    rw [bDet_succ_eq_dirDerivZero, hb2_fn, dirDerivZero_planarShearFam_monomial]; ext x; norm_num
  have hb4_fn : bDet (paramSlice F 0) 4 = fun _ ↦ 24 := by
    rw [bDet_succ_eq_dirDerivZero, hb3_fn, dirDerivZero_planarShearFam_monomial]; ext x; norm_num
  have hB3 (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ 3) : bDet (paramSlice F 0) i 0 = 0 := by
    interval_cases i
    · rw [hb1_fn]; norm_num
    · rw [hb2_fn]; norm_num
    · rw [hb3_fn]; norm_num
  have hB2 (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2) : bDet (paramSlice F 0) i 0 = 0 :=
    hB3 i h1 (Nat.le_succ_of_le h2)
  have hb3 : bDet (paramSlice F 0) 3 0 = 0 := hB3 3 (by decide) le_rfl
  have hb4 : bDet (paramSlice F 0) 4 0 ≠ 0 := by rw [hb4_fn]; norm_num
  refine ⟨F, contDiff_planarShearFam 4, hsub, (isUnderlyingCatastropheAt_iff F 0 0).mpr
    ⟨by ext i; fin_cases i <;> simp [F, planarShearFam], hB2⟩,
    (isBoardmanPrefixAt_replicate_one_iff (hslice_cd 3) (fun _ ↦ hsub)).mpr hB2, hb3,
    fun h ↦ ((hasBoardmanSymbolAt_replicate_one_iff (hslice_cd 4) (fun _ ↦ hsub)).mp h).2 hb3,
    (hasBoardmanSymbolAt_replicate_one_iff (hslice_cd 5) (fun _ ↦ hsub)).mpr ⟨hB3, hb4⟩⟩

end ErrataCounterexamples

end Papers.arxiv_2310_14818
