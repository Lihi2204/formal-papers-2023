module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.SVM
public import PaperLib.Analysis.ReproducingKernel.ProductKernel

/-!
# Ordered-Risk SVM Non-Convex Gap Counterexample and Gaussian RBF Instantiation

Counterexample (`svm_nonconvex_strict_duality_gap`) showing a strict duality gap in
`prop:svm-reformulation` when convexity of the ambiguity set $\mathcal{A}$ is omitted
(`content-old/appendix/svm.tex`, line 87), together with an unconditional non-degenerate
instantiation (`exists_svm_gaussianRBF_witness`) of Case Study 5.3 (`content-old/cases.tex`,
lines 101–113) using the 2D Gaussian radial basis function kernel on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `content-old/appendix/svm.tex`, Appendix B (`\label{app:svm}`, line 87):
  `svm_nonconvex_strict_duality_gap`.
- `content-old/cases.tex`, Section `\label{sec:case-studies}`, Subsection "Support Vector Machines"
  (lines 101–113): `exists_svm_gaussianRBF_witness`.

## Formalization note

In `content-old/appendix/svm.tex` (line 87), the proof of `\label{prop:svm-reformulation}` claims
$\rho^* = \iota_{\mathcal{A}}$ for $\rho(x) = \sup_{\mu \in \mathcal{A}} \langle \mu, x \rangle$,
implicitly assuming $\mathcal{A}$ is nonempty, closed, and convex. For the non-convex finite
permutation-invariant set $\mathcal{A} = \{e_1, e_2\} \subseteq \Delta^2$ with constant kernel
$\kappa \equiv 1$, $X = [0, 1]$, $Y = [1, -1]$, and $\lambda = 1$, the primal infimum is `1` while
the dual supremum is `0` (`svm_nonconvex_strict_duality_gap`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Real Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Non-convex duality gap counterexample and 2D Gaussian RBF witness -/

section SVMCounterexamples

/-- **Counterexample (`content-old/appendix/svm.tex`, line 87)**: when the omitted convexity
assumption on the ambiguity set `A` fails, strong duality in `prop:svm-reformulation` fails even
for a finite permutation-invariant subset `A ⊆ simplex 2` in a real RKHS (`n = 2`, constant kernel
$\kappa \equiv 1$, $X = [0, 1]$, $Y = [1, -1]$, $\lambda = 1$): the primal infimum is `1` while the
dual supremum is `0`. -/
theorem svm_nonconvex_strict_duality_gap :
    let K := RKHS.outerKernel ℝ (fun _ : ℝ ↦ (1 : ℝ))
    let HEx := RKHS.OfKernel K
    let A : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let X : Fin 2 → ℝ := ![0, 1]
    let Y : Fin 2 → ℝ := ![1, -1]
    let lam : ℝ := 1
    A.Nonempty ∧ IsCompact A ∧ A ⊆ simplex 2 ∧ Convex.IsPermInvariant A ∧
      (∀ i, Y i = 1 ∨ Y i = -1) ∧ 0 < lam ∧
      (⨅ p : HEx × ℝ, svmPrimalObj A X Y lam p.1 p.2) = (1 : EReal) ∧
      (⨆ p : {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
        (svmDualObj HEx X Y p.1.1 : EReal)) = (0 : EReal) := by
  intro K HEx A X Y lam
  have hAne : A.Nonempty := ⟨![1, 0], by simp [A]⟩
  have hAcomp : IsCompact A := (Set.Finite.insert _ (Set.finite_singleton _)).isCompact
  have hAsub : A ⊆ simplex 2 := by
    rintro μ (rfl | rfl) <;>
      exact mem_simplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp⟩
  have hAperm : Convex.IsPermInvariant A := by
    rw [Convex.isPermInvariant_def]
    intro μ hμ σ
    have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rcases h0 with h0 | h0
      · left; ext i; fin_cases i
        · simp [h0]
        · rcases h1 with h1 | h1
          · exact absurd (h1.trans h0.symm) hne
          · simp [h1]
      · right; ext i; fin_cases i
        · simp [h0]
        · rcases h1 with h1 | h1
          · simp [h1]
          · exact absurd (h1.trans h0.symm) hne
    rcases hμ with rfl | rfl <;> rcases hσ with rfl | rfl
    · left; ext i; fin_cases i <;> rfl
    · right; ext i; fin_cases i <;> rfl
    · right; ext i; fin_cases i <;> rfl
    · left; ext i; fin_cases i <;> rfl
  have hY : ∀ i, Y i = 1 ∨ Y i = -1 := fun i ↦ by fin_cases i <;> simp [Y]
  have hf_eq : ∀ f : HEx, f 0 = f 1 := fun f ↦ by
    have hker : RKHS.kerFun HEx (0 : ℝ) = RKHS.kerFun HEx (1 : ℝ) := by
      have hsq := RKHS.norm_kerFun_sub_kerFun_sq HEx (0 : ℝ) (1 : ℝ)
      have hker_eq : ∀ x y : ℝ, RKHS.kernel HEx x y = K x y := fun x y ↦ by
        simp [HEx, RKHS.OfKernel.kernel_ofKernel]
      have hconst : ∀ x y : ℝ, K x y = InnerProductSpace.rankOne ℝ (1 : ℝ) (1 : ℝ) :=
        fun x y ↦ by simp [K, RKHS.outerKernel_apply]
      rw [hker_eq, hker_eq, hker_eq, hker_eq, hconst, hconst, hconst, hconst, sub_self, zero_sub,
        neg_add_cancel, norm_zero] at hsq
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hsq)))
    have h0 : f 0 = ⟪f, RKHS.kerFun HEx (0 : ℝ) (1 : ℝ)⟫_ℝ := by simp [RKHS.inner_kerFun]
    have h1 : f 1 = ⟪f, RKHS.kerFun HEx (1 : ℝ) (1 : ℝ)⟫_ℝ := by simp [RKHS.inner_kerFun]
    rw [h0, h1, hker]
  have hprimal_ge : ∀ p : HEx × ℝ, (1 : ℝ) ≤ svmPrimalObjReal A X Y lam p.1 p.2 := fun ⟨f, b⟩ ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := by positivity
    have hrisk : 1 ≤ orderedRiskReal A (svmHingeVec X Y f b) := by
      let u : ℝ := f 0 - b
      rcases le_total u 0 with hu | hu
      · have hdot : 1 ≤ (![(1 : ℝ), 0] : Fin 2 → ℝ) ⬝ᵥ svmHingeVec X Y f b := by
          simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            one_mul, zero_mul, add_zero, svmHingeVec_apply, X, Y]
          have h1le : 1 ≤ 1 - (f 0 - b) := by linarith
          exact h1le.trans (le_max_left _ _)
        exact hdot.trans (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _)
          ⟨![1, 0], by simp [A], rfl⟩)
      · have hdot : 1 ≤ (![(0 : ℝ), 1] : Fin 2 → ℝ) ⬝ᵥ svmHingeVec X Y f b := by
          simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, one_mul, zero_add, svmHingeVec_apply, X, Y]
          have hf10 : f 1 = f 0 := (hf_eq f).symm
          have h1le : 1 ≤ 1 - (-1) * (f 1 - b) := by rw [hf10]; linarith
          exact h1le.trans (le_max_left _ _)
        exact hdot.trans (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _)
          ⟨![0, 1], by simp [A], rfl⟩)
    rw [svmPrimalObjReal_def]
    dsimp only [lam]
    linarith
  have hprimal_at_zero : svmPrimalObjReal A X Y lam (0 : HEx) 0 = 1 := by
    rw [svmPrimalObjReal_def, norm_zero, sq, mul_zero, mul_zero, zero_add, one_mul]
    have hhinge : svmHingeVec X Y (0 : HEx) 0 = fun _ ↦ 1 := by
      ext i; fin_cases i <;> simp [svmHingeVec_apply, X, Y]
    rw [hhinge]
    apply le_antisymm
    · refine csSup_le (hAne.image _) ?_
      rintro _ ⟨μ, rfl | rfl, rfl⟩
      all_goals simp [dotProduct, Fin.sum_univ_two]
    · exact le_trans (by simp [dotProduct, Fin.sum_univ_two])
        (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨![1, 0], by simp [A], rfl⟩)
  have hprimal_inf : (⨅ p : HEx × ℝ, svmPrimalObj A X Y lam p.1 p.2) = (1 : EReal) := by
    simp_rw [svmPrimalObj_eq_coe hAne hAsub]
    apply le_antisymm
    · exact (iInf_le _ ((0 : HEx), (0 : ℝ))).trans_eq (by rw [hprimal_at_zero]; rfl)
    · exact le_iInf fun p ↦ EReal.coe_le_coe_iff.mpr (hprimal_ge p)
  have hdual_zero : ∀ α β : Fin 2 → ℝ, IsSVMDualFeasible A Y lam α β → α = 0 := by
    rintro α β ⟨hα, hβ, hsumY, hμ⟩
    have h01 : α 0 = α 1 := by
      simp only [Fin.sum_univ_two, Y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        mul_neg] at hsumY
      linarith
    have hcases : (fun i ↦ (α i + β i) / lam) = ![1, 0] ∨
        (fun i ↦ (α i + β i) / lam) = ![0, 1] := hμ
    have ha0 : α 0 = 0 := by
      rcases hcases with h10 | h01'
      · have h1 := congrFun h10 1
        simp only [lam, div_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        linarith [hα 1, hβ 1, h01]
      · have h0 := congrFun h01' 0
        simp only [lam, div_one, Matrix.cons_val_zero] at h0
        linarith [hα 0, hβ 0]
    ext i; fin_cases i
    · exact ha0
    · change α 1 = 0
      rw [← h01, ha0]
  have hdual_sup : (⨆ p : {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
      (svmDualObj HEx X Y p.1.1 : EReal)) = (0 : EReal) := by
    apply le_antisymm
    · refine iSup_le ?_
      rintro ⟨⟨α, β⟩, hfeas⟩
      have h0 := hdual_zero α β hfeas
      have hobj : svmDualObj HEx X Y α = 0 := by
        rw [h0, svmDualObj_def]
        simp
      rw [hobj]
      rfl
    · have h0feas : IsSVMDualFeasible A Y lam 0 ![1, 0] := by
        refine ⟨fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num, by simp, ?_⟩
        left
        ext i; fin_cases i <;> simp [lam]
      refine le_iSup_of_le ⟨(0, ![1, 0]), h0feas⟩ ?_
      rw [svmDualObj_def]
      simp
  exact ⟨hAne, hAcomp, hAsub, hAperm, hY, one_pos, hprimal_inf, hdual_sup⟩

/-- Unconditional non-degenerate joint-hypothesis witness instantiating Case Study 5.3
(`content-old/cases.tex`, lines 101–113) with the 2D Gaussian radial basis function kernel
`RKHS.gaussianKernel σ` (`σ = 1 / 4`), `XDom = EuclideanSpace ℝ (Fin 2)`, `lam = 10 ^ 4`,
`A = simplex 2`, distinct labeled points `X = ![!₂[1, 1], !₂[-1, 1]]`, `Y = ![1, -1]`,
and nonempty support set `svmSupportSetJ αStar βStar`. -/
theorem exists_svm_gaussianRBF_witness :
    let σ : ℝ := 1 / 4
    let K := RKHS.toOpKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) σ)
    let : Fact K.PosSemidef := ⟨(RKHS.isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩
    let HEx := RKHS.OfKernel K
    let A : Set (Fin 2 → ℝ) := simplex 2
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[-1, 1]]
    let Y : Fin 2 → ℝ := ![1, -1]
    let lam : ℝ := 10 ^ 4
    let c : ℝ := RKHS.gaussianKernel σ (X 0) (X 1)
    let αStar : Fin 2 → ℝ := ![1 / (1 - c), 1 / (1 - c)]
    let βStar : Fin 2 → ℝ := ![lam / 2 - 1 / (1 - c), lam / 2 - 1 / (1 - c)]
    Fact K.PosSemidef ∧ Function.Injective X ∧
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ A ⊆ simplex 2 ∧ Convex.IsPermInvariant A ∧
      (∀ i, Y i = 1 ∨ Y i = -1) ∧ 0 < lam ∧
      IsSVMDualFeasible A Y lam αStar βStar ∧
      (∀ α β : Fin 2 → ℝ, IsSVMDualFeasible A Y lam α β →
        svmDualObj HEx X Y α ≤ svmDualObj HEx X Y αStar) ∧
      (svmSupportSetJ αStar βStar).Nonempty ∧
      IsMinOn (fun p : HEx × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
        (svmDualWeight HEx X Y αStar, svmBiasAvg HEx X Y αStar βStar) := by
  intro σ K hFact HEx A X Y lam c αStar βStar
  have hXinj : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num [X] at h0
    · rfl
  have hAne : A.Nonempty := ⟨fun _ ↦ (2 : ℝ)⁻¹, barycenter_mem_simplex (by omega : 0 < 2)⟩
  have hAclosed : IsClosed A := isClosed_simplex 2
  have hAconv : Convex ℝ A := convex_simplex 2
  have hAsub : A ⊆ simplex 2 := Subset.rfl
  have hAperm : Convex.IsPermInvariant A := isPermInvariant_simplex 2
  have hY : ∀ i, Y i = 1 ∨ Y i = -1 := fun i ↦ by fin_cases i <;> simp [Y]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hnorm_sq : ‖X 0 - X 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, X]
    norm_num
  have hc_eq : c = Real.exp (-64) := by
    dsimp only [c]
    rw [RKHS.gaussianKernel_def, hnorm_sq]
    norm_num [σ]
  have hexp64 : (65 : ℝ) ≤ Real.exp 64 := by
    linarith [Real.add_one_le_exp (64 : ℝ)]
  have hc_le : c ≤ 1 / 65 := by
    rw [hc_eq, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp64
  have h1mc_pos : 0 < 1 - c := by linarith
  have hinv_le : 1 / (1 - c) ≤ 65 / 64 := by
    rw [div_le_iff₀ h1mc_pos]
    linarith
  have hfeasStar : IsSVMDualFeasible A Y lam αStar βStar := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> change 0 ≤ 1 / (1 - c) <;> positivity
    · fin_cases i <;> change 0 ≤ lam / 2 - 1 / (1 - c) <;>
        linarith [show (65 / 64 : ℝ) ≤ lam / 2 by norm_num [lam]]
    · simp [Fin.sum_univ_two, αStar, Y]
    · rw [mem_simplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> change 0 ≤ (1 / (1 - c) + (lam / 2 - 1 / (1 - c))) / lam <;>
          norm_num [lam]
      · simp only [Fin.sum_univ_two, αStar, βStar, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hlam_ne : lam ≠ 0 := hlam.ne'
        field_simp [hlam_ne]
        ring
  have hker_eval : ∀ x y : EuclideanSpace ℝ (Fin 2),
      RKHS.kernel HEx x y 1 = RKHS.gaussianKernel σ x y := fun x y ↦ by
    rw [← RKHS.kerFun_apply]
    exact RKHS.kerFun_one_apply y x
  have hker00 : RKHS.kernel HEx (X 0) (X 0) 1 = 1 := by
    rw [hker_eval, RKHS.gaussianKernel_self]
  have hker11 : RKHS.kernel HEx (X 1) (X 1) 1 = 1 := by
    rw [hker_eval, RKHS.gaussianKernel_self]
  have hker01 : RKHS.kernel HEx (X 0) (X 1) 1 = c :=
    hker_eval (X 0) (X 1)
  have hker10 : RKHS.kernel HEx (X 1) (X 0) 1 = c := by
    rw [hker_eval, RKHS.gaussianKernel_symm]
  have hdual_formula : ∀ α : Fin 2 → ℝ, α 1 = α 0 →
      svmDualObj HEx X Y α = 2 * α 0 - (1 - c) * α 0 ^ 2 := fun α hα1 ↦ by
    rw [svmDualObj_def]
    simp only [Fin.sum_univ_two, hker00, hker01, hker10, hker11, Y,
      Matrix.cons_val_zero, Matrix.cons_val_one, hα1]
    ring
  have hmax : ∀ α β : Fin 2 → ℝ, IsSVMDualFeasible A Y lam α β →
      svmDualObj HEx X Y α ≤ svmDualObj HEx X Y αStar := by
    rintro α β ⟨-, -, hsumY, -⟩
    have hα1 : α 1 = α 0 := by
      simp only [Fin.sum_univ_two, Y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        mul_neg] at hsumY
      linarith
    have hαStar1 : αStar 1 = αStar 0 := rfl
    rw [hdual_formula α hα1, hdual_formula αStar hαStar1]
    have h1mc_ne : 1 - c ≠ 0 := h1mc_pos.ne'
    have hsq : 0 ≤ (1 - c) * (α 0 - 1 / (1 - c)) ^ 2 :=
      mul_nonneg h1mc_pos.le (sq_nonneg _)
    have hid : (2 * αStar 0 - (1 - c) * αStar 0 ^ 2) - (2 * α 0 - (1 - c) * α 0 ^ 2) =
        (1 - c) * (α 0 - 1 / (1 - c)) ^ 2 := by
      dsimp only [αStar, Matrix.cons_val_zero]
      field_simp [h1mc_ne]
      ring
    linarith
  have hJ : (svmSupportSetJ αStar βStar).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_svmSupportSetJ_iff]
    dsimp only [αStar, βStar, Matrix.cons_val_zero]
    refine ⟨by positivity, ?_⟩
    linarith [show (65 / 64 : ℝ) < lam / 2 by norm_num [lam]]
  have hmin : IsMinOn (fun p : HEx × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
      (svmDualWeight HEx X Y αStar, svmBiasAvg HEx X Y αStar βStar) :=
    svm_reformulation_biasAvg (H := HEx) hAne hAclosed hAconv hAsub X hY hlam hfeasStar hmax hJ
  exact ⟨hFact, hXinj, hAne, hAclosed, hAconv, hAsub, hAperm, hY, hlam, hfeasStar, hmax, hJ, hmin⟩

end SVMCounterexamples

end Papers.arxiv_2303_09196
