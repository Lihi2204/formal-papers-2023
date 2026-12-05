module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.QuintanillaModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full Anisotropic Proposition 5.3 and Non-Commuting Free-Energy Counterexample

Continuation of Section 5.3 (`main.tex:1014-1020, 1119-1129`) of Claudio Giorgi and Federico
Zullo's *Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.counterexample_quintanilla_anisotropic_noncommuting`: explicit
  non-commuting symmetric 3D counterexample to the ordered matrix product
  $\boldsymbol{\kappa}(\boldsymbol{\kappa} - \tau\boldsymbol{\xi})^{-1}\boldsymbol{\xi}^{-1}$
  in `main.tex:1125-1128`.
* `Papers.arxiv_2312_09892.quintanilla_anisotropic_consistency_iff`: full anisotropic
  `iff` characterization of Proposition 5.3 (`\label{qprop}`, `main.tex:1014-1020`) for $C^2$
  Helmholtz free energies.
* `Papers.arxiv_2312_09892.nonvacuity_quintanilla_anisotropic`: non-degenerate 3D anisotropic
  witness for `quintanilla_anisotropic_consistency` and `quintanilla_anisotropic_consistency_iff`.
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix

private lemma qa_hasFDerivAt_matAct (A : Mat3) (x : Vec3) :
    HasFDerivAt (matAct A) (Matrix.toEuclideanLin A).toContinuousLinearMap x := by
  have hlin : matAct A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext y i; exact matAct_def A y ▸ rfl
  rw [hlin]; exact (Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt

private lemma qa_gradScalar3_eq_of_hasFDerivAt {f : Vec3 → ℝ} {x g : Vec3} {L : Vec3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ v : Vec3, L v = ⟪g, v⟫_ℝ) :
    gradScalar3 f x = g := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradScalar3_left, hf.fderiv, hL]

private lemma qa_hasFDerivAt_fderiv_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt)

/-- **Counterexample to the non-commuting matrix product in `main.tex:1125-1128`**:
for $\tau = 1$, $\boldsymbol{\xi} = \mathrm{diag}(1, 2, 1) \in \mathrm{Sym}^*$, and symmetric
$\boldsymbol{\kappa} = \begin{pmatrix} 3 & 1 & 0 \\ 1 & 4 & 0 \\ 0 & 0 & 2 \end{pmatrix}$
with $\boldsymbol{\kappa} - \tau\boldsymbol{\xi} \in \mathrm{Sym}^+$, the literal ordered
product $\mathbf{K}_{\mathrm{lit}} = \boldsymbol{\kappa}(\boldsymbol{\kappa} -
\tau\boldsymbol{\xi})^{-1}\boldsymbol{\xi}^{-1}$ is non-symmetric ($(\mathbf{K}_{\mathrm{lit}})_{01}
= -1/6 \neq -2/3 = (\mathbf{K}_{\mathrm{lit}})_{10}$) and differs from
$\mathbf{M} = \boldsymbol{\xi}^{-1} + \tau(\boldsymbol{\kappa} - \tau\boldsymbol{\xi})^{-1}$;
using $\mathbf{K}_{\mathrm{lit}}$ in the free energy violates the dissipation identity
`\eqref{eq:ine1}`. -/
theorem counterexample_quintanilla_anisotropic_noncommuting :
    let τ : ℝ := 1
    let ξ : Mat3 := !![1, 0, 0; 0, 2, 0; 0, 0, 1]
    let κ : Mat3 := !![3, 1, 0; 1, 4, 0; 0, 0, 2]
    let Klit : Mat3 := κ * (κ - τ • ξ)⁻¹ * ξ⁻¹
    let ψlit : Vec3 → Vec3 → Vec3 → ℝ := fun q qd gr ↦
      let w := τ • qd + matAct κ gr
      (2 : ℝ)⁻¹ * (⟪w, matAct Klit w⟫_ℝ + ⟪q + (2 : ℝ) • w, matAct ξ⁻¹ q⟫_ℝ)
    IsSymmNonSingular ξ ∧ κ.IsSymm ∧ (κ - τ • ξ).PosDef ∧ ¬ Klit.IsSymm ∧
      ∃ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
        τ • qR_ddot + qR_dot = -matAct ξ gradθ - matAct κ gradθ_dot ∧
        0 < ⟪gradScalar3 (fun q ↦ ψlit q qR_dot gradθ) qR, qR_dot⟫_ℝ +
          ⟪gradScalar3 (fun qd ↦ ψlit qR qd gradθ) qR_dot, qR_ddot⟫_ℝ +
          ⟪gradScalar3 (fun gr ↦ ψlit qR qR_dot gr) gradθ, gradθ_dot⟫_ℝ +
          ⟪qR, gradθ⟫_ℝ := by
  intro τ ξ κ Klit ψlit
  have hξ_eq : ξ = Matrix.diagonal ![1, 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ξ]
  have hξ_pd : ξ.PosDef := hξ_eq ▸ posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  have hξ_ns : IsSymmNonSingular ξ := posDef_isSymmNonSingular hξ_pd
  have hκ_symm : κ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [κ]
  have hdiff_pd : (κ - τ • ξ).PosDef := by
    rw [posDef_iff_inner_matAct]
    refine ⟨hκ_symm.sub (hξ_ns.isSymm.smul τ), fun u hu ↦ ?_⟩
    have hexp : ⟪u, matAct (κ - τ • ξ) u⟫_ℝ =
        2 * u 0 ^ 2 + 2 * u 0 * u 1 + 2 * u 1 ^ 2 + u 2 ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, matAct_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        κ, ξ, τ]
      norm_num; ring
    rw [hexp]
    have hsq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      exact hu (by ext i; fin_cases i <;> simp [h0, h1, h2])
    nlinarith [sq_nonneg (u 0 + u 1)]
  have hξ_inv : ξ⁻¹ = !![(1 : ℝ), 0, 0; 0, (1 / 2 : ℝ), 0; 0, 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [ξ, Matrix.mul_apply, Fin.sum_univ_three]
  have hdiff_inv : (κ - τ • ξ)⁻¹ =
      !![(2 / 3 : ℝ), -(1 / 3 : ℝ), 0; -(1 / 3 : ℝ), (2 / 3 : ℝ), 0; 0, 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [κ, ξ, τ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hKlit_eq : Klit =
      !![(5 / 3 : ℝ), -(1 / 6 : ℝ), 0; -(2 / 3 : ℝ), (7 / 6 : ℝ), 0; 0, 0, 2] := by
    dsimp only [Klit]
    rw [hdiff_inv, hξ_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [κ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hnot_symm : ¬ Klit.IsSymm := by
    intro hs
    have h01 := congrFun₂ hs.eq 0 1
    rw [hKlit_eq] at h01
    simp at h01
    norm_num at h01
  refine ⟨hξ_ns, hκ_symm, hdiff_pd, hnot_symm, ?_⟩
  let qR : Vec3 := 0
  let gradθ : Vec3 := WithLp.toLp 2 ![0, -10, 0]
  let qR_dot : Vec3 := WithLp.toLp 2 ![11, 40, 0]
  let gradθ_dot : Vec3 := 0
  let qR_ddot : Vec3 := WithLp.toLp 2 ![-11, -20, 0]
  refine ⟨qR, qR_dot, qR_ddot, gradθ, gradθ_dot, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [τ, qR_ddot, qR_dot, ξ, κ, gradθ, gradθ_dot, matAct_apply, Fin.sum_univ_three];
      norm_num
  · let Msym : Mat3 := (2 : ℝ)⁻¹ • (Klit + Klitᵀ)
    have hMsym_symm : Msym.IsSymm := by
      ext i j; simp [Msym, Matrix.transpose_apply]; ring
    have hMsym_eq : Msym =
        !![(5 / 3 : ℝ), -(5 / 12 : ℝ), 0; -(5 / 12 : ℝ), (7 / 6 : ℝ), 0; 0, 0, 2] := by
      dsimp only [Msym]
      rw [hKlit_eq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hquad_sym : ∀ u : Vec3, ⟪u, matAct Klit u⟫_ℝ = ⟪u, matAct Msym u⟫_ℝ := by
      intro u
      have h1 : ⟪u, matAct Klit u⟫_ℝ = ⟪u, matAct Klitᵀ u⟫_ℝ := by
        rw [← inner_matAct_left, real_inner_comm u (matAct Klit u)]
      have h2 : ⟪u, matAct Msym u⟫_ℝ =
          (2 : ℝ)⁻¹ * (⟪u, matAct Klit u⟫_ℝ + ⟪u, matAct Klitᵀ u⟫_ℝ) := by
        simp only [Msym, matAct_smul_left, matAct_add_left, inner_add_right, real_inner_smul_right]
      rw [h2, ← h1]; ring
    have hgrad_q : gradScalar3 (fun q ↦ ψlit q qR_dot gradθ) qR =
        matAct ξ⁻¹ (τ • qR_dot + matAct κ gradθ) := by
      let c0 : ℝ := (2 : ℝ)⁻¹ * ⟪τ • qR_dot + matAct κ gradθ,
        matAct Klit (τ • qR_dot + matAct κ gradθ)⟫_ℝ
      have hfn : (fun q ↦ ψlit q qR_dot gradθ) =
          fun q ↦ c0 + (2 : ℝ)⁻¹ * ⟪q + (2 : ℝ) • (τ • qR_dot + matAct κ gradθ),
            matAct ξ⁻¹ q⟫_ℝ := by
        ext q; simp [ψlit, c0]; ring
      rw [hfn]
      have h2 := (hasFDerivAt_const c0 qR).add
        ((((hasFDerivAt_id qR).add_const ((2 : ℝ) • (τ • qR_dot + matAct κ gradθ))).inner ℝ
          (qa_hasFDerivAt_matAct ξ⁻¹ qR)).const_mul (2 : ℝ)⁻¹)
      refine qa_gradScalar3_eq_of_hasFDerivAt h2 fun v ↦ ?_
      dsimp only [id, qR]
      simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
      rw [← matAct_def ξ⁻¹ v, matAct_zero_right, inner_zero_right, add_zero, zero_add,
        zero_add, real_inner_smul_left,
        ← inner_matAct_symm hξ_ns.inv.isSymm (τ • qR_dot + matAct κ gradθ) v,
        real_inner_comm v (matAct ξ⁻¹ (τ • qR_dot + matAct κ gradθ))]
      ring
    have hgrad_qd : gradScalar3 (fun qd ↦ ψlit qR qd gradθ) qR_dot =
        matAct Msym (τ • qR_dot + matAct κ gradθ) := by
      have hfn : (fun qd ↦ ψlit qR qd gradθ) =
          fun qd ↦ (2 : ℝ)⁻¹ * ⟪τ • qd + matAct κ gradθ,
            matAct Msym (τ • qd + matAct κ gradθ)⟫_ℝ := by
        ext qd
        simp [ψlit, qR, hquad_sym]
      rw [hfn]
      have hw_fd : HasFDerivAt (fun qd : Vec3 ↦ τ • qd + matAct κ gradθ)
          (τ • ContinuousLinearMap.id ℝ Vec3) qR_dot :=
        ((hasFDerivAt_id qR_dot).const_smul τ).add_const (matAct κ gradθ)
      have hMw_fd := (qa_hasFDerivAt_matAct Msym (τ • qR_dot + matAct κ gradθ)).comp qR_dot hw_fd
      have hfull := (hw_fd.inner ℝ hMw_fd).const_mul (2 : ℝ)⁻¹
      refine qa_gradScalar3_eq_of_hasFDerivAt hfull fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
        Function.comp_apply, smul_eq_mul]
      change (2 : ℝ)⁻¹ *
          (⟪τ • qR_dot + matAct κ gradθ, Matrix.toEuclideanLin Msym (τ • v)⟫_ℝ +
            ⟪τ • v, matAct Msym (τ • qR_dot + matAct κ gradθ)⟫_ℝ) = _
      rw [← matAct_def Msym (τ • v), matAct_smul_right, real_inner_smul_right,
        ← inner_matAct_symm hMsym_symm (τ • qR_dot + matAct κ gradθ) v, real_inner_smul_left,
        real_inner_comm (matAct Msym (τ • qR_dot + matAct κ gradθ)) v]
      dsimp only [τ]
      ring
    have hw_eq : τ • qR_dot + matAct κ gradθ = WithLp.toLp 2 ![1, 0, 0] := by
      ext i; fin_cases i <;>
        simp [τ, qR_dot, κ, gradθ, matAct_apply, Fin.sum_univ_three] <;> norm_num
    rw [hgrad_q, hgrad_qd, hw_eq]
    simp only [gradθ_dot, qR, inner_zero_right, inner_zero_left, add_zero]
    rw [hξ_inv, hMsym_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, matAct_apply, qR_dot, qR_ddot]
    norm_num

private lemma qa_contDiff_triple_grad_fderiv
    {φ : Vec3 → Vec3 → ℝ}
    (hφ : ContDiff ℝ 2 (fun p : Vec3 × Vec3 ↦ φ p.1 p.2)) :
    (∀ q w e : Vec3,
      ⟪gradScalar3 (fun q' ↦ φ q' w) q, e⟫_ℝ =
        fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (q, w) (e, 0)) ∧
    (∀ q w e : Vec3,
      ⟪gradScalar3 (fun w' ↦ φ q w') w, e⟫_ℝ =
        fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (q, w) (0, e)) := by
  have hdiff : ∀ p : Vec3 × Vec3, DifferentiableAt ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) p :=
    fun p ↦ (hφ.differentiable (by decide)).differentiableAt
  refine ⟨fun q w e ↦ ?_, fun q w e ↦ ?_⟩
  · have hcomp : HasFDerivAt ((fun r : Vec3 × Vec3 ↦ φ r.1 r.2) ∘ fun q' : Vec3 ↦ (q', w))
        ((fderiv ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) (q, w)).comp
          (ContinuousLinearMap.inl ℝ Vec3 Vec3)) q :=
      (hdiff (q, w)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q w)
    change HasFDerivAt (fun q' : Vec3 ↦ φ q' w) _ q at hcomp
    rw [inner_gradScalar3_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  · have hcomp : HasFDerivAt ((fun r : Vec3 × Vec3 ↦ φ r.1 r.2) ∘ fun w' : Vec3 ↦ (q, w'))
        ((fderiv ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) (q, w)).comp
          (ContinuousLinearMap.inr ℝ Vec3 Vec3)) w :=
      (hdiff (q, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) q w)
    change HasFDerivAt (fun w' : Vec3 ↦ φ q w') _ w at hcomp
    rw [inner_gradScalar3_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]

private lemma qa_anisotropic_characteristic_reduction
    {ρR τ θ : ℝ} {ξ κ : Mat3} {ψ : Vec3 → Vec3 → Vec3 → ℝ}
    (hρR : 0 < ρR) (hτ : τ ≠ 0)
    (hψ : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ ψ p.1 p.2.1 p.2.2))
    (hineq : ∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
      τ • qR_ddot + qR_dot = -matAct ξ gradθ - matAct κ gradθ_dot →
        ρR * ⟪gradScalar3 (fun q ↦ ψ q qR_dot gradθ) qR, qR_dot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun qd ↦ ψ qR qd gradθ) qR_dot, qR_ddot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun gr ↦ ψ qR qR_dot gr) gradθ, gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) :
    let φ : Vec3 → Vec3 → ℝ := fun q w ↦ ψ q (τ⁻¹ • w) 0
    let Q : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun q' ↦ φ q' w) q
    let P : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun w' ↦ φ q w') w
    ContDiff ℝ 2 (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) ∧
      (∀ q w : Vec3, τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q = 0) ∧
      (∀ q w : Vec3, 0 ≤ τ⁻¹ * ⟪P q w - Q q w, w⟫_ℝ) := by
  intro φ Q P
  have hρR0 : ρR ≠ 0 := ne_of_gt hρR
  let F : Vec3 × Vec3 × Vec3 → ℝ := fun p ↦ ψ p.1 p.2.1 p.2.2
  have hF_diff : ∀ p, DifferentiableAt ℝ F p :=
    fun p ↦ (hψ.differentiable (by decide)).differentiableAt
  have hd_qd : ∀ q qd g v : Vec3,
      fderiv ℝ (fun qd' ↦ ψ q qd' g) qd v = ⟪gradScalar3 (fun qd' ↦ ψ q qd' g) qd, v⟫_ℝ :=
    fun q qd g v ↦ (inner_gradScalar3_left _ qd v).symm
  have hd_gr : ∀ q qd g v : Vec3,
      fderiv ℝ (fun gr' ↦ ψ q qd gr') g v = ⟪gradScalar3 (fun gr' ↦ ψ q qd gr') g, v⟫_ℝ :=
    fun q qd g v ↦ (inner_gradScalar3_left _ g v).symm
  have hineq_sub : ∀ q qd g gd : Vec3,
      ρR * ⟪gradScalar3 (fun q' ↦ ψ q' qd g) q, qd⟫_ℝ +
        ρR * ⟪gradScalar3 (fun qd' ↦ ψ q qd' g) qd, -τ⁻¹ • (qd + matAct ξ g)⟫_ℝ +
        θ⁻¹ * ⟪q, g⟫_ℝ +
        ⟪ρR • gradScalar3 (fun gr' ↦ ψ q qd gr') g -
          (ρR * τ⁻¹) • matAct κᵀ (gradScalar3 (fun qd' ↦ ψ q qd' g) qd), gd⟫_ℝ ≤ 0 := by
    intro q qd g gd
    let qdd : Vec3 := -τ⁻¹ • (qd + matAct ξ g + matAct κ gd)
    have hQ : τ • qdd + qd = -matAct ξ g - matAct κ gd := by
      dsimp only [qdd]
      ext i; simp; field_simp [hτ]; ring
    have h := hineq q qd qdd g gd hQ
    have hsplit : qdd = -τ⁻¹ • (qd + matAct ξ g) - τ⁻¹ • matAct κ gd := by
      dsimp only [qdd]; ext i; simp; ring
    rw [hsplit, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (matAct κ gd) _, inner_matAct_left,
      real_inner_comm (matAct κᵀ _) gd] at h
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    linarith
  have hgrad_rel : ∀ q qd g : Vec3,
      gradScalar3 (fun gr' ↦ ψ q qd gr') g =
        τ⁻¹ • matAct κᵀ (gradScalar3 (fun qd' ↦ ψ q qd' g) qd) := by
    intro q qd g
    apply sub_eq_zero.mp
    let w : Vec3 := ρR • gradScalar3 (fun gr' ↦ ψ q qd gr') g -
      (ρR * τ⁻¹) • matAct κᵀ (gradScalar3 (fun qd' ↦ ψ q qd' g) qd)
    have hw0 : w = 0 := by
      by_contra hne
      have hww : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hne
      let C : ℝ := ρR * ⟪gradScalar3 (fun q' ↦ ψ q' qd g) q, qd⟫_ℝ +
        ρR * ⟪gradScalar3 (fun qd' ↦ ψ q qd' g) qd, -τ⁻¹ • (qd + matAct ξ g)⟫_ℝ +
        θ⁻¹ * ⟪q, g⟫_ℝ
      let s : ℝ := (|C| + 1) / ⟪w, w⟫_ℝ
      have hbad := hineq_sub q qd g (s • w)
      change C + ⟪w, s • w⟫_ℝ ≤ 0 at hbad
      rw [real_inner_smul_right] at hbad
      have hsw : s * ⟪w, w⟫_ℝ = |C| + 1 := by dsimp only [s]; field_simp [ne_of_gt hww]
      rw [hsw] at hbad
      linarith [neg_abs_le C]
    have hmul := congrArg (fun v : Vec3 ↦ ρR⁻¹ • v) hw0
    simp only [w, smul_sub, smul_smul, inv_mul_cancel₀ hρR0, one_smul, smul_zero] at hmul
    have hcoeff : ρR⁻¹ * (ρR * τ⁻¹) = τ⁻¹ := by field_simp [hρR0]
    rw [hcoeff] at hmul
    exact hmul
  have hred_ineq : ∀ q qd g : Vec3,
      ρR * ⟪gradScalar3 (fun q' ↦ ψ q' qd g) q, qd⟫_ℝ +
        ρR * ⟪gradScalar3 (fun qd' ↦ ψ q qd' g) qd, -τ⁻¹ • (qd + matAct ξ g)⟫_ℝ +
        θ⁻¹ * ⟪q, g⟫_ℝ ≤ 0 := by
    intro q qd g
    have h := hineq_sub q qd g 0
    simpa only [inner_zero_right, add_zero] using h
  have hφ : ContDiff ℝ 2 (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) := by
    have hmap : ContDiff ℝ 2 (fun p : Vec3 × Vec3 ↦ (p.1, τ⁻¹ • p.2, (0 : Vec3))) :=
      contDiff_fst.prodMk ((contDiff_snd.const_smul τ⁻¹).prodMk contDiff_const)
    exact hψ.comp hmap
  have hchar : ∀ q qd g : Vec3, ψ q qd g = φ q (τ • qd + matAct κ g) := by
    intro q qd g
    let u : Vec3 := τ⁻¹ • matAct κ g
    let γ : ℝ → Vec3 × Vec3 × Vec3 := fun s ↦ (q, qd + s • u, (1 - s) • g)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (0, u, -g) s := by
      intro s
      have h21 : HasDerivAt (fun r : ℝ ↦ qd + r • u) u s := by
        simpa only [zero_add, one_smul] using
          (hasDerivAt_const s qd).fun_add ((hasDerivAt_id' s).smul_const u)
      have h22 : HasDerivAt (fun r : ℝ ↦ (1 - r) • g) (-g) s := by
        simpa only [zero_sub, neg_smul, one_smul] using
          ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).smul_const g
      have h2 : HasDerivAt (fun r : ℝ ↦ (qd + r • u, (1 - r) • g)) (u, -g) s :=
        h21.prodMk h22
      exact (hasDerivAt_const s q).prodMk h2
    have hderiv0 : ∀ s : ℝ, deriv (fun r ↦ F (γ r)) s = 0 := by
      intro s
      have hc : HasDerivAt (fun r ↦ F (γ r))
          (fderiv ℝ F (γ s) ((0 : Vec3), u, -g)) s :=
        (hF_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      rw [hc.deriv]
      have hsplit :
          ((0 : Vec3), u, -g) = ((0 : Vec3), u, (0 : Vec3)) + ((0 : Vec3), (0 : Vec3), -g) := by
        ext <;> simp
      rw [hsplit, map_add]
      have h1 : fderiv ℝ F (γ s) (0, u, 0) =
          ⟪gradScalar3 (fun qd' ↦ ψ q qd' ((1 - s) • g)) (qd + s • u), u⟫_ℝ := by
        let ins : Vec3 → Vec3 × Vec3 × Vec3 := fun qd' ↦ (q, qd', (1 - s) • g)
        have hins : HasFDerivAt ins
            ((0 : Vec3 →L[ℝ] Vec3).prod
              ((ContinuousLinearMap.id ℝ Vec3).prod (0 : Vec3 →L[ℝ] Vec3))) (qd + s • u) :=
          (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
        have hcomp := (hF_diff (γ s)).hasFDerivAt.comp (qd + s • u) hins
        have hfun : F ∘ ins = fun qd' ↦ ψ q qd' ((1 - s) • g) := rfl
        rw [← hd_qd, ← hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
        simp [ContinuousLinearMap.prod_apply]
      have h2 : fderiv ℝ F (γ s) (0, 0, -g) =
          ⟪gradScalar3 (fun gr' ↦ ψ q (qd + s • u) gr') ((1 - s) • g), -g⟫_ℝ := by
        let ins : Vec3 → Vec3 × Vec3 × Vec3 := fun gr' ↦ (q, qd + s • u, gr')
        have hins : HasFDerivAt ins
            ((0 : Vec3 →L[ℝ] Vec3).prod
              ((0 : Vec3 →L[ℝ] Vec3).prod (ContinuousLinearMap.id ℝ Vec3))) ((1 - s) • g) :=
          (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
        have hcomp := (hF_diff (γ s)).hasFDerivAt.comp ((1 - s) • g) hins
        have hfun : F ∘ ins = fun gr' ↦ ψ q (qd + s • u) gr' := rfl
        rw [← hd_gr, ← hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
        simp [ContinuousLinearMap.prod_apply]
      rw [h1, h2, hgrad_rel]
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_smul_left, inner_neg_right,
        real_inner_comm (matAct κ g) _, inner_matAct_left, real_inner_comm g _]
      ring
    have hconst : (fun r ↦ F (γ r)) 1 = (fun r ↦ F (γ r)) 0 :=
      is_const_of_deriv_eq_zero
        (fun r ↦ ((hF_diff (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)).differentiableAt)
        hderiv0 1 0
    have hγ0 : F (γ 0) = ψ q qd g := by simp [F, γ]
    have hγ1 : F (γ 1) = φ q (τ • qd + matAct κ g) := by
      have harg : qd + (1 : ℝ) • u = τ⁻¹ • (τ • qd + matAct κ g) := by
        dsimp only [u]; ext i; simp; field_simp [hτ]
      dsimp only [F, γ, φ]
      rw [sub_self, zero_smul, harg]
    rw [← hγ0, ← hγ1]
    exact hconst.symm
  have hgrads_φ : ∀ q qd g : Vec3,
      ρR • gradScalar3 (fun q' ↦ ψ q' qd g) q = Q q (τ • qd + matAct κ g) ∧
      ρR • gradScalar3 (fun qd' ↦ ψ q qd' g) qd = τ • P q (τ • qd + matAct κ g) := by
    intro q qd g
    obtain ⟨_, hPw⟩ := qa_contDiff_triple_grad_fderiv hφ
    have hφ_diff : ∀ p, DifferentiableAt ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) p :=
      fun p ↦ (hφ.differentiable (by decide)).differentiableAt
    refine ⟨?_, ?_⟩
    · have heq : (fun q' : Vec3 ↦ ψ q' qd g) = fun q' ↦ φ q' (τ • qd + matAct κ g) := by
        ext q'; exact hchar q' qd g
      rw [heq]
    · apply ext_inner_right ℝ; intro e
      have heq : (fun qd' : Vec3 ↦ ψ q qd' g) = fun qd' ↦ φ q (τ • qd' + matAct κ g) := by
        ext qd'; exact hchar q qd' g
      rw [heq, real_inner_smul_left, inner_gradScalar3_left]
      have haff : HasFDerivAt (fun qd' : Vec3 ↦ (q, τ • qd' + matAct κ g))
          ((0 : Vec3 →L[ℝ] Vec3).prod (τ • ContinuousLinearMap.id ℝ Vec3)) qd :=
        (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_id qd).const_smul τ).add_const (matAct κ g))
      have hcomp : HasFDerivAt
          ((fun r : Vec3 × Vec3 ↦ φ r.1 r.2) ∘ fun qd' : Vec3 ↦ (q, τ • qd' + matAct κ g))
          ((fderiv ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) (q, τ • qd + matAct κ g)).comp
            ((0 : Vec3 →L[ℝ] Vec3).prod (τ • ContinuousLinearMap.id ℝ Vec3))) qd :=
        (hφ_diff (q, τ • qd + matAct κ g)).hasFDerivAt.comp qd haff
      change HasFDerivAt (fun qd' : Vec3 ↦ φ q (τ • qd' + matAct κ g)) _ qd at hcomp
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      have hsm : ((0 : Vec3), τ • e) = τ • ((0 : Vec3), e) := by ext <;> simp
      rw [hsm, map_smul, smul_eq_mul, ← hPw]
      dsimp only [P]
      rw [real_inner_smul_left, real_inner_smul_left]; ring
  have hPQ_ineq : ∀ q w g : Vec3,
      τ⁻¹ * ⟪Q q w - P q w, w⟫_ℝ +
        ⟪τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q, g⟫_ℝ ≤ 0 := by
    intro q w g
    let qd : Vec3 := τ⁻¹ • (w - matAct κ g)
    have hw_eq : τ • qd + matAct κ g = w := by
      dsimp only [qd]; ext i; simp; field_simp [hτ]; ring
    obtain ⟨hQ_eq, hP_eq⟩ := hgrads_φ q qd g
    rw [hw_eq] at hQ_eq hP_eq
    have hr := hred_ineq q qd g
    have ht1 : ρR * ⟪gradScalar3 (fun q' ↦ ψ q' qd g) q, qd⟫_ℝ = ⟪Q q w, qd⟫_ℝ := by
      rw [← real_inner_smul_left, hQ_eq]
    have ht2 : ρR * ⟪gradScalar3 (fun qd' ↦ ψ q qd' g) qd, -τ⁻¹ • (qd + matAct ξ g)⟫_ℝ =
        -⟪P q w, qd + matAct ξ g⟫_ℝ := by
      rw [← real_inner_smul_left, hP_eq, real_inner_smul_left, real_inner_smul_right]
      have hττ : τ * (-τ⁻¹ * ⟪P q w, qd + matAct ξ g⟫_ℝ) = -⟪P q w, qd + matAct ξ g⟫_ℝ := by
        field_simp [hτ]
      exact hττ
    rw [ht1, ht2] at hr
    have hsplit : ⟪Q q w, qd⟫_ℝ - ⟪P q w, qd + matAct ξ g⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ =
        τ⁻¹ * ⟪Q q w - P q w, w⟫_ℝ +
          ⟪τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q, g⟫_ℝ := by
      dsimp only [qd]
      simp only [inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      rw [real_inner_comm (matAct κ g) (Q q w), inner_matAct_left κ g (Q q w),
        real_inner_comm (matAct κ g) (P q w), inner_matAct_left κ g (P q w),
        real_inner_comm (matAct ξ g) (P q w), inner_matAct_left ξ g (P q w),
        matAct_sub_right, inner_sub_left,
        real_inner_comm (matAct κᵀ (Q q w)) g,
        real_inner_comm (matAct κᵀ (P q w)) g,
        real_inner_comm (matAct ξᵀ (P q w)) g]
      ring
    rwa [← hsplit]
  have hEq1 : ∀ q w : Vec3,
      τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q = 0 := by
    intro q w
    let R : Vec3 := τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q
    by_contra hne
    have hRR : 0 < ⟪R, R⟫_ℝ := real_inner_self_pos.mpr hne
    let C : ℝ := τ⁻¹ * ⟪Q q w - P q w, w⟫_ℝ
    let s : ℝ := (|C| + 1) / ⟪R, R⟫_ℝ
    have hbad := hPQ_ineq q w (s • R)
    change C + ⟪R, s • R⟫_ℝ ≤ 0 at hbad
    rw [real_inner_smul_right] at hbad
    have hsR : s * ⟪R, R⟫_ℝ = |C| + 1 := by dsimp only [s]; field_simp [ne_of_gt hRR]
    rw [hsR] at hbad
    linarith [neg_abs_le C]
  have hEq2 : ∀ q w : Vec3, 0 ≤ τ⁻¹ * ⟪P q w - Q q w, w⟫_ℝ := by
    intro q w
    have h := hPQ_ineq q w 0
    rw [inner_zero_right, add_zero] at h
    have hneg : -(τ⁻¹ * ⟪P q w - Q q w, w⟫_ℝ) = τ⁻¹ * ⟪Q q w - P q w, w⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; ring
    linarith
  exact ⟨hφ, hEq1, hEq2⟩

/-- **Full anisotropic Proposition 5.3 (`\label{qprop}`, `main.tex:1014-1020`)**: for $\tau \neq 0$,
$\rho_{\mathrm{R}} > 0$, and $\theta > 0$, there exists a $C^2$ Helmholtz free energy
$\psi(\mathbf{q}_{\mathrm{R}}, \dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta)$
satisfying the reduced thermodynamic inequality (`\eqref{eq:ine1}`) along all solutions of
Quintanilla's anisotropic rate equation (`\eqref{eq:Q}`) if and only if
$\boldsymbol{\xi} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa} - \tau\boldsymbol{\xi} \in
\mathrm{Sym}^+$. -/
private lemma qa_anisotropic_necessary
    {ρR τ θ : ℝ} {ξ κ : Mat3} {φ : Vec3 → Vec3 → ℝ}
    (_hρR : 0 < ρR) (hτ : τ ≠ 0) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 (fun p : Vec3 × Vec3 ↦ φ p.1 p.2))
    (hEq1 : ∀ q w : Vec3,
      let Q : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun q' ↦ φ q' w) q
      let P : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun w' ↦ φ q w') w
      τ⁻¹ • matAct κᵀ (P q w - Q q w) - matAct ξᵀ (P q w) + θ⁻¹ • q = 0)
    (hEq2 : ∀ q w : Vec3,
      let Q : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun q' ↦ φ q' w) q
      let P : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun w' ↦ φ q w') w
      0 ≤ τ⁻¹ * ⟪P q w - Q q w, w⟫_ℝ) :
    IsSymmNonSingular ξ ∧ (κ - τ • ξ).PosDef := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  let Q : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun q' ↦ φ q' w) q
  let P : Vec3 → Vec3 → Vec3 := fun q w ↦ ρR • gradScalar3 (fun w' ↦ φ q w') w
  obtain ⟨hQq, hPw⟩ := qa_contDiff_triple_grad_fderiv hφ
  have hsingle : ∀ a b : Fin 3,
      (EuclideanSpace.single a (1 : ℝ) : Vec3) b = if b = a then 1 else 0 := fun a b ↦ by
    simp [EuclideanSpace.single]
  have hP_cont : ∀ q : Vec3, Continuous (fun w ↦ P q w) := by
    intro q
    have hfn_vec : (fun w ↦ P q w) = fun w ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ P q w i) := by
      ext w i; rfl
    rw [hfn_vec]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hfn : (fun w ↦ P q w i) =
        fun w ↦ ρR * fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (q, w)
          (0, EuclideanSpace.single i 1) := by
      ext w
      have h1 : P q w i = ⟪P q w, EuclideanSpace.single i 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [h1]
      dsimp only [P]
      rw [real_inner_smul_left, hPw q w (EuclideanSpace.single i 1)]
    rw [hfn]
    have hf_cont : Continuous (fun p : Vec3 × Vec3 ↦
        fderiv ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) p) :=
      (hφ.continuous_fderiv (by decide))
    exact continuous_const.mul
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  have hQ_cont : ∀ q : Vec3, Continuous (fun w ↦ Q q w) := by
    intro q
    have hfn_vec : (fun w ↦ Q q w) = fun w ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ Q q w i) := by
      ext w i; rfl
    rw [hfn_vec]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hfn : (fun w ↦ Q q w i) =
        fun w ↦ ρR * fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (q, w)
          (EuclideanSpace.single i 1, 0) := by
      ext w
      have h1 : Q q w i = ⟪Q q w, EuclideanSpace.single i 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [h1]
      dsimp only [Q]
      rw [real_inner_smul_left, hQq q w (EuclideanSpace.single i 1)]
    rw [hfn]
    have hf_cont : Continuous (fun p : Vec3 × Vec3 ↦
        fderiv ℝ (fun r : Vec3 × Vec3 ↦ φ r.1 r.2) p) :=
      (hφ.continuous_fderiv (by decide))
    exact continuous_const.mul
      ((hf_cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
  have hPQ0 : ∀ q : Vec3, P q 0 = Q q 0 := by
    intro q
    have hhalf : ∀ v : Vec3, 0 ≤ τ⁻¹ * ⟪P q 0 - Q q 0, v⟫_ℝ := by
      intro v
      have htend : Filter.Tendsto (fun s : ℝ ↦ τ⁻¹ * ⟪P q (s • v) - Q q (s • v), v⟫_ℝ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (τ⁻¹ * ⟪P q 0 - Q q 0, v⟫_ℝ)) := by
        have hsub_cont : Continuous (fun s : ℝ ↦ P q (s • v) - Q q (s • v)) :=
          ((hP_cont q).sub (hQ_cont q)).comp (continuous_id.smul continuous_const)
        have hcont : Continuous (fun s : ℝ ↦ τ⁻¹ * ⟪P q (s • v) - Q q (s • v), v⟫_ℝ) :=
          continuous_const.mul (hsub_cont.inner continuous_const)
        have ht := hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
        simpa only [zero_smul] using ht
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 ≤ τ⁻¹ * ⟪P q (s • v) - Q q (s • v), v⟫_ℝ := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have h2 := hEq2 q (s • v)
        dsimp only at h2
        rw [real_inner_smul_right] at h2
        have hmul : 0 ≤ s * (τ⁻¹ * ⟪P q (s • v) - Q q (s • v), v⟫_ℝ) := by linarith
        exact nonneg_of_mul_nonneg_right hmul hs
      exact ge_of_tendsto htend hev
    apply sub_eq_zero.mp
    by_contra hne
    have hpos : 0 < ⟪P q 0 - Q q 0, P q 0 - Q q 0⟫_ℝ := real_inner_self_pos.mpr hne
    have h1 := hhalf (τ • (P q 0 - Q q 0))
    have h2 := hhalf ((-τ) • (P q 0 - Q q 0))
    rw [real_inner_smul_right] at h1 h2
    have hs1 : τ⁻¹ * (τ * ⟪P q 0 - Q q 0, P q 0 - Q q 0⟫_ℝ) =
        ⟪P q 0 - Q q 0, P q 0 - Q q 0⟫_ℝ := by field_simp [hτ]
    have hs2 : τ⁻¹ * (-τ * ⟪P q 0 - Q q 0, P q 0 - Q q 0⟫_ℝ) =
        -⟪P q 0 - Q q 0, P q 0 - Q q 0⟫_ℝ := by field_simp [hτ]
    rw [hs1] at h1
    rw [hs2] at h2
    linarith
  have hξT_eq : ∀ q : Vec3, matAct ξᵀ (P q 0) = θ⁻¹ • q := by
    intro q
    have h := hEq1 q 0
    change τ⁻¹ • matAct κᵀ (P q 0 - Q q 0) - matAct ξᵀ (P q 0) + θ⁻¹ • q = 0 at h
    have hsub : P q 0 - Q q 0 = 0 := sub_eq_zero.mpr (hPQ0 q)
    rw [hsub, matAct_zero_right, smul_zero, zero_sub] at h
    have h1 := congrArg (-·) h
    simp only [neg_add_rev, neg_neg, neg_zero] at h1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)
  have hξT_surj : Function.Surjective (Matrix.toEuclideanLin ξᵀ) := by
    intro y
    refine ⟨P (θ • y) 0, ?_⟩
    rw [← matAct_def, hξT_eq (θ • y), smul_smul, inv_mul_cancel₀ hθ0, one_smul]
  have hξT_inj : Function.Injective (Matrix.toEuclideanLin ξᵀ) :=
    LinearMap.injective_iff_surjective.mpr hξT_surj
  have hξT_unit : IsUnit ξᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hlin_inj : Function.Injective (Matrix.mulVecLin ξᵀ) := by
      intro x y hxy
      have h1 : Matrix.toEuclideanLin ξᵀ (WithLp.toLp 2 x) =
          Matrix.toEuclideanLin ξᵀ (WithLp.toLp 2 y) := by
        ext i; exact congrFun hxy i
      exact congrArg WithLp.ofLp (hξT_inj h1)
    have hdet0 : ξᵀ.det ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h1 : Matrix.mulVecLin ξᵀ x = 0 := hmul
      exact hx0 (hlin_inj (h1.trans (map_zero (Matrix.mulVecLin ξᵀ)).symm))
    exact Ne.isUnit hdet0
  have hξ_unit : IsUnit ξ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det ξᵀ).mp hξT_unit
  have hP0_eq : ∀ q : Vec3, P q 0 = θ⁻¹ • matAct (ξᵀ)⁻¹ q := by
    intro q
    have hmul := congrArg (matAct (ξᵀ)⁻¹) (hξT_eq q)
    rw [← matAct_mul, Matrix.nonsing_inv_mul ξᵀ ((Matrix.isUnit_iff_isUnit_det ξᵀ).mp hξT_unit),
      matAct_one, matAct_smul_right] at hmul
    exact hmul
  have hφ0_c2 : ContDiff ℝ 2 (fun q : Vec3 ↦ φ q 0) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hQ0_fderiv : ∀ u v : Vec3,
      ⟪fderiv ℝ (fun q : Vec3 ↦ Q q 0) 0 u, v⟫_ℝ =
        ⟪fderiv ℝ (fun q : Vec3 ↦ Q q 0) 0 v, u⟫_ℝ := by
    have hgrad_fd : ∀ u v : Vec3,
        ⟪fderiv ℝ (fun q : Vec3 ↦ Q q 0) 0 u, v⟫_ℝ =
          ρR * fderiv ℝ (fderiv ℝ (fun q : Vec3 ↦ φ q 0)) 0 u v := by
      intro u v
      have hQ_diff : DifferentiableAt ℝ (fun q : Vec3 ↦ Q q 0) 0 := by
        have hsum_fn : (fun q : Vec3 ↦ Q q 0) =
            fun q ↦ ∑ i : Fin 3, (Q q 0 i) • EuclideanSpace.single i (1 : ℝ) := by
          ext q k
          fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
        rw [hsum_fn]
        refine DifferentiableAt.fun_sum fun i _ ↦ ?_
        have hfn : (fun q ↦ Q q 0 i) =
            fun q ↦ ρR * fderiv ℝ (fun q' : Vec3 ↦ φ q' 0) q (EuclideanSpace.single i 1) := by
          ext q
          have h1 : Q q 0 i = ⟪Q q 0, EuclideanSpace.single i 1⟫_ℝ := by
            simp [EuclideanSpace.inner_single_right]
          rw [h1]; dsimp only [Q]; rw [real_inner_smul_left, inner_gradScalar3_left]
        have hcoord : DifferentiableAt ℝ (fun q ↦ Q q 0 i) 0 := by
          rw [hfn]
          exact (((hφ0_c2.fderiv_right (m := 1) (by decide)).clm_apply
            contDiff_const).differentiable (by decide)).differentiableAt.const_mul ρR
        exact hcoord.smul_const (EuclideanSpace.single i (1 : ℝ))
      have hproj : HasFDerivAt (fun q : Vec3 ↦ ⟪Q q 0, v⟫_ℝ)
          ((InnerProductSpace.toDual ℝ Vec3 v).comp (fderiv ℝ (fun q : Vec3 ↦ Q q 0) 0)) 0 := by
        have hfn_dual : (fun q : Vec3 ↦ ⟪Q q 0, v⟫_ℝ) =
            ⇑(InnerProductSpace.toDual ℝ Vec3 v) ∘ fun q : Vec3 ↦ Q q 0 := by
          ext q; exact (real_inner_comm (Q q 0) v).symm
        rw [hfn_dual]
        exact (InnerProductSpace.toDual ℝ Vec3 v).hasFDerivAt.comp 0 hQ_diff.hasFDerivAt
      have hfn : (fun q : Vec3 ↦ ⟪Q q 0, v⟫_ℝ) =
          fun q ↦ ρR * fderiv ℝ (fun q' : Vec3 ↦ φ q' 0) q v := by
        ext q; dsimp only [Q]; rw [real_inner_smul_left, inner_gradScalar3_left]
      have h2 : HasFDerivAt (fun q : Vec3 ↦ ρR * fderiv ℝ (fun q' : Vec3 ↦ φ q' 0) q v)
          (ρR • ((fderiv ℝ (fderiv ℝ (fun q' : Vec3 ↦ φ q' 0)) 0).flip v)) 0 :=
        (qa_hasFDerivAt_fderiv_apply hφ0_c2.contDiffAt v).const_mul ρR
      rw [hfn] at hproj
      have heq := congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L u) (hproj.fderiv.symm.trans h2.fderiv)
      simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using heq
    intro u v
    rw [hgrad_fd u v, hgrad_fd v u,
      ((hφ0_c2.contDiffAt (x := (0 : Vec3))).isSymmSndFDerivAt (by simp)).eq u v]
  have hQ0_lin : (fun q : Vec3 ↦ Q q 0) =
      fun q ↦ (θ⁻¹ • Matrix.toEuclideanLin (ξᵀ)⁻¹).toContinuousLinearMap q := by
    ext q i
    rw [← hPQ0 q, hP0_eq q]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, ← matAct_def]
  have hξinv_symm : (ξᵀ)⁻¹.IsSymm := by
    ext i j
    have hf : fderiv ℝ (fun q : Vec3 ↦ Q q 0) 0 =
        (θ⁻¹ • Matrix.toEuclideanLin (ξᵀ)⁻¹).toContinuousLinearMap := by
      rw [hQ0_lin]; exact ContinuousLinearMap.fderiv _
    have hij := hQ0_fderiv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [hf] at hij
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, ← matAct_def] at hij
    rw [real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right, matAct_apply, matAct_apply] at hij
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_mul, starRingEnd_apply, star_trivial] at hij
    have hcancel := mul_left_cancel₀ (inv_ne_zero hθ0) hij
    rw [Matrix.transpose_apply]
    exact hcancel
  have hξ_symm : ξ.IsSymm := by
    have h1 : (ξᵀ)⁻¹ᵀ = (ξᵀ)⁻¹ := hξinv_symm.eq
    have h2 := congrArg (fun M : Mat3 ↦ M⁻¹) h1
    rw [Matrix.nonsing_inv_nonsing_inv ξᵀ ((Matrix.isUnit_iff_isUnit_det ξᵀ).mp hξT_unit)] at h2
    rw [← Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv ξᵀ ((Matrix.isUnit_iff_isUnit_det ξᵀ).mp hξT_unit)] at h2
    exact Matrix.transpose_inj.mp h2
  have hξ_ns : IsSymmNonSingular ξ :=
    isSymmNonSingular_iff.mpr ⟨hξ_symm,
      ((Matrix.isUnit_iff_isUnit_det ξ).mp hξ_unit).ne_zero⟩
  have hP0_eq' : ∀ q : Vec3, P q 0 = θ⁻¹ • matAct ξ⁻¹ q := by
    intro q; rw [hP0_eq q, hξ_symm.eq]
  let D2φ := fderiv ℝ (fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2)) (0, 0)
  let M_ww : Mat3 := Matrix.of fun i j ↦
    ρR * D2φ (0, EuclideanSpace.single j 1) (0, EuclideanSpace.single i 1)
  let M_wq : Mat3 := Matrix.of fun i j ↦
    ρR * D2φ (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0)
  have hφ_at0 : ContDiffAt ℝ 2 (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (0, 0) := hφ.contDiffAt
  have hD2_symm := hφ_at0.isSymmSndFDerivAt (by simp)
  have hMww_symm : M_ww.IsSymm := by
    ext i j; simp only [M_ww, Matrix.transpose_apply, Matrix.of_apply]; rw [hD2_symm.eq]
  have hP_hasFDeriv : HasFDerivAt (fun w : Vec3 ↦ P 0 w)
      (Matrix.toEuclideanLin M_ww).toContinuousLinearMap 0 := by
    have hsum_fn : (fun w : Vec3 ↦ P 0 w) =
        fun w ↦ ∑ i : Fin 3, (P 0 w i) • EuclideanSpace.single i (1 : ℝ) := by
      ext w k
      fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    have hterm : ∀ i : Fin 3, HasFDerivAt (fun w : Vec3 ↦ P 0 w i)
        ((ρR • ((D2φ.flip (0, EuclideanSpace.single i 1)).comp
          (ContinuousLinearMap.inr ℝ Vec3 Vec3)))) 0 := by
      intro i
      have hfn : (fun w ↦ P 0 w i) =
          fun w ↦ ρR * fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (0, w)
            (0, EuclideanSpace.single i 1) := by
        ext w
        have h1 : P 0 w i = ⟪P 0 w, EuclideanSpace.single i 1⟫_ℝ := by
          simp [EuclideanSpace.inner_single_right]
        rw [h1]; dsimp only [P]; rw [real_inner_smul_left, hPw 0 w (EuclideanSpace.single i 1)]
      rw [hfn]
      exact ((qa_hasFDerivAt_fderiv_apply hφ_at0 (0, EuclideanSpace.single i 1)).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Vec3) (0 : Vec3))).const_mul ρR
    have hsum_d := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
      fun i _ ↦ (hterm i).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [← hsum_fn] at hsum_d
    convert hsum_d using 1
    ext v k
    simp only [LinearMap.coe_toContinuousLinearMap', sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    have hsum_k : (∑ i : Fin 3, (ρR * D2φ (0, v) (0, EuclideanSpace.single i 1)) •
        EuclideanSpace.single i (1 : ℝ)).ofLp k =
        ρR * D2φ (0, v) (0, EuclideanSpace.single k 1) := by
      fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    rw [← matAct_def, matAct_apply, hsum_k]
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext m
      fin_cases m <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    conv_rhs => rw [hv]
    have hpair : ((0 : Vec3), ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ)) =
        ∑ j : Fin 3, v j • ((0 : Vec3), EuclideanSpace.single j (1 : ℝ)) := by
      simp only [Fin.sum_univ_three, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rw [hpair, map_sum]
    simp only [map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, M_ww, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hQ_hasFDeriv : HasFDerivAt (fun w : Vec3 ↦ Q 0 w)
      (Matrix.toEuclideanLin M_wq).toContinuousLinearMap 0 := by
    have hsum_fn : (fun w : Vec3 ↦ Q 0 w) =
        fun w ↦ ∑ i : Fin 3, (Q 0 w i) • EuclideanSpace.single i (1 : ℝ) := by
      ext w k
      fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    have hterm : ∀ i : Fin 3, HasFDerivAt (fun w : Vec3 ↦ Q 0 w i)
        ((ρR • ((D2φ.flip (EuclideanSpace.single i 1, 0)).comp
          (ContinuousLinearMap.inr ℝ Vec3 Vec3)))) 0 := by
      intro i
      have hfn : (fun w ↦ Q 0 w i) =
          fun w ↦ ρR * fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (0, w)
            (EuclideanSpace.single i 1, 0) := by
        ext w
        have h1 : Q 0 w i = ⟪Q 0 w, EuclideanSpace.single i 1⟫_ℝ := by
          simp [EuclideanSpace.inner_single_right]
        rw [h1]; dsimp only [Q]; rw [real_inner_smul_left, hQq 0 w (EuclideanSpace.single i 1)]
      rw [hfn]
      exact ((qa_hasFDerivAt_fderiv_apply hφ_at0 (EuclideanSpace.single i 1, 0)).comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Vec3) (0 : Vec3))).const_mul ρR
    have hsum_d := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
      fun i _ ↦ (hterm i).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [← hsum_fn] at hsum_d
    convert hsum_d using 1
    ext v k
    simp only [LinearMap.coe_toContinuousLinearMap', sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    have hsum_k : (∑ i : Fin 3, (ρR * D2φ (0, v) (EuclideanSpace.single i 1, 0)) •
        EuclideanSpace.single i (1 : ℝ)).ofLp k =
        ρR * D2φ (0, v) (EuclideanSpace.single k 1, 0) := by
      fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    rw [← matAct_def, matAct_apply, hsum_k]
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext m
      fin_cases m <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    conv_rhs => rw [hv]
    have hpair : ((0 : Vec3), ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ)) =
        ∑ j : Fin 3, v j • ((0 : Vec3), EuclideanSpace.single j (1 : ℝ)) := by
      simp only [Fin.sum_univ_three, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rw [hpair, map_sum]
    simp only [map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, M_wq, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hMwq_eq : M_wq = θ⁻¹ • ξ⁻¹ := by
    have hP_q_fd : HasFDerivAt (fun q : Vec3 ↦ P q 0)
        (Matrix.toEuclideanLin (θ⁻¹ • ξ⁻¹)).toContinuousLinearMap 0 := by
      have hfn : (fun q : Vec3 ↦ P q 0) =
          (Matrix.toEuclideanLin (θ⁻¹ • ξ⁻¹)).toContinuousLinearMap := by
        ext q i
        rw [hP0_eq' q]
        simp only [LinearMap.coe_toContinuousLinearMap', ← matAct_def, matAct_smul_left]
      rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _
    have hP_q_proj : ∀ i j : Fin 3,
        (Matrix.toEuclideanLin (θ⁻¹ • ξ⁻¹)).toContinuousLinearMap
          (EuclideanSpace.single i 1) j =
          ρR * D2φ (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1) := by
      intro i j
      have hproj : HasFDerivAt (fun q : Vec3 ↦ P q 0 j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
            (Matrix.toEuclideanLin (θ⁻¹ • ξ⁻¹)).toContinuousLinearMap) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp 0 hP_q_fd
      have hfn : (fun q : Vec3 ↦ P q 0 j) =
          fun q ↦ ρR * fderiv ℝ (fun p : Vec3 × Vec3 ↦ φ p.1 p.2) (q, 0)
            (0, EuclideanSpace.single j 1) := by
        ext q
        have h1 : P q 0 j = ⟪P q 0, EuclideanSpace.single j 1⟫_ℝ := by
          simp [EuclideanSpace.inner_single_right]
        rw [h1]; dsimp only [P]; rw [real_inner_smul_left, hPw q 0 (EuclideanSpace.single j 1)]
      have h2 := (HasFDerivAt.comp (f := fun q : Vec3 ↦ (q, (0 : Vec3))) 0
        (qa_hasFDerivAt_fderiv_apply hφ_at0 (0, EuclideanSpace.single j 1))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Vec3) (0 : Vec3))).const_mul ρR
      rw [hfn] at hproj
      have heq := congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        (hproj.fderiv.symm.trans h2.fderiv)
      simpa [EuclideanSpace.proj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply] using heq
    ext i j
    have h1 := hP_q_proj i j
    rw [LinearMap.coe_toContinuousLinearMap', ← matAct_def, matAct_apply] at h1
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h1
    have hs : (θ⁻¹ • ξ⁻¹) i j = (θ⁻¹ • ξ⁻¹) j i := by
      simpa [Matrix.transpose_apply] using congrFun₂ (hξ_ns.inv.isSymm.smul θ⁻¹).eq j i
    dsimp only [M_wq]
    rw [Matrix.of_apply, hD2_symm.eq]
    dsimp only [D2φ] at h1
    rw [← h1, hs]
  have hEq1_diff : ∀ v : Vec3,
      τ⁻¹ • matAct κᵀ (matAct M_ww v - matAct M_wq v) - matAct ξᵀ (matAct M_ww v) = 0 := by
    intro v
    have hdiff0 : HasFDerivAt (fun w : Vec3 ↦
        τ⁻¹ • matAct κᵀ (P 0 w - Q 0 w) - matAct ξᵀ (P 0 w))
        (τ⁻¹ • ((Matrix.toEuclideanLin κᵀ).toContinuousLinearMap.comp
            ((Matrix.toEuclideanLin M_ww).toContinuousLinearMap -
              (Matrix.toEuclideanLin M_wq).toContinuousLinearMap)) -
          (Matrix.toEuclideanLin ξᵀ).toContinuousLinearMap.comp
            (Matrix.toEuclideanLin M_ww).toContinuousLinearMap) 0 := by
      have hsub := hP_hasFDeriv.sub hQ_hasFDeriv
      have hk := ((qa_hasFDerivAt_matAct κᵀ (P 0 0 - Q 0 0)).comp 0 hsub).const_smul τ⁻¹
      have hx := (qa_hasFDerivAt_matAct ξᵀ (P 0 0)).comp 0 hP_hasFDeriv
      exact hk.sub hx
    have hconst : (fun w : Vec3 ↦ τ⁻¹ • matAct κᵀ (P 0 w - Q 0 w) - matAct ξᵀ (P 0 w)) =
        fun _ ↦ 0 := by
      ext w i
      have h := hEq1 0 w
      dsimp only at h
      rw [smul_zero, add_zero] at h
      rw [h]
    rw [hconst] at hdiff0
    have heq0 := congrArg (fun L : Vec3 →L[ℝ] Vec3 ↦ L v)
      (hdiff0.fderiv.symm.trans (hasFDerivAt_const (0 : Vec3) 0).fderiv)
    simpa [matAct_def] using heq0
  let M : Mat3 := τ⁻¹ • (M_ww - M_wq)
  have hM_symm : M.IsSymm := hMww_symm.sub (hMwq_eq ▸ hξ_ns.inv.isSymm.smul θ⁻¹) |>.smul τ⁻¹
  have hM_eq : (κᵀ - τ • ξ) * M = θ⁻¹ • 1 := by
    have hact : ∀ v : Vec3, matAct ((κᵀ - τ • ξ) * M) v = matAct (θ⁻¹ • 1) v := by
      intro v
      have h1 := congrArg (τ • ·) (hEq1_diff v)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero, hξ_symm.eq] at h1
      have h2 : matAct M_ww v = τ • matAct M v + θ⁻¹ • matAct ξ⁻¹ v := by
        dsimp only [M]
        rw [matAct_smul_left, smul_smul, mul_inv_cancel₀ hτ, one_smul, matAct_sub_left, hMwq_eq,
          matAct_smul_left]
        abel
      have h3 : matAct κᵀ (τ • matAct M v) - τ • matAct ξ (τ • matAct M v + θ⁻¹ • matAct ξ⁻¹ v) =
          0 := by
        have hsub : matAct M_ww v - matAct M_wq v = τ • matAct M v := by
          dsimp only [M]
          rw [matAct_smul_left, smul_smul, mul_inv_cancel₀ hτ, one_smul, matAct_sub_left]
        have h1' := h1
        rw [hsub, h2] at h1'
        exact h1'
      have h4 : τ • matAct ((κᵀ - τ • ξ) * M) v = τ • matAct (θ⁻¹ • 1) v := by
        have hM_act : matAct ((κᵀ - τ • ξ) * M) v =
            matAct κᵀ (matAct M v) - τ • matAct ξ (matAct M v) := by
          rw [matAct_mul, matAct_sub_left, matAct_smul_left τ ξ (matAct M v)]
        rw [hM_act, matAct_smul_left θ⁻¹ (1 : Mat3) v, matAct_one]
        have hξ_id : matAct ξ (θ⁻¹ • matAct ξ⁻¹ v) = θ⁻¹ • v := by
          rw [matAct_smul_right, ← matAct_mul, hξ_ns.mul_inv_cancel, matAct_one]
        rw [matAct_add_right, hξ_id, matAct_smul_right, matAct_smul_right] at h3
        ext i
        have h3i := congrArg (fun u : Vec3 ↦ u.ofLp i) h3
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul] at h3i
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination h3i
      exact smul_right_injective Vec3 hτ h4
    ext i j
    have h := congrArg (fun u : Vec3 ↦ u i) (hact (EuclideanSpace.single j 1))
    rw [matAct_apply, matAct_apply] at h
    simpa [hsingle] using h
  have hM_psd_quad : ∀ v : Vec3, 0 ≤ ⟪v, matAct M v⟫_ℝ := by
    intro v
    let f : ℝ → ℝ := fun s ↦ τ⁻¹ * ⟪P 0 (s • v) - Q 0 (s • v), v⟫_ℝ
    have hf0 : f 0 = 0 := by simp [f, hPQ0 0]
    have hf_deriv : HasDerivAt f (⟪matAct M v, v⟫_ℝ) 0 := by
      have hp : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hPQ_fd : HasFDerivAt (fun w : Vec3 ↦ P 0 w - Q 0 w)
          ((Matrix.toEuclideanLin M_ww).toContinuousLinearMap -
            (Matrix.toEuclideanLin M_wq).toContinuousLinearMap) 0 :=
        hP_hasFDeriv.sub hQ_hasFDeriv
      have hPQ_fd0 : HasFDerivAt (fun w : Vec3 ↦ P 0 w - Q 0 w)
          ((Matrix.toEuclideanLin M_ww).toContinuousLinearMap -
            (Matrix.toEuclideanLin M_wq).toContinuousLinearMap) ((0 : ℝ) • v) := by
        simpa only [zero_smul] using hPQ_fd
      have hc0 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ s • v) 0 hPQ_fd0 hp
      have hc := hc0.inner ℝ (hasDerivAt_const 0 v)
      have hcm := hc.const_mul τ⁻¹
      convert hcm using 1
      · rfl
      · simp only [Function.comp_apply, zero_smul, hPQ0 0, sub_self, inner_zero_right, zero_add,
          one_smul, sub_apply, LinearMap.coe_toContinuousLinearMap']
        rw [← matAct_def M_ww v, ← matAct_def M_wq v]
        dsimp only [M]
        rw [matAct_smul_left, matAct_sub_left, real_inner_smul_left]
    have hslope : Filter.Tendsto (fun s : ℝ ↦ (s - 0)⁻¹ * (f s - f 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪matAct M v, v⟫_ℝ) := by
      have h' := (hasDerivAt_iff_tendsto_slope.mp hf_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))
      convert h' using 1
      ext s
      rw [slope_def_field, sub_zero, div_eq_inv_mul]
    have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (s - 0)⁻¹ * (f s - f 0) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have h2 := hEq2 0 (s • v)
      dsimp only at h2
      rw [real_inner_smul_right] at h2
      have hdiv : 0 ≤ s⁻¹ * (τ⁻¹ * ⟪P 0 (s • v) - Q 0 (s • v), v⟫_ℝ) := by
        have hdiv' := div_nonneg h2 (le_of_lt (sq_pos_of_pos hs))
        have heq : τ⁻¹ * (s * ⟪P 0 (s • v) - Q 0 (s • v), v⟫_ℝ) / s ^ 2 =
            s⁻¹ * (τ⁻¹ * ⟪P 0 (s • v) - Q 0 (s • v), v⟫_ℝ) := by
          field_simp [ne_of_gt hs]
        dsimp only [P, Q] at heq
        rwa [heq] at hdiv'
      simpa only [f, hf0, sub_zero] using hdiv
    rw [real_inner_comm]
    exact ge_of_tendsto hslope hev
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet := congrArg Matrix.det hM_eq
    rw [Matrix.det_mul] at hdet
    have h1 : (θ⁻¹ • (1 : Mat3)).det = (θ⁻¹) ^ 3 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [h1] at hdet
    have hne0 : (θ⁻¹) ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hθ0)
    have hMdet : M.det ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet; exact hne0 hdet.symm
    exact Ne.isUnit hMdet
  have hθM_pd : (θ • M).PosDef := by
    rw [posDef_iff_inner_matAct]
    refine ⟨hM_symm.smul θ, fun v hv ↦ ?_⟩
    rw [matAct_smul_left, real_inner_smul_right]
    have hMv0 : matAct M v ≠ 0 := by
      intro h0
      have h1 := congrArg (matAct M⁻¹) h0
      rw [← matAct_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit),
        matAct_one, matAct_zero_right] at h1
      exact hv h1
    have hMv_sq : 0 < ⟪matAct M v, matAct M v⟫_ℝ := real_inner_self_pos.mpr hMv0
    have hvMv_pos : 0 < ⟪v, matAct M v⟫_ℝ := by
      have hnn := hM_psd_quad v
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have hq : ∀ s : ℝ,
            0 ≤ ⟪matAct M v, matAct M (matAct M v)⟫_ℝ * s ^ 2 +
              (2 * ⟪matAct M v, matAct M v⟫_ℝ) * s + 0 := by
          intro s
          have hm := hM_psd_quad (v + s • matAct M v)
          rw [matAct_add_right, matAct_smul_right, inner_add_left, inner_add_right,
            inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, ← inner_matAct_symm hM_symm v (matAct M v), ← h0] at hm
          linarith
        rcases eq_or_lt_of_le (quad_nonneg_props hq).1 with ha0 | ha_pos
        · have hb0 := ((quad_nonneg_props hq).2.1 ha0.symm).1
          exact absurd (by linarith : ⟪matAct M v, matAct M v⟫_ℝ = 0) (ne_of_gt hMv_sq)
        · have hdisc := (quad_nonneg_props hq).2.2 ha_pos
          exact absurd (by nlinarith : ⟪matAct M v, matAct M v⟫_ℝ = 0) (ne_of_gt hMv_sq)
      · exact hpos
    exact mul_pos hθ hvMv_pos
  have hdiff_inv_pd : ((θ • M)⁻¹).PosDef := posDef_inv hθM_pd
  have hκT_diff_eq : κᵀ - τ • ξ = (θ • M)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [mul_smul_comm, hM_eq, smul_smul, mul_inv_cancel₀ hθ0, one_smul]
  have hκT_diff_pd : (κᵀ - τ • ξ).PosDef := hκT_diff_eq ▸ hdiff_inv_pd
  have hκ_symm : κ.IsSymm := by
    have hsum : κᵀ = (κᵀ - τ • ξ) + τ • ξ := by abel
    have hsym : (κᵀ).IsSymm := by
      rw [hsum]
      exact (posDef_isSymmNonSingular hκT_diff_pd).isSymm.add (hξ_symm.smul τ)
    simpa [Matrix.IsSymm] using hsym.eq.symm
  rw [hκ_symm.eq] at hκT_diff_pd
  exact ⟨hξ_ns, hκT_diff_pd⟩

/-- **Full anisotropic Proposition 5.3 (`\label{qprop}`, `main.tex:1014-1020`)**: for $\tau \neq 0$,
$\rho_{\mathrm{R}} > 0$, and $\theta > 0$, there exists a $C^2$ Helmholtz free energy
$\psi(\mathbf{q}_{\mathrm{R}}, \dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta)$
satisfying the reduced thermodynamic inequality (`\eqref{eq:ine1}`) along all solutions of
Quintanilla's anisotropic rate equation (`\eqref{eq:Q}`) if and only if
$\boldsymbol{\xi} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa} - \tau\boldsymbol{\xi} \in
\mathrm{Sym}^+$. -/
theorem quintanilla_anisotropic_consistency_iff
    {ρR τ θ : ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hτ : τ ≠ 0) (hθ : 0 < θ) :
    (∃ ψ : Vec3 → Vec3 → Vec3 → ℝ,
        ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ ψ p.1 p.2.1 p.2.2) ∧
        ∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
          τ • qR_ddot + qR_dot = -matAct ξ gradθ - matAct κ gradθ_dot →
            ρR * ⟪gradScalar3 (fun q ↦ ψ q qR_dot gradθ) qR, qR_dot⟫_ℝ +
              ρR * ⟪gradScalar3 (fun qd ↦ ψ qR qd gradθ) qR_dot, qR_ddot⟫_ℝ +
              ρR * ⟪gradScalar3 (fun gr ↦ ψ qR qR_dot gr) gradθ, gradθ_dot⟫_ℝ +
              θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      IsSymmNonSingular ξ ∧ (κ - τ • ξ).PosDef := by
  constructor
  · rintro ⟨ψ, hψ, hineq⟩
    obtain ⟨hφ, hEq1, hEq2⟩ := qa_anisotropic_characteristic_reduction hρR hτ hψ hineq
    exact qa_anisotropic_necessary hρR hτ hθ hφ hEq1 hEq2
  · rintro ⟨hξ, hκτξ⟩
    have hψ_c2 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦
        quintanillaAnisotropicFreeEnergy ρR τ (fun _ ↦ 0) ξ κ θ p.1 p.2.1 p.2.2) := by
      have hfn : (fun p : Vec3 × Vec3 × Vec3 ↦
          quintanillaAnisotropicFreeEnergy ρR τ (fun _ ↦ 0) ξ κ θ p.1 p.2.1 p.2.2) =
          fun p ↦ (0 : ℝ) + (2 * ρR * θ)⁻¹ *
            (⟪τ • p.2.1 + matAct κ p.2.2,
                (Matrix.toEuclideanLin (ξ⁻¹ + τ • (κ - τ • ξ)⁻¹)).toContinuousLinearMap
                  (τ • p.2.1 + matAct κ p.2.2)⟫_ℝ +
              ⟪p.1 + (2 : ℝ) • (τ • p.2.1 + matAct κ p.2.2),
                (Matrix.toEuclideanLin ξ⁻¹).toContinuousLinearMap p.1⟫_ℝ) := by
        ext p; simp [quintanillaAnisotropicFreeEnergy_def, matAct_def]
      rw [hfn]
      have hp1 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ p.1) := contDiff_fst
      have hp21 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ p.2.1) :=
        contDiff_fst.comp contDiff_snd
      have hp22 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ p.2.2) :=
        contDiff_snd.comp contDiff_snd
      have hk_cd : ContDiff ℝ 2 (fun x : Vec3 ↦ matAct κ x) := by
        simpa [matAct_def] using (Matrix.toEuclideanLin κ).toContinuousLinearMap.contDiff
      have hw : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦ τ • p.2.1 + matAct κ p.2.2) :=
        (hp21.const_smul τ).add (hk_cd.comp hp22)
      have ht1 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦
          ⟪τ • p.2.1 + matAct κ p.2.2,
            (Matrix.toEuclideanLin (ξ⁻¹ + τ • (κ - τ • ξ)⁻¹)).toContinuousLinearMap
              (τ • p.2.1 + matAct κ p.2.2)⟫_ℝ) :=
        hw.inner ℝ
          ((Matrix.toEuclideanLin (ξ⁻¹ + τ • (κ - τ • ξ)⁻¹)).toContinuousLinearMap.contDiff.comp hw)
      have ht2 : ContDiff ℝ 2 (fun p : Vec3 × Vec3 × Vec3 ↦
          ⟪p.1 + (2 : ℝ) • (τ • p.2.1 + matAct κ p.2.2),
            (Matrix.toEuclideanLin ξ⁻¹).toContinuousLinearMap p.1⟫_ℝ) :=
        (hp1.add (hw.const_smul (2 : ℝ))).inner ℝ
          ((Matrix.toEuclideanLin ξ⁻¹).toContinuousLinearMap.contDiff.comp hp1)
      exact contDiff_const.add (contDiff_const.mul (ht1.add ht2))
    refine ⟨fun q qd g ↦ quintanillaAnisotropicFreeEnergy ρR τ (fun _ ↦ 0) ξ κ θ q qd g, hψ_c2,
      fun qR qR_dot qR_ddot gradθ gradθ_dot hQ ↦ ?_⟩
    obtain ⟨heq, hnn⟩ :=
      (quintanilla_anisotropic_consistency (ψ₀ := fun _ ↦ 0) hρR hθ hξ hκτξ).1
        qR qR_dot qR_ddot gradθ gradθ_dot hQ
    have hprod : 0 ≤ ρR * θ * quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
    linarith

/-- **Non-degenerate anisotropic witness** for `quintanilla_anisotropic_consistency` and
`quintanilla_anisotropic_consistency_iff`: $\boldsymbol{\xi} = \mathrm{diag}(1, 2, 3) \in
\mathrm{Sym}^*$ and $\boldsymbol{\kappa} = \mathrm{diag}(2, 5, 7)$ with $\tau = 1$ satisfy
$\boldsymbol{\kappa} - \tau\boldsymbol{\xi} = \mathrm{diag}(1, 3, 4) \in \mathrm{Sym}^+$. -/
theorem nonvacuity_quintanilla_anisotropic :
    let ξ : Mat3 := Matrix.diagonal ![1, 2, 3]
    let κ : Mat3 := Matrix.diagonal ![2, 5, 7]
    let τ : ℝ := 1
    IsSymmNonSingular ξ ∧ κ.IsSymm ∧ (κ - τ • ξ).PosDef := by
  intro ξ κ τ
  have hξ : ξ.PosDef := posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  have hκ_symm : κ.IsSymm := Matrix.isSymm_diagonal _
  have hdiff_eq : κ - τ • ξ = Matrix.diagonal ![1, 3, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ξ, κ, τ] <;> norm_num
  have hdiff_pd : (κ - τ • ξ).PosDef :=
    hdiff_eq ▸ posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨posDef_isSymmNonSingular hξ, hκ_symm, hdiff_pd⟩

end Papers.arxiv_2312_09892
