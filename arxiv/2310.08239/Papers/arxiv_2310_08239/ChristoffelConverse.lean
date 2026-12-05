/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239v1 (2023), https://arxiv.org/abs/2310.08239, published in Linear Algebra and its
   Applications (2024), DOI: https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright
   (c) 2023–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Papers.arxiv_2310_08239.ChristoffelForward
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.MomentMatrix
public import Papers.arxiv_2310_08239.Section2AndBasis
public import Papers.arxiv_2310_08239.SimplexCase

/-!
# Converse Christoffel Modification

Formalizes the converse Christoffel theory from Section 6.5 of
`main.tex` (`arXiv:2310.08239v1`, lines 1484–1499): converse system
`christoffelConverseSystem`, reflexivity preservation under centrosymmetric `R_n, S_n`, the
printed vs. repaired modifying polynomial (`paperChristoffelLambda` vs.
`repairedChristoffelLambda`), the repaired recursive converse theorem (`[DFPP16, Th. 4.3]`), and
two explicit counterexamples on the uniform two-simplex demonstrating the `S_2` vs. `S_2 + R_2 R_1`
sign/RHS discrepancy and the necessity of `[DFPP16, Th. 4.3]` compatibility conditions.

## Main declarations

* `christoffelConverseSystem`, `christoffelConverseSystem_isMonicPS`,
  `christoffelConverseSystem_isReflexivePS`: converse polynomial system and reflexivity
  preservation.
* `paperChristoffelLambda`, `repairedChristoffelLambda`, `swapVars_paperChristoffelLambda`,
  `swapVars_repairedChristoffelLambda`, `totalDegree_paperChristoffelLambda`: printed and repaired
  modifying polynomials `λ(x, y)`, degree bounds, and reflexivity.
* `christoffel_converse_recursive_functional_eq`, `v_Qtilde2_ortho_Q0_repaired`: repaired recursive
  converse functional identification and degree-`0, 1, 2` Gram blocks.
* `erratum_paperChristoffelLambda_not_ortho`, `erratum_christoffelConverse_unconstrained_not_ops`:
  explicit simplex counterexamples witnessing both Section 6.5 discrepancies.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix

private theorem add_le_totalDegree {p : MvPolynomial (Fin 2) ℝ} {s : Fin 2 →₀ ℕ}
    (hs : p.coeff s ≠ 0) : s 0 + s 1 ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

private theorem mops_ortho_one {v : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsMOPS v P) {d : ℕ}
    (j : Fin (d + 1)) (hd : 1 ≤ d) : v (P d j * P 0 0) = 0 := by
  rw [← gramMatrix_apply, ((isOPS_def v P).mp hP.isOPS).2.2 d 0 (by omega)]; rfl

/-- Converse Christoffel polynomial system `Qtilde_n = Q_n - R_n Q_{n-1} - S_n Q_{n-2}`. -/
noncomputable def christoffelConverseSystem
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) (n : ℕ) :
    Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  Q n - (R n).map MvPolynomial.C *ᵥ prevVec Q n - (S n).map MvPolynomial.C *ᵥ prevPrevVec Q n

/-- Definitional expansion of `christoffelConverseSystem`. -/
theorem christoffelConverseSystem_def (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) (n : ℕ) :
    christoffelConverseSystem Q R S n = Q n - (R n).map MvPolynomial.C *ᵥ prevVec Q n -
      (S n).map MvPolynomial.C *ᵥ prevPrevVec Q n := by rfl

/-- At `n = 0`, `christoffelConverseSystem Q R S 0 = Q 0`. -/
@[simp] theorem christoffelConverseSystem_zero (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) :
    christoffelConverseSystem Q R S 0 = Q 0 := by funext k; simp [christoffelConverseSystem_def]

/-- At `n = 1`, `christoffelConverseSystem Q R S 1 = Q 1 - R_1 Q_0`. -/
@[simp] theorem christoffelConverseSystem_one (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) :
    christoffelConverseSystem Q R S 1 = Q 1 - (R 1).map MvPolynomial.C *ᵥ Q 0 := by
  funext k; simp [christoffelConverseSystem_def]

/-- At `n + 2`, `christoffelConverseSystem Q R S (n + 2) = Q_{n+2} - R_{n+2} Q_{n+1} - S_{n+2} Q_n`.
-/
@[simp] theorem christoffelConverseSystem_add_two
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) (n : ℕ) :
    christoffelConverseSystem Q R S (n + 2) = Q (n + 2) -
      (R (n + 2)).map MvPolynomial.C *ᵥ Q (n + 1) - (S (n + 2)).map MvPolynomial.C *ᵥ Q n := by
  rw [christoffelConverseSystem_def, prevVec_succ, prevPrevVec_add_two]

private theorem mulVec_C_mem_rtd {r d m : ℕ} {V : Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    (hV : ∀ j, (V j).totalDegree ≤ m) (M : Matrix (Fin r) (Fin (d + 1)) ℝ) (i : Fin r) :
    (M.map MvPolynomial.C *ᵥ V) i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul']
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (by rw [MvPolynomial.mem_restrictTotalDegree]; exact hV j)

/-- If `Q` is a monic polynomial system, then `christoffelConverseSystem Q R S` is monic. -/
theorem christoffelConverseSystem_isMonicPS
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMonicPS Q)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) :
    IsMonicPS (christoffelConverseSystem Q R S) := by
  have hQ' := (isMonicPS_def Q).mp hQ; rw [isMonicPS_def]; intro n k
  cases n with
  | zero => rw [christoffelConverseSystem_zero]; exact hQ' 0 k
  | succ m =>
    rw [isMonicBivPoly_iff_sub_mem (Nat.succ_pos m), christoffelConverseSystem_def]
    simp only [Pi.sub_apply]
    rw [show Q (m + 1) k - ((R (m + 1)).map MvPolynomial.C *ᵥ prevVec Q (m + 1)) k -
        ((S (m + 1)).map MvPolynomial.C *ᵥ prevPrevVec Q (m + 1)) k - canonicalBasisVec (m + 1) k =
      (Q (m + 1) k - canonicalBasisVec (m + 1) k) -
        ((R (m + 1)).map MvPolynomial.C *ᵥ prevVec Q (m + 1)) k -
        ((S (m + 1)).map MvPolynomial.C *ᵥ prevPrevVec Q (m + 1)) k by abel]
    refine Submodule.sub_mem _ (Submodule.sub_mem _
      ((isMonicBivPoly_iff_sub_mem (Nat.succ_pos m) k _).mp (hQ' (m + 1) k))
      (by rw [prevVec_succ]; exact mulVec_C_mem_rtd (fun j ↦ (hQ' m j).totalDegree_eq.le) _ k)) ?_
    cases m with
    | zero => simp [Matrix.mulVec, dotProduct]
    | succ l =>
      rw [prevPrevVec_add_two]
      exact mulVec_C_mem_rtd (fun j ↦ by rw [(hQ' l j).totalDegree_eq]; omega) _ k

/-- If `Q` is reflexive and `R_n` (`n ≥ 1`), `S_n` (`n ≥ 2`) are centrosymmetric, then
`christoffelConverseSystem Q R S` is a reflexive polynomial system. -/
theorem christoffelConverseSystem_isReflexivePS
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsReflexivePS Q)
    {R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    {S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ}
    (hR : ∀ n : ℕ, 1 ≤ n → (R n).IsRectCentrosymmetric)
    (hS : ∀ n : ℕ, 2 ≤ n → (S n).IsRectCentrosymmetric) :
    IsReflexivePS (christoffelConverseSystem Q R S) := by
  rw [isReflexivePS_def]; intro n
  have hRn : (R n).rectReverse = R n := match n with
    | 0 => Matrix.ext fun _ j ↦ Fin.elim0 j
    | m + 1 => (Matrix.isRectCentrosymmetric_def _).mp (hR (m + 1) (by omega))
  have hSn : (S n).rectReverse = S n := match n with
    | 0 | 1 => Matrix.ext fun _ j ↦ Fin.elim0 j
    | l + 2 => (Matrix.isRectCentrosymmetric_def _).mp (hS (l + 2) (by omega))
  rw [isReflexivePolyVec_iff]; intro k; rw [christoffelConverseSystem_def]
  simp only [Pi.sub_apply, map_sub,
    ← (isReflexivePolyVec_iff (Q n)).mp ((isReflexivePS_def Q).mp hQ n) k,
    swapVars_mulVec_reverse_of_reflexive (R n) _ (swapVars_prevVec hQ n) k,
    swapVars_mulVec_reverse_of_reflexive (S n) _ (swapVars_prevPrevVec hQ n) k, hRn, hSn]

private theorem gramMatrix_isCentrosymmetric_local {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsReflexivePS Q) (n : ℕ) : (gramMatrix u Q n n).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]; intro i j
  have hQn := (isReflexivePolyVec_iff_swapVars (Q n)).mp ((isReflexivePS_def Q).mp hQ n)
  rw [gramMatrix_apply, gramMatrix_apply, ← hQn i, ← hQn j, ← map_mul,
    (isReflexiveFunctional_iff_swapVars u).mp hu]

private theorem isUnit_det_gramMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) (d : ℕ) :
    IsUnit (gramMatrix u Q d d).det :=
  isUnit_iff_ne_zero.mpr (hQ.posDef_gramMatrix d).det_pos.ne'

/-- Printed converse Christoffel polynomial
`λ(x, y) = S_2^T H_2^{-1} Q_2 + R_1^T H_1^{-1} Q_1 + H_0^{-1} Q_0` (with `M_1 = R_1`). -/
noncomputable def paperChristoffelLambda (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) (S₂ : Matrix (Fin 3) (Fin 1) ℝ) : MvPolynomial (Fin 2) ℝ :=
  (((S₂ᵀ * (gramMatrix u Q 2 2)⁻¹).map MvPolynomial.C *ᵥ Q 2) 0) +
    (((R₁ᵀ * (gramMatrix u Q 1 1)⁻¹).map MvPolynomial.C *ᵥ Q 1) 0) +
    ((((gramMatrix u Q 0 0)⁻¹).map MvPolynomial.C *ᵥ Q 0) 0)

/-- Definitional expansion of `paperChristoffelLambda`. -/
theorem paperChristoffelLambda_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) (S₂ : Matrix (Fin 3) (Fin 1) ℝ) :
    paperChristoffelLambda u Q R₁ S₂ =
      (((S₂ᵀ * (gramMatrix u Q 2 2)⁻¹).map MvPolynomial.C *ᵥ Q 2) 0) +
        (((R₁ᵀ * (gramMatrix u Q 1 1)⁻¹).map MvPolynomial.C *ᵥ Q 1) 0) +
        ((((gramMatrix u Q 0 0)⁻¹).map MvPolynomial.C *ᵥ Q 0) 0) := by rfl

/-- Repaired converse Christoffel polynomial replacing `S_2` by `S_2 + R_2 * R_1`. -/
noncomputable def repairedChristoffelLambda (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) (R₂ : Matrix (Fin 3) (Fin 2) ℝ)
    (S₂ : Matrix (Fin 3) (Fin 1) ℝ) : MvPolynomial (Fin 2) ℝ :=
  paperChristoffelLambda u Q R₁ (S₂ + R₂ * R₁)

/-- Definitional expansion of `repairedChristoffelLambda`. -/
theorem repairedChristoffelLambda_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) (R₂ : Matrix (Fin 3) (Fin 2) ℝ)
    (S₂ : Matrix (Fin 3) (Fin 1) ℝ) :
    repairedChristoffelLambda u Q R₁ R₂ S₂ = paperChristoffelLambda u Q R₁ (S₂ + R₂ * R₁) := by rfl

/-- Reflexivity of `paperChristoffelLambda` and `v = λ u` for centrosymmetric `R_1, S_2`. -/
theorem swapVars_paperChristoffelLambda {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQref : IsReflexivePS Q) {R₁ : Matrix (Fin 2) (Fin 1) ℝ} {S₂ : Matrix (Fin 3) (Fin 1) ℝ}
    (hR₁ : R₁.IsRectCentrosymmetric) (hS₂ : S₂.IsRectCentrosymmetric) :
    swapVars (paperChristoffelLambda u Q R₁ S₂) = paperChristoffelLambda u Q R₁ S₂ ∧
      IsReflexiveFunctional (christoffelFunctional u (paperChristoffelLambda u Q R₁ S₂)) := by
  have hterm : ∀ {d : ℕ} (A : Matrix (Fin 1) (Fin (d + 1)) ℝ), A.IsRectCentrosymmetric →
      swapVars ((A.map MvPolynomial.C *ᵥ Q d) 0) = (A.map MvPolynomial.C *ᵥ Q d) 0 :=
    fun {d} A hA ↦ by
      have hrev : A.rectReverse = A := (Matrix.isRectCentrosymmetric_def A).mp hA
      simpa [show (0 : Fin 1).rev = 0 by rfl, hrev] using swapVars_mulVec_reverse_of_reflexive A
        (Q d) ((isReflexivePolyVec_iff_swapVars (Q d)).mp ((isReflexivePS_def Q).mp hQref d)) 0
  have hswap : swapVars (paperChristoffelLambda u Q R₁ S₂) = paperChristoffelLambda u Q R₁ S₂ := by
    rw [paperChristoffelLambda_def, map_add, map_add,
      hterm _ (hS₂.transpose.mul
        (gramMatrix_isCentrosymmetric_local hu hQref 2).inv.isRectCentrosymmetric),
      hterm _ (hR₁.transpose.mul
        (gramMatrix_isCentrosymmetric_local hu hQref 1).inv.isRectCentrosymmetric),
      hterm _ (gramMatrix_isCentrosymmetric_local hu hQref 0).inv.isRectCentrosymmetric]
  exact ⟨hswap, christoffelFunctional_isReflexive hu hswap⟩

/-- Reflexivity of `repairedChristoffelLambda` and `v = λ u` for centrosymmetric `R_1, R_2, S_2`. -/
theorem swapVars_repairedChristoffelLambda {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQref : IsReflexivePS Q) {R₁ : Matrix (Fin 2) (Fin 1) ℝ} {R₂ : Matrix (Fin 3) (Fin 2) ℝ}
    {S₂ : Matrix (Fin 3) (Fin 1) ℝ} (hR₁ : R₁.IsRectCentrosymmetric)
    (hR₂ : R₂.IsRectCentrosymmetric) (hS₂ : S₂.IsRectCentrosymmetric) :
    swapVars (repairedChristoffelLambda u Q R₁ R₂ S₂) =
        repairedChristoffelLambda u Q R₁ R₂ S₂ ∧
      IsReflexiveFunctional
        (christoffelFunctional u (repairedChristoffelLambda u Q R₁ R₂ S₂)) :=
  swapVars_paperChristoffelLambda hu hQref hR₁ (hS₂.add (hR₂.mul hR₁))

/-- Total degree of `paperChristoffelLambda u Q R₁ K₂` is `≤ 2`, and equals `2` when `K₂ ≠ 0`. -/
theorem totalDegree_paperChristoffelLambda {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) {K₂ : Matrix (Fin 3) (Fin 1) ℝ} :
    (paperChristoffelLambda u Q R₁ K₂).totalDegree ≤ 2 ∧
      (K₂ ≠ 0 → (paperChristoffelLambda u Q R₁ K₂).totalDegree = 2) := by
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hm : ∀ {d m : ℕ}, d ≤ m → ∀ A : Matrix (Fin 1) (Fin (d + 1)) ℝ,
      (A.map MvPolynomial.C *ᵥ Q d) 0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
    fun hdm A ↦ mulVec_C_mem_rtd (fun j ↦ (hQmon _ j).totalDegree_eq.trans_le hdm) A 0
  have hle2 : (paperChristoffelLambda u Q R₁ K₂).totalDegree ≤ 2 := by
    rw [← MvPolynomial.mem_restrictTotalDegree, paperChristoffelLambda_def]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hm le_rfl _) (hm (by omega) _))
      (hm (by omega) _)
  refine ⟨hle2, fun hK₂ ↦ le_antisymm hle2 ?_⟩
  let A₂ : Matrix (Fin 1) (Fin 3) ℝ := K₂ᵀ * (gramMatrix u Q 2 2)⁻¹
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ hK₂ <| Matrix.transpose_inj.mp <| by
    have hmul : A₂ * gramMatrix u Q 2 2 = K₂ᵀ := by
      dsimp only [A₂]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix hQ 2), Matrix.mul_one]
    rw [h0, Matrix.zero_mul] at hmul; exact hmul.symm
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, A₂ 0 j ≠ 0 := by
    by_contra! hall; exact hA₂_ne (Matrix.ext fun i j ↦ by fin_cases i; exact hall j)
  let s₀ := bivExp (2 - j₀.val) j₀.val
  have hlow0 : MvPolynomial.lcoeff ℝ s₀
      ((((R₁ᵀ * (gramMatrix u Q 1 1)⁻¹).map MvPolynomial.C *ᵥ Q 1) 0) +
        (((gramMatrix u Q 0 0)⁻¹).map MvPolynomial.C *ᵥ Q 0) 0) = 0 := by
    rw [MvPolynomial.lcoeff_apply]; by_contra hne
    have hle1 : ((((R₁ᵀ * (gramMatrix u Q 1 1)⁻¹).map MvPolynomial.C *ᵥ Q 1) 0) +
        (((gramMatrix u Q 0 0)⁻¹).map MvPolynomial.C *ᵥ Q 0) 0).totalDegree ≤ 1 := by
      rw [← MvPolynomial.mem_restrictTotalDegree]
      exact Submodule.add_mem _ (hm le_rfl _) (hm (by omega) _)
    have := add_le_totalDegree hne
    simp only [s₀, bivExp_apply_zero, bivExp_apply_one] at this; omega
  have hcoeff : (paperChristoffelLambda u Q R₁ K₂).coeff s₀ = A₂ 0 j₀ := by
    rw [← MvPolynomial.lcoeff_apply, paperChristoffelLambda_def, add_assoc, map_add, hlow0,
      add_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul', map_sum, map_smul,
      MvPolynomial.lcoeff_apply, smul_eq_mul]
    have hq2 : ∀ j : Fin 3, (Q 2 j).coeff s₀ = if j = j₀ then 1 else 0 := fun j ↦ by
      rw [((isMonicBivPoly_def 2 j _).mp (hQmon 2 j)).2 s₀ (by rw [degree_bivExp]; omega),
        canonicalBasisVec_apply, coeff_monomialBiv]
      by_cases hjj : j = j₀
      · subst hjj; simp [s₀]
      · simp [hjj, show bivExp (2 - j.val) j.val ≠ s₀ from
          fun heq ↦ hjj (Fin.ext (bivExp_injective heq).2)]
    simp [hq2, A₂]
  have hdeg := add_le_totalDegree (hcoeff ▸ hj₀)
  simp only [s₀, bivExp_apply_zero, bivExp_apply_one] at hdeg; omega

private theorem u_mul_paperChristoffelLambda {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (R₁ : Matrix (Fin 2) (Fin 1) ℝ) (K₂ : Matrix (Fin 3) (Fin 1) ℝ) :
    let lam := paperChristoffelLambda u Q R₁ K₂
    u (Q 0 0 * lam) = 1 ∧ (∀ i : Fin 2, u (Q 1 i * lam) = R₁ i 0) ∧
      (∀ i : Fin 3, u (Q 2 i * lam) = K₂ i 0) ∧
      ∀ d : ℕ, 3 ≤ d → ∀ i : Fin (d + 1), u (Q d i * lam) = 0 := by
  intro lam
  have hpair (n d : ℕ) (A : Matrix (Fin 1) (Fin (d + 1)) ℝ) (i : Fin (n + 1)) :
      u (Q n i * ((A.map MvPolynomial.C *ᵥ Q d) 0)) = (gramMatrix u Q n d * Aᵀ) i 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul', Finset.mul_sum,
      mul_smul_comm, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      gramMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hoff {n d : ℕ} (hne : n ≠ d) (A : Matrix (Fin 1) (Fin (d + 1)) ℝ) (i : Fin (n + 1)) :
      u (Q n i * ((A.map MvPolynomial.C *ᵥ Q d) 0)) = 0 := by
    rw [hpair, ((isOPS_def u Q).mp hQ.isOPS).2.2 _ _ hne, Matrix.zero_mul, Matrix.zero_apply]
  have hdiag (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin 1) ℝ) (i : Fin (d + 1)) :
      u (Q d i * (((Bᵀ * (gramMatrix u Q d d)⁻¹).map MvPolynomial.C *ᵥ Q d) 0)) = B i 0 := by
    have hp := hQ.posDef_gramMatrix d
    have hs : ((gramMatrix u Q d d)⁻¹)ᵀ = (gramMatrix u Q d d)⁻¹ := by
      rw [← hp.invSqrt_mul_invSqrt, Matrix.transpose_mul, hp.isSymm_invSqrt.eq]
    rw [hpair, Matrix.transpose_mul, Matrix.transpose_transpose, hs, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hQ d), Matrix.one_mul]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun d hd i ↦ ?_⟩
  · have h0 := hdiag 0 1 0
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply_eq] at h0
    simp only [lam, paperChristoffelLambda_def, mul_add, map_add, hoff (by decide : 0 ≠ 2),
      hoff (by decide : 0 ≠ 1), zero_add, h0]
  · simp only [lam, paperChristoffelLambda_def, mul_add, map_add, hoff (by decide : 1 ≠ 2),
      hoff (by decide : 1 ≠ 0), zero_add, add_zero, hdiag]
  · simp only [lam, paperChristoffelLambda_def, mul_add, map_add, hoff (by decide : 2 ≠ 1),
      hoff (by decide : 2 ≠ 0), add_zero, hdiag]
  · simp only [lam, paperChristoffelLambda_def, mul_add, map_add, hoff (by omega : d ≠ 2),
      hoff (by omega : d ≠ 1), hoff (by omega : d ≠ 0), add_zero]

/-- Repaired recursive converse theorem (`[DFPP16, Th. 4.3]`): if `Q` is a MOPS for `u`, `Qtilde`
is a MOPS for `v` with `v 1 = 1`, and `Q_n = Qtilde_n + R_n Qtilde_{n-1} + S_n Qtilde_{n-2}`, then
`v = christoffelFunctional u (paperChristoffelLambda u Q (R 1) (S 2))`. -/
theorem christoffel_converse_recursive_functional_eq
    {u v : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q Qtilde : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS u Q) (hQt : IsMOPS v Qtilde) (hv1 : v 1 = 1)
    {R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    {S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ}
    (hrel : ∀ n : ℕ, Q n = Qtilde n + (R n).map MvPolynomial.C *ᵥ prevVec Qtilde n +
      (S n).map MvPolynomial.C *ᵥ prevPrevVec Qtilde n) :
    v = christoffelFunctional u (paperChristoffelLambda u Q (R 1) (S 2)) := by
  classical
  let lam := paperChristoffelLambda u Q (R 1) (S 2)
  rcases u_mul_paperChristoffelLambda hQ (R 1) (S 2) with ⟨hb0, hb1, hb2, hb_ge⟩
  have hQ0 : Q 0 0 = 1 := (isMonicBivPoly_zero_iff 0 _).mp ((isMonicPS_def Q).mp hQ.isMonicPS 0 0)
  have hQt0 : Qtilde 0 0 = 1 :=
    (isMonicBivPoly_zero_iff 0 _).mp ((isMonicPS_def Qtilde).mp hQt.isMonicPS 0 0)
  have ho : ∀ {m : ℕ}, 1 ≤ m → ∀ j : Fin (m + 1), v (Qtilde m j) = 0 := fun hm j ↦ by
    simpa [hQt0] using mops_ortho_one hQt j hm
  have hagree_Q (d : ℕ) (i : Fin (d + 1)) : v (Q d i) = christoffelFunctional u lam (Q d i) := by
    rw [christoffelFunctional_apply, mul_comm lam]
    match d with
    | 0 => fin_cases i; change v (Q 0 0) = u (Q 0 0 * lam); rw [hb0, hQ0, hv1]
    | 1 =>
      have hi := congrArg v (congrFun (hrel 1) i)
      simp only [prevVec_succ, prevPrevVec_one, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x, Fin.sum_univ_one,
        MvPolynomial.C_mul', map_add, map_smul, smul_eq_mul, ho le_rfl, zero_add, add_zero, hQt0,
        hv1, mul_one] at hi
      exact hi.trans (hb1 i).symm
    | 2 =>
      have hi := congrArg v (congrFun (hrel 2) i)
      simp only [prevVec_succ, prevPrevVec_add_two, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, MvPolynomial.C_mul', map_add, map_sum, map_smul, smul_eq_mul,
        ho (by decide : 1 ≤ 2), ho le_rfl, mul_zero, Finset.sum_const_zero, zero_add] at hi
      rw [Fin.sum_univ_one, hQt0, hv1, mul_one] at hi; exact hi.trans (hb2 i).symm
    | m + 3 =>
      have hi := congrArg v (congrFun (hrel (m + 3)) i)
      simp only [prevVec_succ, prevPrevVec_add_two, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, MvPolynomial.C_mul', map_add, map_sum, map_smul, smul_eq_mul,
        ho (by omega : 1 ≤ m + 3), ho (by omega : 1 ≤ m + 2), ho (by omega : 1 ≤ m + 1),
        mul_zero, Finset.sum_const_zero, add_zero] at hi
      exact hi.trans (hb_ge (m + 3) (by omega) i).symm
  refine LinearMap.ext fun p ↦ ?_
  have hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.totalDegree := by
    rw [MvPolynomial.mem_restrictTotalDegree]
  rw [← hQ.isOPS.span_eq_restrictTotalDegree p.totalDegree] at hp
  suffices h : ∀ x ∈ Submodule.span ℝ (Set.range (fun idx : (d : Fin (p.totalDegree + 1)) ×
      Fin (d.val + 1) ↦ Q idx.1.val idx.2)), v x = christoffelFunctional u lam x from h p hp
  intro x hx; induction hx using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨⟨d, i⟩, rfl⟩; exact hagree_Q d.val i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | smul _ _ _ hq => rw [map_smul, map_smul, hq]

private theorem gramMatrix_converse_col_zero {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) (K₂ : Matrix (Fin 3) (Fin 1) ℝ) :
    let v := christoffelFunctional u (paperChristoffelLambda u Q (R 1) K₂)
    let Qt := christoffelConverseSystem Q R S
    gramMatrix v Qt 0 0 = 1 ∧ gramMatrix v Qt 1 0 = 0 ∧
      gramMatrix v Qt 2 0 = K₂ - R 2 * R 1 - S 2 := by
  intro v Qt
  rcases u_mul_paperChristoffelLambda hQ (R 1) K₂ with ⟨hb0, hb1, hb2, _⟩
  have hQ0 : Q 0 0 = 1 := (isMonicBivPoly_zero_iff 0 _).mp ((isMonicPS_def Q).mp hQ.isMonicPS 0 0)
  have hv_apply : ∀ {d : ℕ} (i : Fin (d + 1)),
      v (Q d i * Qt 0 0) = u (Q d i * paperChristoffelLambda u Q (R 1) K₂) := fun i ↦ by
    dsimp only [v, Qt]
    rw [christoffelFunctional_apply, christoffelConverseSystem_zero, hQ0, mul_one, mul_comm]
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · fin_cases i; fin_cases j; rw [gramMatrix_apply, Matrix.one_apply_eq]
    change v (christoffelConverseSystem Q R S 0 0 * Qt 0 0) = 1
    rw [christoffelConverseSystem_zero, hv_apply, hb0]
  · fin_cases j; rw [gramMatrix_apply, Matrix.zero_apply]
    change v (christoffelConverseSystem Q R S 1 i * Qt 0 0) = 0
    rw [christoffelConverseSystem_one]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_one,
      MvPolynomial.C_mul', sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul, hv_apply,
      hb1 i, hb0, mul_one, sub_self]
  · fin_cases j; rw [gramMatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    change v (christoffelConverseSystem Q R S 2 i * Qt 0 0) = _
    rw [christoffelConverseSystem_add_two]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul',
      sub_mul, Finset.sum_mul, smul_mul_assoc, map_sub, map_sum, map_smul, smul_eq_mul, hv_apply,
      hb2 i, hb1]
    rw [Fin.sum_univ_one, hb0, mul_one]; rfl

/-- Degree-`0, 1, 2` Gram blocks against `Qtilde_0 = (1)` for `christoffelConverseSystem Q R S`:
`repairedChristoffelLambda` yields `gramMatrix v Qtilde 2 0 = 0`, whereas `paperChristoffelLambda`
leaves the residual `-(R 2 * R 1)`. -/
theorem v_Qtilde2_ortho_Q0_repaired {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
    (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ) :
    let Qt := christoffelConverseSystem Q R S
    let v_rep := christoffelFunctional u (repairedChristoffelLambda u Q (R 1) (R 2) (S 2))
    let v_pap := christoffelFunctional u (paperChristoffelLambda u Q (R 1) (S 2))
    gramMatrix v_rep Qt 0 0 = 1 ∧ gramMatrix v_rep Qt 1 0 = 0 ∧
      gramMatrix v_rep Qt 2 0 = 0 ∧ gramMatrix v_pap Qt 2 0 = -(R 2 * R 1) := by
  intro Qt v_rep v_pap
  rcases gramMatrix_converse_col_zero hQ R S (S 2 + R 2 * R 1) with ⟨hr0, hr1, hr2⟩
  rcases gramMatrix_converse_col_zero hQ R S (S 2) with ⟨_, _, hp2⟩
  exact ⟨hr0, hr1, by simpa [v_rep, repairedChristoffelLambda_def, sub_eq_zero] using hr2,
    by rw [hp2]; abel⟩

private theorem biv_varX : varX = monomialBiv 1 0 := by simp [monomialBiv_def]
private theorem biv_varY : varY = monomialBiv 0 1 := by simp [monomialBiv_def]
private theorem biv_mon_pow (a b n : ℕ) :
    monomialBiv a b ^ n = monomialBiv (a * n) (b * n) := by
  simp [monomialBiv_def, mul_pow, ← pow_mul]
private theorem biv_mon_mul_C (a b : ℕ) (r : ℝ) :
    monomialBiv a b * MvPolynomial.C r = MvPolynomial.C r * monomialBiv a b := mul_comm _ _
private theorem biv_mon_mul_C_mul (a b : ℕ) (r : ℝ) (q : MvPolynomial (Fin 2) ℝ) :
    monomialBiv a b * (MvPolynomial.C r * q) = MvPolynomial.C r * (monomialBiv a b * q) := by ring
private theorem biv_C_mul_C (r s : ℝ) :
    (MvPolynomial.C r : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C s = MvPolynomial.C (r * s) :=
  (map_mul MvPolynomial.C r s).symm
private theorem biv_C_mul_C_mul (r s : ℝ) (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.C r * (MvPolynomial.C s * q) = MvPolynomial.C (r * s) * q := by
  rw [← mul_assoc, biv_C_mul_C]
private theorem lin_C_mul (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (r : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : u (MvPolynomial.C r * p) = r * u p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
private theorem lin_C (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (r : ℝ) :
    u (MvPolynomial.C r) = r * u (monomialBiv 0 0) := by
  rw [← mul_one (MvPolynomial.C r), ← monomialBiv_zero_zero, lin_C_mul]

private theorem hneg_unif : (-1 : ℝ) < 0 := by norm_num
private noncomputable def unifU : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  simplexFunctional hneg_unif hneg_unif
private noncomputable def unifQ : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  detConstructedPoly unifU

private theorem unifSimplex_props :
    IsPosDefFunctional unifU ∧ IsReflexiveFunctional unifU ∧ IsMOPS unifU unifQ ∧
      IsReflexivePS unifQ ∧ unifQ 0 = simplexV0 ∧ unifQ 1 = simplexV1 0 0 ∧
      unifQ 2 = simplexV2 0 0 := by
  have hpos := simplexFunctional_isPosDef hneg_unif hneg_unif
  have href := simplexFunctional_isReflexive hneg_unif hneg_unif
  have hQ := prop_construction_of_pol hpos
  exact ⟨hpos, href, hQ, isReflexivePS_detConstructedPoly href,
    by funext k; fin_cases k; simp [unifQ],
    (hQ.eq_of_monic_ortho_lt (simplexV1_isMonic 0 0) fun _ _ hp ↦
      simplexV1_ortho_lt_deg hneg_unif hneg_unif _ hp).symm,
    (hQ.eq_of_monic_ortho_lt (simplexV2_isMonic 0 0) fun _ _ hp ↦
      simplexV2_ortho_lt_deg hneg_unif hneg_unif _ hp).symm⟩

private noncomputable def unifMom : ℕ → ℕ → ℝ
  | 0, 0 => 1/2 | 1, 0 | 0, 1 => 1/6 | 2, 0 | 0, 2 => 1/12 | 1, 1 => 1/24
  | 3, 0 | 0, 3 => 1/20 | 2, 1 | 1, 2 => 1/60 | 4, 0 | 0, 4 => 1/30 | 3, 1 | 1, 3 => 1/120
  | 2, 2 => 1/180 | 5, 0 | 0, 5 => 1/42 | 4, 1 | 1, 4 => 1/210 | 3, 2 | 2, 3 => 1/420 | _, _ => 0

private theorem unifU_monomial {m n : ℕ} (hmn : m + n ≤ 5) :
    unifU (monomialBiv m n) = unifMom m n := by
  have href :=
    (isReflexiveFunctional_def unifU).mp (simplexFunctional_isReflexive hneg_unif hneg_unif)
  have hl : ∀ x y : ℕ, unifU (monomialBiv (x + 1) y) =
      ((x : ℝ) + 1) / (x + y + 3) * unifU (monomialBiv x y) := fun x y ↦ by
    rw [unifU, simplexMoment_succ_left hneg_unif hneg_unif, zero_add]; congr 1; ring
  have h00 : unifU (monomialBiv 0 0) = 1 / 2 := by
    rw [unifU, simplexFunctional_def, simplexMoment_eq_beta hneg_unif hneg_unif 0 0,
      show (0 : ℝ) + (0 : ℕ) + 1 = 1 by norm_num, show (0 : ℝ) + 0 + (0 : ℕ) + 2 = 2 by norm_num,
      show (0 : ℝ) + 1 = 1 by norm_num, ProbabilityTheory.beta_one_left (by norm_num),
      ProbabilityTheory.beta_one_left (by norm_num)]
    norm_num
  have h10 : unifU (monomialBiv 1 0) = 1 / 6 := by rw [hl 0 0, h00]; norm_num
  have h20 : unifU (monomialBiv 2 0) = 1 / 12 := by rw [hl 1 0, h10]; norm_num
  have h11 : unifU (monomialBiv 1 1) = 1 / 24 := by rw [hl 0 1, href 0 1, h10]; norm_num
  have h30 : unifU (monomialBiv 3 0) = 1 / 20 := by rw [hl 2 0, h20]; norm_num
  have h21 : unifU (monomialBiv 2 1) = 1 / 60 := by rw [hl 1 1, h11]; norm_num
  have h40 : unifU (monomialBiv 4 0) = 1 / 30 := by rw [hl 3 0, h30]; norm_num
  have h31 : unifU (monomialBiv 3 1) = 1 / 120 := by rw [hl 2 1, h21]; norm_num
  have h22 : unifU (monomialBiv 2 2) = 1 / 180 := by rw [hl 1 2, href 1 2, h21]; norm_num
  have h50 : unifU (monomialBiv 5 0) = 1 / 42 := by rw [hl 4 0, h40]; norm_num
  have h41 : unifU (monomialBiv 4 1) = 1 / 210 := by rw [hl 3 1, h31]; norm_num
  have h32 : unifU (monomialBiv 3 2) = 1 / 420 := by rw [hl 2 2, h22]; norm_num
  have hm5 : m ≤ 5 := by omega
  have hn5 : n ≤ 5 := by omega
  interval_cases m <;> interval_cases n <;> try omega
  all_goals simp only [unifMom]; first | assumption | rwa [href]

private theorem unifSimplex_evals :
    let lam := christoffelQuadPoly 3 0 0 1
    let lam0 := christoffelQuadPoly 1 0 (-4 / 5) (11 / 5)
    let qt10 := varX - MvPolynomial.C (11 / 30)
    let s1 := qt10 + (varY - MvPolynomial.C (11 / 30))
    unifU (lam * 1) = 1 ∧ unifU (lam * simplexV1 0 0 0) = 1 / 30 ∧
    unifU (lam * simplexV2 0 0 0) = 1 / 150 ∧ unifU (lam * (simplexV2 0 0 0 * s1)) = 2 / 1125 ∧
    unifU (lam * (qt10 * s1)) = 41 / 1800 ∧ unifU (lam0 * 1) = 1 ∧
    (∀ i : Fin 2, unifU (lam0 * simplexV1 0 0 i) = 0) ∧
    unifU (lam0 * simplexV2 0 0 0) = 1 / 450 ∧ unifU (lam0 * simplexV2 0 0 1) = -1 / 600 ∧
    unifU (lam0 * simplexV2 0 0 2) = 1 / 450 ∧
    unifU (lam0 * ((simplexV2 0 0 0 - MvPolynomial.C (1 / 450)) * simplexV1 0 0 0)) ≠ 0 := by
  have hm := @unifU_monomial
  have hv10 : simplexV1 0 0 0 = varX - MvPolynomial.C (1 / 3) := by simp [simplexV1_def]
  have hv11 : simplexV1 0 0 1 = varY - MvPolynomial.C (1 / 3) := by simp [simplexV1_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (fin_cases i <;> [change unifU (_ * simplexV1 0 0 0) = 0;
      change unifU (_ * simplexV1 0 0 1) = 0])
    all_goals
      simp only [christoffelQuadPoly_def, hv10, hv11, simplexV2_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
        mul_assoc, biv_varX, biv_varY, biv_mon_pow, biv_mon_mul_C, biv_mon_mul_C_mul, biv_C_mul_C,
        biv_C_mul_C_mul, monomialBiv_mul_monomialBiv, map_add, map_neg, lin_C_mul, lin_C, mul_one,
        one_mul]
      simp (discharger := decide) only [hm, unifMom]; norm_num

private theorem lambda_unique_of_moments {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu_pos : IsPosDefFunctional u) {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS u Q) {l₁ l₂ : MvPolynomial (Fin 2) ℝ} (hl₁ : l₁.totalDegree ≤ 2)
    (hl₂ : l₂.totalDegree ≤ 2) (h0 : u (Q 0 0 * l₁) = u (Q 0 0 * l₂))
    (h1 : ∀ i : Fin 2, u (Q 1 i * l₁) = u (Q 1 i * l₂))
    (h2 : ∀ i : Fin 3, u (Q 2 i * l₁) = u (Q 2 i * l₂)) : l₁ = l₂ := by
  have hmem : l₁ - l₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    Submodule.sub_mem _ (by rwa [MvPolynomial.mem_restrictTotalDegree])
      (by rwa [MvPolynomial.mem_restrictTotalDegree])
  rw [← hQ.isOPS.span_eq_restrictTotalDegree 2] at hmem
  by_contra hne
  have hzero : ∀ x ∈ Submodule.span ℝ (Set.range (fun idx : (d : Fin 3) × Fin (d.val + 1) ↦
      Q idx.1.val idx.2)), u (x * (l₁ - l₂)) = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨⟨⟨d, hd⟩, i⟩, rfl⟩
      rw [mul_sub, map_sub, sub_eq_zero]
      match d with | 0 => fin_cases i; exact h0 | 1 => exact h1 i | 2 => exact h2 i
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
  exact ((isPosDefFunctional_def u).mp hu_pos _ (sub_ne_zero.mpr hne)).ne' (hzero _ hmem)

private theorem christoffel_posDef_quad {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) {a c d : ℝ} (ha : 0 < a) (hd : c ^ 2 / (2 * a) < d) :
    IsPosDefFunctional (christoffelFunctional u (christoffelQuadPoly a 0 c d)) := by
  let r := c / (2 * a); let e := d - c ^ 2 / (2 * a)
  have heq : christoffelQuadPoly a 0 c d = MvPolynomial.C a * ((varX + MvPolynomial.C r) ^ 2 +
      (varY + MvPolynomial.C r) ^ 2) + MvPolynomial.C e := by
    have hc : 2 * MvPolynomial.C a * MvPolynomial.C r =
        (MvPolynomial.C c : MvPolynomial (Fin 2) ℝ) := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 2)) 2, ← map_mul, ← map_mul]
      exact congrArg MvPolynomial.C (by dsimp [r]; field_simp)
    have hd' : 2 * MvPolynomial.C a * MvPolynomial.C r ^ 2 + MvPolynomial.C e =
        (MvPolynomial.C d : MvPolynomial (Fin 2) ℝ) := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 2)) 2, ← map_pow, ← map_mul, ← map_mul, ← map_add]
      exact congrArg MvPolynomial.C (by dsimp [r, e]; field_simp; ring)
    rw [christoffelQuadPoly_def, ← hc, ← hd']; simp only [map_zero, zero_mul, add_zero]; ring
  have hu_nn : ∀ q, 0 ≤ u (q * q) := fun q ↦
    if hq : q = 0 then by subst hq; simp else ((isPosDefFunctional_def _).mp hu q hq).le
  rw [heq, isPosDefFunctional_def]; intro p hp
  rw [christoffelFunctional_apply, show (MvPolynomial.C a * ((varX + MvPolynomial.C r) ^ 2 +
      (varY + MvPolynomial.C r) ^ 2) + MvPolynomial.C e) * (p * p) =
      a • (((varX + MvPolynomial.C r) * p) * ((varX + MvPolynomial.C r) * p) +
        ((varY + MvPolynomial.C r) * p) * ((varY + MvPolynomial.C r) * p)) + e • (p * p) by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring,
    map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]
  linarith [mul_nonneg ha.le (add_nonneg (hu_nn ((varX + MvPolynomial.C r) * p))
    (hu_nn ((varY + MvPolynomial.C r) * p))),
    mul_pos (sub_pos.mpr hd) ((isPosDefFunctional_def _).mp hu p hp)]

/-- Erratum counterexample 1 (`S_2` vs `S_2 + R_2 * R_1` in `λ(x, y)`): on `simplexSet`, there
exist centrosymmetric `R_n, S_n` with `S_2 ≠ 0` such that `repairedChristoffelLambda` yields a
positive-definite functional whose MOPS agrees with `christoffelConverseSystem Q R S` through
degree `2`, whereas `paperChristoffelLambda` gives `gramMatrix v_pap Qtilde 2 0 ≠ 0`. -/
theorem erratum_paperChristoffelLambda_not_ortho :
    ∃ (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
      (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
      (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
      (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ),
      IsPosDefFunctional u ∧ IsReflexiveFunctional u ∧ IsMOPS u Q ∧ IsReflexivePS Q ∧
      (∀ n ≥ 1, (R n).IsRectCentrosymmetric) ∧ (∀ n ≥ 2, (S n).IsRectCentrosymmetric) ∧ S 2 ≠ 0 ∧
      (let Qt := christoffelConverseSystem Q R S
       let v_rep := christoffelFunctional u (repairedChristoffelLambda u Q (R 1) (R 2) (S 2))
       let v_pap := christoffelFunctional u (paperChristoffelLambda u Q (R 1) (S 2))
       IsPosDefFunctional v_rep ∧
         (∀ d : Fin 3, Qt d.val = detConstructedPoly v_rep d.val) ∧
         gramMatrix v_pap Qt 2 0 ≠ 0 ∧ ¬ IsOPS v_pap Qt) := by
  classical
  rcases unifSimplex_props with ⟨hu_pos, hu_ref, hQ, hQref, _, hQ1_eq, hQ2_eq⟩
  rcases unifSimplex_evals with ⟨hv1, hRf1_val, hSf2_val, hlhs_val, hrhs_val, _⟩
  let lam := christoffelQuadPoly 3 0 0 1
  let v := christoffelFunctional unifU lam
  have hv_pos : IsPosDefFunctional v :=
    christoffel_posDef_quad hu_pos (by norm_num) (by norm_num)
  have hv_ref : IsReflexiveFunctional v := christoffelFunctional_quad_isReflexive hu_ref 3 0 0 1
  let Qt_true := detConstructedPoly v
  have hQt_true := prop_construction_of_pol hv_pos
  have hQt_true_ref := isReflexivePS_detConstructedPoly hv_ref
  obtain ⟨⟨Rf, Sf⟩, hRSf, _⟩ := christoffel_forward_expansion
    (totalDegree_christoffelQuadPoly_le_two 3 0 0 1) hQ hQt_true
  have hCS_f : ∀ n, (Rf n).IsRectCentrosymmetric ∧ (Sf n).IsRectCentrosymmetric :=
    fun n ↦ christoffel_Rn_Sn_isCentrosymmetric hQt_true.isOPS hQref hQt_true_ref (hRSf n)
  have hlam_rec := christoffel_converse_recursive_functional_eq hQ hQt_true
    (by simpa only [v, lam, christoffelFunctional_apply] using hv1) hRSf
  have hlam_eq : paperChristoffelLambda unifU unifQ (Rf 1) (Sf 2) = lam := by
    by_contra hne
    have h0 := LinearMap.congr_fun hlam_rec (lam - paperChristoffelLambda unifU unifQ (Rf 1) (Sf 2))
    rw [christoffelFunctional_apply, christoffelFunctional_apply, ← sub_eq_zero, ← map_sub,
      ← sub_mul] at h0
    exact ((isPosDefFunctional_def _).mp hu_pos _ (sub_ne_zero.mpr (Ne.symm hne))).ne' h0
  have hRf1_0 : Rf 1 0 0 = 1 / 30 := by
    rw [← (u_mul_paperChristoffelLambda hQ (Rf 1) (Sf 2)).2.1 0, hlam_eq, hQ1_eq, mul_comm]
    exact hRf1_val
  have hRf1_1 : Rf 1 1 0 = 1 / 30 := by
    rw [← (Matrix.isRectCentrosymmetric_iff_apply (Rf 1)).mp (hCS_f 1).1 1 0]; exact hRf1_0
  have hSf2_0 : Sf 2 0 0 = 1 / 150 := by
    rw [← (u_mul_paperChristoffelLambda hQ (Rf 1) (Sf 2)).2.2.1 0, hlam_eq, hQ2_eq, mul_comm]
    exact hSf2_val
  have hQt0_1 : Qt_true 0 0 = 1 := by simp [Qt_true]
  have hQt1_eq : Qt_true 1 0 = varX - MvPolynomial.C (11 / 30) ∧
      Qt_true 1 1 = varY - MvPolynomial.C (11 / 30) := by
    have hv1' : simplexV1 0 0 0 = varX - MvPolynomial.C (1 / 3) ∧
        simplexV1 0 0 1 = varY - MvPolynomial.C (1 / 3) := by simp [simplexV1_def]
    have hC : (MvPolynomial.C (1 / 3 : ℝ) : MvPolynomial (Fin 2) ℝ) + MvPolynomial.C (1 / 30) =
        MvPolynomial.C (11 / 30) := by rw [← map_add]; norm_num
    have h0 := congrFun (hRSf 1) 0; have h1 := congrFun (hRSf 1) 1
    simp only [prevVec_succ, prevPrevVec_one, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Fin.sum_univ_one, hRf1_0, hRf1_1, hQ1_eq, hv1'.1, hv1'.2,
      Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x, add_zero] at h0 h1
    change varX - MvPolynomial.C (1 / 3) = Qt_true 1 0 + MvPolynomial.C (1 / 30) * Qt_true 0 0 at h0
    change varY - MvPolynomial.C (1 / 3) = Qt_true 1 1 + MvPolynomial.C (1 / 30) * Qt_true 0 0 at h1
    rw [hQt0_1, mul_one] at h0 h1
    exact ⟨by rw [eq_sub_of_add_eq h0.symm, sub_sub, hC],
      by rw [eq_sub_of_add_eq h1.symm, sub_sub, hC]⟩
  have hRf2_mul_Rf1_0 : (Rf 2 * Rf 1) 0 0 = 8 / 3075 := by
    let s₁ := Qt_true 1 0 + Qt_true 1 1
    have hpair := congrArg (fun p ↦ v (p * s₁)) (congrFun (hRSf 2) 0)
    have hg (d : ℕ) (hd : d ≠ 1) (r : Fin (d + 1)) (j : Fin 2) :
        v (Qt_true d r * Qt_true 1 j) = 0 := by
      rw [← gramMatrix_apply, ((isOPS_def v Qt_true).mp hQt_true.isOPS).2.2 d 1 hd]; rfl
    have hsw := (isReflexivePolyVec_iff_swapVars _).mp ((isReflexivePS_def _).mp hQt_true_ref 1)
    have hsym : v (Qt_true 1 1 * s₁) = v (Qt_true 1 0 * s₁) := by
      have hs1_sw : swapVars s₁ = s₁ := by
        dsimp [s₁]; rw [map_add, hsw 0, hsw 1]; exact add_comm (Qt_true 1 1) (Qt_true 1 0)
      rw [← (isReflexiveFunctional_iff_swapVars v).mp hv_ref (Qt_true 1 0 * s₁),
        map_mul swapVars, show swapVars (Qt_true 1 0) = Qt_true 1 1 from hsw 0, hs1_sw]
    simp only [prevVec_succ, prevPrevVec_add_two, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, MvPolynomial.C_mul', add_mul, Finset.sum_mul, smul_mul_assoc, map_add,
      map_sum, map_smul, smul_eq_mul, Fin.sum_univ_two] at hpair
    change v (unifQ 2 0 * s₁) = v (Qt_true 2 0 * (Qt_true 1 0 + Qt_true 1 1)) +
      (Rf 2 0 0 * v (Qt_true 1 0 * s₁) + Rf 2 0 1 * v (Qt_true 1 1 * s₁)) +
      ∑ x : Fin 1, Sf 2 0 x * v (Qt_true 0 x * (Qt_true 1 0 + Qt_true 1 1)) at hpair
    simp only [mul_add, map_add, hg 2 (by decide), hg 0 (by decide), add_zero, zero_add, mul_zero,
      Finset.sum_const_zero, hsym] at hpair
    have hL : v (unifQ 2 0 * s₁) = 2 / 1125 := by
      dsimp only [v, s₁]; rw [christoffelFunctional_apply, hQ2_eq, hQt1_eq.1, hQt1_eq.2, hlhs_val]
    have hR : v (Qt_true 1 0 * s₁) = 41 / 1800 := by
      dsimp only [v, s₁]; rw [christoffelFunctional_apply, hQt1_eq.1, hQt1_eq.2, hrhs_val]
    rw [hL, hR] at hpair; rw [Matrix.mul_apply, Fin.sum_univ_two, hRf1_0, hRf1_1]; linarith
  let Sc : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ :=
    fun n ↦ if h : n = 2 then h ▸ (Sf 2 - Rf 2 * Rf 1) else Sf n
  have hSc2 : Sc 2 = Sf 2 - Rf 2 * Rf 1 := by simp [Sc]
  have hSc_cs : ∀ n ≥ 2, (Sc n).IsRectCentrosymmetric := fun n _ ↦ by
    by_cases h2 : n = 2
    · subst h2; rw [hSc2]; exact (hCS_f 2).2.sub ((hCS_f 2).1.mul (hCS_f 1).1)
    · simp [Sc, h2, (hCS_f n).2]
  have hSc2_ne : Sc 2 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hSc2, Matrix.sub_apply, hSf2_0, hRf2_mul_Rf1_0] at h00; norm_num at h00
  have hrep_eq : repairedChristoffelLambda unifU unifQ (Rf 1) (Rf 2) (Sc 2) = lam := by
    rw [repairedChristoffelLambda_def, hSc2, sub_add_cancel, hlam_eq]
  have hQ0t : Qt_true 0 = unifQ 0 := by funext k; fin_cases k; simp [unifQ, Qt_true]
  refine ⟨unifU, unifQ, Rf, Sc, hu_pos, hu_ref, hQ, hQref, fun n _ ↦ (hCS_f n).1, hSc_cs,
    hSc2_ne, ?_⟩
  rcases v_Qtilde2_ortho_Q0_repaired hQ Rf Sc with ⟨_, _, _, hp2⟩
  have hgm_ne : gramMatrix (christoffelFunctional unifU
      (paperChristoffelLambda unifU unifQ (Rf 1) (Sc 2)))
      (christoffelConverseSystem unifQ Rf Sc) 2 0 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hp2, Matrix.neg_apply, Matrix.zero_apply, hRf2_mul_Rf1_0] at h00; norm_num at h00
  refine ⟨by rwa [hrep_eq], fun d ↦ ?_, hgm_ne,
    fun hops ↦ hgm_ne (((isOPS_def _ _).mp hops).2.2 2 0 (by decide))⟩
  rw [hrep_eq]
  have h1 := hRSf 1
  change unifQ 1 = Qt_true 1 + (Rf 1).map MvPolynomial.C *ᵥ prevVec Qt_true 1 +
    (Sf 1).map MvPolynomial.C *ᵥ prevPrevVec Qt_true 1 at h1
  rw [prevVec_succ, show (Sf 1).map MvPolynomial.C *ᵥ prevPrevVec Qt_true 1 = 0 by
    funext _; simp [Matrix.mulVec, dotProduct], add_zero, hQ0t] at h1
  fin_cases d
  · exact (christoffelConverseSystem_zero unifQ Rf Sc).trans hQ0t.symm
  · change christoffelConverseSystem unifQ Rf Sc 1 = Qt_true 1
    rw [christoffelConverseSystem_one, h1, add_sub_cancel_right]
  · have h2 := hRSf 2
    change unifQ 2 = Qt_true 2 + (Rf 2).map MvPolynomial.C *ᵥ prevVec Qt_true 2 +
      (Sf 2).map MvPolynomial.C *ᵥ prevPrevVec Qt_true 2 at h2
    rw [prevVec_succ, prevPrevVec_add_two, hQ0t] at h2
    have hmap_sub : (Sf 2 - Rf 2 * Rf 1).map (MvPolynomial.C (σ := Fin 2)) =
        (Sf 2).map MvPolynomial.C - (Rf 2).map MvPolynomial.C * (Rf 1).map MvPolynomial.C := by
      ext i j; simp [Matrix.mul_apply]
    change christoffelConverseSystem unifQ Rf Sc 2 = Qt_true 2
    rw [christoffelConverseSystem_add_two, hSc2, h2, h1, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hmap_sub, Matrix.sub_mulVec]; abel

/-- Erratum counterexample 2 (missing compatibility conditions on `{R_n, S_n}`): even with
`R_n = 0` for all `n` (so `paperChristoffelLambda = repairedChristoffelLambda` and `v = λ u` is
positive definite and reflexive) and centrosymmetric `S_2 ≠ 0`, `christoffelConverseSystem Q R S`
need not be an OPS for `v` (`gramMatrix v Qtilde 2 1 ≠ 0`). -/
theorem erratum_christoffelConverse_unconstrained_not_ops :
    ∃ (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
      (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
      (R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ)
      (S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ),
      IsPosDefFunctional u ∧ IsReflexiveFunctional u ∧ IsMOPS u Q ∧ IsReflexivePS Q ∧
      (∀ n, R n = 0) ∧ (∀ n ≥ 2, (S n).IsRectCentrosymmetric) ∧ S 2 ≠ 0 ∧
      (let lam := paperChristoffelLambda u Q (R 1) (S 2)
       let v := christoffelFunctional u lam
       let Qt := christoffelConverseSystem Q R S
       repairedChristoffelLambda u Q (R 1) (R 2) (S 2) = lam ∧
         IsPosDefFunctional v ∧ IsReflexiveFunctional v ∧
         gramMatrix v Qt 2 1 ≠ 0 ∧ ¬ IsOPS v Qt) := by
  classical
  rcases unifSimplex_props with ⟨hu_pos, hu_ref, hQ, hQref, hQ0_eq, hQ1_eq, hQ2_eq⟩
  rcases unifSimplex_evals with ⟨_, _, _, _, _, hl0, hl1, hl20, hl21, hl22, hgm21_val⟩
  let S₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1 / 450], ![-1 / 600], ![1 / 450]]
  have hS₂_cs : S₂.IsRectCentrosymmetric :=
    (Matrix.isRectCentrosymmetric_iff_apply _).mpr fun i j ↦ by
      fin_cases j; fin_cases i <;> rfl
  let R : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ := fun _ ↦ 0
  let S : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ := fun n ↦ if h : n = 2 then h ▸ S₂ else 0
  have hS2 : S 2 = S₂ := by simp [S]
  have hS2_ne : S 2 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [hS2] at h00; norm_num [S₂] at h00
  have hS_cs : ∀ n ≥ 2, (S n).IsRectCentrosymmetric := fun n _ ↦ by
    by_cases hn : n = 2
    · subst hn; simpa [hS2] using hS₂_cs
    · simp [S, hn, Matrix.isRectCentrosymmetric_zero]
  let lam := paperChristoffelLambda unifU unifQ (R 1) (S 2)
  let lam0 := christoffelQuadPoly 1 0 (-4 / 5) (11 / 5)
  have hlam_eq : lam = lam0 := by
    have hmul := u_mul_paperChristoffelLambda hQ (R 1) (S 2)
    refine lambda_unique_of_moments hu_pos hQ
      (totalDegree_paperChristoffelLambda hQ (R 1)).1
      (totalDegree_christoffelQuadPoly_le_two _ _ _ _)
      (by rw [hmul.1, hQ0_eq, simplexV0_apply, mul_comm, hl0])
      (fun i ↦ by rw [hmul.2.1 i, hQ1_eq, mul_comm, hl1 i]; rfl) fun i ↦ by
      rw [hmul.2.2.1 i, hS2, hQ2_eq]
      fin_cases i <;> [change S₂ 0 0 = unifU (simplexV2 0 0 0 * lam0);
        change S₂ 1 0 = unifU (simplexV2 0 0 1 * lam0);
        change S₂ 2 0 = unifU (simplexV2 0 0 2 * lam0)] <;>
        [rw [mul_comm, hl20]; rw [mul_comm, hl21]; rw [mul_comm, hl22]] <;> norm_num [S₂]
  let v := christoffelFunctional unifU lam
  have hv_pos : IsPosDefFunctional v := by
    dsimp [v]; rw [hlam_eq]; exact christoffel_posDef_quad hu_pos (by norm_num) (by norm_num)
  have hv_ref : IsReflexiveFunctional v :=
    (swapVars_paperChristoffelLambda hu_ref hQref
      Matrix.isRectCentrosymmetric_zero (hS_cs 2 le_rfl)).2
  let Qt := christoffelConverseSystem unifQ R S
  have hgm21_ne : gramMatrix v Qt 2 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [gramMatrix_apply, Matrix.zero_apply] at h00
    change v (christoffelConverseSystem unifQ R S 2 0 *
      christoffelConverseSystem unifQ R S 1 0) = 0 at h00
    rw [christoffelConverseSystem_add_two, christoffelConverseSystem_one] at h00
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, R, Matrix.zero_apply,
      map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at h00
    rw [Fin.sum_univ_one, hS2, show S₂ 0 0 = 1 / 450 by rfl, hQ0_eq, simplexV0_apply, mul_one]
      at h00
    dsimp only [v] at h00; rw [christoffelFunctional_apply] at h00
    change unifU (lam * ((unifQ 2 0 - MvPolynomial.C (1 / 450)) * unifQ 1 0)) = 0 at h00
    rw [hlam_eq, hQ2_eq, hQ1_eq] at h00; exact hgm21_val h00
  exact ⟨unifU, unifQ, R, S, hu_pos, hu_ref, hQ, hQref, fun _ ↦ rfl, hS_cs, hS2_ne,
    ⟨by simp [repairedChristoffelLambda_def, R], hv_pos, hv_ref, hgm21_ne,
      fun hops ↦ hgm21_ne (((isOPS_def v Qt).mp hops).2.2 2 1 (by decide))⟩⟩

end Papers.arxiv_2310_08239
