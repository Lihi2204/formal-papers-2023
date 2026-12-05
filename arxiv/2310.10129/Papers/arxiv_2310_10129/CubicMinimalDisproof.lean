module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ognian Kassabov, Velichka Milousheva,
   "Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical Parameters",
   arXiv:2310.10129, https://arxiv.org/abs/2310.10129, DOI:
   https://doi.org/10.55630/serdica.2023.49.301-316. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10129.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance of $I_1$ and Disproof of Theorem 4.4 and Remark 4.1

This module proves the invariance of Gauss curvature $K$ (up to homothety scaling) and of the
intrinsic scalar $I_1 = \|\nabla_I K\|_I^2 / K^3$ under Lorentzian isometries, translations,
nonzero homotheties, and $C^3$ local reparametrizations, computes $I_1$ explicitly on the
classical timelike Enneper surfaces of negative and positive curvature, and exhibits explicit
cubic minimal timelike surfaces with constant $I_1 = 16$ refuting Theorem 4.4 and Remark 4.1
of Kassabov and Milousheva (`arXiv:2310.10129`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_10129

open scoped Matrix

/-! ### 1. Local Definition API and Lorentz-Minkowski Algebra -/

private lemma lorentzInner_eq (x y : Vec3) :
    lorentzInner x y = -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl
private lemma lorentzCross_eq (x y : Vec3) :
    lorentzCross x y = ![-(x 1 * y 2 - x 2 * y 1), x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] :=
  rfl
private lemma lorentzJ_eq : lorentzJ = Matrix.diagonal ![-1, 1, 1] := rfl
private lemma isO12_iff (A) : IsO12 A ↔ Aᵀ * lorentzJ * A = lorentzJ := Iff.rfl
private lemma surfDu_eq (x p) : surfDu x p = fderiv ℝ x p (1, 0) := rfl
private lemma surfDv_eq (x p) : surfDv x p = fderiv ℝ x p (0, 1) := rfl
private lemma surfDuu_eq (x p) : surfDuu x p = fderiv ℝ (surfDu x) p (1, 0) := rfl
private lemma surfDuv_eq (x p) : surfDuv x p = fderiv ℝ (surfDu x) p (0, 1) := rfl
private lemma surfDvv_eq (x p) : surfDvv x p = fderiv ℝ (surfDv x) p (0, 1) := rfl
private lemma fffE_eq (x p) : fffE x p = lorentzInner (surfDu x p) (surfDu x p) := rfl
private lemma fffF_eq (x p) : fffF x p = lorentzInner (surfDu x p) (surfDv x p) := rfl
private lemma fffG_eq (x p) : fffG x p = lorentzInner (surfDv x p) (surfDv x p) := rfl
private lemma isTimelikeAt_iff (x p) :
    IsTimelikeAt x p ↔ fffE x p * fffG x p - (fffF x p) ^ 2 < 0 := Iff.rfl
private lemma isIsothermalAt_iff (x p) :
    IsIsothermalAt x p ↔ fffE x p = -fffG x p ∧ fffF x p = 0 := Iff.rfl
private lemma normalCross_eq (x p) : normalCross x p = lorentzCross (surfDu x p) (surfDv x p) := rfl
private lemma unitNormal_eq (x p) :
    unitNormal x p =
      (Real.sqrt (lorentzInner (normalCross x p) (normalCross x p)))⁻¹ • normalCross x p := rfl
private lemma sffL_eq (x p) : sffL x p = lorentzInner (unitNormal x p) (surfDuu x p) := rfl
private lemma sffM_eq (x p) : sffM x p = lorentzInner (unitNormal x p) (surfDuv x p) := rfl
private lemma sffN_eq (x p) : sffN x p = lorentzInner (unitNormal x p) (surfDvv x p) := rfl
private lemma gaussCurvature_eq (x p) :
    gaussCurvature x p =
      (sffL x p * sffN x p - (sffM x p) ^ 2) / (fffE x p * fffG x p - (fffF x p) ^ 2) := rfl
private lemma meanCurvature_eq (x p) :
    meanCurvature x p = (fffE x p * sffN x p - 2 * fffF x p * sffM x p + fffG x p * sffL x p) /
      (2 * (fffE x p * fffG x p - (fffF x p) ^ 2)) := rfl
private lemma isMinimalAt_iff (x p) : IsMinimalAt x p ↔ meanCurvature x p = 0 := Iff.rfl
private lemma gradKNormSq_eq (x p) :
    gradKNormSq x p = (fffG x p * (fderiv ℝ (gaussCurvature x) p (1, 0)) ^ 2 -
      2 * fffF x p * fderiv ℝ (gaussCurvature x) p (1, 0) * fderiv ℝ (gaussCurvature x) p (0, 1) +
      fffE x p * (fderiv ℝ (gaussCurvature x) p (0, 1)) ^ 2) /
      (fffE x p * fffG x p - (fffF x p) ^ 2) := rfl
private lemma homothetyInvariantI1_eq (x p) :
    homothetyInvariantI1 x p = gradKNormSq x p / (gaussCurvature x p) ^ 3 := rfl
private lemma enneperNeg_eq (p : ℝ × ℝ) :
    enneperNeg p = ![-(p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 + 3),
      -(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 - 3), (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)] := rfl
private lemma enneperPos_eq (p : ℝ × ℝ) :
    enneperPos p = ![-(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 + 3),
      -(p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 - 3), p.1 * p.2] := rfl

private lemma lorentzInner_eq_dotProduct (u v : Vec3) :
    lorentzInner u v = u ⬝ᵥ lorentzJ.mulVec v := by
  simp [lorentzInner_eq, lorentzJ_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
private lemma lorentzInner_add_left (u₁ u₂ v : Vec3) :
    lorentzInner (u₁ + u₂) v = lorentzInner u₁ v + lorentzInner u₂ v := by
  simp [lorentzInner_eq]; ring
private lemma lorentzInner_add_right (u v₁ v₂ : Vec3) :
    lorentzInner u (v₁ + v₂) = lorentzInner u v₁ + lorentzInner u v₂ := by
  simp [lorentzInner_eq]; ring
private lemma lorentzInner_smul_left (c : ℝ) (u v : Vec3) :
    lorentzInner (c • u) v = c * lorentzInner u v := by simp [lorentzInner_eq]; ring
private lemma lorentzInner_smul_right (c : ℝ) (u v : Vec3) :
    lorentzInner u (c • v) = c * lorentzInner u v := by simp [lorentzInner_eq]; ring
private lemma lorentzInner_symm (u v : Vec3) : lorentzInner u v = lorentzInner v u := by
  simp [lorentzInner_eq]; ring
private lemma lorentzInner_lorentzCross_eq_det (u v w : Vec3) :
    lorentzInner (lorentzCross u v) w = (Matrix.of ![u, v, w]).det := by
  simp [lorentzInner_eq, lorentzCross_eq, Matrix.det_fin_three]; ring
private lemma lorentzInner_lorentzCross_self (u v : Vec3) :
    lorentzInner (lorentzCross u v) (lorentzCross u v) =
      -(lorentzInner u u * lorentzInner v v - (lorentzInner u v) ^ 2) := by
  simp [lorentzInner_eq, lorentzCross_eq]; ring
private lemma lorentzInner_lorentzCross_left (u v : Vec3) :
    lorentzInner (lorentzCross u v) u = 0 := by simp [lorentzInner_eq, lorentzCross_eq]; ring
private lemma lorentzInner_lorentzCross_right (u v : Vec3) :
    lorentzInner (lorentzCross u v) v = 0 := by simp [lorentzInner_eq, lorentzCross_eq]; ring
private lemma lorentzCross_linear_comb (a b c d : ℝ) (u v : Vec3) :
    lorentzCross (a • u + b • v) (c • u + d • v) = (a * d - b * c) • lorentzCross u v := by
  funext i; fin_cases i <;> simp [lorentzCross_eq] <;> ring
private lemma lorentzInner_ext {u v : Vec3} (h : ∀ w, lorentzInner u w = lorentzInner v w) :
    u = v := by
  have h0 := h ![1, 0, 0]; have h1 := h ![0, 1, 0]; have h2 := h ![0, 0, 1]
  simp only [lorentzInner_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  funext i; fin_cases i <;> dsimp <;> linarith

/-- Every matrix in $O(1, 2)$ satisfies $(\det A)^2 = 1$. -/
theorem isO12_det_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsO12 A) : A.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hA
  have hJ : lorentzJ.det = -1 := by simp [lorentzJ_eq, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ] at hdet; nlinarith

/-- Every matrix in $O(1, 2)$ preserves the Lorentz-Minkowski inner product. -/
private theorem isO12_lorentzInner {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsO12 A) (u v : Vec3) :
    lorentzInner (A.mulVec u) (A.mulVec v) = lorentzInner u v := by
  rw [lorentzInner_eq_dotProduct, lorentzInner_eq_dotProduct]
  calc A.mulVec u ⬝ᵥ lorentzJ.mulVec (A.mulVec v)
      = (A.mulVec u ᵥ* lorentzJ) ⬝ᵥ A.mulVec v := by rw [Matrix.dotProduct_mulVec]
    _ = ((u ᵥ* Aᵀ) ᵥ* lorentzJ) ⬝ᵥ A.mulVec v := by rw [Matrix.vecMul_transpose]
    _ = (u ᵥ* (Aᵀ * lorentzJ)) ⬝ᵥ A.mulVec v := by rw [Matrix.vecMul_vecMul]
    _ = u ⬝ᵥ (Aᵀ * lorentzJ).mulVec (A.mulVec v) := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (Aᵀ * lorentzJ * A).mulVec v := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ lorentzJ.mulVec v := by rw [hA]

/-- The Lorentzian cross product transforms under $A \in O(1, 2)$ with a factor of $\det A$. -/
theorem isO12_lorentzCross {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsO12 A) (u v : Vec3) :
    lorentzCross (A.mulVec u) (A.mulVec v) = A.det • A.mulVec (lorentzCross u v) := by
  have hdet_ne : A.det ≠ 0 := by
    have := isO12_det_sq hA; intro h0; rw [h0] at this; norm_num at this
  apply lorentzInner_ext; intro w
  let w' : Vec3 := A⁻¹.mulVec w
  have hw : A.mulVec w' = w := by
    simp only [w', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  rw [← hw, lorentzInner_lorentzCross_eq_det, lorentzInner_smul_left, isO12_lorentzInner hA,
    lorentzInner_lorentzCross_eq_det]
  have hmat : Matrix.of ![A.mulVec u, A.mulVec v, A.mulVec w'] = Matrix.of ![u, v, w'] * Aᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose]; ring

/-! ### 2. Invariance of Gauss Curvature $K$ and Intrinsic Scalar $I_1$ -/

private lemma clm_pair_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × ℝ →L[ℝ] E) (w : ℝ × ℝ) : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

private noncomputable def homothetyCLM (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Vec3 →L[ℝ] Vec3 :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin 3, (lam * A i j) • ContinuousLinearMap.proj (R := ℝ) j

private lemma homothetyCLM_apply (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    homothetyCLM lam A v = lam • A.mulVec v := by
  funext i; simp [homothetyCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma surfDu_homothety_reparam
    {x y : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {lam : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {c : Vec3}
    {φ : ℝ × ℝ → ℝ × ℝ} (hy : DifferentiableAt ℝ y (φ p)) (hφ : DifferentiableAt ℝ φ p)
    (heq : ∀ᶠ q in nhds p, x q = lam • A.mulVec (y (φ q)) + c) :
    surfDu x p = (fderiv ℝ φ p (1, 0)).1 • (lam • A.mulVec (surfDu y (φ p))) +
      (fderiv ℝ φ p (1, 0)).2 • (lam • A.mulVec (surfDv y (φ p))) ∧
    surfDv x p = (fderiv ℝ φ p (0, 1)).1 • (lam • A.mulVec (surfDu y (φ p))) +
      (fderiv ℝ φ p (0, 1)).2 • (lam • A.mulVec (surfDv y (φ p))) := by
  let L := homothetyCLM lam A
  have heq' : x =ᶠ[nhds p] fun q => L (y (φ q)) + c :=
    heq.mono fun q hq => by dsimp only; rw [hq, homothetyCLM_apply]
  have hfd : fderiv ℝ x p = L.comp ((fderiv ℝ y (φ p)).comp (fderiv ℝ φ p)) := by
    rw [heq'.fderiv_eq]
    exact ((L.hasFDerivAt.comp p (hy.hasFDerivAt.comp p hφ.hasFDerivAt)).add_const c).fderiv
  constructor <;>
    · simp only [surfDu_eq, surfDv_eq, hfd, ContinuousLinearMap.comp_apply]
      rw [clm_pair_apply (fderiv ℝ y (φ p)), map_add, map_smul, map_smul,
        homothetyCLM_apply, homothetyCLM_apply]

/-- Transformation law of the first fundamental form coefficients $(E, F, G)$ under an $O(1, 2)$
motion, translation, homothety, and differentiable reparametrization. -/
theorem fff_homothety_isometry_reparam
    {x y : ℝ × ℝ → Vec3} {p₀ : ℝ × ℝ} {lam : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {c : Vec3}
    {φ : ℝ × ℝ → ℝ × ℝ} (hA : IsO12 A) (hy : DifferentiableAt ℝ y (φ p₀))
    (hφ : DifferentiableAt ℝ φ p₀) (heq : ∀ᶠ p in nhds p₀, x p = lam • A.mulVec (y (φ p)) + c) :
    let a11 := (fderiv ℝ φ p₀ (1, 0)).1; let a21 := (fderiv ℝ φ p₀ (1, 0)).2
    let a12 := (fderiv ℝ φ p₀ (0, 1)).1; let a22 := (fderiv ℝ φ p₀ (0, 1)).2
    fffE x p₀ = lam ^ 2 * (a11 ^ 2 * fffE y (φ p₀) + 2 * a11 * a21 * fffF y (φ p₀) +
      a21 ^ 2 * fffG y (φ p₀)) ∧
    fffF x p₀ = lam ^ 2 * (a11 * a12 * fffE y (φ p₀) + (a11 * a22 + a21 * a12) * fffF y (φ p₀) +
      a21 * a22 * fffG y (φ p₀)) ∧
    fffG x p₀ = lam ^ 2 * (a12 ^ 2 * fffE y (φ p₀) + 2 * a12 * a22 * fffF y (φ p₀) +
      a22 ^ 2 * fffG y (φ p₀)) := by
  obtain ⟨hdu, hdv⟩ := surfDu_homothety_reparam hy hφ heq
  simp only [fffE_eq, fffF_eq, fffG_eq, hdu, hdv, lorentzInner_add_left, lorentzInner_add_right,
    lorentzInner_smul_left, lorentzInner_smul_right, isO12_lorentzInner hA]
  rw [lorentzInner_symm (surfDv y (φ p₀)) (surfDu y (φ p₀))]
  exact ⟨by ring, by ring, by ring⟩

private lemma surfDuv_eq_surfDvu {y : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ} (hy : ContDiffAt ℝ 2 y q₀) :
    fderiv ℝ (surfDv y) q₀ (1, 0) = surfDuv y q₀ := by
  have hfd := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := ((ContinuousLinearMap.apply ℝ Vec3 (1, 0)).hasFDerivAt.comp q₀ hfd.hasFDerivAt).fderiv
  have h2 := ((ContinuousLinearMap.apply ℝ Vec3 (0, 1)).hasFDerivAt.comp q₀ hfd.hasFDerivAt).fderiv
  have h1' : fderiv ℝ (surfDu y) q₀ =
      (ContinuousLinearMap.apply ℝ Vec3 (1, 0)).comp (fderiv ℝ (fderiv ℝ y) q₀) := h1
  have h2' : fderiv ℝ (surfDv y) q₀ =
      (ContinuousLinearMap.apply ℝ Vec3 (0, 1)).comp (fderiv ℝ (fderiv ℝ y) q₀) := h2
  rw [surfDuv_eq, h1', h2']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hy.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiffAt_surfDu {y : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ} {n : ℕ}
    (hy : ContDiffAt ℝ (n + 1 : ℕ) y q₀) :
    ContDiffAt ℝ (n : ℕ) (surfDu y) q₀ ∧ ContDiffAt ℝ (n : ℕ) (surfDv y) q₀ := by
  have hfd := hy.fderiv_right (m := (n : ℕ)) (by norm_cast)
  constructor
  · change ContDiffAt ℝ (n : ℕ) (fun p => ContinuousLinearMap.apply ℝ Vec3 (1, 0) (fderiv ℝ y p)) q₀
    exact ((ContinuousLinearMap.apply ℝ Vec3 (1, 0)).contDiff.contDiffAt.of_le le_top).comp q₀ hfd
  · change ContDiffAt ℝ (n : ℕ) (fun p => ContinuousLinearMap.apply ℝ Vec3 (0, 1) (fderiv ℝ y p)) q₀
    exact ((ContinuousLinearMap.apply ℝ Vec3 (0, 1)).contDiff.contDiffAt.of_le le_top).comp q₀ hfd

private lemma sff_homothety_reparam_entry
    {x y : ℝ × ℝ → Vec3} {p₀ : ℝ × ℝ} {lam s : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {c : Vec3}
    {φ : ℝ × ℝ → ℝ × ℝ} (hA : IsO12 A) (hy : ContDiffAt ℝ 2 y (φ p₀)) (hφ : ContDiffAt ℝ 2 φ p₀)
    (heq : ∀ᶠ p in nhds p₀, x p = lam • A.mulVec (y (φ p)) + c)
    (hU : unitNormal x p₀ = s • A.mulVec (unitNormal y (φ p₀)))
    (e₁ e₂ : ℝ × ℝ) (he₁ : e₁ = (1, 0) ∨ e₁ = (0, 1)) :
    lorentzInner (unitNormal x p₀) (fderiv ℝ (fun p => fderiv ℝ x p e₁) p₀ e₂) =
      s * lam * ((fderiv ℝ φ p₀ e₁).1 * (fderiv ℝ φ p₀ e₂).1 * sffL y (φ p₀) +
        ((fderiv ℝ φ p₀ e₁).1 * (fderiv ℝ φ p₀ e₂).2 +
          (fderiv ℝ φ p₀ e₁).2 * (fderiv ℝ φ p₀ e₂).1) * sffM y (φ p₀) +
        (fderiv ℝ φ p₀ e₁).2 * (fderiv ℝ φ p₀ e₂).2 * sffN y (φ p₀)) := by
  let L := homothetyCLM lam A
  have hy_ev := (hy.eventually (by norm_num)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hφ_ev := (hφ.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hderiv_ev : (fun p => fderiv ℝ x p e₁) =ᶠ[nhds p₀]
      fun p => (fderiv ℝ φ p e₁).1 • L (surfDu y (φ p)) +
        (fderiv ℝ φ p e₁).2 • L (surfDv y (φ p)) := by
    filter_upwards [heq.eventually_nhds, hφ.continuousAt.eventually hy_ev, hφ_ev] with p hp hdy hdφ
    obtain ⟨hdu, hdv⟩ := surfDu_homothety_reparam hdy hdφ hp
    rcases he₁ with rfl | rfl
    · simpa [surfDu_eq, L, homothetyCLM_apply] using hdu
    · simpa [surfDv_eq, L, homothetyCLM_apply] using hdv
  have hφe := (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e₁).differentiableAt.comp p₀
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  obtain ⟨hsu, hsv⟩ := contDiffAt_surfDu (n := 1) hy
  have hφd := hφ.differentiableAt (by norm_num)
  have ha1 : DifferentiableAt ℝ (fun p => (fderiv ℝ φ p e₁).1) p₀ :=
    differentiableAt_fst.comp p₀ hφe
  have ha2 : DifferentiableAt ℝ (fun p => (fderiv ℝ φ p e₁).2) p₀ :=
    differentiableAt_snd.comp p₀ hφe
  have hLsu : HasFDerivAt (fun p => L (surfDu y (φ p)))
      (L.comp ((fderiv ℝ (surfDu y) (φ p₀)).comp (fderiv ℝ φ p₀))) p₀ :=
    L.hasFDerivAt.comp p₀
      ((hsu.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ hφd.hasFDerivAt)
  have hLsv : HasFDerivAt (fun p => L (surfDv y (φ p)))
      (L.comp ((fderiv ℝ (surfDv y) (φ p₀)).comp (fderiv ℝ φ p₀))) p₀ :=
    L.hasFDerivAt.comp p₀
      ((hsv.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ hφd.hasFDerivAt)
  have hsum_fd : fderiv ℝ (fun p => (fderiv ℝ φ p e₁).1 • L (surfDu y (φ p)) +
      (fderiv ℝ φ p e₁).2 • L (surfDv y (φ p))) p₀ = _ :=
    ((ha1.hasFDerivAt.smul hLsu).add (ha2.hasFDerivAt.smul hLsv)).fderiv
  have hfd_eq : fderiv ℝ (fun p => fderiv ℝ x p e₁) p₀ e₂ =
      (fderiv ℝ (fun p => (fderiv ℝ φ p e₁).1) p₀ e₂) • L (surfDu y (φ p₀)) +
      (fderiv ℝ φ p₀ e₁).1 • L (fderiv ℝ (surfDu y) (φ p₀) (fderiv ℝ φ p₀ e₂)) +
      ((fderiv ℝ (fun p => (fderiv ℝ φ p e₁).2) p₀ e₂) • L (surfDv y (φ p₀)) +
      (fderiv ℝ φ p₀ e₁).2 • L (fderiv ℝ (surfDv y) (φ p₀) (fderiv ℝ φ p₀ e₂))) := by
    rw [hderiv_ev.fderiv_eq, hsum_fd]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    abel
  have hU_du : lorentzInner (unitNormal y (φ p₀)) (surfDu y (φ p₀)) = 0 := by
    simp [unitNormal_eq, normalCross_eq, lorentzInner_smul_left, lorentzInner_lorentzCross_left]
  have hU_dv : lorentzInner (unitNormal y (φ p₀)) (surfDv y (φ p₀)) = 0 := by
    simp [unitNormal_eq, normalCross_eq, lorentzInner_smul_left, lorentzInner_lorentzCross_right]
  have hU_L : ∀ v : Vec3,
      lorentzInner (unitNormal x p₀) (L v) = s * lam * lorentzInner (unitNormal y (φ p₀)) v := by
    intro v; rw [hU, homothetyCLM_apply, lorentzInner_smul_left, lorentzInner_smul_right,
      isO12_lorentzInner hA]; ring
  rw [hfd_eq]
  simp only [lorentzInner_add_right, lorentzInner_smul_right, hU_L, hU_du, hU_dv, mul_zero,
    zero_add]
  rw [clm_pair_apply (fderiv ℝ (surfDu y) (φ p₀)), clm_pair_apply (fderiv ℝ (surfDv y) (φ p₀)),
    surfDuv_eq_surfDvu hy]
  simp only [lorentzInner_add_right, lorentzInner_smul_right, sffL_eq, sffM_eq, sffN_eq,
    surfDuu_eq, surfDuv_eq, surfDvv_eq]
  ring

private lemma normalCross_norm_pos {y : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ} (htime : IsTimelikeAt y q₀) :
    0 < lorentzInner (normalCross y q₀) (normalCross y q₀) := by
  rw [normalCross_eq, lorentzInner_lorentzCross_self]
  change lorentzInner (surfDu y q₀) (surfDu y q₀) * lorentzInner (surfDv y q₀) (surfDv y q₀) -
    (lorentzInner (surfDu y q₀) (surfDv y q₀)) ^ 2 < 0 at htime
  linarith

/-- Gauss curvature transforms as $K_{\mathbf{x}} = \lambda^{-2} K_{\mathbf{y}}$ under an
$O(1, 2)$ motion, translation, nonzero homothety $\lambda$, and regular $C^2$ reparametrization. -/
theorem gaussCurvature_homothety_isometry_reparam
    {x y : ℝ × ℝ → Vec3} {p₀ : ℝ × ℝ} {lam : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {c : Vec3}
    {φ : ℝ × ℝ → ℝ × ℝ} (hlam : lam ≠ 0) (hA : IsO12 A) (hy : ContDiffAt ℝ 2 y (φ p₀))
    (hφ : ContDiffAt ℝ 2 φ p₀)
    (hJ : (fderiv ℝ φ p₀ (1, 0)).1 * (fderiv ℝ φ p₀ (0, 1)).2 -
      (fderiv ℝ φ p₀ (1, 0)).2 * (fderiv ℝ φ p₀ (0, 1)).1 ≠ 0)
    (htime : IsTimelikeAt y (φ p₀))
    (heq : ∀ᶠ p in nhds p₀, x p = lam • A.mulVec (y (φ p)) + c) :
    gaussCurvature x p₀ = lam⁻¹ ^ 2 * gaussCurvature y (φ p₀) := by
  have hdy := hy.differentiableAt (by norm_num); have hdφ := hφ.differentiableAt (by norm_num)
  obtain ⟨hdu, hdv⟩ := surfDu_homothety_reparam hdy hdφ heq
  obtain ⟨hE, hF, hG⟩ := fff_homothety_isometry_reparam hA hdy hdφ heq
  set a11 := (fderiv ℝ φ p₀ (1, 0)).1; set a21 := (fderiv ℝ φ p₀ (1, 0)).2
  set a12 := (fderiv ℝ φ p₀ (0, 1)).1; set a22 := (fderiv ℝ φ p₀ (0, 1)).2
  set Jdet := a11 * a22 - a21 * a12
  have hdet2 : A.det ^ 2 = 1 := isO12_det_sq hA
  have hnc : normalCross x p₀ =
      (lam ^ 2 * A.det * Jdet) • A.mulVec (normalCross y (φ p₀)) := by
    have h1 : surfDu x p₀ =
      A.mulVec ((a11 * lam) • surfDu y (φ p₀) + (a21 * lam) • surfDv y (φ p₀)) := by
      rw [hdu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
    have h2 : surfDv x p₀ =
      A.mulVec ((a12 * lam) • surfDu y (φ p₀) + (a22 * lam) • surfDv y (φ p₀)) := by
      rw [hdv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
    rw [normalCross_eq, h1, h2, isO12_lorentzCross hA, lorentzCross_linear_comb, Matrix.mulVec_smul,
      smul_smul]
    congr 1; simp only [Jdet]; ring
  set s := A.det * (Jdet / |Jdet|)
  have hs_sq : s ^ 2 = 1 := by
    have h1 : (Jdet / |Jdet|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hJ)]
    calc (A.det * (Jdet / |Jdet|)) ^ 2 = A.det ^ 2 * (Jdet / |Jdet|) ^ 2 := by ring
      _ = 1 := by rw [hdet2, h1, mul_one]
  have hU : unitNormal x p₀ = s • A.mulVec (unitNormal y (φ p₀)) := by
    have hnn_x : lorentzInner (normalCross x p₀) (normalCross x p₀) =
        (lam ^ 2 * |Jdet|) ^ 2 * lorentzInner (normalCross y (φ p₀)) (normalCross y (φ p₀)) := by
      rw [hnc, lorentzInner_smul_left, lorentzInner_smul_right, isO12_lorentzInner hA]
      have : (lam ^ 2 * A.det * Jdet) * (lam ^ 2 * A.det * Jdet) =
          (lam ^ 2 * |Jdet|) ^ 2 * A.det ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [← mul_assoc, this, hdet2, mul_one]
    have hsqrt_x : Real.sqrt (lorentzInner (normalCross x p₀) (normalCross x p₀)) =
        (lam ^ 2 * |Jdet|) *
          Real.sqrt (lorentzInner (normalCross y (φ p₀)) (normalCross y (φ p₀))) := by
      rw [hnn_x, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [unitNormal_eq, hsqrt_x, hnc, unitNormal_eq, Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    have habs : |Jdet| ≠ 0 := abs_ne_zero.mpr hJ
    have hsq_ne := (Real.sqrt_pos.mpr (normalCross_norm_pos htime)).ne'
    simp only [s]; field_simp
  have hL : sffL x p₀ = s * lam * (a11 ^ 2 * sffL y (φ p₀) + 2 * a11 * a21 * sffM y (φ p₀) +
      a21 ^ 2 * sffN y (φ p₀)) := by
    have h := sff_homothety_reparam_entry hA hy hφ heq hU (1, 0) (1, 0) (Or.inl rfl)
    change lorentzInner (unitNormal x p₀) (fderiv ℝ (fun p => fderiv ℝ x p (1, 0)) p₀ (1, 0)) = _
    rw [h]; ring
  have hM : sffM x p₀ = s * lam * (a11 * a12 * sffL y (φ p₀) +
      (a11 * a22 + a21 * a12) * sffM y (φ p₀) + a21 * a22 * sffN y (φ p₀)) :=
    sff_homothety_reparam_entry hA hy hφ heq hU (1, 0) (0, 1) (Or.inl rfl)
  have hN : sffN x p₀ = s * lam * (a12 ^ 2 * sffL y (φ p₀) + 2 * a12 * a22 * sffM y (φ p₀) +
      a22 ^ 2 * sffN y (φ p₀)) := by
    have h := sff_homothety_reparam_entry hA hy hφ heq hU (0, 1) (0, 1) (Or.inr rfl)
    change lorentzInner (unitNormal x p₀) (fderiv ℝ (fun p => fderiv ℝ x p (0, 1)) p₀ (0, 1)) = _
    rw [h]; ring
  have hdetI : fffE x p₀ * fffG x p₀ - (fffF x p₀) ^ 2 =
      lam ^ 4 * Jdet ^ 2 * (fffE y (φ p₀) * fffG y (φ p₀) - (fffF y (φ p₀)) ^ 2) := by
    rw [hE, hF, hG]; simp only [Jdet, a11, a21, a12, a22]; ring
  have hdetII : sffL x p₀ * sffN x p₀ - (sffM x p₀) ^ 2 =
      lam ^ 2 * Jdet ^ 2 * (sffL y (φ p₀) * sffN y (φ p₀) - (sffM y (φ p₀)) ^ 2) := by
    rw [hL, hM, hN]
    calc _ = s ^ 2 * lam ^ 2 * Jdet ^ 2 * (sffL y (φ p₀) * sffN y (φ p₀) - (sffM y (φ p₀)) ^ 2) :=
          by simp only [Jdet]; ring
      _ = _ := by rw [hs_sq, one_mul]
  have hdetIy_ne : fffE y (φ p₀) * fffG y (φ p₀) - (fffF y (φ p₀)) ^ 2 ≠ 0 := ne_of_lt htime
  simp only [gaussCurvature_eq, hdetI, hdetII]; field_simp

private lemma differentiableAt_lorentzInner {u v : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u q₀) (hv : DifferentiableAt ℝ v q₀) :
    DifferentiableAt ℝ (fun q => lorentzInner (u q) (v q)) q₀ := by
  have hu' := differentiableAt_pi.mp hu; have hv' := differentiableAt_pi.mp hv
  exact (((hu' 0).neg.mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add ((hu' 2).mul (hv' 2))

private lemma differentiableAt_lorentzCross {u v : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u q₀) (hv : DifferentiableAt ℝ v q₀) :
    DifferentiableAt ℝ (fun q => lorentzCross (u q) (v q)) q₀ := by
  have hu' := differentiableAt_pi.mp hu; have hv' := differentiableAt_pi.mp hv
  rw [differentiableAt_pi]; intro i; fin_cases i
  · exact (((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))).neg
  · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

private lemma differentiableAt_gaussCurvature {y : ℝ × ℝ → Vec3} {q₀ : ℝ × ℝ}
    (hy : ContDiffAt ℝ 3 y q₀) (htime : IsTimelikeAt y q₀) :
    DifferentiableAt ℝ (gaussCurvature y) q₀ := by
  obtain ⟨hsu2, hsv2⟩ := contDiffAt_surfDu (n := 2) hy
  have hsu := hsu2.differentiableAt (by norm_num); have hsv := hsv2.differentiableAt (by norm_num)
  obtain ⟨hsuu1, hsuv1⟩ := contDiffAt_surfDu (n := 1) hsu2
  obtain ⟨_, hsvv1⟩ := contDiffAt_surfDu (n := 1) hsv2
  have hnc := differentiableAt_lorentzCross hsu hsv
  have hnn_pos := normalCross_norm_pos htime
  have hU : DifferentiableAt ℝ (unitNormal y) q₀ :=
    (((differentiableAt_lorentzInner hnc hnc).sqrt hnn_pos.ne').inv
      (Real.sqrt_pos.mpr hnn_pos).ne').smul hnc
  have hnum : DifferentiableAt ℝ (fun q => sffL y q * sffN y q - (sffM y q) ^ 2) q₀ :=
    ((differentiableAt_lorentzInner hU (hsuu1.differentiableAt (by norm_num))).mul
      (differentiableAt_lorentzInner hU (hsvv1.differentiableAt (by norm_num)))).sub
      ((differentiableAt_lorentzInner hU (hsuv1.differentiableAt (by norm_num))).pow 2)
  have hden : DifferentiableAt ℝ (fun q => fffE y q * fffG y q - (fffF y q) ^ 2) q₀ :=
    ((differentiableAt_lorentzInner hsu hsu).mul (differentiableAt_lorentzInner hsv hsv)).sub
      ((differentiableAt_lorentzInner hsu hsv).pow 2)
  exact (hnum.mul (hden.inv (ne_of_lt htime))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => div_eq_mul_inv _ _)

/-- The intrinsic scalar $I_1 = \|\nabla_I K\|_I^2 / K^3$ is invariant under Lorentzian isometries,
translations, nonzero homotheties, and $C^3$ local reparametrizations. -/
theorem homothetyInvariantI1_invariant
    {x y : ℝ × ℝ → Vec3} {p₀ q₀ : ℝ × ℝ}
    (hcong : IsLocallyCongruentUpToHomothetyAt x y p₀ q₀)
    (hy : ContDiffAt ℝ 3 y q₀) (htime : IsTimelikeAt y q₀) (hK : gaussCurvature y q₀ ≠ 0) :
    homothetyInvariantI1 x p₀ = homothetyInvariantI1 y q₀ := by
  rcases hcong with ⟨lam, A, c, φ, hlam, hA, hφp₀, hφ3, hJ, heq⟩
  subst hφp₀
  have htime_ev : ∀ᶠ q in nhds (φ p₀), IsTimelikeAt y q := by
    obtain ⟨hsu, hsv⟩ := contDiffAt_surfDu (n := 2) hy
    have hsu_d := hsu.differentiableAt (by norm_num); have hsv_d :=
      hsv.differentiableAt (by norm_num)
    exact ((((differentiableAt_lorentzInner hsu_d hsu_d).mul
      (differentiableAt_lorentzInner hsv_d hsv_d)).sub
      ((differentiableAt_lorentzInner hsu_d hsv_d).pow 2)).continuousAt).eventually
      (isOpen_Iio.mem_nhds htime)
  have hJ_ev : ∀ᶠ p in nhds p₀,
      (fderiv ℝ φ p (1, 0)).1 * (fderiv ℝ φ p (0, 1)).2 -
      (fderiv ℝ φ p (1, 0)).2 * (fderiv ℝ φ p (0, 1)).1 ≠ 0 := by
    have hfd_c := (hφ3.fderiv_right (m := 1) (by norm_num)).continuousAt
    have h1 := (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous.continuousAt.comp hfd_c
    have h2 := (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous.continuousAt.comp hfd_c
    exact (((continuous_fst.continuousAt.comp h1).mul (continuous_snd.continuousAt.comp h2)).sub
      ((continuous_snd.continuousAt.comp h1).mul (continuous_fst.continuousAt.comp h2))).eventually
      (isOpen_ne.mem_nhds hJ)
  have hy2 := (hy.of_le (m := 2) (by norm_num)).eventually (by norm_num)
  have hφ2 := (hφ3.of_le (m := 2) (by norm_num)).eventually (by norm_num)
  have hK_ev : gaussCurvature x =ᶠ[nhds p₀] fun p => lam⁻¹ ^ 2 * gaussCurvature y (φ p) := by
    filter_upwards [heq.eventually_nhds, hφ3.continuousAt.eventually hy2, hφ2,
      hφ3.continuousAt.eventually htime_ev, hJ_ev] with p hp hdy hφp htp hJp
    exact gaussCurvature_homothety_isometry_reparam hlam hA hdy hφp hJp htp hp
  have hφd := hφ3.differentiableAt (by norm_num)
  have hfdK : fderiv ℝ (gaussCurvature x) p₀ =
      lam⁻¹ ^ 2 • ((fderiv ℝ (gaussCurvature y) (φ p₀)).comp (fderiv ℝ φ p₀)) := by
    rw [hK_ev.fderiv_eq]
    exact (((differentiableAt_gaussCurvature hy htime).hasFDerivAt.comp p₀
      hφd.hasFDerivAt).const_mul (lam⁻¹ ^ 2)).fderiv
  set a11 := (fderiv ℝ φ p₀ (1, 0)).1; set a21 := (fderiv ℝ φ p₀ (1, 0)).2
  set a12 := (fderiv ℝ φ p₀ (0, 1)).1; set a22 := (fderiv ℝ φ p₀ (0, 1)).2
  have hKu : fderiv ℝ (gaussCurvature x) p₀ (1, 0) =
      lam⁻¹ ^ 2 * (a11 * fderiv ℝ (gaussCurvature y) (φ p₀) (1, 0) +
        a21 * fderiv ℝ (gaussCurvature y) (φ p₀) (0, 1)) := by
    rw [hfdK]; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [clm_pair_apply (fderiv ℝ (gaussCurvature y) (φ p₀))]; simp [a11, a21, smul_eq_mul]
  have hKv : fderiv ℝ (gaussCurvature x) p₀ (0, 1) =
      lam⁻¹ ^ 2 * (a12 * fderiv ℝ (gaussCurvature y) (φ p₀) (1, 0) +
        a22 * fderiv ℝ (gaussCurvature y) (φ p₀) (0, 1)) := by
    rw [hfdK]; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [clm_pair_apply (fderiv ℝ (gaussCurvature y) (φ p₀))]; simp [a12, a22, smul_eq_mul]
  obtain ⟨hE, hF, hG⟩ :=
    fff_homothety_isometry_reparam hA (hy.differentiableAt (by norm_num)) hφd heq
  have hdetIy : fffE y (φ p₀) * fffG y (φ p₀) - (fffF y (φ p₀)) ^ 2 ≠ 0 := ne_of_lt htime
  have hgrad : gradKNormSq x p₀ = lam⁻¹ ^ 6 * gradKNormSq y (φ p₀) := by
    simp only [gradKNormSq_eq, hKu, hKv, hE, hF, hG]
    rw [show lam ^ 2 * (a11 ^ 2 * fffE y (φ p₀) + 2 * a11 * a21 * fffF y (φ p₀) +
          a21 ^ 2 * fffG y (φ p₀)) *
        (lam ^ 2 * (a12 ^ 2 * fffE y (φ p₀) + 2 * a12 * a22 * fffF y (φ p₀) +
          a22 ^ 2 * fffG y (φ p₀))) -
        (lam ^ 2 * (a11 * a12 * fffE y (φ p₀) + (a11 * a22 + a21 * a12) * fffF y (φ p₀) +
          a21 * a22 * fffG y (φ p₀))) ^ 2 =
        lam ^ 4 * (a11 * a22 - a21 * a12) ^ 2 *
          (fffE y (φ p₀) * fffG y (φ p₀) - (fffF y (φ p₀)) ^ 2) by ring]
    field_simp; ring
  simp only [homothetyInvariantI1_eq, hgrad, hK_ev.self_of_nhds]; field_simp

/-! ### 3. Polynomial, Derivative, and Canonical-Parameter Helpers -/

private noncomputable def m2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma m2_sum (a b : ℕ) : (m2 a b).sum (fun _ => id) = a + b := by
  simp [m2, Finsupp.sum_add_index', Finsupp.sum_single_index]

private lemma m2_eq_iff {a b a' b' : ℕ} : m2 a b = m2 a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
  simp only [m2, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private noncomputable def cubicPoly (c30 c21 c12 c03 c20 c11 c02 c10 c01 : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (m2 3 0) c30 + MvPolynomial.monomial (m2 2 1) c21 +
  MvPolynomial.monomial (m2 1 2) c12 + MvPolynomial.monomial (m2 0 3) c03 +
  MvPolynomial.monomial (m2 2 0) c20 + MvPolynomial.monomial (m2 1 1) c11 +
  MvPolynomial.monomial (m2 0 2) c02 + MvPolynomial.monomial (m2 1 0) c10 +
  MvPolynomial.monomial (m2 0 1) c01

private lemma eval_cubicPoly (c30 c21 c12 c03 c20 c11 c02 c10 c01 u v : ℝ) :
    MvPolynomial.eval ![u, v] (cubicPoly c30 c21 c12 c03 c20 c11 c02 c10 c01) =
      c30 * u ^ 3 + c21 * u ^ 2 * v + c12 * u * v ^ 2 + c03 * v ^ 3 +
      c20 * u ^ 2 + c11 * u * v + c02 * v ^ 2 + c10 * u + c01 * v := by
  have hm : ∀ a b c, MvPolynomial.eval ![u, v] (MvPolynomial.monomial (m2 a b) c) =
      c * u ^ a * v ^ b := fun a b c => by rw [MvPolynomial.eval_monomial]; simp [m2, mul_assoc]
  simp only [cubicPoly, map_add, hm]; ring

private lemma totalDegree_monomial_m2_le (a b : ℕ) (c : ℝ) :
    (MvPolynomial.monomial (m2 a b) c).totalDegree ≤ a + b := by
  simpa [m2_sum] using MvPolynomial.totalDegree_monomial_le (m2 a b) c

private lemma totalDegree_add_m2_le {p : MvPolynomial (Fin 2) ℝ} {a b : ℕ} {c : ℝ}
    (hp : p.totalDegree ≤ 3) (hab : a + b ≤ 3) :
    (p + MvPolynomial.monomial (m2 a b) c).totalDegree ≤ 3 :=
  (MvPolynomial.totalDegree_add _ _).trans
    (max_le hp ((totalDegree_monomial_m2_le a b c).trans hab))

private lemma totalDegree_cubicPoly_le (c30 c21 c12 c03 c20 c11 c02 c10 c01 : ℝ) :
    (cubicPoly c30 c21 c12 c03 c20 c11 c02 c10 c01).totalDegree ≤ 3 :=
  totalDegree_add_m2_le (totalDegree_add_m2_le (totalDegree_add_m2_le (totalDegree_add_m2_le
    (totalDegree_add_m2_le (totalDegree_add_m2_le (totalDegree_add_m2_le (totalDegree_add_m2_le
      ((totalDegree_monomial_m2_le 3 0 c30).trans (by norm_num)) (by norm_num))
      (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
    (by norm_num)) (by norm_num)

private lemma totalDegree_cubicPoly_eq_three {c30 c21 c12 c03 c20 c11 c02 c10 c01 : ℝ}
    (h : c30 ≠ 0 ∨ c03 ≠ 0) : (cubicPoly c30 c21 c12 c03 c20 c11 c02 c10 c01).totalDegree = 3 := by
  apply le_antisymm (totalDegree_cubicPoly_le _ _ _ _ _ _ _ _ _)
  rcases h with h | h
  · have hc : (cubicPoly c30 c21 c12 c03 c20 c11 c02 c10 c01).coeff (m2 3 0) = c30 := by
      simp only [cubicPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, m2_eq_iff]; norm_num
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact h))
    have hsum : (m2 3 0).sum (fun _ e => e) = 3 := m2_sum 3 0; linarith
  · have hc : (cubicPoly c30 c21 c12 c03 c20 c11 c02 c10 c01).coeff (m2 0 3) = c03 := by
      simp only [cubicPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, m2_eq_iff]; norm_num
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact h))
    have hsum : (m2 0 3).sum (fun _ e => e) = 3 := m2_sum 0 3; linarith

private lemma fderiv_one_zero_eq_deriv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : fderiv ℝ f p (1, 0) = deriv (fun u => f (u, p.2)) p.1 :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv.symm

private lemma fderiv_zero_one_eq_deriv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : fderiv ℝ f p (0, 1) = deriv (fun v => f (p.1, v)) p.2 :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv.symm

private lemma surfDu_eq_of_deriv {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {r0 r1 r2 : ℝ}
    (hx : DifferentiableAt ℝ x p) (h0 : deriv (fun u => x (u, p.2) 0) p.1 = r0)
    (h1 : deriv (fun u => x (u, p.2) 1) p.1 = r1) (h2 : deriv (fun u => x (u, p.2) 2) p.1 = r2) :
    surfDu x p = ![r0, r1, r2] := by
  funext i
  have hi : surfDu x p i = deriv (fun u => x (u, p.2) i) p.1 :=
    (((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p hx.hasFDerivAt).comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv.symm
  rw [hi]; fin_cases i <;> assumption

private lemma surfDv_eq_of_deriv {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {r0 r1 r2 : ℝ}
    (hx : DifferentiableAt ℝ x p) (h0 : deriv (fun v => x (p.1, v) 0) p.2 = r0)
    (h1 : deriv (fun v => x (p.1, v) 1) p.2 = r1) (h2 : deriv (fun v => x (p.1, v) 2) p.2 = r2) :
    surfDv x p = ![r0, r1, r2] := by
  funext i
  have hi : surfDv x p i = deriv (fun v => x (p.1, v) i) p.2 :=
    (((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp p hx.hasFDerivAt).comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv.symm
  rw [hi]; fin_cases i <;> assumption

private lemma deriv_poly3_eq {f : ℝ → ℝ} {x y : ℝ} (a b c d : ℝ)
    (hf : ∀ t, f t = a * t ^ 3 + b * t ^ 2 + c * t + d)
    (hy : 3 * a * x ^ 2 + 2 * b * x + c = y) : deriv f x = y := by
  have h3 : HasDerivAt (fun t : ℝ => a * t ^ 3) (a * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul a
  have h2 : HasDerivAt (fun t : ℝ => b * t ^ 2) (b * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul b
  have hd : deriv (fun t : ℝ => a * t ^ 3 + b * t ^ 2 + c * t + d) x =
      a * (3 * x ^ 2) + b * (2 * x) + c * 1 + 0 :=
    (((h3.add h2).add ((hasDerivAt_id x).const_mul c)).add (hasDerivAt_const x d)).deriv
  rw [show f = fun t => a * t ^ 3 + b * t ^ 2 + c * t + d from funext hf, hd]; linarith

private lemma contDiff_vec3 {f0 f1 f2 : ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ ⊤ f0) (h1 : ContDiff ℝ ⊤ f1) (h2 : ContDiff ℝ ⊤ f2) :
    ContDiff ℝ ⊤ (fun p => ![f0 p, f1 p, f2 p]) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma unitNormal_eq_of_normalCross {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {c r : ℝ} {v : Vec3}
    (hnc : normalCross x p = c • v) (hr : 0 ≤ r)
    (hnn : lorentzInner (normalCross x p) (normalCross x p) = r ^ 2) :
    unitNormal x p = (r⁻¹ * c) • v := by
  rw [unitNormal_eq, hnn, Real.sqrt_sq hr, hnc, smul_smul]

private lemma lorentzInner_smul_vec3 (a x0 x1 x2 y0 y1 y2 : ℝ) :
    lorentzInner (a • ![x0, x1, x2]) ![y0, y1, y2] = a * (-x0 * y0 + x1 * y1 + x2 * y2) := by
  simp [lorentzInner_eq]; ring

private lemma canonical_neg_bundle {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {w : ℝ} (hw : 0 < w)
    (hE : fffE x p = -w) (hF : fffF x p = 0) (hG : fffG x p = w)
    (hL : sffL x p = -1) (hM : sffM x p = 0) (hN : sffN x p = -1) :
    IsMinimalAt x p ∧ gaussCurvature x p = -(w ^ 2)⁻¹ ∧ IsCanonicalNegAt x p := by
  have hwne : w ≠ 0 := hw.ne'
  have hmin : IsMinimalAt x p := by
    rw [isMinimalAt_iff, meanCurvature_eq, hE, hF, hG, hL, hM, hN]; ring
  have hK : gaussCurvature x p = -(w ^ 2)⁻¹ := by
    rw [gaussCurvature_eq, hE, hF, hG, hL, hM, hN]; field_simp; ring
  have hsqrt : Real.sqrt (-gaussCurvature x p) = w⁻¹ := by
    rw [hK, neg_neg, show (w ^ 2)⁻¹ = (w⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact ⟨hmin, hK, by rw [hK]; exact neg_lt_zero.mpr (by positivity),
    by rw [hE, hG]; ring, by rw [hG, hsqrt, inv_inv], hF, hL, hM, hN⟩

private lemma canonical_pos_bundle {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {w : ℝ} (hw : 0 < w)
    (hE : fffE x p = w) (hF : fffF x p = 0) (hG : fffG x p = -w)
    (hL : sffL x p = 0) (hM : sffM x p = 1) (hN : sffN x p = 0) :
    IsMinimalAt x p ∧ gaussCurvature x p = (w ^ 2)⁻¹ ∧ IsCanonicalPosAt x p := by
  have hwne : w ≠ 0 := hw.ne'
  have hmin : IsMinimalAt x p := by
    rw [isMinimalAt_iff, meanCurvature_eq, hE, hF, hG, hL, hM, hN]; ring
  have hK : gaussCurvature x p = (w ^ 2)⁻¹ := by
    rw [gaussCurvature_eq, hE, hF, hG, hL, hM, hN]; field_simp; ring
  have hsqrt : Real.sqrt (gaussCurvature x p) = w⁻¹ := by
    rw [hK, show (w ^ 2)⁻¹ = (w⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact ⟨hmin, hK, by rw [hK]; positivity,
    by rw [hE, hG]; ring, by rw [hE, hsqrt, inv_inv], hF, hL, hM, hN⟩

private lemma homothetyInvariantI1_of_enneper_K {x : ℝ × ℝ → Vec3} {q : ℝ × ℝ} {c : ℝ}
    (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) (hc_abs : |c| = 16)
    (hE : fffE x q = (if c < 0 then -1 else 1) * (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4)
    (hF : fffF x q = 0)
    (hG : fffG x q = (if c < 0 then 1 else -1) * (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4)
    (hK_all : ∀ p : ℝ × ℝ, p.1 ^ 2 - p.2 ^ 2 ≠ 1 →
      gaussCurvature x p = c / (p.1 ^ 2 - p.2 ^ 2 - 1) ^ 4) :
    homothetyInvariantI1 x q = 16 * (q.1 ^ 2 - q.2 ^ 2) := by
  have hw : q.1 ^ 2 - q.2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  let fK : ℝ × ℝ → ℝ := fun p => c / (p.1 ^ 2 - p.2 ^ 2 - 1) ^ 4
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ^ 2 - p.2 ^ 2 ≠ 1} :=
    isOpen_ne.preimage (f := fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) (by fun_prop)
  have hev : gaussCurvature x =ᶠ[nhds q] fK :=
    Filter.Eventually.mono (hopen.mem_nhds hq) fun p hp => hK_all p hp
  have hfK_d : DifferentiableAt ℝ fK q := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2 - 1) ^ 4) q := by fun_prop
    exact ((differentiableAt_const (c := c) : DifferentiableAt ℝ (fun _ : ℝ × ℝ => c) q).mul
      (h1.inv (pow_ne_zero 4 hw))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => div_eq_mul_inv _ _)
  have hKu : fderiv ℝ (gaussCurvature x) q (1, 0) =
      -8 * c * q.1 / (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 5 := by
    rw [hev.fderiv_eq, fderiv_one_zero_eq_deriv hfK_d]
    have hb : HasDerivAt (fun u : ℝ => u ^ 2 - q.2 ^ 2 - 1) (2 * q.1) q.1 := by
      convert ((hasDerivAt_pow 2 q.1).sub (hasDerivAt_const q.1 (q.2 ^ 2))).sub
        (hasDerivAt_const q.1 1) using 1; ring
    have hd := (hasDerivAt_const q.1 c).div (hb.pow 4) (pow_ne_zero 4 hw)
    change deriv ((fun _ => c) / (fun u => u ^ 2 - q.2 ^ 2 - 1) ^ 4) q.1 = _
    rw [hd.deriv]; simp only [Pi.pow_apply]; field_simp; ring
  have hKv : fderiv ℝ (gaussCurvature x) q (0, 1) =
      8 * c * q.2 / (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 5 := by
    rw [hev.fderiv_eq, fderiv_zero_one_eq_deriv hfK_d]
    have hb : HasDerivAt (fun v : ℝ => q.1 ^ 2 - v ^ 2 - 1) (-2 * q.2) q.2 := by
      convert ((hasDerivAt_const q.2 (q.1 ^ 2)).sub (hasDerivAt_pow 2 q.2)).sub
        (hasDerivAt_const q.2 1) using 1; ring
    have hd := (hasDerivAt_const q.2 c).div (hb.pow 4) (pow_ne_zero 4 hw)
    change deriv ((fun _ => c) / (fun v => q.1 ^ 2 - v ^ 2 - 1) ^ 4) q.2 = _
    rw [hd.deriv]; simp only [Pi.pow_apply]; field_simp; ring
  simp only [homothetyInvariantI1_eq, gradKNormSq_eq, hKu, hKv, hE, hF, hG, hK_all q hq]
  split_ifs with hlt
  · rw [show c = -16 by linarith [abs_of_neg hlt]]; field_simp; ring
  · rw [show c = 16 by linarith [abs_of_nonneg (not_lt.mp hlt)]]; field_simp; ring

private lemma homothetyInvariantI1_of_inv_u4 {x : ℝ × ℝ → Vec3} {p : ℝ × ℝ} {sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) (hp : 0 < p.1)
    (hE : fffE x p = sgn * p.1 ^ 2) (hF : fffF x p = 0) (hG : fffG x p = -sgn * p.1 ^ 2)
    (hK_all : ∀ q : ℝ × ℝ, 0 < q.1 → gaussCurvature x q = sgn * (q.1 ^ 4)⁻¹) :
    homothetyInvariantI1 x p = 16 := by
  have hpne : p.1 ≠ 0 := hp.ne'
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h] at hsgn; norm_num at hsgn
  let fK : ℝ × ℝ → ℝ := fun q => sgn * (q.1 ^ 4)⁻¹
  have hev : gaussCurvature x =ᶠ[nhds p] fK :=
    Filter.Eventually.mono ((isOpen_Ioi.preimage continuous_fst).mem_nhds hp) fun q hq =>
      hK_all q hq
  have hfK_d : DifferentiableAt ℝ fK p :=
    (differentiableAt_const (c := sgn) : DifferentiableAt ℝ (fun _ : ℝ × ℝ => sgn) p).mul
      ((differentiableAt_fst.pow 4).inv (pow_ne_zero 4 hpne))
  have hKu : fderiv ℝ (gaussCurvature x) p (1, 0) = -4 * sgn / p.1 ^ 5 := by
    rw [hev.fderiv_eq, fderiv_one_zero_eq_deriv hfK_d]
    have h1 : deriv (fun u : ℝ => sgn * (u ^ 4)⁻¹) p.1 =
        sgn * (-(↑4 * p.1 ^ (4 - 1)) / (p.1 ^ 4) ^ 2) :=
      (((hasDerivAt_pow 4 p.1).inv (pow_ne_zero 4 hpne)).const_mul sgn).deriv
    change deriv (fun u : ℝ => sgn * (u ^ 4)⁻¹) p.1 = _
    rw [h1]; field_simp
  have hKv : fderiv ℝ (gaussCurvature x) p (0, 1) = 0 := by
    rw [hev.fderiv_eq, fderiv_zero_one_eq_deriv hfK_d]
    change deriv (fun _ : ℝ => sgn * (p.1 ^ 4)⁻¹) p.2 = 0
    exact deriv_const p.2 _
  simp only [homothetyInvariantI1_eq, gradKNormSq_eq, hKu, hKv, hE, hF, hG, hK_all p hp]
  field_simp; rw [hsgn]; ring

/-! ### 4. Exact Computations on `enneperNeg` and `enneperPos` -/

/-- The classical timelike Enneper surface of negative Gauss curvature is smooth ($C^\infty$). -/
theorem contDiff_enneperNeg : ContDiff ℝ ⊤ enneperNeg := by apply contDiff_vec3 <;> fun_prop

/-- The classical timelike Enneper surface of positive Gauss curvature is smooth ($C^\infty$). -/
theorem contDiff_enneperPos : ContDiff ℝ ⊤ enneperPos := by apply contDiff_vec3 <;> fun_prop

/-- `enneperNeg` is a cubic polynomial parametrization of total degree $3$. -/
theorem isCubicPolynomialParam_enneperNeg : IsCubicPolynomialParam enneperNeg := by
  refine ⟨![cubicPoly (-1 / 6) 0 (-1 / 2) 0 0 0 0 (-1 / 2) 0,
            cubicPoly 0 (-1 / 2) 0 (-1 / 6) 0 0 0 0 (1 / 2),
            cubicPoly 0 0 0 0 (1 / 2) 0 (1 / 2) 0 0], ?_, ?_, ?_⟩
  · intro i q; fin_cases i <;> simp [enneperNeg_eq, eval_cubicPoly] <;> ring
  · intro i; fin_cases i <;> exact totalDegree_cubicPoly_le _ _ _ _ _ _ _ _ _
  · exact ⟨0, totalDegree_cubicPoly_eq_three (Or.inl (by norm_num))⟩

/-- `enneperPos` is a cubic polynomial parametrization of total degree $3$. -/
theorem isCubicPolynomialParam_enneperPos : IsCubicPolynomialParam enneperPos := by
  refine ⟨![cubicPoly 0 (-1 / 2) 0 (-1 / 6) 0 0 0 0 (-1 / 2),
            cubicPoly (-1 / 6) 0 (-1 / 2) 0 0 0 0 (1 / 2) 0,
            cubicPoly 0 0 0 0 0 1 0 0 0], ?_, ?_, ?_⟩
  · intro i q; fin_cases i <;> simp [enneperPos_eq, eval_cubicPoly] <;> ring
  · intro i; fin_cases i <;> exact totalDegree_cubicPoly_le _ _ _ _ _ _ _ _ _
  · exact ⟨0, totalDegree_cubicPoly_eq_three (Or.inr (by norm_num))⟩

private lemma surfDu_enneperNeg (q : ℝ × ℝ) :
    surfDu enneperNeg q = ![-(q.1 ^ 2 + q.2 ^ 2 + 1) / 2, -q.1 * q.2, q.1] :=
  surfDu_eq_of_deriv (contDiff_enneperNeg.differentiable (by simp) q)
    (deriv_poly3_eq (-1 / 6) 0 (-(q.2 ^ 2 + 1) / 2) 0 (fun t => by simp [enneperNeg_eq]; ring)
      (by ring))
    (deriv_poly3_eq 0 (-q.2 / 2) 0 (-(q.2 / 6) * (q.2 ^ 2 - 3))
      (fun t => by simp [enneperNeg_eq]; ring) (by ring))
    (deriv_poly3_eq 0 (1 / 2) 0 (q.2 ^ 2 / 2) (fun t => by simp [enneperNeg_eq]; ring) (by ring))

private lemma surfDv_enneperNeg (q : ℝ × ℝ) :
    surfDv enneperNeg q = ![-q.1 * q.2, -(q.1 ^ 2 + q.2 ^ 2 - 1) / 2, q.2] :=
  surfDv_eq_of_deriv (contDiff_enneperNeg.differentiable (by simp) q)
    (deriv_poly3_eq 0 (-q.1 / 2) 0 (-(q.1 / 6) * (q.1 ^ 2 + 3))
      (fun t => by simp [enneperNeg_eq]; ring) (by ring))
    (deriv_poly3_eq (-1 / 6) 0 (-(q.1 ^ 2 - 1) / 2) 0 (fun t => by simp [enneperNeg_eq]; ring)
      (by ring))
    (deriv_poly3_eq 0 (1 / 2) 0 (q.1 ^ 2 / 2) (fun t => by simp [enneperNeg_eq]; ring) (by ring))

private lemma surfD2_enneperNeg (q : ℝ × ℝ) :
    surfDuu enneperNeg q = ![-q.1, -q.2, 1] ∧
    surfDuv enneperNeg q = ![-q.2, -q.1, 0] ∧
    surfDvv enneperNeg q = ![-q.1, -q.2, 1] := by
  have hdu_fn : surfDu enneperNeg = fun p => ![-(p.1 ^ 2 + p.2 ^ 2 + 1) / 2, -p.1 * p.2, p.1] :=
    funext surfDu_enneperNeg
  have hdv_fn : surfDv enneperNeg = fun p => ![-p.1 * p.2, -(p.1 ^ 2 + p.2 ^ 2 - 1) / 2, p.2] :=
    funext surfDv_enneperNeg
  have hdu_d : DifferentiableAt ℝ (surfDu enneperNeg) q :=
    hdu_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) q
  have hdv_d : DifferentiableAt ℝ (surfDv enneperNeg) q :=
    hdv_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) q
  refine ⟨surfDu_eq_of_deriv hdu_d ?_ ?_ ?_, surfDv_eq_of_deriv hdu_d ?_ ?_ ?_,
    surfDv_eq_of_deriv hdv_d ?_ ?_ ?_⟩
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.2 ^ 2 + 1) / 2)
      (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 (-q.2) 0 (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.1 ^ 2 + 1) / 2)
      (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 (-q.1) 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 0 q.1 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 (-q.1) 0 (fun t => by simp [hdv_fn]) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.1 ^ 2 - 1) / 2)
      (fun t => by simp [hdv_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdv_fn]) (by ring)

/-- First fundamental form coefficient $E$ of `enneperNeg`. -/
theorem fffE_enneperNeg (q : ℝ × ℝ) : fffE enneperNeg q = -(q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by
  simp [fffE_eq, surfDu_enneperNeg, lorentzInner_eq]; ring

/-- First fundamental form coefficient $F$ of `enneperNeg`. -/
theorem fffF_enneperNeg (q : ℝ × ℝ) : fffF enneperNeg q = 0 := by
  simp [fffF_eq, surfDu_enneperNeg, surfDv_enneperNeg, lorentzInner_eq]; ring

/-- First fundamental form coefficient $G$ of `enneperNeg`. -/
theorem fffG_enneperNeg (q : ℝ × ℝ) : fffG enneperNeg q = (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by
  simp [fffG_eq, surfDv_enneperNeg, lorentzInner_eq]; ring

/-- Regular timelike locus of `enneperNeg`: $u^2 - v^2 \neq 1$. -/
theorem isTimelikeAt_enneperNeg_iff (q : ℝ × ℝ) :
    IsTimelikeAt enneperNeg q ↔ q.1 ^ 2 - q.2 ^ 2 ≠ 1 := by
  rw [isTimelikeAt_iff, fffE_enneperNeg, fffF_enneperNeg, fffG_enneperNeg,
    show -(q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 * ((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4) - 0 ^ 2 =
      -((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2) ^ 2 / 16 by ring]
  refine ⟨fun h heq => by rw [sub_eq_zero.mpr heq] at h; norm_num at h, fun hne => ?_⟩
  have := sub_ne_zero.mpr hne; have : 0 < ((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2) ^ 2 := by positivity
  linarith

/-- `enneperNeg` is parametrized by isothermal coordinates. -/
theorem isIsothermalAt_enneperNeg (q : ℝ × ℝ) : IsIsothermalAt enneperNeg q := by
  rw [isIsothermalAt_iff, fffE_enneperNeg, fffF_enneperNeg, fffG_enneperNeg]; exact ⟨by ring, rfl⟩

private lemma enneperNeg_curv_bundle {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsMinimalAt enneperNeg q ∧
    gaussCurvature enneperNeg q = -(((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4) ^ 2)⁻¹ ∧
    IsCanonicalNegAt enneperNeg q := by
  have hw : q.1 ^ 2 - q.2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hnc : normalCross enneperNeg q =
      ((q.1 ^ 2 - q.2 ^ 2 - 1) / 4) • ![-2 * q.1, -2 * q.2, q.1 ^ 2 - q.2 ^ 2 + 1] := by
    funext i; fin_cases i <;>
      simp [normalCross_eq, lorentzCross_eq, surfDu_enneperNeg, surfDv_enneperNeg] <;> ring
  have hU := unitNormal_eq_of_normalCross hnc (r := (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4)
    (by positivity) (by rw [hnc]; simp [lorentzInner_eq]; ring)
  obtain ⟨hduu, hduv, hdvv⟩ := surfD2_enneperNeg q
  have hw_pos : 0 < (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by positivity
  exact canonical_neg_bundle hw_pos (by rw [fffE_enneperNeg]; ring) (fffF_enneperNeg q)
    (fffG_enneperNeg q)
    (by rw [sffL_eq, hU, hduu, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffM_eq, hU, hduv, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffN_eq, hU, hdvv, lorentzInner_smul_vec3]; field_simp; ring)

/-- `enneperNeg` is a minimal surface at every regular timelike point. -/
theorem isMinimalAt_enneperNeg {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsMinimalAt enneperNeg q := (enneperNeg_curv_bundle hq).1

/-- Gauss curvature of `enneperNeg`: $K(u, v) = -16 / (u^2 - v^2 - 1)^4$. -/
theorem gaussCurvature_enneperNeg {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    gaussCurvature enneperNeg q = -16 / (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 4 := by
  have hw : q.1 ^ 2 - q.2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [(enneperNeg_curv_bundle hq).2.1]; field_simp; ring

/-- `enneperNeg` is in negative-curvature canonical parameters at every regular timelike point. -/
theorem isCanonicalNegAt_enneperNeg {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsCanonicalNegAt enneperNeg q := (enneperNeg_curv_bundle hq).2.2

/-- Exact value of $I_1$ on `enneperNeg`: $I_1(u, v) = 16 (u^2 - v^2)$. -/
theorem homothetyInvariantI1_enneperNeg {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    homothetyInvariantI1 enneperNeg q = 16 * (q.1 ^ 2 - q.2 ^ 2) :=
  homothetyInvariantI1_of_enneper_K (c := -16) hq (by norm_num)
    (by rw [fffE_enneperNeg]; norm_num) (fffF_enneperNeg q)
    (by rw [fffG_enneperNeg]; norm_num) (fun _ hp => gaussCurvature_enneperNeg hp)

/-- On the entire regular timelike locus of `enneperNeg`, $I_1 \neq 16$. -/
theorem homothetyInvariantI1_enneperNeg_ne_16 {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    homothetyInvariantI1 enneperNeg q ≠ 16 := by
  rw [homothetyInvariantI1_enneperNeg hq]; intro h; exact hq (by linarith)

private lemma surfDu_enneperPos (q : ℝ × ℝ) :
    surfDu enneperPos q = ![-q.1 * q.2, -(q.1 ^ 2 + q.2 ^ 2 - 1) / 2, q.2] :=
  surfDu_eq_of_deriv (contDiff_enneperPos.differentiable (by simp) q)
    (deriv_poly3_eq 0 (-q.2 / 2) 0 (-(q.2 / 6) * (q.2 ^ 2 + 3))
      (fun t => by simp [enneperPos_eq]; ring) (by ring))
    (deriv_poly3_eq (-1 / 6) 0 (-(q.2 ^ 2 - 1) / 2) 0 (fun t => by simp [enneperPos_eq]; ring)
      (by ring))
    (deriv_poly3_eq 0 0 q.2 0 (fun t => by simp [enneperPos_eq]; ring) (by ring))

private lemma surfDv_enneperPos (q : ℝ × ℝ) :
    surfDv enneperPos q = ![-(q.1 ^ 2 + q.2 ^ 2 + 1) / 2, -q.1 * q.2, q.1] :=
  surfDv_eq_of_deriv (contDiff_enneperPos.differentiable (by simp) q)
    (deriv_poly3_eq (-1 / 6) 0 (-(q.1 ^ 2 + 1) / 2) 0 (fun t => by simp [enneperPos_eq]; ring)
      (by ring))
    (deriv_poly3_eq 0 (-q.1 / 2) 0 (-(q.1 / 6) * (q.1 ^ 2 - 3))
      (fun t => by simp [enneperPos_eq]; ring) (by ring))
    (deriv_poly3_eq 0 0 q.1 0 (fun t => by simp [enneperPos_eq]) (by ring))

private lemma surfD2_enneperPos (q : ℝ × ℝ) :
    surfDuu enneperPos q = ![-q.2, -q.1, 0] ∧
    surfDuv enneperPos q = ![-q.1, -q.2, 1] ∧
    surfDvv enneperPos q = ![-q.2, -q.1, 0] := by
  have hdu_fn : surfDu enneperPos = fun p => ![-p.1 * p.2, -(p.1 ^ 2 + p.2 ^ 2 - 1) / 2, p.2] :=
    funext surfDu_enneperPos
  have hdv_fn : surfDv enneperPos = fun p => ![-(p.1 ^ 2 + p.2 ^ 2 + 1) / 2, -p.1 * p.2, p.1] :=
    funext surfDv_enneperPos
  have hdu_d : DifferentiableAt ℝ (surfDu enneperPos) q :=
    hdu_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) q
  have hdv_d : DifferentiableAt ℝ (surfDv enneperPos) q :=
    hdv_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) q
  refine ⟨surfDu_eq_of_deriv hdu_d ?_ ?_ ?_, surfDv_eq_of_deriv hdu_d ?_ ?_ ?_,
    surfDv_eq_of_deriv hdv_d ?_ ?_ ?_⟩
  · exact deriv_poly3_eq 0 0 (-q.2) 0 (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.2 ^ 2 - 1) / 2)
      (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 0 q.2 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 (-q.1) 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.1 ^ 2 - 1) / 2)
      (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(q.1 ^ 2 + 1) / 2)
      (fun t => by simp [hdv_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 (-q.1) 0 (fun t => by simp [hdv_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 0 q.1 (fun t => by simp [hdv_fn]) (by ring)

/-- First fundamental form coefficient $E$ of `enneperPos`. -/
theorem fffE_enneperPos (q : ℝ × ℝ) : fffE enneperPos q = (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by
  simp [fffE_eq, surfDu_enneperPos, lorentzInner_eq]; ring

/-- First fundamental form coefficient $F$ of `enneperPos`. -/
theorem fffF_enneperPos (q : ℝ × ℝ) : fffF enneperPos q = 0 := by
  simp [fffF_eq, surfDu_enneperPos, surfDv_enneperPos, lorentzInner_eq]; ring

/-- First fundamental form coefficient $G$ of `enneperPos`. -/
theorem fffG_enneperPos (q : ℝ × ℝ) : fffG enneperPos q = -(q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by
  simp [fffG_eq, surfDv_enneperPos, lorentzInner_eq]; ring

/-- Regular timelike locus of `enneperPos`: $u^2 - v^2 \neq 1$. -/
theorem isTimelikeAt_enneperPos_iff (q : ℝ × ℝ) :
    IsTimelikeAt enneperPos q ↔ q.1 ^ 2 - q.2 ^ 2 ≠ 1 := by
  rw [isTimelikeAt_iff, fffE_enneperPos, fffF_enneperPos, fffG_enneperPos,
    show (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 * (-(q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4) - 0 ^ 2 =
      -((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2) ^ 2 / 16 by ring]
  refine ⟨fun h heq => by rw [sub_eq_zero.mpr heq] at h; norm_num at h, fun hne => ?_⟩
  have := sub_ne_zero.mpr hne; have : 0 < ((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2) ^ 2 := by positivity
  linarith

/-- `enneperPos` is parametrized by isothermal coordinates. -/
theorem isIsothermalAt_enneperPos (q : ℝ × ℝ) : IsIsothermalAt enneperPos q := by
  rw [isIsothermalAt_iff, fffE_enneperPos, fffF_enneperPos, fffG_enneperPos]; exact ⟨by ring, rfl⟩

private lemma enneperPos_curv_bundle {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsMinimalAt enneperPos q ∧
    gaussCurvature enneperPos q = (((q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4) ^ 2)⁻¹ ∧
    IsCanonicalPosAt enneperPos q := by
  have hw : q.1 ^ 2 - q.2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hnc : normalCross enneperPos q =
      (-(q.1 ^ 2 - q.2 ^ 2 - 1) / 4) • ![-2 * q.1, -2 * q.2, q.1 ^ 2 - q.2 ^ 2 + 1] := by
    funext i; fin_cases i <;>
      simp [normalCross_eq, lorentzCross_eq, surfDu_enneperPos, surfDv_enneperPos] <;> ring
  have hU := unitNormal_eq_of_normalCross hnc (r := (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4)
    (by positivity) (by rw [hnc]; simp [lorentzInner_eq]; ring)
  obtain ⟨hduu, hduv, hdvv⟩ := surfD2_enneperPos q
  have hw_pos : 0 < (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 2 / 4 := by positivity
  exact canonical_pos_bundle hw_pos (fffE_enneperPos q) (fffF_enneperPos q)
    (by rw [fffG_enneperPos]; ring)
    (by rw [sffL_eq, hU, hduu, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffM_eq, hU, hduv, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffN_eq, hU, hdvv, lorentzInner_smul_vec3]; field_simp; ring)

/-- `enneperPos` is a minimal surface at every regular timelike point. -/
theorem isMinimalAt_enneperPos {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsMinimalAt enneperPos q := (enneperPos_curv_bundle hq).1

/-- Gauss curvature of `enneperPos`: $K(u, v) = 16 / (u^2 - v^2 - 1)^4$. -/
theorem gaussCurvature_enneperPos {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    gaussCurvature enneperPos q = 16 / (q.1 ^ 2 - q.2 ^ 2 - 1) ^ 4 := by
  have hw : q.1 ^ 2 - q.2 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [(enneperPos_curv_bundle hq).2.1]; field_simp; ring

/-- `enneperPos` is in positive-curvature canonical parameters at every regular timelike point. -/
theorem isCanonicalPosAt_enneperPos {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    IsCanonicalPosAt enneperPos q := (enneperPos_curv_bundle hq).2.2

/-- Exact value of $I_1$ on `enneperPos`: $I_1(u, v) = 16 (u^2 - v^2)$. -/
theorem homothetyInvariantI1_enneperPos {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    homothetyInvariantI1 enneperPos q = 16 * (q.1 ^ 2 - q.2 ^ 2) :=
  homothetyInvariantI1_of_enneper_K (c := 16) hq (by norm_num)
    (by rw [fffE_enneperPos]; norm_num) (fffF_enneperPos q)
    (by rw [fffG_enneperPos]; norm_num) (fun _ hp => gaussCurvature_enneperPos hp)

/-- On the entire regular timelike locus of `enneperPos`, $I_1 \neq 16$. -/
theorem homothetyInvariantI1_enneperPos_ne_16 {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    homothetyInvariantI1 enneperPos q ≠ 16 := by
  rw [homothetyInvariantI1_enneperPos hq]; intro h; exact hq (by linarith)

/-! ### 5. Explicit Cubic Minimal Counterexamples and Public Disproofs -/

/-- Explicit cubic minimal timelike surface of negative Gauss curvature $K(u, v) = -u^{-4}$ in
canonical parameters with constant invariant $I_1 = 16$, refuting Theorem 4.4. -/
noncomputable def cubicCounterexampleNeg (p : ℝ × ℝ) : Vec3 :=
  ![(p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 + 3),
    (p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 - 3),
    p.1 * p.2]

/-- Explicit cubic minimal timelike surface of positive Gauss curvature $K(u, v) = u^{-4}$ in
canonical parameters with constant invariant $I_1 = 16$, refuting Remark 4.1. -/
noncomputable def cubicCounterexamplePos (p : ℝ × ℝ) : Vec3 :=
  ![-(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 + 3),
    -(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 - 3),
    (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)]

/-- `cubicCounterexampleNeg` is smooth ($C^\infty$). -/
theorem contDiff_cubicCounterexampleNeg : ContDiff ℝ ⊤ cubicCounterexampleNeg := by
  apply contDiff_vec3 <;> fun_prop

/-- `cubicCounterexamplePos` is smooth ($C^\infty$). -/
theorem contDiff_cubicCounterexamplePos : ContDiff ℝ ⊤ cubicCounterexamplePos := by
  apply contDiff_vec3 <;> fun_prop

/-- `cubicCounterexampleNeg` is a cubic polynomial parametrization of total degree $3$. -/
theorem isCubicPolynomialParam_cubicCounterexampleNeg :
    IsCubicPolynomialParam cubicCounterexampleNeg := by
  refine ⟨![cubicPoly (1 / 6) 0 (1 / 2) 0 0 0 0 (1 / 2) 0,
            cubicPoly (1 / 6) 0 (1 / 2) 0 0 0 0 (-1 / 2) 0,
            cubicPoly 0 0 0 0 0 1 0 0 0], ?_, ?_, ?_⟩
  · intro i q; fin_cases i <;> simp [cubicCounterexampleNeg, eval_cubicPoly] <;> ring
  · intro i; fin_cases i <;> exact totalDegree_cubicPoly_le _ _ _ _ _ _ _ _ _
  · exact ⟨0, totalDegree_cubicPoly_eq_three (Or.inl (by norm_num))⟩

/-- `cubicCounterexamplePos` is a cubic polynomial parametrization of total degree $3$. -/
theorem isCubicPolynomialParam_cubicCounterexamplePos :
    IsCubicPolynomialParam cubicCounterexamplePos := by
  refine ⟨![cubicPoly 0 (-1 / 2) 0 (-1 / 6) 0 0 0 0 (-1 / 2),
            cubicPoly 0 (-1 / 2) 0 (-1 / 6) 0 0 0 0 (1 / 2),
            cubicPoly 0 0 0 0 (1 / 2) 0 (1 / 2) 0 0], ?_, ?_, ?_⟩
  · intro i q; fin_cases i <;> simp [cubicCounterexamplePos, eval_cubicPoly] <;> ring
  · intro i; fin_cases i <;> exact totalDegree_cubicPoly_le _ _ _ _ _ _ _ _ _
  · exact ⟨0, totalDegree_cubicPoly_eq_three (Or.inr (by norm_num))⟩

private lemma surfDu_cubicCounterexampleNeg (p : ℝ × ℝ) :
    surfDu cubicCounterexampleNeg p =
      ![(p.1 ^ 2 + p.2 ^ 2 + 1) / 2, (p.1 ^ 2 + p.2 ^ 2 - 1) / 2, p.2] :=
  surfDu_eq_of_deriv (contDiff_cubicCounterexampleNeg.differentiable (by simp) p)
    (deriv_poly3_eq (1 / 6) 0 ((p.2 ^ 2 + 1) / 2) 0
      (fun t => by simp [cubicCounterexampleNeg]; ring) (by ring))
    (deriv_poly3_eq (1 / 6) 0 ((p.2 ^ 2 - 1) / 2) 0
      (fun t => by simp [cubicCounterexampleNeg]; ring) (by ring))
    (deriv_poly3_eq 0 0 p.2 0 (fun t => by simp [cubicCounterexampleNeg]; ring) (by ring))

private lemma surfDv_cubicCounterexampleNeg (p : ℝ × ℝ) :
    surfDv cubicCounterexampleNeg p = ![p.1 * p.2, p.1 * p.2, p.1] :=
  surfDv_eq_of_deriv (contDiff_cubicCounterexampleNeg.differentiable (by simp) p)
    (deriv_poly3_eq 0 (p.1 / 2) 0 ((p.1 / 6) * (p.1 ^ 2 + 3))
      (fun t => by simp [cubicCounterexampleNeg]; ring) (by ring))
    (deriv_poly3_eq 0 (p.1 / 2) 0 ((p.1 / 6) * (p.1 ^ 2 - 3))
      (fun t => by simp [cubicCounterexampleNeg]; ring) (by ring))
    (deriv_poly3_eq 0 0 p.1 0 (fun t => by simp [cubicCounterexampleNeg]) (by ring))

private lemma surfD2_cubicCounterexampleNeg (p : ℝ × ℝ) :
    surfDuu cubicCounterexampleNeg p = ![p.1, p.1, 0] ∧
    surfDuv cubicCounterexampleNeg p = ![p.2, p.2, 1] ∧
    surfDvv cubicCounterexampleNeg p = ![p.1, p.1, 0] := by
  have hdu_fn : surfDu cubicCounterexampleNeg =
      fun q => ![(q.1 ^ 2 + q.2 ^ 2 + 1) / 2, (q.1 ^ 2 + q.2 ^ 2 - 1) / 2, q.2] :=
    funext surfDu_cubicCounterexampleNeg
  have hdv_fn : surfDv cubicCounterexampleNeg = fun q => ![q.1 * q.2, q.1 * q.2, q.1] :=
    funext surfDv_cubicCounterexampleNeg
  have hdu_d : DifferentiableAt ℝ (surfDu cubicCounterexampleNeg) p :=
    hdu_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) p
  have hdv_d : DifferentiableAt ℝ (surfDv cubicCounterexampleNeg) p :=
    hdv_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) p
  refine ⟨surfDu_eq_of_deriv hdu_d ?_ ?_ ?_, surfDv_eq_of_deriv hdu_d ?_ ?_ ?_,
    surfDv_eq_of_deriv hdv_d ?_ ?_ ?_⟩
  · exact deriv_poly3_eq 0 (1 / 2) 0 ((p.2 ^ 2 + 1) / 2) (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 (1 / 2) 0 ((p.2 ^ 2 - 1) / 2) (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 0 p.2 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 (1 / 2) 0 ((p.1 ^ 2 + 1) / 2) (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 (1 / 2) 0 ((p.1 ^ 2 - 1) / 2) (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 p.1 0 (fun t => by simp [hdv_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 p.1 0 (fun t => by simp [hdv_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 0 p.1 (fun t => by simp [hdv_fn]) (by ring)

/-- First fundamental form coefficients of `cubicCounterexampleNeg`: $E = -u^2, F = 0, G = u^2$. -/
theorem fff_cubicCounterexampleNeg (p : ℝ × ℝ) :
    fffE cubicCounterexampleNeg p = -p.1 ^ 2 ∧
    fffF cubicCounterexampleNeg p = 0 ∧
    fffG cubicCounterexampleNeg p = p.1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fffE_eq, surfDu_cubicCounterexampleNeg, lorentzInner_eq]; ring
  · simp [fffF_eq, surfDu_cubicCounterexampleNeg, surfDv_cubicCounterexampleNeg, lorentzInner_eq]
    ring
  · simp [fffG_eq, surfDv_cubicCounterexampleNeg, lorentzInner_eq]; ring

/-- On $\{u > 0\}$, `cubicCounterexampleNeg` is timelike, isothermal, minimal, has
$K = -u^{-4}$, is in negative-curvature canonical parameters, and has constant $I_1 = 16$. -/
theorem cubicCounterexampleNeg_properties {p : ℝ × ℝ} (hp : 0 < p.1) :
    IsTimelikeAt cubicCounterexampleNeg p ∧ IsIsothermalAt cubicCounterexampleNeg p ∧
    IsMinimalAt cubicCounterexampleNeg p ∧ gaussCurvature cubicCounterexampleNeg p = -(p.1 ^ 4)⁻¹ ∧
    IsCanonicalNegAt cubicCounterexampleNeg p ∧
    homothetyInvariantI1 cubicCounterexampleNeg p = 16 := by
  have hpne : p.1 ≠ 0 := hp.ne'
  obtain ⟨hE, hF, hG⟩ := fff_cubicCounterexampleNeg p
  have hnc : normalCross cubicCounterexampleNeg p =
      p.1 • ![-(p.1 ^ 2 - p.2 ^ 2 - 1) / 2, -(p.1 ^ 2 - p.2 ^ 2 + 1) / 2, p.2] := by
    funext i; fin_cases i <;>
      simp [normalCross_eq, lorentzCross_eq, surfDu_cubicCounterexampleNeg,
        surfDv_cubicCounterexampleNeg] <;> ring
  have hU := unitNormal_eq_of_normalCross hnc (r := p.1 ^ 2) (sq_nonneg _)
    (by rw [hnc]; simp [lorentzInner_eq]; ring)
  obtain ⟨hduu, hduv, hdvv⟩ := surfD2_cubicCounterexampleNeg p
  have hbundle := canonical_neg_bundle (sq_pos_of_pos hp) hE hF hG
    (by rw [sffL_eq, hU, hduu, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffM_eq, hU, hduv, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffN_eq, hU, hdvv, lorentzInner_smul_vec3]; field_simp; ring)
  have hK : gaussCurvature cubicCounterexampleNeg p = -(p.1 ^ 4)⁻¹ := by
    rw [hbundle.2.1]; ring
  have hK_all : ∀ q : ℝ × ℝ, 0 < q.1 → gaussCurvature cubicCounterexampleNeg q = -1 * (q.1 ^ 4)⁻¹ :=
    fun q hq => by
      have hqne : q.1 ≠ 0 := hq.ne'
      obtain ⟨hEq, hFq, hGq⟩ := fff_cubicCounterexampleNeg q
      have hncq : normalCross cubicCounterexampleNeg q =
          q.1 • ![-(q.1 ^ 2 - q.2 ^ 2 - 1) / 2, -(q.1 ^ 2 - q.2 ^ 2 + 1) / 2, q.2] := by
        funext i; fin_cases i <;>
          simp [normalCross_eq, lorentzCross_eq, surfDu_cubicCounterexampleNeg,
            surfDv_cubicCounterexampleNeg] <;> ring
      have hUq := unitNormal_eq_of_normalCross hncq (r := q.1 ^ 2) (sq_nonneg _)
        (by rw [hncq]; simp [lorentzInner_eq]; ring)
      obtain ⟨hduuq, hduvq, hdvvq⟩ := surfD2_cubicCounterexampleNeg q
      have hLq : sffL cubicCounterexampleNeg q = -1 := by
        rw [sffL_eq, hUq, hduuq, lorentzInner_smul_vec3]; field_simp; ring
      have hMq : sffM cubicCounterexampleNeg q = 0 := by
        rw [sffM_eq, hUq, hduvq, lorentzInner_smul_vec3]; field_simp; ring
      have hNq : sffN cubicCounterexampleNeg q = -1 := by
        rw [sffN_eq, hUq, hdvvq, lorentzInner_smul_vec3]; field_simp; ring
      rw [gaussCurvature_eq, hEq, hFq, hGq, hLq, hMq, hNq]; field_simp; ring
  have hI1 : homothetyInvariantI1 cubicCounterexampleNeg p = 16 :=
    homothetyInvariantI1_of_inv_u4 (sgn := -1) (by norm_num) hp
      (by rw [hE]; ring) hF (by rw [hG]; ring) hK_all
  refine ⟨?_, ?_, hbundle.1, hK, hbundle.2.2, hI1⟩
  · rw [isTimelikeAt_iff, hE, hF, hG]; have : 0 < p.1 ^ 4 := by positivity
    linarith [show -p.1 ^ 2 * p.1 ^ 2 - 0 ^ 2 = -p.1 ^ 4 by ring]
  · rw [isIsothermalAt_iff, hE, hF, hG]; exact ⟨rfl, rfl⟩

private lemma surfDu_cubicCounterexamplePos (p : ℝ × ℝ) :
    surfDu cubicCounterexamplePos p = ![-p.1 * p.2, -p.1 * p.2, p.1] :=
  surfDu_eq_of_deriv (contDiff_cubicCounterexamplePos.differentiable (by simp) p)
    (deriv_poly3_eq 0 (-p.2 / 2) 0 (-(p.2 / 6) * (p.2 ^ 2 + 3))
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))
    (deriv_poly3_eq 0 (-p.2 / 2) 0 (-(p.2 / 6) * (p.2 ^ 2 - 3))
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))
    (deriv_poly3_eq 0 (1 / 2) 0 (p.2 ^ 2 / 2)
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))

private lemma surfDv_cubicCounterexamplePos (p : ℝ × ℝ) :
    surfDv cubicCounterexamplePos p =
      ![-(p.1 ^ 2 + p.2 ^ 2 + 1) / 2, -(p.1 ^ 2 + p.2 ^ 2 - 1) / 2, p.2] :=
  surfDv_eq_of_deriv (contDiff_cubicCounterexamplePos.differentiable (by simp) p)
    (deriv_poly3_eq (-1 / 6) 0 (-(p.1 ^ 2 + 1) / 2) 0
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))
    (deriv_poly3_eq (-1 / 6) 0 (-(p.1 ^ 2 - 1) / 2) 0
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))
    (deriv_poly3_eq 0 (1 / 2) 0 (p.1 ^ 2 / 2)
      (fun t => by simp [cubicCounterexamplePos]; ring) (by ring))

private lemma surfD2_cubicCounterexamplePos (p : ℝ × ℝ) :
    surfDuu cubicCounterexamplePos p = ![-p.2, -p.2, 1] ∧
    surfDuv cubicCounterexamplePos p = ![-p.1, -p.1, 0] ∧
    surfDvv cubicCounterexamplePos p = ![-p.2, -p.2, 1] := by
  have hdu_fn : surfDu cubicCounterexamplePos = fun q => ![-q.1 * q.2, -q.1 * q.2, q.1] :=
    funext surfDu_cubicCounterexamplePos
  have hdv_fn : surfDv cubicCounterexamplePos =
      fun q => ![-(q.1 ^ 2 + q.2 ^ 2 + 1) / 2, -(q.1 ^ 2 + q.2 ^ 2 - 1) / 2, q.2] :=
    funext surfDv_cubicCounterexamplePos
  have hdu_d : DifferentiableAt ℝ (surfDu cubicCounterexamplePos) p :=
    hdu_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) p
  have hdv_d : DifferentiableAt ℝ (surfDv cubicCounterexamplePos) p :=
    hdv_fn ▸ (contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).differentiable (by simp) p
  refine ⟨surfDu_eq_of_deriv hdu_d ?_ ?_ ?_, surfDv_eq_of_deriv hdu_d ?_ ?_ ?_,
    surfDv_eq_of_deriv hdv_d ?_ ?_ ?_⟩
  · exact deriv_poly3_eq 0 0 (-p.2) 0 (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 (-p.2) 0 (fun t => by simp [hdu_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 (-p.1) 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 (-p.1) 0 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 0 0 p.1 (fun t => by simp [hdu_fn]) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(p.1 ^ 2 + 1) / 2)
      (fun t => by simp [hdv_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 (-1 / 2) 0 (-(p.1 ^ 2 - 1) / 2)
      (fun t => by simp [hdv_fn]; ring) (by ring)
  · exact deriv_poly3_eq 0 0 1 0 (fun t => by simp [hdv_fn]) (by ring)

/-- First fundamental form coefficients of `cubicCounterexamplePos`: $E = u^2, F = 0, G = -u^2$. -/
theorem fff_cubicCounterexamplePos (p : ℝ × ℝ) :
    fffE cubicCounterexamplePos p = p.1 ^ 2 ∧
    fffF cubicCounterexamplePos p = 0 ∧
    fffG cubicCounterexamplePos p = -p.1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fffE_eq, surfDu_cubicCounterexamplePos, lorentzInner_eq]; ring
  · simp [fffF_eq, surfDu_cubicCounterexamplePos, surfDv_cubicCounterexamplePos, lorentzInner_eq]
    ring
  · simp [fffG_eq, surfDv_cubicCounterexamplePos, lorentzInner_eq]; ring

/-- On $\{u > 0\}$, `cubicCounterexamplePos` is timelike, isothermal, minimal, has
$K = u^{-4}$, is in positive-curvature canonical parameters, and has constant $I_1 = 16$. -/
theorem cubicCounterexamplePos_properties {p : ℝ × ℝ} (hp : 0 < p.1) :
    IsTimelikeAt cubicCounterexamplePos p ∧ IsIsothermalAt cubicCounterexamplePos p ∧
    IsMinimalAt cubicCounterexamplePos p ∧ gaussCurvature cubicCounterexamplePos p = (p.1 ^ 4)⁻¹ ∧
    IsCanonicalPosAt cubicCounterexamplePos p ∧
    homothetyInvariantI1 cubicCounterexamplePos p = 16 := by
  have hpne : p.1 ≠ 0 := hp.ne'
  obtain ⟨hE, hF, hG⟩ := fff_cubicCounterexamplePos p
  have hnc : normalCross cubicCounterexamplePos p =
      p.1 • ![-(p.1 ^ 2 - p.2 ^ 2 - 1) / 2, -(p.1 ^ 2 - p.2 ^ 2 + 1) / 2, -p.2] := by
    funext i; fin_cases i <;>
      simp [normalCross_eq, lorentzCross_eq, surfDu_cubicCounterexamplePos,
        surfDv_cubicCounterexamplePos] <;> ring
  have hU := unitNormal_eq_of_normalCross hnc (r := p.1 ^ 2) (sq_nonneg _)
    (by rw [hnc]; simp [lorentzInner_eq]; ring)
  obtain ⟨hduu, hduv, hdvv⟩ := surfD2_cubicCounterexamplePos p
  have hbundle := canonical_pos_bundle (sq_pos_of_pos hp) hE hF hG
    (by rw [sffL_eq, hU, hduu, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffM_eq, hU, hduv, lorentzInner_smul_vec3]; field_simp; ring)
    (by rw [sffN_eq, hU, hdvv, lorentzInner_smul_vec3]; field_simp; ring)
  have hK : gaussCurvature cubicCounterexamplePos p = (p.1 ^ 4)⁻¹ := by
    rw [hbundle.2.1]; ring
  have hK_all : ∀ q : ℝ × ℝ, 0 < q.1 → gaussCurvature cubicCounterexamplePos q = 1 * (q.1 ^ 4)⁻¹ :=
    fun q hq => by
      have hqne : q.1 ≠ 0 := hq.ne'
      obtain ⟨hEq, hFq, hGq⟩ := fff_cubicCounterexamplePos q
      have hncq : normalCross cubicCounterexamplePos q =
          q.1 • ![-(q.1 ^ 2 - q.2 ^ 2 - 1) / 2, -(q.1 ^ 2 - q.2 ^ 2 + 1) / 2, -q.2] := by
        funext i; fin_cases i <;>
          simp [normalCross_eq, lorentzCross_eq, surfDu_cubicCounterexamplePos,
            surfDv_cubicCounterexamplePos] <;> ring
      have hUq := unitNormal_eq_of_normalCross hncq (r := q.1 ^ 2) (sq_nonneg _)
        (by rw [hncq]; simp [lorentzInner_eq]; ring)
      obtain ⟨hduuq, hduvq, hdvvq⟩ := surfD2_cubicCounterexamplePos q
      have hLq : sffL cubicCounterexamplePos q = 0 := by
        rw [sffL_eq, hUq, hduuq, lorentzInner_smul_vec3]; field_simp; ring
      have hMq : sffM cubicCounterexamplePos q = 1 := by
        rw [sffM_eq, hUq, hduvq, lorentzInner_smul_vec3]; field_simp; ring
      have hNq : sffN cubicCounterexamplePos q = 0 := by
        rw [sffN_eq, hUq, hdvvq, lorentzInner_smul_vec3]; field_simp; ring
      rw [gaussCurvature_eq, hEq, hFq, hGq, hLq, hMq, hNq]; field_simp; ring
  have hI1 : homothetyInvariantI1 cubicCounterexamplePos p = 16 :=
    homothetyInvariantI1_of_inv_u4 (sgn := 1) (by norm_num) hp
      (by rw [hE]; ring) hF (by rw [hG]; ring) hK_all
  refine ⟨?_, ?_, hbundle.1, hK, hbundle.2.2, hI1⟩
  · rw [isTimelikeAt_iff, hE, hF, hG]; have : 0 < p.1 ^ 4 := by positivity
    linarith [show p.1 ^ 2 * (-p.1 ^ 2) - 0 ^ 2 = -p.1 ^ 4 by ring]
  · rw [isIsothermalAt_iff, hE, hF, hG]; exact ⟨by ring, rfl⟩

private lemma not_congruent_enneperNeg_of_I1_eq_16 {x : ℝ × ℝ → Vec3} {p q : ℝ × ℝ}
    (hI1 : homothetyInvariantI1 x p = 16) (htime : IsTimelikeAt enneperNeg q) :
    ¬ IsLocallyCongruentUpToHomothetyAt x enneperNeg p q := by
  intro hcong
  have hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1 := (isTimelikeAt_enneperNeg_iff q).mp htime
  have hK : gaussCurvature enneperNeg q ≠ 0 := by
    rw [gaussCurvature_enneperNeg hq]
    exact div_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hq))
  exact homothetyInvariantI1_enneperNeg_ne_16 hq
    ((homothetyInvariantI1_invariant hcong ((contDiff_enneperNeg.of_le le_top).contDiffAt)
      htime hK).symm.trans hI1)

private lemma not_congruent_enneperPos_of_I1_eq_16 {x : ℝ × ℝ → Vec3} {p q : ℝ × ℝ}
    (hI1 : homothetyInvariantI1 x p = 16) (htime : IsTimelikeAt enneperPos q) :
    ¬ IsLocallyCongruentUpToHomothetyAt x enneperPos p q := by
  intro hcong
  have hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1 := (isTimelikeAt_enneperPos_iff q).mp htime
  have hK : gaussCurvature enneperPos q ≠ 0 := by
    rw [gaussCurvature_enneperPos hq]
    exact div_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr hq))
  exact homothetyInvariantI1_enneperPos_ne_16 hq
    ((homothetyInvariantI1_invariant hcong ((contDiff_enneperPos.of_le le_top).contDiffAt)
      htime hK).symm.trans hI1)

/-- Public disproof of Theorem 4.4: there exists a smooth cubic minimal timelike surface in
negative-curvature canonical parameters on an open, nonempty, convex domain $U \subset \mathbb{R}^2$
that is nowhere locally congruent (even up to nonzero homothety and $C^3$ reparametrization) to
either classical timelike Enneper surface. -/
theorem theorem_4_4_disproof :
    ∃ (x : ℝ × ℝ → Vec3) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ U.Nonempty ∧ Convex ℝ U ∧
      ContDiff ℝ ⊤ x ∧ IsCubicPolynomialParam x ∧
      (∀ p ∈ U, IsTimelikeAt x p ∧ IsIsothermalAt x p ∧ IsMinimalAt x p ∧
        gaussCurvature x p < 0 ∧ IsCanonicalNegAt x p) ∧
      (∀ p ∈ U, ∀ q : ℝ × ℝ, IsTimelikeAt enneperNeg q →
        ¬ IsLocallyCongruentUpToHomothetyAt x enneperNeg p q) ∧
      (∀ p ∈ U, ∀ q : ℝ × ℝ, IsTimelikeAt enneperPos q →
        ¬ IsLocallyCongruentUpToHomothetyAt x enneperPos p q) := by
  refine ⟨cubicCounterexampleNeg, {p : ℝ × ℝ | 0 < p.1},
    isOpen_Ioi.preimage continuous_fst, ⟨(1, 0), by norm_num⟩,
    convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0,
    contDiff_cubicCounterexampleNeg, isCubicPolynomialParam_cubicCounterexampleNeg, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨ht, hi, hm, _, hc, _⟩ := cubicCounterexampleNeg_properties hp
    exact ⟨ht, hi, hm, hc.1, hc⟩
  · intro p hp q hq
    exact not_congruent_enneperNeg_of_I1_eq_16 (cubicCounterexampleNeg_properties hp).2.2.2.2.2 hq
  · intro p hp q hq
    exact not_congruent_enneperPos_of_I1_eq_16 (cubicCounterexampleNeg_properties hp).2.2.2.2.2 hq

/-- Non-vacuity witness for Theorem 4.4: the classical negative-curvature timelike Enneper surface
satisfies all standing and local hypotheses on the open neighborhood $U = \{u^2 - v^2 < 1\}$ of
$(0, 0)$ and is locally congruent to itself at $(0, 0)$. -/
theorem theorem_4_4_nonvacuity :
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 - p.2 ^ 2 < 1}
    (0, 0) ∈ U ∧ IsOpen U ∧
    ContDiff ℝ ⊤ enneperNeg ∧ IsCubicPolynomialParam enneperNeg ∧
    (∀ p ∈ U, IsTimelikeAt enneperNeg p ∧ IsIsothermalAt enneperNeg p ∧
      IsMinimalAt enneperNeg p ∧ gaussCurvature enneperNeg p < 0 ∧
      IsCanonicalNegAt enneperNeg p) ∧
    IsLocallyCongruentUpToHomothetyAt enneperNeg enneperNeg (0, 0) (0, 0) := by
  refine ⟨by norm_num,
    isOpen_Iio.preimage (f := fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) (by fun_prop),
    contDiff_enneperNeg, isCubicPolynomialParam_enneperNeg, ?_, ?_⟩
  · intro p hp; have hpne : p.1 ^ 2 - p.2 ^ 2 ≠ 1 := ne_of_lt hp
    have hcan := isCanonicalNegAt_enneperNeg hpne
    exact ⟨(isTimelikeAt_enneperNeg_iff p).mpr hpne, isIsothermalAt_enneperNeg p,
      isMinimalAt_enneperNeg hpne, hcan.1, hcan⟩
  · refine ⟨1, 1, 0, id, one_ne_zero, by simp [isO12_iff], rfl, contDiffAt_id, by simp,
      Filter.Eventually.of_forall fun p => by simp⟩

/-- Public disproof of Remark 4.1: there exists a smooth cubic minimal timelike surface in
positive-curvature canonical parameters on an open, nonempty, convex domain $U \subset \mathbb{R}^2$
that is nowhere locally congruent (even up to nonzero homothety and $C^3$ reparametrization) to
either classical timelike Enneper surface. -/
theorem remark_4_1_disproof :
    ∃ (x : ℝ × ℝ → Vec3) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ U.Nonempty ∧ Convex ℝ U ∧
      ContDiff ℝ ⊤ x ∧ IsCubicPolynomialParam x ∧
      (∀ p ∈ U, IsTimelikeAt x p ∧ IsIsothermalAt x p ∧ IsMinimalAt x p ∧
        0 < gaussCurvature x p ∧ IsCanonicalPosAt x p) ∧
      (∀ p ∈ U, ∀ q : ℝ × ℝ, IsTimelikeAt enneperPos q →
        ¬ IsLocallyCongruentUpToHomothetyAt x enneperPos p q) ∧
      (∀ p ∈ U, ∀ q : ℝ × ℝ, IsTimelikeAt enneperNeg q →
        ¬ IsLocallyCongruentUpToHomothetyAt x enneperNeg p q) := by
  refine ⟨cubicCounterexamplePos, {p : ℝ × ℝ | 0 < p.1},
    isOpen_Ioi.preimage continuous_fst, ⟨(1, 0), by norm_num⟩,
    convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0,
    contDiff_cubicCounterexamplePos, isCubicPolynomialParam_cubicCounterexamplePos, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨ht, hi, hm, _, hc, _⟩ := cubicCounterexamplePos_properties hp
    exact ⟨ht, hi, hm, hc.1, hc⟩
  · intro p hp q hq
    exact not_congruent_enneperPos_of_I1_eq_16 (cubicCounterexamplePos_properties hp).2.2.2.2.2 hq
  · intro p hp q hq
    exact not_congruent_enneperNeg_of_I1_eq_16 (cubicCounterexamplePos_properties hp).2.2.2.2.2 hq

end Papers.arxiv_2310_10129
