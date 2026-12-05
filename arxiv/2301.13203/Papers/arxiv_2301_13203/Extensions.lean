module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2301_13203.EigenvaluePositivity
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Solvable Extensions of Critical Points and Extension Infrastructure

Formalization of the solvable extension construction (Theorem 4.9 `\label{solvable}`, Remark 4.10.1
`\label{s-c}` for solvable extensions, and the abelian-nilradical companion) together with shared
semidirect-product, block-endomorphism, and metric-adjoint infrastructure from Section 4.4
(`main.tex`, lines 656--765) of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v1`), proved in Lean with
standard Lean axioms.

## Main declarations

- `splitEquiv`, `extAlg`, `extMetric`, `blockEnd`, `blockGL`, `hipAdjoint`, `critDeriv`:
  canonical direct-sum splitting $\mathbb{C}^{d_1} \times \mathbb{C}^m \simeq \mathbb{C}^{d_1+m}$,
  semidirect product algebra $\mathfrak{f} \ltimes_\rho \lambda$, orthogonal metric extension,
  block endomorphisms/general linear maps, metric adjoints, and $D_\mu = \mathrm{M}_\mu - c_\mu I$.
- `solvExtMetric`, `genExtMetric`:
  extended Hermitian inner products on $\mathbb{C}^{d_1}$ for solvable and reductive extensions.
- `solvable_extension_critical_point_of_gl`, `solvable_extension_critical_point_of_leibniz`,
  `solvable_extension_critical_point`:
  solvable extension construction (Theorem 4.9 `\label{solvable}` and Remark 4.10.1 `\label{s-c}`).
- `solvable_extension_abelian_nilradical_of_gl`, `solvable_extension_abelian_nilradical`:
  abelian-nilradical solvable extension companion yielding type $(0 < 1; d_1, m)$ and critical value
  $4 / d_1$.

## Source correspondence

- `main.tex`, lines 656--704 and 762--764:
  - Theorem 4.9: `solvable_extension_critical_point`.
  - Remark 4.10.1 (`\label{s-c}` for Theorem 4.9): `solvable_extension_critical_point_of_leibniz`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

/-! ### 1. Direct-Sum Splitting, Semidirect Extensions, and Metric Adjoints -/

section SplitSetup

variable {d₁ m n : ℕ}

/-- Coordinate evaluation of the canonical orthonormal basis vector `stdBasis n i`. -/
theorem stdBasis_ofLp (n : ℕ) (i j : Fin n) :
    (stdBasis n i).ofLp j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin n) ℂ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply]

/-- Canonical $\mathbb{C}$-linear equivalence $\mathbb{C}^{d_1} \times \mathbb{C}^m \simeq
\mathbb{C}^{d_1 + m}$ placing the first summand in indices `Fin.castAdd m` and the second in
`Fin.natAdd d₁`. -/
def splitEquiv (d₁ m : ℕ) : (Cn d₁ × Cn m) ≃ₗ[ℂ] Cn (d₁ + m) where
  toFun p := WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp)
  invFun v :=
    (WithLp.toLp 2 (fun i : Fin d₁ ↦ v.ofLp (Fin.castAdd m i)),
      WithLp.toLp 2 (fun j : Fin m ↦ v.ofLp (Fin.natAdd d₁ j)))
  left_inv p := by
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv v := by
    ext k
    cases k using Fin.addCases with
    | left i => simp [Fin.addCases_left]
    | right j => simp [Fin.addCases_right]
  map_add' p q := by
    ext k
    cases k using Fin.addCases with
    | left i => simp [Fin.addCases_left]
    | right j => simp [Fin.addCases_right]
  map_smul' c p := by
    ext k
    cases k using Fin.addCases with
    | left i => simp [Fin.addCases_left]
    | right j => simp [Fin.addCases_right]

@[simp, grind =]
theorem splitEquiv_ofLp_castAdd (a : Cn d₁) (x : Cn m) (i : Fin d₁) :
    (splitEquiv d₁ m (a, x)).ofLp (Fin.castAdd m i) = a.ofLp i := by
  simp [splitEquiv, Fin.addCases_left]

@[simp, grind =]
theorem splitEquiv_ofLp_natAdd (a : Cn d₁) (x : Cn m) (j : Fin m) :
    (splitEquiv d₁ m (a, x)).ofLp (Fin.natAdd d₁ j) = x.ofLp j := by
  simp [splitEquiv, Fin.addCases_right]

@[simp, grind =]
theorem splitEquiv_symm_fst_ofLp (v : Cn (d₁ + m)) (i : Fin d₁) :
    ((splitEquiv d₁ m).symm v).1.ofLp i = v.ofLp (Fin.castAdd m i) := by rfl

@[simp, grind =]
theorem splitEquiv_symm_snd_ofLp (v : Cn (d₁ + m)) (j : Fin m) :
    ((splitEquiv d₁ m).symm v).2.ofLp j = v.ofLp (Fin.natAdd d₁ j) := by rfl

/-- `splitEquiv` is an orthogonal direct-sum isometry for the standard Hermitian inner products. -/
@[simp, grind =]
theorem inner_splitEquiv (a₁ a₂ : Cn d₁) (x₁ x₂ : Cn m) :
    ⟪splitEquiv d₁ m (a₁, x₁), splitEquiv d₁ m (a₂, x₂)⟫_ℂ = ⟪a₁, a₂⟫_ℂ + ⟪x₁, x₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp, grind =]
theorem splitEquiv_stdBasis_left (i : Fin d₁) :
    splitEquiv d₁ m (stdBasis d₁ i, 0) = stdBasis (d₁ + m) (Fin.castAdd m i) := by
  ext k
  refine Fin.addCases (motive := fun k ↦
      (splitEquiv d₁ m (stdBasis d₁ i, 0)).ofLp k = (stdBasis (d₁ + m) (Fin.castAdd m i)).ofLp k)
    (fun i' ↦ by rw [splitEquiv_ofLp_castAdd, stdBasis_ofLp, stdBasis_ofLp]; simp)
    (fun j' ↦ by
      rw [splitEquiv_ofLp_natAdd, stdBasis_ofLp]
      have hne : Fin.natAdd d₁ j' ≠ Fin.castAdd m i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]) k

@[simp, grind =]
theorem splitEquiv_stdBasis_right (j : Fin m) :
    splitEquiv d₁ m (0, stdBasis m j) = stdBasis (d₁ + m) (Fin.natAdd d₁ j) := by
  ext k
  refine Fin.addCases (motive := fun k ↦
      (splitEquiv d₁ m (0, stdBasis m j)).ofLp k = (stdBasis (d₁ + m) (Fin.natAdd d₁ j)).ofLp k)
    (fun i' ↦ by
      rw [splitEquiv_ofLp_castAdd, stdBasis_ofLp]
      have hne : Fin.castAdd m i' ≠ Fin.natAdd d₁ j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne])
    (fun j' ↦ by rw [splitEquiv_ofLp_natAdd, stdBasis_ofLp, stdBasis_ofLp]; simp) k

/-- The canonical derivation component $D_\mu = \mathrm{M}_\mu - c_\mu I$ of $\mu \in V_n$. -/
def critDeriv (μ : AlgSpace n) : Module.End ℂ (Cn n) :=
  momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))

theorem critDeriv_def (μ : AlgSpace n) :
    critDeriv μ = momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) := by rfl

/-- Semidirect product algebra $\mathfrak{f} \ltimes_\rho \lambda \in V_{d_1 + m}$ with bracket
$\mu(A + X, B + Y) = f(A, B) + L_A^\rho Y + R_B^\rho X + \lambda(X, Y)$. -/
def extAlg (f : AlgSpace d₁) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m) :
    AlgSpace (d₁ + m) where
  toBilin :=
    LinearMap.mk₂ ℂ
      (fun u v ↦ splitEquiv d₁ m
        (f ((splitEquiv d₁ m).symm u).1 ((splitEquiv d₁ m).symm v).1,
          Lρ ((splitEquiv d₁ m).symm u).1 ((splitEquiv d₁ m).symm v).2 +
            Rρ ((splitEquiv d₁ m).symm v).1 ((splitEquiv d₁ m).symm u).2 +
            lam ((splitEquiv d₁ m).symm u).2 ((splitEquiv d₁ m).symm v).2))
      (fun u₁ u₂ v ↦ by
        rw [← (splitEquiv d₁ m).map_add]; congr 1
        refine Prod.ext (by simp) ?_
        simp only [map_add, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
        abel)
      (fun c u v ↦ by
        rw [← (splitEquiv d₁ m).map_smul]; congr 1
        refine Prod.ext (by simp) ?_
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_add])
      (fun u v₁ v₂ ↦ by
        rw [← (splitEquiv d₁ m).map_add]; congr 1
        refine Prod.ext (by simp [AlgSpace.map_add_right]) ?_
        simp only [map_add, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
        abel)
      (fun c u v ↦ by
        rw [← (splitEquiv d₁ m).map_smul]; congr 1
        refine Prod.ext (by simp) ?_
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_add])

@[simp, grind =]
theorem extAlg_apply (f : AlgSpace d₁) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m)
    (A B : Cn d₁) (X Y : Cn m) :
    extAlg f Lρ Rρ lam (splitEquiv d₁ m (A, X)) (splitEquiv d₁ m (B, Y)) =
      splitEquiv d₁ m (f A B, Lρ A Y + Rρ B X + lam X Y) := by
  change splitEquiv d₁ m _ = _; simp only [LinearEquiv.symm_apply_apply]

private def mkHermitianInner {k : ℕ} (B : Cn k → Cn k → ℂ)
    (hadd_r : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul_r : ∀ c x y, B x (c • y) = c * B x y)
    (hconj : ∀ x y, starRingEnd ℂ (B x y) = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < (B x x).re) : HermitianInnerProduct k where
  form :=
    { toFun := fun x ↦
        { toFun := B x, map_add' := hadd_r x, map_smul' := fun c y ↦ hsmul_r c x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change B (x₁ + x₂) y = B x₁ y + B x₂ y
        rw [← hconj y (x₁ + x₂), hadd_r, map_add, hconj, hconj]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change B (c • x) y = starRingEnd ℂ c * B x y
        rw [← hconj y (c • x), hsmul_r, map_mul, hconj] }
  conj_symm x y := hconj x y
  pos_def := hpos

/-- Orthogonal direct-sum Hermitian inner product on $\mathbb{C}^{d_1 + m}$ combining `hip` on
$\mathbb{C}^{d_1}$ with the standard Hermitian inner product on $\mathbb{C}^m$. -/
def extMetric (hip : HermitianInnerProduct d₁) (m : ℕ) : HermitianInnerProduct (d₁ + m) :=
  mkHermitianInner
    (fun u v ↦ hip.form ((splitEquiv d₁ m).symm u).1 ((splitEquiv d₁ m).symm v).1 +
      ⟪((splitEquiv d₁ m).symm u).2, ((splitEquiv d₁ m).symm v).2⟫_ℂ)
    (fun u v₁ v₂ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c u v ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right]; ring)
    (fun u v ↦ by rw [map_add, inner_conj_symm]; congr 1; exact hip.conj_symm _ _)
    (fun u hu ↦ by
      rw [Complex.add_re, show (⟪((splitEquiv d₁ m).symm u).2, ((splitEquiv d₁ m).symm u).2⟫_ℂ).re =
        ‖((splitEquiv d₁ m).symm u).2‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
      by_cases h1 : ((splitEquiv d₁ m).symm u).1 = 0
      · have h2 : ((splitEquiv d₁ m).symm u).2 ≠ 0 := fun h0 ↦
          hu ((splitEquiv d₁ m).symm.injective (by ext <;> simp [h1, h0]))
        rw [h1, map_zero, Complex.zero_re, zero_add]; exact sq_pos_of_pos (norm_pos_iff.mpr h2)
      · linarith [hip.pos_def _ h1, sq_nonneg ‖((splitEquiv d₁ m).symm u).2‖])

@[simp, grind =]
theorem extMetric_form_apply (hip : HermitianInnerProduct d₁) (m : ℕ) (A B : Cn d₁) (X Y : Cn m) :
    (extMetric hip m).form (splitEquiv d₁ m (A, X)) (splitEquiv d₁ m (B, Y)) =
      hip.form A B + ⟪X, Y⟫_ℂ := by
  change hip.form _ _ + ⟪_, _⟫_ℂ = _; simp only [LinearEquiv.symm_apply_apply]

/-- Block-diagonal endomorphism `diag(T₁, T₂)` on $\mathbb{C}^{d_1 + m}$ relative to `splitEquiv`.
-/
def blockEnd (T₁ : Module.End ℂ (Cn d₁)) (T₂ : Module.End ℂ (Cn m)) :
    Module.End ℂ (Cn (d₁ + m)) :=
  (splitEquiv d₁ m).toLinearMap.comp ((T₁.prodMap T₂).comp (splitEquiv d₁ m).symm.toLinearMap)

@[simp, grind =]
theorem blockEnd_apply (T₁ : Module.End ℂ (Cn d₁)) (T₂ : Module.End ℂ (Cn m))
    (A : Cn d₁) (X : Cn m) :
    blockEnd T₁ T₂ (splitEquiv d₁ m (A, X)) = splitEquiv d₁ m (T₁ A, T₂ X) := by
  simp [blockEnd]

theorem blockEnd_mul (T₁ S₁ : Module.End ℂ (Cn d₁)) (T₂ S₂ : Module.End ℂ (Cn m)) :
    blockEnd T₁ T₂ * blockEnd S₁ S₂ = blockEnd (T₁ * S₁) (T₂ * S₂) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective v; simp [mul_apply_eq_comp]

theorem blockEnd_smul (c : ℂ) (T₁ : Module.End ℂ (Cn d₁)) (T₂ : Module.End ℂ (Cn m)) :
    c • blockEnd T₁ T₂ = blockEnd (c • T₁) (c • T₂) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
  rw [LinearMap.smul_apply, blockEnd_apply, blockEnd_apply, ← (splitEquiv d₁ m).map_smul]; rfl

theorem blockEnd_one :
    blockEnd (1 : Module.End ℂ (Cn d₁)) (1 : Module.End ℂ (Cn m)) = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective v; rw [blockEnd_apply]; rfl

theorem adjoint_blockEnd (T₁ : Module.End ℂ (Cn d₁)) (T₂ : Module.End ℂ (Cn m)) :
    LinearMap.adjoint (blockEnd T₁ T₂) =
      blockEnd (LinearMap.adjoint T₁) (LinearMap.adjoint T₂) := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective u
  obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
  rw [LinearMap.adjoint_inner_right, blockEnd_apply, blockEnd_apply, inner_splitEquiv,
    inner_splitEquiv, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]

/-- Block-diagonal general linear map `diag(g₁, g₂) ∈ GL(d₁ + m, ℂ)` relative to `splitEquiv`. -/
def blockGL (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁))
    (g₂ : LinearMap.GeneralLinearGroup ℂ (Cn m)) :
    LinearMap.GeneralLinearGroup ℂ (Cn (d₁ + m)) where
  val := blockEnd g₁.1 g₂.1
  inv := blockEnd g₁.inv g₂.inv
  val_inv := by rw [blockEnd_mul, g₁.val_inv, g₂.val_inv, blockEnd_one]
  inv_val := by rw [blockEnd_mul, g₁.inv_val, g₂.inv_val, blockEnd_one]

@[simp, grind =]
theorem blockGL_apply (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁))
    (g₂ : LinearMap.GeneralLinearGroup ℂ (Cn m)) (A : Cn d₁) (X : Cn m) :
    (blockGL g₁ g₂).toLinearEquiv (splitEquiv d₁ m (A, X)) =
      splitEquiv d₁ m (g₁.toLinearEquiv A, g₂.toLinearEquiv X) := by
  change blockEnd g₁.1 g₂.1 (splitEquiv d₁ m (A, X)) = _; rw [blockEnd_apply]; rfl

@[simp, grind =]
theorem blockGL_symm_apply (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁))
    (g₂ : LinearMap.GeneralLinearGroup ℂ (Cn m)) (A : Cn d₁) (X : Cn m) :
    (blockGL g₁ g₂).toLinearEquiv.symm (splitEquiv d₁ m (A, X)) =
      splitEquiv d₁ m (g₁.toLinearEquiv.symm A, g₂.toLinearEquiv.symm X) := by
  change blockEnd g₁.inv g₂.inv (splitEquiv d₁ m (A, X)) = _; rw [blockEnd_apply]; rfl

theorem blockGL_mul (g₁ h₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁))
    (g₂ h₂ : LinearMap.GeneralLinearGroup ℂ (Cn m)) :
    blockGL (g₁ * h₁) (g₂ * h₂) = blockGL g₁ g₂ * blockGL h₁ h₂ := by
  apply Units.ext; change blockEnd _ _ = blockEnd _ _ * blockEnd _ _
  rw [blockEnd_mul]; simp only [Units.val_mul]

theorem blockGL_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn d₁)}
    (hk : k ∈ UnitarySubgroup d₁) :
    blockGL k (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) ∈ UnitarySubgroup (d₁ + m) := by
  rw [mem_unitarySubgroup_iff] at hk ⊢
  change LinearMap.adjoint (blockEnd k.1 1) * blockEnd k.1 1 = 1
  rw [adjoint_blockEnd, LinearMap.adjoint_one, blockEnd_mul, hk, mul_one, blockEnd_one]

/-- Acting by `blockGL g₁ 1` on `extAlg f Lρ Rρ lam` transforms `f` by `g₁` and pulls back
`Lρ, Rρ` by `g₁⁻¹`, leaving `lam` unchanged. -/
theorem blockGL_smul_extAlg (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)) (f : AlgSpace d₁)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m) :
    blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f Lρ Rρ lam =
      extAlg (g₁ • f) (Lρ.comp g₁.toLinearEquiv.symm.toLinearMap)
        (Rρ.comp g₁.toLinearEquiv.symm.toLinearMap) lam := by
  refine AlgSpace.ext fun u v ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective u
  obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
  simp only [gl_smul_algSpace_apply, blockGL_symm_apply, extAlg_apply, blockGL_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rfl

/-- If `g₁ • hip = stdHermitianInner d₁`, then `(μ, extMetric hip m)` is isometric to
`(blockGL g₁ 1 • μ, stdHermitianInner (d₁ + m))`. -/
theorem areIsometric_extMetric_blockGL {hip : HermitianInnerProduct d₁}
    {g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)} (hg₁ : g₁ • hip = stdHermitianInner d₁)
    (μ : AlgSpace (d₁ + m)) :
    AreIsometric μ (extMetric hip m)
      (blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • μ)
      (stdHermitianInner (d₁ + m)) := by
  let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
  refine ⟨g.toLinearEquiv, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [gl_smul_algSpace_apply, gl_inv_apply_apply, gl_inv_apply_apply]
  · obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective u
    obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
    have hhip : hip.form A B = ⟪g₁.toLinearEquiv A, g₁.toLinearEquiv B⟫_ℂ := by
      have h := congrArg (fun h' : HermitianInnerProduct d₁ ↦
        h'.form (g₁.toLinearEquiv A) (g₁.toLinearEquiv B)) hg₁
      rwa [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply,
        gl_inv_apply_apply, gl_inv_apply_apply] at h
    simp only [extMetric_form_apply, stdHermitianInner_form_apply, g, blockGL_apply,
      inner_splitEquiv, hhip]; rfl

/-- Adjoint of an endomorphism $A \in \mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$ relative to an
arbitrary Hermitian inner product `hip : HermitianInnerProduct n`, uniquely characterized by
`hip.form x (hipAdjoint hip A y) = hip.form (A x) y`. -/
def hipAdjoint (hip : HermitianInnerProduct n) (A : Module.End ℂ (Cn n)) :
    Module.End ℂ (Cn n) :=
  let g := Classical.choose (exists_gl_smul_hermitianInnerProduct hip (stdHermitianInner n))
  g.inv * LinearMap.adjoint (g.1 * A * g.inv) * g.1

theorem hipAdjoint_inner_right (hip : HermitianInnerProduct n) (A : Module.End ℂ (Cn n))
    (x y : Cn n) : hip.form x (hipAdjoint hip A y) = hip.form (A x) y := by
  let g := Classical.choose (exists_gl_smul_hermitianInnerProduct hip (stdHermitianInner n))
  have hg : g • hip = stdHermitianInner n :=
    Classical.choose_spec (exists_gl_smul_hermitianInnerProduct hip (stdHermitianInner n))
  have hform (u v : Cn n) : hip.form u v = ⟪g.1 u, g.1 v⟫_ℂ := by
    have h := congrArg (fun h' : HermitianInnerProduct n ↦
      h'.form (g.toLinearEquiv u) (g.toLinearEquiv v)) hg
    rwa [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply,
      gl_inv_apply_apply, gl_inv_apply_apply] at h
  have hval_inv (z : Cn n) : g.1 (g.inv z) = z := g.toLinearEquiv.apply_symm_apply z
  have hinv_val (z : Cn n) : g.inv (g.1 z) = z := g.toLinearEquiv.symm_apply_apply z
  change hip.form x ((g.inv * LinearMap.adjoint (g.1 * A * g.inv) * g.1) y) = hip.form (A x) y
  rw [hform, hform]; simp only [mul_apply_eq_comp, hval_inv]
  rw [LinearMap.adjoint_inner_right]; simp only [mul_apply_eq_comp, hinv_val]

theorem hipAdjoint_eq_iff (hip : HermitianInnerProduct n) (A B : Module.End ℂ (Cn n)) :
    hipAdjoint hip A = B ↔ ∀ x y : Cn n, hip.form x (B y) = hip.form (A x) y := by
  refine ⟨fun h x y ↦ h ▸ hipAdjoint_inner_right hip A x y, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  by_contra hne
  have hpos := hip.pos_def _ (sub_ne_zero.mpr hne)
  have h0 : hip.form (hipAdjoint hip A y - B y) (hipAdjoint hip A y - B y) = 0 := by
    rw [map_sub, hipAdjoint_inner_right, h, sub_self]
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

@[simp, grind =]
theorem hipAdjoint_stdHermitianInner (A : Module.End ℂ (Cn n)) :
    hipAdjoint (stdHermitianInner n) A = LinearMap.adjoint A :=
  (hipAdjoint_eq_iff _ _ _).mpr fun x y ↦ LinearMap.adjoint_inner_right A x y

theorem hipAdjoint_gl_smul (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (hip : HermitianInnerProduct n) (A : Module.End ℂ (Cn n)) :
    hipAdjoint (g • hip) (g.1 * A * g.inv) = g.1 * hipAdjoint hip A * g.inv := by
  refine (hipAdjoint_eq_iff _ _ _).mpr fun x y ↦ ?_
  have hinv_val (z : Cn n) : g.inv (g.1 z) = z := g.toLinearEquiv.symm_apply_apply z
  simp only [gl_smul_hermitianInnerProduct_form_apply, mul_apply_eq_comp]
  change hip.form (g.inv x) (g.inv (g.1 (hipAdjoint hip A (g.inv y)))) =
    hip.form (g.inv (g.1 (A (g.inv x)))) (g.inv y)
  rw [hinv_val, hinv_val, hipAdjoint_inner_right]

end SplitSetup

/-! ### 2. Extended Hermitian Inner Products on $\mathbb{C}^{d_1}$ -/

section ExtensionMetrics

variable {d₁ m n : ℕ}

theorem trace_adjoint_mul_eq_sum (A B : Module.End ℂ (Cn n)) :
    LinearMap.trace ℂ (Cn n) (LinearMap.adjoint A * B) =
      ∑ i : Fin n, ⟪A (stdBasis n i), B (stdBasis n i)⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ (stdBasis n)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right]

theorem trace_adjoint_mul_conj_symm (A B : Module.End ℂ (Cn n)) :
    starRingEnd ℂ (LinearMap.trace ℂ (Cn n) (LinearMap.adjoint A * B)) =
      LinearMap.trace ℂ (Cn n) (LinearMap.adjoint B * A) := by
  rw [trace_adjoint_mul_eq_sum, trace_adjoint_mul_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_conj_symm _ _

theorem trace_adjoint_mul_re_nonneg (A : Module.End ℂ (Cn n)) :
    0 ≤ (LinearMap.trace ℂ (Cn n) (LinearMap.adjoint A * A)).re := by
  rw [trace_adjoint_mul_eq_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [show (⟪A (stdBasis n i), A (stdBasis n i)⟫_ℂ).re = ‖A (stdBasis n i)‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _]; exact sq_nonneg _

theorem trace_adjoint_mul_re_pos_iff (A : Module.End ℂ (Cn n)) :
    0 < (LinearMap.trace ℂ (Cn n) (LinearMap.adjoint A * A)).re ↔ A ≠ 0 := by
  rw [trace_adjoint_mul_eq_sum, Complex.re_sum]
  simp_rw [show ∀ i : Fin n, (⟪A (stdBasis n i), A (stdBasis n i)⟫_ℂ).re =
      ‖A (stdBasis n i)‖ ^ 2 from fun i ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _]
  refine ⟨fun hpos h0 ↦ by subst h0; simp at hpos, fun hne ↦
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦ hne ?_)⟩
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply, ← (stdBasis n).sum_repr' x, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
  rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp hi), smul_zero]

theorem trace_hipAdjoint_mul_conj_eq (hip : HermitianInnerProduct n)
    {g : LinearMap.GeneralLinearGroup ℂ (Cn n)} (hg : g • hip = stdHermitianInner n)
    (A B : Module.End ℂ (Cn n)) :
    LinearMap.trace ℂ (Cn n) (hipAdjoint hip A * B) =
      LinearMap.trace ℂ (Cn n) (LinearMap.adjoint (g.1 * A * g.inv) * (g.1 * B * g.inv)) := by
  have hadj : LinearMap.adjoint (g.1 * A * g.inv) = g.1 * hipAdjoint hip A * g.inv := by
    rw [← hipAdjoint_stdHermitianInner, ← hg, hipAdjoint_gl_smul]
  rw [hadj, show (g.1 * hipAdjoint hip A * g.inv) * (g.1 * B * g.inv) =
      g.1 * (hipAdjoint hip A * B) * g.inv by
    calc _ = g.1 * (hipAdjoint hip A * (g.inv * g.1) * B) * g.inv := by noncomm_ring
      _ = _ := by rw [g.inv_val, mul_one],
    LinearMap.trace_mul_comm (R := ℂ) _ g.inv, ← mul_assoc, g.inv_val, one_mul]

/-- Extended Hermitian inner product on $\mathbb{C}^{d_1}$ for solvable extensions:
$\langle A, B \rangle = -\frac{2}{c}\left(\mathrm{tr}((L_A^\rho)^* L_B^\rho) +
\mathrm{tr}((R_A^\rho)^* R_B^\rho)\right)$. -/
def solvExtMetric {c : ℝ} (hc : c < 0) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0) : HermitianInnerProduct d₁ :=
  mkHermitianInner
    (fun A B ↦ ((-2 / c : ℝ) : ℂ) *
      (LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ A) * Lρ B) +
        LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ A) * Rρ B)))
    (fun A B₁ B₂ ↦ by simp only [map_add, mul_add]; ring)
    (fun r A B ↦ by simp only [map_smul, mul_smul_comm, smul_eq_mul]; ring)
    (fun A B ↦ by
      rw [map_mul, Complex.conj_ofReal, map_add, trace_adjoint_mul_conj_symm,
        trace_adjoint_mul_conj_symm])
    (fun A hA ↦ by
      rw [Complex.re_ofReal_mul, Complex.add_re]
      have hcoeff : 0 < -2 / c := div_pos_of_neg_of_neg (by norm_num) hc
      have h1 := trace_adjoint_mul_re_nonneg (Lρ A); have h2 := trace_adjoint_mul_re_nonneg (Rρ A)
      rcases hnz A hA with hL | hR
      · exact mul_pos hcoeff (by linarith [(trace_adjoint_mul_re_pos_iff (Lρ A)).mpr hL])
      · exact mul_pos hcoeff (by linarith [(trace_adjoint_mul_re_pos_iff (Rρ A)).mpr hR]))

@[simp, grind =]
theorem solvExtMetric_form_apply {c : ℝ} (hc : c < 0)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0) (A B : Cn d₁) :
    (solvExtMetric hc Lρ Rρ hnz).form A B =
      ((-2 / c : ℝ) : ℂ) *
        (LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ A) * Lρ B) +
          LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ A) * Rρ B)) := by rfl

/-- Extended Hermitian inner product on $\mathbb{C}^{d_1}$ for general reductive extensions:
$\langle A, B \rangle = -\frac{2}{c}\left(\mathrm{tr}((\mathrm{ad}_{\mathfrak{f}} A)^{*_1}
\mathrm{ad}_{\mathfrak{f}} B) + \mathrm{tr}((L_A^\rho)^* L_B^\rho) +
\mathrm{tr}((R_A^\rho)^* R_B^\rho)\right)$. -/
def genExtMetric {c : ℝ} (hc : c < 0) (f : AlgSpace d₁) (hip₁ : HermitianInnerProduct d₁)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hnz : ∀ A : Cn d₁, A ≠ 0 → leftMulOp f A ≠ 0 ∨ Lρ A ≠ 0 ∨ Rρ A ≠ 0) :
    HermitianInnerProduct d₁ :=
  mkHermitianInner
    (fun A B ↦ ((-2 / c : ℝ) : ℂ) *
      (LinearMap.trace ℂ (Cn d₁) (hipAdjoint hip₁ (leftMulOp f A) * leftMulOp f B) +
        LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ A) * Lρ B) +
        LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ A) * Rρ B)))
    (fun A B₁ B₂ ↦ by simp only [leftMulOp_add_right, map_add, mul_add]; ring)
    (fun r A B ↦ by simp only [leftMulOp_smul_right, map_smul, mul_smul_comm, smul_eq_mul]; ring)
    (fun A B ↦ by
      obtain ⟨g, hg⟩ := exists_gl_smul_hermitianInnerProduct hip₁ (stdHermitianInner d₁)
      rw [map_mul, Complex.conj_ofReal, map_add, map_add,
        trace_hipAdjoint_mul_conj_eq hip₁ hg, trace_hipAdjoint_mul_conj_eq hip₁ hg,
        trace_adjoint_mul_conj_symm, trace_adjoint_mul_conj_symm, trace_adjoint_mul_conj_symm])
    (fun A hA ↦ by
      obtain ⟨g, hg⟩ := exists_gl_smul_hermitianInnerProduct hip₁ (stdHermitianInner d₁)
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
        trace_hipAdjoint_mul_conj_eq hip₁ hg]
      have hcoeff : 0 < -2 / c := div_pos_of_neg_of_neg (by norm_num) hc
      have h0 := trace_adjoint_mul_re_nonneg (g.1 * leftMulOp f A * g.inv)
      have h1 := trace_adjoint_mul_re_nonneg (Lρ A); have h2 := trace_adjoint_mul_re_nonneg (Rρ A)
      rcases hnz A hA with hf | hL | hR
      · have hne : g.1 * leftMulOp f A * g.inv ≠ 0 := fun h0' ↦ hf <| by
          calc leftMulOp f A = (g.inv * g.1) * leftMulOp f A * (g.inv * g.1) := by
                rw [g.inv_val, one_mul, mul_one]
            _ = g.inv * (g.1 * leftMulOp f A * g.inv) * g.1 := by noncomm_ring
            _ = 0 := by rw [h0', mul_zero, zero_mul]
        exact mul_pos hcoeff (by linarith [(trace_adjoint_mul_re_pos_iff _).mpr hne])
      · exact mul_pos hcoeff (by linarith [(trace_adjoint_mul_re_pos_iff (Lρ A)).mpr hL])
      · exact mul_pos hcoeff (by linarith [(trace_adjoint_mul_re_pos_iff (Rρ A)).mpr hR]))

@[simp, grind =]
theorem genExtMetric_form_apply {c : ℝ} (hc : c < 0) (f : AlgSpace d₁)
    (hip₁ : HermitianInnerProduct d₁) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hnz : ∀ A : Cn d₁, A ≠ 0 → leftMulOp f A ≠ 0 ∨ Lρ A ≠ 0 ∨ Rρ A ≠ 0) (A B : Cn d₁) :
    (genExtMetric hc f hip₁ Lρ Rρ hnz).form A B =
      ((-2 / c : ℝ) : ℂ) *
        (LinearMap.trace ℂ (Cn d₁) (hipAdjoint hip₁ (leftMulOp f A) * leftMulOp f B) +
          LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ A) * Lρ B) +
          LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ A) * Rρ B)) := by rfl

end ExtensionMetrics

/-! ### 3. Block Decomposition of `momentOp` and Spectral Critical-Type Engine -/

section MomentOpBlocks

variable {d₁ m : ℕ}

private theorem sum_inner_mul_inner_eq_adjoint {n : ℕ} (T : Module.End ℂ (Cn n)) (x y : Cn n) :
    ∑ j : Fin n, ⟪x, T (stdBasis n j)⟫_ℂ * ⟪T (stdBasis n j), y⟫_ℂ =
      ⟪(T * LinearMap.adjoint T) x, y⟫_ℂ := by
  calc _ = ∑ j : Fin n, ⟪LinearMap.adjoint T x, stdBasis n j⟫_ℂ *
          ⟪stdBasis n j, LinearMap.adjoint T y⟫_ℂ := Finset.sum_congr rfl fun j _ ↦ by
        rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    _ = ⟪LinearMap.adjoint T x, LinearMap.adjoint T y⟫_ℂ := (stdBasis n).sum_inner_mul_inner _ _
    _ = ⟪(T * LinearMap.adjoint T) x, y⟫_ℂ := by
        rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right T (LinearMap.adjoint T x) y]

theorem inner_momentOp_extAlg_left_left (f : AlgSpace d₁)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m) (A B : Cn d₁) :
    ⟪momentOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (A, 0)), splitEquiv d₁ m (B, 0)⟫_ℂ =
      ⟪momentOp f A, B⟫_ℂ -
        2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ A) * Lρ B) -
        2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ A) * Rρ B) := by
  let μ := extAlg f Lρ Rρ lam
  rw [inner_momentOp_apply (stdBasis (d₁ + m)) μ, inner_momentOp_apply (stdBasis d₁) f,
    trace_adjoint_mul_eq_sum, trace_adjoint_mul_eq_sum]
  have h1 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (A, 0)⟫_ℂ *
            ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (B, 0)⟫_ℂ =
        ∑ i : Fin d₁, ∑ j : Fin d₁, starRingEnd ℂ ⟪f (stdBasis d₁ i) (stdBasis d₁ j), A⟫_ℂ *
          ⟪f (stdBasis d₁ i) (stdBasis d₁ j), B⟫_ℂ := by
    rw [Fin.sum_univ_add]
    have hzero :
        ∑ i : Fin m, ∑ q : Fin (d₁ + m),
          starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) (Fin.natAdd d₁ i)) (stdBasis (d₁ + m) q),
            splitEquiv d₁ m (A, 0)⟫_ℂ *
          ⟪μ (stdBasis (d₁ + m) (Fin.natAdd d₁ i)) (stdBasis (d₁ + m) q),
            splitEquiv d₁ m (B, 0)⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
  have h2 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (A, 0)), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (B, 0)),
              stdBasis (d₁ + m) q⟫_ℂ =
        (∑ i : Fin d₁, ∑ j : Fin d₁, ⟪f (stdBasis d₁ i) A, stdBasis d₁ j⟫_ℂ *
            starRingEnd ℂ ⟪f (stdBasis d₁ i) B, stdBasis d₁ j⟫_ℂ) +
          ∑ i : Fin m, ⟪Rρ A (stdBasis m i), Rρ B (stdBasis m i)⟫_ℂ := by
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
          (stdBasis m).sum_inner_mul_inner]
  have h3 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (splitEquiv d₁ m (A, 0)) (stdBasis (d₁ + m) p), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (splitEquiv d₁ m (B, 0)) (stdBasis (d₁ + m) p),
              stdBasis (d₁ + m) q⟫_ℂ =
        (∑ i : Fin d₁, ∑ j : Fin d₁, ⟪f A (stdBasis d₁ i), stdBasis d₁ j⟫_ℂ *
            starRingEnd ℂ ⟪f B (stdBasis d₁ i), stdBasis d₁ j⟫_ℂ) +
          ∑ i : Fin m, ⟪Lρ A (stdBasis m i), Lρ B (stdBasis m i)⟫_ℂ := by
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
          (stdBasis m).sum_inner_mul_inner]
  rw [h1, h2, h3]; ring

theorem inner_momentOp_extAlg_right_left (f : AlgSpace d₁)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m) (X : Cn m) (A : Cn d₁) :
    ⟪momentOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (0, X)), splitEquiv d₁ m (A, 0)⟫_ℂ =
      -2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (rightMulOp lam X) * Rρ A) -
        2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (leftMulOp lam X) * Lρ A) := by
  let μ := extAlg f Lρ Rρ lam
  rw [inner_momentOp_apply (stdBasis (d₁ + m)) μ, trace_adjoint_mul_eq_sum,
    trace_adjoint_mul_eq_sum]
  have h1 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (0, X)⟫_ℂ *
            ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (A, 0)⟫_ℂ = 0 := by
    rw [Fin.sum_univ_add,
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right],
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right],
      add_zero]
  have h2 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (0, X)), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (A, 0)),
              stdBasis (d₁ + m) q⟫_ℂ =
        ∑ i : Fin m, ⟪rightMulOp lam X (stdBasis m i), Rρ A (stdBasis m i)⟫_ℂ := by
    rw [Fin.sum_univ_add, Finset.sum_eq_zero fun _ _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right],
      zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
        (stdBasis m).sum_inner_mul_inner]
  have h3 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (splitEquiv d₁ m (0, X)) (stdBasis (d₁ + m) p), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (splitEquiv d₁ m (A, 0)) (stdBasis (d₁ + m) p),
              stdBasis (d₁ + m) q⟫_ℂ =
        ∑ i : Fin m, ⟪leftMulOp lam X (stdBasis m i), Lρ A (stdBasis m i)⟫_ℂ := by
    rw [Fin.sum_univ_add, Finset.sum_eq_zero fun _ _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right],
      zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
        (stdBasis m).sum_inner_mul_inner]
  rw [h1, h2, h3]; ring

theorem inner_momentOp_extAlg_right_right (f : AlgSpace d₁)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m) (X Y : Cn m) :
    ⟪momentOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (0, X)), splitEquiv d₁ m (0, Y)⟫_ℂ =
      ⟪momentOp lam X, Y⟫_ℂ +
        2 * ∑ i : Fin d₁,
          ⟪(Lρ (stdBasis d₁ i) * LinearMap.adjoint (Lρ (stdBasis d₁ i)) -
            LinearMap.adjoint (Lρ (stdBasis d₁ i)) * Lρ (stdBasis d₁ i)) X, Y⟫_ℂ +
        2 * ∑ i : Fin d₁,
          ⟪(Rρ (stdBasis d₁ i) * LinearMap.adjoint (Rρ (stdBasis d₁ i)) -
            LinearMap.adjoint (Rρ (stdBasis d₁ i)) * Rρ (stdBasis d₁ i)) X, Y⟫_ℂ := by
  let μ := extAlg f Lρ Rρ lam
  rw [inner_momentOp_apply (stdBasis (d₁ + m)) μ, inner_momentOp_apply (stdBasis m) lam]
  have h1 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (0, X)⟫_ℂ *
            ⟪μ (stdBasis (d₁ + m) p) (stdBasis (d₁ + m) q), splitEquiv d₁ m (0, Y)⟫_ℂ =
        (∑ i : Fin d₁, ⟪(Lρ (stdBasis d₁ i) * LinearMap.adjoint (Lρ (stdBasis d₁ i))) X, Y⟫_ℂ) +
        (∑ i : Fin d₁, ⟪(Rρ (stdBasis d₁ i) * LinearMap.adjoint (Rρ (stdBasis d₁ i))) X, Y⟫_ℂ) +
        (∑ i : Fin m, ∑ j : Fin m, starRingEnd ℂ ⟪lam (stdBasis m i) (stdBasis m j), X⟫_ℂ *
          ⟪lam (stdBasis m i) (stdBasis m j), Y⟫_ℂ) := by
    rw [Fin.sum_univ_add, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
          sum_inner_mul_inner_eq_adjoint]
    · simp_rw [Fin.sum_univ_add]; rw [Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
            sum_inner_mul_inner_eq_adjoint]
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [μ, ← splitEquiv_stdBasis_right]
  have h2 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (0, X)), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (stdBasis (d₁ + m) p) (splitEquiv d₁ m (0, Y)),
              stdBasis (d₁ + m) q⟫_ℂ =
        (∑ i : Fin d₁, ⟪(LinearMap.adjoint (Lρ (stdBasis d₁ i)) * Lρ (stdBasis d₁ i)) X, Y⟫_ℂ) +
        (∑ i : Fin m, ∑ j : Fin m, ⟪lam (stdBasis m i) X, stdBasis m j⟫_ℂ *
          starRingEnd ℂ ⟪lam (stdBasis m i) Y, stdBasis m j⟫_ℂ) := by
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
          (stdBasis m).sum_inner_mul_inner, mul_apply_eq_comp, LinearMap.adjoint_inner_left]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
  have h3 :
      ∑ p : Fin (d₁ + m), ∑ q : Fin (d₁ + m),
          ⟪μ (splitEquiv d₁ m (0, X)) (stdBasis (d₁ + m) p), stdBasis (d₁ + m) q⟫_ℂ *
            starRingEnd ℂ ⟪μ (splitEquiv d₁ m (0, Y)) (stdBasis (d₁ + m) p),
              stdBasis (d₁ + m) q⟫_ℂ =
        (∑ i : Fin d₁, ⟪(LinearMap.adjoint (Rρ (stdBasis d₁ i)) * Rρ (stdBasis d₁ i)) X, Y⟫_ℂ) +
        (∑ i : Fin m, ∑ j : Fin m, ⟪lam X (stdBasis m i), stdBasis m j⟫_ℂ *
          starRingEnd ℂ ⟪lam Y (stdBasis m i), stdBasis m j⟫_ℂ) := by
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right,
          (stdBasis m).sum_inner_mul_inner, mul_apply_eq_comp, LinearMap.adjoint_inner_left]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_add]; simp [μ, ← splitEquiv_stdBasis_left, ← splitEquiv_stdBasis_right]
  rw [h1, h2, h3]; simp only [LinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]; ring

theorem momentOp_eq_block_of_inner {μ : AlgSpace (d₁ + m)} {c : ℝ}
    {D : Module.End ℂ (Cn m)}
    (hLL : ∀ A B : Cn d₁,
      ⟪momentOp μ (splitEquiv d₁ m (A, 0)), splitEquiv d₁ m (B, 0)⟫_ℂ = (c : ℂ) * ⟪A, B⟫_ℂ)
    (hRL : ∀ (X : Cn m) (B : Cn d₁),
      ⟪momentOp μ (splitEquiv d₁ m (0, X)), splitEquiv d₁ m (B, 0)⟫_ℂ = 0)
    (hRR : ∀ X Y : Cn m,
      ⟪momentOp μ (splitEquiv d₁ m (0, X)), splitEquiv d₁ m (0, Y)⟫_ℂ =
        (c : ℂ) * ⟪X, Y⟫_ℂ + ⟪D X, Y⟫_ℂ) :
    momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) + blockEnd 0 D := by
  refine LinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective u
  obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
  have hsu : splitEquiv d₁ m (A, X) = splitEquiv d₁ m (A, 0) + splitEquiv d₁ m (0, X) := by
    rw [← map_add]; simp
  have hsv : splitEquiv d₁ m (B, Y) = splitEquiv d₁ m (B, 0) + splitEquiv d₁ m (0, Y) := by
    rw [← map_add]; simp
  have hLR : ⟪momentOp μ (splitEquiv d₁ m (A, 0)), splitEquiv d₁ m (0, Y)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ← LinearMap.adjoint_inner_left, adjoint_momentOp, hRL Y A, map_zero]
  rw [hsu, hsv, map_add, inner_add_left, inner_add_right, inner_add_right, hLL, hLR, hRL, hRR,
    ← hsu, ← hsv, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, blockEnd_apply,
    LinearMap.zero_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_splitEquiv,
    inner_splitEquiv, inner_zero_left, zero_add]; ring

theorem isSymmetric_of_adjoint_eq' {n : ℕ} {D : Module.End ℂ (Cn n)}
    (hD : LinearMap.adjoint D = D) : D.IsSymmetric := fun x y ↦ by
  rw [← LinearMap.adjoint_inner_right, hD]

theorem hasCriticalType_pos_eigenvalues {lam : AlgSpace m} {r : ℕ} {k : Fin r → ℤ}
    {d : Fin r → ℕ} (hcrit : HasCriticalType lam r k d) (hk0 : 0 < k ⟨0, hcrit.pos_r⟩) :
    ∃ (c : ℝ) (hD_symm : (critDeriv lam).IsSymmetric),
      0 < c ∧ critDeriv lam ∈ derivationSubalgebra lam ∧
      momentOp lam = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn m)) + critDeriv lam ∧
      (∀ i : Fin r, Module.finrank ℂ
        (Module.End.eigenspace ((c : ℂ) • critDeriv lam) (k i : ℂ)) = d i) ∧
      (∀ j : Fin m, 0 < hD_symm.eigenvalues finrank_euclideanSpace_fin j) ∧
      (Module.End.eigenspace ((c : ℂ) • critDeriv lam) 0 = ⊥) := by
  classical
  obtain ⟨c, D₀, hc, hD₀, hmom₀, hdim₀⟩ := hcrit.exists_decomp
  have hD_eq : D₀ = critDeriv lam :=
    (criticalPoint_decomposition_eq hcrit.ne_zero hD₀ hmom₀).2.2.2.2.1
  rw [hD_eq] at hD₀ hmom₀ hdim₀
  have hD_symm : (critDeriv lam).IsSymmetric :=
    isSymmetric_of_adjoint_eq' (criticalPoint_decomposition_eq hcrit.ne_zero hD₀ hmom₀).1
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (j : Fin m) : critDeriv lam (b j) = (ev j : ℂ) • b j :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  let fiber : Fin r → Finset (Fin m) := fun i ↦
    Finset.univ.filter fun j : Fin m ↦ (c * ev j : ℂ) = (k i : ℂ)
  have hfinrank_eq (i : Fin r) :
      Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • critDeriv lam) (k i : ℂ)) =
        (fiber i).card := by
    let S : Set (Fin m) := {j : Fin m | (c * ev j : ℂ) = (k i : ℂ)}
    have hspan : Module.End.eigenspace ((c : ℂ) • critDeriv lam) (k i : ℂ) =
        Submodule.span ℂ (b '' S) := by
      refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
      · rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply] at hv
        rw [← b.sum_repr' v]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hj : (c * ev j : ℂ) = (k i : ℂ)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
        · have h1 := congrArg (⟪b j, ·⟫_ℂ) hv
          rw [inner_smul_right, ← hD_symm (b j) v, hDb j, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal] at h1
          rw [(mul_eq_zero.mp (by linear_combination h1 :
            ((c * ev j : ℂ) - (k i : ℂ)) * ⟪b j, v⟫_ℂ = 0)).resolve_left (sub_ne_zero.mpr hj),
            zero_smul]
          exact Submodule.zero_mem _
      · rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.smul_apply, hDb j,
          smul_smul, hj]
    have hrange : Set.range (⇑b.toBasis ∘ (Subtype.val : S → Fin m)) = b '' S := by
      ext x; simp [S]
    rw [hspan, ← hrange,
      finrank_span_eq_card (b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective)]
    simp [S, fiber, Fintype.card_subtype]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) fiber := by
    intro i₁ _ i₂ _ hne; change Disjoint (fiber i₁) (fiber i₂); rw [Finset.disjoint_left]
    intro j hj₁ hj₂; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hcrit.strictMono.injective (Int.cast_injective (hj₁.symm.trans hj₂)))
  have hbiUnion : Finset.univ.biUnion fiber = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne ↦ hdisj hi₁ hi₂ hne)]
    simp_rw [fun i ↦ (hfinrank_eq i).symm.trans (hdim₀ i)]; rw [hcrit.sum_d, Fintype.card_fin]
  have hev_pos (j : Fin m) : 0 < ev j := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hbiUnion.symm ▸ Finset.mem_univ j)
    have hceq : c * ev j = (k i : ℝ) :=
      Complex.ofReal_injective (by simpa [fiber] using (Finset.mem_filter.mp hi).2)
    have hki_pos : (0 : ℝ) < (k i : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hk0 (hcrit.strictMono.monotone
        (show (⟨0, hcrit.pos_r⟩ : Fin r) ≤ i from Nat.zero_le _))
    nlinarith
  have hker0 : Module.End.eigenspace ((c : ℂ) • critDeriv lam) 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    rw [Module.End.mem_eigenspace_iff, zero_smul, LinearMap.smul_apply] at hv; rw [← b.sum_repr' v]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 := congrArg (⟪b j, ·⟫_ℂ) hv
    rw [inner_smul_right, ← hD_symm (b j) v, hDb j, inner_smul_left, Complex.conj_ofReal,
      inner_zero_right] at h1
    rw [(mul_eq_zero.mp (by linear_combination h1 :
      ((c : ℂ) * (ev j : ℂ)) * ⟪b j, v⟫_ℂ = 0)).resolve_left (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.ofReal_ne_zero.mpr (hev_pos j).ne')),
      zero_smul]
  exact ⟨c, hD_symm, hc, hD₀, hmom₀, hdim₀, hev_pos, hker0⟩

theorem trace_mulOp_adjoint_eq_zero_of_pos_derivation {lam : AlgSpace m}
    {D : Module.End ℂ (Cn m)} (hD_symm : D.IsSymmetric) (hD_der : D ∈ derivationSubalgebra lam)
    (hev_pos : ∀ j : Fin m, 0 < hD_symm.eigenvalues finrank_euclideanSpace_fin j)
    {T : Module.End ℂ (Cn m)} (hcomm : D * T = T * D) (X : Cn m) :
    LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (leftMulOp lam X) * T) = 0 ∧
      LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (rightMulOp lam X) * T) = 0 := by
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (j : Fin m) : D (b j) = (ev j : ℂ) • b j :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  have hDT (j : Fin m) : D (T (b j)) = (ev j : ℂ) • T (b j) := by
    simpa [mul_apply_eq_comp, hDb j, map_smul] using LinearMap.congr_fun hcomm (b j)
  have hder := (mem_derivationSubalgebra_iff lam D).mp hD_der
  have horth (i j : Fin m) :
      ⟪lam (b i) (b j), T (b j)⟫_ℂ = 0 ∧ ⟪lam (b j) (b i), T (b j)⟫_ℂ = 0 := by
    have hne : ((ev i : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (hev_pos i).ne'
    constructor
    · have h1 : D (lam (b i) (b j)) = ((ev i + ev j : ℝ) : ℂ) • lam (b i) (b j) := by
        rw [hder, hDb i, hDb j, AlgSpace.map_smul_left, AlgSpace.map_smul_right, ← add_smul]
        push_cast; rfl
      have hs := hD_symm (lam (b i) (b j)) (T (b j))
      rw [h1, hDT j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs
      exact (mul_eq_zero.mp (by push_cast at hs; linear_combination hs :
        (ev i : ℂ) * ⟪lam (b i) (b j), T (b j)⟫_ℂ = 0)).resolve_left hne
    · have h2 : D (lam (b j) (b i)) = ((ev j + ev i : ℝ) : ℂ) • lam (b j) (b i) := by
        rw [hder, hDb j, hDb i, AlgSpace.map_smul_left, AlgSpace.map_smul_right, ← add_smul]
        push_cast; rfl
      have hs := hD_symm (lam (b j) (b i)) (T (b j))
      rw [h2, hDT j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs
      exact (mul_eq_zero.mp (by push_cast at hs; linear_combination hs :
        (ev i : ℂ) * ⟪lam (b j) (b i), T (b j)⟫_ℂ = 0)).resolve_left hne
  rw [← b.sum_repr' X]
  have hlin (F : Cn m →ₗ[ℂ] Module.End ℂ (Cn m)) (hF : ∀ i j, ⟪F (b i) (b j), T (b j)⟫_ℂ = 0) :
      LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (F (∑ i, ⟪b i, X⟫_ℂ • b i)) * T) = 0 := by
    rw [map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, map_smulₛₗ, smul_mul_assoc, map_smul, LinearMap.trace_eq_sum_inner _ b,
      Finset.sum_eq_zero fun j _ ↦ by
        rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right]; exact hF i j, smul_zero]
  exact ⟨hlin (leftMulBilin lam) fun i j ↦ (horth i j).1,
    hlin (rightMulBilin lam) fun i j ↦ (horth i j).2⟩

theorem blockEnd_zero_mem_derivationSubalgebra {f : AlgSpace d₁}
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)} {lam : AlgSpace m} {D : Module.End ℂ (Cn m)}
    (hD_der : D ∈ derivationSubalgebra lam)
    (hcomm : ∀ A : Cn d₁, D * Lρ A = Lρ A * D ∧ D * Rρ A = Rρ A * D) :
    blockEnd (0 : Module.End ℂ (Cn d₁)) D ∈ derivationSubalgebra (extAlg f Lρ Rρ lam) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]; intro u v
  obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv d₁ m).surjective u
  obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv d₁ m).surjective v
  simp only [extAlg_apply, blockEnd_apply, LinearMap.zero_apply, map_zero, zero_add, add_zero]
  rw [← (splitEquiv d₁ m).map_add]; congr 1; refine Prod.ext (by simp) ?_
  have hL : D (Lρ A Y) = Lρ A (D Y) := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm A).1 Y
  have hR : D (Rρ B X) = Rρ B (D X) := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm B).2 X
  have hlam := (mem_derivationSubalgebra_iff lam D).mp hD_der X Y
  simp only [Prod.snd_add, map_add, hL, hR, hlam]; abel

private theorem finrank_eigenspace_blockEnd_zero {T : Module.End ℂ (Cn m)} (α : ℂ) :
    (α = 0 → Module.End.eigenspace T 0 = ⊥ →
      Module.finrank ℂ (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁)) T) 0) = d₁) ∧
    (α ≠ 0 →
      Module.finrank ℂ (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁)) T) α) =
        Module.finrank ℂ (Module.End.eigenspace T α)) := by
  constructor
  · rintro rfl hbot
    let e : Cn d₁ ≃ₗ[ℂ] Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁)) T) 0 :=
      { toFun := fun A ↦ ⟨splitEquiv d₁ m (A, 0), by
          rw [Module.End.mem_eigenspace_iff, blockEnd_apply]; simp⟩
        invFun := fun v ↦ ((splitEquiv d₁ m).symm v.1).1
        left_inv := fun _ ↦ by simp
        right_inv := fun v ↦ Subtype.ext <| by
          obtain ⟨⟨A, X⟩, hv⟩ := (splitEquiv d₁ m).surjective v.1
          have hmem := v.2
          rw [← hv, Module.End.mem_eigenspace_iff, blockEnd_apply, zero_smul,
            LinearMap.zero_apply] at hmem
          have hTX : T X = 0 := by simpa using congrArg (fun w ↦ ((splitEquiv d₁ m).symm w).2) hmem
          have hX0 : X = 0 := (Submodule.mem_bot ℂ).mp <|
            hbot ▸ (Module.End.mem_eigenspace_iff.mpr (by simpa using hTX))
          change splitEquiv d₁ m (((splitEquiv d₁ m).symm v.1).1, 0) = v.1
          rw [← hv, LinearEquiv.symm_apply_apply, hX0]
        map_add' := fun A B ↦ Subtype.ext (by
          change splitEquiv d₁ m (A + B, 0) =
            splitEquiv d₁ m (A, 0) + splitEquiv d₁ m (B, 0)
          rw [← map_add]; simp)
        map_smul' := fun c A ↦ Subtype.ext (by
          change splitEquiv d₁ m (c • A, 0) = c • splitEquiv d₁ m (A, 0)
          rw [← map_smul]; simp) }
    rw [← e.finrank_eq, finrank_euclideanSpace_fin]
  · intro hα
    let e : Module.End.eigenspace T α ≃ₗ[ℂ]
        Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁)) T) α :=
      { toFun := fun X ↦ ⟨splitEquiv d₁ m (0, X.1), by
          rw [Module.End.mem_eigenspace_iff, blockEnd_apply, LinearMap.zero_apply,
            Module.End.mem_eigenspace_iff.mp X.2, ← map_smul]; simp⟩
        invFun := fun v ↦ ⟨((splitEquiv d₁ m).symm v.1).2, by
          obtain ⟨⟨A, X⟩, hv⟩ := (splitEquiv d₁ m).surjective v.1
          have hmem := v.2
          rw [← hv, Module.End.mem_eigenspace_iff, blockEnd_apply, LinearMap.zero_apply,
            ← map_smul] at hmem
          rw [← hv, LinearEquiv.symm_apply_apply, Module.End.mem_eigenspace_iff]
          exact congrArg Prod.snd ((splitEquiv d₁ m).injective hmem)⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext <| by
          obtain ⟨⟨A, X⟩, hv⟩ := (splitEquiv d₁ m).surjective v.1
          have hmem := v.2
          rw [← hv, Module.End.mem_eigenspace_iff, blockEnd_apply, LinearMap.zero_apply,
            ← map_smul] at hmem
          have hA0 : A = 0 := (smul_eq_zero.mp
            (congrArg Prod.fst ((splitEquiv d₁ m).injective hmem)).symm).resolve_left hα
          change splitEquiv d₁ m (0, ((splitEquiv d₁ m).symm v.1).2) = v.1
          rw [← hv, LinearEquiv.symm_apply_apply, hA0]
        map_add' := fun X Y ↦ Subtype.ext (by
          change splitEquiv d₁ m (0, X.1 + Y.1) =
            splitEquiv d₁ m (0, X.1) + splitEquiv d₁ m (0, Y.1)
          rw [← map_add]; simp)
        map_smul' := fun c X ↦ Subtype.ext (by
          change splitEquiv d₁ m (0, c • X.1) = c • splitEquiv d₁ m (0, X.1)
          rw [← map_smul]; simp) }
    exact e.finrank_eq.symm

theorem hasCriticalType_ext_of_momentOp_eq (hd₁ : 0 < d₁) {f : AlgSpace d₁}
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)} {lam : AlgSpace m} {r : ℕ} {k : Fin r → ℤ}
    {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d) (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩)
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hmom : momentOp (extAlg f Lρ Rρ lam) =
      (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) + blockEnd 0 (critDeriv lam)) :
    let μ := extAlg f Lρ Rρ lam
    μ ≠ 0 ∧ critScalar μ = critScalar lam ∧
      HasCriticalType μ (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) := by
  let μ := extAlg f Lρ Rρ lam
  obtain ⟨c, _, hc, hD_der, _, hdim, _, hker0⟩ := hasCriticalType_pos_eigenvalues hcrit_lam hk0
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hcrit_lam.ne_zero <| AlgSpace.ext fun X Y ↦ by
    simpa [μ] using congrArg (fun σ : AlgSpace (d₁ + m) ↦
      ((splitEquiv d₁ m).symm (σ (splitEquiv d₁ m (0, X)) (splitEquiv d₁ m (0, Y)))).2) h0
  have hD'_der := blockEnd_zero_mem_derivationSubalgebra (f := f) hD_der hcomm
  have hc_eq : critScalar μ = critScalar lam :=
    (criticalPoint_decomposition_eq hμ_ne hD'_der hmom).2.1.symm
  have hstrict : StrictMono (Fin.cons (0 : ℤ) k) := by
    intro a b hab; revert hab
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j _ ↦ ?_) b
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact lt_of_lt_of_le hk0 (hcrit_lam.strictMono.monotone
        (show (⟨0, hcrit_lam.pos_r⟩ : Fin r) ≤ j from Nat.zero_le _))
    · refine Fin.cases (fun h ↦ absurd h (not_lt_of_ge (Fin.zero_le _))) (fun j hij ↦ ?_) b
      simp only [Fin.cons_succ]; exact hcrit_lam.strictMono (Fin.succ_lt_succ_iff.mp hij)
  have hgcd : Finset.univ.gcd (fun i : Fin (r + 1) ↦
      ((Fin.cons (0 : ℤ) k : Fin (r + 1) → ℤ) i).natAbs) = 1 := by
    have hgcd_lam := hcrit_lam.coprime.resolve_left fun h ↦ hk0.ne' (h ⟨0, hcrit_lam.pos_r⟩)
    have hdvd : (Finset.univ.gcd fun i : Fin (r + 1) ↦
        ((Fin.cons (0 : ℤ) k : Fin (r + 1) → ℤ) i).natAbs) ∣
        Finset.univ.gcd (fun i : Fin r ↦ (k i).natAbs) :=
      Finset.dvd_gcd fun j _ ↦ by
        simpa using Finset.gcd_dvd (f := fun i : Fin (r + 1) ↦
          ((Fin.cons (0 : ℤ) k : Fin (r + 1) → ℤ) i).natAbs) (Finset.mem_univ j.succ)
    rw [hgcd_lam] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  refine ⟨hμ_ne, hc_eq, ?_⟩
  rw [hasCriticalType_def]
  refine ⟨hμ_ne, Nat.succ_pos r, hstrict,
    fun i ↦ Fin.cases (by simpa using hd₁) (fun j ↦ by simpa using hcrit_lam.pos_d j) i,
    by rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hcrit_lam.sum_d],
    Or.inr hgcd, c, blockEnd 0 (critDeriv lam), hc, hD'_der, hc_eq ▸ hmom, fun i ↦ ?_⟩
  rw [blockEnd_smul, smul_zero]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h0 : (((Fin.cons (0 : ℤ) k : Fin (r + 1) → ℤ) 0 : ℤ) : ℂ) = 0 := by simp
    rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
      (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁))
        ((c : ℂ) • critDeriv lam)) α)) h0, Fin.cons_zero]
    exact (finrank_eigenspace_blockEnd_zero (d₁ := d₁) (T := (c : ℂ) • critDeriv lam) 0).1 rfl hker0
  · have h1 : (((Fin.cons (0 : ℤ) k : Fin (r + 1) → ℤ) j.succ : ℤ) : ℂ) = (k j : ℂ) := by simp
    rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
      (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁))
        ((c : ℂ) • critDeriv lam)) α)) h1, Fin.cons_succ]
    have hkj : (k j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (lt_of_lt_of_le hk0
      (hcrit_lam.strictMono.monotone
        (show (⟨0, hcrit_lam.pos_r⟩ : Fin r) ≤ j from Nat.zero_le _))).ne'
    rw [(finrank_eigenspace_blockEnd_zero (d₁ := d₁)
      (T := (c : ℂ) • critDeriv lam) (k j : ℂ)).2 hkj, hdim j]

theorem isLeibnizAlg_snd_of_extAlg {f : AlgSpace d₁}
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)} {lam : AlgSpace m}
    (hμ_leib : IsLeibnizAlg (extAlg f Lρ Rρ lam)) : IsLeibnizAlg lam := by
  rw [isLeibnizAlg_def]; intro X Y Z
  simpa using congrArg (fun w ↦ ((splitEquiv d₁ m).symm w).2)
    (hμ_leib.left_leibniz (splitEquiv d₁ m (0, X)) (splitEquiv d₁ m (0, Y))
      (splitEquiv d₁ m (0, Z)))

private theorem isSolvableLeibniz_congr {n : ℕ} {σ₁ σ₂ : AlgSpace n} (heq : σ₁ = σ₂)
    (h₁ : IsLeibnizAlg σ₁) (h₂ : IsLeibnizAlg σ₂)
    (hs : let _ := BracketAlg.toLeftLeibnizRing h₂; let _ := BracketAlg.toLeftLeibnizAlgebra h₂
      IsSolvableLeibniz ℂ (BracketAlg σ₂)) :
    let _ := BracketAlg.toLeftLeibnizRing h₁; let _ := BracketAlg.toLeftLeibnizAlgebra h₁
    IsSolvableLeibniz ℂ (BracketAlg σ₁) := by subst heq; exact hs

private theorem momentNormSq_congr {n : ℕ} {σ₁ σ₂ : AlgSpace n} (heq : σ₁ = σ₂)
    (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) :
    momentNormSq n (Projectivization.mk ℂ σ₁ h₁) =
      momentNormSq n (Projectivization.mk ℂ σ₂ h₂) := by subst heq; rfl

private theorem isSolvableLeibniz_extAlg_zero {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)}
    {lam : AlgSpace m} (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ lam))
    (hsolv_lam :
      let _ := BracketAlg.toLeftLeibnizRing (isLeibnizAlg_snd_of_extAlg hμ_leib)
      let _ := BracketAlg.toLeftLeibnizAlgebra (isLeibnizAlg_snd_of_extAlg hμ_leib)
      IsSolvableLeibniz ℂ (BracketAlg lam)) :
    let _ := BracketAlg.toLeftLeibnizRing hμ_leib
    let _ := BracketAlg.toLeftLeibnizAlgebra hμ_leib
    IsSolvableLeibniz ℂ (BracketAlg (extAlg 0 Lρ Rρ lam)) := by
  let _instLLR := BracketAlg.toLeftLeibnizRing hμ_leib
  let _instLLA := BracketAlg.toLeftLeibnizAlgebra hμ_leib
  let _instLLR_lam := BracketAlg.toLeftLeibnizRing (isLeibnizAlg_snd_of_extAlg hμ_leib)
  let _instLLA_lam := BracketAlg.toLeftLeibnizAlgebra (isLeibnizAlg_snd_of_extAlg hμ_leib)
  dsimp only at hsolv_lam ⊢; obtain ⟨t, ht⟩ := hsolv_lam
  let ι : BracketAlg lam →ₗ[ℂ] BracketAlg (extAlg 0 Lρ Rρ lam) :=
    { toFun := fun x ↦ ⟨splitEquiv d₁ m (0, x.val)⟩
      map_add' := fun x y ↦ BracketAlg.ext (by
        change splitEquiv d₁ m (0, x.val + y.val) =
          splitEquiv d₁ m (0, x.val) + splitEquiv d₁ m (0, y.val)
        rw [← map_add]; simp)
      map_smul' := fun c x ↦ BracketAlg.ext (by
        change splitEquiv d₁ m (0, c • x.val) = c • splitEquiv d₁ m (0, x.val)
        rw [← map_smul]; simp) }
  have hstep1 : leibnizDerivedSeries ℂ (BracketAlg (extAlg 0 Lρ Rρ lam)) 1 ≤
      (⊤ : Submodule ℂ (BracketAlg lam)).map ι := by
    rw [leibnizDerivedSeries_succ, leibnizDerivedSeries_zero, leibnizProduct_le_iff]
    intro u _ v _
    obtain ⟨⟨A, X⟩, hu⟩ := (splitEquiv d₁ m).surjective u.val
    obtain ⟨⟨B, Y⟩, hv⟩ := (splitEquiv d₁ m).surjective v.val
    refine ⟨⟨Lρ A Y + Rρ B X + lam X Y⟩, Submodule.mem_top, BracketAlg.ext ?_⟩
    change splitEquiv d₁ m (0, _) = extAlg 0 Lρ Rρ lam u.val v.val
    rw [← hu, ← hv, extAlg_apply, AlgSpace.zero_apply]
  have hmap_ds : ∀ k : ℕ, idealDerivedSeries ℂ ((⊤ : Submodule ℂ (BracketAlg lam)).map ι) k ≤
      (leibnizDerivedSeries ℂ (BracketAlg lam) k).map ι := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [idealDerivedSeries_succ, leibnizDerivedSeries_succ]
      refine (leibnizProduct_mono ih ih).trans (leibnizProduct_le_iff.mpr ?_)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨⁅x, y⁆, lie_mem_leibnizProduct hx hy, BracketAlg.ext (by simp [ι])⟩
  refine ⟨t + 1, le_bot_iff.mp ?_⟩
  change idealDerivedSeries ℂ (⊤ : Submodule ℂ (BracketAlg (extAlg 0 Lρ Rρ lam))) (t + 1) ≤ ⊥
  rw [idealDerivedSeries_add]
  exact ((idealDerivedSeries_mono hstep1 t).trans (hmap_ds t)).trans (by rw [ht, Submodule.map_bot])

private theorem isSolvableLeibniz_of_hasCriticalType_pos {lam : AlgSpace m}
    (hlam_leib : IsLeibnizAlg lam) {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (hcrit : HasCriticalType lam r k d) (hk0 : 0 < k ⟨0, hcrit.pos_r⟩) :
    let _ := BracketAlg.toLeftLeibnizRing hlam_leib
    let _ := BracketAlg.toLeftLeibnizAlgebra hlam_leib
    IsSolvableLeibniz ℂ (BracketAlg lam) := by
  let _instLLR := BracketAlg.toLeftLeibnizRing hlam_leib
  let _instLLA := BracketAlg.toLeftLeibnizAlgebra hlam_leib
  dsimp only
  obtain ⟨_, hD_symm, _, hD_der, _, _, hev_pos, _⟩ := hasCriticalType_pos_eigenvalues hcrit hk0
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (j : Fin m) : critDeriv lam (b j) = (ev j : ℂ) • b j :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  have hder := (mem_derivationSubalgebra_iff lam _).mp hD_der
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, pos_of_algSpace_ne_zero hcrit.ne_zero⟩, Finset.mem_univ _⟩
  let emin : ℝ := Finset.univ.inf' hne ev; let emax : ℝ := Finset.univ.sup' hne ev
  have hemin_pos : 0 < emin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hev_pos j
  let W : ℝ → Submodule ℂ (BracketAlg lam) := fun t ↦
    Submodule.span ℂ { x : BracketAlg lam | ∃ j : Fin m, t ≤ ev j ∧ x = ⟨b j⟩ }
  have hsum_b (f : Fin m → ℂ) :
      (∑ j : Fin m, f j • (⟨b j⟩ : BracketAlg lam)).val = ∑ j : Fin m, f j • b j := by
    rw [← BracketAlg.linearEquiv_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, BracketAlg.linearEquiv_apply]
  have hW_top : ⊤ ≤ W emin := fun x _ ↦ by
    rw [show x = ∑ j : Fin m, ⟪b j, x.val⟫_ℂ • (⟨b j⟩ : BracketAlg lam) from
      BracketAlg.ext (by rw [hsum_b, b.sum_repr'])]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.inf'_le ev (Finset.mem_univ j), rfl⟩)
  have hW_prod (s t : ℝ) : leibnizProduct ℂ (W s) (W t) ≤ W (s + t) := by
    rw [leibnizProduct_le_iff]; intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ hx' =>
      rcases hx' with ⟨i, hi, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hy' =>
        rcases hy' with ⟨j, hj, rfl⟩
        have hDxy : critDeriv lam (lam (b i) (b j)) =
            ((ev i + ev j : ℝ) : ℂ) • lam (b i) (b j) := by
          rw [hder, hDb i, hDb j, AlgSpace.map_smul_left, AlgSpace.map_smul_right, ← add_smul]
          push_cast; rfl
        rw [show ⁅(⟨b i⟩ : BracketAlg lam), ⟨b j⟩⁆ =
            ∑ l : Fin m, ⟪b l, lam (b i) (b j)⟫_ℂ • (⟨b l⟩ : BracketAlg lam) from
          BracketAlg.ext (by rw [BracketAlg.bracket_val, hsum_b, b.sum_repr'])]
        refine Submodule.sum_mem _ fun l _ ↦ ?_
        by_cases hl : ev l = ev i + ev j
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by linarith, rfl⟩)
        · have hs := hD_symm (b l) (lam (b i) (b j))
          rw [hDb l, hDxy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs
          rw [(mul_eq_zero.mp (by linear_combination hs :
            ((ev l : ℂ) - ((ev i + ev j : ℝ) : ℂ)) * ⟪b l, lam (b i) (b j)⟫_ℂ = 0)).resolve_left
              (sub_ne_zero.mpr (Complex.ofReal_injective.ne hl)), zero_smul]
          exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ c ha
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
    | smul c _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ c ha
  have hds : ∀ k : ℕ, leibnizDerivedSeries ℂ (BracketAlg lam) k ≤
      W (((2 ^ k : ℕ) : ℝ) * emin) := fun k ↦ by
    induction k with
    | zero => simpa using hW_top
    | succ k ih =>
      rw [leibnizDerivedSeries_succ]
      refine (leibnizProduct_mono ih ih).trans ((hW_prod _ _).trans ?_)
      rw [show ((2 ^ k : ℕ) : ℝ) * emin + ((2 ^ k : ℕ) : ℝ) * emin =
        ((2 ^ (k + 1) : ℕ) : ℝ) * emin by push_cast [pow_succ]; ring]
  obtain ⟨N, hN⟩ := exists_nat_gt (emax / emin)
  have hpow_gt : emax < ((2 ^ N : ℕ) : ℝ) * emin := by
    have hlt : (N : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    nlinarith [(div_lt_iff₀ hemin_pos).mp hN]
  refine ⟨N, le_bot_iff.mp ((hds N).trans (Submodule.span_le.mpr ?_))⟩
  rintro x ⟨j, hj, rfl⟩; linarith [Finset.le_sup' ev (Finset.mem_univ j)]

end MomentOpBlocks

/-! ### 4. Solvable Extensions (Theorem 4.9, Companion, and Remark 4.10.1) -/

section SolvableExtensions

variable {d₁ m : ℕ}

/-- Shared isometric-extension, left-Leibniz, and solvability properties for a solvable extension
image `(blockGL g₁ 1) • extAlg 0 Lρ Rρ lam`. -/
abbrev SolvableExtBase {d₁ m : ℕ} (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (lam : AlgSpace m)
    (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ lam)) (hip : HermitianInnerProduct d₁)
    (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)) : Prop :=
  let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
  let μ := extAlg 0 Lρ Rρ lam
  let μ' := g • μ
  AreIsometric μ (extMetric hip m) μ' (stdHermitianInner (d₁ + m)) ∧
  IsLeibnizAlg μ' ∧
  (let _ := BracketAlg.toLeftLeibnizRing (hμ_leib.gl_smul g)
   let _ := BracketAlg.toLeftLeibnizAlgebra (hμ_leib.gl_smul g)
   IsSolvableLeibniz ℂ (BracketAlg μ'))

/-- Full critical-point conclusion for solvable extensions of a critical point `lam` of positive
type `(k, d)`. -/
abbrev SolvableExtConclusion {d₁ m r : ℕ} {lam : AlgSpace m} (k : Fin r → ℤ) (d : Fin r → ℕ)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ lam))
    (hip : HermitianInnerProduct d₁) (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)) : Prop :=
  let μ' := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg 0 Lρ Rρ lam
  SolvableExtBase Lρ Rρ lam hμ_leib hip g₁ ∧
  μ' ≠ 0 ∧ HasCriticalType μ' (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) ∧
  critScalar μ' = critScalar lam ∧
  momentOp μ' = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
    blockEnd 0 (critDeriv lam)

/-- Full critical-point conclusion for abelian-nilradical solvable extensions (`lam = 0`). -/
abbrev SolvableExtAbelianConclusion {d₁ m : ℕ} (c : ℝ)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)) (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ 0))
    (hip : HermitianInnerProduct d₁) (g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)) : Prop :=
  let μ' := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg 0 Lρ Rρ 0
  SolvableExtBase Lρ Rρ 0 hμ_leib hip g₁ ∧
  ∃ (hμ' : μ' ≠ 0),
    HasCriticalType μ' 2 ![0, 1] ![d₁, m] ∧ critScalar μ' = c ∧
    momentOp μ' = (c : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
      blockEnd 0 (((-c : ℝ) : ℂ) • (1 : Module.End ℂ (Cn m))) ∧
    momentNormSq (d₁ + m) (Projectivization.mk ℂ μ' hμ') = 4 / (d₁ : ℝ)

/-- Solvable extension critical-point theorem for any explicit `g₁ ∈ GL(d₁, ℂ)` satisfying
`g₁ • hip = stdHermitianInner d₁`, under the relaxed left-Leibniz hypothesis of Remark 4.10.1. -/
theorem solvable_extension_critical_point_of_gl (hd₁ : 0 < d₁) {lam : AlgSpace m} {r : ℕ}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d)
    (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm : ∀ A : Cn d₁,
      Lρ A * LinearMap.adjoint (Lρ A) = LinearMap.adjoint (Lρ A) * Lρ A ∧
      Rρ A * LinearMap.adjoint (Rρ A) = LinearMap.adjoint (Rρ A) * Rρ A)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0)
    {g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)}
    (hg₁ : g₁ • solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz =
      stdHermitianInner d₁) :
    SolvableExtConclusion k d Lρ Rρ hμ_leib
      (solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz) g₁ := by
  let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
  let μ := extAlg 0 Lρ Rρ lam
  let Lρ' := Lρ.comp g₁.toLinearEquiv.symm.toLinearMap
  let Rρ' := Rρ.comp g₁.toLinearEquiv.symm.toLinearMap
  have hμ'_eq : g • μ = extAlg 0 Lρ' Rρ' lam := by
    simpa [g, μ, Lρ', Rρ'] using blockGL_smul_extAlg g₁ 0 Lρ Rρ lam
  obtain ⟨_, hD_symm, _, hD_der, hmom_lam, _, hev_pos, _⟩ :=
    hasCriticalType_pos_eigenvalues hcrit_lam hk0
  have hcomm' (A : Cn d₁) : critDeriv lam * Lρ' A = Lρ' A * critDeriv lam ∧
      critDeriv lam * Rρ' A = Rρ' A * critDeriv lam := hcomm (g₁.toLinearEquiv.symm A)
  have hnorm' (A : Cn d₁) : Lρ' A * LinearMap.adjoint (Lρ' A) = LinearMap.adjoint (Lρ' A) * Lρ' A ∧
      Rρ' A * LinearMap.adjoint (Rρ' A) = LinearMap.adjoint (Rρ' A) * Rρ' A :=
    hnorm (g₁.toLinearEquiv.symm A)
  have hmom_eq : momentOp (extAlg 0 Lρ' Rρ' lam) =
      (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) + blockEnd 0 (critDeriv lam) := by
    refine momentOp_eq_block_of_inner (fun A B ↦ ?_) (fun X B ↦ ?_) (fun X Y ↦ ?_)
    · rw [inner_momentOp_extAlg_left_left, momentOp_zero, LinearMap.zero_apply, inner_zero_left,
        zero_sub]
      have hhip := congrArg (fun h' : HermitianInnerProduct d₁ ↦ h'.form A B) hg₁
      simp only [gl_smul_hermitianInnerProduct_form_apply, solvExtMetric_form_apply,
        stdHermitianInner_form_apply] at hhip
      have hc_ne : (critScalar lam : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (critScalar_neg hcrit_lam.ne_zero).ne
      rw [← hhip]
      change -(2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ (g₁.toLinearEquiv.symm A)) *
          Lρ (g₁.toLinearEquiv.symm B))) -
        2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ (g₁.toLinearEquiv.symm A)) *
          Rρ (g₁.toLinearEquiv.symm B)) = _
      push_cast; field_simp [hc_ne]; ring
    · rw [inner_momentOp_extAlg_right_left,
        (trace_mulOp_adjoint_eq_zero_of_pos_derivation hD_symm hD_der hev_pos (hcomm' B).1 X).1,
        (trace_mulOp_adjoint_eq_zero_of_pos_derivation hD_symm hD_der hev_pos (hcomm' B).2 X).2]
      ring
    · rw [inner_momentOp_extAlg_right_right,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' (stdBasis d₁ i)).1, sub_self]; simp,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' (stdBasis d₁ i)).2, sub_self]; simp,
        mul_zero, add_zero, add_zero, hmom_lam, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have ⟨hμ'_ne, hc'_eq, hcrit'⟩ :=
    hasCriticalType_ext_of_momentOp_eq hd₁ hcrit_lam hk0 hcomm' hmom_eq
  have hμ'_leib : IsLeibnizAlg (g • μ) := hμ_leib.gl_smul g
  have hsolv := isSolvableLeibniz_congr hμ'_eq hμ'_leib (hμ'_eq ▸ hμ'_leib) <|
    isSolvableLeibniz_extAlg_zero (hμ'_eq ▸ hμ'_leib)
      (isSolvableLeibniz_of_hasCriticalType_pos
        (isLeibnizAlg_snd_of_extAlg (hμ'_eq ▸ hμ'_leib)) hcrit_lam hk0)
  refine ⟨⟨areIsometric_extMetric_blockGL hg₁ μ, hμ'_leib, hsolv⟩, ?_, ?_, ?_, ?_⟩
  · change g • μ ≠ 0; rw [hμ'_eq]; exact hμ'_ne
  · change HasCriticalType (g • μ) _ _ _; rw [hμ'_eq]; exact hcrit'
  · change critScalar (g • μ) = _; rw [hμ'_eq]; exact hc'_eq
  · change momentOp (g • μ) = _; rw [hμ'_eq]; exact hmom_eq

/-- Remark 4.10.1 for solvable extensions: Theorem 4.9 holds when $\lambda$ and
$\mu = \mathfrak{a} \ltimes_\rho \lambda$ are left Leibniz algebras (in fact, left-Leibnizness of
$\mu$ alone suffices without requiring $R_A^\rho \in \mathrm{Der}(\mu)$). -/
theorem solvable_extension_critical_point_of_leibniz (hd₁ : 0 < d₁) {lam : AlgSpace m} {r : ℕ}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d)
    (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm : ∀ A : Cn d₁,
      Lρ A * LinearMap.adjoint (Lρ A) = LinearMap.adjoint (Lρ A) * Lρ A ∧
      Rρ A * LinearMap.adjoint (Rρ A) = LinearMap.adjoint (Rρ A) * Rρ A)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0) :
    ∃ g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      SolvableExtConclusion k d Lρ Rρ hμ_leib
        (solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz) g₁ := by
  obtain ⟨g₁, hg₁⟩ := exists_gl_smul_hermitianInnerProduct
    (solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz) (stdHermitianInner d₁)
  exact ⟨g₁, solvable_extension_critical_point_of_gl hd₁ hcrit_lam hk0 Lρ Rρ hμ_leib hcomm hnorm
    hnz hg₁⟩

/-- Theorem 4.9 (Solvable extension): extending a symmetric Leibniz critical
point $[\lambda] \in S_m$ of positive critical type $(k_2 < \dots < k_r; d_2, \dots, d_r)$ by an
abelian Lie algebra of dimension $d_1$ yields a solvable symmetric Leibniz critical point of type
$(0 < k_2 < \dots < k_r; d_1, d_2, \dots, d_r)$. -/
theorem solvable_extension_critical_point (hd₁ : 0 < d₁) {lam : AlgSpace m} {r : ℕ}
    {k : Fin r → ℤ} {d : Fin r → ℕ}
    (hcrit_lam : HasCriticalType lam r k d) (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_sym : IsSymLeibnizAlg (extAlg 0 Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm : ∀ A : Cn d₁,
      Lρ A * LinearMap.adjoint (Lρ A) = LinearMap.adjoint (Lρ A) * Lρ A ∧
      Rρ A * LinearMap.adjoint (Rρ A) = LinearMap.adjoint (Rρ A) * Rρ A)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0) :
    ∃ g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
      let μ := extAlg 0 Lρ Rρ lam
      let μ' := g • μ
      let hip := solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz
      AreIsometric μ (extMetric hip m) μ' (stdHermitianInner (d₁ + m)) ∧
      IsSymLeibnizAlg μ' ∧
      (let _ := BracketAlg.toLeftLeibnizRing (hμ_sym.isLeibnizAlg.gl_smul g)
       let _ := BracketAlg.toLeftLeibnizAlgebra (hμ_sym.isLeibnizAlg.gl_smul g)
       IsSolvableLeibniz ℂ (BracketAlg μ')) ∧
      μ' ≠ 0 ∧ HasCriticalType μ' (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) ∧
      critScalar μ' = critScalar lam ∧
      momentOp μ' = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
        blockEnd 0 (critDeriv lam) := by
  obtain ⟨g₁, hg₁⟩ := exists_gl_smul_hermitianInnerProduct
    (solvExtMetric (critScalar_neg hcrit_lam.ne_zero) Lρ Rρ hnz) (stdHermitianInner d₁)
  have hres := solvable_extension_critical_point_of_gl hd₁ hcrit_lam hk0 Lρ Rρ
    hμ_sym.isLeibnizAlg hcomm hnorm hnz hg₁
  exact ⟨g₁, hres.1.1, hμ_sym.gl_smul _, hres.1.2.2, hres.2⟩

/-- Abelian-nilradical solvable extension companion for any explicit `g₁` realizing `solvExtMetric`:
extending the zero algebra on $\mathbb{C}^m$ yields a solvable critical point of type
$(0 < 1; d_1, m)$ with critical value $4 / d_1$. -/
theorem solvable_extension_abelian_nilradical_of_gl (hd₁ : 0 < d₁) (hm : 0 < m)
    {c : ℝ} (hc : c < 0) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ 0))
    (hnorm : ∀ A : Cn d₁,
      Lρ A * LinearMap.adjoint (Lρ A) = LinearMap.adjoint (Lρ A) * Lρ A ∧
      Rρ A * LinearMap.adjoint (Rρ A) = LinearMap.adjoint (Rρ A) * Rρ A)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0)
    {g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁)}
    (hg₁ : g₁ • solvExtMetric hc Lρ Rρ hnz = stdHermitianInner d₁) :
    SolvableExtAbelianConclusion c Lρ Rρ hμ_leib (solvExtMetric hc Lρ Rρ hnz) g₁ := by
  let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
  let μ := extAlg 0 Lρ Rρ 0
  let Lρ' := Lρ.comp g₁.toLinearEquiv.symm.toLinearMap
  let Rρ' := Rρ.comp g₁.toLinearEquiv.symm.toLinearMap
  have hμ'_eq : g • μ = extAlg 0 Lρ' Rρ' 0 := by
    simpa [g, μ, Lρ', Rρ'] using blockGL_smul_extAlg g₁ 0 Lρ Rρ 0
  have hnorm' (A : Cn d₁) : Lρ' A * LinearMap.adjoint (Lρ' A) = LinearMap.adjoint (Lρ' A) * Lρ' A ∧
      Rρ' A * LinearMap.adjoint (Rρ' A) = LinearMap.adjoint (Rρ' A) * Rρ' A :=
    hnorm (g₁.toLinearEquiv.symm A)
  let D_ab : Module.End ℂ (Cn m) := ((-c : ℝ) : ℂ) • (1 : Module.End ℂ (Cn m))
  have hmom_eq : momentOp (extAlg 0 Lρ' Rρ' 0) =
      (c : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) + blockEnd 0 D_ab := by
    refine momentOp_eq_block_of_inner (fun A B ↦ ?_) (fun X B ↦ ?_) (fun X Y ↦ ?_)
    · rw [inner_momentOp_extAlg_left_left, momentOp_zero, LinearMap.zero_apply, inner_zero_left,
        zero_sub]
      have hhip := congrArg (fun h' : HermitianInnerProduct d₁ ↦ h'.form A B) hg₁
      simp only [gl_smul_hermitianInnerProduct_form_apply, solvExtMetric_form_apply,
        stdHermitianInner_form_apply] at hhip
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne
      rw [← hhip]
      change -(2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Lρ (g₁.toLinearEquiv.symm A)) *
          Lρ (g₁.toLinearEquiv.symm B))) -
        2 * LinearMap.trace ℂ (Cn m) (LinearMap.adjoint (Rρ (g₁.toLinearEquiv.symm A)) *
          Rρ (g₁.toLinearEquiv.symm B)) = _
      push_cast; field_simp [hc_ne]; ring
    · rw [inner_momentOp_extAlg_right_left]; simp
    · rw [inner_momentOp_extAlg_right_right, momentOp_zero, LinearMap.zero_apply, inner_zero_left,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' (stdBasis d₁ i)).1, sub_self]; simp,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' (stdBasis d₁ i)).2, sub_self]; simp]
      simp only [D_ab, LinearMap.smul_apply, one_apply_eq_self, inner_smul_left]
      rw [Complex.conj_ofReal, Complex.ofReal_neg]; ring
  have hμ'_ne : extAlg 0 Lρ' Rρ' 0 ≠ 0 := fun h0 ↦ by
    let e0 : Cn d₁ := stdBasis d₁ ⟨0, hd₁⟩
    have hge0 : g₁.toLinearEquiv.symm e0 ≠ 0 := fun h ↦
      (stdBasis d₁).toBasis.ne_zero ⟨0, hd₁⟩ (g₁.toLinearEquiv.symm.injective (by simpa using h))
    rcases hnz _ hge0 with hL | hR
    · obtain ⟨Y, hY⟩ : ∃ Y : Cn m, Lρ' e0 Y ≠ 0 := by
        by_contra hall; push Not at hall; exact hL (LinearMap.ext hall)
      have h1 := congrArg (fun σ : AlgSpace (d₁ + m) ↦
        ((splitEquiv d₁ m).symm (σ (splitEquiv d₁ m (e0, 0)) (splitEquiv d₁ m (0, Y)))).2) h0
      exact hY (by simpa using h1)
    · obtain ⟨X, hX⟩ : ∃ X : Cn m, Rρ' e0 X ≠ 0 := by
        by_contra hall; push Not at hall; exact hR (LinearMap.ext hall)
      have h1 := congrArg (fun σ : AlgSpace (d₁ + m) ↦
        ((splitEquiv d₁ m).symm (σ (splitEquiv d₁ m (0, X)) (splitEquiv d₁ m (e0, 0)))).2) h0
      exact hX (by simpa using h1)
  have hD'_der : blockEnd (0 : Module.End ℂ (Cn d₁)) D_ab ∈
      derivationSubalgebra (extAlg 0 Lρ' Rρ' 0) :=
    blockEnd_zero_mem_derivationSubalgebra (by
      rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]; intro x y; simp)
      (fun A ↦ ⟨by simp [D_ab], by simp [D_ab]⟩)
  have hc_eq : critScalar (extAlg 0 Lρ' Rρ' 0) = c :=
    (criticalPoint_decomposition_eq hμ'_ne hD'_der hmom_eq).2.1.symm
  have hcrit : HasCriticalType (extAlg 0 Lρ' Rρ' 0) 2 ![0, 1] ![d₁, m] := by
    rw [hasCriticalType_def]
    have hscale_eq : (((-c)⁻¹ : ℝ) : ℂ) • D_ab = (1 : Module.End ℂ (Cn m)) := by
      dsimp only [D_ab]
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc.ne),
        Complex.ofReal_one, one_smul]
    refine ⟨hμ'_ne, by norm_num, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
      fun i ↦ by fin_cases i <;> simpa, by rw [Fin.sum_univ_two]; rfl, Or.inr (by decide),
      (-c)⁻¹, blockEnd 0 D_ab, inv_pos.mpr (neg_pos.mpr hc), hD'_der, hc_eq ▸ hmom_eq, fun i ↦ ?_⟩
    rw [blockEnd_smul, smul_zero, hscale_eq]
    fin_cases i
    · have h0 : (((![0, 1] : Fin 2 → ℤ) ⟨0, by omega⟩ : ℤ) : ℂ) = 0 := by simp
      dsimp only
      rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
        (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁))
          (1 : Module.End ℂ (Cn m))) α)) h0]
      exact (finrank_eigenspace_blockEnd_zero (d₁ := d₁) (T := (1 : Module.End ℂ (Cn m))) 0).1 rfl
        (by rw [Submodule.eq_bot_iff]; intro v hv; simpa [Module.End.mem_eigenspace_iff] using hv)
    · have h1 : (((![0, 1] : Fin 2 → ℤ) ⟨1, by omega⟩ : ℤ) : ℂ) = 1 := by simp
      dsimp only
      rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
        (Module.End.eigenspace (blockEnd (0 : Module.End ℂ (Cn d₁))
          (1 : Module.End ℂ (Cn m))) α)) h1,
        (finrank_eigenspace_blockEnd_zero (d₁ := d₁)
          (T := (1 : Module.End ℂ (Cn m))) 1).2 one_ne_zero,
        show Module.End.eigenspace (1 : Module.End ℂ (Cn m)) 1 = ⊤ by
          ext v; simp, finrank_top, finrank_euclideanSpace_fin]
      rfl
  have hnormSq : momentNormSq (d₁ + m) (Projectivization.mk ℂ (extAlg 0 Lρ' Rρ' 0) hμ'_ne) =
      4 / (d₁ : ℝ) := by
    rw [momentNormSq_eq_of_hasCriticalType_ne_zero hcrit (fun h ↦ by have := h 1; simp at this)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
      Int.cast_one, zero_mul, one_mul, zero_add, zero_pow (by decide : 2 ≠ 0), one_pow]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    push_cast; field_simp [hm_ne, hd₁_ne]; ring
  have hμ'_leib : IsLeibnizAlg (g • μ) := hμ_leib.gl_smul g
  have hsolv := isSolvableLeibniz_congr hμ'_eq hμ'_leib (hμ'_eq ▸ hμ'_leib) <|
    isSolvableLeibniz_extAlg_zero (hμ'_eq ▸ hμ'_leib) <| by
      let _ := BracketAlg.toLeftLeibnizRing (isLeibnizAlg_snd_of_extAlg (hμ'_eq ▸ hμ'_leib))
      let _ := BracketAlg.toLeftLeibnizAlgebra (isLeibnizAlg_snd_of_extAlg (hμ'_eq ▸ hμ'_leib))
      exact ⟨1, le_bot_iff.mp (leibnizProduct_le_iff.mpr fun x _ y _ ↦
        (Submodule.mem_bot ℂ).mpr (BracketAlg.ext (AlgSpace.zero_apply x.val y.val)))⟩
  have hμ'_ne' : g • μ ≠ 0 := by rw [hμ'_eq]; exact hμ'_ne
  refine ⟨⟨areIsometric_extMetric_blockGL hg₁ μ, hμ'_leib, hsolv⟩, hμ'_ne', ?_, ?_, ?_, ?_⟩
  · change HasCriticalType (g • μ) _ _ _; rw [hμ'_eq]; exact hcrit
  · change critScalar (g • μ) = _; rw [hμ'_eq]; exact hc_eq
  · change momentOp (g • μ) = _; rw [hμ'_eq]; exact hmom_eq
  · exact (momentNormSq_congr hμ'_eq hμ'_ne' hμ'_ne).trans hnormSq

/-- Abelian-nilradical solvable extension companion (existential `GL` version): extending the
zero algebra on $\mathbb{C}^m$ yields a solvable critical point of type $(0 < 1; d_1, m)$ with
critical value $4 / d_1$. -/
theorem solvable_extension_abelian_nilradical (hd₁ : 0 < d₁) (hm : 0 < m)
    {c : ℝ} (hc : c < 0) (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_leib : IsLeibnizAlg (extAlg 0 Lρ Rρ 0))
    (hnorm : ∀ A : Cn d₁,
      Lρ A * LinearMap.adjoint (Lρ A) = LinearMap.adjoint (Lρ A) * Lρ A ∧
      Rρ A * LinearMap.adjoint (Rρ A) = LinearMap.adjoint (Rρ A) * Rρ A)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → Lρ A ≠ 0 ∨ Rρ A ≠ 0) :
    ∃ g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      SolvableExtAbelianConclusion c Lρ Rρ hμ_leib (solvExtMetric hc Lρ Rρ hnz) g₁ := by
  obtain ⟨g₁, hg₁⟩ := exists_gl_smul_hermitianInnerProduct
    (solvExtMetric hc Lρ Rρ hnz) (stdHermitianInner d₁)
  exact ⟨g₁, solvable_extension_abelian_nilradical_of_gl hd₁ hm hc Lρ Rρ hμ_leib hnorm hnz hg₁⟩

end SolvableExtensions

end

end Papers.arxiv_2301_13203
