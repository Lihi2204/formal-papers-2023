/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bonorino, Giovanni Nunes, Álvaro
   Ramos, Jaime Ripoll, Lisandra Sauer, Miriam Telichevesky, "On the non-parabolicity of
   $Sol_3$", arXiv:2312.16302, https://arxiv.org/abs/2312.16302. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16302.SemidirectModel

/-!
# Classification of Left-Invariant Metrics on `Sol_3`

This module formalizes Proposition 2 (`propSol`) of
Bonorino–Nunes–Ramos–Ripoll–Sauer–Telichevesky (`arXiv:2312.16302`), using only standard Lean
axioms:

* `sol3_leftInvariantMetric_classification`: every metric Lie group `(G, g)` isomorphic as a Lie
  group to `SemidirectR2R (solMatrix 0)` is homothetic (with positive scale `c > 0`) and
  isometrically isomorphic as a Lie group to `SemidirectR2R (solMatrix a)` endowed with its
  canonical left-invariant metric for some `a ≥ 0`.
* `tauCetiSol_leftInvariantMetric_classification`: the same classification stated directly for
  metric Lie groups isomorphic to canonical `TauCeti.Sol`.
-/

public section

open Bundle Manifold
open scoped ContDiff Matrix InnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_16302

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "H0" => TauCeti.SemidirectR2R (solMatrix 0)

/-! ### Lie group isomorphisms `SemidirectR2R (solMatrix a) ≃ SemidirectR2R (solMatrix 0)` -/

private def basisCLM2 (b₁ b₂ : E2) : E2 →L[ℝ] E2 :=
  (!![b₁ 0, b₂ 0; b₁ 1, b₂ 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap

private lemma basisCLM2_apply (b₁ b₂ u : E2) :
    basisCLM2 b₁ b₂ u = u 0 • b₁ + u 1 • b₂ := by
  ext i
  fin_cases i <;>
    simp [basisCLM2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private def semidirectSolIsoFun (a : ℝ) (b₁ b₂ u₃ : E2)
    (p : TauCeti.SemidirectR2R (solMatrix a)) : H0 :=
  TauCeti.SemidirectR2R.mkHorizVert
    (p.x • b₁ + p.y • b₂ +
      (TauCeti.SemidirectR2R.expOp (solMatrix 0) p.z (TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃) -
        TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃))
    p.z

private theorem semidirectSolIsoFun_mul {a : ℝ} {b₁ b₂ u₃ : E2}
    (hb₁ : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₁ = b₁)
    (hb₂ : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₂ = a • b₁ - b₂)
    (p q : TauCeti.SemidirectR2R (solMatrix a)) :
    semidirectSolIsoFun a b₁ b₂ u₃ (p * q) =
      semidirectSolIsoFun a b₁ b₂ u₃ p * semidirectSolIsoFun a b₁ b₂ u₃ q := by
  have hexp_b₁ : ∀ t : ℝ,
      TauCeti.SemidirectR2R.expOp (solMatrix 0) t b₁ = Real.exp t • b₁ := by
    intro t
    have h := TauCeti.SemidirectR2R.expOp_apply_of_eigen (c := 1) (by simpa using hb₁) t
    simpa using h
  have hexp_b₂ : ∀ t : ℝ,
      TauCeti.SemidirectR2R.expOp (solMatrix 0) t b₂ =
        (a * Real.sinh t) • b₁ + Real.exp (-t) • b₂ := by
    intro t
    rw [expOp_solMatrix_eq]
    have hcs : Real.cosh t - Real.sinh t = Real.exp (-t) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, hb₂, smul_sub,
      smul_smul]
    rw [← hcs]
    module
  let w₃ := TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃
  apply TauCeti.SemidirectR2R.ext_horiz_vert
  · simp only [semidirectSolIsoFun, TauCeti.SemidirectR2R.horiz_mkHorizVert,
      TauCeti.SemidirectR2R.horiz_mul, TauCeti.SemidirectR2R.vert_eq_z,
      TauCeti.SemidirectR2R.z_mkHorizVert, solMatrix_mul_x, solMatrix_mul_y, solMatrix_mul_z,
      map_add, map_sub, map_smul, hexp_b₁, hexp_b₂, smul_smul]
    have hexp_add : TauCeti.SemidirectR2R.expOp (solMatrix 0) (p.z + q.z) w₃ =
        TauCeti.SemidirectR2R.expOp (solMatrix 0) p.z
          (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.z w₃) := by
      rw [TauCeti.SemidirectR2R.expOp_add]
      rfl
    rw [hexp_add]
    module
  · simp [semidirectSolIsoFun]

private def semidirectSolIsoInvFun (a : ℝ) (B_inv : Matrix (Fin 2) (Fin 2) ℝ) (w₃_shift : E2)
    (q : H0) : TauCeti.SemidirectR2R (solMatrix a) :=
  let diff := q.horiz - (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.vert w₃_shift - w₃_shift)
  TauCeti.SemidirectR2R.mkHorizVert (WithLp.toLp 2 (B_inv.mulVec diff.ofLp)) q.vert

private def semidirectSolIsoCoord (b₁ b₂ u₃ : E2) (x : E3) : E3 :=
  let w₃_shift := TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃
  TauCeti.SemidirectR2R.horizEmbedCLM
      (basisCLM2 b₁ b₂ (TauCeti.SemidirectR2R.horizCLM x) +
        (TauCeti.SemidirectR2R.expOp (solMatrix 0) (TauCeti.SemidirectR2R.vertCLM x) w₃_shift -
          w₃_shift)) +
    TauCeti.SemidirectR2R.vertEmbedCLM (TauCeti.SemidirectR2R.vertCLM x)

private lemma semidirectSolIsoFun_eq_coord (a : ℝ) (b₁ b₂ u₃ : E2) :
    semidirectSolIsoFun a b₁ b₂ u₃ =
      (TauCeti.SemidirectR2R.toVec (solMatrix 0)).symm ∘
        semidirectSolIsoCoord b₁ b₂ u₃ ∘ TauCeti.SemidirectR2R.toVec (solMatrix a) := by
  funext p
  apply (TauCeti.SemidirectR2R.toVec (solMatrix 0)).injective
  have hx : TauCeti.SemidirectR2R.horizCLM (TauCeti.SemidirectR2R.toVec (solMatrix a) p) =
      p.horiz := by
    rw [← TauCeti.SemidirectR2R.mkHorizVert_horiz_vert p,
      TauCeti.SemidirectR2R.toVec_mkHorizVert]
    simp
  have hz : TauCeti.SemidirectR2R.vertCLM (TauCeti.SemidirectR2R.toVec (solMatrix a) p) = p.z := by
    rw [← TauCeti.SemidirectR2R.mkHorizVert_horiz_vert p,
      TauCeti.SemidirectR2R.toVec_mkHorizVert, TauCeti.SemidirectR2R.vert_eq_z]
    simp
  simp only [Function.comp_apply, Equiv.apply_symm_apply, semidirectSolIsoFun,
    semidirectSolIsoCoord, TauCeti.SemidirectR2R.toVec_mkHorizVert, hx, hz, basisCLM2_apply,
    TauCeti.SemidirectR2R.horiz_apply_zero, TauCeti.SemidirectR2R.horiz_apply_one]

private theorem contMDiff_semidirectSolIsoFun (a : ℝ) (b₁ b₂ u₃ : E2) :
    ContMDiff J3 J3 ∞ (semidirectSolIsoFun a b₁ b₂ u₃) := by
  let w₃_shift := TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃
  have hact : ContDiff ℝ ω (fun x : E3 ↦
      TauCeti.SemidirectR2R.expOp (solMatrix 0) (TauCeti.SemidirectR2R.vertCLM x) w₃_shift) :=
    ((TauCeti.SemidirectR2R.contDiff_expOp (solMatrix 0)).comp
      TauCeti.SemidirectR2R.vertCLM.contDiff).clm_apply contDiff_const
  have hcoord : ContDiff ℝ ω (semidirectSolIsoCoord b₁ b₂ u₃) :=
    (TauCeti.SemidirectR2R.horizEmbedCLM.contDiff.comp
        (((basisCLM2 b₁ b₂).contDiff.comp TauCeti.SemidirectR2R.horizCLM.contDiff).add
          (hact.sub contDiff_const))).add
      (TauCeti.SemidirectR2R.vertEmbedCLM.contDiff.comp TauCeti.SemidirectR2R.vertCLM.contDiff)
  exact contMDiff_semidirect_of_toVec (semidirectSolIsoFun_eq_coord a b₁ b₂ u₃)
    (hcoord.of_le le_top)

private theorem contMDiff_semidirectSolIsoInvFun (a : ℝ) (B_inv : Matrix (Fin 2) (Fin 2) ℝ)
    (w₃_shift : E2) :
    ContMDiff J3 J3 ∞ (semidirectSolIsoInvFun a B_inv w₃_shift) := by
  let B_clm : E2 →L[ℝ] E2 := B_inv.toEuclideanLin.toContinuousLinearMap
  let g : E3 → E3 := fun x ↦
    TauCeti.SemidirectR2R.horizEmbedCLM
        (B_clm (TauCeti.SemidirectR2R.horizCLM x -
          (TauCeti.SemidirectR2R.expOp (solMatrix 0) (TauCeti.SemidirectR2R.vertCLM x) w₃_shift -
            w₃_shift))) +
      TauCeti.SemidirectR2R.vertEmbedCLM (TauCeti.SemidirectR2R.vertCLM x)
  have hact : ContDiff ℝ ω (fun x : E3 ↦
      TauCeti.SemidirectR2R.expOp (solMatrix 0) (TauCeti.SemidirectR2R.vertCLM x) w₃_shift) :=
    ((TauCeti.SemidirectR2R.contDiff_expOp (solMatrix 0)).comp
      TauCeti.SemidirectR2R.vertCLM.contDiff).clm_apply contDiff_const
  have hg : ContDiff ℝ ω g :=
    (TauCeti.SemidirectR2R.horizEmbedCLM.contDiff.comp
        (B_clm.contDiff.comp
          (TauCeti.SemidirectR2R.horizCLM.contDiff.sub (hact.sub contDiff_const)))).add
      (TauCeti.SemidirectR2R.vertEmbedCLM.contDiff.comp TauCeti.SemidirectR2R.vertCLM.contDiff)
  have heq : semidirectSolIsoInvFun a B_inv w₃_shift =
      (TauCeti.SemidirectR2R.toVec (solMatrix a)).symm ∘ g ∘
        TauCeti.SemidirectR2R.toVec (solMatrix 0) := by
    funext q
    apply (TauCeti.SemidirectR2R.toVec (solMatrix a)).injective
    have hx : TauCeti.SemidirectR2R.horizCLM (TauCeti.SemidirectR2R.toVec (solMatrix 0) q) =
        q.horiz := by
      rw [← TauCeti.SemidirectR2R.mkHorizVert_horiz_vert q,
        TauCeti.SemidirectR2R.toVec_mkHorizVert]
      simp
    have hz : TauCeti.SemidirectR2R.vertCLM (TauCeti.SemidirectR2R.toVec (solMatrix 0) q) =
        q.vert := by
      rw [← TauCeti.SemidirectR2R.mkHorizVert_horiz_vert q,
        TauCeti.SemidirectR2R.toVec_mkHorizVert]
      simp
    simp only [Function.comp_apply, Equiv.apply_symm_apply, semidirectSolIsoInvFun, g,
      TauCeti.SemidirectR2R.toVec_mkHorizVert, hx, hz]
    rfl
  exact contMDiff_semidirect_of_toVec heq (hg.of_le le_top)

private theorem hasFDerivAt_semidirectSolIsoCoord_zero (b₁ b₂ u₃ : E2) :
    HasFDerivAt (semidirectSolIsoCoord b₁ b₂ u₃)
      (TauCeti.SemidirectR2R.horizEmbedCLM.comp
          ((basisCLM2 b₁ b₂).comp TauCeti.SemidirectR2R.horizCLM +
            TauCeti.SemidirectR2R.vertCLM.smulRight u₃) +
        TauCeti.SemidirectR2R.vertEmbedCLM.comp TauCeti.SemidirectR2R.vertCLM)
      0 := by
  let w₃_shift := TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃
  have hact_deriv : HasDerivAt
      (fun s : ℝ ↦ TauCeti.SemidirectR2R.expOp (solMatrix 0) s w₃_shift) u₃ 0 := by
    have h0 := TauCeti.SemidirectR2R.hasDerivAt_expOp_apply (solMatrix 0) w₃_shift 0
    have hA0 : TauCeti.SemidirectR2R.Aop (solMatrix 0) w₃_shift = u₃ := by
      change (TauCeti.SemidirectR2R.Aop (solMatrix 0) *
        TauCeti.SemidirectR2R.Aop (solMatrix 0)) u₃ = u₃
      rw [Aop_solMatrix_sq 0, one_apply_eq_self]
    simpa [hA0] using h0
  have hact_fderiv : HasFDerivAt
      (fun x : E3 ↦
        TauCeti.SemidirectR2R.expOp (solMatrix 0) (TauCeti.SemidirectR2R.vertCLM x) w₃_shift -
          w₃_shift)
      (TauCeti.SemidirectR2R.vertCLM.smulRight u₃) 0 := by
    have hfd : HasFDerivAt (fun s : ℝ ↦ TauCeti.SemidirectR2R.expOp (solMatrix 0) s w₃_shift)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u₃)
        (TauCeti.SemidirectR2R.vertCLM (0 : E3)) := by
      rw [map_zero]
      exact hact_deriv.hasFDerivAt
    have hcomp_eq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u₃).comp
        TauCeti.SemidirectR2R.vertCLM = TauCeti.SemidirectR2R.vertCLM.smulRight u₃ := by
      ext v i
      simp
    rw [← hcomp_eq]
    exact (hfd.comp (0 : E3) TauCeti.SemidirectR2R.vertCLM.hasFDerivAt).sub_const w₃_shift
  have hlin := ((basisCLM2 b₁ b₂).comp TauCeti.SemidirectR2R.horizCLM).hasFDerivAt (x := (0 : E3))
  unfold semidirectSolIsoCoord
  exact (TauCeti.SemidirectR2R.horizEmbedCLM.hasFDerivAt.comp (0 : E3)
      (hlin.add hact_fderiv)).add
    (TauCeti.SemidirectR2R.vertEmbedCLM.comp TauCeti.SemidirectR2R.vertCLM).hasFDerivAt

/-! ### Orthogonal upper-triangularization of traceless `det = -1` matrices -/

private lemma exists_orth_upperTriangular (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ)
    (hm_tr : m₀₀ + m₁₁ = 0) (hm_det : m₀₀ * m₁₁ - m₀₁ * m₁₀ = -1) :
    ∃ q₀ q₁ a_signed : ℝ, q₀ ^ 2 + q₁ ^ 2 = 1 ∧
      m₀₀ * q₀ + m₀₁ * q₁ = q₀ ∧
      m₁₀ * q₀ + m₁₁ * q₁ = q₁ ∧
      m₀₀ * (-q₁) + m₀₁ * q₀ = a_signed * q₀ - (-q₁) ∧
      m₁₀ * (-q₁) + m₁₁ * q₀ = a_signed * q₁ - q₀ := by
  obtain ⟨q₀, q₁, hq_norm, hq_eig0, hq_eig1⟩ :
      ∃ q₀ q₁ : ℝ, q₀ ^ 2 + q₁ ^ 2 = 1 ∧
        m₀₀ * q₀ + m₀₁ * q₁ = q₀ ∧ m₁₀ * q₀ + m₁₁ * q₁ = q₁ := by
    by_cases hcase : m₀₀ = -1 ∧ m₁₀ = 0
    · rcases hcase with ⟨h00, h10⟩
      have h11 : m₁₁ = 1 := by linarith
      have hr_pos : 0 < m₀₁ ^ 2 + 4 := by positivity
      let s := Real.sqrt (m₀₁ ^ 2 + 4)
      have hs_sq : s ^ 2 = m₀₁ ^ 2 + 4 := Real.sq_sqrt hr_pos.le
      refine ⟨m₀₁ / s, 2 / s, ?_, ?_, ?_⟩
      · calc
          (m₀₁ / s) ^ 2 + (2 / s) ^ 2 = (m₀₁ ^ 2 + 4) / s ^ 2 := by ring
          _ = 1 := by rw [hs_sq, div_self hr_pos.ne']
      · rw [h00]; ring
      · rw [h10, h11]; ring
    · let r₀ := -m₀₀ - 1
      let r₁ := -m₁₀
      have hr_pos : 0 < r₀ ^ 2 + r₁ ^ 2 := by
        by_contra hle
        push Not at hle
        have hr0 : r₀ = 0 := by nlinarith [sq_nonneg r₀, sq_nonneg r₁]
        have hr1 : r₁ = 0 := by nlinarith [sq_nonneg r₀, sq_nonneg r₁]
        exact hcase ⟨by dsimp [r₀] at hr0; linarith, by dsimp [r₁] at hr1; linarith⟩
      let s := Real.sqrt (r₀ ^ 2 + r₁ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.2 hr_pos
      have hs_sq : s ^ 2 = r₀ ^ 2 + r₁ ^ 2 := Real.sq_sqrt hr_pos.le
      refine ⟨r₀ / s, r₁ / s, ?_, ?_, ?_⟩
      · calc
          (r₀ / s) ^ 2 + (r₁ / s) ^ 2 = (r₀ ^ 2 + r₁ ^ 2) / s ^ 2 := by ring
          _ = 1 := by rw [hs_sq, div_self hr_pos.ne']
      · dsimp [r₀, r₁]
        field_simp [hs_pos.ne']
        linear_combination hm_det - m₀₀ * hm_tr
      · dsimp [r₀, r₁]
        field_simp [hs_pos.ne']
        linear_combination -m₁₀ * hm_tr
  let v₀ := m₀₀ * (-q₁) + m₀₁ * q₀
  let v₁ := m₁₀ * (-q₁) + m₁₁ * q₀
  have hvw : v₀ * (-q₁) + v₁ * q₀ = -1 := by
    dsimp [v₀, v₁]
    linear_combination (q₀ ^ 2 + q₁ ^ 2) * hm_tr - q₀ * hq_eig0 - q₁ * hq_eig1 - hq_norm
  refine ⟨q₀, q₁, v₀ * q₀ + v₁ * q₁, hq_norm, hq_eig0, hq_eig1, ?_, ?_⟩
  · change v₀ = (v₀ * q₀ + v₁ * q₁) * q₀ - (-q₁)
    linear_combination -v₀ * hq_norm - q₁ * hvw
  · change v₁ = (v₀ * q₀ + v₁ * q₁) * q₁ - q₀
    linear_combination -v₁ * hq_norm + q₀ * hvw

/-! ### Classification of left-invariant metrics on `Sol_3` -/

/-- Every metric Lie group `(G, g)` isomorphic as a Lie group to `SemidirectR2R (solMatrix 0)` is
homothetic (of factor `c > 0`) and isometrically isomorphic as a Lie group to
`SemidirectR2R (solMatrix a)` endowed with its canonical left-invariant metric for some `a ≥ 0`. -/
theorem sol3_leftInvariantMetric_classification
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : H0 ≃ₘ^∞⟮J3, J⟯ G)
    (hΦ_mul : ∀ p q : H0, Φ (p * q) = Φ p * Φ q) :
    ∃ (a : ℝ) (c : ℝ) (Ψ : TauCeti.SemidirectR2R (solMatrix a) ≃ₘ^∞⟮J3, J⟯ G),
      0 ≤ a ∧ 0 < c ∧
        (∀ p q : TauCeti.SemidirectR2R (solMatrix a), Ψ (p * q) = Ψ p * Ψ q) ∧
        (∀ (p : TauCeti.SemidirectR2R (solMatrix a)) (v w : TangentSpace J3 p),
          inner ℝ (mfderiv J3 J Ψ p v) (mfderiv J3 J Ψ p w) = c * inner ℝ v w) := by
  have hΦ_one : Φ 1 = 1 := by
    have h1 := hΦ_mul 1 1
    rw [mul_one] at h1
    exact mul_left_cancel (a := Φ 1) (by rw [← h1, mul_one])
  let dΦ₁ : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J (1 : G) :=
    hΦ_one ▸ mfderiv J3 J Φ 1
  have hdΦ₁_inj : Function.Injective dΦ₁ := by
    have hmf_inj : Function.Injective (mfderiv J3 J Φ 1) := by
      intro v w hvw
      have h1 := congrArg (mfderiv J J3 Φ.symm (Φ 1)) hvw
      rw [Φ.mfderiv_symm_apply_mfderiv_apply (by simp) 1 v,
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) 1 w] at h1
      exact h1
    have hgen : ∀ (y : G) (hy : y = 1) (L : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J y),
        Function.Injective L →
          Function.Injective
            (hy ▸ L : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J (1 : G)) := by
      rintro _ rfl L hL; exact hL
    exact hgen (Φ 1) hΦ_one (mfderiv J3 J Φ 1) hmf_inj
  let g₁ : TangentSpace J3 (1 : H0) → TangentSpace J3 (1 : H0) → ℝ :=
    fun v w ↦ inner ℝ (dΦ₁ v) (dΦ₁ w)
  have hg₁_pos : ∀ v : TangentSpace J3 (1 : H0), v ≠ 0 → 0 < g₁ v v := fun v hv ↦
    real_inner_self_pos.2 fun h0 ↦ hv (hdΦ₁_inj (h0.trans (map_zero dΦ₁).symm))
  have hg₁_symm : ∀ v w, g₁ v w = g₁ w v := fun v w ↦ real_inner_comm _ _
  have hg₁_add_left : ∀ u v w, g₁ (u + v) w = g₁ u w + g₁ v w := fun u v w ↦ by
    simp [g₁, map_add, inner_add_left]
  have hg₁_smul_left : ∀ (r : ℝ) v w, g₁ (r • v) w = r * g₁ v w := fun r v w ↦ by
    simp [g₁, map_smul, real_inner_smul_left]
  have hg₁_add_right : ∀ u v w, g₁ u (v + w) = g₁ u v + g₁ u w := fun u v w ↦ by
    rw [hg₁_symm, hg₁_add_left, hg₁_symm v u, hg₁_symm w u]
  have hg₁_smul_right : ∀ (r : ℝ) v w, g₁ v (r • w) = r * g₁ v w := fun r v w ↦ by
    rw [hg₁_symm, hg₁_smul_left, hg₁_symm]
  -- Standard basis `e₀, e₁, e₂` of `T₁ H0` and Gram–Schmidt inside `span {e₀, e₁}`.
  let e₀ := TauCeti.SemidirectR2R.stdBasis (solMatrix 0) 0
  let e₁ := TauCeti.SemidirectR2R.stdBasis (solMatrix 0) 1
  let e₂ := TauCeti.SemidirectR2R.stdBasis (solMatrix 0) 2
  have he₀_ne : e₀ ≠ 0 := (TauCeti.SemidirectR2R.stdBasis (solMatrix 0)).orthonormal.ne_zero 0
  let n₀ := g₁ e₀ e₀
  have hn₀ : 0 < n₀ := hg₁_pos e₀ he₀_ne
  let f₀ : TangentSpace J3 (1 : H0) := (Real.sqrt n₀)⁻¹ • e₀
  have hf₀_norm : g₁ f₀ f₀ = 1 := by
    simp only [f₀, hg₁_smul_left, hg₁_smul_right]
    calc
      (Real.sqrt n₀)⁻¹ * ((Real.sqrt n₀)⁻¹ * n₀) = n₀ / Real.sqrt n₀ ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hn₀.le, div_self hn₀.ne']
  let f₁_raw : TangentSpace J3 (1 : H0) := e₁ - g₁ e₁ f₀ • f₀
  have hf₁_raw_ne : f₁_raw ≠ 0 := by
    intro h0
    have hlin : e₁ = g₁ e₁ f₀ • f₀ := sub_eq_zero.mp h0
    have hc := congrArg (fun v ↦ (tangentSpaceCastModel J3 (1 : H0) v) 1) hlin
    simp [e₀, e₁, f₀, TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis] at hc
  let n₁ := g₁ f₁_raw f₁_raw
  have hn₁ : 0 < n₁ := hg₁_pos f₁_raw hf₁_raw_ne
  let f₁ : TangentSpace J3 (1 : H0) := (Real.sqrt n₁)⁻¹ • f₁_raw
  have hf₁_norm : g₁ f₁ f₁ = 1 := by
    simp only [f₁, hg₁_smul_left, hg₁_smul_right]
    calc
      (Real.sqrt n₁)⁻¹ * ((Real.sqrt n₁)⁻¹ * n₁) = n₁ / Real.sqrt n₁ ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hn₁.le, div_self hn₁.ne']
  have hf₀_f₁ : g₁ f₀ f₁ = 0 := by
    have hraw : g₁ f₁_raw f₀ = 0 := by
      simp only [f₁_raw, g₁, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
      have hf₀' : inner ℝ (dΦ₁ f₀) (dΦ₁ f₀) = 1 := hf₀_norm
      rw [hf₀', mul_one, sub_self]
    simp only [f₁, hg₁_smul_right, hg₁_symm f₀ f₁_raw, hraw, mul_zero]
  -- Project `e₂` orthogonally to `span {f₀, f₁}` with vertical component `1`.
  let w₃ : TangentSpace J3 (1 : H0) := e₂ - g₁ e₂ f₀ • f₀ - g₁ e₂ f₁ • f₁
  have hw₃_f₀ : g₁ w₃ f₀ = 0 := by
    simp only [w₃, g₁, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    have hf₀' : inner ℝ (dΦ₁ f₀) (dΦ₁ f₀) = 1 := hf₀_norm
    have hf₁₀' : inner ℝ (dΦ₁ f₁) (dΦ₁ f₀) = 0 := (hg₁_symm f₁ f₀).trans hf₀_f₁
    rw [hf₀', hf₁₀']; ring
  have hw₃_f₁ : g₁ w₃ f₁ = 0 := by
    simp only [w₃, g₁, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    have hf₁' : inner ℝ (dΦ₁ f₁) (dΦ₁ f₁) = 1 := hf₁_norm
    have hf₀₁' : inner ℝ (dΦ₁ f₀) (dΦ₁ f₁) = 0 := hf₀_f₁
    rw [hf₁', hf₀₁']; ring
  have hw₃_vert : TauCeti.SemidirectR2R.vertCLM (tangentSpaceCastModel J3 (1 : H0) w₃) = 1 := by
    simp [w₃, f₁, f₁_raw, f₀, e₀, e₁, e₂, TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
  have hw₃_ne : w₃ ≠ 0 := fun h0 ↦ by simp [h0] at hw₃_vert
  let c : ℝ := g₁ w₃ w₃
  have hc : 0 < c := hg₁_pos w₃ hw₃_ne
  let w₀ : TangentSpace J3 (1 : H0) := Real.sqrt c • f₀
  let w₁ : TangentSpace J3 (1 : H0) := Real.sqrt c • f₁
  have hw₀_norm : g₁ w₀ w₀ = c := by
    simp only [w₀, hg₁_smul_left, hg₁_smul_right, hf₀_norm, mul_one, ← sq, Real.sq_sqrt hc.le]
  have hw₁_norm : g₁ w₁ w₁ = c := by
    simp only [w₁, hg₁_smul_left, hg₁_smul_right, hf₁_norm, mul_one, ← sq, Real.sq_sqrt hc.le]
  have hw₀_w₁ : g₁ w₀ w₁ = 0 := by simp [w₀, w₁, hg₁_smul_left, hg₁_smul_right, hf₀_f₁]
  have hw₀_w₃ : g₁ w₀ w₃ = 0 := by rw [hg₁_symm]; simp [w₀, hg₁_smul_right, hw₃_f₀]
  have hw₁_w₃ : g₁ w₁ w₃ = 0 := by rw [hg₁_symm]; simp [w₁, hg₁_smul_right, hw₃_f₁]
  -- Extract horizontal coordinates of `w₀, w₁, w₃`.
  let b₀ : E2 := TauCeti.SemidirectR2R.horizCLM (tangentSpaceCastModel J3 (1 : H0) w₀)
  let b₁' : E2 := TauCeti.SemidirectR2R.horizCLM (tangentSpaceCastModel J3 (1 : H0) w₁)
  let u₃ : E2 := TauCeti.SemidirectR2R.horizCLM (tangentSpaceCastModel J3 (1 : H0) w₃)
  have hw₀_horiz : w₀ = TauCeti.SemidirectR2R.horizLie (solMatrix 0) b₀ := by
    apply (tangentSpaceCastModel J3 (1 : H0)).injective
    ext i
    fin_cases i <;>
      simp [b₀, w₀, f₀, e₀, TauCeti.SemidirectR2R.tangentSpaceCastModel_horizLie,
        TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
  have hw₁_horiz : w₁ = TauCeti.SemidirectR2R.horizLie (solMatrix 0) b₁' := by
    apply (tangentSpaceCastModel J3 (1 : H0)).injective
    ext i
    fin_cases i <;>
      simp [b₁', w₁, f₁, f₁_raw, f₀, e₀, e₁, TauCeti.SemidirectR2R.tangentSpaceCastModel_horizLie,
        TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
  have hb_det_ne : b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0 ≠ 0 := by
    have hb₀_0 : b₀ 0 = Real.sqrt c * (Real.sqrt n₀)⁻¹ := by
      simp [b₀, w₀, f₀, e₀, TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
    have hb₀_1 : b₀ 1 = 0 := by
      simp [b₀, w₀, f₀, e₀, TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
    have hb₁_1 : b₁' 1 = Real.sqrt c * (Real.sqrt n₁)⁻¹ := by
      simp [b₁', w₁, f₁, f₁_raw, f₀, e₀, e₁, TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
    rw [hb₀_0, hb₀_1, hb₁_1]
    simp only [zero_mul, sub_zero]
    positivity
  let D : ℝ := b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0
  have hD_ne : D ≠ 0 := hb_det_ne
  let m₀₀ : ℝ := (b₀ 0 * b₁' 1 + b₀ 1 * b₁' 0) / D
  let m₁₀ : ℝ := (-2 * b₀ 0 * b₀ 1) / D
  let m₀₁ : ℝ := (2 * b₁' 0 * b₁' 1) / D
  let m₁₁ : ℝ := (-b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0) / D
  have hAb₀ : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₀ = m₀₀ • b₀ + m₁₀ • b₁' := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        TauCeti.SemidirectR2R.Aop_apply_zero, TauCeti.SemidirectR2R.Aop_apply_one,
        solMatrix_zero_zero, solMatrix_zero_one, solMatrix_one_zero, solMatrix_one_one,
        smul_eq_mul, one_mul, zero_mul, zero_add, neg_one_mul]
    · dsimp [m₀₀, m₁₀]; field_simp [hD_ne]; dsimp [D]; ring
    · dsimp [m₀₀, m₁₀]; field_simp [hD_ne]; dsimp [D]; ring
  have hAb₁ : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₁' = m₀₁ • b₀ + m₁₁ • b₁' := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        TauCeti.SemidirectR2R.Aop_apply_zero, TauCeti.SemidirectR2R.Aop_apply_one,
        solMatrix_zero_zero, solMatrix_zero_one, solMatrix_one_zero, solMatrix_one_one,
        smul_eq_mul, one_mul, zero_mul, zero_add, neg_one_mul]
    · dsimp [m₀₁, m₁₁]; field_simp [hD_ne]; dsimp [D]; ring
    · dsimp [m₀₁, m₁₁]; field_simp [hD_ne]; dsimp [D]; ring
  have hm_tr : m₀₀ + m₁₁ = 0 := by dsimp [m₀₀, m₁₁]; field_simp [hD_ne]; ring
  have hm_det : m₀₀ * m₁₁ - m₀₁ * m₁₀ = -1 := by
    dsimp [m₀₀, m₁₁, m₀₁, m₁₀]; field_simp [hD_ne]; dsimp [D]; ring
  obtain ⟨q₀, q₁, a_signed, hq_norm, hq_eig0, hq_eig1, hcoeff0, hcoeff1⟩ :=
    exists_orth_upperTriangular m₀₀ m₀₁ m₁₀ m₁₁ hm_tr hm_det
  let b₂_rot : E2 := (-q₁) • b₀ + q₀ • b₁'
  have hAb₂_rot :
      TauCeti.SemidirectR2R.Aop (solMatrix 0) b₂_rot =
        a_signed • (q₀ • b₀ + q₁ • b₁') - b₂_rot := by
    calc
      TauCeti.SemidirectR2R.Aop (solMatrix 0) b₂_rot
        = (m₀₀ * (-q₁) + m₀₁ * q₀) • b₀ + (m₁₀ * (-q₁) + m₁₁ * q₀) • b₁' := by
          simp only [b₂_rot, map_add, map_smul, hAb₀, hAb₁]; module
      _ = (a_signed * q₀ - (-q₁)) • b₀ + (a_signed * q₁ - q₀) • b₁' := by rw [hcoeff0, hcoeff1]
      _ = a_signed • (q₀ • b₀ + q₁ • b₁') - b₂_rot := by dsimp [b₂_rot]; module
  let sgn : ℝ := if 0 ≤ a_signed then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let a : ℝ := sgn * a_signed
  have ha : 0 ≤ a := by
    dsimp [a, sgn]
    split_ifs with h
    · linarith
    · push Not at h; linarith
  let b₁_fin : E2 := (sgn * q₀) • b₀ + (sgn * q₁) • b₁'
  have hAb₁_fin : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₁_fin = b₁_fin := by
    have heig : TauCeti.SemidirectR2R.Aop (solMatrix 0) (q₀ • b₀ + q₁ • b₁') =
        q₀ • b₀ + q₁ • b₁' := by
      calc
        TauCeti.SemidirectR2R.Aop (solMatrix 0) (q₀ • b₀ + q₁ • b₁')
          = (m₀₀ * q₀ + m₀₁ * q₁) • b₀ + (m₁₀ * q₀ + m₁₁ * q₁) • b₁' := by
            simp only [map_add, map_smul, hAb₀, hAb₁]; module
        _ = q₀ • b₀ + q₁ • b₁' := by rw [hq_eig0, hq_eig1]
    have hsmul : b₁_fin = sgn • (q₀ • b₀ + q₁ • b₁') := by dsimp [b₁_fin]; module
    rw [hsmul, map_smul, heig]
  have hAb₂_fin : TauCeti.SemidirectR2R.Aop (solMatrix 0) b₂_rot = a • b₁_fin - b₂_rot := by
    rw [hAb₂_rot]
    have hsmul : b₁_fin = sgn • (q₀ • b₀ + q₁ • b₁') := by dsimp [b₁_fin]; module
    rw [hsmul, smul_smul]
    congr 2
    dsimp [a]
    calc
      a_signed = 1 * a_signed := (one_mul _).symm
      _ = sgn ^ 2 * a_signed := by rw [hsgn_sq]
      _ = sgn * a_signed * sgn := by ring
  -- Construct the smooth Lie group isomorphism `Ψ₀ : SemidirectR2R (solMatrix a) ≃ₘ^∞ H0`.
  let M_inv : Matrix (Fin 2) (Fin 2) ℝ := D⁻¹ • !![b₁' 1, -b₁' 0; -b₀ 1, b₀ 0]
  let Q_inv : Matrix (Fin 2) (Fin 2) ℝ := !![sgn * q₀, sgn * q₁; -q₁, q₀]
  let B_inv : Matrix (Fin 2) (Fin 2) ℝ := Q_inv * M_inv
  have hB_left_inv : ∀ v : E2,
      B_inv.mulVec (v 0 • b₁_fin + v 1 • b₂_rot).ofLp = v.ofLp := by
    intro v
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, B_inv, Q_inv, M_inv, b₁_fin, b₂_rot, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    · calc
        ((sgn * q₀ * (D⁻¹ * b₁' 1) + sgn * q₁ * (D⁻¹ * -b₀ 1)) *
              (v 0 * (sgn * q₀ * b₀ 0 + sgn * q₁ * b₁' 0) + v 1 * (-q₁ * b₀ 0 + q₀ * b₁' 0)) +
            (sgn * q₀ * (D⁻¹ * -b₁' 0) + sgn * q₁ * (D⁻¹ * b₀ 0)) *
              (v 0 * (sgn * q₀ * b₀ 1 + sgn * q₁ * b₁' 1) + v 1 * (-q₁ * b₀ 1 + q₀ * b₁' 1)))
          = v 0 * sgn ^ 2 * (q₀ ^ 2 + q₁ ^ 2) * ((b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0) / D) := by
            field_simp [hD_ne]; ring
        _ = v 0 := by
            rw [hsgn_sq, hq_norm, show b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0 = D from rfl, div_self hD_ne]
            ring
    · calc
        ((-q₁ * (D⁻¹ * b₁' 1) + q₀ * (D⁻¹ * -b₀ 1)) *
              (v 0 * (sgn * q₀ * b₀ 0 + sgn * q₁ * b₁' 0) + v 1 * (-q₁ * b₀ 0 + q₀ * b₁' 0)) +
            (-q₁ * (D⁻¹ * -b₁' 0) + q₀ * (D⁻¹ * b₀ 0)) *
              (v 0 * (sgn * q₀ * b₀ 1 + sgn * q₁ * b₁' 1) + v 1 * (-q₁ * b₀ 1 + q₀ * b₁' 1)))
          = v 1 * (q₀ ^ 2 + q₁ ^ 2) * ((b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0) / D) := by
            field_simp [hD_ne]; ring
        _ = v 1 := by
            rw [hq_norm, show b₀ 0 * b₁' 1 - b₀ 1 * b₁' 0 = D from rfl, div_self hD_ne]; ring
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ := !![b₁_fin 0, b₂_rot 0; b₁_fin 1, b₂_rot 1]
  have hB_left_mat : B_inv * B_mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [B_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hB_left_inv (WithLp.toLp 2 ![1, 0])) 0
    · simpa [B_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hB_left_inv (WithLp.toLp 2 ![0, 1])) 0
    · simpa [B_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hB_left_inv (WithLp.toLp 2 ![1, 0])) 1
    · simpa [B_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hB_left_inv (WithLp.toLp 2 ![0, 1])) 1
  have hB_right_mat : B_mat * B_inv = 1 := mul_eq_one_comm.mp hB_left_mat
  have hB_right_inv : ∀ u : E2,
      (B_inv.mulVec u.ofLp 0) • b₁_fin + (B_inv.mulVec u.ofLp 1) • b₂_rot = u := by
    intro u
    have h00 : b₁_fin 0 * B_inv 0 0 + b₂_rot 0 * B_inv 1 0 = 1 := by
      simpa [B_mat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hB_right_mat 0) 0
    have h01 : b₁_fin 0 * B_inv 0 1 + b₂_rot 0 * B_inv 1 1 = 0 := by
      simpa [B_mat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hB_right_mat 0) 1
    have h10 : b₁_fin 1 * B_inv 0 0 + b₂_rot 1 * B_inv 1 0 = 0 := by
      simpa [B_mat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hB_right_mat 1) 0
    have h11 : b₁_fin 1 * B_inv 0 1 + b₂_rot 1 * B_inv 1 1 = 1 := by
      simpa [B_mat, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hB_right_mat 1) 1
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, smul_eq_mul]
    · linear_combination u 0 * h00 + u 1 * h01
    · linear_combination u 0 * h10 + u 1 * h11
  let w₃_shift := TauCeti.SemidirectR2R.Aop (solMatrix 0) u₃
  let Ψ₀ : TauCeti.SemidirectR2R (solMatrix a) ≃ₘ^∞⟮J3, J3⟯ H0 :=
    { toFun := semidirectSolIsoFun a b₁_fin b₂_rot u₃
      invFun := semidirectSolIsoInvFun a B_inv w₃_shift
      left_inv := fun p ↦ by
        apply TauCeti.SemidirectR2R.ext_horiz_vert
        · simp only [semidirectSolIsoInvFun, semidirectSolIsoFun, w₃_shift,
            TauCeti.SemidirectR2R.horiz_mkHorizVert, TauCeti.SemidirectR2R.vert_mkHorizVert,
            add_sub_cancel_right]
          ext i
          simpa using congrFun (hB_left_inv p.horiz) i
        · simp [semidirectSolIsoInvFun, semidirectSolIsoFun, TauCeti.SemidirectR2R.vert_eq_z]
      right_inv := fun q ↦ by
        apply TauCeti.SemidirectR2R.ext_horiz_vert
        · simp only [semidirectSolIsoInvFun, semidirectSolIsoFun, w₃_shift,
            TauCeti.SemidirectR2R.horiz_mkHorizVert, TauCeti.SemidirectR2R.z_mkHorizVert]
          have hx0 : (TauCeti.SemidirectR2R.mkHorizVert (A := solMatrix a)
              (WithLp.toLp 2 (B_inv.mulVec (q.horiz -
                (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.vert w₃_shift - w₃_shift)).ofLp))
              q.vert).x =
              B_inv.mulVec (q.horiz -
                (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.vert w₃_shift - w₃_shift)).ofLp 0 := by
            rw [← TauCeti.SemidirectR2R.horiz_apply_zero, TauCeti.SemidirectR2R.horiz_mkHorizVert]
          have hy0 : (TauCeti.SemidirectR2R.mkHorizVert (A := solMatrix a)
              (WithLp.toLp 2 (B_inv.mulVec (q.horiz -
                (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.vert w₃_shift - w₃_shift)).ofLp))
              q.vert).y =
              B_inv.mulVec (q.horiz -
                (TauCeti.SemidirectR2R.expOp (solMatrix 0) q.vert w₃_shift - w₃_shift)).ofLp 1 := by
            rw [← TauCeti.SemidirectR2R.horiz_apply_one, TauCeti.SemidirectR2R.horiz_mkHorizVert]
          rw [hx0, hy0]
          dsimp only [w₃_shift]
          rw [hB_right_inv]
          abel
        · simp [semidirectSolIsoInvFun, semidirectSolIsoFun, TauCeti.SemidirectR2R.vert_eq_z]
      contMDiff_toFun := contMDiff_semidirectSolIsoFun a b₁_fin b₂_rot u₃
      contMDiff_invFun := contMDiff_semidirectSolIsoInvFun a B_inv w₃_shift }
  -- Compute `dΨ₀` at `1` on the standard orthonormal basis.
  let dΨ₀_clm : E3 →L[ℝ] E3 :=
    TauCeti.SemidirectR2R.horizEmbedCLM.comp
        ((basisCLM2 b₁_fin b₂_rot).comp TauCeti.SemidirectR2R.horizCLM +
          TauCeti.SemidirectR2R.vertCLM.smulRight u₃) +
      TauCeti.SemidirectR2R.vertEmbedCLM.comp TauCeti.SemidirectR2R.vertCLM
  have hΨ₀_coe : (Ψ₀ : TauCeti.SemidirectR2R (solMatrix a) → H0) =
      semidirectSolIsoFun a b₁_fin b₂_rot u₃ := rfl
  let E₁ : TangentSpace J3 (1 : H0) := (sgn * q₀) • w₀ + (sgn * q₁) • w₁
  let E₂ : TangentSpace J3 (1 : H0) := (-q₁) • w₀ + q₀ • w₁
  let E₃ : TangentSpace J3 (1 : H0) := w₃
  have hdΨ₀_basis : ∀ i : Fin 3,
      tangentSpaceCastModel J3 (Ψ₀ 1)
        (mfderiv J3 J3 Ψ₀ (1 : TauCeti.SemidirectR2R (solMatrix a))
          (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i)) =
        tangentSpaceCastModel J3 (1 : H0) (![E₁, E₂, E₃] i) := by
    intro i
    have hfd : HasFDerivAt (semidirectSolIsoCoord b₁_fin b₂_rot u₃) dΨ₀_clm
        (TauCeti.SemidirectR2R.toVec (solMatrix a) 1) := by
      rw [TauCeti.SemidirectR2R.toVec_one]
      exact hasFDerivAt_semidirectSolIsoCoord_zero b₁_fin b₂_rot u₃
    have hval := tangentSpaceCastModel_mfderiv_semidirect_of_hasFDerivAt
      (hΨ₀_coe.trans (semidirectSolIsoFun_eq_coord a b₁_fin b₂_rot u₃)) hfd
      (TauCeti.SemidirectR2R.stdBasis (solMatrix a) i)
    rw [hval]
    fin_cases i
    · ext k
      fin_cases k <;>
        simp [dΨ₀_clm, basisCLM2_apply, E₁, b₁_fin, hw₀_horiz, hw₁_horiz,
          TauCeti.SemidirectR2R.tangentSpaceCastModel_horizLie,
          TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
    · ext k
      fin_cases k <;>
        simp [dΨ₀_clm, basisCLM2_apply, E₂, b₂_rot, hw₀_horiz, hw₁_horiz,
          TauCeti.SemidirectR2R.tangentSpaceCastModel_horizLie,
          TauCeti.SemidirectR2R.tangentSpaceCastModel_stdBasis]
    · have hw₃_2 : (tangentSpaceCastModel J3 (1 : H0) w₃) 2 = 1 := by
        rwa [← TauCeti.SemidirectR2R.vertCLM_apply]
      ext k
      fin_cases k <;> simp [dΨ₀_clm, basisCLM2_apply, E₃, u₃, hw₃_2]
  have hg₁_E : ∀ i j : Fin 3,
      g₁ (![E₁, E₂, E₃] i) (![E₁, E₂, E₃] j) = if i = j then c else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, E₁, E₂,
        E₃, hg₁_add_left, hg₁_add_right, hg₁_smul_left, hg₁_smul_right, hw₀_norm, hw₁_norm,
        hw₀_w₁, hw₀_w₃, hw₁_w₃, mul_zero, add_zero, zero_add,
        (hg₁_symm w₁ w₀).trans hw₀_w₁, (hg₁_symm w₃ w₀).trans hw₀_w₃,
        (hg₁_symm w₃ w₁).trans hw₁_w₃]
    · calc
        sgn * q₀ * (sgn * q₀ * c) + sgn * q₁ * (sgn * q₁ * c)
          = c * sgn ^ 2 * (q₀ ^ 2 + q₁ ^ 2) := by ring
        _ = c := by rw [hsgn_sq, hq_norm]; ring
    · ring
    · ring
    · calc
        -q₁ * (-q₁ * c) + q₀ * (q₀ * c) = c * (q₀ ^ 2 + q₁ ^ 2) := by ring
        _ = c := by rw [hq_norm]; ring
    · rfl
  let Ψ : TauCeti.SemidirectR2R (solMatrix a) ≃ₘ^∞⟮J3, J⟯ G := Ψ₀.trans Φ
  have hΨ_coe : (Ψ : TauCeti.SemidirectR2R (solMatrix a) → G) = Φ ∘ Ψ₀ := rfl
  have hΨ_mul : ∀ p q : TauCeti.SemidirectR2R (solMatrix a), Ψ (p * q) = Ψ p * Ψ q := fun p q ↦ by
    change Φ (Ψ₀ (p * q)) = Φ (Ψ₀ p) * Φ (Ψ₀ q)
    rw [hΨ₀_coe, semidirectSolIsoFun_mul hAb₁_fin hAb₂_fin, hΦ_mul]
  have hΨ₀_one : Ψ₀ 1 = 1 := by
    rw [hΨ₀_coe]
    apply TauCeti.SemidirectR2R.ext_horiz_vert <;> simp [semidirectSolIsoFun]
  -- Check homothety at `1` on `stdBasis (solMatrix a)`, then propagate to all `p`.
  have hΨ_hom_one : ∀ v w : TangentSpace J3 (1 : TauCeti.SemidirectR2R (solMatrix a)),
      inner ℝ (mfderiv J3 J Ψ 1 v) (mfderiv J3 J Ψ 1 w) = c * inner ℝ v w := by
    let b := TauCeti.SemidirectR2R.stdBasis (solMatrix a)
    have hbasis : ∀ i j : Fin 3,
        inner ℝ (mfderiv J3 J Ψ 1 (b i)) (mfderiv J3 J Ψ 1 (b j)) = c * inner ℝ (b i) (b j) := by
      intro i j
      have hcast_inj : ∀ (y : H0) (hy : y = 1) (u : TangentSpace J3 y)
          (v : TangentSpace J3 (1 : H0)),
          tangentSpaceCastModel J3 y u = tangentSpaceCastModel J3 (1 : H0) v →
            u = hy.symm ▸ v := by
        rintro _ rfl u v h; exact (tangentSpaceCastModel J3 (1 : H0)).injective h
      have hbi : mfderiv J3 J3 Ψ₀ 1 (b i) = hΨ₀_one.symm ▸ ![E₁, E₂, E₃] i :=
        hcast_inj (Ψ₀ 1) hΨ₀_one _ _ (hdΨ₀_basis i)
      have hbj : mfderiv J3 J3 Ψ₀ 1 (b j) = hΨ₀_one.symm ▸ ![E₁, E₂, E₃] j :=
        hcast_inj (Ψ₀ 1) hΨ₀_one _ _ (hdΨ₀_basis j)
      have hcomp_inner :
          inner ℝ (mfderiv J3 J Ψ 1 (b i)) (mfderiv J3 J Ψ 1 (b j)) =
            inner ℝ (mfderiv J3 J Φ (Ψ₀ 1) (mfderiv J3 J3 Ψ₀ 1 (b i)))
              (mfderiv J3 J Φ (Ψ₀ 1) (mfderiv J3 J3 Ψ₀ 1 (b j))) := by
        have hgen : ∀ (f : TauCeti.SemidirectR2R (solMatrix a) → G), f = Φ ∘ Ψ₀ →
            inner ℝ (mfderiv J3 J f 1 (b i)) (mfderiv J3 J f 1 (b j)) =
              inner ℝ (mfderiv J3 J Φ (Ψ₀ 1) (mfderiv J3 J3 Ψ₀ 1 (b i)))
                (mfderiv J3 J Φ (Ψ₀ 1) (mfderiv J3 J3 Ψ₀ 1 (b j))) := by
          rintro _ rfl
          rw [mfderiv_comp_apply 1 (Φ.mdifferentiable (by simp) _) (Ψ₀.mdifferentiable (by simp) _),
            mfderiv_comp_apply 1 (Φ.mdifferentiable (by simp) _) (Ψ₀.mdifferentiable (by simp) _)]
        exact hgen Ψ hΨ_coe
      rw [hcomp_inner, hbi, hbj]
      have hinner_eq :
          inner ℝ (mfderiv J3 J Φ (Ψ₀ 1) (hΨ₀_one.symm ▸ ![E₁, E₂, E₃] i))
            (mfderiv J3 J Φ (Ψ₀ 1) (hΨ₀_one.symm ▸ ![E₁, E₂, E₃] j)) =
            g₁ (![E₁, E₂, E₃] i) (![E₁, E₂, E₃] j) := by
        have hstep : ∀ (y : H0) (hy : y = 1) (u₁ u₂ : TangentSpace J3 (1 : H0)),
            inner ℝ (mfderiv J3 J Φ y (hy.symm ▸ u₁)) (mfderiv J3 J Φ y (hy.symm ▸ u₂)) =
              inner ℝ (mfderiv J3 J Φ 1 u₁) (mfderiv J3 J Φ 1 u₂) := by
          rintro _ rfl u₁ u₂; rfl
        rw [hstep (Ψ₀ 1) hΨ₀_one]
        have hstep2 : ∀ (z : G) (hz : z = 1) (L : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J z)
            (u₁ u₂ : TangentSpace J3 (1 : H0)),
            inner ℝ (L u₁) (L u₂) =
              inner ℝ ((hz ▸ L : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J (1 : G)) u₁)
                ((hz ▸ L : TangentSpace J3 (1 : H0) →L[ℝ] TangentSpace J (1 : G)) u₂) := by
          rintro _ rfl L u₁ u₂; rfl
        exact hstep2 (Φ 1) hΦ_one (mfderiv J3 J Φ 1) _ _
      rw [hinner_eq, hg₁_E i j, orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs <;> ring
    intro v w
    rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hbasis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨a, c, Ψ, ha, hc, hΨ_mul, fun p v w ↦ ?_⟩
  let A := solMatrix a
  have hΨ_left : (Ψ : TauCeti.SemidirectR2R A → G) ∘ (p * ·) = (Ψ p * ·) ∘ Ψ :=
    funext fun q ↦ hΨ_mul p q
  have hLp_mdiff : MDifferentiableAt J3 J3 (p * ·) 1 :=
    (contMDiff_mul_left (I := J3) (n := ∞) (a := p)).mdifferentiable (by simp) 1
  have hLΨp_mdiff : MDifferentiableAt J J (Ψ p * ·) (Ψ 1) :=
    (contMDiff_mul_left (I := J) (n := ∞) (a := Ψ p)).mdifferentiable (by simp) (Ψ 1)
  let vp : TangentSpace J3 (1 : TauCeti.SemidirectR2R A) := mfderiv J3 J3 (p⁻¹ * ·) p v
  let wp : TangentSpace J3 (1 : TauCeti.SemidirectR2R A) := mfderiv J3 J3 (p⁻¹ * ·) p w
  have hrec : ∀ u : TangentSpace J3 p,
      mfderiv J3 J3 (p * ·) 1 (mfderiv J3 J3 (p⁻¹ * ·) p u) = u := fun u ↦ by
    have hcomp_id :
        ((p * ·) ∘ (p⁻¹ * ·) : TauCeti.SemidirectR2R A → TauCeti.SemidirectR2R A) = id := by
      funext q; simp [← mul_assoc]
    have h1 := congrArg
      (fun f : TauCeti.SemidirectR2R A → TauCeti.SemidirectR2R A ↦ mfderiv J3 J3 f p u) hcomp_id
    rw [mfderiv_comp p
        ((contMDiff_mul_left (I := J3) (n := ∞) (a := p)).mdifferentiable (by simp) _)
        ((contMDiff_mul_left (I := J3) (n := ∞) (a := p⁻¹)).mdifferentiable (by simp) _),
      inv_mul_cancel, mfderiv_id] at h1
    exact h1
  have hv_rec : mfderiv J3 J3 (p * ·) 1 vp = v := hrec v
  have hw_rec : mfderiv J3 J3 (p * ·) 1 wp = w := hrec w
  have hinner_left :
      inner ℝ (mfderiv J3 J ((Ψ : TauCeti.SemidirectR2R A → G) ∘ (p * ·)) 1 vp)
        (mfderiv J3 J ((Ψ : TauCeti.SemidirectR2R A → G) ∘ (p * ·)) 1 wp) =
      inner ℝ (mfderiv J3 J ((Ψ p * ·) ∘ (Ψ : TauCeti.SemidirectR2R A → G)) 1 vp)
        (mfderiv J3 J ((Ψ p * ·) ∘ (Ψ : TauCeti.SemidirectR2R A → G)) 1 wp) := by
    have hgen : ∀ (f g : TauCeti.SemidirectR2R A → G), f = g →
        inner ℝ (mfderiv J3 J f 1 vp) (mfderiv J3 J f 1 wp) =
          inner ℝ (mfderiv J3 J g 1 vp) (mfderiv J3 J g 1 wp) := by
      rintro f _ rfl; rfl
    exact hgen _ _ hΨ_left
  rw [mfderiv_comp_apply 1 ((Ψ.mdifferentiable (by simp)) (p * 1)) hLp_mdiff vp,
    mfderiv_comp_apply 1 ((Ψ.mdifferentiable (by simp)) (p * 1)) hLp_mdiff wp,
    mfderiv_comp_apply 1 hLΨp_mdiff ((Ψ.mdifferentiable (by simp)) 1) vp,
    mfderiv_comp_apply 1 hLΨp_mdiff ((Ψ.mdifferentiable (by simp)) 1) wp] at hinner_left
  have hlhs :
      inner ℝ (mfderiv J3 J Ψ (p * 1) (mfderiv J3 J3 (p * ·) 1 vp))
        (mfderiv J3 J Ψ (p * 1) (mfderiv J3 J3 (p * ·) 1 wp)) =
        inner ℝ (mfderiv J3 J Ψ p v) (mfderiv J3 J Ψ p w) := by
    have hstep : ∀ (q : TauCeti.SemidirectR2R A) (_ : q = p)
        (u₁ u₂ : TangentSpace J3 q), u₁ = v → u₂ = w →
          inner ℝ (mfderiv J3 J Ψ q u₁) (mfderiv J3 J Ψ q u₂) =
            inner ℝ (mfderiv J3 J Ψ p v) (mfderiv J3 J Ψ p w) := by
      rintro _ rfl _ _ rfl rfl; rfl
    exact hstep (p * 1) (mul_one p) _ _ hv_rec hw_rec
  rw [hlhs, hLeft (Ψ p) (Ψ 1), hΨ_hom_one vp wp] at hinner_left
  rw [hinner_left]
  congr 1
  have hml : ⇑(TauCeti.SemidirectR2R.mulLeftIsom A p) = (p * ·) :=
    funext (TauCeti.SemidirectR2R.mulLeftIsom_apply A p)
  have hml1 : TauCeti.SemidirectR2R.mulLeftIsom A p 1 = p := by
    rw [TauCeti.SemidirectR2R.mulLeftIsom_apply, mul_one]
  have hcast : ∀ (q : TauCeti.SemidirectR2R A) (_ : q = p) (u₁ u₂ : TangentSpace J3 q),
      u₁ = v → u₂ = w → inner ℝ u₁ u₂ = inner ℝ v w := by
    rintro _ rfl _ _ rfl rfl; rfl
  exact ((TauCeti.SemidirectR2R.mulLeftIsom A p).inner_mfderiv 1 vp wp).symm.trans
    (hcast _ hml1 _ _ (by rw [hml]; exact hv_rec) (by rw [hml]; exact hw_rec))

/-- Every metric Lie group `(G, g)` isomorphic as a Lie group to canonical `TauCeti.Sol` is
homothetic (of factor `c > 0`) and isometrically isomorphic as a Lie group to
`SemidirectR2R (solMatrix a)` endowed with its canonical left-invariant metric for some `a ≥ 0`. -/
theorem tauCetiSol_leftInvariantMetric_classification
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : TauCeti.Sol ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), J⟯ G)
    (hΦ_mul : ∀ p q : TauCeti.Sol, Φ (p * q) = Φ p * Φ q) :
    ∃ (a : ℝ) (c : ℝ) (Ψ : TauCeti.SemidirectR2R (solMatrix a) ≃ₘ^∞⟮J3, J⟯ G),
      0 ≤ a ∧ 0 < c ∧
        (∀ p q : TauCeti.SemidirectR2R (solMatrix a), Ψ (p * q) = Ψ p * Ψ q) ∧
        (∀ (p : TauCeti.SemidirectR2R (solMatrix a)) (v w : TangentSpace J3 p),
          inner ℝ (mfderiv J3 J Ψ p v) (mfderiv J3 J Ψ p w) = c * inner ℝ v w) :=
  sol3_leftInvariantMetric_classification hLeft
    (semidirectZero_iso_tauCetiSol.toDiffeomorph.trans Φ) fun p q ↦ by
      change Φ (semidirectZero_iso_tauCetiSol (p * q)) =
        Φ (semidirectZero_iso_tauCetiSol p) * Φ (semidirectZero_iso_tauCetiSol q)
      rw [semidirectZero_iso_tauCetiSol_mul, hΦ_mul]

end Papers.arxiv_2312_16302

end
