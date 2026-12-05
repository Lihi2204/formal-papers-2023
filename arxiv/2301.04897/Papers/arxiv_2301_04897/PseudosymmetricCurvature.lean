module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v1), https://arxiv.org/abs/2301.04897v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04897.Spacetime
public import Papers.arxiv_2301_04897.EinsteinAndTensors
public import Papers.arxiv_2301_04897.PseudosymmetricAlgebra
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Pseudosymmetry
public import PaperLib.Geometry.PseudoRiemannian.RecurrentCurvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

/-!
# Pseudosymmetric Curvature Properties of PGM Spacetime

Formalizes Section 3 (`main.tex` ll. 323–685) of Shaikh–Ahmed–Datta (`arXiv:2301.04897v1`) building
on the algebraic master derivation engine and Propositions 3.3–3.5 in `PseudosymmetricAlgebra`:
Proposition 3.1 (generalized Einstein conditions, Roter decompositions, Mantica–Molinari
compatibility, and literal Chaki GQE / Def. 2.7 projective-compatibility refutations + repairs),
Proposition 3.2 (recurrence refutation + 2-form repair, Venzi `R`-space, Chaki pseudosymmetry,
semisymmetry), Theorem 3.1 (`pgmCurvatureProperties` + Thm 3.1(xi) refutation), Corollary, Remark
(i)–(vi) (including Remark (iv) refutation), and the `α = 1 / 2` equatorial benchmark.
-/

public section

namespace Papers.arxiv_2301_04897

open Bundle CovariantDerivative LinearMap LinearMap.BilinForm Manifold Set TauCeti.Manifold
open LinearMap (BilinForm)
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. Proposition 3.1: Generalized Einstein, Roter Type, and Compatibility -/

private lemma pgmMetric_eq_coord_eqPt (α : ℝ) (hα : α ≠ 0) (i j : Fin 4) :
    pgmMetric α hα pgmEquatorialPt (pgmCoordVec i pgmEquatorialPt)
        (pgmCoordVec j pgmEquatorialPt) =
      if i = j then ![-1, 1 / α ^ 2, 1, 1] i else 0 := by
  rw [pgmMetric_pgmCoordVec, pgmR_equatorialPt, sin_pgmTheta_equatorialPt]
  fin_cases i <;> simp

private lemma ricciTensor_pgmCoordVec_eqPt (α : ℝ) (hα : α ≠ 0) (i j : Fin 4) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor pgmEquatorialPt
        (pgmCoordVec i pgmEquatorialPt) (pgmCoordVec j pgmEquatorialPt) =
      if i = j then ![0, 0, 1 - α ^ 2, 1 - α ^ 2] i else 0 := by
  rw [ricciTensor_pgmMetric_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    pgmBilin1_eq_coord, pgmR_equatorialPt, sin_pgmTheta_equatorialPt]
  fin_cases i <;> fin_cases j <;> simp [pgmCoordForm_pgmCoordVec]

/-- Proposition 3.1 / Remark (v): for `α² ≠ 1`, PGM spacetime is not Einstein. -/
theorem not_isEinstein_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).IsEinstein := by
  rw [ContMDiffNondegenerateMetric.isEinstein_iff]
  rintro ⟨c, hc⟩
  rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff] at hc
  have h0 := congr($(hc pgmEquatorialPt)
    (pgmCoordVec 0 pgmEquatorialPt) (pgmCoordVec 0 pgmEquatorialPt))
  have h2 := congr($(hc pgmEquatorialPt)
    (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 2 pgmEquatorialPt))
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
    ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val] at h0 h2
  apply hα1; linarith

/-- Proposition 3.1 / Remark (v): for `α² ≠ 1`, PGM spacetime is not quasi-Einstein. -/
theorem not_isQuasiEinstein_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).IsQuasiEinstein (pgmMetric α hα).leviCivitaConnection := by
  rw [ContMDiffNondegenerateMetric.isQuasiEinstein_iff]
  rintro ⟨a, b, Γ, hΓ⟩
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  let S := (pgmMetric α hα).leviCivitaConnection.ricciTensor x
  have hev (i j : Fin 4) : S (e i) (e j) =
      a x * pgmMetric α hα x (e i) (e j) + b x * (Γ x (e i) * Γ x (e j)) := by
    have h := congr($(hΓ x) (e i) (e j))
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using h
  have h00 := hev 0 0; have h11 := hev 1 1; have h01 := hev 0 1
  have h22 := hev 2 2; have h33 := hev 3 3; have h23 := hev 2 3
  simp only [S, e, x, ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, Fin.reduceEq,
    ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
    zero_add] at h00 h11 h01 h22 h33 h23
  have ha0 : a x = 0 := by
    rcases mul_eq_zero.mp h01.symm with hb0 | h01'
    · rw [hb0, zero_mul, add_zero] at h00; linarith
    rcases mul_eq_zero.mp h01' with h0 | h1
    · rw [h0, mul_zero, mul_zero, add_zero] at h00; linarith
    · rw [h1, mul_zero, mul_zero, add_zero] at h11
      exact ((mul_eq_zero.mp h11.symm).resolve_right (one_div_ne_zero (pow_ne_zero 2 hα)))
  rw [ha0, zero_mul, zero_add] at h22 h33
  rcases mul_eq_zero.mp h23.symm with hb0 | h23'
  · rw [hb0, zero_mul] at h22; exact hα1 (by linarith)
  rcases mul_eq_zero.mp h23' with h2 | h3
  · rw [h2, mul_zero, mul_zero] at h22; exact hα1 (by linarith)
  · rw [h3, mul_zero, mul_zero] at h33; exact hα1 (by linarith)

/-- Exact formula for `S² = ricciPower 2` on PGM spacetime: `S² = ((1 - α²) / r²) S`. -/
theorem ricciPower_two_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).ricciPower (pgmMetric α hα).leviCivitaConnection 2 x =
      ((1 - α ^ 2) / pgmR x ^ 2) • (pgmMetric α hα).leviCivitaConnection.ricciTensor x := by
  ext u v
  simp only [ContMDiffNondegenerateMetric.ricciPower_two_apply, ricciOp_pgmMetric_eq,
    LinearMap.smul_apply, smul_eq_mul, map_smul, _root_.smul_apply, pgmMetric_pgmProj1_pgmProj1,
    ricciTensor_pgmMetric_apply]

/-- Proposition 3.1(i) / Theorem 3.1(x): PGM spacetime is an `Ein(2)` manifold. -/
theorem isEin2_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsEin2 (pgmMetric α hα).leviCivitaConnection := by
  rw [ContMDiffNondegenerateMetric.isEin2_iff]
  refine ⟨fun _ ↦ 0, fun x ↦ -((1 - α ^ 2) / pgmR x ^ 2), fun x ↦ ?_⟩
  rw [ricciPower_two_pgmMetric α hα x, zero_smul, zero_add]
  ext u v; simp

/-- Refutation of the `-I_R` sign in Proposition 3.1(i) (`main.tex:327`, `633`): when `α² ≠ 1`,
`S²(∂_θ, ∂_θ) = ((1 - α²)/r²) S(∂_θ, ∂_θ) ≠ ((-1 + α²)/r²) S(∂_θ, ∂_θ)`. -/
theorem ricciPower_two_ne_paper_display {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let x := pgmEquatorialPt
    let e₂ := pgmCoordVec 2 x
    g.ricciPower cov 2 x e₂ e₂ ≠
      ((-1 + α ^ 2) / pgmR x ^ 2) * cov.ricciTensor x e₂ e₂ := by
  intro g cov x e₂ heq
  rw [ricciPower_two_pgmMetric, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    pgmR_equatorialPt] at heq
  have h22 := ricciTensor_pgmCoordVec_two_two α hα x
  rw [h22] at heq
  have hsq : (1 - α ^ 2) ^ 2 = 0 := by nlinarith
  exact hα1 (by nlinarith [sq_eq_zero_iff.mp hsq])

/-- Proposition 3.1(ii): for `α² ≠ 1`, PGM spacetime is `2`-quasi-Einstein. -/
theorem isMQuasiEinstein_two_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    (pgmMetric α hα).IsMQuasiEinstein (pgmMetric α hα).leviCivitaConnection 2 := by
  rw [ContMDiffNondegenerateMetric.isMQuasiEinstein_iff]
  refine ⟨fun _ ↦ 0, fun x ↦ ?_⟩
  have hzero : (pgmMetric α hα).leviCivitaConnection.ricciTensor x -
      (fun _ : pgmOpen ↦ (0 : ℝ)) x • (pgmMetric α hα x).toBilinForm =
      (pgmMetric α hα).leviCivitaConnection.ricciTensor x := by
    ext u v; simp
  rw [hzero]
  let f : Fin 2 → (TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ) :=
    fun i ↦ if i = 0 then pgmCoordForm 2 x else pgmCoordForm 3 x
  have hrng : LinearMap.range ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) =
      Submodule.span ℝ (Set.range f) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : (pgmMetric α hα).leviCivitaConnection.ricciTensor x u =
          ((1 - α ^ 2) * pgmCoordForm 2 x u) • f 0 +
            ((1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 * pgmCoordForm 3 x u) • f 1 := by
        ext v
        simp only [ricciTensor_pgmMetric_eq, LinearMap.smul_apply, smul_eq_mul,
          pgmBilin1_eq_coord, LinearMap.add_apply, f, ↓reduceIte, Fin.reduceEq]
        field_simp [pgmR_ne_zero x]
      rw [hu]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨(1 - α ^ 2)⁻¹ • pgmCoordVec 2 x, ?_⟩
        ext v
        change ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
            ((1 - α ^ 2)⁻¹ • pgmCoordVec 2 x) v = pgmCoordForm 2 x v
        simp only [map_smul, ricciTensor_pgmMetric_eq, LinearMap.smul_apply, smul_eq_mul,
          pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
        have hr := pgmR_ne_zero x
        have ha : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
        field_simp [hr, ha]; ring
      · refine ⟨((1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2)⁻¹ • pgmCoordVec 3 x, ?_⟩
        ext v
        change ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
            (((1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2)⁻¹ • pgmCoordVec 3 x) v =
          pgmCoordForm 3 x v
        simp only [map_smul, ricciTensor_pgmMetric_eq, LinearMap.smul_apply, smul_eq_mul,
          pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
        have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
        have ha : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
        field_simp [hr, hs, ha]; ring
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hv := LinearMap.congr_fun hc (pgmCoordVec (if i = 0 then 2 else 3) x)
    fin_cases i <;> simpa [f, pgmCoordForm_pgmCoordVec] using hv
  rw [hrng, finrank_span_eq_card hli, Fintype.card_fin]

private lemma pgmMetric_metricSharp_pair_eqPt (α : ℝ) (hα : α ≠ 0)
    (Θ Ω : TangentSpace 𝓘(ℝ, PgmModel) pgmEquatorialPt →ₗ[ℝ] ℝ) :
    let x := pgmEquatorialPt
    let g := (pgmMetric α hα x).toBilinForm
    let hnd := (pgmMetric α hα).nondegenerate x
    let e := fun i ↦ pgmCoordVec i x
    pgmMetric α hα x (g.metricSharp hnd Θ) (g.metricSharp hnd Ω) =
      -(Θ (e 0) * Ω (e 0)) + α ^ 2 * (Θ (e 1) * Ω (e 1)) +
        Θ (e 2) * Ω (e 2) + Θ (e 3) * Ω (e 3) := by
  intro x g hnd e
  have hc (i : Fin 4) : pgmCoordForm i x (g.metricSharp hnd Ω) =
      ![-1, α ^ 2, 1, 1] i * Ω (e i) := by
    have hmi := congrArg (fun v ↦ pgmMetric α hα x v (g.metricSharp hnd Ω))
      (metricSharp_pgmCoordForm α hα x i)
    have hL := LinearMap.BilinForm.apply_metricSharp_apply g hnd (pgmCoordForm i x)
      (g.metricSharp hnd Ω)
    have hR := LinearMap.BilinForm.apply_metricSharp_apply g hnd Ω (e i)
    dsimp only [g] at hL hR
    simp only [ContinuousLinearMap.toBilinForm_apply] at hL hR
    rw [hL, map_smul, _root_.smul_apply, smul_eq_mul, ← ContinuousLinearMap.toBilinForm_apply,
      ((pgmMetric α hα).symm x).eq, ContinuousLinearMap.toBilinForm_apply, hR,
      pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at hmi
    simpa [e] using hmi
  have hG : pgmMetric α hα x (g.metricSharp hnd Θ) (g.metricSharp hnd Ω) =
      Θ (g.metricSharp hnd Ω) := by
    simpa only [g, ContinuousLinearMap.toBilinForm_apply] using
      LinearMap.BilinForm.apply_metricSharp_apply g hnd Θ (g.metricSharp hnd Ω)
  rw [hG]
  conv_lhs => rw [eq_sum_pgmCoordForm_smul x (g.metricSharp hnd Ω)]
  simp only [Fin.sum_univ_four, hc, e, map_add, map_smul, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Refutation of Proposition 3.1(ii) / Definition 2.2 (`main.tex:179–184`, `328`): for `α² ≠ 1`,
PGM spacetime cannot be Chaki generalized quasi-Einstein with mutually `g`-orthogonal `1`-forms.
Handles all `a = 0`, `a ≠ 0 ∧ a ≠ λ`, and `a = λ` cases (forcing `Θ|_{V₁} = Ω|_{V₁} = 0` via linear
independence of `Θ|_{V₀}, Ω|_{V₀}` when `a = λ`). -/
theorem not_isChakiGeneralizedQuasiEinstein_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).IsChakiGeneralizedQuasiEinstein
      (pgmMetric α hα).leviCivitaConnection := by
  rw [ContMDiffNondegenerateMetric.isChakiGeneralizedQuasiEinstein_iff]
  rintro ⟨a, b, c, Θ, Ω, horth, hRic⟩
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  let A := a x; let B := b x; let C := c x
  let lam := 1 - α ^ 2
  have hlam : lam ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hev (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
      (pgmMetric α hα).leviCivitaConnection.ricciTensor x u v - A * pgmMetric α hα x u v =
        B * (Θ x u * Θ x v) + C * (Θ x u * Ω x v + Ω x u * Θ x v) := by
    have h := congr($(hRic x) u v)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at h
    linear_combination h
  let u₀ := Θ x (e 0); let u₁ := Θ x (e 1); let u₂ := Θ x (e 2); let u₃ := Θ x (e 3)
  let v₀ := Ω x (e 0); let v₁ := Ω x (e 1); let v₂ := Ω x (e 2); let v₃ := Ω x (e 3)
  have hor := horth x
  rw [pgmMetric_metricSharp_pair_eqPt] at hor
  change -(u₀ * v₀) + α ^ 2 * (u₁ * v₁) + u₂ * v₂ + u₃ * v₃ = 0 at hor
  by_cases hAl : A = lam
  · have h00 : lam = B * (u₀ * u₀) + C * (u₀ * v₀ + v₀ * u₀) := by
      have h := hev (e 0) (e 0)
      simp only [e, x, ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, ↓reduceIte,
        Matrix.cons_val_zero, hAl] at h
      linear_combination h
    have h11 : -(lam * (1 / α ^ 2)) = B * (u₁ * u₁) + C * (u₁ * v₁ + v₁ * u₁) := by
      have h := hev (e 1) (e 1)
      simp only [e, x, ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, hAl] at h
      linear_combination h
    have hev_off {i j : Fin 4} (hij : i ≠ j) : 0 = B * (Θ x (e i) * Θ x (e j)) +
        C * (Θ x (e i) * Ω x (e j) + Ω x (e i) * Θ x (e j)) := by
      have h := hev (e i) (e j)
      simp only [e, x, ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, hij,
        ↓reduceIte, mul_zero] at h
      linear_combination h
    have h01 : 0 = B * (u₀ * u₁) + C * (u₀ * v₁ + v₀ * u₁) := hev_off (by decide)
    have h02 : 0 = B * (u₀ * u₂) + C * (u₀ * v₂ + v₀ * u₂) := hev_off (by decide)
    have h12 : 0 = B * (u₁ * u₂) + C * (u₁ * v₂ + v₁ * u₂) := hev_off (by decide)
    have h03 : 0 = B * (u₀ * u₃) + C * (u₀ * v₃ + v₀ * u₃) := hev_off (by decide)
    have h13 : 0 = B * (u₁ * u₃) + C * (u₁ * v₃ + v₁ * u₃) := hev_off (by decide)
    have hdet : -(C ^ 2 * (u₀ * v₁ - u₁ * v₀) ^ 2) = -(lam ^ 2 / α ^ 2) := by
      have hm : (B * (u₀ * u₀) + C * (u₀ * v₀ + v₀ * u₀)) *
          (B * (u₁ * u₁) + C * (u₁ * v₁ + v₁ * u₁)) -
          (B * (u₀ * u₁) + C * (u₀ * v₁ + v₀ * u₁)) ^ 2 = -(C ^ 2 * (u₀ * v₁ - u₁ * v₀) ^ 2) := by
        ring
      rw [← h00, ← h11, ← h01] at hm; rw [← hm]; field_simp [hα]; ring
    have hdet_ne : C ^ 2 * (u₀ * v₁ - u₁ * v₀) ^ 2 ≠ 0 := by
      intro hz; rw [hz, neg_zero] at hdet
      exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hlam) (pow_ne_zero 2 hα)) hdet.symm
    have hC : C ≠ 0 := fun h ↦ hdet_ne (by simp [h])
    have hlin : u₀ * v₁ - u₁ * v₀ ≠ 0 := fun h ↦ hdet_ne (by simp [h])
    have hkill {a b : ℝ} (ha : 0 = B * (u₀ * a) + C * (u₀ * b + v₀ * a))
        (hb : 0 = B * (u₁ * a) + C * (u₁ * b + v₁ * a)) : a = 0 ∧ b = 0 := by
      have ha0 : a = 0 := (mul_eq_zero.mp (show C * (u₀ * v₁ - u₁ * v₀) * a = 0 by
        linear_combination u₁ * ha - u₀ * hb)).resolve_left (mul_ne_zero hC hlin)
      simp only [ha0, mul_zero, zero_add, add_zero] at ha hb
      exact ⟨ha0, (mul_eq_zero.mp (show C * (u₀ * v₁ - u₁ * v₀) * b = 0 by
        linear_combination -v₁ * ha + v₀ * hb)).resolve_left (mul_ne_zero hC hlin)⟩
    obtain ⟨hu₂, hv₂⟩ := hkill h02 h12
    obtain ⟨hu₃, hv₃⟩ := hkill h03 h13
    rw [hu₂, hv₂, hu₃, hv₃, mul_zero, add_zero, add_zero] at hor
    let X := u₀; let Y := α * u₁; let U := v₀; let W := α * v₁
    have hXUY : X * U - Y * W = 0 := by
      change u₀ * v₀ - α * u₁ * (α * v₁) = 0; linear_combination -hor
    have he1 : B * X ^ 2 + 2 * C * X * U - lam = 0 := by
      change B * u₀ ^ 2 + 2 * C * u₀ * v₀ - lam = 0; linear_combination -h00
    have he2 : B * Y ^ 2 + 2 * C * Y * W + lam = 0 := by
      have hm := congrArg (· * α ^ 2) h11
      field_simp [hα] at hm
      change B * (α * u₁) ^ 2 + 2 * C * (α * u₁) * (α * v₁) + lam = 0
      linear_combination -hm
    have he3 : B * X * Y + C * (X * W + Y * U) = 0 := by
      have hm := congrArg (· * α) h01
      rw [zero_mul] at hm
      dsimp only [X, Y, U, W]
      linear_combination -hm
    have hdiff : B * (X ^ 2 - Y ^ 2) = 2 * lam := by
      linear_combination he1 - he2 - 2 * C * hXUY
    have hzero : B * (X ^ 2 - Y ^ 2) ^ 2 = 0 := by
      linear_combination (X ^ 2 + Y ^ 2) * (he1 + he2) - 4 * X * Y * he3 -
        2 * C * (X ^ 2 - Y ^ 2) * hXUY
    have hXY : X ^ 2 - Y ^ 2 = 0 := by
      have hmul : (2 * lam) * (X ^ 2 - Y ^ 2) = 0 := by
        calc (2 * lam) * (X ^ 2 - Y ^ 2) = B * (X ^ 2 - Y ^ 2) ^ 2 := by rw [← hdiff]; ring
          _ = 0 := hzero
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hlam)
    rw [hXY, mul_zero] at hdiff
    exact hlam (by linarith)
  · let w := -u₃ • e 2 + u₂ • e 3
    have hΘw : Θ x w = 0 := by
      simp only [w, map_add, map_smul, smul_eq_mul]; change -u₃ * u₂ + u₂ * u₃ = 0; ring
    have hw := hev w w
    simp only [hΘw, mul_zero, zero_mul, add_zero] at hw
    have hw_eval : (pgmMetric α hα).leviCivitaConnection.ricciTensor x w w -
        A * pgmMetric α hα x w w = (lam - A) * (u₃ ^ 2 + u₂ ^ 2) := by
      rw [ricciTensor_pgmMetric_apply, pgmMetric_apply, pgmMetric_apply]
      simp only [w, e, x, pgmProj1_apply, map_add, map_smul, smul_eq_mul,
        pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, pgmR_equatorialPt,
        sin_pgmTheta_equatorialPt]
      ring
    rw [hw_eval] at hw
    have hsum0 : u₃ ^ 2 + u₂ ^ 2 = 0 :=
      (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (Ne.symm hAl))
    have hu₂ : u₂ = 0 := by nlinarith
    have h22 := hev (e 2) (e 2)
    dsimp only [e, x] at h22
    simp only [ricciTensor_pgmCoordVec_eqPt, pgmMetric_eq_coord_eqPt, ↓reduceIte,
      Matrix.cons_val] at h22
    change lam - A * 1 = B * (u₂ * u₂) + C * (u₂ * v₂ + v₂ * u₂) at h22
    simp only [hu₂, mul_zero, zero_mul, add_zero] at h22
    exact hAl (by linarith)

/-- Shaikh's orthogonal generalized quasi-Einstein repair (`main.tex:186`, `328`):
`Ric = 0 • g + (1 - α²) (dx² ⊗ dx²) + ((1 - α²) sin² θ) (dx³ ⊗ dx³)` with `g`-orthogonal
`1`-forms `dx²` and `dx³`. -/
theorem isOrthogonalGeneralizedQuasiEinstein_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsOrthogonalGeneralizedQuasiEinstein
      (pgmMetric α hα).leviCivitaConnection := by
  rw [ContMDiffNondegenerateMetric.isOrthogonalGeneralizedQuasiEinstein_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ 1 - α ^ 2, fun x ↦ (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2,
    fun x ↦ pgmCoordForm 2 x, fun x ↦ pgmCoordForm 3 x, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [metricSharp_pgmCoordForm, metricSharp_pgmCoordForm]
    simp only [Matrix.cons_val, map_smul, _root_.smul_apply, smul_eq_mul,
      pgmMetric_pgmCoordVec, Fin.reduceEq, ↓reduceIte, mul_zero]
  · ext u v
    rw [ricciTensor_pgmMetric_eq]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      zero_smul, zero_add, smul_eq_mul, pgmBilin1_eq_coord]
    field_simp [pgmR_ne_zero x]

/-- Non-orthogonal null-form Chaki decomposition of `Ric` on PGM spacetime: for null `1`-forms
`Θ = dt - α⁻¹ dr` and `Ω = dt + α⁻¹ dr`, `g⁻¹(Θ, Θ) = 0 = g⁻¹(Ω, Ω)`, `g⁻¹(Θ, Ω) = -2 ≠ 0`, and
`Ric = λ g + (λ / 2) (Θ ⊗ Ω + Ω ⊗ Θ)` (`λ = (1 - α²) / r²`). -/
theorem pgmRicci_nonOrthogonal_null_chaki_decomposition (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let Θ : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ :=
      fun x ↦ pgmCoordForm 0 x - α⁻¹ • pgmCoordForm 1 x
    let Ω : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ :=
      fun x ↦ pgmCoordForm 0 x + α⁻¹ • pgmCoordForm 1 x
    (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
        ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x)) = 0) ∧
      (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x))
          ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
      (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
          ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = -2) ∧
      ∀ x, cov.ricciTensor x = ((1 - α ^ 2) / pgmR x ^ 2) • (g x).toBilinForm +
        (((1 - α ^ 2) / pgmR x ^ 2) / 2) •
          ((Θ x).smulRight (Ω x) + (Ω x).smulRight (Θ x)) := by
  intro g cov Θ Ω
  have hsharpΘ (x : pgmOpen) :
      (g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x) =
        (-1 : ℝ) • pgmCoordVec 0 x - α • pgmCoordVec 1 x := by
    dsimp only [Θ]
    rw [map_sub, map_smul, metricSharp_pgmCoordForm, metricSharp_pgmCoordForm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    rw [show α⁻¹ * α ^ 2 = α by field_simp [hα]]
  have hsharpΩ (x : pgmOpen) :
      (g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x) =
        (-1 : ℝ) • pgmCoordVec 0 x + α • pgmCoordVec 1 x := by
    dsimp only [Ω]
    rw [map_add, map_smul, metricSharp_pgmCoordForm, metricSharp_pgmCoordForm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    rw [show α⁻¹ * α ^ 2 = α by field_simp [hα]]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hsharpΘ, pgmMetric_apply]
    simp only [map_sub, map_smul, smul_eq_mul, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα]; ring
  · rw [hsharpΩ, pgmMetric_apply]
    simp only [map_add, map_smul, smul_eq_mul, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα]; ring
  · rw [hsharpΘ, hsharpΩ, pgmMetric_apply]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
      ↓reduceIte]
    field_simp [hα]; ring
  · ext u v
    dsimp only [g, cov, Θ, Ω]
    simp only [ricciTensor_pgmMetric_eq, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
      pgmBilin1_eq_coord, smul_eq_mul, LinearMap.sub_apply]
    field_simp [hα, pgmR_ne_zero x]; ring

/-- Proposition 3.1(iii) / Theorem 3.1(x) (`I_R` sign): for `α² ≠ 1`,
`Rm = (r² / (2 (1 - α²))) (Ric ⊙ Ric)`. -/
theorem riemannTensor_eq_smul_kulkarniNomizu_ricci {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x =
      (pgmR x ^ 2 / (2 * (1 - α ^ 2))) •
        kulkarniNomizu ((pgmMetric α hα).leviCivitaConnection.ricciTensor x)
          ((pgmMetric α hα).leviCivitaConnection.ricciTensor x) := by
  ext u₁ u₂ u₃ u₄
  simp only [riemannTensor_pgmMetric_eq_kulkarniNomizu, ricciTensor_pgmMetric_eq,
    LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply]
  field_simp [pgmR_ne_zero x, sub_ne_zero.mpr hα1.symm]

private lemma kulkarniNomizu_ricci_two_three_eqPt (α : ℝ) (hα : α ≠ 0) :
    kulkarniNomizu ((pgmMetric α hα).leviCivitaConnection.ricciTensor pgmEquatorialPt)
      ((pgmMetric α hα).leviCivitaConnection.ricciTensor pgmEquatorialPt)
      (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt)
      (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt) =
      -2 * (1 - α ^ 2) ^ 2 := by
  simp only [kulkarniNomizu_apply, ricciTensor_pgmCoordVec_eqPt, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val]
  ring

/-- Refutation of `-I_R` sign in Proposition 3.1(iii) / Theorem 3.1(x) (`main.tex:329`, `633`):
for `α² ≠ 1`, `Rm(∂_θ, ∂_φ, ∂_θ, ∂_φ) ≠ (r² / (2 (-1 + α²))) (S ⊙ S)(∂_θ, ∂_φ, ∂_θ, ∂_φ)`. -/
theorem riemannTensor_ne_paper_kulkarni_ricci {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let x := pgmEquatorialPt
    let e₂ := pgmCoordVec 2 x
    let e₃ := pgmCoordVec 3 x
    g.riemannTensor cov x e₂ e₃ e₂ e₃ ≠
      (pgmR x ^ 2 / (2 * (-1 + α ^ 2))) *
        kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) e₂ e₃ e₂ e₃ := by
  intro g cov x e₂ e₃ heq
  dsimp only [g, cov, x, e₂, e₃] at heq
  rw [riemannTensor_pgmCoordVec_two_three, kulkarniNomizu_ricci_two_three_eqPt,
    pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at heq
  have ha : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  have h1 : -1 + α ^ 2 ≠ 0 := by intro h0; apply ha; linarith
  field_simp [ha, h1] at heq
  exact ha (by nlinarith)

/-- Proposition 3.1(iii): PGM spacetime is of Roter type. -/
theorem isRoterType_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsRoterType (pgmMetric α hα).leviCivitaConnection := by
  rw [ContMDiffNondegenerateMetric.isRoterType_iff]
  by_cases hα1 : α ^ 2 = 1
  · refine ⟨0, 0, 0, fun x ↦ ?_⟩
    simp only [Pi.zero_apply, zero_smul, add_zero]
    ext u₁ u₂ u₃ u₄
    simp only [riemannTensor_pgmMetric_eq_kulkarniNomizu, hα1, sub_self, zero_div, zero_smul,
      LinearMap.zero_apply]
  · refine ⟨fun x ↦ pgmR x ^ 2 / (2 * (1 - α ^ 2)), 0, 0, fun x ↦ ?_⟩
    simp only [Pi.zero_apply, zero_smul, add_zero]
    exact riemannTensor_eq_smul_kulkarniNomizu_ricci hα hα1 x

/-- Proposition 3.1(iii): PGM spacetime is of generalized Roter type. -/
theorem isGeneralizedRoterType_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsGeneralizedRoterType (pgmMetric α hα).leviCivitaConnection :=
  (isRoterType_pgmMetric α hα).isGeneralizedRoterType

private lemma isCompatibleEndo04_pgmProj1_kulkarniNomizu_g1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj1 x) (kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x)) := by
  rw [isCompatibleEndo04_iff]; intro u₁ w u₂ u₃
  have h1 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmBilin1 α hα x (pgmProj1 x a) b = pgmBilin1 α hα x a b := by
    simp only [pgmBilin1_apply, pgmProj1_idem]
  have hsym := (pgmBilin1_isSymm α hα x).eq
  simp only [kulkarniNomizu_apply, h1]
  rw [hsym w u₂, hsym w u₃, hsym w u₁, hsym u₃ u₁, hsym u₂ u₁, hsym u₃ u₂]
  ring

private lemma isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj1 x) (kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x)) := by
  rw [isCompatibleEndo04_iff]; intro u₁ w u₂ u₃
  have h0 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmBilin0 α hα x (pgmProj1 x a) b = 0 := by
    simp only [pgmBilin0_apply, pgmProj0_pgmProj1, map_zero, _root_.zero_apply]
  simp only [kulkarniNomizu_apply, h0, zero_mul, mul_zero, sub_self, add_zero]

private lemma isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0_g1 (α : ℝ) (hα : α ≠ 0)
    (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj1 x) (kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x)) := by
  rw [isCompatibleEndo04_iff]; intro u₁ w u₂ u₃
  have h0 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmBilin0 α hα x (pgmProj1 x a) b = 0 := by
    simp only [pgmBilin0_apply, pgmProj0_pgmProj1, map_zero, _root_.zero_apply]
  have h1 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmBilin1 α hα x (pgmProj1 x a) b = pgmBilin1 α hα x a b := by
    simp only [pgmBilin1_apply, pgmProj1_idem]
  have hsym := (pgmBilin1_isSymm α hα x).eq
  simp only [kulkarniNomizu_apply, h0, h1, zero_mul, zero_add, sub_zero]
  rw [hsym u₁ u₂, hsym u₂ u₃, hsym u₃ u₁]
  ring

private lemma isCompatibleEndo04_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hZ : IsCompatibleEndo04 L Z) (c : ℝ) : IsCompatibleEndo04 (c • L) Z := by
  rw [isCompatibleEndo04_iff] at hZ ⊢
  intro u₁ w u₂ u₃
  have h := hZ u₁ w u₂ u₃
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  linear_combination c * h

private lemma isCompatibleEndo04_tensor_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {Z : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (c : ℝ) (hZ : IsCompatibleEndo04 L Z) : IsCompatibleEndo04 L (c • Z) := by
  rw [isCompatibleEndo04_iff] at hZ ⊢
  intro u₁ w u₂ u₃
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination c * hZ u₁ w u₂ u₃

private lemma isCompatibleEndo04_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {Z₁ Z₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h₁ : IsCompatibleEndo04 L Z₁) (h₂ : IsCompatibleEndo04 L Z₂) :
    IsCompatibleEndo04 L (Z₁ + Z₂) := by
  rw [isCompatibleEndo04_iff] at h₁ h₂ ⊢
  intro u₁ w u₂ u₃
  simp only [LinearMap.add_apply]
  linear_combination h₁ u₁ w u₂ u₃ + h₂ u₁ w u₂ u₃

private lemma isCompatibleEndo04_of_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] V} {Z Z₁ Z₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hZ : ∀ a b c d, Z a b c d = Z₁ a b c d - Z₂ a b c d)
    (h₁ : IsCompatibleEndo04 L Z₁) (h₂ : IsCompatibleEndo04 L Z₂) :
    IsCompatibleEndo04 L Z := by
  rw [isCompatibleEndo04_iff] at h₁ h₂ ⊢
  intro u₁ w u₂ u₃
  simp only [hZ]
  linear_combination h₁ u₁ w u₂ u₃ - h₂ u₁ w u₂ u₃

private lemma isCompatibleBilin04_ricci_of_proj1 (α : ℝ) (hα : α ≠ 0)
    (Z : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (hZ : ∀ x, IsCompatibleEndo04 (pgmProj1 x) (Z x))
    (hswap : ∀ x a b c d, Z x a b c d = Z x c d a b) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsCompatibleBilin04 cov.ricciTensor Z ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor Z := by
  intro g cov
  have hc : g.IsCompatibleBilin04 cov.ricciTensor Z := by
    rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff]; intro x
    dsimp only [g, cov]
    rw [← (pgmMetric α hα).ricciOp_def _ x, ricciOp_pgmMetric_eq]
    exact isCompatibleEndo04_smul (hZ x) _
  exact ⟨hc, (g.isCompatibleBilin04_iff_isFirstPairCompatibleBilin04 hswap cov.ricciTensor).mp hc⟩

/-- Proposition 3.1(iv) / Theorem 3.1(xii): `Ric` is Riemann compatible (`IsCompatibleBilin04`
and `IsFirstPairCompatibleBilin04`). -/
theorem isCompatibleBilin04_ricci_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsCompatibleBilin04 cov.ricciTensor (g.riemannTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.riemannTensor cov) :=
  isCompatibleBilin04_ricci_of_proj1 α hα _
    (fun x ↦ by
      rw [riemannTensor_pgmMetric_eq_kulkarniNomizu]
      exact isCompatibleEndo04_tensor_smul _
        (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g1 α hα x))
    (fun x a b c d ↦ (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
      |>.isMetricCompatible.riemannTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x a b c d)

/-- Proposition 3.1(iv) / Theorem 3.1(xii): `Ric` is conformal (`Weyl`) compatible. -/
theorem isCompatibleBilin04_ricci_weyl_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsCompatibleBilin04 cov.ricciTensor (g.weylTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.weylTensor cov) :=
  isCompatibleBilin04_ricci_of_proj1 α hα _
    (fun x ↦ by
      rw [weylTensor_pgmMetric]
      exact isCompatibleEndo04_tensor_smul _ (isCompatibleEndo04_of_sub (fun _ _ _ _ ↦ rfl)
        (isCompatibleEndo04_add (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g1 α hα x)
          (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0 α hα x))
        (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0_g1 α hα x)))
    (fun x a b c d ↦ (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
      |>.isMetricCompatible.weylTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x a b c d)

/-- Proposition 3.1(iv) / Theorem 3.1(xii): `Ric` is concircular compatible. -/
theorem isCompatibleBilin04_ricci_concircular_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsCompatibleBilin04 cov.ricciTensor (g.concircularTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.concircularTensor cov) :=
  isCompatibleBilin04_ricci_of_proj1 α hα _
    (fun x ↦ by
      rw [concircularTensor_pgmMetric]
      exact isCompatibleEndo04_tensor_smul _ (isCompatibleEndo04_of_sub (fun _ _ _ _ ↦ rfl)
        (isCompatibleEndo04_of_sub (fun _ _ _ _ ↦ rfl)
          (isCompatibleEndo04_tensor_smul (5 : ℝ)
            (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g1 α hα x))
          (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0 α hα x))
        (isCompatibleEndo04_tensor_smul (2 : ℝ)
          (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0_g1 α hα x))))
    (fun x a b c d ↦ (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
      |>.isMetricCompatible.concircularTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x a b c d)

/-- Proposition 3.1(iv) / Theorem 3.1(xii): `Ric` is conharmonic compatible. -/
theorem isCompatibleBilin04_ricci_conharmonic_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsCompatibleBilin04 cov.ricciTensor (g.conharmonicTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.conharmonicTensor cov) :=
  isCompatibleBilin04_ricci_of_proj1 α hα _
    (fun x ↦ by
      rw [conharmonicTensor_pgmMetric]
      exact isCompatibleEndo04_tensor_smul _
        (isCompatibleEndo04_pgmProj1_kulkarniNomizu_g0_g1 α hα x))
    (fun x a b c d ↦ (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
      |>.isMetricCompatible.conharmonicTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x a b c d)

/-- Proposition 3.1(iv) / Theorem 3.1(xii) (repaired slot order): `Ric` is first-pair projective
compatible (`IsFirstPairCompatibleBilin04`). -/
theorem isFirstPairCompatibleBilin04_ricci_projective_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.projectiveTensor cov) := by
  intro g cov
  rw [ContMDiffNondegenerateMetric.isFirstPairCompatibleBilin04_iff]; intro x
  rw [isFirstPairCompatibleEndo04_iff]; intro u₁ w u₂ u₃
  dsimp only [g, cov]
  rw [← (pgmMetric α hα).ricciOp_def _ x, ricciOp_pgmMetric_eq,
    projectiveTensor_pgmMetric_apply, projectiveTensor_pgmMetric_apply,
    projectiveTensor_pgmMetric_apply]
  simp only [LinearMap.smul_apply, pgmBilin1_eq_coord, pgmBilin0_eq_coord, pgmProj1_apply,
    map_add, map_smul, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

/-- Refutation of literal Definition 2.7 (`main.tex:236`) for projective compatibility in
Proposition 3.1(iv) and Theorem 3.1(xii): for `α² ≠ 1`, evaluating at `(e₂, e₀, e₂, e₀)` on
`pgmEquatorialPt` yields `-(1 - α²)² / 3 ≠ 0`. -/
theorem not_isCompatibleBilin04_ricci_projective_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    ¬ g.IsCompatibleBilin04 cov.ricciTensor (g.projectiveTensor cov) := by
  intro g cov hC
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff] at hC
  let x := pgmEquatorialPt
  let e₀ := pgmCoordVec 0 x
  let e₂ := pgmCoordVec 2 x
  have h0 := (isCompatibleEndo04_iff _ _).mp (hC x) e₂ e₀ e₂ e₀
  dsimp only [g, cov, x, e₀, e₂] at h0
  rw [← (pgmMetric α hα).ricciOp_def _ pgmEquatorialPt, ricciOp_pgmMetric_eq] at h0
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, pgmProj1_apply,
    pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, add_zero,
    projectiveTensor_pgmMetric_apply, pgmBilin1_eq_coord, pgmBilin0_eq_coord,
    pgmR_equatorialPt] at h0
  have ha : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  have h1 : (1 - α ^ 2) ^ 2 = 0 := by linarith
  exact ha (sq_eq_zero_iff.mp h1)

/-! ### 2. Proposition 3.2: Recurrence, `2`-Form Repair, Venzi `R`-Space, and Semisymmetry -/

private lemma not_isRecurrent04_of_eqPt (α : ℝ) (hα : α ≠ 0)
    (Z : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (i₀ i₁ i₂ i₃ i₄ : Fin 4)
    (hZ0 : Z pgmEquatorialPt (pgmCoordVec i₁ pgmEquatorialPt) (pgmCoordVec i₂ pgmEquatorialPt)
      (pgmCoordVec i₃ pgmEquatorialPt) (pgmCoordVec i₄ pgmEquatorialPt) = 0)
    (hdZ : (pgmMetric α hα).leviCivitaConnection.derivFourTensor Z pgmEquatorialPt
      (pgmCoordVec i₀ pgmEquatorialPt) (pgmCoordVec i₁ pgmEquatorialPt)
      (pgmCoordVec i₂ pgmEquatorialPt) (pgmCoordVec i₃ pgmEquatorialPt)
      (pgmCoordVec i₄ pgmEquatorialPt) ≠ 0) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04 Z := by
  rw [isRecurrent04_iff]
  rintro ⟨σ, hσ⟩
  rw [isRecurrent04With_iff] at hσ
  have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    (hσ pgmEquatorialPt (pgmCoordVec i₀ pgmEquatorialPt))
    (pgmCoordVec i₁ pgmEquatorialPt)) (pgmCoordVec i₂ pgmEquatorialPt))
    (pgmCoordVec i₃ pgmEquatorialPt)) (pgmCoordVec i₄ pgmEquatorialPt)
  simp only [LinearMap.smul_apply, smul_eq_mul, hZ0, mul_zero] at h
  exact hdZ h

/-- Refutation of Proposition 3.2(ii) (`main.tex:383`): for `α² ≠ 1`, the Weyl tensor `C` of PGM
spacetime is NOT Ruse–Walker recurrent (`(∇_{e₂} C)(e₀, e₁, e₀, e₂) = (1 - α²) / 2 ≠ 0` while
`C(e₀, e₁, e₀, e₂) = 0` at `pgmEquatorialPt`). -/
theorem not_isRecurrent04_weyl_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrent04_of_eqPt α hα _ 2 0 1 0 2 ?_ ?_
  · simp only [weylTensor_pgmMetric_apply, kulkarniNomizu_apply, pgmBilin0_eq_coord,
      pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    ring
  · have hd := (derivFourTensor_weylTensor_pgmCoordVec α hα pgmEquatorialPt).2.1
    rw [hd, pgmR_equatorialPt, mul_one]
    exact div_ne_zero (sub_ne_zero.mpr hα1.symm) two_ne_zero

private lemma kulkarniNomizu_g0_self_cyclic_eq_zero (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u₁ u₂ u₃ w₁ w₂ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmCoordForm 1 x u₁ *
        kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) u₂ u₃ w₁ w₂ +
      pgmCoordForm 1 x u₂ *
        kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) u₃ u₁ w₁ w₂ +
      pgmCoordForm 1 x u₃ *
        kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) u₁ u₂ w₁ w₂ = 0 := by
  simp only [kulkarniNomizu_apply, pgmBilin0_eq_coord]
  ring

private lemma weyl_twoForm_alg {r a c1 c2 c3 cw1 cw2 : ℝ} (hr : r ≠ 0)
    {b12 b13 b23 b1w1 b1w2 b2w1 b2w2 b3w1 b3w2 : ℝ}
    {g01w1 g01w2 g02w1 g02w2 g03w1 g03w2 : ℝ}
    (hcyc0 : c1 * (g02w2 * g03w1 + g03w1 * g02w2 - g02w1 * g03w2 - g03w2 * g02w1) +
        c2 * (g03w2 * g01w1 + g01w1 * g03w2 - g03w1 * g01w2 - g01w2 * g03w1) +
        c3 * (g01w2 * g02w1 + g02w1 * g01w2 - g01w1 * g02w2 - g02w2 * g01w1) = 0) :
    let kn := fun p1w2 p2w1 p1w1 p2w2 q1w2 q2w1 q1w1 q2w2 : ℝ ↦
      p1w2 * q2w1 + p2w1 * q1w2 - p1w1 * q2w2 - p2w2 * q1w1
    let C := fun p1w2 p2w1 p1w1 p2w2 q1w2 q2w1 q1w1 q2w2 : ℝ ↦
      ((1 - a) / (6 * r ^ 2)) * (kn p1w2 p2w1 p1w1 p2w2 p1w2 p2w1 p1w1 p2w2 +
        kn q1w2 q2w1 q1w1 q2w2 q1w2 q2w1 q1w1 q2w2 -
        kn q1w2 q2w1 q1w1 q2w2 p1w2 p2w1 p1w1 p2w2)
    let R := fun x23 x14 x13 x24 : ℝ ↦ ((1 - a) / r ^ 2) * (x23 * x14 - x13 * x24)
    let dW := fun cd cA cB bDA bDB bDw1 bDw2 bAw1 bAw2 bBw1 bBw2 gAw1 gAw2 gBw1 gBw2 C0 : ℝ ↦
      (-2 / r) * cd * C0 -
        (cA * R bBw1 bDw2 bDw1 bBw2 + cB * R bDw1 bAw2 bAw1 bDw2 +
          cw1 * R bDB bAw2 bDA bBw2 + cw2 * R bBw1 bDA bAw1 bDB) / r +
        ((1 - a) / (2 * r ^ 3)) *
          ((cA * bDw2 + cw2 * bDA) * (gBw1 + bBw1) + (cB * bDw1 + cw1 * bDB) * (gAw2 + bAw2) -
           (cA * bDw1 + cw1 * bDA) * (gBw2 + bBw2) - (cB * bDw2 + cw2 * bDB) * (gAw1 + bAw1))
    dW c1 c2 c3 b12 b13 b1w1 b1w2 b2w1 b2w2 b3w1 b3w2 g02w1 g02w2 g03w1 g03w2
        (C b2w2 b3w1 b2w1 b3w2 g02w2 g03w1 g02w1 g03w2) +
      dW c2 c3 c1 b23 b12 b2w1 b2w2 b3w1 b3w2 b1w1 b1w2 g03w1 g03w2 g01w1 g01w2
        (C b3w2 b1w1 b3w1 b1w2 g03w2 g01w1 g03w1 g01w2) +
      dW c3 c1 c2 b13 b23 b3w1 b3w2 b1w1 b1w2 b2w1 b2w2 g01w1 g01w2 g02w1 g02w2
        (C b1w2 b2w1 b1w1 b2w2 g01w2 g02w1 g01w1 g02w2) =
      r⁻¹ * c1 * C b2w2 b3w1 b2w1 b3w2 g02w2 g03w1 g02w1 g03w2 +
        r⁻¹ * c2 * C b3w2 b1w1 b3w1 b1w2 g03w2 g01w1 g03w1 g01w2 +
        r⁻¹ * c3 * C b1w2 b2w1 b1w1 b2w2 g01w2 g02w1 g01w1 g02w2 := by
  have h0 : -((1 - a) / (2 * r ^ 3)) *
      (c1 * (g02w2 * g03w1 + g03w1 * g02w2 - g02w1 * g03w2 - g03w2 * g02w1) +
        c2 * (g03w2 * g01w1 + g01w1 * g03w2 - g03w1 * g01w2 - g01w2 * g03w1) +
        c3 * (g01w2 * g02w1 + g02w1 * g01w2 - g01w1 * g02w2 - g02w2 * g01w1)) = 0 := by
    rw [hcyc0, mul_zero]
  dsimp only
  rw [← sub_eq_zero, ← h0]
  field_simp [hr]
  ring

/-- Repair of Proposition 3.2(ii) matching Theorem 3.1(vi) (`main.tex:622`): the Weyl tensor `C`
of PGM spacetime has recurrent curvature `2`-forms for `{0, 1 / r, 0, 0}`. -/
theorem isRecurrentCurvatureTwoForm04With_weyl_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04With
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection)
      (fun x ↦ (pgmR x)⁻¹ • pgmCoordForm 1 x) := by
  rw [isRecurrentCurvatureTwoForm04With_iff]
  intro x u₁ u₂ u₃ w₁ w₂
  have hcyc0 := kulkarniNomizu_g0_self_cyclic_eq_zero α hα x u₁ u₂ u₃ w₁ w₂
  simp only [kulkarniNomizu_apply] at hcyc0
  have hR (a b c d : TangentSpace 𝓘(ℝ, PgmModel) x) :
      (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x a b c d =
        ((1 - α ^ 2) / pgmR x ^ 2) *
          (pgmBilin1 α hα x b c * pgmBilin1 α hα x a d -
            pgmBilin1 α hα x a c * pgmBilin1 α hα x b d) := by
    simp only [riemannTensor_pgmMetric_eq_kulkarniNomizu, LinearMap.smul_apply, smul_eq_mul,
      kulkarniNomizu_apply]
    ring
  have hgm (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmMetric α hα x a b = pgmBilin0 α hα x a b + pgmBilin1 α hα x a b := by
    simpa [ContinuousLinearMap.toBilinForm_apply, LinearMap.add_apply] using
      LinearMap.congr_fun₂ (pgmBilin0_add_pgmBilin1 α hα x).symm a b
  have hs1 := (pgmBilin1_isSymm α hα x).eq
  simp only [derivFourTensor_weylTensor_pgmMetric_apply, weylTensor_pgmMetric_apply,
    kulkarniNomizu_apply, hR, hgm, LinearMap.smul_apply, smul_eq_mul]
  simp only [hs1 u₂ u₁, hs1 u₃ u₁, hs1 u₃ u₂]
  exact weyl_twoForm_alg (pgmR_ne_zero x) hcyc0

/-- Proposition 3.2(iii) / Theorem 3.1(v): PGM spacetime is a Venzi `R`-space for the
non-vanishing `1`-form `dx² + dx³` (`{0, 0, 1, 1}`). -/
theorem isVenziSpace04With_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    IsVenziSpace04With
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
      (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x) := by
  rw [isVenziSpace04With_iff]
  refine ⟨⟨pgmEquatorialPt, fun h ↦ ?_⟩, fun x u₁ u₂ u₃ w₁ w₂ ↦ ?_⟩
  · have h2 := LinearMap.congr_fun h (pgmCoordVec 2 pgmEquatorialPt)
    simp [pgmCoordForm_pgmCoordVec] at h2
  · simp only [LinearMap.add_apply, riemannTensor_pgmMetric_eq_kulkarniNomizu,
      LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply, pgmBilin1_eq_coord]
    ring

/-- Proposition 3.2(iii) / Theorem 3.1(v): the Riemann curvature `2`-forms of PGM spacetime are
recurrent for `dx² + dx³` (`{0, 0, 1, 1}`). -/
theorem isRecurrentCurvatureTwoForm04With_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04With
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
      (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x) :=
  (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.isRecurrentCurvatureTwoForm04With_riemannTensor_of_isVenziSpace04With
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion
      (isVenziSpace04With_riemann_pgmMetric α hα)

/-- Proposition 3.2 (, `main.tex:378–392`, with `(ii)` repaired to `2`-form Weyl
recurrence): `(i)` recurrent Ricci `1`-forms, `(ii)` recurrent conformal `2`-forms, `(iii)` Venzi
`R`-space and recurrent Riemann `2`-forms, `(iv)` Chaki pseudosymmetry, and `(v)` semisymmetry
`R · R = 0` with all inherited semisymmetry and `0`-pseudosymmetry properties. -/
theorem prop32_pgmCurvatureProperties (α : ℝ) (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    cov.IsRecurrentOneForm02With (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap)
        (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
      cov.IsRecurrentCurvatureTwoForm04With (g.weylTensor cov)
        (fun x ↦ (pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
      IsVenziSpace04With (g.riemannTensor cov) (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x) ∧
      cov.IsRecurrentCurvatureTwoForm04With (g.riemannTensor cov)
        (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x) ∧
      cov.IsChakiPseudosymmetric04With (g.riemannTensor cov)
        (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
      cov.IsCurvatureSemiSymmetric ∧
      ∀ x : pgmOpen,
        let J := cov.curvatureTensor x
        (g x).toBilinForm.IsPseudosymmetric04 J (g.riemannTensor cov x) 0 ∧
          (g x).toBilinForm.IsPseudosymmetric02 J (cov.ricciTensor x) 0 ∧
          (g x).toBilinForm.IsPseudosymmetric04 J (g.weylTensor cov x) 0 ∧
          (g x).toBilinForm.IsPseudosymmetric04 J (g.concircularTensor cov x) 0 ∧
          (g x).toBilinForm.IsPseudosymmetric04 J (g.conharmonicTensor cov x) 0 ∧
          (g x).toBilinForm.IsPseudosymmetric04 J (g.projectiveTensor cov x) 0 :=
  ⟨isRecurrentOneForm02With_ricci_pgmMetric α hα,
    isRecurrentCurvatureTwoForm04With_weyl_pgmMetric α hα,
    isVenziSpace04With_riemann_pgmMetric α hα,
    isRecurrentCurvatureTwoForm04With_riemann_pgmMetric α hα,
    isChakiPseudosymmetric04With_riemann_pgmMetric α hα,
    isCurvatureSemiSymmetric_pgmMetric α hα,
    isSemiAndZeroPseudosymmetric_all_pgmMetric α hα⟩

/-! ### 3. Theorem 3.1, Explicit `(xi)` Refutation, and Corollary -/

/-- Refutation of Theorem 3.1(xi) (`main.tex:638–639`): for every `α ≠ 0`, the paper's explicit
`(α, β, γ, Θ, Σ)` tuple fails BOTH mutual `g`-orthogonality `g(Θ♯, Σ♯) = 0` AND the Ricci
decomposition at `pgmEquatorialPt` (`(1 - α²) < (1 + √5) / 2`). -/
theorem not_thm31_xi_chaki_gqe_pgmMetric {α : ℝ} (hα : α ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let a : pgmOpen → ℝ := fun x ↦ (pgmR x ^ 2 + Real.sqrt (4 + pgmR x ^ 4)) / 2
    let b : pgmOpen → ℝ := fun x ↦ (pgmR x ^ 2 - Real.sqrt (4 + pgmR x ^ 4)) / 2
    let c : pgmOpen → ℝ := fun _ ↦ 1
    let Θ : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ := fun x ↦
      -(Real.sqrt (2 + pgmR x ^ 4 + pgmR x ^ 2 * Real.sqrt (4 + pgmR x ^ 4)) / Real.sqrt 2) •
        pgmCoordForm 0 x + pgmCoordForm 1 x
    let Ω : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ := fun x ↦
      ((pgmR x ^ 2 - Real.sqrt (4 + pgmR x ^ 4)) *
        Real.sqrt (2 + pgmR x ^ 4 + pgmR x ^ 2 * Real.sqrt (4 + pgmR x ^ 4)) /
        (2 * Real.sqrt 2)) • pgmCoordForm 0 x
    g pgmEquatorialPt
      ((g pgmEquatorialPt).toBilinForm.metricSharp (g.nondegenerate pgmEquatorialPt)
        (Θ pgmEquatorialPt))
      ((g pgmEquatorialPt).toBilinForm.metricSharp (g.nondegenerate pgmEquatorialPt)
        (Ω pgmEquatorialPt)) ≠ 0 ∧
    cov.ricciTensor pgmEquatorialPt ≠
      a pgmEquatorialPt • (g pgmEquatorialPt).toBilinForm +
        b pgmEquatorialPt • (Θ pgmEquatorialPt).smulRight (Θ pgmEquatorialPt) +
        c pgmEquatorialPt • ((Θ pgmEquatorialPt).smulRight (Ω pgmEquatorialPt) +
          (Ω pgmEquatorialPt).smulRight (Θ pgmEquatorialPt)) := by
  intro g cov a b c Θ Ω
  have hsq5 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsq3 : 0 < Real.sqrt (3 + Real.sqrt 5) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_⟩
  · rw [pgmMetric_metricSharp_pair_eqPt]
    simp only [Θ, Ω, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, pgmR_equatorialPt]
    norm_num
    exact ⟨hsq3.ne', by linarith, hsq3.ne'⟩
  · intro hRic
    have h22 := LinearMap.congr_fun₂ hRic
      (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 2 pgmEquatorialPt)
    simp only [g, cov, a, b, c, Θ, Ω, ricciTensor_pgmCoordVec_eqPt, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply,
      pgmMetric_eq_coord_eqPt, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val, pgmR_equatorialPt] at h22
    norm_num at h22
    have ha2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    linarith

/-- Theorem 3.1 (, `main.tex:567–650`) under the Section 2 `I_R` convention with
repaired `(xi)` (Shaikh orthogonal GQE and `2`-quasi-Einstein) and repaired `(xii)` (first-pair
projective compatibility). -/
theorem pgmCurvatureProperties {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    (∀ x, let L := (-1 + α ^ 2) / (6 * pgmR x ^ 2)
      (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.riemannTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.weylEndo cov x) (cov.ricciTensor x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.weylTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.concircularTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.projectiveTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.weylEndo cov x) (g.conharmonicTensor cov x) L) ∧
    (∀ x, let L := (-1 + α ^ 2) / (6 * pgmR x ^ 2)
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) (g.riemannTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.concircularEndo cov x) (cov.ricciTensor x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x) (g.weylTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x)
        (g.concircularTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x)
        (g.projectiveTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.concircularEndo cov x)
        (g.conharmonicTensor cov x) L) ∧
    (∀ x, let L := (-1 + α ^ 2) / (2 * pgmR x ^ 2)
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) (g.riemannTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric02 (g.conharmonicEndo cov x) (cov.ricciTensor x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x) (g.weylTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x)
        (g.concircularTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x)
        (g.projectiveTensor cov x) L ∧
      (g x).toBilinForm.IsPseudosymmetric04 (g.conharmonicEndo cov x)
        (g.conharmonicTensor cov x) L) ∧
    (∀ x, BilinForm.IsPseudosymmetric04 (cov.ricciTensor x) (cov.projectiveCurvature x)
        (g.weylTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 (cov.ricciTensor x) (cov.projectiveCurvature x)
        (g.projectiveTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 (cov.ricciTensor x) (cov.projectiveCurvature x)
        (g.concircularTensor cov x) (-(1 / 3 : ℝ)) ∧
      BilinForm.IsPseudosymmetric04 (cov.ricciTensor x) (cov.projectiveCurvature x)
        (g.conharmonicTensor cov x) (-(1 / 3 : ℝ))) ∧
    (IsVenziSpace04With (g.riemannTensor cov) (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x) ∧
      cov.IsRecurrentCurvatureTwoForm04With (g.riemannTensor cov)
        (fun x ↦ pgmCoordForm 2 x + pgmCoordForm 3 x)) ∧
    cov.IsRecurrentCurvatureTwoForm04With (g.weylTensor cov)
      (fun x ↦ (pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
    cov.IsRecurrentOneForm02With (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
    cov.IsChakiPseudosymmetric04With (g.riemannTensor cov)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
    cov.IsChakiPseudoRicciSymmetricWith (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
    ((∀ x, g.riemannTensor cov x = (pgmR x ^ 2 / (2 * (1 - α ^ 2))) •
        kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x)) ∧
      g.IsEin2 cov ∧
      ∀ x, g.ricciPower cov 2 x = ((1 - α ^ 2) / pgmR x ^ 2) • cov.ricciTensor x) ∧
    (g.IsOrthogonalGeneralizedQuasiEinstein cov ∧ g.IsMQuasiEinstein cov 2) ∧
    (g.IsCompatibleBilin04 cov.ricciTensor (g.riemannTensor cov) ∧
      g.IsCompatibleBilin04 cov.ricciTensor (g.weylTensor cov) ∧
      g.IsCompatibleBilin04 cov.ricciTensor (g.conharmonicTensor cov) ∧
      g.IsCompatibleBilin04 cov.ricciTensor (g.concircularTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 cov.ricciTensor (g.projectiveTensor cov)) := by
  refine ⟨fun x ↦ ⟨(isPseudosymmetric04_endo_riemann_pgmMetric α hα x).1,
      (isPseudosymmetric02_endo_ricci_pgmMetric α hα x).1,
      (isPseudosymmetric04_endo_weyl_pgmMetric α hα x).1,
      (isPseudosymmetric04_endo_concircular_pgmMetric α hα x).1,
      (isPseudosymmetric04_endo_projective_pgmMetric α hα x).1,
      (isPseudosymmetric04_endo_conharmonic_pgmMetric α hα x).1⟩,
    fun x ↦ ⟨(isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.1,
      (isPseudosymmetric02_endo_ricci_pgmMetric α hα x).2.1,
      (isPseudosymmetric04_endo_weyl_pgmMetric α hα x).2.1,
      (isPseudosymmetric04_endo_concircular_pgmMetric α hα x).2.1,
      (isPseudosymmetric04_endo_projective_pgmMetric α hα x).2.1,
      (isPseudosymmetric04_endo_conharmonic_pgmMetric α hα x).2.1⟩,
    fun x ↦ ⟨(isPseudosymmetric04_endo_riemann_pgmMetric α hα x).2.2,
      (isPseudosymmetric02_endo_ricci_pgmMetric α hα x).2.2,
      (isPseudosymmetric04_endo_weyl_pgmMetric α hα x).2.2,
      (isPseudosymmetric04_endo_concircular_pgmMetric α hα x).2.2,
      (isPseudosymmetric04_endo_projective_pgmMetric α hα x).2.2,
      (isPseudosymmetric04_endo_conharmonic_pgmMetric α hα x).2.2⟩,
    fun x ↦ ⟨(isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.1,
      (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.2.2.1,
      (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.1,
      (isPseudosymmetric04_projectiveCurvature_all_pgmMetric α hα x).2.2.2.1⟩,
    ⟨isVenziSpace04With_riemann_pgmMetric α hα,
      isRecurrentCurvatureTwoForm04With_riemann_pgmMetric α hα⟩,
    isRecurrentCurvatureTwoForm04With_weyl_pgmMetric α hα,
    isRecurrentOneForm02With_ricci_pgmMetric α hα,
    isChakiPseudosymmetric04With_riemann_pgmMetric α hα,
    isChakiPseudoRicciSymmetricWith_pgmMetric α hα,
    ⟨riemannTensor_eq_smul_kulkarniNomizu_ricci hα hα1, isEin2_pgmMetric α hα,
      ricciPower_two_pgmMetric α hα⟩,
    ⟨isOrthogonalGeneralizedQuasiEinstein_pgmMetric α hα, isMQuasiEinstein_two_pgmMetric hα hα1⟩,
    ⟨(isCompatibleBilin04_ricci_riemann_pgmMetric α hα).1,
      (isCompatibleBilin04_ricci_weyl_pgmMetric α hα).1,
      (isCompatibleBilin04_ricci_conharmonic_pgmMetric α hα).1,
      (isCompatibleBilin04_ricci_concircular_pgmMetric α hα).1,
      isFirstPairCompatibleBilin04_ricci_projective_pgmMetric α hα⟩⟩

/-- Corollary after Theorem 3.1 (`main.tex:653–655`): PGM spacetime is Chaki pseudosymmetric for
`{0, -1/r, 0, 0}` and hence Tamássy–Binh weakly symmetric for `Π = {0, -2/r, 0, 0}` and
`Φ = Ψ = {0, -1/r, 0, 0}`. -/
theorem cor_chaki_and_weaklySymmetric_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let Rm := (pgmMetric α hα).riemannTensor cov
    cov.IsChakiPseudosymmetric04With Rm (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) ∧
      cov.IsWeaklySymmetric04With Rm
        (fun x ↦ (-2 / pgmR x) • pgmCoordForm 1 x)
        (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x)
        (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) :=
  ⟨isChakiPseudosymmetric04With_riemann_pgmMetric α hα,
    isWeaklySymmetric04With_riemann_pgmMetric α hα⟩

/-! ### 4. Remark `(i)–(vi)` and Equatorial `α = 1 / 2` Benchmark -/

/-- Remark (i) (`main.tex:665`): for `α² ≠ 1`, PGM spacetime is not Ruse–Walker recurrent. -/
theorem not_isRecurrent04_riemann_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrent04_of_eqPt α hα _ 3 1 2 2 3 ?_ ?_
  · simp only [riemannTensor_pgmMetric_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec,
      Fin.reduceEq, ↓reduceIte, zero_smul, add_zero, map_zero, _root_.zero_apply, zero_mul,
      sub_zero, mul_zero]
  · rw [(derivFourTensor_riemannTensor_pgmCoordVec α hα pgmEquatorialPt).1,
      pgmR_equatorialPt, sin_pgmTheta_equatorialPt]
    intro h; apply hα1; linarith

/-- Remark (i) (`main.tex:665`): for `α² ≠ 1`, the concircular tensor `W` is not recurrent. -/
theorem not_isRecurrent04_concircular_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrent04_of_eqPt α hα _ 3 1 2 2 3 ?_ ?_
  · simp only [concircularTensor_pgmMetric_apply, kulkarniNomizu_apply, pgmBilin0_eq_coord,
      pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    ring
  · rw [(derivFourTensor_concircularTensor_pgmCoordVec α hα pgmEquatorialPt).2.2.2.2.2.1,
      pgmR_equatorialPt, sin_pgmTheta_equatorialPt]
    intro h; apply hα1; linarith

/-- Remark (i) (`main.tex:665`): for `α² ≠ 1`, the conharmonic tensor `K` is not recurrent. -/
theorem not_isRecurrent04_conharmonic_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrent04_of_eqPt α hα _ 2 0 1 0 2 ?_ ?_
  · simp only [conharmonicTensor_pgmMetric, LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    ring
  · rw [(derivFourTensor_conharmonicTensor_pgmCoordVec α hα pgmEquatorialPt).1,
      pgmR_equatorialPt, mul_one]
    exact div_ne_zero (sub_ne_zero.mpr hα1.symm) two_ne_zero

/-- Remark (i) (`main.tex:665`): for `α² ≠ 1`, the projective tensor `P` is not recurrent. -/
theorem not_isRecurrent04_projective_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrent04
      ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrent04_of_eqPt α hα _ 3 1 2 2 3 ?_ ?_
  · simp only [projectiveTensor_pgmMetric_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    ring
  · rw [derivFourTensor_projectiveTensor_pgmMetric_apply,
      (derivFourTensor_riemannTensor_pgmCoordVec α hα pgmEquatorialPt).1,
      pgmMetric_eq_coord_eqPt, pgmMetric_eq_coord_eqPt, pgmR_equatorialPt,
      sin_pgmTheta_equatorialPt]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, mul_one]
    intro h; apply hα1; linarith

/-- Remark (ii) (`main.tex:669`): for `α² ≠ 1`, `Ric` is not a Codazzi tensor. -/
theorem not_isCodazziTensor02_ricci_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    ¬ cov.IsCodazziTensor02 (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) := by
  intro cov hC
  rw [isCodazziTensor02_iff] at hC
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  have h := hC x (e 2) (e 1) (e 2)
  rw [← cov.derivRicciTensor_def x] at h
  have hd := derivRicciTensor_pgmCoordVec α hα x
  dsimp only [cov, e, x] at h hd
  rw [hd.1, hd.2.2.1, pgmR_equatorialPt] at h
  exact hα1 (by linarith)

/-- Remark (ii) (`main.tex:669`): for `α² ≠ 1`, `Ric` is not Gray cyclic-parallel. -/
theorem not_isCyclicParallel02_ricci_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    ¬ cov.IsCyclicParallel02 (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) := by
  intro cov hC
  rw [isCyclicParallel02_iff] at hC
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  have h := hC x (e 1) (e 2) (e 2)
  rw [← cov.derivRicciTensor_def x] at h
  have h212 : cov.derivRicciTensor x (e 2) (e 1) (e 2) = -(1 - α ^ 2) := by
    simp only [cov, e, x, derivRicciTensor_pgmMetric_apply, ricciTensor_pgmCoordVec_eqPt,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, Matrix.cons_val, pgmR_equatorialPt]
    ring
  have hd := derivRicciTensor_pgmCoordVec α hα x
  dsimp only [cov, e, x] at h hd
  rw [hd.1, hd.2.2.1, h212, pgmR_equatorialPt] at h
  exact hα1 (by linarith)

private lemma exists_coordVec_apply_ne_zero {x : pgmOpen}
    {φ : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    ∃ k : Fin 4, φ (pgmCoordVec k x) ≠ 0 := by
  by_contra h
  push Not at h
  apply hφ
  ext v
  rw [eq_sum_pgmCoordForm_smul x v]
  simp [h]

private lemma pgmBilin0_coord_ne (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) {i j : Fin 4} (hij : i ≠ j) :
    pgmBilin0 α hα x (pgmCoordVec i x) (pgmCoordVec j x) = 0 := by
  rw [pgmBilin0_eq_coord]; fin_cases i <;> fin_cases j <;> simp_all [pgmCoordForm_pgmCoordVec]

private lemma pgmBilin1_coord_ne (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) {i j : Fin 4} (hij : i ≠ j) :
    pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x) = 0 := by
  rw [pgmBilin1_eq_coord]; fin_cases i <;> fin_cases j <;> simp_all [pgmCoordForm_pgmCoordVec]

private lemma kulkarniNomizu_coord_zero_disjoint (x : pgmOpen)
    {p q : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x)}
    (hp : ∀ i j, i ≠ j → p (pgmCoordVec i x) (pgmCoordVec j x) = 0)
    (hq : ∀ i j, i ≠ j → q (pgmCoordVec i x) (pgmCoordVec j x) = 0)
    {a b c d : Fin 4} (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) :
    kulkarniNomizu p q (pgmCoordVec a x) (pgmCoordVec b x)
      (pgmCoordVec c x) (pgmCoordVec d x) = 0 := by
  rcases h with ⟨hac, had⟩ | ⟨hbc, hbd⟩
  · simp only [kulkarniNomizu_apply, hp a d had, hp a c hac, hq a c hac, hq a d had,
      zero_mul, mul_zero, add_zero, sub_self]
  · simp only [kulkarniNomizu_apply, hp b c hbc, hp b d hbd, hq b c hbc, hq b d hbd,
      zero_mul, mul_zero, add_zero, sub_self]

private lemma not_isVenziSpace04_of_pick
    (Z : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (pick : Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hnz : ∀ (x : pgmOpen) (k : Fin 4),
      Z x (pgmCoordVec (pick k).1 x) (pgmCoordVec (pick k).2.1 x)
        (pgmCoordVec (pick k).2.2.1 x) (pgmCoordVec (pick k).2.2.2 x) ≠ 0)
    (hz : ∀ (x : pgmOpen) (k : Fin 4),
      Z x (pgmCoordVec (pick k).2.1 x) (pgmCoordVec k x)
          (pgmCoordVec (pick k).2.2.1 x) (pgmCoordVec (pick k).2.2.2 x) = 0 ∧
        Z x (pgmCoordVec k x) (pgmCoordVec (pick k).1 x)
          (pgmCoordVec (pick k).2.2.1 x) (pgmCoordVec (pick k).2.2.2 x) = 0) :
    ¬ IsVenziSpace04 Z := by
  rw [isVenziSpace04_iff]
  rintro ⟨σ, hV⟩
  rw [isVenziSpace04With_iff] at hV
  rcases hV with ⟨⟨x, hx⟩, hV⟩
  obtain ⟨k, hk⟩ := exists_coordVec_apply_ne_zero hx
  let p := pick k
  let e := fun i ↦ pgmCoordVec i x
  have h0 := hV x (e k) (e p.1) (e p.2.1) (e p.2.2.1) (e p.2.2.2)
  rw [(hz x k).1, (hz x k).2, mul_zero, mul_zero, add_zero, add_zero] at h0
  exact (mul_eq_zero.mp h0).elim hk (hnz x k)

/-- Remark (iii) (`main.tex:670`): for `α² ≠ 1`, PGM spacetime is not a Venzi `C`-space. -/
theorem not_isVenziSpace04_weyl_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ IsVenziSpace04 ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection) := by
  have h1a : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  let pick : Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4
    | 0 => (1, 2, 1, 2) | 1 => (0, 2, 0, 2) | 2 => (0, 1, 0, 1) | 3 => (0, 1, 0, 1)
  refine not_isVenziSpace04_of_pick _ pick (fun x k ↦ ?_) (fun x k ↦ ?_)
  · have hC := weylTensor_pgmCoordVec α hα x
    have hr := pgmR_ne_zero x
    fin_cases k <;> simp only [pick]
    · rw [hC.2.2.2.1]; exact div_ne_zero h1a (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
    · rw [hC.2.1]; exact div_ne_zero (neg_ne_zero.mpr h1a) (by norm_num)
    · rw [hC.1]; exact div_ne_zero h1a (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
        (pow_ne_zero 2 hα))
    · rw [hC.1]; exact div_ne_zero h1a (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
        (pow_ne_zero 2 hα))
  · fin_cases k <;> simp only [pick, weylTensor_pgmMetric_apply, kulkarniNomizu_apply,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec] <;>
      exact ⟨by simp, by simp⟩

/-- Remark (iii) (`main.tex:670`): for `α² ≠ 1`, PGM spacetime is not a Venzi `W`-space. -/
theorem not_isVenziSpace04_concircular_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ IsVenziSpace04
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection) := by
  have h1a : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  let pick : Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4
    | 0 => (1, 2, 1, 2) | 1 => (0, 2, 0, 2) | 2 => (0, 1, 0, 1) | 3 => (0, 1, 0, 1)
  refine not_isVenziSpace04_of_pick _ pick (fun x k ↦ ?_) (fun x k ↦ ?_)
  · have hW := concircularTensor_pgmCoordVec α hα x
    have hr := pgmR_ne_zero x
    fin_cases k <;> simp only [pick]
    · rw [hW.2.2.2.1]; exact div_ne_zero h1a (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
    · rw [hW.2.1]; exact div_ne_zero (neg_ne_zero.mpr h1a) (by norm_num)
    · rw [hW.1]; exact div_ne_zero (neg_ne_zero.mpr h1a)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hα))
    · rw [hW.1]; exact div_ne_zero (neg_ne_zero.mpr h1a)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hα))
  · fin_cases k <;> simp only [pick, concircularTensor_pgmMetric_apply, kulkarniNomizu_apply,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec] <;>
      exact ⟨by simp, by simp⟩

/-- Remark (iii) (`main.tex:670`): for `α² ≠ 1`, PGM spacetime is not a Venzi `K`-space. -/
theorem not_isVenziSpace04_conharmonic_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ IsVenziSpace04
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection) := by
  have h1a : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  let pick : Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4
    | 0 => (1, 2, 1, 2) | 1 => (0, 2, 0, 2) | 2 => (0, 3, 0, 3) | 3 => (0, 2, 0, 2)
  refine not_isVenziSpace04_of_pick _ pick (fun x k ↦ ?_) (fun x k ↦ ?_)
  · have hK := conharmonicTensor_pgmCoordVec α hα x
    have hs := sin_pgmTheta_ne_zero x
    fin_cases k <;> simp only [pick]
    · rw [hK.2.2.2.2.1]; exact div_ne_zero h1a (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
    · rw [hK.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr h1a) (by norm_num)
    · rw [hK.2.2.2.1]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1a) (pow_ne_zero 2 hs))
        (by norm_num)
    · rw [hK.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr h1a) (by norm_num)
  · fin_cases k <;> simp only [pick, conharmonicTensor_pgmMetric, LinearMap.smul_apply,
      smul_eq_mul, kulkarniNomizu_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
      pgmCoordForm_pgmCoordVec] <;> exact ⟨by simp, by simp⟩

/-- Remark (iii) (`main.tex:670`): for `α² ≠ 1`, PGM spacetime is not a Venzi `P`-space. -/
theorem not_isVenziSpace04_projective_pgmMetric {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ IsVenziSpace04
      ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection) := by
  have h1a : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα1.symm
  let pick : Fin 4 → Fin 4 × Fin 4 × Fin 4 × Fin 4
    | 0 => (2, 3, 2, 3) | 1 => (2, 3, 2, 3) | 2 => (0, 3, 3, 0) | 3 => (0, 2, 2, 0)
  refine not_isVenziSpace04_of_pick _ pick (fun x k ↦ ?_) (fun x k ↦ ?_)
  · have hP := projectiveTensor_pgmCoordVec α hα x
    have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
    fin_cases k <;> simp only [pick]
    · rw [hP.2.2.2.2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hr)) h1a) (pow_ne_zero 2 hs)) (by norm_num)
    · rw [hP.2.2.2.2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hr)) h1a) (pow_ne_zero 2 hs)) (by norm_num)
    · rw [hP.2.1]; exact div_ne_zero (mul_ne_zero h1a (pow_ne_zero 2 hs)) (by norm_num)
    · rw [hP.1]; exact div_ne_zero h1a (by norm_num)
  · fin_cases k <;> simp only [pick, projectiveTensor_pgmMetric_apply, pgmBilin0_eq_coord,
      pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec] <;> exact ⟨by simp, by simp⟩

private lemma not_isRecurrentCurvatureTwoForm04_of_eqPt (α : ℝ) (hα : α ≠ 0)
    (Z : (x : pgmOpen) → TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ)
    (hcontra : ∀ σ : TangentSpace 𝓘(ℝ, PgmModel) pgmEquatorialPt →ₗ[ℝ] ℝ,
      (∀ u₁ u₂ u₃ w₁ w₂,
        let cov := (pgmMetric α hα).leviCivitaConnection
        cov.derivFourTensor Z pgmEquatorialPt u₁ u₂ u₃ w₁ w₂ +
          cov.derivFourTensor Z pgmEquatorialPt u₂ u₃ u₁ w₁ w₂ +
          cov.derivFourTensor Z pgmEquatorialPt u₃ u₁ u₂ w₁ w₂ =
          σ u₁ * Z pgmEquatorialPt u₂ u₃ w₁ w₂ +
          σ u₂ * Z pgmEquatorialPt u₃ u₁ w₁ w₂ +
          σ u₃ * Z pgmEquatorialPt u₁ u₂ w₁ w₂) → False) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04 Z := by
  rw [isRecurrentCurvatureTwoForm04_iff]
  rintro ⟨σ, hσ⟩
  rw [isRecurrentCurvatureTwoForm04With_iff] at hσ
  exact hcontra (σ pgmEquatorialPt) fun u₁ u₂ u₃ w₁ w₂ ↦ hσ pgmEquatorialPt u₁ u₂ u₃ w₁ w₂

/-- Remark (vi) (`main.tex:679`): for `α² ≠ 1`, the conharmonic tensor `K` does not have recurrent
curvature `2`-forms. -/
theorem not_isRecurrentCurvatureTwoForm04_conharmonic_pgmMetric {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrentCurvatureTwoForm04_of_eqPt α hα _ fun σ hσ ↦ ?_
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  have h := hσ (e 1) (e 2) (e 3) (e 2) (e 3)
  have h0 (i j : Fin 4) (hij : i ≠ j) := pgmBilin0_coord_ne α hα x hij
  have h1b (i j : Fin 4) (hij : i ≠ j) := pgmBilin1_coord_ne α hα x hij
  have hK0 (i j k l : Fin 4) (hkl : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l)) :
      (pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection x
        (e i) (e j) (e k) (e l) = 0 := by
    simp only [e, conharmonicTensor_pgmMetric, LinearMap.smul_apply, smul_eq_mul,
      kulkarniNomizu_coord_zero_disjoint x h0 h1b hkl, mul_zero]
  have hK23 := (conharmonicTensor_pgmCoordVec α hα x).2.1
  have h123 : (pgmMetric α hα).leviCivitaConnection.derivFourTensor
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection)
      x (e 1) (e 2) (e 3) (e 2) (e 3) = 0 := by
    simp only [e, x, derivFourTensor_conharmonicTensor_pgmMetric_apply, hK23,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero,
      zero_div]
  have h231 : (pgmMetric α hα).leviCivitaConnection.derivFourTensor
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection)
      x (e 2) (e 3) (e 1) (e 2) (e 3) = -(1 - α ^ 2) / 2 := by
    simp only [e, x, derivFourTensor_conharmonicTensor_pgmMetric_apply,
      riemannTensor_pgmMetric_apply, pgmProj1_apply, pgmBilin1_eq_coord, pgmMetric_apply,
      pgmCoordForm_pgmCoordVec, pgmR_equatorialPt, sin_pgmTheta_equatorialPt, Fin.reduceEq,
      ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, map_zero, _root_.zero_apply]
    ring
  have h312 := (derivFourTensor_conharmonicTensor_pgmCoordVec α hα x).2.2.2.2.2.1
  dsimp only [e, x] at h hK0 hK23 h312
  rw [hK23, hK0 3 1 2 3 (by decide), hK0 1 2 2 3 (by decide), h123, h231, h312,
    pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at h
  exact hα1 (by linarith)

/-- Remark (vi) (`main.tex:679`): for `α² ≠ 1`, the concircular tensor `W` does not have recurrent
curvature `2`-forms. -/
theorem not_isRecurrentCurvatureTwoForm04_concircular_pgmMetric {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrentCurvatureTwoForm04_of_eqPt α hα _ fun σ hσ ↦ ?_
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  let cov := (pgmMetric α hα).leviCivitaConnection
  let W := (pgmMetric α hα).concircularTensor cov
  have h0 (i j : Fin 4) (hij : i ≠ j) := pgmBilin0_coord_ne α hα x hij
  have h1b (i j : Fin 4) (hij : i ≠ j) := pgmBilin1_coord_ne α hα x hij
  have hW0 (i j k l : Fin 4) (hkl : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l)) :
      W x (e i) (e j) (e k) (e l) = 0 := by
    simp only [W, cov, e, x, concircularTensor_pgmMetric_apply,
      kulkarniNomizu_coord_zero_disjoint x h1b h1b hkl,
      kulkarniNomizu_coord_zero_disjoint x h0 h0 hkl,
      kulkarniNomizu_coord_zero_disjoint x h0 h1b hkl, mul_zero, sub_self]
  have h1 : σ (e 1) = -2 := by
    have ha := hσ (e 1) (e 0) (e 2) (e 0) (e 2)
    have hW02 := (concircularTensor_pgmCoordVec α hα x).2.1
    have h102 := (derivFourTensor_concircularTensor_pgmCoordVec α hα x).2.1
    have h2 : cov.derivFourTensor W x (e 0) (e 2) (e 1) (e 0) (e 2) = 0 ∧
        cov.derivFourTensor W x (e 2) (e 1) (e 0) (e 0) (e 2) = 0 := by
      refine ⟨?_, ?_⟩ <;>
        simp only [W, cov, e, x, derivFourTensor_concircularTensor_pgmMetric_apply,
          riemannTensor_pgmMetric_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
          ↓reduceIte, zero_smul, add_zero, map_zero, _root_.zero_apply, mul_zero, sub_zero,
          zero_mul, zero_div]
    dsimp only [W, cov, e, x] at ha hW02 h102
    rw [h102, h2.1, h2.2, hW02, hW0 2 1 0 2 (by decide), hW0 1 0 0 2 (by decide),
      pgmR_equatorialPt] at ha
    have hdiff : (1 - α ^ 2) * (σ (e 1) + 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hα1.symm)]
  have hb := hσ (e 1) (e 2) (e 3) (e 2) (e 3)
  have hW23 := (concircularTensor_pgmCoordVec α hα x).2.2.2.2.2
  have h123 := (derivFourTensor_concircularTensor_pgmCoordVec α hα x).2.2.2.2.2.2.2
  have h312 := (derivFourTensor_concircularTensor_pgmCoordVec α hα x).2.2.2.2.2.1
  have h231 : cov.derivFourTensor W x (e 2) (e 3) (e 1) (e 2) (e 3) = -(1 - α ^ 2) := by
    simp only [W, cov, e, x, derivFourTensor_concircularTensor_pgmMetric_apply,
      riemannTensor_pgmMetric_apply, pgmProj1_apply, pgmMetric_apply, pgmCoordForm_pgmCoordVec,
      pgmR_equatorialPt, sin_pgmTheta_equatorialPt, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul,
      add_zero, zero_add, map_zero, _root_.zero_apply]
    ring
  dsimp only [W, cov, e, x] at hb hW23 h123 h312
  rw [h123, h231, h312, hW23, hW0 3 1 2 3 (by decide), hW0 1 2 2 3 (by decide), h1,
    pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at hb
  exact hα1 (by linarith)

/-- Remark (vi) (`main.tex:679`): for `α² ≠ 1`, the projective tensor `P` does not have recurrent
curvature `2`-forms. -/
theorem not_isRecurrentCurvatureTwoForm04_projective_pgmMetric {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRecurrentCurvatureTwoForm04
      ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection) := by
  refine not_isRecurrentCurvatureTwoForm04_of_eqPt α hα _ fun σ hσ ↦ ?_
  let x := pgmEquatorialPt
  let e := fun i ↦ pgmCoordVec i x
  let cov := (pgmMetric α hα).leviCivitaConnection
  let P := (pgmMetric α hα).projectiveTensor cov
  have hP0 (i j k l : Fin 4) (hkl : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l)) :
      P x (e i) (e j) (e k) (e l) = 0 := by
    simp only [P, cov, e, x, projectiveTensor_pgmMetric_apply]
    rcases hkl with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
    · rw [pgmBilin1_coord_ne α hα x hik, pgmBilin1_coord_ne α hα x hil,
        pgmBilin0_coord_ne α hα x hil]; ring
    · rw [pgmBilin1_coord_ne α hα x hjk, pgmBilin1_coord_ne α hα x hjl,
        pgmBilin0_coord_ne α hα x hjl]; ring
  have h1 : σ (e 1) = -1 := by
    have ha := hσ (e 1) (e 0) (e 2) (e 2) (e 0)
    have hP02 := (projectiveTensor_pgmCoordVec α hα x).1
    have hd : cov.derivFourTensor P x (e 1) (e 0) (e 2) (e 2) (e 0) = -2 * (1 - α ^ 2) / 3 ∧
        cov.derivFourTensor P x (e 0) (e 2) (e 1) (e 2) (e 0) = 0 ∧
        cov.derivFourTensor P x (e 2) (e 1) (e 0) (e 2) (e 0) = (1 - α ^ 2) / 3 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [P, cov, e, x, derivFourTensor_projectiveTensor_pgmMetric_apply,
          derivFourTensor_riemannTensor_pgmMetric_apply, derivRicciTensor_pgmMetric_apply,
          riemannTensor_pgmMetric_apply, ricciTensor_pgmMetric_apply, pgmProj1_apply,
          pgmMetric_apply, pgmCoordForm_pgmCoordVec, pgmR_equatorialPt, Fin.reduceEq, ↓reduceIte,
          one_smul, zero_smul, add_zero, map_zero, _root_.zero_apply]
        ring
    dsimp only [P, cov, e, x] at ha hP02
    rw [hd.1, hd.2.1, hd.2.2, hP02, hP0 2 1 2 0 (by decide), hP0 1 0 2 0 (by decide)] at ha
    have hdiff : (1 - α ^ 2) * (σ (e 1) + 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hα1.symm)]
  have hb := hσ (e 1) (e 2) (e 3) (e 2) (e 3)
  have hP23 := (projectiveTensor_pgmCoordVec α hα x).2.2.2.2
  have hd : cov.derivFourTensor P x (e 1) (e 2) (e 3) (e 2) (e 3) = 4 * (1 - α ^ 2) / 3 ∧
      cov.derivFourTensor P x (e 2) (e 3) (e 1) (e 2) (e 3) = -2 * (1 - α ^ 2) / 3 ∧
      cov.derivFourTensor P x (e 3) (e 1) (e 2) (e 2) (e 3) = -(1 - α ^ 2) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [P, cov, e, x, derivFourTensor_projectiveTensor_pgmMetric_apply,
        derivFourTensor_riemannTensor_pgmMetric_apply, derivRicciTensor_pgmMetric_apply,
        riemannTensor_pgmMetric_apply, ricciTensor_pgmMetric_apply, pgmProj1_apply,
        pgmMetric_apply, pgmCoordForm_pgmCoordVec, pgmR_equatorialPt, sin_pgmTheta_equatorialPt,
        Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, map_zero,
        _root_.zero_apply]
      ring
  dsimp only [P, cov, e, x] at hb hP23
  rw [hd.1, hd.2.1, hd.2.2, hP23, hP0 3 1 2 3 (by decide), hP0 1 2 2 3 (by decide), h1,
    pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at hb
  exact hα1 (by linarith)

/-- Remark (`main.tex:660–684`) with Remark (iv) refuted: `(i)` non-recurrence of `R, C, P, W, K`,
`(ii)` `Ric` neither Codazzi nor cyclic parallel, `(iii)` non-Venzi for `C, P, W, K`, `(iv)`
`R · R = f • Q(S, R)` for every `f` (since `R · R = 0` and `Q(S, R) = 0`), `(v)` neither Einstein
nor quasi-Einstein, and `(vi)` non-recurrence of `2`-forms for `K, P, W`. -/
theorem remark_pgmCurvatureProperties {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    (¬ cov.IsRecurrent04 (g.riemannTensor cov) ∧
      ¬ cov.IsRecurrent04 (g.weylTensor cov) ∧
      ¬ cov.IsRecurrent04 (g.projectiveTensor cov) ∧
      ¬ cov.IsRecurrent04 (g.concircularTensor cov) ∧
      ¬ cov.IsRecurrent04 (g.conharmonicTensor cov)) ∧
    (¬ cov.IsCodazziTensor02 (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) ∧
      ¬ cov.IsCyclicParallel02 (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap)) ∧
    (¬ IsVenziSpace04 (g.weylTensor cov) ∧
      ¬ IsVenziSpace04 (g.projectiveTensor cov) ∧
      ¬ IsVenziSpace04 (g.concircularTensor cov) ∧
      ¬ IsVenziSpace04 (g.conharmonicTensor cov)) ∧
    (∀ f : pgmOpen → ℝ, ∀ x : pgmOpen,
      BilinForm.IsPseudosymmetric04 (cov.ricciTensor x) (cov.curvatureTensor x)
        (g.riemannTensor cov x) (f x)) ∧
    (¬ g.IsEinstein ∧ ¬ g.IsQuasiEinstein cov) ∧
    (¬ cov.IsRecurrentCurvatureTwoForm04 (g.conharmonicTensor cov) ∧
      ¬ cov.IsRecurrentCurvatureTwoForm04 (g.projectiveTensor cov) ∧
      ¬ cov.IsRecurrentCurvatureTwoForm04 (g.concircularTensor cov)) :=
  ⟨⟨not_isRecurrent04_riemann_pgmMetric hα hα1, not_isRecurrent04_weyl_pgmMetric hα hα1,
      not_isRecurrent04_projective_pgmMetric hα hα1,
      not_isRecurrent04_concircular_pgmMetric hα hα1,
      not_isRecurrent04_conharmonic_pgmMetric hα hα1⟩,
    ⟨not_isCodazziTensor02_ricci_pgmMetric hα hα1,
      not_isCyclicParallel02_ricci_pgmMetric hα hα1⟩,
    ⟨not_isVenziSpace04_weyl_pgmMetric hα hα1, not_isVenziSpace04_projective_pgmMetric hα hα1,
      not_isVenziSpace04_concircular_pgmMetric hα hα1,
      not_isVenziSpace04_conharmonic_pgmMetric hα hα1⟩,
    isPseudosymmetric04_ricci_curvature_riemann_pgmMetric α hα,
    ⟨not_isEinstein_pgmMetric hα hα1, not_isQuasiEinstein_pgmMetric hα hα1⟩,
    ⟨not_isRecurrentCurvatureTwoForm04_conharmonic_pgmMetric hα hα1,
      not_isRecurrentCurvatureTwoForm04_projective_pgmMetric hα hα1,
      not_isRecurrentCurvatureTwoForm04_concircular_pgmMetric hα hα1⟩⟩

/-- Non-vacuity benchmark at `α = 1 / 2` (`η₀ = √(3 / (32 π))`) and `pgmEquatorialPt`: proves
`IsEin2`, `IsRoterType`, `IsCurvatureSemiSymmetric`, `S₂₂ = 3/4 ≠ 0`, `R₂₃₂₃ = -3/4 ≠ 0`,
`Z¹₀₂₀₃₂₃ = -3/32 ≠ 0`, Remark (iv) (`R · R = f • Q(S, R)` for all `f`), and literal Section 3
refutations (`not_isChakiGeneralizedQuasiEinstein_pgmMetric`,
`not_isCompatibleBilin04_ricci_projective_pgmMetric`, `not_isRecurrent04_weyl_pgmMetric`). -/
theorem pgmCurvature_benchmark_half :
    let α : ℝ := pgmAlpha (Real.sqrt (3 / (32 * Real.pi)))
    let hα : α ≠ 0 := pgmAlpha_ne_zero pgmAlpha_benchmark_half.2.1
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let x := pgmEquatorialPt
    let e := fun i ↦ pgmCoordVec i x
    α = 1 / 2 ∧
      (g.IsEin2 cov ∧ g.IsRoterType cov ∧ cov.IsCurvatureSemiSymmetric) ∧
      (∀ f : pgmOpen → ℝ, ∀ y : pgmOpen, BilinForm.IsPseudosymmetric04 (cov.ricciTensor y)
        (cov.curvatureTensor y) (g.riemannTensor cov y) (f y)) ∧
      (α ^ 2 ≠ 1 →
        (cov.ricciTensor x (e 2) (e 2) = 3 / 4 ∧ cov.ricciTensor x (e 2) (e 2) ≠ 0) ∧
        (g.riemannTensor cov x (e 2) (e 3) (e 2) (e 3) = -(3 / 4) ∧
          g.riemannTensor cov x (e 2) (e 3) (e 2) (e 3) ≠ 0) ∧
        (LinearMap.endoDeriv04 (g.weylEndo cov x (e 0) (e 2)) (g.riemannTensor cov x)
            (e 0) (e 3) (e 2) (e 3) = -(3 / 32) ∧
          LinearMap.endoDeriv04 (g.weylEndo cov x (e 0) (e 2)) (g.riemannTensor cov x)
            (e 0) (e 3) (e 2) (e 3) ≠ 0) ∧
        ¬ g.IsChakiGeneralizedQuasiEinstein cov ∧
        ¬ g.IsCompatibleBilin04 cov.ricciTensor (g.projectiveTensor cov) ∧
        ¬ cov.IsRecurrent04 (g.weylTensor cov)) := by
  intro α hα g cov x e
  have hval : α = 1 / 2 := pgmAlpha_benchmark_half.2.2
  refine ⟨hval, ⟨isEin2_pgmMetric α hα, isRoterType_pgmMetric α hα,
      isCurvatureSemiSymmetric_pgmMetric α hα⟩,
    isPseudosymmetric04_ricci_curvature_riemann_pgmMetric α hα, fun hα1 ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hS : cov.ricciTensor x (e 2) (e 2) = 1 - α ^ 2 := ricciTensor_pgmCoordVec_two_two α hα x
    rw [hS, hval]; norm_num
  · have hR : g.riemannTensor cov x (e 2) (e 3) (e 2) (e 3) =
        -(1 - α ^ 2) * pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2 :=
      riemannTensor_pgmCoordVec_two_three α hα x
    rw [hR, pgmR_equatorialPt, sin_pgmTheta_equatorialPt, hval]; norm_num
  · have hZ : LinearMap.endoDeriv04 (g.weylEndo cov x (e 0) (e 2)) (g.riemannTensor cov x)
        (e 0) (e 3) (e 2) (e 3) = -((-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / 6) :=
      (endoDeriv04_weylEndo_riemann_pgmCoordVec α hα x).1
    rw [hZ, sin_pgmTheta_equatorialPt, hval]; norm_num
  · exact ⟨not_isChakiGeneralizedQuasiEinstein_pgmMetric hα hα1,
      not_isCompatibleBilin04_ricci_projective_pgmMetric hα hα1,
      not_isRecurrent04_weyl_pgmMetric hα hα1⟩

end
end Papers.arxiv_2301_04897
