module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinderExt
public import Papers.arxiv_2312_07312.ScalarFieldCodazziParallelR
public import Papers.arxiv_2312_07312.VacuumHarmonic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Scalar-Field Codazzi Ansatz and Power-Law Weber / Hyperbolic Solutions

Formalization of the `S`-tensor ansatz (`sec:codazzi-S`, `aff_inflation.tex:624-679`) of
*Inflationary scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`),
under standard Lean axioms (the Section 4 strict solution-space hierarchy `eq:solution-spaces` is
formalized in `Papers.arxiv_2312_07312.SolutionHierarchy`).

## Source correspondence

- `aff_inflation.tex`:
  - `eq:codazzi-S-ansatz` (`:629`), `eq:codazzi-S-relation` (`:636`),
    `eq:codazzi-S-compt1` (`:641`), repaired `eq:codazzi-S-compt2` (`:644`).
  - `eq:codazzi-S-phi-power-law` (`:653`), `eq:codazzi-S-phi-power-law-solution` (`:657-663`),
    repaired `eq:codazzi-S-eqn-A` (`:668`), `eq:codazzi-S-A-power-law-solution` (`:674`),
    Weber parabolic cylinder `D_p` solutions (`:677`) for both `C > 0` (`Real.parabolicCylinderD`)
    and `C < 0` (`Complex.weberV`, `Complex.weberU`), and `n = 2` hyperbolic solution
    (`:661, :679`).

## Formalization Notes

- `eq:codazzi-S-compt2` (`aff_inflation.tex:644`) drops `+ 2 κ` on the LHS, and consequently
  `eq:codazzi-S-eqn-A` (`:668`) drops `+ 2 κ S₀`. Disproved globally on `ℝ × S³` (`κ = 1, S₀ = 1`)
  and sharply repaired for arbitrary `κ` (matching verbatim when `κ = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07312

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

private lemma euclidean3_riemannianBundle_ansatz :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
  IsContMDiffRiemannianBundle.of_le le_top

private lemma deriv_comp_affine (f : ℝ → ℝ) (hf : Differentiable ℝ f) (lam t₀ t : ℝ) :
    deriv (fun τ ↦ f (lam * (τ - t₀))) t = lam * deriv f (lam * (t - t₀)) := by
  have hd := (hf (lam * (t - t₀))).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const t₀).const_mul lam)
  exact (hd.congr_deriv (by ring)).deriv

private lemma deriv2_comp_affine (f : ℝ → ℝ) (hf₁ : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f)) (lam t₀ t : ℝ) :
    deriv (deriv (fun τ ↦ f (lam * (τ - t₀)))) t =
      lam ^ 2 * deriv (deriv f) (lam * (t - t₀)) := by
  have h1 : deriv (fun τ ↦ f (lam * (τ - t₀))) = fun τ ↦ lam * deriv f (lam * (τ - t₀)) :=
    funext fun τ ↦ deriv_comp_affine f hf₁ lam t₀ τ
  rw [h1]
  have hd := ((hf₂ (lam * (t - t₀))).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const t₀).const_mul lam)).const_mul lam
  exact (hd.congr_deriv (by ring)).deriv

/-! ### 1. Ansatz for `S`, Compatibility Equations, and Erratum Disproofs -/

section AnsatzCompatibility

/-- Repaired ODE system for the isotropic ansatz `S = isoHomogBilin (-S₀) A`
(`eq:codazzi-S-ansatz`, `eq:codazzi-S-relation`, `eq:codazzi-S-compt1`, repaired
`eq:codazzi-S-compt2`, `aff_inflation.tex:628-645`). -/
def codazziSAnsatzODEs (C κ S₀ : ℝ) (V φ g h A : ℝ → ℝ) (t : ℝ) : Prop :=
  (deriv A t - h t * A t - g t * S₀ = 0) ∧
    (3 * (deriv h t + h t ^ 2) + C * deriv φ t ^ 2 = S₀ * V (φ t)) ∧
    (deriv g t + g t * h t + 2 * κ = A t * V (φ t))

theorem codazziSAnsatzODEs_def :
    codazziSAnsatzODEs = fun C κ S₀ V φ g h A t ↦
      (deriv A t - h t * A t - g t * S₀ = 0) ∧
        (3 * (deriv h t + h t ^ 2) + C * deriv φ t ^ 2 = S₀ * V (φ t)) ∧
        (deriv g t + g t * h t + 2 * κ = A t * V (φ t)) := by rfl

@[simp, grind =]
theorem codazziSAnsatzODEs_iff (C κ S₀ : ℝ) (V φ g h A : ℝ → ℝ) (t : ℝ) :
    codazziSAnsatzODEs C κ S₀ V φ g h A t ↔
      (deriv A t - h t * A t - g t * S₀ = 0) ∧
        (3 * (deriv h t + h t ^ 2) + C * deriv φ t ^ 2 = S₀ * V (φ t)) ∧
        (deriv g t + g t * h t + 2 * κ = A t * V (φ t)) := by rfl

private lemma exists_spatial_nonzero_ansatz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)] [Nonempty S]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ (y : S) (e₂ : TangentSpace I y), inner ℝ e₂ e₂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty S›
  have hpos : 0 < Module.finrank ℝ (TangentSpace I y) := by
    rw [(tangentSpaceCastModel I y).toLinearEquiv.finrank_eq]; omega
  have _ : Nontrivial (TangentSpace I y) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace I y)).mp hpos
  obtain ⟨e₂, he₂⟩ := exists_ne (0 : TangentSpace I y)
  exact ⟨y, e₂, inner_self_ne_zero.mpr he₂⟩

/-- **Differential compatibility equivalence (`codazziSODE_of_codazziSAnsatzODEs`)**:
differentiable solutions of `codazziSAnsatzODEs` on `𝓝 t` satisfy `codazziSODE C κ V φ g h t`
without requiring `V (φ t) ≠ 0`. -/
theorem codazziSODE_of_codazziSAnsatzODEs {C κ S₀ : ℝ} {V φ g h A : ℝ → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V (φ t)) (hφ : DifferentiableAt ℝ φ t)
    (hg : DifferentiableAt ℝ g t) (hg' : DifferentiableAt ℝ (deriv g) t)
    (hh : DifferentiableAt ℝ h t) (hA : DifferentiableAt ℝ A t)
    (hode : ∀ᶠ τ in 𝓝 t, codazziSAnsatzODEs C κ S₀ V φ g h A τ) :
    codazziSODE C κ V φ g h t := by
  have ht := (codazziSAnsatzODEs_iff C κ S₀ V φ g h A t).mp hode.self_of_nhds
  have hev : (fun τ ↦ deriv g τ + g τ * h τ + 2 * κ) =ᶠ[𝓝 t] fun τ ↦ A τ * V (φ τ) :=
    hode.mono fun τ hτ ↦ ((codazziSAnsatzODEs_iff C κ S₀ V φ g h A τ).mp hτ).2.2
  have hd_lhs : HasDerivAt (fun τ ↦ deriv g τ + g τ * h τ + 2 * κ)
      (deriv (deriv g) t + (deriv g t * h t + g t * deriv h t)) t :=
    (hg'.hasDerivAt.fun_add (hg.hasDerivAt.fun_mul hh.hasDerivAt)).add_const (2 * κ)
  have hd_rhs : HasDerivAt (fun τ ↦ A τ * V (φ τ))
      (deriv A t * V (φ t) + A t * (deriv V (φ t) * deriv φ t)) t :=
    hA.hasDerivAt.fun_mul (hV.hasDerivAt.comp t hφ.hasDerivAt)
  have hd_eq : deriv (deriv g) t + (deriv g t * h t + g t * deriv h t) =
      deriv A t * V (φ t) + A t * (deriv V (φ t) * deriv φ t) := by
    simpa only [hd_lhs.deriv, hd_rhs.deriv] using hev.deriv_eq
  rw [codazziSODE_iff]
  linear_combination V (φ t) * g t * ht.2.1 +
    (V (φ t) * h t + deriv V (φ t) * deriv φ t) * ht.2.2 -
    V (φ t) * hd_eq - V (φ t) ^ 2 * ht.1

/-- **Global `S`-ansatz equivalence**: `scalarFieldBilin` equals `isoHomogBilin (fun _ ↦ -S₀) A`
and is Codazzi for `cosmologicalConn 0 g h` iff `codazziSAnsatzODEs` holds for all `t`. -/
theorem isCodazziBilin_scalarFieldBilin_ansatz_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [Nonempty S] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    (hdim : 1 ≤ Module.finrank ℝ E) {C κ S₀ : ℝ} {V φ g h A : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hA : ContDiff ℝ ∞ A) (hV_ne : ∀ t, V (φ t) ≠ 0) :
    scalarFieldBilin (I := I) (S := S) C V φ g h κ =
        isoHomogBilin (I := I) (S := S) (fun _ ↦ -S₀) A ∧
      IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (scalarFieldBilin (I := I) (S := S) C V φ g h κ) ↔
      ∀ t, codazziSAnsatzODEs C κ S₀ V φ g h A t := by
  constructor
  · rintro ⟨hEq, hcod⟩
    have hcod_iso : IsCodazziBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (isoHomogBilin (I := I) (S := S) (fun _ ↦ -S₀) A) := hEq ▸ hcod
    have h1 := (isCodazziBilin_cosmologicalConn_isoHomogBilin_iff (I := I) (S := S)
      hdim contDiff_const hA).mp hcod_iso
    intro t
    obtain ⟨y, e₂, he₂⟩ := exists_spatial_nonzero_ansatz (I := I) (S := S) hdim
    let e₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) :=
      (tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)
    let s₀ : TangentSpace (𝓘(ℝ).prod I) (t, y) := (tangentSpaceProdEquiv (t, y)).symm (0, e₂)
    have h00 := congrArg (fun B ↦ B e₀ e₀) (congrFun hEq (t, y))
    have hii := congrArg (fun B ↦ B s₀ s₀) (congrFun hEq (t, y))
    simp only [scalarFieldBilin_apply, isoHomogBilin_apply, e₀, s₀,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_right, mul_zero, add_zero,
      zero_add, mul_one] at h00 hii
    have hα : scalarFieldAlpha C V φ h t = -S₀ := h00
    have hβ : scalarFieldBeta V φ g h κ t = A t := by
      have hmul : (scalarFieldBeta V φ g h κ t - A t) * inner ℝ e₂ e₂ = 0 := by linarith
      exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ hmul)
    rw [scalarFieldAlpha_apply, div_eq_iff (hV_ne t)] at hα
    rw [scalarFieldBeta_apply, div_eq_iff (hV_ne t)] at hβ
    rw [codazziSAnsatzODEs_iff]
    exact ⟨by linarith [h1 t], by linarith, by linarith⟩
  · intro hode
    have hEq : scalarFieldBilin (I := I) (S := S) C V φ g h κ =
        isoHomogBilin (I := I) (S := S) (fun _ ↦ -S₀) A := by
      funext p; ext u v
      obtain ⟨_, h2, h3⟩ := (codazziSAnsatzODEs_iff C κ S₀ V φ g h A p.1).mp (hode p.1)
      rw [scalarFieldBilin_apply, isoHomogBilin_apply, scalarFieldAlpha_apply,
        scalarFieldBeta_apply,
        show (-3 * (deriv h p.1 + h p.1 ^ 2) - C * deriv φ p.1 ^ 2) / V (φ p.1) = -S₀ by
          rw [div_eq_iff (hV_ne p.1)]; linarith,
        show (deriv g p.1 + g p.1 * h p.1 + 2 * κ) / V (φ p.1) = A p.1 by
          rw [div_eq_iff (hV_ne p.1)]; linarith]
    have hcod_sode : ∀ t, codazziSODE C κ V φ g h t := fun t ↦
      codazziSODE_of_codazziSAnsatzODEs (hV.contDiffAt.differentiableAt (by simp))
        (hφ.contDiffAt.differentiableAt (by simp)) (hg.contDiffAt.differentiableAt (by simp))
        ((hg.deriv' (n := ∞)).contDiffAt.differentiableAt (by simp))
        (hh.contDiffAt.differentiableAt (by simp)) (hA.contDiffAt.differentiableAt (by simp))
        (Filter.Eventually.of_forall hode)
    exact ⟨hEq, (isCodazziBilin_scalarFieldBilin_iff hdim hV hφ hg hh hV_ne).mpr hcod_sode⟩

/-- General residual in printed `eq:codazzi-S-compt2` (`aff_inflation.tex:644`) for any
solution of `codazziSAnsatzODEs`. -/
theorem codazziSCompt2_printed_residual {C κ S₀ : ℝ} {V φ g h A : ℝ → ℝ} {t : ℝ}
    (hode : codazziSAnsatzODEs C κ S₀ V φ g h A t) :
    deriv g t + g t * h t - A t * V (φ t) = -(2 * κ) := by
  linarith [((codazziSAnsatzODEs_iff C κ S₀ V φ g h A t).mp hode).2.2]

/-- General residual in printed `eq:codazzi-S-eqn-A` (`aff_inflation.tex:668`) under constant
`h = h₀` and `codazziSAnsatzODEs` on `𝓝 t`. -/
theorem codazziSEqnA_printed_residual {C κ S₀ h₀ : ℝ} {V φ g A : ℝ → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hg : DifferentiableAt ℝ g t)
    (hode : ∀ᶠ τ in 𝓝 t, codazziSAnsatzODEs C κ S₀ V φ g (fun _ ↦ h₀) A τ) :
    deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) = -(2 * κ * S₀) := by
  have hev : deriv A =ᶠ[𝓝 t] fun τ ↦ h₀ * A τ + g τ * S₀ :=
    hode.mono fun τ hτ ↦ by
      linarith [((codazziSAnsatzODEs_iff C κ S₀ V φ g (fun _ ↦ h₀) A τ).mp hτ).1]
  have hd : HasDerivAt (fun τ ↦ h₀ * A τ + g τ * S₀) (h₀ * deriv A t + deriv g t * S₀) t :=
    (hA.hasDerivAt.const_mul h₀).fun_add (hg.hasDerivAt.mul_const S₀)
  have hd2 : deriv (deriv A) t = h₀ * deriv A t + deriv g t * S₀ := by
    rw [hev.deriv_eq, hd.deriv]
  have ht := (codazziSAnsatzODEs_iff C κ S₀ V φ g (fun _ ↦ h₀) A t).mp hode.self_of_nhds
  linear_combination hd2 + h₀ * ht.1 + S₀ * ht.2.2

/-- **Erratum disproof for `eq:codazzi-S-compt2` (`aff_inflation.tex:644`)**:
on `ℝ × S³` (`κ = 1, S₀ = 1, C = 1, V = 1, φ = id, h = 0, g = 0, A = 2`), all ansatz,
compatibility, `codazziSODE`, and global `IsCodazziBilin` conditions hold, yet printed
`g'(0) + g(0) h(0) = A(0) V(φ(0))` fails (`0 ≠ 2`, residual `-2 κ = -2`). -/
theorem not_codazziSCompt2_printed :
    let S₃ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1;
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩;
    let _ : IsManifold (𝓡 3) ∞ S₃ := IsManifold.of_le (m := ∞) le_top;
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : S₃ ↦ TangentSpace (𝓡 3) y) := IsContMDiffRiemannianBundle.of_le le_top;
    let V : ℝ → ℝ := fun _ ↦ 1; let φ : ℝ → ℝ := id;
    let g : ℝ → ℝ := fun _ ↦ 0; let h : ℝ → ℝ := fun _ ↦ 0; let A : ℝ → ℝ := fun _ ↦ 2;
    (∀ t, codazziSAnsatzODEs 1 1 1 V φ g h A t) ∧
      (∀ t, codazziSODE 1 1 V φ g h t) ∧
      scalarFieldBilin (I := 𝓡 3) (S := S₃) 1 V φ g h 1 =
        isoHomogBilin (I := 𝓡 3) (S := S₃) (fun _ ↦ -1) A ∧
      IsCodazziBilin (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h)
        (scalarFieldBilin (I := 𝓡 3) (S := S₃) 1 V φ g h 1) ∧
      (deriv g 0 + g 0 * h 0 - A 0 * V (φ 0) = -(2 * (1 : ℝ))) ∧
      ¬ (deriv g 0 + g 0 * h 0 = A 0 * V (φ 0)) := by
  intro S₃ _ _ _ V φ g h A
  have _ := sphere3_nonempty
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [sphere3_finrank]; norm_num
  have hode : ∀ t, codazziSAnsatzODEs 1 1 1 V φ g h A t := fun t ↦ by
    rw [codazziSAnsatzODEs_iff]
    simp only [V, φ, g, h, A, deriv_const]
    norm_num
  have hcod_sode : ∀ t, codazziSODE 1 1 V φ g h t := fun t ↦
    codazziSODE_of_codazziSAnsatzODEs (by dsimp only [V]; exact differentiableAt_const (1 : ℝ))
      (by dsimp only [φ]; exact differentiableAt_id)
      (by dsimp only [g]; exact differentiableAt_const (0 : ℝ))
      (by dsimp only [g]; rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
          funext fun _ ↦ deriv_const _ _]; exact differentiableAt_const (0 : ℝ))
      (by dsimp only [h]; exact differentiableAt_const (0 : ℝ))
      (by dsimp only [A]; exact differentiableAt_const (2 : ℝ))
      (Filter.Eventually.of_forall hode)
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_id
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const
  have hA_cd : ContDiff ℝ ∞ A := contDiff_const
  have hmain := (isCodazziBilin_scalarFieldBilin_ansatz_iff (I := 𝓡 3) (S := S₃) hdim
    hV_cd hφ_cd hg_cd hh_cd hA_cd (fun _ ↦ one_ne_zero)).mpr hode
  have hres := codazziSCompt2_printed_residual (hode 0)
  exact ⟨hode, hcod_sode, hmain.1, hmain.2, hres, fun heq ↦ by linarith⟩

/-- **Erratum disproof for `eq:codazzi-S-eqn-A` (`aff_inflation.tex:668`)**:
on the same global `ℝ × S³` witness (`κ = 1, S₀ = 1`), printed
`A''(0) - A(0) (h(0)² + S₀ V(φ(0))) = 0` fails (`-2 ≠ 0`, residual `-2 κ S₀ = -2`). -/
theorem not_codazziSEqnA_printed :
    let S₃ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1;
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩;
    let _ : IsManifold (𝓡 3) ∞ S₃ := IsManifold.of_le (m := ∞) le_top;
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : S₃ ↦ TangentSpace (𝓡 3) y) := IsContMDiffRiemannianBundle.of_le le_top;
    let V : ℝ → ℝ := fun _ ↦ 1; let φ : ℝ → ℝ := id;
    let g : ℝ → ℝ := fun _ ↦ 0; let h : ℝ → ℝ := fun _ ↦ 0; let A : ℝ → ℝ := fun _ ↦ 2;
    (∀ t, codazziSAnsatzODEs 1 1 1 V φ g h A t) ∧
      (∀ t, codazziSODE 1 1 V φ g h t) ∧
      scalarFieldBilin (I := 𝓡 3) (S := S₃) 1 V φ g h 1 =
        isoHomogBilin (I := 𝓡 3) (S := S₃) (fun _ ↦ -1) A ∧
      IsCodazziBilin (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h)
        (scalarFieldBilin (I := 𝓡 3) (S := S₃) 1 V φ g h 1) ∧
      (deriv (deriv A) 0 - A 0 * (h 0 ^ 2 + 1 * V (φ 0)) = -(2 * 1 * 1)) ∧
      ¬ (deriv (deriv A) 0 - A 0 * (h 0 ^ 2 + 1 * V (φ 0)) = 0) := by
  intro S₃ _ _ _ V φ g h A
  obtain ⟨h1, h2, h3, h4, _⟩ := not_codazziSCompt2_printed
  have hres := codazziSEqnA_printed_residual (h₀ := 0) (V := V) (φ := φ) (g := g) (A := A) (t := 0)
    (by dsimp only [A]; exact differentiableAt_const (2 : ℝ))
    (by dsimp only [g]; exact differentiableAt_const (0 : ℝ))
    (Filter.Eventually.of_forall h1)
  exact ⟨h1, h2, h3, h4, hres, fun heq ↦ by linarith⟩

end AnsatzCompatibility

/-! ### 2. Reduced Second-Order ODE for `A(t)` (`eq:codazzi-S-eqn-A`) -/

section ReducedEqnA

/-- **Repaired second-order ODE for `A(t)` (`eq:codazzi-S-eqn-A`, `aff_inflation.tex:668`)**:
under constant `h = h₀` and `codazziSAnsatzODEs` on `𝓝 t`, `A'' - A (h₀² + S₀ V(φ)) + 2 κ S₀ = 0`.
-/
theorem deriv_deriv_A_of_codazziSAnsatzODEs {C κ S₀ h₀ : ℝ} {V φ g A : ℝ → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hg : DifferentiableAt ℝ g t)
    (hode : ∀ᶠ τ in 𝓝 t, codazziSAnsatzODEs C κ S₀ V φ g (fun _ ↦ h₀) A τ) :
    deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0 := by
  linarith [codazziSEqnA_printed_residual hA hg hode]

/-- **Converse reduction from repaired `eq:codazzi-S-eqn-A`**: when `S₀ ≠ 0`, setting
`g τ = (A'(τ) - h₀ A(τ)) / S₀` and `h τ = h₀` recovers `codazziSAnsatzODEs` at `t` from the
repaired `A`-ODE and `compt1`. -/
theorem codazziSAnsatzODEs_of_eqn_A {C κ S₀ h₀ : ℝ} (hS₀ : S₀ ≠ 0) {V φ A : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A t)
    (hodeA : deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0)
    (hcompt1 : 3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t)) :
    codazziSAnsatzODEs C κ S₀ V φ (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) (fun _ ↦ h₀) A t := by
  have hdA : HasDerivAt A (deriv A t) t := (hA.differentiableAt (by simp)).hasDerivAt
  have hdA' : HasDerivAt (deriv A) (deriv (deriv A) t) t :=
    ((hA.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hdg : deriv (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) t =
      (deriv (deriv A) t - h₀ * deriv A t) / S₀ :=
    ((hdA'.fun_sub (hdA.const_mul h₀)).div_const S₀).deriv
  rw [codazziSAnsatzODEs_iff, deriv_const, zero_add, hdg]
  refine ⟨?_, hcompt1, ?_⟩
  · field_simp [hS₀]; ring
  · have hmul : S₀ * ((deriv (deriv A) t - h₀ * deriv A t) / S₀ +
        (deriv A t - h₀ * A t) / S₀ * h₀ + 2 * κ) = S₀ * (A t * V (φ t)) := by
      field_simp [hS₀]; linear_combination hodeA
    exact mul_left_cancel₀ hS₀ hmul

end ReducedEqnA

/-! ### 3. Power-Law Potentials `V(x) = α * x ^ n` (`n = 0, 1, 2`) -/

section PowerLawPotentials

/-- Check of `eq:codazzi-S-phi-power-law` (`aff_inflation.tex:653`) for `V(x) = α xⁿ`, `h = h₀`,
and `C ≠ 0`. -/
theorem codazziSPhiPowerLawODE_iff {α C S₀ h₀ : ℝ} (hC : C ≠ 0) (n : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    3 * (deriv (fun _ : ℝ ↦ h₀) t + h₀ ^ 2) + C * deriv φ t ^ 2 = S₀ * (α * φ t ^ n) ↔
      deriv φ t ^ 2 - (α * S₀ / C) * φ t ^ n + 3 * h₀ ^ 2 / C = 0 := by
  rw [deriv_const, zero_add]
  constructor <;> intro h
  · exact mul_left_cancel₀ hC (by field_simp [hC]; linear_combination h)
  · have hmul := congrArg (C * ·) h
    rw [mul_zero] at hmul; field_simp [hC] at hmul; linarith

/-! #### Case `n = 0` (`aff_inflation.tex:659, 674`) -/

section PowerLawZero

/-- Exact `n = 0` scalar solution (`eq:codazzi-S-phi-power-law-solution`, `aff_inflation.tex:659`):
`φ(t) = φ₀ + s t √((α S₀ - 3 h₀²) / C)`. -/
theorem codazziS_powerLaw_zero_phi {α C S₀ h₀ φ₀ s : ℝ} (hC : C ≠ 0) (hs : s = 1 ∨ s = -1)
    (hrad : 0 ≤ (α * S₀ - 3 * h₀ ^ 2) / C) (t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 0;
    let φ : ℝ → ℝ := fun τ ↦ φ₀ + s * τ * Real.sqrt ((α * S₀ - 3 * h₀ ^ 2) / C);
    3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) ∧
      deriv φ t ^ 2 - (α * S₀ / C) * φ t ^ 0 + 3 * h₀ ^ 2 / C = 0 := by
  intro V φ
  have hd : HasDerivAt φ (s * Real.sqrt ((α * S₀ - 3 * h₀ ^ 2) / C)) t := by
    have h1 := ((hasDerivAt_id' t).const_mul s).mul_const (Real.sqrt ((α * S₀ - 3 * h₀ ^ 2) / C))
    simpa [φ, mul_assoc] using h1.const_add φ₀
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : 3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) := by
    rw [hd.deriv, mul_pow, hs2, one_mul, Real.sq_sqrt hrad]
    dsimp only [V]; rw [pow_zero, mul_one]; field_simp [hC]; ring
  refine ⟨h1, (codazziSPhiPowerLawODE_iff hC 0 φ t).mp ?_⟩
  simpa only [deriv_const, zero_add] using h1

/-- Exact `n = 0` exponential solution for `A(t)` (`eq:codazzi-S-A-power-law-solution`,
`aff_inflation.tex:674`, generalized with the `+ 2 κ S₀ / w²` shift when `κ ≠ 0`). -/
theorem codazziS_powerLaw_zero_A_ode {α C κ S₀ h₀ φ₀ s A₀ A₁ : ℝ}
    (hC : C ≠ 0) (hs : s = 1 ∨ s = -1) (hrad : 0 ≤ (α * S₀ - 3 * h₀ ^ 2) / C)
    (hw : 0 < h₀ ^ 2 + α * S₀) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 0;
    let φ : ℝ → ℝ := fun τ ↦ φ₀ + s * τ * Real.sqrt ((α * S₀ - 3 * h₀ ^ 2) / C);
    let w := Real.sqrt (h₀ ^ 2 + α * S₀);
    let A : ℝ → ℝ := fun τ ↦ A₀ * Real.exp (-τ * w) + A₁ * Real.exp (τ * w) +
      2 * κ * S₀ / w ^ 2;
    ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ A ∧
      (∀ t, deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0) ∧
      (S₀ ≠ 0 → ∀ t, codazziSAnsatzODEs C κ S₀ V φ
        (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) (fun _ ↦ h₀) A t) := by
  intro V φ w A
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).mul contDiff_const)
  have hA_cd : ContDiff ℝ ∞ A :=
    ((contDiff_const.mul (contDiff_id.neg.mul contDiff_const).exp).add
      (contDiff_const.mul (contDiff_id.mul contDiff_const).exp)).add contDiff_const
  have hw_sq : w ^ 2 = h₀ ^ 2 + α * S₀ := Real.sq_sqrt hw.le
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hw
  have hodeA (t : ℝ) : deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0 := by
    have hd1_fn : deriv A = fun τ ↦
        -w * A₀ * Real.exp (-τ * w) + w * A₁ * Real.exp (τ * w) := funext fun τ ↦ by
      have ha1 := ((hasDerivAt_neg τ).mul_const w).exp.const_mul A₀
      have ha2 := ((hasDerivAt_id' τ).mul_const w).exp.const_mul A₁
      change deriv (fun x ↦ A₀ * Real.exp (-x * w) + A₁ * Real.exp (x * w) +
          2 * κ * S₀ / w ^ 2) τ = _
      exact (((ha1.fun_add ha2).add_const (2 * κ * S₀ / w ^ 2)).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv A) t =
        w ^ 2 * A₀ * Real.exp (-t * w) + w ^ 2 * A₁ * Real.exp (t * w) := by
      rw [hd1_fn]
      have ha1 := ((hasDerivAt_neg t).mul_const w).exp.const_mul (-w * A₀)
      have ha2 := ((hasDerivAt_id' t).mul_const w).exp.const_mul (w * A₁)
      exact ((ha1.fun_add ha2).congr_deriv (by ring)).deriv
    rw [hd2, hw_sq]; dsimp only [A, V]; rw [pow_zero, mul_one]
    have hcancel : 2 * κ * S₀ / w ^ 2 * (h₀ ^ 2 + S₀ * α) = 2 * κ * S₀ := by
      rw [mul_comm S₀ α, ← hw_sq]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hw_pos.ne')
    linear_combination -hcancel
  refine ⟨hφ_cd, hA_cd, hodeA, fun hS₀ t ↦ ?_⟩
  exact codazziSAnsatzODEs_of_eqn_A hS₀ (hA_cd.of_le (by simp) |>.contDiffAt) (hodeA t)
    (codazziS_powerLaw_zero_phi hC hs hrad t).1

/-- Exact `κ = 0` specialization matching `eq:codazzi-S-A-power-law-solution`
(`aff_inflation.tex:674`) verbatim. -/
theorem codazziS_powerLaw_zero_kappa_zero_sol {α C S₀ h₀ φ₀ s A₀ A₁ : ℝ}
    (hC : C ≠ 0) (hS₀ : S₀ ≠ 0) (hs : s = 1 ∨ s = -1)
    (hrad : 0 ≤ (α * S₀ - 3 * h₀ ^ 2) / C) (hw : 0 < h₀ ^ 2 + α * S₀) (t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 0;
    let φ : ℝ → ℝ := fun τ ↦ φ₀ + s * τ * Real.sqrt ((α * S₀ - 3 * h₀ ^ 2) / C);
    let A : ℝ → ℝ := fun τ ↦ A₀ * Real.exp (-τ * Real.sqrt (h₀ ^ 2 + α * S₀)) +
      A₁ * Real.exp (τ * Real.sqrt (h₀ ^ 2 + α * S₀));
    codazziSAnsatzODEs C 0 S₀ V φ (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) (fun _ ↦ h₀) A t := by
  simpa using (codazziS_powerLaw_zero_A_ode (α := α) (C := C) (κ := 0) (S₀ := S₀) (h₀ := h₀)
    (φ₀ := φ₀) (s := s) (A₀ := A₀) (A₁ := A₁) hC hs hrad hw).2.2.2 hS₀ t

/-- Global 4D `n = 0` witness on `ℝ × EuclideanSpace ℝ (Fin 3)` (`κ = 0`):
`IsCodazziBilin` holds globally while `¬ IsParallelBilin`. -/
theorem codazziS_powerLaw_zero_4d_euclidean3 :
    let V : ℝ → ℝ := fun x ↦ 1 * x ^ 0; let φ : ℝ → ℝ := fun τ ↦ τ;
    let g : ℝ → ℝ := fun τ ↦ Real.exp τ; let h : ℝ → ℝ := fun _ ↦ 0;
    let A : ℝ → ℝ := fun τ ↦ Real.exp τ;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) (f := 0) (g := g) (h := h)
      contDiff_const Real.contDiff_exp contDiff_const;
    (∀ t, codazziSAnsatzODEs 1 0 1 V φ g h A t) ∧
      scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S := EuclideanSpace ℝ (Fin 3)) 1 V φ g h 0 =
        isoHomogBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S := EuclideanSpace ℝ (Fin 3)) (fun _ ↦ -1) A ∧
      IsCodazziBilin conn (scalarFieldBilin 1 V φ g h 0) ∧
      ¬ IsParallelBilin conn (scalarFieldBilin 1 V φ g h 0) := by
  intro V φ g h A conn _
  have hmain := codazziS_powerLaw_zero_kappa_zero_sol (α := 1) (C := 1) (S₀ := 1) (h₀ := 0)
    (φ₀ := 0) (s := 1) (A₀ := 0) (A₁ := 1) one_ne_zero one_ne_zero (Or.inl rfl)
    (by norm_num) (by norm_num)
  have hφ_eq : (fun τ : ℝ ↦ 0 + 1 * τ * Real.sqrt ((1 * 1 - 3 * 0 ^ 2) / 1)) = φ :=
    funext fun τ ↦ by simp [φ]
  have hA_eq : (fun τ : ℝ ↦ 0 * Real.exp (-τ * Real.sqrt (0 ^ 2 + 1 * 1)) +
      1 * Real.exp (τ * Real.sqrt (0 ^ 2 + 1 * 1))) = A := funext fun τ ↦ by simp [A]
  have hg_eq : (fun τ : ℝ ↦ (deriv A τ - 0 * A τ) / 1) = g :=
    funext fun τ ↦ by simp [A, g, Real.deriv_exp]
  have hode : ∀ t, codazziSAnsatzODEs 1 0 1 V φ g h A t := fun t ↦ by
    rw [← hφ_eq, ← hg_eq, ← hA_eq]; exact hmain t
  let _ := euclidean3_riemannianBundle_ansatz
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_id.pow 0)
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_id
  have hg_cd : ContDiff ℝ ∞ g := Real.contDiff_exp
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const
  have hA_cd : ContDiff ℝ ∞ A := Real.contDiff_exp
  have hcod := (isCodazziBilin_scalarFieldBilin_ansatz_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (S := EuclideanSpace ℝ (Fin 3)) (by rw [euclidean3_finrank]; norm_num)
    hV_cd hφ_cd hg_cd hh_cd hA_cd (fun _ ↦ by dsimp only [V]; simp)).mpr hode
  refine ⟨hode, hcod.1, hcod.2, fun hpar ↦ ?_⟩
  rw [hcod.1] at hpar
  have h0 := ((isParallelBilin_cosmologicalConn_isoHomogBilin_iff
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
    (by rw [euclidean3_finrank]; norm_num) contDiff_const hA_cd).mp hpar 0).2.1
  simp [A, h, Real.deriv_exp] at h0

/-- Global 4D `n = 0` witness on `ℝ × S³` (`κ = 1`):
`IsCodazziBilin` holds globally while `¬ IsParallelBilin`. -/
theorem codazziS_powerLaw_zero_4d_sphere3 :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩;
    let _ : IsManifold (𝓡 3) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsManifold.of_le (m := ∞) le_top;
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le le_top;
    let V : ℝ → ℝ := fun x ↦ 1 * x ^ 0; let φ : ℝ → ℝ := fun τ ↦ τ;
    let g : ℝ → ℝ := fun τ ↦ Real.exp τ; let h : ℝ → ℝ := fun _ ↦ 0;
    let A : ℝ → ℝ := fun τ ↦ Real.exp τ + 2;
    let conn := cosmologicalConn (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      0 g h;
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3)
      (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f := 0) (g := g) (h := h) contDiff_const Real.contDiff_exp contDiff_const;
    (∀ t, codazziSAnsatzODEs 1 1 1 V φ g h A t) ∧
      scalarFieldBilin (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          1 V φ g h 1 =
        isoHomogBilin (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (fun _ ↦ -1) A ∧
      IsCodazziBilin conn (scalarFieldBilin 1 V φ g h 1) ∧
      ¬ IsParallelBilin conn (scalarFieldBilin 1 V φ g h 1) := by
  intro _ _ _ V φ g h A conn _
  have _ := sphere3_nonempty
  have hmain := (codazziS_powerLaw_zero_A_ode (α := 1) (C := 1) (κ := 1) (S₀ := 1) (h₀ := 0)
    (φ₀ := 0) (s := 1) (A₀ := 0) (A₁ := 1) one_ne_zero (Or.inl rfl)
    (by norm_num) (by norm_num)).2.2.2 one_ne_zero
  have hφ_eq : (fun τ : ℝ ↦ 0 + 1 * τ * Real.sqrt ((1 * 1 - 3 * 0 ^ 2) / 1)) = φ :=
    funext fun τ ↦ by simp [φ]
  have hA_eq : (fun τ : ℝ ↦ 0 * Real.exp (-τ * Real.sqrt (0 ^ 2 + 1 * 1)) +
      1 * Real.exp (τ * Real.sqrt (0 ^ 2 + 1 * 1)) +
      2 * 1 * 1 / Real.sqrt (0 ^ 2 + 1 * 1) ^ 2) = A := funext fun τ ↦ by simp [A]
  have hg_eq : (fun τ : ℝ ↦ (deriv A τ - 0 * A τ) / 1) = g := funext fun τ ↦ by
    have hd : deriv A τ = Real.exp τ := by
      simp [A]
    simp [hd, g]
  have hode : ∀ t, codazziSAnsatzODEs 1 1 1 V φ g h A t := fun t ↦ by
    rw [← hφ_eq, ← hg_eq, ← hA_eq]; exact hmain t
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_id.pow 0)
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_id
  have hg_cd : ContDiff ℝ ∞ g := Real.contDiff_exp
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const
  have hA_cd : ContDiff ℝ ∞ A := Real.contDiff_exp.add contDiff_const
  have hcod := (isCodazziBilin_scalarFieldBilin_ansatz_iff (I := 𝓡 3)
    (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (by rw [sphere3_finrank]; norm_num) hV_cd hφ_cd hg_cd hh_cd hA_cd
    (fun _ ↦ by dsimp only [V]; simp)).mpr hode
  refine ⟨hode, hcod.1, hcod.2, fun hpar ↦ ?_⟩
  rw [hcod.1] at hpar
  have h0 := ((isParallelBilin_cosmologicalConn_isoHomogBilin_iff (I := 𝓡 3)
    (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (by rw [sphere3_finrank]; norm_num) contDiff_const hA_cd).mp hpar 0).2.1
  have hd0 : deriv A 0 = 1 := by
    simp [A]
  dsimp only [h] at h0; linarith

end PowerLawZero

/-! #### Case `n = 1` (`aff_inflation.tex:660, 677`) -/

section PowerLawOne

/-- Exact `n = 1` scalar solution (`eq:codazzi-S-phi-power-law-solution`, `aff_inflation.tex:660`):
`φ(t) = 3 h₀² / (α S₀) + (α S₀ / (4 C)) (t - t₀)²`. -/
theorem codazziS_powerLaw_one_phi {α C S₀ h₀ t₀ : ℝ} (hα : α ≠ 0) (hS₀ : S₀ ≠ 0)
    (hC : C ≠ 0) (t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 1;
    let φ : ℝ → ℝ := fun τ ↦ 3 * h₀ ^ 2 / (α * S₀) + (α * S₀ / (4 * C)) * (τ - t₀) ^ 2;
    3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) ∧
      deriv φ t ^ 2 - (α * S₀ / C) * φ t ^ 1 + 3 * h₀ ^ 2 / C = 0 := by
  intro V φ
  have hd : HasDerivAt φ ((α * S₀ / (2 * C)) * (t - t₀)) t := by
    have hp := (((hasDerivAt_id' t).sub_const t₀).pow 2).const_mul (α * S₀ / (4 * C))
    exact (hp.const_add (3 * h₀ ^ 2 / (α * S₀))).congr_deriv (by ring)
  have h1 : 3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) := by
    rw [hd.deriv]; dsimp only [V, φ]; rw [pow_one]
    field_simp [hα, hS₀, hC]; ring
  refine ⟨h1, (codazziSPhiPowerLawODE_iff hC 1 φ t).mp ?_⟩
  simpa only [deriv_const, zero_add] using h1

/-- Reduction of the `n = 1` `A`-ODE under `φ(t) = 3 h₀² / (α S₀) + (α S₀ / (4 C)) (t - t₀)²`. -/
theorem codazziS_powerLaw_one_A_ode_iff {α C κ S₀ h₀ t₀ : ℝ} (hα : α ≠ 0) (hS₀ : S₀ ≠ 0)
    (A : ℝ → ℝ) (t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 1;
    let φ : ℝ → ℝ := fun τ ↦ 3 * h₀ ^ 2 / (α * S₀) + (α * S₀ / (4 * C)) * (τ - t₀) ^ 2;
    (deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0) ↔
      deriv (deriv A) t - (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A t +
        2 * κ * S₀ = 0 := by
  intro V φ
  have hid : h₀ ^ 2 + S₀ * V (φ t) = 4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2 := by
    dsimp only [V, φ]; rw [pow_one]; field_simp [hα, hS₀]; ring
  rw [hid, mul_comm (A t)]

/-- **`n = 1, C > 0` Weber parabolic-cylinder solutions (`Real.parabolicCylinderD`,
`aff_inflation.tex:677`)**: both `D_p(lam (t - t₀))` and `D_p(-lam (t - t₀))` with
`lam = √(|α S₀| / √C)` and `p = -1/2 - 4 h₀² / lam² < 0` are `C^∞`, strictly positive, and
solve the `κ = 0` `A`-ODE and `codazziSAnsatzODEs`. -/
theorem codazziS_powerLaw_one_pos_parabolicCylinder_sol {α C S₀ h₀ t₀ sgn : ℝ}
    (hα : α ≠ 0) (hS₀ : S₀ ≠ 0) (hC : 0 < C) (hsgn : sgn = 1 ∨ sgn = -1) :
    let lam := Real.sqrt (|α * S₀| / Real.sqrt C);
    let p := -1 / 2 - 4 * h₀ ^ 2 / lam ^ 2;
    let V : ℝ → ℝ := fun x ↦ α * x ^ 1;
    let φ : ℝ → ℝ := fun τ ↦ 3 * h₀ ^ 2 / (α * S₀) + (α * S₀ / (4 * C)) * (τ - t₀) ^ 2;
    let A : ℝ → ℝ := fun τ ↦ Real.parabolicCylinderD p (sgn * lam * (τ - t₀));
    p < 0 ∧ ContDiff ℝ ∞ A ∧ (∀ t, 0 < A t) ∧
      (∀ t, deriv (deriv A) t - (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A t = 0) ∧
      (∀ t, codazziSAnsatzODEs C 0 S₀ V φ
        (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) (fun _ ↦ h₀) A t) := by
  intro lam p V φ A
  have hlam_sq : lam ^ 2 = |α * S₀| / Real.sqrt C :=
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hlam_pos : 0 < lam :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (mul_ne_zero hα hS₀)) (Real.sqrt_pos.mpr hC))
  have hp_neg : p < 0 := by
    have hnonneg : 0 ≤ 4 * h₀ ^ 2 / lam ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
    dsimp only [p]; linarith
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hlam4 : lam ^ 4 = (α * S₀) ^ 2 / C := by
    rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, hlam_sq, div_pow, sq_abs, Real.sq_sqrt hC.le]
  have h4C : (α * S₀) ^ 2 / (4 * C) = lam ^ 4 / 4 := by rw [hlam4]; ring
  have hA_cd : ContDiff ℝ ∞ A :=
    (Real.contDiff_parabolicCylinderD hp_neg).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hode (t : ℝ) :
      deriv (deriv A) t - (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A t = 0 := by
    have hA_eq : A = fun τ ↦ Real.parabolicCylinderD p ((sgn * lam) * (τ - t₀)) := rfl
    rw [hA_eq, deriv2_comp_affine _ (Real.differentiable_parabolicCylinderD hp_neg)
      (((Real.contDiff_parabolicCylinderD hp_neg).deriv' (n := ∞)).differentiable (by simp))
      (sgn * lam) t₀ t]
    have hw := Real.parabolicCylinderD_ode hp_neg ((sgn * lam) * (t - t₀))
    have hcoeff : (sgn * lam) ^ 2 *
        (p + 1 / 2 - ((sgn * lam) * (t - t₀)) ^ 2 / 4) =
        -(4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) := by
      rw [h4C, mul_pow, hsgn_sq, one_mul, mul_pow, mul_pow, hsgn_sq, one_mul]
      dsimp only [p]; field_simp [hlam_pos.ne']; ring
    linear_combination (sgn * lam) ^ 2 * hw - A t * hcoeff
  refine ⟨hp_neg, hA_cd, fun t ↦ Real.parabolicCylinderD_pos hp_neg _, hode, fun t ↦ ?_⟩
  refine codazziSAnsatzODEs_of_eqn_A hS₀ (hA_cd.of_le (by simp) |>.contDiffAt) ?_
    (codazziS_powerLaw_one_phi hα hS₀ hC.ne' t).1
  exact (codazziS_powerLaw_one_A_ode_iff (C := C) (κ := 0) (h₀ := h₀) (t₀ := t₀) hα hS₀ A t).mpr
    (by simpa using hode t)

/-- **Uniqueness and basis classification (`n = 1, C > 0`)**: every global `C^2` solution `A` of
the `n = 1, κ = 0` `A`-ODE is uniquely a linear combination of `D_p(lam (t - t₀))` and
`D_p(-lam (t - t₀))`. -/
theorem codazziS_powerLaw_one_pos_parabolicCylinder_classify {α C S₀ h₀ t₀ : ℝ}
    (hα : α ≠ 0) (hS₀ : S₀ ≠ 0) (hC : 0 < C) {A : ℝ → ℝ}
    (hA₁ : Differentiable ℝ A) (hA₂ : Differentiable ℝ (deriv A))
    (hode : ∀ t, deriv (deriv A) t -
      (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A t = 0) :
    let lam := Real.sqrt (|α * S₀| / Real.sqrt C);
    let p := -1 / 2 - 4 * h₀ ^ 2 / lam ^ 2;
    ∃! c : ℝ × ℝ, ∀ t,
      A t = c.1 * Real.parabolicCylinderD p (lam * (t - t₀)) +
        c.2 * Real.parabolicCylinderD p (-(lam * (t - t₀))) := by
  intro lam p
  have hlam_sq : lam ^ 2 = |α * S₀| / Real.sqrt C :=
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hlam_pos : 0 < lam :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (mul_ne_zero hα hS₀)) (Real.sqrt_pos.mpr hC))
  have hp_neg : p < 0 := by
    have hnonneg : 0 ≤ 4 * h₀ ^ 2 / lam ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
    dsimp only [p]; linarith
  have hlam4 : lam ^ 4 = (α * S₀) ^ 2 / C := by
    rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, hlam_sq, div_pow, sq_abs, Real.sq_sqrt hC.le]
  have h4C : (α * S₀) ^ 2 / (4 * C) = lam ^ 4 / 4 := by rw [hlam4]; ring
  let y : ℝ → ℝ := fun z ↦ A (t₀ + z / lam)
  have hy_aff : ∀ z, t₀ + z / lam = (1 / lam) * (z - (-lam * t₀)) := fun z ↦ by
    field_simp [hlam_pos.ne']; ring
  have hy_aff' : y = fun z ↦ A (1 / lam * (z - -lam * t₀)) :=
    funext fun z ↦ by dsimp only [y]; rw [hy_aff z]
  have hy₁ : Differentiable ℝ y := hA₁.comp (differentiable_const _ |>.add
    (differentiable_id.div_const lam))
  have hdy : deriv y = fun z ↦ (1 / lam) * deriv A (t₀ + z / lam) := funext fun z ↦ by
    rw [hy_aff', deriv_comp_affine A hA₁ (1 / lam) (-lam * t₀) z, ← hy_aff z]
  have hy₂ : Differentiable ℝ (deriv y) := by
    rw [hdy]; exact (hA₂.comp (differentiable_const _ |>.add
      (differentiable_id.div_const lam))).const_mul (1 / lam)
  have hy_ode : ∀ z, deriv (deriv y) z + (p + 1 / 2 - z ^ 2 / 4) * y z = 0 := fun z ↦ by
    have hd2y : deriv (deriv y) z = (1 / lam) ^ 2 * deriv (deriv A) (t₀ + z / lam) := by
      rw [hy_aff', deriv2_comp_affine A hA₁ hA₂ (1 / lam) (-lam * t₀) z, ← hy_aff z]
    rw [hd2y]
    have hA_z := hode (t₀ + z / lam)
    have hcoeff : (1 / lam) ^ 2 * (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) *
        (t₀ + z / lam - t₀) ^ 2) = -(p + 1 / 2 - z ^ 2 / 4) := by
      rw [h4C, add_sub_cancel_left, div_pow]; dsimp only [p]
      field_simp [hlam_pos.ne']; ring
    change _ + _ * A (t₀ + z / lam) = 0
    linear_combination (1 / lam) ^ 2 * hA_z + A (t₀ + z / lam) * hcoeff
  obtain ⟨c, hc_ex, hc_uniq⟩ :=
    Real.eq_mul_parabolicCylinderD_add_mul_neg_of_ode hp_neg hy₁ hy₂ hy_ode
  refine ⟨c, fun t ↦ ?_, fun d hd ↦ hc_uniq d fun z ↦ ?_⟩
  · have hz := hc_ex (lam * (t - t₀))
    have ht_eq : t₀ + lam * (t - t₀) / lam = t := by field_simp [hlam_pos.ne']; ring
    simpa only [y, ht_eq] using hz
  · simpa only [y, show lam * (t₀ + z / lam - t₀) = z by field_simp [hlam_pos.ne']; ring]
      using hd (t₀ + z / lam)

/-- **Global 4D `n = 1, C > 0` witness on `ℝ × EuclideanSpace ℝ (Fin 3)`**:
`h₀ = 1, α = 1, S₀ = 1, C = 1, t₀ = 0, κ = 0`, where `φ(t) = 3 + t² / 4 ≥ 3 > 0` everywhere,
`A(t) = D_{-9/2}(t)`, and `scalarFieldBilin` is a global proper Codazzi tensor. -/
theorem codazziS_powerLaw_one_pos_4d_euclidean3 :
    let V : ℝ → ℝ := fun x ↦ 1 * x ^ 1;
    let φ : ℝ → ℝ := fun τ ↦ 3 * 1 ^ 2 / (1 * 1) + (1 * 1 / (4 * 1)) * (τ - 0) ^ 2;
    let A : ℝ → ℝ := fun τ ↦ Real.parabolicCylinderD (-9 / 2) τ;
    let g : ℝ → ℝ := fun τ ↦ (deriv A τ - 1 * A τ) / 1;
    let h : ℝ → ℝ := fun _ ↦ 1;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ g ∧ (∀ t, V (φ t) ≠ 0) ∧
      (∀ t, codazziSAnsatzODEs 1 0 1 V φ g h A t) ∧
      scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S := EuclideanSpace ℝ (Fin 3)) 1 V φ g h 0 =
        isoHomogBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (S := EuclideanSpace ℝ (Fin 3)) (fun _ ↦ -1) A ∧
      IsCodazziBilin conn (scalarFieldBilin 1 V φ g h 0) ∧
      ¬ IsParallelBilin conn (scalarFieldBilin 1 V φ g h 0) := by
  intro V φ A g h conn
  have hmain := codazziS_powerLaw_one_pos_parabolicCylinder_sol
    (α := 1) (C := 1) (S₀ := 1) (h₀ := 1) (t₀ := 0) one_ne_zero one_ne_zero one_pos (Or.inl rfl)
  have hA_eq : (fun τ ↦ Real.parabolicCylinderD
      (-1 / 2 - 4 * (1 : ℝ) ^ 2 / Real.sqrt (|(1 : ℝ) * 1| / Real.sqrt 1) ^ 2)
      (1 * Real.sqrt (|(1 : ℝ) * 1| / Real.sqrt 1) * (τ - 0))) = A := by
    ext τ; dsimp only [A]; congr 1 <;> norm_num
  have hode : ∀ t, codazziSAnsatzODEs 1 0 1 V φ g h A t := fun t ↦ by
    dsimp only [g]; rw [← hA_eq]; exact hmain.2.2.2.2 t
  have hV_ne : ∀ t, V (φ t) ≠ 0 := fun t ↦ by
    dsimp only [V, φ]; rw [pow_one]; positivity
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_id.pow 1)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  have hA_cd : ContDiff ℝ ∞ A := hA_eq ▸ hmain.2.1
  have hg_cd : ContDiff ℝ ∞ g :=
    ((hA_cd.deriv' (n := ∞)).sub (contDiff_const.mul hA_cd)).div_const 1
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const
  let _ := euclidean3_riemannianBundle_ansatz
  have hcod := (isCodazziBilin_scalarFieldBilin_ansatz_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (S := EuclideanSpace ℝ (Fin 3)) (by rw [euclidean3_finrank]; norm_num)
    hV_cd hφ_cd hg_cd hh_cd hA_cd hV_ne).mpr hode
  refine ⟨hφ_cd, hA_cd, hg_cd, hV_ne, hode, hcod.1, hcod.2, fun hpar ↦ ?_⟩
  rw [hcod.1] at hpar
  have hpar' := (isParallelBilin_cosmologicalConn_isoHomogBilin_iff
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
    (by rw [euclidean3_finrank]; norm_num) contDiff_const hA_cd).mp hpar
  have hev : deriv A =ᶠ[𝓝 (2 : ℝ)] fun τ ↦ 2 * A τ :=
    Filter.Eventually.of_forall fun τ ↦ by have hτ := (hpar' τ).2.1; dsimp only [h] at hτ; linarith
  have hd2 : deriv (deriv A) 2 = 2 * deriv A 2 := by
    rw [hev.deriv_eq]; exact ((hA_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.const_mul
      2).deriv
  have h2 := hmain.2.2.2.1 2
  rw [hA_eq] at h2
  have hA2_pos : 0 < A 2 := Real.parabolicCylinderD_pos (by norm_num) 2
  have hd2' : deriv A 2 = 2 * A 2 := by have hτ := (hpar' 2).2.1; dsimp only [h] at hτ; linarith
  rw [hd2, hd2'] at h2; nlinarith

/-! ##### Branch `n = 1, C < 0` (`Complex.weberV`, `Complex.weberU`, `WeberAsymptotics`) -/

private lemma deriv_weberV {α : ℂ} (hα : -1 < α.im) (σ : ℝ) :
    deriv (Complex.weberV σ α) =
      fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) ^ 2) * Complex.weberU σ α s :=
  funext fun s ↦ (Complex.hasDerivAt_weberV hα σ s).deriv

private lemma deriv_weberU {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    deriv (Complex.weberU σ α) =
      fun s : ℝ ↦ -(2 * α) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Complex.weberV σ α s :=
  funext fun s ↦ (Complex.hasDerivAt_weberU hα hσ s).deriv

private lemma contDiff_nat_weberVU (n : ℕ) {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContDiff ℝ n (Complex.weberV σ α) ∧ ContDiff ℝ n (Complex.weberU σ α) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
        (Complex.hasDerivAt_weberV hα σ s).differentiableAt.continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
        (Complex.hasDerivAt_weberU hα hσ s).differentiableAt.continuousAt)⟩
  | succ n ih =>
    have hexp1 : ContDiff ℝ n (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) ^ 2)) :=
      (Complex.contDiff_exp.comp (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff).pow 2))).of_le le_top
    have hexp2 : ContDiff ℝ n (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) ^ 2)) :=
      (Complex.contDiff_exp.comp (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff).pow 2))).of_le le_top
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (Complex.hasDerivAt_weberV hα σ s).differentiableAt, by simp, ?_⟩
      rw [deriv_weberV hα σ]; exact hexp1.mul ih.2
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (Complex.hasDerivAt_weberU hα hσ s).differentiableAt, by simp, ?_⟩
      rw [deriv_weberU hα hσ]; exact (contDiff_const.mul hexp2).mul ih.1

/-- Global `C^∞` smoothness of `Complex.weberV σ α` and `Complex.weberU σ α` (`-1 < α.im`,
`σ² = 1`). -/
theorem contDiff_weberV_and_weberU {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContDiff ℝ ∞ (Complex.weberV σ α) ∧ ContDiff ℝ ∞ (Complex.weberU σ α) :=
  ⟨contDiff_infty.mpr fun n ↦ (contDiff_nat_weberVU n hα hσ).1,
   contDiff_infty.mpr fun n ↦ (contDiff_nat_weberVU n hα hσ).2⟩

private lemma weber_gauge_deriv2 {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ^ 2 = 1) (s : ℝ) :
    let W : ℝ → ℂ := fun x ↦
      Complex.exp (-Complex.I * (x : ℂ) ^ 2 / 2) * Complex.weberV σ α x;
    deriv (deriv W) s = (-Complex.I - (s : ℂ) ^ 2 - 2 * α) * W s := by
  intro W
  have hx : ∀ x : ℝ, HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 x := fun x ↦ Complex.ofRealCLM.hasDerivAt
  have hexp_d (c : ℂ) (x : ℝ) : HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ) ^ 2 / 2))
      (c * (x : ℂ) * Complex.exp (c * (x : ℂ) ^ 2 / 2)) x := by
    have hp : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ) ^ 2 / 2) (c * (x : ℂ)) x :=
      ((((hx x).pow 2).const_mul c).div_const 2).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp _).comp x hp).congr_deriv (by ring)
  have hW_d (x : ℝ) : HasDerivAt W (-Complex.I * (x : ℂ) * W x +
      Complex.exp (Complex.I * (x : ℂ) ^ 2 / 2) * Complex.weberU σ α x) x := by
    refine ((hexp_d (-Complex.I) x).mul (Complex.hasDerivAt_weberV hα σ x)).congr_deriv ?_
    have hexp_m : Complex.exp (-Complex.I * (x : ℂ) ^ 2 / 2) *
        Complex.exp (Complex.I * (x : ℂ) ^ 2) = Complex.exp (Complex.I * (x : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp only [W]
    linear_combination Complex.weberU σ α x * hexp_m
  have hdW : deriv W = fun x : ℝ ↦ -Complex.I * (x : ℂ) * W x +
      Complex.exp (Complex.I * (x : ℂ) ^ 2 / 2) * Complex.weberU σ α x :=
    funext fun x ↦ (hW_d x).deriv
  have hW'_d : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ) * W x +
      Complex.exp (Complex.I * (x : ℂ) ^ 2 / 2) * Complex.weberU σ α x)
      ((-Complex.I * W s + -Complex.I * (s : ℂ) * (-Complex.I * (s : ℂ) * W s +
        Complex.exp (Complex.I * (s : ℂ) ^ 2 / 2) * Complex.weberU σ α s)) +
        (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s : ℂ) ^ 2 / 2) *
          Complex.weberU σ α s + Complex.exp (Complex.I * (s : ℂ) ^ 2 / 2) *
          (-(2 * α) * Complex.exp (-Complex.I * (s : ℂ) ^ 2) * Complex.weberV σ α s))) s := by
    have ht1 := ((hx s).const_mul (-Complex.I)).mul (hW_d s)
    have ht2 := (hexp_d Complex.I s).mul (Complex.hasDerivAt_weberU hα hσ s)
    exact (ht1.add ht2).congr_deriv (by ring)
  rw [hdW, hW'_d.deriv]
  have hexp_m2 : Complex.exp (Complex.I * (s : ℂ) ^ 2 / 2) *
      Complex.exp (-Complex.I * (s : ℂ) ^ 2) = Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  dsimp only [W]
  linear_combination -(2 * α) * Complex.weberV σ α s * hexp_m2 +
    (s : ℂ) ^ 2 * Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2) * Complex.weberV σ α s *
      Complex.I_sq

/-- Exact closed form and nonvanishing of `Complex.weberV σ α 0` (`= Complex.weberH σ α 0`)
for `-1 < α.im`, proved via `Complex.integral_Ioi_cpow_mul_exp_neg_mul` and
`Complex.Gamma_ne_zero_of_re_pos`. -/
theorem weberV_zero_ne_zero {α : ℂ} (hα : -1 < α.im) (σ : ℝ) :
    Complex.weberV σ α 0 =
      (1 / 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (-((1 - Complex.I * α) / 2)) *
        Complex.Gamma ((1 - Complex.I * α) / 2) ∧
      Complex.weberV σ α 0 ≠ 0 := by
  let a : ℂ := (1 - Complex.I * α) / 2
  have ha_re : 0 < a.re := by
    dsimp only [a]
    rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]
    linarith
  have hG := Complex.integral_Ioi_cpow_mul_exp_neg_mul (z := a) (c := (1 / 2 : ℝ))
    ha_re (by norm_num)
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ (u : ℂ) ^ (a - 1) * Complex.exp (-((1 / 2 : ℝ) : ℂ) * (u : ℂ)))
    (p := 2) (by norm_num)
  have hlhs : Complex.weberV σ α 0 =
      (1 / 2 : ℂ) * ∫ t : ℝ in Set.Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
        ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (a - 1) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.weberV_zero, Complex.weberH_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    have hsq : (t ^ (2 : ℝ) : ℝ) = t ^ 2 := Real.rpow_two t
    have ht2 : ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 := by push_cast; ring
    have hcp : ((t ^ 2 : ℝ) : ℂ) ^ (a - 1) = (t : ℂ) ^ (-1 - Complex.I * α) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ht.ne')),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
        ← Complex.ofReal_log (sq_nonneg t), ← Complex.ofReal_log ht.le, Real.log_pow]
      push_cast; congr 1; dsimp only [a]; ring
    have hpow : (t : ℂ) * (t : ℂ) ^ (-1 - Complex.I * α) = (t : ℂ) ^ (-Complex.I * α) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1; ring
    rw [hsq, hcp, ht2]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.real_smul,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    push_cast
    calc (t : ℂ) ^ (-Complex.I * α) * Complex.exp (-((t : ℂ) ^ 2 / 2))
        = (1 / 2 : ℂ) * ((2 : ℂ) * ((t : ℂ) * (t : ℂ) ^ (-1 - Complex.I * α)) *
            Complex.exp (-((1 / 2 : ℂ) * (t : ℂ) ^ 2))) := by
          rw [hpow]; ring_nf
      _ = (1 / 2 : ℂ) * ((2 : ℂ) * (t : ℂ) * (t : ℂ) ^ (-1 - Complex.I * α) *
            Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2)) := by
          rw [← mul_assoc (2 : ℂ), neg_mul]
  have hval : Complex.weberV σ α 0 =
      (1 / 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (-a) * Complex.Gamma a := by
    rw [hlhs, show (∫ t : ℝ in Set.Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
        ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (a - 1) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ))) =
        ∫ u : ℝ in Set.Ioi 0, (u : ℂ) ^ (a - 1) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * (u : ℂ)) from by
      simpa only [smul_mul_assoc] using hcomp, hG]; ring
  have hcp_ne : ((1 / 2 : ℝ) : ℂ) ^ (-a) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  exact ⟨hval, by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hcp_ne) (Complex.Gamma_ne_zero_of_re_pos ha_re)⟩

/-- Nonvanishing of `Complex.weberU σ α 0` for `-1 < α.im` and `σ ≠ 0`, via
`Complex.weberU_zero_eq` and `Complex.Gamma_ne_zero_of_re_pos`. -/
theorem weberU_zero_ne_zero {α : ℂ} (hα : -1 < α.im) {σ : ℝ} (hσ : σ ≠ 0) :
    Complex.weberU σ α 0 ≠ 0 := by
  rw [Complex.weberU_zero_eq hα σ]
  have hre : 0 < (1 - Complex.I * α / 2).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.I_re, Complex.I_im]; linarith
  have h1m : (1 - Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h2cp : (2 : ℂ) ^ (-Complex.I * α / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) h1m) h2cp)
    (Complex.Gamma_ne_zero_of_re_pos hre)

/-- **`n = 1, C < 0` Weber solutions (`WeberAsymptotics`)**: both `.re` and `.im` of
`exp(-i μ² (t - t₀)² / 2) * Complex.weberV σ α_w (μ (t - t₀))` (`μ = √(|α S₀| / (2 √(-C)))`,
`α_w = -2 h₀² / μ² - i / 2`, `σ² = 1`) are `C^∞` and solve the `κ = 0` `A`-ODE and
`codazziSAnsatzODEs` globally on `ℝ`. -/
theorem codazziS_powerLaw_one_neg_weber_sol {α C S₀ h₀ t₀ σ : ℝ}
    (hα : α ≠ 0) (hS₀ : S₀ ≠ 0) (hC : C < 0) (hσ : σ ^ 2 = 1) :
    let μ := Real.sqrt (|α * S₀| / (2 * Real.sqrt (-C)));
    let α_w : ℂ := ((-2 * h₀ ^ 2 / μ ^ 2 : ℝ) : ℂ) - Complex.I / 2;
    let V : ℝ → ℝ := fun x ↦ α * x ^ 1;
    let φ : ℝ → ℝ := fun τ ↦ 3 * h₀ ^ 2 / (α * S₀) + (α * S₀ / (4 * C)) * (τ - t₀) ^ 2;
    let W : ℝ → ℂ := fun τ ↦
      Complex.exp (-Complex.I * (μ * (τ - t₀) : ℂ) ^ 2 / 2) *
        Complex.weberV σ α_w (μ * (τ - t₀));
    let A_re : ℝ → ℝ := fun τ ↦ (W τ).re;
    let A_im : ℝ → ℝ := fun τ ↦ (W τ).im;
    0 < μ ∧ -1 < α_w.im ∧ ContDiff ℝ ∞ A_re ∧ ContDiff ℝ ∞ A_im ∧
      (∀ t, deriv (deriv A_re) t = (4 * h₀ ^ 2 - μ ^ 4 * (t - t₀) ^ 2) * A_re t ∧
        deriv (deriv A_im) t = (4 * h₀ ^ 2 - μ ^ 4 * (t - t₀) ^ 2) * A_im t) ∧
      (∀ t, deriv (deriv A_re) t - (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) *
          A_re t = 0 ∧
        deriv (deriv A_im) t - (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) *
          A_im t = 0) ∧
      (∀ t, codazziSAnsatzODEs C 0 S₀ V φ
          (fun τ ↦ (deriv A_re τ - h₀ * A_re τ) / S₀) (fun _ ↦ h₀) A_re t ∧
        codazziSAnsatzODEs C 0 S₀ V φ
          (fun τ ↦ (deriv A_im τ - h₀ * A_im τ) / S₀) (fun _ ↦ h₀) A_im t) := by
  intro μ α_w V φ W A_re A_im
  have hμ_sq : μ ^ 2 = |α * S₀| / (2 * Real.sqrt (-C)) :=
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (by positivity))
  have hμ_pos : 0 < μ :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (mul_ne_zero hα hS₀))
      (mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hC))))
  have hμ4 : μ ^ 4 = -((α * S₀) ^ 2 / (4 * C)) := by
    rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ_sq, div_pow, sq_abs,
      show (2 * Real.sqrt (-C)) ^ 2 = 4 * (-C) by
        rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hC).le]; ring]
    field_simp [hC.ne]
  have hαw_im : -1 < α_w.im := by
    have him : α_w.im = -(1 / 2) := by
      dsimp only [α_w]
      rw [Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im, Complex.I_im]; ring
    linarith
  let W0 : ℝ → ℂ := fun s ↦
    Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2) * Complex.weberV σ α_w s
  have hW_eq : W = fun τ ↦ W0 (μ * (τ - t₀)) := funext fun τ ↦ by dsimp only [W, W0]; push_cast; rfl
  have hV_cd := (contDiff_weberV_and_weberU hαw_im hσ).1
  have hW0_cd : ContDiff ℝ ∞ W0 :=
    (Complex.contDiff_exp.comp ((contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2)).div_const
      2)).mul hV_cd
  have hW_cd : ContDiff ℝ ∞ W := by
    rw [hW_eq]; exact hW0_cd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hAre_cd : ContDiff ℝ ∞ A_re := Complex.reCLM.contDiff.comp hW_cd
  have hAim_cd : ContDiff ℝ ∞ A_im := Complex.imCLM.contDiff.comp hW_cd
  have hW0_re_cd : ContDiff ℝ ∞ (fun s ↦ (W0 s).re) := Complex.reCLM.contDiff.comp hW0_cd
  have hW0_im_cd : ContDiff ℝ ∞ (fun s ↦ (W0 s).im) := Complex.imCLM.contDiff.comp hW0_cd
  have hW0_diff : Differentiable ℝ W0 := hW0_cd.differentiable (by simp)
  have hW0'_diff : Differentiable ℝ (deriv W0) := (hW0_cd.deriv' (n := ∞)).differentiable (by simp)
  have hW0_ode (s : ℝ) :
      deriv (deriv W0) s = (((4 * h₀ ^ 2 / μ ^ 2 - s ^ 2 : ℝ) : ℂ)) * W0 s := by
    rw [weber_gauge_deriv2 hαw_im hσ s]; congr 1
    dsimp only [α_w]; push_cast; ring
  have hre_d (f : ℝ → ℂ) (hf : Differentiable ℝ f) (s : ℝ) :
      deriv (fun x ↦ (f x).re) s = (deriv f s).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hf s).hasDerivAt).deriv
  have him_d (f : ℝ → ℂ) (hf : Differentiable ℝ f) (s : ℝ) :
      deriv (fun x ↦ (f x).im) s = (deriv f s).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hf s).hasDerivAt).deriv
  have hW0_re_ode (s : ℝ) :
      deriv (deriv (fun x ↦ (W0 x).re)) s = (4 * h₀ ^ 2 / μ ^ 2 - s ^ 2) * (W0 s).re := by
    rw [show deriv (fun x ↦ (W0 x).re) = fun x ↦ (deriv W0 x).re from
      funext (hre_d W0 hW0_diff), hre_d (deriv W0) hW0'_diff s, hW0_ode s,
      Complex.re_ofReal_mul]
  have hW0_im_ode (s : ℝ) :
      deriv (deriv (fun x ↦ (W0 x).im)) s = (4 * h₀ ^ 2 / μ ^ 2 - s ^ 2) * (W0 s).im := by
    rw [show deriv (fun x ↦ (W0 x).im) = fun x ↦ (deriv W0 x).im from
      funext (him_d W0 hW0_diff), him_d (deriv W0) hW0'_diff s, hW0_ode s,
      Complex.im_ofReal_mul]
  have hode_re (t : ℝ) : deriv (deriv A_re) t = (4 * h₀ ^ 2 - μ ^ 4 * (t - t₀) ^ 2) * A_re t := by
    have hA_eq : A_re = fun τ ↦ (W0 (μ * (τ - t₀))).re := funext fun τ ↦ by
      dsimp only [A_re]; rw [hW_eq]
    rw [hA_eq, deriv2_comp_affine (fun x ↦ (W0 x).re)
      (hW0_re_cd.differentiable (by simp)) ((hW0_re_cd.deriv' (n := ∞)).differentiable (by simp))
      μ t₀ t, hW0_re_ode (μ * (t - t₀))]
    field_simp [hμ_pos.ne']
  have hode_im (t : ℝ) : deriv (deriv A_im) t = (4 * h₀ ^ 2 - μ ^ 4 * (t - t₀) ^ 2) * A_im t := by
    have hA_eq : A_im = fun τ ↦ (W0 (μ * (τ - t₀))).im := funext fun τ ↦ by
      dsimp only [A_im]; rw [hW_eq]
    rw [hA_eq, deriv2_comp_affine (fun x ↦ (W0 x).im)
      (hW0_im_cd.differentiable (by simp)) ((hW0_im_cd.deriv' (n := ∞)).differentiable (by simp))
      μ t₀ t, hW0_im_ode (μ * (t - t₀))]
    field_simp [hμ_pos.ne']
  have hode2_re (t : ℝ) : deriv (deriv A_re) t -
      (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A_re t = 0 := by
    rw [hode_re t, hμ4]; ring
  have hode2_im (t : ℝ) : deriv (deriv A_im) t -
      (4 * h₀ ^ 2 + (α * S₀) ^ 2 / (4 * C) * (t - t₀) ^ 2) * A_im t = 0 := by
    rw [hode_im t, hμ4]; ring
  refine ⟨hμ_pos, hαw_im, hAre_cd, hAim_cd, fun t ↦ ⟨hode_re t, hode_im t⟩,
    fun t ↦ ⟨hode2_re t, hode2_im t⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · exact codazziSAnsatzODEs_of_eqn_A hS₀ (hAre_cd.of_le (by simp) |>.contDiffAt)
      ((codazziS_powerLaw_one_A_ode_iff (C := C) (κ := 0) (h₀ := h₀) (t₀ := t₀) hα hS₀ A_re t).mpr
        (by simpa using hode2_re t)) (codazziS_powerLaw_one_phi hα hS₀ hC.ne t).1
  · exact codazziSAnsatzODEs_of_eqn_A hS₀ (hAim_cd.of_le (by simp) |>.contDiffAt)
      ((codazziS_powerLaw_one_A_ode_iff (C := C) (κ := 0) (h₀ := h₀) (t₀ := t₀) hα hS₀ A_im t).mpr
        (by simpa using hode2_im t)) (codazziS_powerLaw_one_phi hα hS₀ hC.ne t).1

/-- **Nontriviality at `t = t₀` (`n = 1, C < 0`)**: at `t = t₀`, `W(t₀) = weberV 1 α_w 0 ≠ 0`
(so `.re ≠ 0 ∨ .im ≠ 0`) and `weberU 1 α_w 0 ≠ 0`. -/
theorem codazziS_powerLaw_one_neg_nontrivial_at_t0 (h₀ : ℝ) {α C S₀ : ℝ}
    (hα : α ≠ 0) (hS₀ : S₀ ≠ 0) (hC : C < 0) :
    let μ := Real.sqrt (|α * S₀| / (2 * Real.sqrt (-C)));
    let α_w : ℂ := ((-2 * h₀ ^ 2 / μ ^ 2 : ℝ) : ℂ) - Complex.I / 2;
    ((Complex.weberV 1 α_w 0).re ≠ 0 ∨ (Complex.weberV 1 α_w 0).im ≠ 0) ∧
      Complex.weberU 1 α_w 0 ≠ 0 := by
  intro μ α_w
  have hαw_im : -1 < α_w.im := (codazziS_powerLaw_one_neg_weber_sol (h₀ := h₀) (t₀ := 0) (σ := 1)
    hα hS₀ hC (by norm_num)).2.1
  have hV_ne := (weberV_zero_ne_zero hαw_im 1).2
  refine ⟨?_, weberU_zero_ne_zero hαw_im one_ne_zero⟩
  by_contra hboth; push Not at hboth
  exact hV_ne (Complex.ext hboth.1 hboth.2)

/-- **Smooth-neighborhood 4D `n = 1, C < 0` witness on `ℝ × EuclideanSpace ℝ (Fin 3)`**:
using `ContDiffBump 0` on `φ(t) = 3 - t² / 4` (`h₀ = α = S₀ = 1, C = -1, t₀ = 0, κ = 0`),
`V ∘ φ` never vanishes globally, `codazziSAnsatzODEs` and `codazziSODE` and the Codazzi tensor
equation hold on `|p.1| < 1 / 4`, `scalarFieldBilin (0, y) ≠ 0`, and `¬ IsParallelBilin`. -/
theorem codazziS_powerLaw_one_neg_4d_euclidean3_witness :
    let V : ℝ → ℝ := fun x ↦ 1 * x ^ 1;
    let μ := Real.sqrt (|(1 : ℝ) * 1| / (2 * Real.sqrt (-(-1 : ℝ))));
    let α_w : ℂ := ((-2 * (1 : ℝ) ^ 2 / μ ^ 2 : ℝ) : ℂ) - Complex.I / 2;
    let W : ℝ → ℂ := fun τ ↦
      Complex.exp (-Complex.I * (μ * τ : ℂ) ^ 2 / 2) * Complex.weberV 1 α_w (μ * τ);
    let A : ℝ → ℝ := if (Complex.weberV 1 α_w 0).re ≠ 0 then fun τ ↦ (W τ).re
      else fun τ ↦ (W τ).im;
    let g : ℝ → ℝ := fun τ ↦ (deriv A τ - 1 * A τ) / 1;
    let h : ℝ → ℝ := fun _ ↦ 1;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    ∃ (φ : ℝ → ℝ) (_hφ : ContDiff ℝ ∞ φ),
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ g ∧ (∀ t, V (φ t) ≠ 0) ∧
      (∀ t, |t| < 1 / 4 → φ t = 3 - t ^ 2 / 4 ∧ codazziSAnsatzODEs (-1) 0 1 V φ g h A t ∧
        codazziSODE (-1) 0 V φ g h t) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 3), |p.1| < 1 / 4 →
        scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (-1) V φ g h 0 p =
          isoHomogBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (fun _ ↦ -1) A p) ∧
      (∀ (p : ℝ × EuclideanSpace ℝ (Fin 3)), |p.1| < 1 / 4 → ∀ u v w,
        conn.derivBilinearTensor (scalarFieldBilin (-1) V φ g h 0) p v w u =
          conn.derivBilinearTensor (scalarFieldBilin (-1) V φ g h 0) p v u w) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (-1) V φ g h 0 ((0 : ℝ), y) ≠ 0) ∧
      ¬ IsParallelBilin conn (scalarFieldBilin (-1) V φ g h 0) := by
  intro V μ α_w W A g h conn
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ_raw : ℝ → ℝ := fun τ ↦ 3 * 1 ^ 2 / (1 * 1) + (1 * 1 / (4 * (-1))) * (τ - 0) ^ 2
  let φ : ℝ → ℝ := fun t ↦ 3 - (b t * t) ^ 2 / 4
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.sub (((b.contDiff.mul contDiff_id).pow 2).div_const 4)
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_id.pow 1)
  have hbt_lt (t : ℝ) : |b t * t| < 1 / 2 := by
    by_cases ht : |t| < 1 / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc b t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg t)
        _ < 1 / 2 := by linarith
    · rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_not_gt ht), zero_mul,
        abs_zero]; norm_num
  have hφ_pos (t : ℝ) : 0 < φ t := by
    have hsq : (b t * t) ^ 2 < 1 / 4 := by
      have h1 : |b t * t| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (b t * t), hbt_lt t]) (hbt_lt t)
      rw [sq_abs] at h1; linarith
    dsimp only [φ]; linarith
  have hV_ne (t : ℝ) : V (φ t) ≠ 0 := by dsimp only [V]; rw [pow_one, one_mul]; exact (hφ_pos t).ne'
  have hweber := codazziS_powerLaw_one_neg_weber_sol (h₀ := 1) (t₀ := 0) (σ := 1)
    one_ne_zero one_ne_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num)
  have hnt := codazziS_powerLaw_one_neg_nontrivial_at_t0 1 one_ne_zero one_ne_zero
    (by norm_num : (-1 : ℝ) < 0)
  have hW_eq : (fun τ : ℝ ↦ Complex.exp (-Complex.I * (μ * (τ - 0) : ℂ) ^ 2 / 2) *
      Complex.weberV 1 α_w (μ * (τ - 0))) = W := funext fun τ ↦ by dsimp only [W]; simp
  have hA_cd : ContDiff ℝ ∞ A := by
    dsimp only [A]; split_ifs
    · exact hW_eq ▸ hweber.2.2.1
    · exact hW_eq ▸ hweber.2.2.2.1
  have hg_cd : ContDiff ℝ ∞ g :=
    ((hA_cd.deriv' (n := ∞)).sub (contDiff_const.mul hA_cd)).div_const 1
  have hA_ode (t : ℝ) : deriv (deriv A) t = (4 * 1 ^ 2 - μ ^ 4 * t ^ 2) * A t := by
    dsimp only [A]; split_ifs with hre
    · have h1 := (hweber.2.2.2.2.1 t).1
      dsimp only [W, μ, α_w] at ⊢; simp only [sub_zero, Complex.ofReal_zero] at h1 ⊢; exact h1
    · have h2 := (hweber.2.2.2.2.1 t).2
      dsimp only [W, μ, α_w] at ⊢; simp only [sub_zero, Complex.ofReal_zero] at h2 ⊢; exact h2
  have hA_ansatz (t : ℝ) : codazziSAnsatzODEs (-1) 0 1 V φ_raw g h A t := by
    dsimp only [A]; split_ifs with hre
    · have h1 := (hweber.2.2.2.2.2.2 t).1
      have hA_eq : A = fun τ ↦ (W τ).re := by dsimp only [A]; split_ifs; rfl
      dsimp only [g]; rw [hA_eq]
      dsimp only [W, μ, α_w, h, V, φ_raw] at ⊢
      simp only [sub_zero, Complex.ofReal_zero] at h1 ⊢
      exact h1
    · have h2 := (hweber.2.2.2.2.2.2 t).2
      have hA_eq : A = fun τ ↦ (W τ).im := by dsimp only [A]; split_ifs; rfl
      dsimp only [g]; rw [hA_eq]
      dsimp only [W, μ, α_w, h, V, φ_raw] at ⊢
      simp only [sub_zero, Complex.ofReal_zero] at h2 ⊢
      exact h2
  have hA0_ne : A 0 ≠ 0 := by
    have hW0 : W 0 = Complex.weberV 1 α_w 0 := by dsimp only [W]; simp
    dsimp only [A]; split_ifs with hre
    · change (W 0).re ≠ 0; rw [hW0]; exact hre
    · change (W 0).im ≠ 0; rw [hW0]; exact hnt.1.resolve_left hre
  have hφ_eq (t : ℝ) (ht : |t| < 1 / 4) : φ t = 3 - t ^ 2 / 4 := by
    have hb1 : b t = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht.le)
    simp [φ, hb1]
  have hφ_raw_eq (t : ℝ) : φ_raw t = 3 - t ^ 2 / 4 := by dsimp only [φ_raw]; ring
  have hφ_nhds (t : ℝ) (ht : |t| < 1 / 4) : φ =ᶠ[𝓝 t] φ_raw :=
    ((isOpen_lt continuous_abs continuous_const).eventually_mem ht).mono fun τ hτ ↦ by
      rw [hφ_eq τ hτ, hφ_raw_eq τ]
  have hode_loc (t : ℝ) (ht : |t| < 1 / 4) : codazziSAnsatzODEs (-1) 0 1 V φ g h A t := by
    have hr := (codazziSAnsatzODEs_iff (-1) 0 1 V φ_raw g h A t).mp (hA_ansatz t)
    rw [← (hφ_nhds t ht).eq_of_nhds, ← (hφ_nhds t ht).deriv_eq] at hr
    exact hr
  have hsode_loc (t : ℝ) (ht : |t| < 1 / 4) : codazziSODE (-1) 0 V φ g h t :=
    codazziSODE_of_codazziSAnsatzODEs (hV_cd.contDiffAt.differentiableAt (by simp))
      (hφ_cd.contDiffAt.differentiableAt (by simp)) (hg_cd.contDiffAt.differentiableAt (by simp))
      ((hg_cd.deriv' (n := ∞)).contDiffAt.differentiableAt (by simp))
      (by dsimp only [h]; exact differentiableAt_const (1 : ℝ))
      (hA_cd.contDiffAt.differentiableAt (by simp))
      (((isOpen_lt continuous_abs continuous_const).eventually_mem ht).mono hode_loc)
  have hα_cd := contDiff_scalarFieldAlpha (C := -1) (h := h) hV_cd hφ_cd contDiff_const hV_ne
  have hβ_cd := contDiff_scalarFieldBeta (κ := 0) (g := g) (h := h)
    hV_cd hφ_cd hg_cd contDiff_const hV_ne
  have hSB_eq (p : ℝ × EuclideanSpace ℝ (Fin 3)) (hp : |p.1| < 1 / 4) :
      scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (-1) V φ g h 0 p =
        isoHomogBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (fun _ ↦ -1) A p := by
    obtain ⟨_, h2, h3⟩ := (codazziSAnsatzODEs_iff (-1) 0 1 V φ g h A p.1).mp (hode_loc p.1 hp)
    ext u v; rw [scalarFieldBilin_apply, isoHomogBilin_apply, scalarFieldAlpha_apply,
      scalarFieldBeta_apply,
      show (-3 * (deriv h p.1 + h p.1 ^ 2) - -1 * deriv φ p.1 ^ 2) / V (φ p.1) = -1 by
        rw [div_eq_iff (hV_ne p.1)]; linarith,
      show (deriv g p.1 + g p.1 * h p.1 + 2 * 0) / V (φ p.1) = A p.1 by
        rw [div_eq_iff (hV_ne p.1)]; linarith]
  have hSB_ev (p : ℝ × EuclideanSpace ℝ (Fin 3)) (hp : |p.1| < 1 / 4) :
      (fun τ ↦ scalarFieldAlpha (-1) V φ h τ) =ᶠ[𝓝 p.1] (fun _ ↦ -1) ∧
      (fun τ ↦ scalarFieldBeta V φ g h 0 τ) =ᶠ[𝓝 p.1] A := by
    have hnh : ∀ᶠ τ in 𝓝 p.1, |τ| < 1 / 4 :=
      (isOpen_lt continuous_abs continuous_const).eventually_mem hp
    exact ⟨hnh.mono fun τ hτ ↦ by
        dsimp only; rw [scalarFieldAlpha_apply, div_eq_iff (hV_ne τ)]
        linarith [((codazziSAnsatzODEs_iff (-1) 0 1 V φ g h A τ).mp (hode_loc τ hτ)).2.1],
      hnh.mono fun τ hτ ↦ by
        dsimp only; rw [scalarFieldBeta_apply, div_eq_iff (hV_ne τ)]
        linarith [((codazziSAnsatzODEs_iff (-1) 0 1 V φ g h A τ).mp (hode_loc τ hτ)).2.2]⟩
  let _ := euclidean3_riemannianBundle_ansatz
  refine ⟨φ, hφ_cd, hA_cd, hg_cd, hV_ne, fun t ht ↦ ⟨hφ_eq t ht, hode_loc t ht, hsode_loc t ht⟩,
    hSB_eq, fun p hp u v w ↦ ?_, fun y hzero ↦ ?_, fun hpar ↦ ?_⟩
  · obtain ⟨_, hβ_ev⟩ := hSB_ev p hp
    have hcod1 := ((codazziSAnsatzODEs_iff (-1) 0 1 V φ g h A p.1).mp (hode_loc p.1 hp)).1
    have hβ_eq : scalarFieldBeta V φ g h 0 p.1 = A p.1 := hβ_ev.self_of_nhds
    have hα_eq : scalarFieldAlpha (-1) V φ h p.1 = -1 := (hSB_ev p hp).1.self_of_nhds
    have hdβ : deriv (scalarFieldBeta V φ g h 0) p.1 -
        h p.1 * scalarFieldBeta V φ g h 0 p.1 + g p.1 * scalarFieldAlpha (-1) V φ h p.1 = 0 := by
      rw [hβ_ev.deriv_eq, hβ_eq, hα_eq]; linarith
    rw [scalarFieldBilin_def,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα_cd hβ_cd p v w u,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα_cd hβ_cd p v u w,
      real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2]
    linear_combination
      (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 -
      tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p u).2) * hdβ
  · let e₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ((0 : ℝ), y) :=
      (tangentSpaceProdEquiv ((0 : ℝ), y)).symm ((tangentSpaceCastModel 𝓘(ℝ) 0).symm 1, 0)
    have hval := congrArg (fun B ↦ B e₀ e₀) hzero
    rw [hSB_eq (0, y) (by norm_num)] at hval
    simp only [e₀, isoHomogBilin_apply, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
      mul_zero, add_zero, mul_one, zero_apply] at hval
    norm_num at hval
  · rw [scalarFieldBilin_def] at hpar
    have hiff := (isParallelBilin_cosmologicalConn_isoHomogBilin_iff
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
      (by rw [euclidean3_finrank]; norm_num) hα_cd hβ_cd).mp hpar
    have hA_par : ∀ t, |t| < 1 / 4 → deriv A t = 2 * A t := fun t ht ↦ by
      have hβ_ev : (fun τ ↦ scalarFieldBeta V φ g h 0 τ) =ᶠ[𝓝 t] A := (hSB_ev (t, 0) ht).2
      have h2 := (hiff t).2.1
      have hβ_t : scalarFieldBeta V φ g h 0 t = A t := hβ_ev.self_of_nhds
      have hdβ_t : deriv (scalarFieldBeta V φ g h 0) t = deriv A t := hβ_ev.deriv_eq
      rw [hdβ_t, hβ_t] at h2
      dsimp only [h] at h2; linarith
    have hev0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ| < 1 / 4 ∧ A δ ≠ 0 := by
      have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < 1 / 4 :=
        (isOpen_lt continuous_abs continuous_const).eventually_mem (by norm_num)
      have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), A δ ≠ 0 :=
        (hA_cd.continuous.continuousAt.eventually_ne hA0_ne)
      exact (h1.and h2).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ_pos, hδ_lt, hAδ_ne⟩ := (hpos.and hev0).exists
    have hev_δ : deriv A =ᶠ[𝓝 δ] fun τ ↦ 2 * A τ :=
      ((isOpen_lt continuous_abs continuous_const).eventually_mem hδ_lt).mono hA_par
    have hd2_par : deriv (deriv A) δ = 4 * A δ := by
      rw [hev_δ.deriv_eq,
        ((hA_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.const_mul 2).deriv,
        hA_par δ hδ_lt]; ring
    have hode_δ := hA_ode δ
    rw [hd2_par] at hode_δ
    have hkill : μ ^ 4 * δ ^ 2 * A δ = 0 := by linarith
    have hμ_pos : 0 < μ := hweber.1
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hμ_pos.ne') (pow_ne_zero 2 hδ_pos.ne')) hAδ_ne
      hkill

end PowerLawOne

/-! #### Case `n = 2` (`aff_inflation.tex:661, 679`) -/

section PowerLawTwo

/-- Exact `n = 2` hyperbolic scalar solution (`eq:codazzi-S-phi-power-law-solution`,
`aff_inflation.tex:661`): under `α S₀ < 0` and `C < 0`,
`φ(t) = √(-3 h₀² / (α S₀)) sinh(√(α S₀ / C) (t - t₀))`. -/
theorem codazziS_powerLaw_two_phi {α C S₀ h₀ t₀ : ℝ} (hαS : α * S₀ < 0) (hC : C < 0) (t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 2;
    let c := Real.sqrt (-3 * h₀ ^ 2 / (α * S₀));
    let k := Real.sqrt (α * S₀ / C);
    let φ : ℝ → ℝ := fun τ ↦ c * Real.sinh (k * (τ - t₀));
    3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) ∧
      deriv φ t ^ 2 - (α * S₀ / C) * φ t ^ 2 + 3 * h₀ ^ 2 / C = 0 := by
  intro V c k φ
  have h1 : 0 ≤ -3 * h₀ ^ 2 / (α * S₀) :=
    div_nonneg_of_nonpos (by linarith [sq_nonneg h₀]) hαS.le
  have h2 : 0 ≤ α * S₀ / C := div_nonneg_of_nonpos hαS.le hC.le
  have hc2 : c ^ 2 = -3 * h₀ ^ 2 / (α * S₀) := Real.sq_sqrt h1
  have hk2 : k ^ 2 = α * S₀ / C := Real.sq_sqrt h2
  have hd : HasDerivAt φ (c * k * Real.cosh (k * (t - t₀))) t := by
    have hch := (Real.hasDerivAt_sinh (k * (t - t₀))).comp t
      (((hasDerivAt_id' t).sub_const t₀).const_mul k)
    exact (hch.const_mul c).congr_deriv (by ring)
  have hsub : deriv φ t ^ 2 - (α * S₀ / C) * φ t ^ 2 + 3 * h₀ ^ 2 / C = 0 := by
    rw [hd.deriv]; dsimp only [φ]
    rw [mul_pow, mul_pow, mul_pow, hc2, hk2]
    have hcs := Real.cosh_sq_sub_sinh_sq (k * (t - t₀))
    have hα : α ≠ 0 := left_ne_zero_of_mul hαS.ne
    have hS₀ : S₀ ≠ 0 := right_ne_zero_of_mul hαS.ne
    have heq : (-3 * h₀ ^ 2 / (α * S₀)) * (α * S₀ / C) * Real.cosh (k * (t - t₀)) ^ 2 -
        (α * S₀ / C) * ((-3 * h₀ ^ 2 / (α * S₀)) * Real.sinh (k * (t - t₀)) ^ 2) +
        3 * h₀ ^ 2 / C =
        -(3 * h₀ ^ 2 / C) * (Real.cosh (k * (t - t₀)) ^ 2 - Real.sinh (k * (t - t₀)) ^ 2) +
          3 * h₀ ^ 2 / C := by
      field_simp [hα, hS₀, hC.ne]; ring
    rw [heq, hcs]; ring
  have hcompt1 : 3 * h₀ ^ 2 + C * deriv φ t ^ 2 = S₀ * V (φ t) := by
    have hiff := (codazziSPhiPowerLawODE_iff hC.ne 2 φ t).mpr hsub
    rw [deriv_const, zero_add] at hiff
    simpa only [V] using hiff
  exact ⟨hcompt1, hsub⟩

/-- Exact simplified `n = 2` ODE for `A(t)` (`aff_inflation.tex:668, 679`) and recovery of
`codazziSAnsatzODEs`. -/
theorem codazziS_powerLaw_two_A_ode_iff {α C κ S₀ h₀ t₀ : ℝ}
    (hαS : α * S₀ < 0) (hC : C < 0) {A : ℝ → ℝ} {t : ℝ} (hA : ContDiffAt ℝ 2 A t) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ 2;
    let φ : ℝ → ℝ := fun τ ↦ Real.sqrt (-3 * h₀ ^ 2 / (α * S₀)) *
      Real.sinh (Real.sqrt (α * S₀ / C) * (τ - t₀));
    ((deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0) ↔
      deriv (deriv A) t - A t * (h₀ ^ 2 *
        (1 - 3 * Real.sinh (Real.sqrt (α * S₀ / C) * (t - t₀)) ^ 2)) + 2 * κ * S₀ = 0) ∧
    (deriv (deriv A) t - A t * (h₀ ^ 2 *
        (1 - 3 * Real.sinh (Real.sqrt (α * S₀ / C) * (t - t₀)) ^ 2)) + 2 * κ * S₀ = 0 →
      codazziSAnsatzODEs C κ S₀ V φ
        (fun τ ↦ (deriv A τ - h₀ * A τ) / S₀) (fun _ ↦ h₀) A t) := by
  intro V φ
  have hα : α ≠ 0 := left_ne_zero_of_mul hαS.ne
  have hS₀ : S₀ ≠ 0 := right_ne_zero_of_mul hαS.ne
  have h1 : 0 ≤ -3 * h₀ ^ 2 / (α * S₀) :=
    div_nonneg_of_nonpos (by linarith [sq_nonneg h₀]) hαS.le
  have hid : h₀ ^ 2 + S₀ * V (φ t) =
      h₀ ^ 2 * (1 - 3 * Real.sinh (Real.sqrt (α * S₀ / C) * (t - t₀)) ^ 2) := by
    dsimp only [V, φ]; rw [mul_pow, Real.sq_sqrt h1]
    field_simp [hα, hS₀]; ring
  have hiff : (deriv (deriv A) t - A t * (h₀ ^ 2 + S₀ * V (φ t)) + 2 * κ * S₀ = 0) ↔
      deriv (deriv A) t - A t * (h₀ ^ 2 *
        (1 - 3 * Real.sinh (Real.sqrt (α * S₀ / C) * (t - t₀)) ^ 2)) + 2 * κ * S₀ = 0 := by
    rw [hid]
  exact ⟨hiff, fun hode ↦ codazziSAnsatzODEs_of_eqn_A hS₀ hA (hiff.mpr hode)
    (codazziS_powerLaw_two_phi hαS hC t).1⟩

end PowerLawTwo

end PowerLawPotentials

end Papers.arxiv_2312_07312

end

end
