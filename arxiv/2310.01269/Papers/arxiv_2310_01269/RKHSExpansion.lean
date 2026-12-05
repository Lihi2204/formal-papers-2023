module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, William Verreault,
   "Nonlinear expansions in reproducing kernel Hilbert spaces", arXiv:2310.01269,
   https://arxiv.org/abs/2310.01269, DOI: https://doi.org/10.1007/s43670-023-00069-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel

/-!
# Nonlinear Expansions in Reproducing Kernel Hilbert Spaces

Formalization of Section 2 (`\label{S:expansion-rkhs}`, lines 137--276) of Javad Mashreghi and
William Verreault, *Nonlinear expansions in reproducing kernel Hilbert spaces* (`arXiv:2310.01269`).

Given a complex scalar reproducing kernel Hilbert space `H` over `X` (`RKHS ℂ H X ℂ`) and a
multiplier sequence `φ : ℕ → X → ℂ` in the closed unit ball of the multiplier algebra
`RKHS.IsMultiplier H`, we define the operators `P_φ = M_φ M_φ^*` and `Q_φ = I - M_φ M_φ^*`,
establish the finite-step telescoping expansion in partial products `Φ_n = φ_0 ⋯ φ_{n-1}`,
prove the two convergence theorems in `H`, and instantiate the result on the classical Hardy space
`Complex.WeightedHardySpace (fun _ ↦ 1)`.

## Main declarations

- `Papers.arxiv_2310_01269.rkhsP`, `Papers.arxiv_2310_01269.rkhsQ`,
  `Papers.arxiv_2310_01269.rkhsP_def`, `Papers.arxiv_2310_01269.rkhsP_apply`,
  `Papers.arxiv_2310_01269.rkhsQ_def`, `Papers.arxiv_2310_01269.rkhsQ_apply`,
  `Papers.arxiv_2310_01269.rkhsQ_add_rkhsP`,
  `Papers.arxiv_2310_01269.rkhs_step0`,
  `Papers.arxiv_2310_01269.dense_span_kerFun`.
- `Papers.arxiv_2310_01269.rkhsP_idempotent_of_adjoint_kerFun`,
  `Papers.arxiv_2310_01269.rkhsP_idempotent_iff`,
  `Papers.arxiv_2310_01269.rkhsQ_idempotent_iff_rkhsP`,
  `Papers.arxiv_2310_01269.rkhsP_idempotent_counterexample`,
  `Papers.arxiv_2310_01269.rkhsP_idempotent_counterexample_nontrivial`.
- `Papers.arxiv_2310_01269.rkhsPartialProd`,
  `Papers.arxiv_2310_01269.rkhsPartialProd_zero`,
  `Papers.arxiv_2310_01269.rkhsPartialProd_succ`,
  `Papers.arxiv_2310_01269.isMultiplier_rkhsPartialProd`,
  `Papers.arxiv_2310_01269.multiplierOp_rkhsPartialProd_succ`,
  `Papers.arxiv_2310_01269.norm_multiplierOp_rkhsPartialProd_le_one`,
  `Papers.arxiv_2310_01269.rkhs_step1`, `Papers.arxiv_2310_01269.rkhs_step2`,
  `Papers.arxiv_2310_01269.rkhs_step3`, `Papers.arxiv_2310_01269.rkhs_step4`,
  `Papers.arxiv_2310_01269.rkhs_partial_expansion`.
- `Papers.arxiv_2310_01269.rkhs_conv_one`,
  `Papers.arxiv_2310_01269.rkhs_conv_two`.
- `Papers.arxiv_2310_01269.weightedHardy_rkhs_witness`,
  `Papers.arxiv_2310_01269.weightedHardy_rkhs_conv_two_witness`.

## Source correspondence

In `main.tex` (`arXiv:2310.01269`, Section 2):
- `\label{E:def-PQ}` (lines 139--143): `rkhsP`, `rkhsQ`.
- Lines 144--148 (prose idempotence remark): `rkhsP_idempotent_of_adjoint_kerFun`,
  `rkhsP_idempotent_iff`, `rkhsQ_idempotent_iff_rkhsP`, `rkhsP_idempotent_counterexample`.
- `\label{E:step0-rkhs}` (line 156): `rkhs_step0`.
- `\label{E:step1-rkhs}`--`\label{E:step4-rkhs}` (lines 163--175) and line 201:
  `rkhs_step1`, `rkhs_step2`, `rkhs_step3`, `rkhs_step4`, `rkhs_partial_expansion`.
- `\label{T:conv-1-rkhs}` (lines 182--249): `rkhs_conv_one`.
- `\label{T:conv-2-rkhs}` (lines 262--276): `rkhs_conv_two`.

## Formalization Notes

In `main.tex` (lines 144--148), the prose claims that `P_φ` and
`Q_φ` are projections if and only if `M_φ^* (φ k_x) = k_x` for every `x ∈ X`. While the
condition is sufficient (`rkhsP_idempotent_of_adjoint_kerFun`), necessity fails whenever `M_φ` is
not injective (for instance, `φ = ![1, 0]` on `EuclideanSpace ℂ (Fin 2)`, formalized in
`rkhsP_idempotent_counterexample`). The exact equivalence is `M_φ M_φ^* M_φ k_x = M_φ k_x`
for every `x ∈ X` (`rkhsP_idempotent_iff`). All results run under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01269

open Filter InnerProductSpace Topology
open scoped InnerProductSpace

section BasicOperators

variable {H : Type*} {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The operator `P_φ := M_φ M_φ^*` associated with a multiplier `φ` of a scalar RKHS `H`. -/
def rkhsP {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) : H →L[ℂ] H :=
  RKHS.multiplierOp H hφ ∘L (RKHS.multiplierOp H hφ).adjoint

/-- Definitional expansion of `rkhsP`. -/
theorem rkhsP_def {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) :
    rkhsP hφ = RKHS.multiplierOp H hφ ∘L (RKHS.multiplierOp H hφ).adjoint := by
  rfl

/-- Pointwise action of `rkhsP`. -/
@[simp, grind =]
theorem rkhsP_apply {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) (f : H) :
    rkhsP hφ f = RKHS.multiplierOp H hφ ((RKHS.multiplierOp H hφ).adjoint f) := by
  rfl

/-- The complementary operator `Q_φ := I - M_φ M_φ^*` associated with a multiplier `φ`. -/
def rkhsQ {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - rkhsP hφ

/-- Definitional expansion of `rkhsQ`. -/
theorem rkhsQ_def {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) :
    rkhsQ hφ = ContinuousLinearMap.id ℂ H - rkhsP hφ := by
  rfl

/-- Pointwise action of `rkhsQ`. -/
@[simp, grind =]
theorem rkhsQ_apply {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) (f : H) :
    rkhsQ hφ f = f - rkhsP hφ f := by
  rfl

/-- Operator identity `Q_φ + P_φ = I`. -/
theorem rkhsQ_add_rkhsP_op {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) :
    rkhsQ hφ + rkhsP hφ = ContinuousLinearMap.id ℂ H := by
  rw [rkhsQ_def, sub_add_cancel]

/-- Pointwise decomposition `Q_φ f + P_φ f = f`. -/
theorem rkhsQ_add_rkhsP {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) (f : H) :
    rkhsQ hφ f + rkhsP hφ f = f := by
  simp [rkhsQ_apply]

/-- Elementary one-step decomposition `g = Q_φ g + φ M_φ^* g`. -/
theorem rkhs_step0 {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) (g : H) :
    g = rkhsQ hφ g + RKHS.multiplierOp H hφ ((RKHS.multiplierOp H hφ).adjoint g) :=
  (rkhsQ_add_rkhsP hφ g).symm

end BasicOperators

/-- The `ℂ`-linear span of the scalar reproducing kernel vectors `{k_x : x ∈ X}` is dense in
`H`. -/
theorem dense_span_kerFun (H : Type*) {X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    Dense (Submodule.span ℂ {RKHS.kerFun H x 1 | x : X} : Set H) := by
  let S : Submodule ℂ H := Submodule.span ℂ {RKHS.kerFun H x 1 | x : X}
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine RKHS.ext fun x ↦ ?_
    have hmem : RKHS.kerFun H x 1 ∈ S := Submodule.subset_span ⟨x, rfl⟩
    have hinner : ⟪RKHS.kerFun H x 1, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S f).mp hf _ hmem
    simpa [RKHS.kerFun_inner] using hinner
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top,
    Submodule.top_coe]

section Idempotence

variable {H : Type*} {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Sharp sufficient condition for `P_φ` and `Q_φ` to be projections: if
`M_φ^* (φ k_x) = k_x` for all `x ∈ X`, then `P_φ^2 = P_φ` and `Q_φ^2 = Q_φ`. -/
theorem rkhsP_idempotent_of_adjoint_kerFun {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ)
    (hker : ∀ x : X,
      (RKHS.multiplierOp H hφ).adjoint (RKHS.multiplierOp H hφ (RKHS.kerFun H x 1)) =
        RKHS.kerFun H x 1) :
    rkhsP hφ * rkhsP hφ = rkhsP hφ ∧ rkhsQ hφ * rkhsQ hφ = rkhsQ hφ := by
  let T : H →L[ℂ] H := RKHS.multiplierOp H hφ
  have hTadjT : T.adjoint ∘L T = ContinuousLinearMap.id ℂ H := by
    refine ContinuousLinearMap.ext_on (dense_span_kerFun H) ?_
    rintro _ ⟨x, rfl⟩
    exact hker x
  have hP : rkhsP hφ * rkhsP hφ = rkhsP hφ := by
    rw [rkhsP_def, ContinuousLinearMap.mul_def]
    calc
      (T ∘L T.adjoint) ∘L (T ∘L T.adjoint)
          = T ∘L ((T.adjoint ∘L T) ∘L T.adjoint) := by rfl
      _ = T ∘L (ContinuousLinearMap.id ℂ H ∘L T.adjoint) := by rw [hTadjT]
      _ = T ∘L T.adjoint := by rw [ContinuousLinearMap.id_comp]
  have hQ : rkhsQ hφ * rkhsQ hφ = rkhsQ hφ := by
    rw [rkhsQ_def, sub_mul, mul_sub, mul_sub]
    have h1P : ContinuousLinearMap.id ℂ H * rkhsP hφ = rkhsP hφ :=
      ContinuousLinearMap.id_comp _
    have hP1 : rkhsP hφ * ContinuousLinearMap.id ℂ H = rkhsP hφ :=
      ContinuousLinearMap.comp_id _
    have h11 : (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) * ContinuousLinearMap.id ℂ H =
        ContinuousLinearMap.id ℂ H := ContinuousLinearMap.id_comp _
    rw [h11, h1P, hP1, hP]
    abel
  exact ⟨hP, hQ⟩

/-- Exact characterization of idempotence: `P_φ^2 = P_φ` if and only if
`M_φ M_φ^* M_φ k_x = M_φ k_x` for every `x ∈ X`. -/
theorem rkhsP_idempotent_iff {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) :
    rkhsP hφ * rkhsP hφ = rkhsP hφ ↔
      ∀ x : X,
        RKHS.multiplierOp H hφ
            ((RKHS.multiplierOp H hφ).adjoint (RKHS.multiplierOp H hφ (RKHS.kerFun H x 1))) =
          RKHS.multiplierOp H hφ (RKHS.kerFun H x 1) := by
  let T : H →L[ℂ] H := RKHS.multiplierOp H hφ
  constructor
  · intro hP x
    let P : H →L[ℂ] H := rkhsP hφ
    let D : H →L[ℂ] H := (P - ContinuousLinearMap.id ℂ H) ∘L T
    have hP_sa : P.adjoint = P := by
      dsimp only [P]
      rw [rkhsP_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hDadj : D.adjoint = T.adjoint ∘L (P - ContinuousLinearMap.id ℂ H) := by
      dsimp only [D]
      rw [ContinuousLinearMap.adjoint_comp, map_sub, hP_sa,
        ContinuousLinearMap.adjoint_id]
    have hDDadj : D ∘L D.adjoint = 0 := by
      rw [hDadj]
      have hPI_P : (P - ContinuousLinearMap.id ℂ H) ∘L P = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hPv : P (P v) = P v := DFunLike.congr_fun hP v
        simp [hPv]
      calc
        ((P - ContinuousLinearMap.id ℂ H) ∘L T) ∘L
            (T.adjoint ∘L (P - ContinuousLinearMap.id ℂ H))
            = ((P - ContinuousLinearMap.id ℂ H) ∘L (T ∘L T.adjoint)) ∘L
                (P - ContinuousLinearMap.id ℂ H) := by rfl
        _ = ((P - ContinuousLinearMap.id ℂ H) ∘L P) ∘L
                (P - ContinuousLinearMap.id ℂ H) := by rw [← rkhsP_def hφ]
        _ = 0 ∘L (P - ContinuousLinearMap.id ℂ H) := by rw [hPI_P]
        _ = 0 := ContinuousLinearMap.zero_comp _
    have hDadj_zero : D.adjoint = 0 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have hsq : ‖D.adjoint y‖ ^ 2 = 0 := by
        have hre : (‖D.adjoint y‖ ^ 2 : ℂ) = ⟪D (D.adjoint y), y⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          rfl
        have h0 : ⟪D (D.adjoint y), y⟫_ℂ = 0 := by
          change ⟪(D ∘L D.adjoint) y, y⟫_ℂ = 0
          rw [hDDadj]
          simp
        rw [h0] at hre
        have hnorm : ((‖D.adjoint y‖ ^ 2 : ℝ) : ℂ) = 0 := by simpa using hre
        exact_mod_cast hnorm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hD_zero : D = 0 := by
      rw [← ContinuousLinearMap.adjoint_adjoint D, hDadj_zero, map_zero]
    have hDx : D (RKHS.kerFun H x 1) = 0 := DFunLike.congr_fun hD_zero _
    simpa [D, P, rkhsP_apply, sub_eq_zero] using hDx
  · intro hker
    have hTTT : (T ∘L T.adjoint) ∘L T = T := by
      refine ContinuousLinearMap.ext_on (dense_span_kerFun H) ?_
      rintro _ ⟨x, rfl⟩
      exact hker x
    rw [rkhsP_def, ContinuousLinearMap.mul_def]
    calc
      (T ∘L T.adjoint) ∘L (T ∘L T.adjoint)
          = ((T ∘L T.adjoint) ∘L T) ∘L T.adjoint := by rfl
      _ = T ∘L T.adjoint := by rw [hTTT]

/-- `Q_φ` is idempotent if and only if `P_φ` is idempotent. -/
theorem rkhsQ_idempotent_iff_rkhsP {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ) :
    rkhsQ hφ * rkhsQ hφ = rkhsQ hφ ↔ rkhsP hφ * rkhsP hφ = rkhsP hφ := by
  have hQQ : rkhsQ hφ * rkhsQ hφ - rkhsQ hφ = rkhsP hφ * rkhsP hφ - rkhsP hφ := by
    rw [rkhsQ_def, sub_mul, mul_sub, mul_sub]
    have h1P : ContinuousLinearMap.id ℂ H * rkhsP hφ = rkhsP hφ :=
      ContinuousLinearMap.id_comp _
    have hP1 : rkhsP hφ * ContinuousLinearMap.id ℂ H = rkhsP hφ :=
      ContinuousLinearMap.comp_id _
    have h11 : (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) * ContinuousLinearMap.id ℂ H =
        ContinuousLinearMap.id ℂ H := ContinuousLinearMap.id_comp _
    rw [h11, h1P, hP1]
    abel
  rw [← sub_eq_zero, hQQ, sub_eq_zero]

end Idempotence

namespace RKHS.Fin2Witness

/-- Standard scalar RKHS structure on `EuclideanSpace ℂ (Fin 2)` given by coordinate evaluation. -/
scoped instance instRKHSFin2 : _root_.RKHS ℂ (EuclideanSpace ℂ (Fin 2)) (Fin 2) ℂ where
  coeCLM :=
    { toFun := fun h ↦ h.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℂ) }
  coeCLM_injective := WithLp.ofLp_injective 2

/-- Every function `φ : Fin 2 → ℂ` is a pointwise multiplier of `EuclideanSpace ℂ (Fin 2)`. -/
theorem isMultiplier_fin2 (φ : Fin 2 → ℂ) :
    _root_.RKHS.IsMultiplier (EuclideanSpace ℂ (Fin 2)) φ := by
  rw [_root_.RKHS.isMultiplier_iff]
  intro h
  exact ⟨WithLp.toLp 2 (fun i ↦ φ i * h.ofLp i), fun _ ↦ rfl⟩

end RKHS.Fin2Witness

section Counterexample

open scoped RKHS.Fin2Witness

private lemma rkhsCoe_fin2_eq_ofLp (h : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (RKHS.coeCLM ℂ h : Fin 2 → ℂ) i = h.ofLp i := by rfl

private lemma kerFun_fin2_one_eq_single (x : Fin 2) :
    RKHS.kerFun (EuclideanSpace ℂ (Fin 2)) x 1 = EuclideanSpace.single x 1 := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [RKHS.kerFun_inner, EuclideanSpace.inner_single_left]
  have h0 : (RKHS.coeCLM ℂ h : Fin 2 → ℂ) x = h.ofLp x := rkhsCoe_fin2_eq_ofLp h x
  rw [RKHS.coeCLM_apply] at h0
  simp [h0]

private lemma multiplierOp_fin2_e0_eq
    (hφ : RKHS.IsMultiplier (EuclideanSpace ℂ (Fin 2)) ![1, 0])
    (h : EuclideanSpace ℂ (Fin 2)) :
    RKHS.multiplierOp (EuclideanSpace ℂ (Fin 2)) hφ h =
      h.ofLp 0 • EuclideanSpace.single (0 : Fin 2) 1 := by
  refine RKHS.ext fun i ↦ ?_
  rw [RKHS.multiplierOp_apply_eval]
  have hev : ∀ v : EuclideanSpace ℂ (Fin 2),
      (RKHS.coeCLM ℂ v : Fin 2 → ℂ) i = v.ofLp i := fun v ↦ rkhsCoe_fin2_eq_ofLp v i
  rw [← RKHS.coeCLM_apply (𝕜 := ℂ), ← RKHS.coeCLM_apply (𝕜 := ℂ), hev, hev]
  fin_cases i
  · simp
  · simp

private lemma adjoint_fin2_e0_eq
    (hφ : RKHS.IsMultiplier (EuclideanSpace ℂ (Fin 2)) ![1, 0])
    (h : EuclideanSpace ℂ (Fin 2)) :
    (RKHS.multiplierOp (EuclideanSpace ℂ (Fin 2)) hφ).adjoint h =
      RKHS.multiplierOp (EuclideanSpace ℂ (Fin 2)) hφ h := by
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, multiplierOp_fin2_e0_eq hφ,
    multiplierOp_fin2_e0_eq hφ, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [mul_comm]

/-- Concrete counterexample to the prose `"iff"` idempotence remark: on `EuclideanSpace ℂ (Fin 2)`
with multiplier `φ = ![1, 0]`, both `P_φ` and `Q_φ` are idempotent projections even though
`M_φ^* (φ k_1) = 0 ≠ k_1`. -/
theorem rkhsP_idempotent_counterexample :
    let φ : Fin 2 → ℂ := ![1, 0]
    let hφ := RKHS.Fin2Witness.isMultiplier_fin2 φ
    rkhsP hφ * rkhsP hφ = rkhsP hφ ∧
      rkhsQ hφ * rkhsQ hφ = rkhsQ hφ ∧
      ¬ (∀ x : Fin 2,
        (RKHS.multiplierOp (EuclideanSpace ℂ (Fin 2)) hφ).adjoint
          (RKHS.multiplierOp (EuclideanSpace ℂ (Fin 2)) hφ
            (RKHS.kerFun (EuclideanSpace ℂ (Fin 2)) x 1)) =
          RKHS.kerFun (EuclideanSpace ℂ (Fin 2)) x 1) := by
  dsimp only
  let hφ := RKHS.Fin2Witness.isMultiplier_fin2 ![1, 0]
  have hP : rkhsP hφ * rkhsP hφ = rkhsP hφ := by
    rw [rkhsP_idempotent_iff hφ]
    intro x
    rw [adjoint_fin2_e0_eq hφ]
    simp_rw [multiplierOp_fin2_e0_eq hφ]
    simp
  have hQ : rkhsQ hφ * rkhsQ hφ = rkhsQ hφ :=
    (rkhsQ_idempotent_iff_rkhsP hφ).mpr hP
  refine ⟨hP, hQ, fun hcontra ↦ ?_⟩
  have h1 := hcontra 1
  rw [kerFun_fin2_one_eq_single 1, adjoint_fin2_e0_eq hφ] at h1
  simp_rw [multiplierOp_fin2_e0_eq hφ] at h1
  have hzero : (0 : EuclideanSpace ℂ (Fin 2)) = EuclideanSpace.single (1 : Fin 2) 1 := by
    simpa using h1
  have hev := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) hzero
  simp at hev

/-- Nontriviality verification for `rkhsP_idempotent_counterexample`: `φ = ![1, 0]` is nonzero,
`P_φ ≠ 0`, and `P_φ ≠ I`. -/
theorem rkhsP_idempotent_counterexample_nontrivial :
    let φ : Fin 2 → ℂ := ![1, 0]
    let hφ := RKHS.Fin2Witness.isMultiplier_fin2 φ
    φ ≠ 0 ∧ rkhsP hφ ≠ 0 ∧
      rkhsP hφ ≠ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  dsimp only
  let hφ := RKHS.Fin2Witness.isMultiplier_fin2 ![1, 0]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h00 := congrFun h0 0
    simp at h00
  · intro hP0
    have h0 := DFunLike.congr_fun hP0 (EuclideanSpace.single (0 : Fin 2) 1)
    rw [rkhsP_apply, adjoint_fin2_e0_eq hφ] at h0
    simp_rw [multiplierOp_fin2_e0_eq hφ] at h0
    have hev := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp at hev
  · intro hP1
    have h1 := DFunLike.congr_fun hP1 (EuclideanSpace.single (1 : Fin 2) 1)
    rw [rkhsP_apply, adjoint_fin2_e0_eq hφ, multiplierOp_fin2_e0_eq hφ] at h1
    have hev := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h1
    simp at hev

end Counterexample

section PartialProducts

variable {X : Type*}

/-- Partial product `Φ_0 = 1`, `Φ_{n + 1} = Φ_n * φ_n` of a sequence `φ : ℕ → X → ℂ`. -/
def rkhsPartialProd (φ : ℕ → X → ℂ) : ℕ → X → ℂ
  | 0 => 1
  | n + 1 => rkhsPartialProd φ n * φ n

/-- Base case `rkhsPartialProd φ 0 = 1`. -/
@[simp, grind =]
theorem rkhsPartialProd_zero (φ : ℕ → X → ℂ) : rkhsPartialProd φ 0 = 1 := by
  rfl

/-- Recursive step `rkhsPartialProd φ (n + 1) = rkhsPartialProd φ n * φ n`. -/
@[simp, grind =]
theorem rkhsPartialProd_succ (φ : ℕ → X → ℂ) (n : ℕ) :
    rkhsPartialProd φ (n + 1) = rkhsPartialProd φ n * φ n := by
  rfl

/-- Pointwise evaluation of `rkhsPartialProd φ n` as a `Finset.range n` product. -/
theorem rkhsPartialProd_apply (φ : ℕ → X → ℂ) (n : ℕ) (x : X) :
    rkhsPartialProd φ n x = ∏ k ∈ Finset.range n, φ k x := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ, ih]

end PartialProducts

section PartialProductMultiplier

variable {H : Type*} {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H X ℂ]

/-- Every partial product `rkhsPartialProd φ n` of multipliers of `H` is a multiplier of `H`. -/
theorem isMultiplier_rkhsPartialProd {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (n : ℕ) :
    RKHS.IsMultiplier H (rkhsPartialProd φ n) := by
  induction n with
  | zero => exact RKHS.isMultiplier_one H
  | succ n ih => exact ih.mul (hφ n)

end PartialProductMultiplier

section FiniteExpansions

variable {H : Type*} {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Multiplicativity of `RKHS.multiplierOp` on `rkhsPartialProd φ (n + 1)`. -/
theorem multiplierOp_rkhsPartialProd_succ {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (n : ℕ) :
    RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (n + 1)) =
      RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n) *
        RKHS.multiplierOp H (hφ n) := by
  rw [← RKHS.multiplierOp_mul (isMultiplier_rkhsPartialProd hφ n) (hφ n)]
  exact RKHS.multiplierOp_congr _ _ fun _ ↦ rfl

/-- Commutativity of `RKHS.multiplierOp` on `rkhsPartialProd φ (n + 1)`. -/
theorem multiplierOp_rkhsPartialProd_succ_comm {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (n : ℕ) :
    RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (n + 1)) =
      RKHS.multiplierOp H (hφ n) *
        RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n) := by
  rw [← RKHS.multiplierOp_mul (hφ n) (isMultiplier_rkhsPartialProd hφ n)]
  exact RKHS.multiplierOp_congr _ _ fun _ ↦ mul_comm _ _

/-- Adjoint recursion `M_{Φ_{n+1}}^* = M_{φ_n}^* ∘L M_{Φ_n}^*`. -/
theorem adjoint_multiplierOp_rkhsPartialProd_succ {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (n : ℕ) :
    (RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (n + 1))).adjoint =
      (RKHS.multiplierOp H (hφ n)).adjoint ∘L
        (RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint := by
  rw [multiplierOp_rkhsPartialProd_succ hφ n, ContinuousLinearMap.mul_def]
  exact ContinuousLinearMap.adjoint_comp _ _

/-- If `‖M_{φ_n}‖ ≤ 1` for all `n`, then `‖M_{Φ_n}‖ ≤ 1` for all `n`. -/
theorem norm_multiplierOp_rkhsPartialProd_le_one {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n))
    (hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1) (n : ℕ) :
    ‖RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [RKHS.multiplierOp_congr (isMultiplier_rkhsPartialProd hφ 0) (RKHS.isMultiplier_one H)
      fun _ ↦ rfl, RKHS.multiplierOp_one]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [multiplierOp_rkhsPartialProd_succ hφ n]
    calc
      ‖RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n) * RKHS.multiplierOp H (hφ n)‖
          ≤ ‖RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)‖ *
              ‖RKHS.multiplierOp H (hφ n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih (hnorm n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- First expansion step `f = Q_{φ_0} f + φ_0 M_{φ_0}^* f`. -/
theorem rkhs_step1 {φ : ℕ → X → ℂ} (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (f : H) :
    f = rkhsQ (hφ 0) f +
      RKHS.multiplierOp H (hφ 0) ((RKHS.multiplierOp H (hφ 0)).adjoint f) :=
  rkhs_step0 (hφ 0) f

/-- Second expansion step
`M_{φ_0}^* f = Q_{φ_1} M_{φ_0}^* f + φ_1 M_{φ_1}^* M_{φ_0}^* f`. -/
theorem rkhs_step2 {φ : ℕ → X → ℂ} (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (f : H) :
    (RKHS.multiplierOp H (hφ 0)).adjoint f =
      rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f) +
        RKHS.multiplierOp H (hφ 1)
          ((RKHS.multiplierOp H (hφ 1)).adjoint ((RKHS.multiplierOp H (hφ 0)).adjoint f)) :=
  rkhs_step0 (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)

/-- Third expansion step
`f = Q_{φ_0} f + φ_0 Q_{φ_1} M_{φ_0}^* f + φ_0 φ_1 M_{φ_0 φ_1}^* f`. -/
theorem rkhs_step3 {φ : ℕ → X → ℂ} (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (f : H) :
    f = rkhsQ (hφ 0) f +
      RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
      RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
        ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f) := by
  have hmul : RKHS.multiplierOp H ((hφ 0).mul (hφ 1)) =
      RKHS.multiplierOp H (hφ 0) * RKHS.multiplierOp H (hφ 1) :=
    RKHS.multiplierOp_mul (hφ 0) (hφ 1)
  have hadj : (RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint =
      (RKHS.multiplierOp H (hφ 1)).adjoint ∘L (RKHS.multiplierOp H (hφ 0)).adjoint := by
    rw [hmul, ContinuousLinearMap.mul_def]
    exact ContinuousLinearMap.adjoint_comp _ _
  calc
    f = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) ((RKHS.multiplierOp H (hφ 0)).adjoint f) := rkhs_step1 hφ f
    _ = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f) +
            RKHS.multiplierOp H (hφ 1)
              ((RKHS.multiplierOp H (hφ 1)).adjoint
                ((RKHS.multiplierOp H (hφ 0)).adjoint f))) := by
        rw [← rkhs_step2 hφ f]
    _ = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
          RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
            ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f) := by
        rw [map_add, ← add_assoc, hadj, hmul]
        rfl

/-- Fourth expansion step
`f = Q_{φ_0} f + φ_0 Q_{φ_1} M_{φ_0}^* f + φ_0 φ_1 Q_{φ_2} M_{φ_0 φ_1}^* f +
φ_0 φ_1 φ_2 M_{φ_0 φ_1 φ_2}^* f`. -/
theorem rkhs_step4 {φ : ℕ → X → ℂ} (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (f : H) :
    f = rkhsQ (hφ 0) f +
      RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
      RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
        (rkhsQ (hφ 2) ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f)) +
      RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2))
        ((RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2))).adjoint f) := by
  have hmul : RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2)) =
      RKHS.multiplierOp H ((hφ 0).mul (hφ 1)) * RKHS.multiplierOp H (hφ 2) :=
    RKHS.multiplierOp_mul ((hφ 0).mul (hφ 1)) (hφ 2)
  have hadj : (RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2))).adjoint =
      (RKHS.multiplierOp H (hφ 2)).adjoint ∘L
        (RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint := by
    rw [hmul, ContinuousLinearMap.mul_def]
    exact ContinuousLinearMap.adjoint_comp _ _
  calc
    f = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
          RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
            ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f) := rkhs_step3 hφ f
    _ = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
          RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
            (rkhsQ (hφ 2) ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f) +
              RKHS.multiplierOp H (hφ 2)
                ((RKHS.multiplierOp H (hφ 2)).adjoint
                  ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f))) := by
        rw [← rkhs_step0 (hφ 2) ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f)]
    _ = rkhsQ (hφ 0) f +
          RKHS.multiplierOp H (hφ 0) (rkhsQ (hφ 1) ((RKHS.multiplierOp H (hφ 0)).adjoint f)) +
          RKHS.multiplierOp H ((hφ 0).mul (hφ 1))
            (rkhsQ (hφ 2) ((RKHS.multiplierOp H ((hφ 0).mul (hφ 1))).adjoint f)) +
          RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2))
            ((RKHS.multiplierOp H (((hφ 0).mul (hφ 1)).mul (hφ 2))).adjoint f) := by
        rw [map_add, ← add_assoc, hadj, hmul]
        rfl

/-- General finite-step telescoping expansion in partial products `Φ_n = rkhsPartialProd φ n`:
`f = ∑_{n=0}^{N-1} Φ_n Q_{φ_n} M_{Φ_n}^* f + Φ_N M_{Φ_N}^* f`. -/
theorem rkhs_partial_expansion {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n)) (f : H) (N : ℕ) :
    f = (∑ n ∈ Finset.range N,
        RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
          (rkhsQ (hφ n)
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f))) +
      RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
        ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f) := by
  induction N with
  | zero =>
    have hM0 : RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ 0) =
        ContinuousLinearMap.id ℂ H := by
      rw [RKHS.multiplierOp_congr (isMultiplier_rkhsPartialProd hφ 0) (RKHS.isMultiplier_one H)
        fun _ ↦ rfl, RKHS.multiplierOp_one]
      rfl
    rw [Finset.range_zero, Finset.sum_empty, zero_add, hM0, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  | succ N ih =>
    have hstep := rkhs_step0 (hφ N)
      ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)
    have hrem :
        RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f) =
          RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
              (rkhsQ (hφ N)
                ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)) +
            RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))
              ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))).adjoint f) := by
      calc
        RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)
            = RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
                (rkhsQ (hφ N)
                  ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f) +
                RKHS.multiplierOp H (hφ N)
                  ((RKHS.multiplierOp H (hφ N)).adjoint
                    ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f))) := by
              conv_lhs => rw [hstep]
        _ = RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
                (rkhsQ (hφ N)
                  ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)) +
              RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))
                ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))).adjoint f) := by
              rw [map_add, adjoint_multiplierOp_rkhsPartialProd_succ hφ N,
                multiplierOp_rkhsPartialProd_succ hφ N]
              rfl
    calc
      f = (∑ n ∈ Finset.range N,
            RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
              (rkhsQ (hφ n)
                ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f))) +
          RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f) := ih
      _ = (∑ n ∈ Finset.range (N + 1),
            RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
              (rkhsQ (hφ n)
                ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f))) +
          RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ (N + 1))).adjoint f) := by
        rw [hrem, Finset.sum_range_succ, add_assoc]

end FiniteExpansions

section Convergence

variable {H : Type*} {X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

private lemma tendsto_of_uniform_bound_of_kerFun
    (T : ℕ → H →L[ℂ] H) (L : H →L[ℂ] H) {C : ℝ} (hC : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hker : ∀ x : X, Tendsto (fun n ↦ T n (RKHS.kerFun H x 1)) atTop
      (𝓝 (L (RKHS.kerFun H x 1))))
    (f : H) : Tendsto (fun n ↦ T n f) atTop (𝓝 (L f)) := by
  have hspan : ∀ g ∈ Submodule.span ℂ {RKHS.kerFun H x 1 | x : X},
      Tendsto (fun n ↦ (T n - L) g) atTop (𝓝 0) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨x, rfl⟩
      simpa [sub_apply] using tendsto_sub_nhds_zero_iff.mpr (hker x)
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      simpa [map_add, sub_apply] using ih1.add ih2
    | smul c _ _ ih =>
      simpa [map_smul, sub_apply, smul_zero] using (tendsto_const_nhds (x := c)).smul ih
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max C 0 + ‖L‖ + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ max C 0 := le_max_right C 0
    have h2 : 0 ≤ ‖L‖ := norm_nonneg L
    dsimp only [M]
    linarith
  have hbound : ∀ n : ℕ, ‖T n - L‖ ≤ M := fun n ↦ by
    calc
      ‖T n - L‖ ≤ ‖T n‖ + ‖L‖ := norm_sub_le _ _
      _ ≤ C + ‖L‖ := add_le_add (hC n) le_rfl
      _ ≤ max C 0 + ‖L‖ + 1 := by linarith [le_max_left C 0]
  have hδ : 0 < ε / (2 * M) := by positivity
  obtain ⟨g, hg_ball, hg_mem⟩ :=
    Metric.dense_iff.mp (dense_span_kerFun H) f (ε / (2 * M)) hδ
  have hg_norm : ‖f - g‖ < ε / (2 * M) := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hg_ball
  have hg_tend : Tendsto (fun n ↦ ‖(T n - L) g‖) atTop (𝓝 0) := by
    simpa using (hspan g hg_mem).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg_tend) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgn : ‖(T n - L) g‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have h1 : ‖(T n - L) (f - g)‖ < ε / 2 := by
    calc
      ‖(T n - L) (f - g)‖ ≤ ‖T n - L‖ * ‖f - g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖f - g‖ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hg_norm hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [dist_eq_norm]
  calc
    ‖T n f - L f‖ = ‖(T n - L) f‖ := rfl
    _ = ‖(T n - L) (f - g) + (T n - L) g‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖(T n - L) (f - g)‖ + ‖(T n - L) g‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hgn
    _ = ε := add_halves ε

private lemma tendsto_adjoint_rkhsPartialProd {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n))
    (hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1)
    {Φlim : X → ℂ} (hΦlim : RKHS.IsMultiplier H Φlim)
    (hlim : ∀ x : X, Tendsto (fun n ↦ rkhsPartialProd φ n x) atTop (𝓝 (Φlim x)))
    (f : H) :
    Tendsto
      (fun n ↦ (RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)
      atTop (𝓝 ((RKHS.multiplierOp H hΦlim).adjoint f)) := by
  refine tendsto_of_uniform_bound_of_kerFun
    (fun n ↦ (RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint)
    (RKHS.multiplierOp H hΦlim).adjoint (C := 1) (fun n ↦ ?_) (fun x ↦ ?_) f
  · rw [LinearIsometryEquiv.norm_map]
    exact norm_multiplierOp_rkhsPartialProd_le_one hφ hnorm n
  · simp_rw [RKHS.adjoint_multiplierOp_kerFun]
    exact ((continuous_star.tendsto _).comp (hlim x)).smul tendsto_const_nhds

/-- First RKHS convergence theorem (`T:conv-1-rkhs`): if `‖M_{φ_n}‖ ≤ 1` for all `n` and the
partial products `Φ_n = rkhsPartialProd φ n` converge pointwise to `0`, then
`∑_{n=0}^{∞} Φ_n Q_{φ_n} M_{Φ_n}^* f = f` in `H`. -/
theorem rkhs_conv_one {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n))
    (hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1)
    (hlim : ∀ x : X, Tendsto (fun n ↦ rkhsPartialProd φ n x) atTop (𝓝 0))
    (f : H) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
          (rkhsQ (hφ n)
            ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)))
      atTop (𝓝 f) := by
  have hadj0 :
      Tendsto
        (fun N ↦ (RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)
        atTop (𝓝 0) := by
    have hz : (RKHS.multiplierOp H (RKHS.isMultiplier_zero H)).adjoint f = 0 := by
      rw [RKHS.multiplierOp_zero, map_zero, zero_apply]
    simpa [hz] using
      tendsto_adjoint_rkhsPartialProd hφ hnorm (RKHS.isMultiplier_zero H) hlim f
  have hrem0 :
      Tendsto
        (fun N ↦ RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
          ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using hadj0.norm)
    calc
      ‖RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)
          ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f)‖
          ≤ ‖RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)‖ *
              ‖(RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f‖ :=
            mul_le_mul_of_nonneg_right (norm_multiplierOp_rkhsPartialProd_le_one hφ hnorm N)
              (norm_nonneg _)
      _ = ‖(RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ N)).adjoint f‖ := one_mul _
  have hsub := tendsto_const_nhds (x := f) |>.sub hrem0
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  exact (eq_sub_of_add_eq (rkhs_partial_expansion hφ f N).symm).symm

private lemma isPositive_rkhsQ_of_norm_le_one {φ : X → ℂ} (hφ : RKHS.IsMultiplier H φ)
    (hnorm : ‖RKHS.multiplierOp H hφ‖ ≤ 1) : (rkhsQ hφ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [rkhsQ_def]
    refine IsSelfAdjoint.sub ?_ ?_
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
    · rw [rkhsP_def, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · have hinner : ⟪rkhsQ hφ x, x⟫_ℂ = ((‖x‖ ^ 2 -
        ‖(RKHS.multiplierOp H hφ).adjoint x‖ ^ 2 : ℝ) : ℂ) := by
      rw [rkhsQ_apply, inner_sub_left, rkhsP_apply, ← ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp
    have hle : ‖(RKHS.multiplierOp H hφ).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖(RKHS.multiplierOp H hφ).adjoint x‖ ≤ ‖x‖ := by
        calc
          ‖(RKHS.multiplierOp H hφ).adjoint x‖
              ≤ ‖(RKHS.multiplierOp H hφ).adjoint‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖RKHS.multiplierOp H hφ‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
          _ = ‖x‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hinner]
    exact_mod_cast sub_nonneg.mpr hle

omit [CompleteSpace H] in
private lemma norm_apply_sq_le_re_inner_of_isPositive_le_one {D : H →L[ℂ] H}
    (hD : D.IsPositive) (hD_le : ∀ y : H, (⟪D y, y⟫_ℂ).re ≤ ‖y‖ ^ 2) (f : H) :
    ‖D f‖ ^ 2 ≤ (⟪D f, f⟫_ℂ).re := by
  let y : H := D f
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (⟪D y, y⟫_ℂ).re - 2 * t * ‖D f‖ ^ 2 + (⟪D f, f⟫_ℂ).re := by
    intro t
    have hpos := hD.re_inner_nonneg_left (f - (t : ℂ) • y)
    have hsymm : ⟪D y, f⟫_ℂ = ⟪y, D f⟫_ℂ := hD.inner_left_eq_inner_right y f
    have hre_symm : (⟪D y, f⟫_ℂ).re = ‖D f‖ ^ 2 := by
      rw [hsymm]
      change (⟪D f, D f⟫_ℂ).re = ‖D f‖ ^ 2
      rw [RCLike.re_to_complex.symm, inner_self_eq_norm_sq]
    have hre_right : (⟪D f, y⟫_ℂ).re = ‖D f‖ ^ 2 := by
      change (⟪D f, D f⟫_ℂ).re = ‖D f‖ ^ 2
      rw [RCLike.re_to_complex.symm, inner_self_eq_norm_sq]
    have hexp :
        ⟪D (f - (t : ℂ) • y), f - (t : ℂ) • y⟫_ℂ =
          ⟪D f, f⟫_ℂ - (t : ℂ) * ⟪D f, y⟫_ℂ - (t : ℂ) * ⟪D y, f⟫_ℂ +
            ((t ^ 2 : ℝ) : ℂ) * ⟪D y, y⟫_ℂ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    have hre_exp :
        (⟪D (f - (t : ℂ) • y), f - (t : ℂ) • y⟫_ℂ).re =
          t ^ 2 * (⟪D y, y⟫_ℂ).re - 2 * t * ‖D f‖ ^ 2 + (⟪D f, f⟫_ℂ).re := by
      rw [hexp]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre_symm, hre_right]
      ring
    rw [RCLike.re_to_complex, hre_exp] at hpos
    exact hpos
  let a : ℝ := (⟪D y, y⟫_ℂ).re
  let b : ℝ := ‖D f‖ ^ 2
  let c : ℝ := (⟪D f, f⟫_ℂ).re
  have ha_nn : 0 ≤ a := by simpa [a, RCLike.re_to_complex] using hD.re_inner_nonneg_left y
  have ha_le : a ≤ ‖D f‖ ^ 2 := by simpa [a, y] using hD_le (D f)
  have hdisc : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        by_contra hbne
        have hbad : 0 ≤ ((c + 1) / (2 * b)) ^ 2 * a - 2 * ((c + 1) / (2 * b)) * b + c :=
          hquad ((c + 1) / (2 * b))
        rw [ha0, mul_zero, zero_sub] at hbad
        have hsim : -((2 : ℝ) * ((c + 1) / (2 * b)) * b) + c = -1 := by
          field_simp [hbne]
          ring
        rw [hsim] at hbad
        linarith
      simp [hb0, ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have ht : 0 ≤ (b / a) ^ 2 * a - 2 * (b / a) * b + c := hquad (b / a)
      have hsim : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hsim] at ht
      have hle : b ^ 2 / a ≤ c := sub_nonneg.mp ht
      rw [mul_comm]
      exact (div_le_iff₀ ha_pos).mp hle
  by_cases h0 : ‖D f‖ = 0
  · have hc_nn : 0 ≤ c := by simpa [c, RCLike.re_to_complex] using hD.re_inner_nonneg_left f
    simpa [h0] using hc_nn
  · have hsq_pos : 0 < ‖D f‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) 2
    have h4 : (‖D f‖ ^ 2) * (‖D f‖ ^ 2) ≤ (‖D f‖ ^ 2) * c := by
      calc
        (‖D f‖ ^ 2) * (‖D f‖ ^ 2) = b ^ 2 := by dsimp only [b]; ring
        _ ≤ a * c := hdisc
        _ ≤ (‖D f‖ ^ 2) * c := by
          have hc_nn : 0 ≤ c := by
            simpa [c, RCLike.re_to_complex] using hD.re_inner_nonneg_left f
          exact mul_le_mul_of_nonneg_right ha_le hc_nn
    exact le_of_mul_le_mul_left h4 hsq_pos

/-- Second RKHS convergence theorem (`T:conv-2-rkhs`): if `‖M_{φ_n}‖ ≤ 1` for all `n` and the
partial products `Φ_n = rkhsPartialProd φ n` converge pointwise to a multiplier `Φlim` of `H`,
then `f = Φlim M_{Φlim}^* f + ∑_{n=0}^{∞} Φ_n Q_{φ_n} M_{Φ_n}^* f` in `H`. -/
theorem rkhs_conv_two {φ : ℕ → X → ℂ}
    (hφ : ∀ n, RKHS.IsMultiplier H (φ n))
    (hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1)
    {Φlim : X → ℂ} (hΦlim : RKHS.IsMultiplier H Φlim)
    (hlim : ∀ x : X, Tendsto (fun n ↦ rkhsPartialProd φ n x) atTop (𝓝 (Φlim x)))
    (f : H) :
    Tendsto
      (fun N : ℕ ↦
        RKHS.multiplierOp H hΦlim ((RKHS.multiplierOp H hΦlim).adjoint f) +
          ∑ n ∈ Finset.range N,
            RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
              (rkhsQ (hφ n)
                ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)))
      atTop (𝓝 f) := by
  let M : ℕ → H →L[ℂ] H := fun n ↦ RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
  let P : ℕ → H →L[ℂ] H := fun n ↦ rkhsP (isMultiplier_rkhsPartialProd hφ n)
  have hP_antitone : Antitone P := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [ContinuousLinearMap.le_def]
    have hdiff : P n - P (n + 1) =
        M n ∘L rkhsQ (hφ n) ∘L (M n).adjoint := by
      dsimp only [P]
      rw [rkhsP_def, rkhsP_def, adjoint_multiplierOp_rkhsPartialProd_succ hφ n,
        multiplierOp_rkhsPartialProd_succ hφ n, rkhsQ_def]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      dsimp only [M]
      simp [ContinuousLinearMap.mul_def]
    rw [hdiff]
    exact (isPositive_rkhsQ_of_norm_le_one (hφ n) (hnorm n)).conj_adjoint (M n)
  have hP_re : ∀ n (y : H), (⟪P n y, y⟫_ℂ).re = ‖(M n).adjoint y‖ ^ 2 := fun n y ↦ by
    dsimp only [P, M]
    rw [rkhsP_apply, ← ContinuousLinearMap.adjoint_inner_right,
      RCLike.re_to_complex.symm, inner_self_eq_norm_sq]
  have hP_le_norm : ∀ n (y : H), (⟪P n y, y⟫_ℂ).re ≤ ‖y‖ ^ 2 := fun n y ↦ by
    rw [hP_re n y]
    have h1 : ‖(M n).adjoint y‖ ≤ ‖y‖ := by
      calc
        ‖(M n).adjoint y‖ ≤ ‖(M n).adjoint‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖M n‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (norm_multiplierOp_rkhsPartialProd_le_one hφ hnorm n)
            (norm_nonneg _)
        _ = ‖y‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  let a : ℕ → ℝ := fun n ↦ ‖(M n).adjoint f‖ ^ 2
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hpos :=
      (ContinuousLinearMap.le_def.mp (hP_antitone (Nat.le_succ n))).re_inner_nonneg_left f
    rw [sub_apply, inner_sub_left, RCLike.re_to_complex, Complex.sub_re,
      hP_re n f, hP_re (n + 1) f] at hpos
    exact sub_nonneg.mp hpos
  have ha_cauchy : CauchySeq a :=
    (tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩).cauchySeq
  have hP_cauchy : CauchySeq (fun n ↦ P n f) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp ha_cauchy (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_pos : (P N - P n).IsPositive :=
      ContinuousLinearMap.le_def.mp (hP_antitone hn)
    have hdiff_le : ∀ y : H, (⟪(P N - P n) y, y⟫_ℂ).re ≤ ‖y‖ ^ 2 := fun y ↦ by
      rw [sub_apply, inner_sub_left, Complex.sub_re]
      linarith [hP_le_norm N y, hP_re n y, sq_nonneg ‖(M n).adjoint y‖]
    have hnorm_sq : ‖P N f - P n f‖ ^ 2 ≤ a N - a n := by
      have hcs := norm_apply_sq_le_re_inner_of_isPositive_le_one hdiff_pos hdiff_le f
      rw [sub_apply, inner_sub_left, Complex.sub_re, hP_re N f, hP_re n f] at hcs
      exact hcs
    have hadist : a N - a n < ε ^ 2 := by
      have hd := hN n hn
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha_anti hn))] at hd
      exact hd
    rw [dist_comm, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm_sq.trans_lt hadist)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hP_cauchy
  have hadj_tend := tendsto_adjoint_rkhsPartialProd hφ hnorm hΦlim hlim f
  have hL_eq : L = RKHS.multiplierOp H hΦlim ((RKHS.multiplierOp H hΦlim).adjoint f) := by
    refine RKHS.ext fun x ↦ ?_
    have hlhs : Tendsto (fun n ↦ ⟪RKHS.kerFun H x 1, P n f⟫_ℂ) atTop
        (𝓝 ⟪RKHS.kerFun H x 1, L⟫_ℂ) :=
      tendsto_const_nhds.inner hL
    have hrhs_eq : ∀ n : ℕ, ⟪RKHS.kerFun H x 1, P n f⟫_ℂ =
        ⟪(M n).adjoint (RKHS.kerFun H x 1), (M n).adjoint f⟫_ℂ := fun n ↦ by
      dsimp only [P, M]
      rw [rkhsP_apply]
      exact (ContinuousLinearMap.adjoint_inner_left (M n) ((M n).adjoint f)
        (RKHS.kerFun H x 1)).symm
    have hker_tend :
        Tendsto (fun n ↦ (M n).adjoint (RKHS.kerFun H x 1)) atTop
          (𝓝 ((RKHS.multiplierOp H hΦlim).adjoint (RKHS.kerFun H x 1))) := by
      simp_rw [M, RKHS.adjoint_multiplierOp_kerFun]
      exact ((continuous_star.tendsto _).comp (hlim x)).smul tendsto_const_nhds
    have hrhs : Tendsto (fun n ↦ ⟪RKHS.kerFun H x 1, P n f⟫_ℂ) atTop
        (𝓝 ⟪(RKHS.multiplierOp H hΦlim).adjoint (RKHS.kerFun H x 1),
          (RKHS.multiplierOp H hΦlim).adjoint f⟫_ℂ) :=
      (hker_tend.inner hadj_tend).congr fun n ↦ (hrhs_eq n).symm
    have heq := tendsto_nhds_unique hlhs hrhs
    rw [ContinuousLinearMap.adjoint_inner_left] at heq
    simpa [RKHS.kerFun_inner] using heq
  rw [hL_eq] at hL
  have hlim_add :
      Tendsto
        (fun N : ℕ ↦
          RKHS.multiplierOp H hΦlim ((RKHS.multiplierOp H hΦlim).adjoint f) +
            (f - P N f))
        atTop (𝓝 f) := by
    have hdiff := (tendsto_const_nhds (x := f)).sub hL
    have hadd := tendsto_const_nhds
        (x := RKHS.multiplierOp H hΦlim ((RKHS.multiplierOp H hΦlim).adjoint f)) |>.add hdiff
    simpa [sub_self, add_zero] using hadd
  refine hlim_add.congr fun N ↦ ?_
  have hexp := rkhs_partial_expansion hφ f N
  have hsub_eq : f - P N f = ∑ n ∈ Finset.range N,
      RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
        (rkhsQ (hφ n)
          ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)) :=
    sub_eq_of_eq_add hexp
  rw [hsub_eq]

end Convergence

section Witness

/-- Non-degenerate witness instantiating `rkhs_conv_one` on the classical Hardy space
`Complex.WeightedHardySpace (fun _ ↦ 1)` with `WeightedHardySpace.rkhs`, constant contraction
`φ _ _ = 1 / 2`, and nonzero element `monomial _ 0`. -/
theorem weightedHardy_rkhs_witness :
    let w : ℕ → ℝ := fun _ ↦ 1
    let H := Complex.WeightedHardySpace w
    let _ : RKHS ℂ H ℂ ℂ := Complex.WeightedHardySpace.rkhs w
    let φ : ℕ → ℂ → ℂ := fun _ _ ↦ (1 / 2 : ℂ)
    let hφ : ∀ n, RKHS.IsMultiplier H (φ n) := fun _ ↦ RKHS.isMultiplier_const H (1 / 2)
    let f : H := Complex.WeightedHardySpace.monomial w 0
    f ≠ 0 ∧
      (∀ z : ℂ, Tendsto (fun n ↦ rkhsPartialProd φ n z) atTop (𝓝 0)) ∧
      Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
            (rkhsQ (hφ n)
              ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)))
        atTop (𝓝 f) := by
  let w : ℕ → ℝ := fun _ ↦ 1
  let H := Complex.WeightedHardySpace w
  let _ : RKHS ℂ H ℂ ℂ := Complex.WeightedHardySpace.rkhs w
  let φ : ℕ → ℂ → ℂ := fun _ _ ↦ (1 / 2 : ℂ)
  let hφ : ∀ n, RKHS.IsMultiplier H (φ n) := fun _ ↦ RKHS.isMultiplier_const H (1 / 2)
  let f : H := Complex.WeightedHardySpace.monomial w 0
  have hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1 := fun n ↦ by
    rw [RKHS.multiplierOp_const H (1 / 2)]
    calc
      ‖(1 / 2 : ℂ) • (1 : H →L[ℂ] H)‖
          ≤ ‖(1 / 2 : ℂ)‖ * ‖(1 : H →L[ℂ] H)‖ := norm_smul_le _ _
      _ ≤ (1 / 2 : ℝ) * 1 := by
        have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hc]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ ≤ 1 := by norm_num
  have hlim : ∀ z : ℂ, Tendsto (fun n ↦ rkhsPartialProd φ n z) atTop (𝓝 0) := fun z ↦ by
    have hpow : ∀ n : ℕ, rkhsPartialProd φ n z = (1 / 2 : ℂ) ^ n := fun n ↦ by
      rw [rkhsPartialProd_apply]
      simp [φ]
    simp_rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  exact ⟨Complex.WeightedHardySpace.monomial_ne_zero w 0, hlim,
    rkhs_conv_one hφ hnorm hlim f⟩

section ConvTwoWitness

attribute [local simp] Pi.one_def

/-- Joint non-degenerate witness instantiating `rkhs_conv_two` on
`Complex.WeightedHardySpace (fun _ ↦ 1)` with nonzero limit multiplier `Φlim _ = 1 / 2`. -/
theorem weightedHardy_rkhs_conv_two_witness :
    let w : ℕ → ℝ := fun _ ↦ 1
    let H := Complex.WeightedHardySpace w
    let _ : RKHS ℂ H ℂ ℂ := Complex.WeightedHardySpace.rkhs w
    let φ : ℕ → ℂ → ℂ := fun n _ ↦ if n = 0 then (1 / 2 : ℂ) else 1
    let hφ : ∀ n, RKHS.IsMultiplier H (φ n) := fun n ↦
      if hn : n = 0 then by simpa [φ, hn] using RKHS.isMultiplier_const H (1 / 2)
      else by simpa [φ, hn] using RKHS.isMultiplier_one H
    let Φlim : ℂ → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let hΦlim : RKHS.IsMultiplier H Φlim := RKHS.isMultiplier_const H (1 / 2)
    let f : H := Complex.WeightedHardySpace.monomial w 0
    f ≠ 0 ∧ Φlim ≠ 0 ∧
      (∀ z : ℂ, Tendsto (fun n ↦ rkhsPartialProd φ n z) atTop (𝓝 (Φlim z))) ∧
      Tendsto
        (fun N : ℕ ↦
          RKHS.multiplierOp H hΦlim ((RKHS.multiplierOp H hΦlim).adjoint f) +
            ∑ n ∈ Finset.range N,
              RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)
                (rkhsQ (hφ n)
                  ((RKHS.multiplierOp H (isMultiplier_rkhsPartialProd hφ n)).adjoint f)))
        atTop (𝓝 f) := by
  let w : ℕ → ℝ := fun _ ↦ 1
  let H := Complex.WeightedHardySpace w
  let _ : RKHS ℂ H ℂ ℂ := Complex.WeightedHardySpace.rkhs w
  let φ : ℕ → ℂ → ℂ := fun n _ ↦ if n = 0 then (1 / 2 : ℂ) else 1
  let hφ : ∀ n, RKHS.IsMultiplier H (φ n) := fun n ↦
    if hn : n = 0 then by simpa [φ, hn] using RKHS.isMultiplier_const H (1 / 2)
    else by simpa [φ, hn] using RKHS.isMultiplier_one H
  let Φlim : ℂ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let hΦlim : RKHS.IsMultiplier H Φlim := RKHS.isMultiplier_const H (1 / 2)
  let f : H := Complex.WeightedHardySpace.monomial w 0
  have hnorm : ∀ n, ‖RKHS.multiplierOp H (hφ n)‖ ≤ 1 := fun n ↦ by
    by_cases hn : n = 0
    · have heq : RKHS.multiplierOp H (hφ n) =
          RKHS.multiplierOp H (RKHS.isMultiplier_const H (1 / 2)) :=
        RKHS.multiplierOp_congr _ _ fun _ ↦ by simp [φ, hn]
      rw [heq, RKHS.multiplierOp_const H (1 / 2)]
      calc
        ‖(1 / 2 : ℂ) • (1 : H →L[ℂ] H)‖
            ≤ ‖(1 / 2 : ℂ)‖ * ‖(1 : H →L[ℂ] H)‖ := norm_smul_le _ _
        _ ≤ (1 / 2 : ℝ) * 1 := by
          have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [hc]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
        _ ≤ 1 := by norm_num
    · have heq : RKHS.multiplierOp H (hφ n) =
          RKHS.multiplierOp H (RKHS.isMultiplier_one H) :=
        RKHS.multiplierOp_congr _ _ fun _ ↦ by simp [φ, hn]
      rw [heq, RKHS.multiplierOp_one]
      exact ContinuousLinearMap.norm_id_le
  have hlim : ∀ z : ℂ, Tendsto (fun n ↦ rkhsPartialProd φ n z) atTop (𝓝 (Φlim z)) := fun z ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    induction n, hn using Nat.le_induction with
    | base => simp [rkhsPartialProd_succ, φ, Φlim]
    | succ n hn ih =>
      have hn0 : n ≠ 0 := by omega
      dsimp only [φ] at ih ⊢
      rw [rkhsPartialProd_succ, Pi.mul_apply, ih]
      simp [hn0, Φlim]
  have hΦne : Φlim ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    norm_num [Φlim] at h00
  exact ⟨Complex.WeightedHardySpace.monomial_ne_zero w 0, hΦne, hlim,
    rkhs_conv_two hφ hnorm hΦlim hlim f⟩

end ConvTwoWitness

end Witness

end Papers.arxiv_2310_01269
