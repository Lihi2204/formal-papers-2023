module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.RicciBlocks

/-!
# Mechanical Curvature Norm and Unified Appendix B Horizontal Remainder

Defines `mechCurvSq` ($\mathscr F^2$, `main.tex` line 1457) and `twistedMechCurvSq`, proves
gauge invariance `twistedMechCurvSq_eq_mechCurvSq`, establishes horizontal-derivative and
twisted-metric contraction identities (`horizDeriv_twistedMetric_eq`,
`sum_twistedMetricInv_mul_horizDeriv_twistedMetric`), and evaluates the unified Appendix B
horizontal remainder contraction $h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C}$ together
with its four-block splitting under standard Lean axioms.

## Main declarations

- `horizDeriv_twistedMetric_symm`, `horizDeriv_twistedMetric_eq`,
  `diffAt_horizDeriv_twistedMetric`, `mdiffAt_horizDeriv_twistedMetric`,
  `sum_twistedMetricInv_mul_horizDeriv_twistedMetric`,
  `sum_twistedMetricInv_mul_twistedMetric_mul_twistedMetric`.
- `mechCurvSq`, `twistedMechCurvSq`, `twistedMechCurvSq_eq_mechCurvSq`.
- `checkGamma_T3_eq`, `checkRicciRemainder_expanded`.
- `sum_horizMetricInv_checkRicciRemainder`, `sum_horizMetricInv_checkRicciRemainder_eq_blocks`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 3.3 (lines 1302, 1457), Appendix B (lines 1646–1841).

## Formalization notes

None (see `RicciRemaindersBlocks.lean` for Appendix B mixed-trace and typo items).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section RicciRemainders

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic, calculus, and contraction helpers -/

private lemma sum_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    ∑ i, c * f i = c * ∑ i, f i := (Finset.mul_sum Finset.univ f c).symm

private lemma sum2_const_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (f : ι → κ → ℝ) :
    ∑ i, ∑ j, c * f i j = c * ∑ i, ∑ j, f i j := by simp_rw [sum_const_mul]

private lemma sum2_mul_const_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ)
    (a f : ι → κ → ℝ) : ∑ i, ∑ j, a i j * (c * f i j) = c * ∑ i, ∑ j, a i j * f i j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (Finset.mul_sum ..).symm

private lemma mul_const_mul (c a b : ℝ) : a * (c * b) = c * (a * b) := by ring

private lemma sum_mul_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_comm_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_comm_2_2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (sum_comm_2_1 fun a b c ↦ ∑ d, f a b c d).trans (Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_1 _)

private lemma diffAt_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma sum_hInv_left_projN_mul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (I C : Idx nP nV) (t : ℝ) :
    ∑ A, horizMetricInv S x A C * (projN S x I A * t) = horizMetricInv S x I C * t := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, horizMetricInv_symm S ((mem_fullDomain S x).mp hx) _ C,
    sum_horizMetricInv_mul_projN S hx C I]

private lemma sum_hInv_projN_mul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (B R : Idx nP nV) (t : ℝ) :
    ∑ C, horizMetricInv S x B C * (projN S x R C * t) = horizMetricInv S x B R * t := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_horizMetricInv_mul_projN S hx B R]

private lemma sum_projN_hInv_mul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (S' R'' : Idx nP nV) (t : ℝ) :
    ∑ P', projN S x S' P' * (horizMetricInv S x P' R'' * t) = horizMetricInv S x S' R'' * t := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_projN_mul_horizMetricInv S hx S' R'']

private lemma sum_idx_pair_blocks (f : Idx nP nV → Idx nP nV → ℝ) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV, f A C) =
      (∑ A : Fin nP, ∑ C : Fin nP, f (Sum.inl A) (Sum.inl C)) +
      (∑ A : Fin nP, ∑ b : Fin nV, f (Sum.inl A) (Sum.inr b)) +
      (∑ b : Fin nV, ∑ A : Fin nP, f (Sum.inr b) (Sum.inl A)) +
      (∑ c : Fin nV, ∑ b : Fin nV, f (Sum.inr c) (Sum.inr b)) := by
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring

/-! ### 1. Horizontal derivatives and contractions of `twistedMetric` -/

/-- Symmetry of `horizDeriv` applied to the twisted orbit metric $\tilde d_{ij}$ on
`fullDomain S`. -/
theorem horizDeriv_twistedMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (B : Idx nP nV) (a : G) (i j : Fin nG) :
    horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b i j) x a =
      horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b j i) x a := by
  have heq : ∀ y ∈ fullDomain S, ∀ b, twistedMetric S.basis (orbitMetric S y) b i j =
      twistedMetric S.basis (orbitMetric S y) b j i := fun y hy b ↦
    (twistedMetric_symm S.basis (Matrix.ext fun r s ↦
      orbitMetric_symm S ((mem_fullDomain S y).mp hy) s r) b).apply j i
  simp_rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T B * ·) ?_
  have hp := pderiv_congr_of_eventuallyEq T
    (by filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy; exact heq y hy a)
  simp_rw [leftField_def, show (fun b ↦ twistedMetric S.basis (orbitMetric S x) b i j) =
    fun b ↦ twistedMetric S.basis (orbitMetric S x) b j i from funext (heq x hx), hp]

/-- Explicit expansion of $H_{\tilde B} \tilde d_{\mu\nu}$ in terms of $\partial d_{\mu'\nu'}$,
$\rho(a)$, $\tilde{\mathscr A}$, and $c^\varphi_{\alpha\mu}$ on `fullDomain S`. -/
theorem horizDeriv_twistedMetric_eq (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (B : Idx nP nV) (a : G) (μ ν : Fin nG) :
    horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a =
      ∑ T : Idx nP nV, projN S x T B * ((∑ μ', ∑ ν', adMatrix S.basis a μ' μ *
          adMatrix S.basis a ν' ν * pderiv T (fun y ↦ orbitMetric S y μ' ν') x) -
        ∑ α, twistedMechConn S x a α T * ∑ φ, (structConst S.basis φ α μ *
          twistedMetric S.basis (orbitMetric S x) a φ ν + structConst S.basis φ α ν *
          twistedMetric S.basis (orbitMetric S x) a μ φ)) := by
  have hd (μ' ν') := diffAt_two S hx ((contDiffOn_orbitMetric_entry S μ' ν').of_le (by norm_num))
  rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T B * ·) ?_
  have hp : pderiv T (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) x = ∑ μ', ∑ ν',
      adMatrix S.basis a μ' μ * adMatrix S.basis a ν' ν *
        pderiv T (fun y ↦ orbitMetric S y μ' ν') x := by
    rw [show (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) = fun y ↦ ∑ μ', ∑ ν',
        (adMatrix S.basis a μ' μ * adMatrix S.basis a ν' ν) * orbitMetric S y μ' ν' from
        funext fun _ ↦ twistedMetric_apply ..,
      pderiv_sum Finset.univ T fun _ _ ↦ DifferentiableAt.fun_sum fun _ _ ↦ (hd _ _).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ (pderiv_sum Finset.univ T fun _ _ ↦
      (hd _ _).const_mul _).trans (Finset.sum_congr rfl fun _ _ ↦ pderiv_const_mul T _ _ x)
  rw [hp]; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [leftField_def, leftDeriv_twistedMetric]

/-- Coordinate differentiability of $y \mapsto (H_{\tilde B} \tilde d_{\mu\nu})(y, a)$ on
`fullDomain S`. -/
theorem diffAt_horizDeriv_twistedMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (B : Idx nP nV) (μ ν : Fin nG) :
    DifferentiableAt ℝ (fun y ↦
      horizDeriv S B (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c μ ν) y a) x := by
  have h3 {φ} (hφ : ContDiffOn ℝ 3 φ (fullDomain S)) := diffAt_two S hx (hφ.of_le (by norm_num))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact horizDeriv_twistedMetric_eq S hy B a μ ν)
  refine DifferentiableAt.fun_sum fun T _ ↦ (diffAt_two S hx (contDiffOn_projN_entry S T B)).mul
    ((DifferentiableAt.fun_sum fun μ' _ ↦ DifferentiableAt.fun_sum fun ν' _ ↦
      ((differentiableAt_const _).mul (diffAt_two S hx (contDiffOn_pderiv (isOpen_fullDomain S)
        (show ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) (fun z ↦ orbitMetric S z μ' ν') (fullDomain S)
          from contDiffOn_orbitMetric_entry S μ' ν') T)))).sub
    (DifferentiableAt.fun_sum fun α _ ↦ (h3 (contDiffOn_twistedMechConn_coord S a α T)).mul
      (DifferentiableAt.fun_sum fun φ _ ↦
        ((differentiableAt_const _).mul (h3 (contDiffOn_twistedMetric_coord S a φ ν))).add
        ((differentiableAt_const _).mul (h3 (contDiffOn_twistedMetric_coord S a μ φ))))))

/-- Group manifold differentiability of $b \mapsto (H_{\tilde B} \tilde d_{\mu\nu})(x, b)$ on
`fullDomain S`. -/
theorem mdiffAt_horizDeriv_twistedMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (B : Idx nP nV) (μ ν : Fin nG) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦
      horizDeriv S B (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c μ ν) x b) a := by
  rw [show (fun b ↦ horizDeriv S B (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c μ ν) x b) =
      _ from funext fun b ↦ horizDeriv_twistedMetric_eq S hx B b μ ν]
  exact ((ContMDiff.sum fun T _ ↦ contMDiff_const.mul ((ContMDiff.sum fun μ' _ ↦
    ContMDiff.sum fun ν' _ ↦ ((contMDiff_adMatrix_entry S.basis μ' μ).mul
      (contMDiff_adMatrix_entry S.basis ν' ν)).mul contMDiff_const).sub
    (ContMDiff.sum fun α _ ↦ (contMDiff_twistedMechConn S x α T).mul (ContMDiff.sum fun φ _ ↦
      (contMDiff_const.mul (contMDiff_twistedMetric S x φ ν)).add
        (contMDiff_const.mul (contMDiff_twistedMetric S x μ φ)))))).mdifferentiable
    (by simp) a)

/-- Unimodular trace identity (`main.tex` line 1302):
$\sum_{\alpha,\beta} \tilde d^{\alpha\beta} H_{\tilde C} \tilde d_{\alpha\beta} =
\sigma_{\tilde C}$. -/
theorem sum_twistedMetricInv_mul_horizDeriv_twistedMetric
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (C : Idx nP nV) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α β) x a =
      sigmaDeriv S x C := by
  have htr := sum_checkGamma_inr_diag_inl S hx a C
  simp_rw [checkGamma_inr_inr_inl, sum_const_mul] at htr; linarith

/-- Inverse–metric contraction on twisted orbit metrics:
$\sum_{\alpha,\beta} \tilde d^{\alpha\beta} \tilde d_{\beta\sigma} \tilde d_{\alpha\epsilon} =
\tilde d_{\sigma\epsilon}$. -/
theorem sum_twistedMetricInv_mul_twistedMetric_mul_twistedMetric
    (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (σ ε : Fin nG) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      twistedMetric S.basis (orbitMetric S x) a β σ *
      twistedMetric S.basis (orbitMetric S x) a α ε =
      twistedMetric S.basis (orbitMetric S x) a σ ε := by
  have hs (α) := sum_twistedMetricInv_mul_twistedMetric S.basis
    (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S x).mp hx)) a α σ
  simp_rw [← Finset.sum_mul, hs]; simp

/-! ### 2. Mechanical curvature norm squared (`main.tex` line 1457) -/

/-- Squared norm of the mechanical curvature 2-form (`main.tex` line 1457):
$\mathscr F^2 = h^{\tilde A' \tilde B'} h^{\tilde C' \tilde D'} d_{\mu\nu}
\mathscr F^\mu_{\tilde A' \tilde C'} \mathscr F^\nu_{\tilde B' \tilde D'}$. -/
def mechCurvSq (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ C' : Idx nP nV, ∑ D' : Idx nP nV,
    ∑ μ : Fin nG, ∑ ν : Fin nG,
      horizMetricInv S x A' B' * horizMetricInv S x C' D' * orbitMetric S x μ ν *
        mechCurv S x μ A' C' * mechCurv S x ν B' D'

/-- Defining formula for `mechCurvSq`. -/
theorem mechCurvSq_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    mechCurvSq S x = ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ C' : Idx nP nV, ∑ D' : Idx nP nV,
      ∑ μ : Fin nG, ∑ ν : Fin nG,
        horizMetricInv S x A' B' * horizMetricInv S x C' D' * orbitMetric S x μ ν *
          mechCurv S x μ A' C' * mechCurv S x ν B' D' := by rw [mechCurvSq]

/-- Adjoint-twisted mechanical curvature norm squared
$h^{\tilde A' \tilde B'} h^{\tilde C' \tilde D'} \tilde d_{\alpha\beta}(a)
\tilde{\mathscr F}^\alpha_{\tilde A' \tilde C'}(x, a)
\tilde{\mathscr F}^\beta_{\tilde B' \tilde D'}(x, a)$. -/
def twistedMechCurvSq (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G) : ℝ :=
  ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ C' : Idx nP nV, ∑ D' : Idx nP nV,
    ∑ α : Fin nG, ∑ β : Fin nG,
      horizMetricInv S x A' B' * horizMetricInv S x C' D' *
        twistedMetric S.basis (orbitMetric S x) a α β *
        twistedMechCurv S x a α A' C' * twistedMechCurv S x a β B' D'

/-- Defining formula for `twistedMechCurvSq`. -/
theorem twistedMechCurvSq_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G) :
    twistedMechCurvSq S x a =
      ∑ A' : Idx nP nV, ∑ B' : Idx nP nV, ∑ C' : Idx nP nV, ∑ D' : Idx nP nV,
        ∑ α : Fin nG, ∑ β : Fin nG,
          horizMetricInv S x A' B' * horizMetricInv S x C' D' *
            twistedMetric S.basis (orbitMetric S x) a α β *
            twistedMechCurv S x a α A' C' * twistedMechCurv S x a β B' D' := by
  rw [twistedMechCurvSq]

/-- Adjoint-invariance of the mechanical curvature norm squared on `fullDomain S`:
`twistedMechCurvSq S x a = mechCurvSq S x`. -/
theorem twistedMechCurvSq_eq_mechCurvSq (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) : twistedMechCurvSq S x a = mechCurvSq S x := by
  rw [twistedMechCurvSq_def, mechCurvSq_def]
  refine Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦
    Finset.sum_congr rfl fun C' _ ↦ Finset.sum_congr rfl fun D' _ ↦ ?_
  have hin : (∑ α, ∑ β, twistedMetric S.basis (orbitMetric S x) a α β *
        twistedMechCurv S x a α A' C' * twistedMechCurv S x a β B' D') =
      ∑ μ, ∑ ν, orbitMetric S x μ ν * mechCurv S x μ A' C' * mechCurv S x ν B' D' := by
    have hexp (α β) : twistedMetric S.basis (orbitMetric S x) a α β *
          twistedMechCurv S x a α A' C' * twistedMechCurv S x a β B' D' =
        ∑ μ, ∑ ν, ∑ μ', ∑ ν', (adMatrix S.basis a μ α * adMatrixInv S.basis a α μ') *
          (adMatrix S.basis a ν β * adMatrixInv S.basis a β ν') *
          (orbitMetric S x μ ν * mechCurv S x μ' A' C' * mechCurv S x ν' B' D') := by
      rw [twistedMetric_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [twistedMechCurv_eq_sum_adMatrixInv_mechCurv S hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]
    rw [(sum_comm_2_2 _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      sum_comm_2_2 _)]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have hf (μ' ν') : (∑ α, ∑ β, (adMatrix S.basis a μ α * adMatrixInv S.basis a α μ') *
        (adMatrix S.basis a ν β * adMatrixInv S.basis a β ν') *
        (orbitMetric S x μ ν * mechCurv S x μ' A' C' * mechCurv S x ν' B' D')) =
        (∑ α, adMatrix S.basis a μ α * adMatrixInv S.basis a α μ') *
        (∑ β, adMatrix S.basis a ν β * adMatrixInv S.basis a β ν') *
        (orbitMetric S x μ ν * mechCurv S x μ' A' C' * mechCurv S x ν' B' D') := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hf, sum_adMatrix_mul_adMatrixInv]; simp
  simpa only [Finset.mul_sum, mul_assoc] using
    congrArg (horizMetricInv S x A' B' * horizMetricInv S x C' D' * ·) hin

/-! ### 3. Unified horizontal remainder contraction (`main.tex` lines 1646–1841) -/

/-- Quadratic mechanical-curvature expansion of
$\sum_{\tilde P', \mu} \check\Gamma^\mu_{\tilde P' \tilde V}
\check\Gamma^{\tilde P'}_{\tilde U \mu}$ on `fullDomain S`. -/
theorem checkGamma_T3_eq (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (U V : Idx nP nV) :
    (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl V) *
          checkGamma S x a (Sum.inl P') (Sum.inl U) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ S'' : Idx nP nV, projN S x S'' U * ∑ R' : Idx nP nV, projN S x R' V *
        ∑ S' : Idx nP nV, ∑ R'' : Idx nP nV, ∑ μ : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x S' R'' * twistedMechCurv S x a μ R' S' *
            twistedMechCurv S x a σ S'' R'' *
            twistedMetric S.basis (orbitMetric S x) a μ σ := by
  let f (μ : Fin nG) (S' : Idx nP nV) :=
    ∑ R', projN S x R' V * twistedMechCurv S x a μ R' S'
  let g (μ : Fin nG) (R'' : Idx nP nV) :=
    ∑ S'', ∑ σ, projN S x S'' U * twistedMechCurv S x a σ S'' R'' *
      twistedMetric S.basis (orbitMetric S x) a μ σ
  have hf1 (μ : Fin nG) (P' : Idx nP nV) :
      checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl V) =
        (1 / 2 : ℝ) * ∑ S', projN S x S' P' * f μ S' := by
    rw [checkGamma_inr_inl_inl, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun R' _ ↦ ?_
    rw [twistedMechCurv_antisymm S x a μ S' R']; ring
  have hg1 (μ : Fin nG) (P' : Idx nP nV) :
      checkGamma S x a (Sum.inl P') (Sum.inl U) (Sum.inr μ) =
        (1 / 2 : ℝ) * ∑ R'', horizMetricInv S x P' R'' * g μ R'' := by
    rw [checkGamma_inl_inl_inr]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R'' _ ↦ ?_; dsimp only [g]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm (P' : Idx nP nV) (μ : Fin nG) :
      checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl V) *
          checkGamma S x a (Sum.inl P') (Sum.inl U) (Sum.inr μ) =
        (1 / 4 : ℝ) * ∑ S', ∑ R'', projN S x S' P' * (horizMetricInv S x P' R'' *
          (f μ S' * g μ R'')) := by
    rw [hf1, hg1]; have h := sum_mul_sum (fun S' ↦ projN S x S' P' * f μ S')
      (fun R'' ↦ horizMetricInv S x P' R'' * g μ R'')
    rw [show (1 / 2 : ℝ) * (∑ S', projN S x S' P' * f μ S') *
        ((1 / 2 : ℝ) * (∑ R'', horizMetricInv S x P' R'' * g μ R'')) =
      (1 / 4 : ℝ) * ((∑ S', projN S x S' P' * f μ S') *
        (∑ R'', horizMetricInv S x P' R'' * g μ R'')) by ring, h]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, sum2_const_mul]; congr 1; rw [Finset.sum_comm]
  have hμ (μ : Fin nG) : (∑ P', ∑ S', ∑ R'', projN S x S' P' *
        (horizMetricInv S x P' R'' * (f μ S' * g μ R''))) =
      ∑ S'', projN S x S'' U * ∑ R', projN S x R' V * ∑ S', ∑ R'', ∑ σ,
        horizMetricInv S x S' R'' * twistedMechCurv S x a μ R' S' *
          twistedMechCurv S x a σ S'' R'' * twistedMetric S.basis (orbitMetric S x) a μ σ := by
    rw [Finset.sum_comm]
    have hc : (∑ S', ∑ P', ∑ R'', projN S x S' P' * (horizMetricInv S x P' R'' *
          (f μ S' * g μ R''))) = ∑ S', ∑ R'', horizMetricInv S x S' R'' * (f μ S' * g μ R'') :=
      Finset.sum_congr rfl fun S' _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun R'' _ ↦ sum_projN_hInv_mul S hx S' R'' _
    rw [hc]
    have hex (S' R'' : Idx nP nV) : horizMetricInv S x S' R'' * (f μ S' * g μ R'') =
        ∑ S'', ∑ R', ∑ σ, projN S x S'' U * (projN S x R' V * (horizMetricInv S x S' R'' *
          twistedMechCurv S x a μ R' S' * twistedMechCurv S x a σ S'' R'' *
          twistedMetric S.basis (orbitMetric S x) a μ σ)) := by
      dsimp only [f, g]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S'' _ ↦ Finset.sum_congr rfl fun R' _ ↦
        Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hex]; rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun S'' _ ↦ ?_
    rw [sum_comm_2_1]; simp_rw [sum_const_mul]
  simp_rw [hμ]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S'' _ ↦ ?_
  rw [sum_const_mul]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R' _ ↦ ?_
  rw [sum_const_mul]; congr 1
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

/-- Expanded representation of `checkRicciRemainder` on `fullDomain S` for unimodular `G`,
combining the $\check\Gamma^{\tilde D}_{\mu \tilde C} \check\Gamma^\mu_{\tilde A \tilde D}$
and $-\mathbb C^\mu_{\tilde A \tilde P} \check\Gamma^{\tilde P}_{\mu \tilde C}$ terms. -/
theorem checkRicciRemainder_expanded (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (A C : Idx nP nV) :
    checkRicciRemainder S x a A C =
      (1 / 2 : ℝ) * horizDeriv S A (fun y _ ↦ sigmaDeriv S y C) x a -
      (1 / 2 : ℝ) * (∑ E', checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) *
        sigmaDeriv S x E') +
      (1 / 4 : ℝ) * ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
        (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
          horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a) +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ)) +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl A) *
          checkGamma S x a (Sum.inl P') (Sum.inl C) (Sum.inr μ)) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (∑ μ : Fin nG, ∑ ν : Fin nG, checkGamma S x a (Sum.inr ν) (Sum.inr μ) (Sum.inl C) *
        checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inr ν)) =
      (1 / 4 : ℝ) * ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
        (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
          horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a) := by
    simp_rw [checkGamma_inr_inr_inl, checkGamma_inr_inl_inr]
    have hm (μ ν) : ((1 / 2 : ℝ) * ∑ α, twistedMetricInv S.basis (orbitMetricInv S x) a ν α *
          horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ α) x a) *
        ((1 / 2 : ℝ) * ∑ σ, twistedMetricInv S.basis (orbitMetricInv S x) a μ σ *
          horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν σ) x a) =
        (1 / 4 : ℝ) * ∑ α, ∑ σ,
          (twistedMetricInv S.basis (orbitMetricInv S x) a ν α *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α μ) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ σ *
            horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ ν) x a) := by
      simp_rw [horizDeriv_twistedMetric_symm S hx C a μ, horizDeriv_twistedMetric_symm S hx A a ν]
      rw [show ∀ u v : ℝ, (1 / 2 : ℝ) * u * ((1 / 2 : ℝ) * v) = (1 / 4 : ℝ) * (u * v) from
        fun _ _ ↦ by ring, sum_mul_sum]
    simp_rw [hm, sum2_const_mul]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
  have ht4 : (∑ μ : Fin nG, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inl C) *
          checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inl D')) =
      -(∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl A) *
          checkGamma S x a (Sum.inl P') (Sum.inl C) (Sum.inr μ)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun D' _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [← checkGamma_inl_inl_inr_symm, checkGamma_inr_inl_inl_antisymm S x a μ A D']; ring
  have ht8 : -(∑ P' : Idx nP nV, ∑ μ : Fin nG,
        frameStructConst S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') *
          checkGamma S x a (Sum.inl P') (Sum.inr μ) (Sum.inl C)) =
      2 * ∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl A) *
          checkGamma S x a (Sum.inl P') (Sum.inl C) (Sum.inr μ) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P' _ ↦ ?_; rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hf : frameStructConst S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') =
        2 * checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') := by
      rw [checkGamma_inr_inl_inl_eq_half_frameStructConst]; ring
    rw [hf, checkGamma_inr_inl_inl_antisymm S x a μ A P', ← checkGamma_inl_inl_inr_symm]; ring
  rw [checkRicciRemainder_eq_reduced S hx, hd]; linarith

/-- Unified Appendix B horizontal remainder contraction on `fullDomain S` for unimodular `G`:
$h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C}$ (`main.tex` lines 1646–1841). -/
theorem sum_horizMetricInv_checkRicciRemainder
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) =
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ E : Idx nP nV,
        horizMetricInv S x B C * horizChristoffel S x E B C * sigmaDeriv S x E +
      (1 / 4 : ℝ) * ∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
            horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a) +
      (1 / 2 : ℝ) * mechCurvSq S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have h1 : (∑ A, ∑ C, horizMetricInv S x A C *
        ((1 / 2 : ℝ) * horizDeriv S A (fun y _ ↦ sigmaDeriv S y C) x a)) =
      (1 / 2 : ℝ) * ∑ E, ∑ C, horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x := by
    simp_rw [horizDeriv_of_indep_group, mul_const_mul]; rw [sum2_const_mul]; congr 1
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun C _ ↦ ?_).trans Finset.sum_comm
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun E _ ↦ sum_hInv_left_projN_mul S hx E C _
  have h2 : (∑ A, ∑ C, horizMetricInv S x A C * ((1 / 2 : ℝ) * ∑ E',
        checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) * sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ B, ∑ C, ∑ E,
        horizMetricInv S x B C * horizChristoffel S x E B C * sigmaDeriv S x E := by
    simp_rw [checkGamma_inl_inl_inl, mul_const_mul]; rw [sum2_const_mul]; congr 1
    have hC (C : Idx nP nV) : (∑ A, horizMetricInv S x A C * ∑ E',
          (∑ B, projN S x B A * horizChristoffel S x E' C B) * sigmaDeriv S x E') =
        ∑ B, ∑ E, horizMetricInv S x B C * horizChristoffel S x E B C * sigmaDeriv S x E := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [sum_comm_2_1]
      refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun E _ ↦ ?_
      rw [sum_hInv_left_projN_mul S hx B C, horizChristoffel_symm S hxP E B C]
    rw [Finset.sum_comm]; simp_rw [hC]; exact Finset.sum_comm
  have hT3 : (∑ A, ∑ C, horizMetricInv S x A C * ∑ P', ∑ μ,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ)) =
      (1 / 4 : ℝ) * twistedMechCurvSq S x a := by
    have hPP (f : Idx nP nV → Idx nP nV → ℝ) :
        (∑ A, ∑ C, horizMetricInv S x A C *
          ∑ S'', projN S x S'' A * ∑ R', projN S x R' C * f S'' R') =
          ∑ S'', ∑ R', horizMetricInv S x S'' R' * f S'' R' := by
      have hA (C : Idx nP nV) : (∑ A, horizMetricInv S x A C * ∑ S'', projN S x S'' A *
            ∑ R', projN S x R' C * f S'' R') =
          ∑ S'', horizMetricInv S x S'' C * ∑ R', projN S x R' C * f S'' R' := by
        conv_lhs => arg 2; ext A; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S'' _ ↦ sum_hInv_left_projN_mul S hx S'' C _
      have hC (S'' : Idx nP nV) :
          (∑ C, horizMetricInv S x S'' C * ∑ R', projN S x R' C * f S'' R') =
          ∑ R', horizMetricInv S x S'' R' * f S'' R' := by
        conv_lhs => arg 2; ext C; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun R' _ ↦ sum_hInv_projN_mul S hx S'' R' _
      rw [Finset.sum_comm]; simp_rw [hA]; rw [Finset.sum_comm]; simp_rw [hC]
    simp_rw [checkGamma_T3_eq S hx, mul_const_mul]; rw [sum2_const_mul, hPP]; congr 1
    rw [twistedMechCurvSq_def]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' _ ↦ Finset.sum_congr rfl fun S'' _ ↦
      Finset.sum_congr rfl fun S' _ ↦ Finset.sum_congr rfl fun R'' _ ↦
        Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
      rw [horizMetricInv_symm S hxP S'' R']; ring
  have hsw : (∑ A, ∑ C, horizMetricInv S x A C * ∑ P', ∑ μ,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl A) *
          checkGamma S x a (Sum.inl P') (Sum.inl C) (Sum.inr μ)) =
      ∑ A, ∑ C, horizMetricInv S x A C * ∑ P', ∑ μ,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun A _ ↦ by
      rw [horizMetricInv_symm S hxP A C]
  have h3f := sum2_mul_const_mul (1 / 4 : ℝ) (horizMetricInv S x) fun A C ↦
    ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
      (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
        horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
      (twistedMetricInv S.basis (orbitMetricInv S x) a α σ *
        horizDeriv S A (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a)
  simp_rw [checkRicciRemainder_expanded S hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, hsw, hT3, h3f, twistedMechCurvSq_eq_mechCurvSq S hx a]; ring

/-- Four-block splitting of $h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C}$ into
`PP + PV + VP + VV` (`main.tex` lines 1646–1841). -/
theorem sum_horizMetricInv_checkRicciRemainder_eq_blocks (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) =
      (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        checkRicciRemainder S x a (Sum.inl A) (Sum.inl C)) +
      (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkRicciRemainder S x a (Sum.inl A) (Sum.inr b)) +
      (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        checkRicciRemainder S x a (Sum.inr b) (Sum.inl A)) +
      (∑ c : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr c) (Sum.inr b) *
        checkRicciRemainder S x a (Sum.inr c) (Sum.inr b)) :=
  sum_idx_pair_blocks _

end RicciRemainders

end Papers.arxiv_2302_06095

end
