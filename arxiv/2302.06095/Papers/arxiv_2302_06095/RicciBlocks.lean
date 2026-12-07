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

public import Papers.arxiv_2302_06095.NonholonomicChristoffel

/-!
# Nonholonomic Ricci Tensor, Block Decompositions, and Horizontal Curvature

Defines the nonholonomic Ricci tensor $\check R_{\mathscr A \mathscr C}$ (`checkRicci`), the
horizontal curvature tensor ${}^{\mathrm H}R_{\tilde S \tilde E \tilde C}{}^{\tilde M}$
(`horizCurvTensor`), the horizontal scalar curvature ${}^{\mathrm H}R_{\tilde\Sigma}$
(`horizScalarCurv`), and the horizontal and orbit block remainders (`checkRicciRemainder` and
`checkRicciRemainderOrbit`) of `arXiv:2302.06095v2`, proved under standard Lean axioms.

## Main declarations

- `checkRicci`, `horizCurvTensor`, `horizScalarCurv`, `horizScalarCurv_eq_blocks`.
- `checkRicciRemainder`, `checkRicciRemainder_eq_reduced`,
  `checkRicciRemainderOrbit`, `checkRicciRemainderOrbit_eq_reduced`.
- `sum_frameStructConst_inl_mul_projN`, `checkRicci_inl_inl`: unified structure–projector
  identity and horizontal block reduction.
- `checkRicci_PP`, `checkRicci_PV`, `checkRicci_VP`, `checkRicci_VV`, `checkRicci_GG`.
- `sum_nonholonomicMetricPseudoInv_eq_blocks`, `sum_nonholonomicMetricPseudoInv_checkRicci`:
  block contraction and scalar-curvature decomposition.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`): Section 3.2 (lines 1031–1219).

## Formalization notes

- `main.tex` line 1049 prints $\check\Gamma^E_{qC} \check\Gamma^q_{DC}$ for
  $\check\Gamma^E_{qC} \check\Gamma^q_{AE}$ (cf. lines 1090, 1121, 1150).
- `main.tex` line 1063 omits the $\mathcal V$-trace term
  $-\check\Gamma^\alpha_{AC} \check\Gamma^p_{p\alpha}$ (present in lines 1104, 1135, 1162, 1688).
- `main.tex` line 1094 prints $\check\Gamma^E_{AC}$ for $\check\Gamma^E_{Ab}$.
- `main.tex` line 1097 prints $\check\Gamma^B_{qB}$ for $\check\Gamma^B_{qb}$.
- `main.tex` line 1183 prints $\check\Gamma^B_{Db}\check\Gamma^D_{\alpha\beta} +
  \check\Gamma^B_{qb}\check\Gamma^q_{\alpha B}$ for $\check\Gamma^B_{D\beta}
  \check\Gamma^D_{\alpha B} + \check\Gamma^B_{q\beta}\check\Gamma^q_{\alpha B}$
  (cf. lines 1852, 1856).
- `main.tex` line 1212 omits the tilde on the raised `Idx nP nV` index $M$ in
  ${}^{\mathrm H}R_{...}{}^M$ (matching $N^{\tilde E}_M$) and adds a spurious tilde on $\tilde S$
  in $h^{Sb} N^{\tilde E}_M {}^{\mathrm H}R_{\tilde S \tilde E b}{}^M$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section RicciBlocks

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic and calculus helpers -/

private lemma sum_comm_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma diffAt_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma horizDeriv_congr_coord (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ}
    (hfg : ∀ y ∈ fullDomain S, ∀ b, f y b = g y b) (a : G) :
    horizDeriv S A f x a = horizDeriv S A g x a := by
  simp_rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T A * ·) ?_
  have hp : pderiv T (fun y ↦ f y a) x = pderiv T (fun y ↦ g y a) x :=
    pderiv_congr_of_eventuallyEq T
      (by filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy; exact hfg y hy a)
  simp_rw [leftField_def, show (fun b ↦ f x b) = fun b ↦ g x b from funext (hfg x hx), hp]

private lemma sum_horizMetricInv_left_mul_projN (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (S_idx C : Idx nP nV) :
    ∑ A, horizMetricInv S x A C * projN S x S_idx A = horizMetricInv S x S_idx C := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  calc ∑ A, horizMetricInv S x A C * projN S x S_idx A
      = ∑ A, horizMetricInv S x C A * projN S x S_idx A :=
        Finset.sum_congr rfl fun A _ ↦ by rw [horizMetricInv_symm S hxP A C]
    _ = horizMetricInv S x C S_idx := sum_horizMetricInv_mul_projN S hx C S_idx
    _ = horizMetricInv S x S_idx C := horizMetricInv_symm S hxP C S_idx

/-! ### 1. Nonholonomic Ricci tensor, horizontal curvature, and remainders -/

/-- Nonholonomic Ricci curvature tensor $\check R_{\mathscr A \mathscr C}(x, a)$ in the
horizontal-lift basis $(H_A, H_p, L_\alpha)$ (`main.tex` line 1036). -/
def checkRicci (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (A C : BundleIdx nP nV nG) : ℝ :=
  (∑ P, bundleDeriv S A (fun y b ↦ checkGamma S y b P P C) x a) -
  (∑ P, bundleDeriv S P (fun y b ↦ checkGamma S y b P A C) x a) +
  (∑ P, ∑ D, checkGamma S x a D P C * checkGamma S x a P A D) -
  (∑ E, checkGamma S x a E A C * (∑ P, checkGamma S x a P P E)) -
  (∑ P, ∑ E, frameStructConst S x a E A P * checkGamma S x a P E C)

/-- Defining formula for `checkRicci`. -/
theorem checkRicci_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (A C : BundleIdx nP nV nG) : checkRicci S x a A C =
      (∑ P, bundleDeriv S A (fun y b ↦ checkGamma S y b P P C) x a) -
      (∑ P, bundleDeriv S P (fun y b ↦ checkGamma S y b P A C) x a) +
      (∑ P, ∑ D, checkGamma S x a D P C * checkGamma S x a P A D) -
      (∑ E, checkGamma S x a E A C * (∑ P, checkGamma S x a P P E)) -
      (∑ P, ∑ E, frameStructConst S x a E A P * checkGamma S x a P E C) := by rw [checkRicci]

/-- Horizontal Riemann curvature tensor
${}^{\mathrm H}R_{\tilde S \tilde E \tilde C}{}^{\tilde M}(x)$ built from `horizChristoffel`
(`main.tex` line 1076). -/
def horizCurvTensor (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (S_idx E C M : Idx nP nV) : ℝ :=
  pderiv S_idx (fun y ↦ horizChristoffel S y M C E) x -
  pderiv E (fun y ↦ horizChristoffel S y M C S_idx) x +
  (∑ K, horizChristoffel S x K C E * horizChristoffel S x M K S_idx) -
  (∑ P, horizChristoffel S x P C S_idx * horizChristoffel S x M P E)

/-- Defining formula for `horizCurvTensor`. -/
theorem horizCurvTensor_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (S_idx E C M : Idx nP nV) : horizCurvTensor S x S_idx E C M =
      pderiv S_idx (fun y ↦ horizChristoffel S y M C E) x -
      pderiv E (fun y ↦ horizChristoffel S y M C S_idx) x +
      (∑ K, horizChristoffel S x K C E * horizChristoffel S x M K S_idx) -
      (∑ P, horizChristoffel S x P C S_idx * horizChristoffel S x M P E) := by
  rw [horizCurvTensor]

/-- Horizontal scalar curvature ${}^{\mathrm H}R_{\tilde\Sigma}(x)$ (`main.tex` line 1212). -/
def horizScalarCurv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  ∑ S_idx, ∑ C, ∑ E, ∑ M,
    horizMetricInv S x S_idx C * projN S x E M * horizCurvTensor S x S_idx E C M

/-- Defining formula for `horizScalarCurv`. -/
theorem horizScalarCurv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    horizScalarCurv S x = ∑ S_idx, ∑ C, ∑ E, ∑ M,
      horizMetricInv S x S_idx C * projN S x E M * horizCurvTensor S x S_idx E C M := by
  rw [horizScalarCurv]

/-- Four-block expansion of `horizScalarCurv` matching `main.tex` line 1212 (fixing the missing
tilde on `M` and extra tilde on `S` in $h^{Sb}$). -/
theorem horizScalarCurv_eq_blocks (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    horizScalarCurv S x =
      (∑ S' : Fin nP, ∑ C : Fin nP, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        horizMetricInv S x (Sum.inl S') (Sum.inl C) * projN S x E M *
          horizCurvTensor S x (Sum.inl S') E (Sum.inl C) M) +
      (∑ S' : Fin nP, ∑ b : Fin nV, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        horizMetricInv S x (Sum.inl S') (Sum.inr b) * projN S x E M *
          horizCurvTensor S x (Sum.inl S') E (Sum.inr b) M) +
      (∑ b : Fin nV, ∑ A : Fin nP, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        horizMetricInv S x (Sum.inr b) (Sum.inl A) * projN S x E M *
          horizCurvTensor S x (Sum.inr b) E (Sum.inl A) M) +
      (∑ a : Fin nV, ∑ b : Fin nV, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        horizMetricInv S x (Sum.inr a) (Sum.inr b) * projN S x E M *
          horizCurvTensor S x (Sum.inr a) E (Sum.inr b) M) := by
  rw [horizScalarCurv_def, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring

/-- Non-horizontal remainder $\check R'_{\tilde A \tilde C}(x, a)$ of `checkRicci` at two
horizontal indices (`main.tex` lines 1058–1066, 1099–1107, 1130–1138, 1159–1166). -/
def checkRicciRemainder (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (A C : Idx nP nV) : ℝ :=
  (∑ α : Fin nG,
    horizDeriv S A (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inr α) (Sum.inl C)) x a) -
  (∑ α : Fin nG,
    leftField S α (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inl A) (Sum.inl C)) x a) +
  (∑ P' : Idx nP nV, ∑ μ : Fin nG,
    checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
      checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ)) +
  (∑ μ : Fin nG, ∑ D' : Idx nP nV,
    checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inl C) *
      checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inl D')) +
  (∑ μ : Fin nG, ∑ ν : Fin nG,
    checkGamma S x a (Sum.inr ν) (Sum.inr μ) (Sum.inl C) *
      checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inr ν)) -
  (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) *
    ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E')) -
  (∑ α : Fin nG, checkGamma S x a (Sum.inr α) (Sum.inl A) (Sum.inl C) *
    (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr α) +
      ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inr α))) -
  (∑ P' : Idx nP nV, ∑ μ : Fin nG,
    frameStructConst S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') *
      checkGamma S x a (Sum.inl P') (Sum.inr μ) (Sum.inl C))

/-- Defining formula for `checkRicciRemainder`. -/
theorem checkRicciRemainder_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (A C : Idx nP nV) : checkRicciRemainder S x a A C =
      (∑ α : Fin nG, horizDeriv S A
        (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inr α) (Sum.inl C)) x a) -
      (∑ α : Fin nG, leftField S α
        (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inl A) (Sum.inl C)) x a) +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ)) +
      (∑ μ : Fin nG, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inl C) *
          checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inl D')) +
      (∑ μ : Fin nG, ∑ ν : Fin nG,
        checkGamma S x a (Sum.inr ν) (Sum.inr μ) (Sum.inl C) *
          checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inr ν)) -
      (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) *
        ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E')) -
      (∑ α : Fin nG, checkGamma S x a (Sum.inr α) (Sum.inl A) (Sum.inl C) *
        (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr α) +
          ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inr α))) -
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        frameStructConst S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') *
          checkGamma S x a (Sum.inl P') (Sum.inr μ) (Sum.inl C)) := by rw [checkRicciRemainder]

/-- Simplified form of `checkRicciRemainder` on `fullDomain S` for unimodular Lie groups `G`,
applying the trace and divergence identities from `NonholonomicChristoffel`. -/
theorem checkRicciRemainder_eq_reduced (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (A C : Idx nP nV) : checkRicciRemainder S x a A C =
      (1 / 2 : ℝ) * horizDeriv S A (fun y _ ↦ sigmaDeriv S y C) x a +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inr μ)) +
      (∑ μ : Fin nG, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inl C) *
          checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inl D')) +
      (∑ μ : Fin nG, ∑ ν : Fin nG,
        checkGamma S x a (Sum.inr ν) (Sum.inr μ) (Sum.inl C) *
          checkGamma S x a (Sum.inr μ) (Sum.inl A) (Sum.inr ν)) -
      (1 / 2 : ℝ) * (∑ E' : Idx nP nV,
        checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) * sigmaDeriv S x E') -
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        frameStructConst S x a (Sum.inr μ) (Sum.inl A) (Sum.inl P') *
          checkGamma S x a (Sum.inl P') (Sum.inr μ) (Sum.inl C)) := by
  have h1 : (∑ α : Fin nG, horizDeriv S A
        (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inr α) (Sum.inl C)) x a) =
      (1 / 2 : ℝ) * horizDeriv S A (fun y _ ↦ sigmaDeriv S y C) x a := by
    rw [← horizDeriv_sum S Finset.univ A
      (fun α _ ↦ diffAt_two S hx (contDiffOn_checkGamma_two S a _ _ _))
      (fun α _ ↦ (contMDiff_checkGamma S hx _ _ _).mdifferentiable (by simp) a),
      horizDeriv_congr_coord S hx A (fun y hy b ↦ sum_checkGamma_inr_diag_inl S hy b C) a,
      horizDeriv_const_mul S A (1 / 2 : ℝ) mdifferentiableAt_const]
  have h2 : ∑ α : Fin nG, leftField S α
      (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inl A) (Sum.inl C)) x a = 0 :=
    sum_leftField_checkGamma_inr_inl_inl_eq_zero S hx a A C
  have h3 : (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) *
        ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E')) =
      (1 / 2 : ℝ) * ∑ E' : Idx nP nV,
        checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) * sigmaDeriv S x E' := by
    simp_rw [sum_checkGamma_inr_diag_inl S hx a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ α : Fin nG, checkGamma S x a (Sum.inr α) (Sum.inl A) (Sum.inl C) *
      (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr α) +
        ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inr α)) = 0 := by
    simp [sum_checkGamma_inl_diag_inr_eq_zero S hx, sum_checkGamma_inr_diag_inr_eq_zero S hx]
  rw [checkRicciRemainder_def, h1, h2, h3, h4, sub_zero, sub_zero]

/-- Mixed remainder $\check R'_{\alpha\beta}(x, a)$ of `checkRicci` at two vertical indices
(`main.tex` lines 1182–1195). -/
def checkRicciRemainderOrbit (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α β : Fin nG) : ℝ :=
  (∑ P' : Idx nP nV,
    leftField S α (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inr β)) x a) -
  (∑ P' : Idx nP nV,
    horizDeriv S P' (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inr α) (Sum.inr β)) x a) +
  (∑ P' : Idx nP nV, ∑ D' : Idx nP nV,
    checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
      checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D')) +
  (∑ P' : Idx nP nV, ∑ μ : Fin nG,
    checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inr β) *
      checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inr μ)) +
  (∑ μ : Fin nG, ∑ D' : Idx nP nV,
    checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr β) *
      checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inl D')) -
  (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
    (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inl E') +
      ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E'))) -
  (∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inr β) *
    ∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr μ))

/-- Defining formula for `checkRicciRemainderOrbit`. -/
theorem checkRicciRemainderOrbit_def (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G)
    (α β : Fin nG) : checkRicciRemainderOrbit S x a α β =
      (∑ P' : Idx nP nV, leftField S α
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inr β)) x a) -
      (∑ P' : Idx nP nV, horizDeriv S P'
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inr α) (Sum.inr β)) x a) +
      (∑ P' : Idx nP nV, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D')) +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inr μ)) +
      (∑ μ : Fin nG, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr β) *
          checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inl D')) -
      (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
        (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inl E') +
          ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E'))) -
      (∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inr β) *
        ∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr μ)) := by
  rw [checkRicciRemainderOrbit]

/-- Simplified form of `checkRicciRemainderOrbit` on `fullDomain S` for unimodular `G`. -/
theorem checkRicciRemainderOrbit_eq_reduced (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (α β : Fin nG) : checkRicciRemainderOrbit S x a α β =
      -(∑ P' : Idx nP nV, horizDeriv S P'
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inr α) (Sum.inr β)) x a) +
      (∑ P' : Idx nP nV, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D')) +
      (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inr μ)) +
      (∑ μ : Fin nG, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr β) *
          checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inl D')) -
      (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
        ((∑ R : Idx nP nV, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E')) := by
  have h1 : (∑ P' : Idx nP nV, leftField S α
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inr β)) x a) = 0 := by
    rw [← leftField_sum S Finset.univ α
      (fun P' _ ↦ (contMDiff_checkGamma S hx _ _ _).mdifferentiable (by simp) a),
      leftField_def, show (fun b ↦ ∑ P', checkGamma S x b (Sum.inl P') (Sum.inl P') (Sum.inr β)) =
        fun _ ↦ 0 from funext fun b ↦ sum_checkGamma_inl_diag_inr_eq_zero S hx b β,
      leftDeriv_const]
  have h2 : (∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
        (∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inl E') +
          ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl E'))) =
      ∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
        ((∑ R : Idx nP nV, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E') := by
    simp_rw [sum_checkGamma_inl_diag_inl S hx, sum_checkGamma_inr_diag_inl S hx]
  have h3 : (∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inr β) *
        ∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inr μ)) = 0 := by
    simp [sum_checkGamma_inl_diag_inr_eq_zero S hx]
  rw [checkRicciRemainderOrbit_def, h1, h2, h3, zero_sub, sub_zero]

/-! ### 2. Unified structure–projector identity and horizontal Ricci reduction -/

/-- Unified structure–projector identity for all horizontal indices `A B M : Idx nP nV`:
$\sum_{\tilde E} \mathbb C^{\tilde E}_{\tilde A \tilde B} N^{\tilde M}_{\tilde E} =
\sum_{\tilde R} (N^{\tilde R}_{\tilde A} \partial_{\tilde R} N^{\tilde M}_{\tilde B} -
N^{\tilde R}_{\tilde B} \partial_{\tilde R} N^{\tilde M}_{\tilde A})$. -/
theorem sum_frameStructConst_inl_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A B M : Idx nP nV) :
    ∑ E' : Idx nP nV, frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl B) *
        projN S x M E' =
      ∑ R : Idx nP nV, (projN S x R A * pderiv R (fun y ↦ projN S y M B) x -
        projN S x R B * pderiv R (fun y ↦ projN S y M A) x) := by
  let f : CoordSpace nP nV → G → ℝ := fun y _ ↦ y M
  have hf : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (Function.uncurry f) (x, a) :=
    ((contDiff_apply ℝ (fun _ : Idx nP nV ↦ ℝ) M : ContDiff ℝ 2 _).contMDiff.contMDiffAt).comp
      (x, a) contMDiffAt_fst
  have hb_inl (E' : Idx nP nV) : bundleDeriv S (Sum.inl E') f = fun y _ ↦ projN S y M E' := by
    ext y b
    simp [f, bundleDeriv_inl, horizDeriv_of_indep_group]
  have hb_inr (γ : Fin nG) : bundleDeriv S (Sum.inr γ) f x a = 0 := by
    simp [f, bundleDeriv_inr]
  have hcomm := comm_bundleDeriv S hx a (Sum.inl A) (Sum.inl B) hf
  rw [hb_inl B, hb_inl A, bundleDeriv_inl, bundleDeriv_inl, horizDeriv_of_indep_group,
    horizDeriv_of_indep_group, ← Finset.sum_sub_distrib,
    Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG)] at hcomm
  have hright : (∑ E' : Idx nP nV, frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl B) *
        bundleDeriv S (Sum.inl E') f x a) +
      (∑ γ : Fin nG, frameStructConst S x a (Sum.inr γ) (Sum.inl A) (Sum.inl B) *
        bundleDeriv S (Sum.inr γ) f x a) =
      ∑ E' : Idx nP nV, frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl B) *
        projN S x M E' := by
    simp_rw [hb_inl, hb_inr, mul_zero, Finset.sum_const_zero, add_zero]
  exact hright ▸ hcomm.symm

/-- Core unified horizontal Ricci decomposition for any `A C : Idx nP nV` on `fullDomain S`:
$\check R_{\tilde A \tilde C} = \sum_{\tilde S, \tilde E, \tilde M} N^{\tilde S}_{\tilde A}
N^{\tilde E}_{\tilde M} {}^{\mathrm H}R_{\tilde S \tilde E \tilde C}{}^{\tilde M} +
\check R'_{\tilde A \tilde C}$. -/
theorem checkRicci_inl_inl (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A C : Idx nP nV) :
    checkRicci S x a (Sum.inl A) (Sum.inl C) =
      (∑ S_idx : Idx nP nV, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        projN S x S_idx A * projN S x E M * horizCurvTensor S x S_idx E C M) +
      checkRicciRemainder S x a A C := by
  have hN := fun I J ↦ diffAt_two S hx (contDiffOn_projN_entry S I J)
  have hG := fun R I J ↦ diffAt_two S hx (contDiffOn_horizChristoffel S R I J)
  have hT1 : (∑ P' : Idx nP nV, horizDeriv S A
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inl C)) x a) =
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * pderiv S_idx (fun y ↦ projN S y M E) x *
        horizChristoffel S x E C M) +
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        pderiv S_idx (fun y ↦ horizChristoffel S y M C E) x) := by
    have hhd (P') : horizDeriv S A
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inl C)) x a =
        ∑ S_idx, projN S x S_idx A *
          pderiv S_idx (fun y ↦ checkGamma S y a (Sum.inl P') (Sum.inl P') (Sum.inl C)) x := by
      have heq : (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl P') (Sum.inl C)) =
          fun y _ ↦ checkGamma S y a (Sum.inl P') (Sum.inl P') (Sum.inl C) := by
        ext y b; simp_rw [checkGamma_inl_inl_inl]
      rw [heq, horizDeriv_of_indep_group]
    simp_rw [hhd]; rw [Finset.sum_comm]
    have hpd (S_idx) : (∑ P', projN S x S_idx A *
          pderiv S_idx (fun y ↦ checkGamma S y a (Sum.inl P') (Sum.inl P') (Sum.inl C)) x) =
        projN S x S_idx A * pderiv S_idx (fun y ↦ ∑ E, ∑ M,
          projN S y M E * horizChristoffel S y E C M) x := by
      rw [← Finset.mul_sum]; congr 1
      rw [← pderiv_sum Finset.univ S_idx fun P' _ ↦
        diffAt_two S hx (contDiffOn_checkGamma_two S a _ _ _)]
      refine pderiv_congr_of_eventuallyEq S_idx ?_
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      rw [sum_checkGamma_inl_diag_inl S hy a C, Finset.sum_comm]
      exact Finset.sum_congr rfl fun M _ ↦ (sum_projN_mul_horizChristoffel S hy M C M).symm
    simp_rw [hpd]
    have hp (S_idx) : pderiv S_idx (fun y ↦ ∑ E, ∑ M,
          projN S y M E * horizChristoffel S y E C M) x =
        ∑ E, ∑ M, (pderiv S_idx (fun y ↦ projN S y M E) x * horizChristoffel S x E C M +
          projN S x M E * pderiv S_idx (fun y ↦ horizChristoffel S y E C M) x) := by
      rw [pderiv_sum Finset.univ S_idx fun E _ ↦ DifferentiableAt.fun_sum fun M _ ↦
        (hN M E).fun_mul (hG E C M)]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [pderiv_sum Finset.univ S_idx fun M _ ↦ (hN M E).fun_mul (hG E C M)]
      exact Finset.sum_congr rfl fun M _ ↦ pderiv_mul S_idx (hN M E) (hG E C M)
    simp_rw [hp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun S_idx _ ↦ Finset.sum_congr rfl fun E _ ↦
        Finset.sum_congr rfl fun M _ ↦ by ring
    · exact Finset.sum_congr rfl fun S_idx _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun M _ ↦ by ring)
  have hT2 : -(∑ P' : Idx nP nV, horizDeriv S P'
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl A) (Sum.inl C)) x a) =
      -(∑ E, ∑ S_idx, pderiv E (fun y ↦ projN S y S_idx A) x * horizChristoffel S x E C S_idx) -
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        pderiv E (fun y ↦ horizChristoffel S y M C S_idx) x) := by
    have hhd (P') : horizDeriv S P'
        (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl A) (Sum.inl C)) x a =
        ∑ E, projN S x E P' *
          pderiv E (fun y ↦ ∑ S_idx, projN S y S_idx A * horizChristoffel S y P' C S_idx) x := by
      have heq : (fun y b ↦ checkGamma S y b (Sum.inl P') (Sum.inl A) (Sum.inl C)) =
          fun y _ ↦ ∑ S_idx, projN S y S_idx A * horizChristoffel S y P' C S_idx := by
        ext y b; rw [checkGamma_inl_inl_inl]
      rw [heq, horizDeriv_of_indep_group]
    have hp (P' E) : pderiv E (fun y ↦ ∑ S_idx, projN S y S_idx A *
          horizChristoffel S y P' C S_idx) x =
        ∑ S_idx, (pderiv E (fun y ↦ projN S y S_idx A) x * horizChristoffel S x P' C S_idx +
          projN S x S_idx A * pderiv E (fun y ↦ horizChristoffel S y P' C S_idx) x) := by
      rw [pderiv_sum Finset.univ E fun S_idx _ ↦ (hN S_idx A).fun_mul (hG P' C S_idx)]
      exact Finset.sum_congr rfl fun S_idx _ ↦ pderiv_mul E (hN S_idx A) (hG P' C S_idx)
    simp_rw [hhd, hp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ P', ∑ E, ∑ S_idx, projN S x E P' *
          (pderiv E (fun y ↦ projN S y S_idx A) x * horizChristoffel S x P' C S_idx)) =
        ∑ E, ∑ S_idx,
          pderiv E (fun y ↦ projN S y S_idx A) x * horizChristoffel S x E C S_idx := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun S_idx _ ↦ ?_)
      simp_rw [mul_left_comm (projN S x E _) (pderiv E _ x), ← Finset.mul_sum,
        sum_projN_mul_horizChristoffel S hx E C S_idx]
    have hs2 : (∑ P', ∑ E, ∑ S_idx, projN S x E P' *
          (projN S x S_idx A * pderiv E (fun y ↦ horizChristoffel S y P' C S_idx) x)) =
        ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
          pderiv E (fun y ↦ horizChristoffel S y M C S_idx) x := by
      rw [Finset.sum_comm, sum_comm_2_1]
      exact Finset.sum_congr rfl fun S_idx _ ↦ Finset.sum_congr rfl fun E _ ↦
        Finset.sum_congr rfl fun M _ ↦ by ring
    rw [hs1, hs2]; ring
  have hT3 : (∑ P' : Idx nP nV, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inl C) *
          checkGamma S x a (Sum.inl P') (Sum.inl A) (Sum.inl D')) =
      ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        ∑ K, horizChristoffel S x K C E * horizChristoffel S x M K S_idx := by
    simp_rw [checkGamma_inl_inl_inl, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hK (K : Idx nP nV) : (∑ P', ∑ E, ∑ S_idx,
          projN S x E P' * horizChristoffel S x K C E *
            (projN S x S_idx A * horizChristoffel S x P' K S_idx)) =
        ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
          (horizChristoffel S x K C E * horizChristoffel S x M K S_idx) := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
      exact Finset.sum_congr rfl fun M _ ↦ by ring
    simp_rw [hK]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.sum_comm]
  have hT4 : -(∑ E' : Idx nP nV, checkGamma S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) *
        ∑ P' : Idx nP nV, checkGamma S x a (Sum.inl P') (Sum.inl P') (Sum.inl E')) =
      -∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        ∑ P, horizChristoffel S x P C S_idx * horizChristoffel S x M P E := by
    congr 1; simp_rw [sum_checkGamma_inl_diag_inl S hx a, checkGamma_inl_inl_inl, Finset.sum_mul]
    have hE (P : Idx nP nV) : (∑ S_idx, projN S x S_idx A * horizChristoffel S x P C S_idx *
          ∑ E, horizChristoffel S x E P E) =
        ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
          (horizChristoffel S x P C S_idx * horizChristoffel S x M P E) := by
      refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [← sum_projN_mul_horizChristoffel S hx E P E, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hE]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hT5 : -(∑ P' : Idx nP nV, ∑ E' : Idx nP nV,
        frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl P') *
          checkGamma S x a (Sum.inl P') (Sum.inl E') (Sum.inl C)) =
      -(∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * pderiv S_idx (fun y ↦ projN S y M E) x *
        horizChristoffel S x E C M) +
      (∑ R, ∑ M, pderiv R (fun y ↦ projN S y M A) x * horizChristoffel S x R C M) := by
    have hstep (P') : (∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl P') *
          checkGamma S x a (Sum.inl P') (Sum.inl E') (Sum.inl C)) =
        ∑ M, (∑ R, (projN S x R A * pderiv R (fun y ↦ projN S y M P') x -
          projN S x R P' * pderiv R (fun y ↦ projN S y M A) x)) *
          horizChristoffel S x P' C M := by
      simp_rw [checkGamma_inl_inl_inl, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← sum_frameStructConst_inl_mul_projN S hx a A P' M, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    have hs1 : (∑ P', ∑ M, ∑ S_idx, projN S x S_idx A * pderiv S_idx (fun y ↦ projN S y M P') x *
          horizChristoffel S x P' C M) =
        ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * pderiv S_idx (fun y ↦ projN S y M E) x *
          horizChristoffel S x E C M := sum_comm_2_1 _
    have hs2 : (∑ P', ∑ M, ∑ R, projN S x R P' * pderiv R (fun y ↦ projN S y M A) x *
          horizChristoffel S x P' C M) =
        ∑ R, ∑ M, pderiv R (fun y ↦ projN S y M A) x * horizChristoffel S x R C M := by
      rw [sum_comm_2_1]; refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ ?_
      calc ∑ P', projN S x R P' * pderiv R (fun y ↦ projN S y M A) x *
              horizChristoffel S x P' C M
          = pderiv R (fun y ↦ projN S y M A) x *
              ∑ P', projN S x R P' * horizChristoffel S x P' C M := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [sum_projN_mul_horizChristoffel S hx R C M]
    rw [hs1, hs2]; ring
  have hcurv : (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        horizCurvTensor S x S_idx E C M) =
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        pderiv S_idx (fun y ↦ horizChristoffel S y M C E) x) -
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        pderiv E (fun y ↦ horizChristoffel S y M C S_idx) x) +
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        ∑ K, horizChristoffel S x K C E * horizChristoffel S x M K S_idx) -
      (∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
        ∑ P, horizChristoffel S x P C S_idx * horizChristoffel S x M P E) := by
    simp only [horizCurvTensor_def, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [checkRicci_def, checkRicciRemainder_def]
  simp_rw [Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG)]
  simp only [bundleDeriv_inl, bundleDeriv_inr, frameStructConst_inl_left,
    frameStructConst_inr_inl_inr_grp, zero_mul, Finset.sum_const_zero, add_zero, mul_add,
    Finset.sum_add_distrib]
  linarith [hT1, hT2, hT3, hT4, hT5, hcurv]

/-! ### 3. Explicit Ricci block decompositions and scalar curvature contraction -/

/-- $\mathcal P\text{–}\mathcal P$ Ricci block decomposition (`main.tex` line 1082). -/
theorem checkRicci_PP (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A C : Fin nP) :
    checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl C)) =
      (∑ S_idx : Idx nP nV, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        projN S x S_idx (Sum.inl A) * projN S x E M *
          horizCurvTensor S x S_idx E (Sum.inl C) M) +
      checkRicciRemainder S x a (Sum.inl A) (Sum.inl C) :=
  checkRicci_inl_inl S hx a (Sum.inl A) (Sum.inl C)

/-- $\mathcal P\text{–}\mathcal V$ Ricci block decomposition (`main.tex` line 1114). -/
theorem checkRicci_PV (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A : Fin nP) (b : Fin nV) :
    checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) =
      (∑ S_idx : Idx nP nV, ∑ E : Idx nP nV, ∑ M : Idx nP nV,
        projN S x S_idx (Sum.inl A) * projN S x E M *
          horizCurvTensor S x S_idx E (Sum.inr b) M) +
      checkRicciRemainder S x a (Sum.inl A) (Sum.inr b) :=
  checkRicci_inl_inl S hx a (Sum.inl A) (Sum.inr b)

/-- $\mathcal V\text{–}\mathcal P$ Ricci block decomposition (`main.tex` line 1143). -/
theorem checkRicci_VP (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (b : Fin nV) (A : Fin nP) :
    checkRicci S x a (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl A)) =
      (∑ E : Idx nP nV, ∑ M : Idx nP nV,
        projN S x E M * horizCurvTensor S x (Sum.inr b) E (Sum.inl A) M) +
      checkRicciRemainder S x a (Sum.inr b) (Sum.inl A) := by
  rw [checkRicci_inl_inl S hx a (Sum.inr b) (Sum.inl A), Fintype.sum_sum_type]
  simp

/-- $\mathcal V\text{–}\mathcal V$ Ricci block decomposition (`main.tex` line 1171). -/
theorem checkRicci_VV (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (c b : Fin nV) :
    checkRicci S x a (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inr b)) =
      (∑ E : Idx nP nV, ∑ M : Idx nP nV,
        projN S x E M * horizCurvTensor S x (Sum.inr c) E (Sum.inr b) M) +
      checkRicciRemainder S x a (Sum.inr c) (Sum.inr b) := by
  rw [checkRicci_inl_inl S hx a (Sum.inr c) (Sum.inr b), Fintype.sum_sum_type]
  simp

/-- Group-orbit Ricci block decomposition (`main.tex` line 1195). -/
theorem checkRicci_GG (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α β : Fin nG) :
    checkRicci S x a (Sum.inr α) (Sum.inr β) =
      orbitRicci S.basis (orbitMetric S x) (orbitMetricInv S x) a α β +
      checkRicciRemainderOrbit S x a α β := by
  have h1 : (∑ μ : Fin nG, leftField S α
        (fun y b ↦ checkGamma S y b (Sum.inr μ) (Sum.inr μ) (Sum.inr β)) x a) =
      leftDeriv S.basis α (fun b ↦ ∑ μ, orbitGamma S.basis (orbitMetric S x)
        (orbitMetricInv S x) b μ μ β) a := by
    simp only [leftField_def, checkGamma_inr_inr_inr]
    exact (leftDeriv_sum Finset.univ S.basis α (fun μ _ ↦
      (contMDiff_orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) μ μ β).mdifferentiable
        (by simp) a)).symm
  have h2 : (∑ ν : Fin nG, ∑ μ : Fin nG, structConst S.basis μ α ν *
        orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a ν μ β) =
      ∑ μ : Fin nG, ∑ ν : Fin nG, structConst S.basis μ α ν *
        orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a ν μ β :=
    Finset.sum_comm
  have h3 : (∑ ν : Fin nG, ∑ μ : Fin nG,
        orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a μ ν β *
          orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a ν α μ) =
      ∑ μ : Fin nG, ∑ ν : Fin nG,
        orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a μ ν β *
          orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a ν α μ :=
    Finset.sum_comm
  rw [checkRicci_def, orbitRicci_def, checkRicciRemainderOrbit_def]
  simp_rw [Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG)]
  simp only [bundleDeriv_inl, bundleDeriv_inr, frameStructConst_inl_right,
    frameStructConst_inl_grp, frameStructConst_inr_grp_inl, frameStructConst_inr_inr_inr,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_add, Finset.sum_add_distrib]
  simp only [leftField_def, checkGamma_inr_inr_inr] at h1 ⊢
  rw [h1, h2, h3]; ring

/-- Five-block scalar-curvature contraction of `nonholonomicMetricPseudoInv` with `checkRicci`
(`main.tex` line 1208). -/
theorem sum_nonholonomicMetricPseudoInv_eq_blocks (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) :
    (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) =
      (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl C))) +
      (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b))) +
      (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        checkRicci S x a (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl A))) +
      (∑ c : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr c) (Sum.inr b) *
        checkRicci S x a (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inr b))) +
      (∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        checkRicci S x a (Sum.inr α) (Sum.inr β)) := by
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, nonholonomicMetricPseudoInv_inl_inl,
    nonholonomicMetricPseudoInv_inl_inr, nonholonomicMetricPseudoInv_inr_inl,
    nonholonomicMetricPseudoInv_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]; ring

/-- Total nonholonomic scalar curvature decomposition (`main.tex` line 1215):
$\check G^{\mathscr A \mathscr C} \check R_{\mathscr A \mathscr C} =
{}^{\mathrm H}R_{\tilde\Sigma} + R_{\mathcal G} +
h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C} +
\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$. -/
theorem sum_nonholonomicMetricPseudoInv_checkRicci (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicci S x a (Sum.inl A) (Sum.inl C)) +
      (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicci S x a (Sum.inr α) (Sum.inr β)) =
      horizScalarCurv S x +
      orbitScalarCurv S.basis (orbitMetric S x) (orbitMetricInv S x) a +
      (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) +
      (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) := by
  have hH : (∑ A : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x A C *
        ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
          horizCurvTensor S x S_idx E C M) = horizScalarCurv S x := by
    rw [horizScalarCurv_def, Finset.sum_comm]
    have hC (C : Idx nP nV) : (∑ A, horizMetricInv S x A C *
          ∑ S_idx, ∑ E, ∑ M, projN S x S_idx A * projN S x E M *
            horizCurvTensor S x S_idx E C M) =
        ∑ S_idx, ∑ E, ∑ M, horizMetricInv S x S_idx C * projN S x E M *
          horizCurvTensor S x S_idx E C M := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ ?_
      calc ∑ A, horizMetricInv S x A C *
              (projN S x S_idx A * projN S x E M * horizCurvTensor S x S_idx E C M)
          = (∑ A, horizMetricInv S x A C * projN S x S_idx A) * projN S x E M *
              horizCurvTensor S x S_idx E C M := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [sum_horizMetricInv_left_mul_projN S hx S_idx C]
    simp_rw [hC]; exact Finset.sum_comm
  simp_rw [checkRicci_inl_inl S hx, checkRicci_GG, mul_add, Finset.sum_add_distrib]
  rw [hH, ← orbitScalarCurv_def]; ring

/-- Full `BundleIdx` contraction of `nonholonomicMetricPseudoInv` with `checkRicci`
(`main.tex` line 1215). -/
theorem sum_nonholonomicMetricPseudoInv_mul_checkRicci (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) =
      horizScalarCurv S x +
      orbitScalarCurv S.basis (orbitMetric S x) (orbitMetricInv S x) a +
      (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) +
      (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) := by
  rw [Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG)]
  simp_rw [Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG),
    nonholonomicMetricPseudoInv_inl_inl, nonholonomicMetricPseudoInv_inl_inr,
    nonholonomicMetricPseudoInv_inr_inl, nonholonomicMetricPseudoInv_inr_inr, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  exact sum_nonholonomicMetricPseudoInv_checkRicci S hx a

end RicciBlocks

end Papers.arxiv_2302_06095

end
