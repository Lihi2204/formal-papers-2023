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

public import Papers.arxiv_2302_06095.RicciRemainders

/-!
# Explicit Appendix B Horizontal Remainder Blocks and Mixed Traces

Evaluates each of the four horizontal remainder blocks `PP`, `PV`, `VP`, and `VV` of
$h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C}$, proves $h^{ab} \check\Gamma^\alpha_{ab} =
0$, and derives the exact individual mixed traces $\sum_p \check\Gamma^p_{p\alpha}$ and
$\sum_B \check\Gamma^B_{B\alpha}$ (`main.tex` lines 1646–1841) under standard Lean axioms.

## Main declarations

- `sum_checkGamma_inl_V_diag_inr`, `sum_checkGamma_inl_P_diag_inr`,
  `sum_VV_checkGamma_inr_mul_eq_zero`, `sum_PV_checkGamma_inr_diag`.
- `checkRicciRemainder_PP_block`, `checkRicciRemainder_PV_block`,
  `checkRicciRemainder_VP_block`, `checkRicciRemainder_VV_block`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 3.3 (line 1411), Appendix B (lines 1646–1841).

## Formalization notes

- `main.tex` line 1411 prints ${}^{\mathrm H}\Gamma^E_{bE}$ with upper index $E$ instead of $q$
  (disproved in `O3Errata.lean`; repaired in `sum_PV_checkGamma_inr_diag` matching line 1759).
- `main.tex` lines 1683–1689, 1761–1763, and 1795–1797 claim $\check\Gamma^B_{B\alpha} = 0$ and
  $\check\Gamma^p_{p\alpha} = 0$ separately; in general each trace equals
  $\pm \frac12 h^{Ep} \tilde{\mathscr F}^\sigma_{Ep} \tilde d_{\alpha\sigma}$ and only their
  combined trace vanishes identically (`sum_checkGamma_inl_diag_inr_eq_zero`).
- `main.tex` lines 1725, 1727, and 1791 have minor index/character typos fixed in
  `checkRicciRemainder_PP_block` and `checkRicciRemainder_VP_block`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section RicciRemaindersBlocks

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

private lemma sum_comm_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma diffAt_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma sum_symm_mul_antisymm {ι : Type*} [Fintype ι] {M F : ι → ι → ℝ}
    (hM : ∀ i j, M i j = M j i) (hF : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, M i j * F i j = 0 := by
  have h : (∑ i, ∑ j, M i j * F i j) = -∑ i, ∑ j, M i j * F i j := by
    calc (∑ i, ∑ j, M i j * F i j) = ∑ j, ∑ i, M i j * F i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(M j i * F j i) := Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [hM i j, hF i j]; ring
      _ = -∑ j, ∑ i, M j i * F j i := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma sum_projN_inr_mul (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (b : Fin nV) (f : Idx nP nV → ℝ) :
    ∑ R : Idx nP nV, projN S x R (Sum.inr b) * f R = f (Sum.inr b) := by
  rw [Fintype.sum_sum_type]; simp [projN_inl_inr, projN_inr_inr]

private lemma sum_inl_hInv_projN_mul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (X : Idx nP nV) (f : Idx nP nV → ℝ) :
    ∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X * ∑ R, projN S x R (Sum.inl A) * f R =
      ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) X * f (Sum.inl E) := by
  simp_rw [Fintype.sum_sum_type (α₁ := Fin nP) (α₂ := Fin nV), mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hV : (∑ A : Fin nP, ∑ q : Fin nV, horizMetricInv S x (Sum.inl A) X *
      (projN S x (Sum.inr q) (Sum.inl A) * f (Sum.inr q))) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp_rw [mul_left_comm (horizMetricInv S x _ X) (projN S x _ _), ← mul_assoc, ← Finset.sum_mul,
      sum_projN_inr_mul_horizMetricInv_inl S hx q X, zero_mul]
  rw [hV, add_zero, Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
  simp_rw [mul_left_comm (horizMetricInv S x _ X) (projN S x _ _), ← mul_assoc, ← Finset.sum_mul,
    sum_projN_inl_mul_horizMetricInv_inl S hx E X]

private lemma pderiv_projN_inl_inr_eq_zero (S : GaugeSlice I_G G nP nV nG) (b : Fin nV)
    (E A : Fin nP) (x : CoordSpace nP nV) :
    pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inl E) (Sum.inl A)) x = 0 := by
  have hc (y : CoordSpace nP nV) (μ B) : chiGrad S y μ B = chiGrad S (mkCoord (coordP y) 0) μ B :=
    by simp only [chiGrad_eq_pderiv_coordP, coordP_mkCoord]
  have hlam (y : CoordSpace nP nV) (α : Fin nG) :
      lambdaMat S y α A = lambdaMat S (mkCoord (coordP y) 0) α A := by
    have hf : fpMatrix S y = fpMatrix S (mkCoord (coordP y) 0) := by
      ext μ ν; simp only [fpMatrix_apply, coordP_mkCoord, hc y]
    rw [lambdaMat_def, lambdaMat_def, fpMatrixInv_def, fpMatrixInv_def, hf]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hc y μ A]
  rw [show (fun y ↦ projN S y (Sum.inl E) (Sum.inl A)) = fun y ↦
      projN S (mkCoord (coordP y) 0) (Sum.inl E) (Sum.inl A) from funext fun y ↦ by
        simp only [projN_inl_inl, coordP_mkCoord, hlam y]]
  exact pderiv_comp_coordP_inr b (fun Q ↦ projN S (mkCoord Q 0) (Sum.inl E) (Sum.inl A)) x

/-! ### 1. Mixed-trace identities and Appendix B horizontal blocks -/

/-- $\mathcal V$-block mixed trace (`main.tex` line 1689, with vanishing `h^{pb} F^\sigma_{bp}`):
$\sum_p \check\Gamma^p_{p\alpha} = -\frac12 \sum_{E,p,\sigma} h^{Ep} \tilde{\mathscr F}^\sigma_{Ep}
\tilde d_{\alpha\sigma}$. -/
theorem sum_checkGamma_inl_V_diag_inr (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (α : Fin nG) :
    ∑ p : Fin nV, checkGamma S x a (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr p)) (Sum.inr α) =
      -(1 / 2 : ℝ) * ∑ E : Fin nP, ∑ p : Fin nV, ∑ σ : Fin nG,
        horizMetricInv S x (Sum.inl E) (Sum.inr p) *
          twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a α σ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hterm (p : Fin nV) : checkGamma S x a (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr p))
        (Sum.inr α) =
      (1 / 2 : ℝ) * (∑ E : Fin nP, ∑ σ : Fin nG, horizMetricInv S x (Sum.inr p) (Sum.inl E) *
          twistedMechCurv S x a σ (Sum.inr p) (Sum.inl E) *
          twistedMetric S.basis (orbitMetric S x) a α σ +
        ∑ q : Fin nV, ∑ σ : Fin nG, horizMetricInv S x (Sum.inr p) (Sum.inr q) *
          twistedMechCurv S x a σ (Sum.inr p) (Sum.inr q) *
          twistedMetric S.basis (orbitMetric S x) a α σ) := by
    rw [checkGamma_inl_inl_inr]
    have hs : (∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV, ∑ σ : Fin nG,
          projN S x S_idx (Sum.inr p) * horizMetricInv S x (Sum.inr p) R_idx *
            twistedMechCurv S x a σ S_idx R_idx *
            twistedMetric S.basis (orbitMetric S x) a α σ) =
        ∑ R_idx : Idx nP nV, ∑ σ : Fin nG, horizMetricInv S x (Sum.inr p) R_idx *
          twistedMechCurv S x a σ (Sum.inr p) R_idx *
          twistedMetric S.basis (orbitMetric S x) a α σ := by
      rw [Fintype.sum_sum_type]; simp [projN_inl_inr, projN_inr_inr]
    rw [hs, Fintype.sum_sum_type]
  simp_rw [hterm, sum_const_mul, Finset.sum_add_distrib]
  have hvv : (∑ p : Fin nV, ∑ q : Fin nV, ∑ σ : Fin nG,
      horizMetricInv S x (Sum.inr p) (Sum.inr q) *
        twistedMechCurv S x a σ (Sum.inr p) (Sum.inr q) *
        twistedMetric S.basis (orbitMetric S x) a α σ) = 0 := by
    rw [sum_comm_2_1]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hz := sum_symm_mul_antisymm
      (fun i j ↦ horizMetricInv_symm S hxP (Sum.inr i) (Sum.inr j))
      (fun i j ↦ twistedMechCurv_antisymm S x a σ (Sum.inr i) (Sum.inr j))
    simp_rw [← Finset.sum_mul, hz, zero_mul]
  rw [hvv, add_zero, neg_mul, ← mul_neg]; congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [horizMetricInv_symm S hxP (Sum.inr p) (Sum.inl E),
      twistedMechCurv_antisymm S x a σ (Sum.inr p) (Sum.inl E)]; ring

/-- $\mathcal P$-block mixed trace: $\sum_B \check\Gamma^B_{B\alpha}$ equals the negative of
$\sum_p \check\Gamma^p_{p\alpha}$ so only their combined trace vanishes identically. -/
theorem sum_checkGamma_inl_P_diag_inr (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (α : Fin nG) :
    ∑ B : Fin nP, checkGamma S x a (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr α) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ p : Fin nV, ∑ σ : Fin nG,
        horizMetricInv S x (Sum.inl E) (Sum.inr p) *
          twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a α σ := by
  have h := sum_checkGamma_inl_diag_inr_eq_zero S hx a α
  rw [Fintype.sum_sum_type, sum_checkGamma_inl_V_diag_inr S hx a α] at h; linarith

/-- In the $\mathcal V\text{–}\mathcal V$ block (`main.tex` lines 1830–1832),
$h^{ab} \check\Gamma^\alpha_{ab}$ vanishes by symmetry. -/
theorem sum_VV_checkGamma_inr_mul_eq_zero (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (α : Fin nG) :
    ∑ a' : Fin nV, ∑ b : Fin nV,
      horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        checkGamma S x a (Sum.inr α) (Sum.inl (Sum.inr a')) (Sum.inl (Sum.inr b)) = 0 :=
  sum_symm_mul_antisymm (fun _ _ ↦ horizMetricInv_symm S ((mem_fullDomain S x).mp hx) _ _)
    fun _ _ ↦ checkGamma_inr_inl_inl_antisymm S x a α _ _

/-- Section 3.3 $\mathcal P\text{–}\mathcal V$ trace contraction (`main.tex` line 1411, with upper
index `q` matching `main.tex` line 1759):
$-\sum_{A,b,q} h^{Ab}\check\Gamma^q_{Ab}\check\Gamma^\alpha_{\alpha q} =
-\frac12 \sum_{E,b,q} h^{Eb}\,{}^{\mathrm H}\Gamma^q_{bE}\sigma_q$. -/
theorem sum_PV_checkGamma_inr_diag (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    -(∑ A : Fin nP, ∑ b : Fin nV, ∑ q : Fin nV,
        horizMetricInv S x (Sum.inl A) (Sum.inr b) *
          checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) *
          ∑ α : Fin nG, checkGamma S x a (Sum.inr α) (Sum.inr α) (Sum.inl (Sum.inr q))) =
      -(1 / 2 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, ∑ q : Fin nV,
        horizMetricInv S x (Sum.inl E) (Sum.inr b) *
          horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl E) *
          sigmaDeriv S x (Sum.inr q) := by
  have htr : ∀ q : Fin nV,
      (∑ α : Fin nG, checkGamma S x a (Sum.inr α) (Sum.inr α) (Sum.inl (Sum.inr q))) =
        (1 / 2 : ℝ) * sigmaDeriv S x (Sum.inr q) := fun q ↦
    sum_checkGamma_inr_diag_inl S hx a (Sum.inr q)
  simp_rw [htr]
  have hsum : (∑ A : Fin nP, ∑ b : Fin nV, ∑ q : Fin nV,
      horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) *
        ((1 / 2 : ℝ) * sigmaDeriv S x (Sum.inr q))) =
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ q : Fin nV,
        (∑ A : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
          checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b))) *
          sigmaDeriv S x (Sum.inr q) := by
    calc _ = ∑ b : Fin nV, ∑ q : Fin nV, (1 / 2 : ℝ) * ((∑ A : Fin nP,
            horizMetricInv S x (Sum.inl A) (Sum.inr b) *
              checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b))) *
              sigmaDeriv S x (Sum.inr q)) := by
          rw [sum_comm_2_1, sum_comm_2_1]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ ↦ by ring
      _ = _ := sum2_const_mul (1 / 2 : ℝ) _
  have hproj : ∀ (b q : Fin nV),
      (∑ A : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b))) =
      ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) (Sum.inr b) *
        horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl E) := fun b q ↦ by
    simp_rw [checkGamma_inl_inl_inl]
    exact sum_inl_hInv_projN_mul S hx (Sum.inr b)
      (fun R ↦ horizChristoffel S x (Sum.inr q) (Sum.inr b) R)
  rw [hsum]
  simp_rw [hproj]
  rw [neg_mul]
  congr 2
  simp_rw [Finset.sum_mul]
  exact sum_comm_2_1 _


private lemma sum_inl_horizMetricInv_mul_sigmaDeriv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (X : Idx nP nV) :
    ∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X *
        ((1 / 2 : ℝ) * horizDeriv S (Sum.inl A) (fun y _ ↦ sigmaDeriv S y X) x a) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) X *
        pderiv (Sum.inl E) (fun y ↦ sigmaDeriv S y X) x := by
  simp_rw [horizDeriv_of_indep_group, ← mul_assoc, mul_comm (horizMetricInv S x _ _) (1 / 2 : ℝ),
    mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (sum_inl_hInv_projN_mul S hx X _)

private lemma sum_inl_horizMetricInv_mul_checkGamma_inl_inl_inl (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (X : Idx nP nV) :
    ∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X * ((1 / 2 : ℝ) * ∑ E' : Idx nP nV,
        checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl X) * sigmaDeriv S x E') =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ B : Fin nP, horizMetricInv S x (Sum.inl E) X *
          horizChristoffel S x (Sum.inl B) X (Sum.inl E) * sigmaDeriv S x (Sum.inl B) +
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ q : Fin nV, horizMetricInv S x (Sum.inl E) X *
          horizChristoffel S x (Sum.inr q) X (Sum.inl E) * sigmaDeriv S x (Sum.inr q) := by
  have hE' (E' : Idx nP nV) : (∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X *
        (checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl X) * sigmaDeriv S x E')) =
      ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) X *
        horizChristoffel S x E' X (Sum.inl E) * sigmaDeriv S x E' := by
    simp_rw [checkGamma_inl_inl_inl, Finset.sum_mul, mul_assoc]
    exact sum_inl_hInv_projN_mul S hx X (fun R ↦ horizChristoffel S x E' X R * sigmaDeriv S x E')
  calc _ = (1 / 2 : ℝ) * ∑ A : Fin nP, ∑ E' : Idx nP nV, horizMetricInv S x (Sum.inl A) X *
          (checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl X) *
            sigmaDeriv S x E') := by
        simp_rw [Finset.mul_sum, mul_const_mul]
    _ = (1 / 2 : ℝ) * ∑ E' : Idx nP nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X *
          (checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl X) *
            sigmaDeriv S x E') := by
        rw [Finset.sum_comm]
    _ = (1 / 2 : ℝ) * ((∑ B : Fin nP, ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) X *
          horizChristoffel S x (Sum.inl B) X (Sum.inl E) * sigmaDeriv S x (Sum.inl B)) +
          (∑ q : Fin nV, ∑ E : Fin nP, horizMetricInv S x (Sum.inl E) X *
          horizChristoffel S x (Sum.inr q) X (Sum.inl E) * sigmaDeriv S x (Sum.inr q))) := by
        simp_rw [hE', Fintype.sum_sum_type]
    _ = _ := by rw [mul_add]; congr 1 <;> exact congrArg _ Finset.sum_comm

private lemma sum_inr_checkGamma_inl_inl_inl (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (b : Fin nV) (X : Idx nP nV) :
    ((1 / 2 : ℝ) * ∑ E' : Idx nP nV,
        checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inr b)) (Sum.inl X) * sigmaDeriv S x E') =
      (1 / 2 : ℝ) * ∑ R : Fin nP, horizChristoffel S x (Sum.inl R) (Sum.inr b) X *
          sigmaDeriv S x (Sum.inl R) +
      (1 / 2 : ℝ) * ∑ p : Fin nV, horizChristoffel S x (Sum.inr p) (Sum.inr b) X *
          sigmaDeriv S x (Sum.inr p) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  simp_rw [checkGamma_inl_inl_inl, sum_projN_inr_mul, Fintype.sum_sum_type,
    horizChristoffel_symm S hxP _ X (Sum.inr b)]; ring

private lemma sum_inl_A_T3_left (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (X V : Idx nP nV) :
    ∑ A : Fin nP, horizMetricInv S x (Sum.inl A) X * ∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl V) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ) =
      (1 / 4 : ℝ) * ∑ S' : Fin nP, horizMetricInv S x (Sum.inl S') X *
        ∑ R' : Idx nP nV, projN S x R' V *
          ∑ D' : Idx nP nV, ∑ R'' : Idx nP nV, ∑ μ : Fin nG, ∑ σ : Fin nG,
            horizMetricInv S x D' R'' * twistedMechCurv S x a μ R' D' *
              twistedMechCurv S x a σ (Sum.inl S') R'' *
              twistedMetric S.basis (orbitMetric S x) a μ σ := by
  simp_rw [checkGamma_T3_eq S hx, ← mul_assoc, mul_comm (horizMetricInv S x _ _) (1 / 4 : ℝ),
    mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (sum_inl_hInv_projN_mul S hx X _)

private lemma T3_inr_left (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (b : Fin nV) (V : Idx nP nV) :
    (∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl V) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ R' : Idx nP nV, projN S x R' V *
        ∑ D' : Idx nP nV, ∑ R'' : Idx nP nV, ∑ μ : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x D' R'' * twistedMechCurv S x a μ D' R' *
            twistedMechCurv S x a σ R'' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a μ σ := by
  rw [checkGamma_T3_eq S hx, sum_projN_inr_mul]; congr 1
  refine Finset.sum_congr rfl fun R' _ ↦ congrArg _ <| Finset.sum_congr rfl fun D' _ ↦
    Finset.sum_congr rfl fun R'' _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun σ _ ↦ by
    rw [twistedMechCurv_antisymm S x a μ R' D', twistedMechCurv_antisymm S x a σ (Sum.inr b) R'']
    ring

private lemma sum_PV_T3_right (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (b : Fin nV) :
    (∑ A : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inr b) * ∑ P', ∑ μ,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr b)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ S' : Fin nP, ∑ P' : Idx nP nV, ∑ R' : Idx nP nV, ∑ α : Fin nG,
        ∑ σ : Fin nG, horizMetricInv S x (Sum.inl S') (Sum.inr b) * horizMetricInv S x P' R' *
          twistedMechCurv S x a α (Sum.inr b) P' * twistedMechCurv S x a σ (Sum.inl S') R' *
          twistedMetric S.basis (orbitMetric S x) a α σ := by
  rw [sum_inl_A_T3_left S hx]; congr 1; refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [sum_projN_inr_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_PV_T3_left (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (b : Fin nV) :
    (∑ A : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inr b) * ∑ P', ∑ μ,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl A)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ E : Fin nP, ∑ D' : Idx nP nV, ∑ T' : Idx nP nV, ∑ α : Fin nG,
        ∑ σ : Fin nG, horizMetricInv S x (Sum.inl E) (Sum.inr b) * horizMetricInv S x D' T' *
          twistedMechCurv S x a α D' (Sum.inl E) * twistedMechCurv S x a σ T' (Sum.inr b) *
          twistedMetric S.basis (orbitMetric S x) a α σ := by
  simp_rw [T3_inr_left S hx, mul_const_mul]; rw [sum_const_mul]; congr 1
  refine (sum_inl_hInv_projN_mul S hx (Sum.inr b) _).trans ?_
  refine Finset.sum_congr rfl fun E _ ↦ ?_; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Appendix B $\mathcal P\text{–}\mathcal P$ block remainder evaluation (`main.tex` lines
1713–1737, with ${}^{\mathrm H}\Gamma$ in lines 1725 and 1727). -/
theorem checkRicciRemainder_PP_block (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        checkRicciRemainder S x a (Sum.inl A) (Sum.inl C)) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl E) (Sum.inl C) *
        pderiv (Sum.inl E) (fun y ↦ sigmaDeriv S y (Sum.inl C)) x -
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, ∑ B : Fin nP,
        horizMetricInv S x (Sum.inl E) (Sum.inl C) *
          horizChristoffel S x (Sum.inl B) (Sum.inl C) (Sum.inl E) * sigmaDeriv S x (Sum.inl B) -
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, ∑ q : Fin nV,
        horizMetricInv S x (Sum.inl E) (Sum.inl C) *
          horizChristoffel S x (Sum.inr q) (Sum.inl C) (Sum.inl E) * sigmaDeriv S x (Sum.inr q) +
      (1 / 4 : ℝ) * ∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inl C)
            (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inl A)
            (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a) +
      (1 / 2 : ℝ) * ∑ S_idx : Fin nP, ∑ E : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ μ : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl S_idx) (Sum.inl E) * horizMetricInv S x D' R' *
            twistedMechCurv S x a μ (Sum.inl E) D' *
            twistedMechCurv S x a σ (Sum.inl S_idx) R' *
            twistedMetric S.basis (orbitMetric S x) a μ σ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have h1 : (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ((1 / 2 : ℝ) * horizDeriv S (Sum.inl A) (fun y _ ↦ sigmaDeriv S y (Sum.inl C)) x a)) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl E) (Sum.inl C) *
        pderiv (Sum.inl E) (fun y ↦ sigmaDeriv S y (Sum.inl C)) x := by
    rw [Finset.sum_comm]; simp_rw [sum_inl_horizMetricInv_mul_sigmaDeriv S hx]
    rw [sum_const_mul]; congr 1; exact Finset.sum_comm
  have h2 : (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ((1 / 2 : ℝ) * ∑ E',
          checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl C)) *
            sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, ∑ B : Fin nP,
          horizMetricInv S x (Sum.inl E) (Sum.inl C) *
            horizChristoffel S x (Sum.inl B) (Sum.inl C) (Sum.inl E) *
            sigmaDeriv S x (Sum.inl B) +
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ C : Fin nP, ∑ q : Fin nV,
          horizMetricInv S x (Sum.inl E) (Sum.inl C) *
            horizChristoffel S x (Sum.inr q) (Sum.inl C) (Sum.inl E) *
            sigmaDeriv S x (Sum.inr q) := by
    rw [Finset.sum_comm]; simp_rw [sum_inl_horizMetricInv_mul_checkGamma_inl_inl_inl S hx]
    rw [Finset.sum_add_distrib, sum_const_mul, sum_const_mul]
    congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm
  have hT3 : (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl C)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ S_idx : Fin nP, ∑ E : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ μ : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl S_idx) (Sum.inl E) * horizMetricInv S x D' R' *
            twistedMechCurv S x a μ (Sum.inl E) D' * twistedMechCurv S x a σ (Sum.inl S_idx) R' *
            twistedMetric S.basis (orbitMetric S x) a μ σ := by
    rw [Finset.sum_comm]; simp_rw [sum_inl_A_T3_left S hx]
    rw [sum_const_mul]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S_idx _ ↦ ?_
    simp_rw [horizMetricInv_symm S hxP (Sum.inl S_idx) (Sum.inl _)]
    rw [sum_inl_hInv_projN_mul S hx (Sum.inl S_idx)]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp_rw [Finset.mul_sum, horizMetricInv_symm S hxP (Sum.inl E) (Sum.inl S_idx)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsw : (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl A)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl C)) (Sum.inr μ)) =
      ∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl C)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun A _ ↦ by
      rw [horizMetricInv_symm S hxP (Sum.inl A) (Sum.inl C)]
  have h3f := sum2_mul_const_mul (1 / 4 : ℝ)
    (fun A C : Fin nP ↦ horizMetricInv S x (Sum.inl A) (Sum.inl C))
    (fun A C : Fin nP ↦ ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
      (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inl C)
        (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) *
      (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inl A)
        (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b σ μ) x a))
  simp_rw [checkRicciRemainder_expanded S hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, hsw, hT3, h3f]; ring

/-- Appendix B $\mathcal P\text{–}\mathcal V$ block remainder evaluation (`main.tex` lines
1743–1768). -/
theorem checkRicciRemainder_PV_block (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkRicciRemainder S x a (Sum.inl A) (Sum.inr b)) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl E) (Sum.inr b) *
        pderiv (Sum.inl E) (fun y ↦ sigmaDeriv S y (Sum.inr b)) x -
      (1 / 2 : ℝ) * ∑ D : Fin nP, ∑ b : Fin nV, ∑ E : Fin nP,
        horizMetricInv S x (Sum.inl D) (Sum.inr b) *
          horizChristoffel S x (Sum.inl E) (Sum.inr b) (Sum.inl D) * sigmaDeriv S x (Sum.inl E) -
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, ∑ q : Fin nV,
        horizMetricInv S x (Sum.inl E) (Sum.inr b) *
          horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl E) * sigmaDeriv S x (Sum.inr q) +
      (1 / 4 : ℝ) * ∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inr b)
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inl A)
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a) +
      (1 / 4 : ℝ) * ∑ S' : Fin nP, ∑ b : Fin nV, ∑ P' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl S') (Sum.inr b) * horizMetricInv S x P' R' *
            twistedMechCurv S x a α (Sum.inr b) P' * twistedMechCurv S x a σ (Sum.inl S') R' *
            twistedMetric S.basis (orbitMetric S x) a α σ +
      (1 / 4 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, ∑ D' : Idx nP nV, ∑ T' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl E) (Sum.inr b) * horizMetricInv S x D' T' *
            twistedMechCurv S x a α D' (Sum.inl E) * twistedMechCurv S x a σ T' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
  have h1 : (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        ((1 / 2 : ℝ) * horizDeriv S (Sum.inl A) (fun y _ ↦ sigmaDeriv S y (Sum.inr b)) x a)) =
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl E) (Sum.inr b) *
        pderiv (Sum.inl E) (fun y ↦ sigmaDeriv S y (Sum.inr b)) x := by
    rw [Finset.sum_comm]; simp_rw [sum_inl_horizMetricInv_mul_sigmaDeriv S hx]
    rw [sum_const_mul]; congr 1; exact Finset.sum_comm
  have h2 : (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        ((1 / 2 : ℝ) * ∑ E',
          checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) *
            sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ D : Fin nP, ∑ b : Fin nV, ∑ E : Fin nP,
          horizMetricInv S x (Sum.inl D) (Sum.inr b) *
            horizChristoffel S x (Sum.inl E) (Sum.inr b) (Sum.inl D) *
            sigmaDeriv S x (Sum.inl E) +
      (1 / 2 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, ∑ q : Fin nV,
          horizMetricInv S x (Sum.inl E) (Sum.inr b) *
            horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl E) *
            sigmaDeriv S x (Sum.inr q) := by
    rw [Finset.sum_comm]; simp_rw [sum_inl_horizMetricInv_mul_checkGamma_inl_inl_inl S hx]
    rw [Finset.sum_add_distrib, sum_const_mul, sum_const_mul]
    congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm
  have hF1 : (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr b)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ S' : Fin nP, ∑ b : Fin nV, ∑ P' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl S') (Sum.inr b) * horizMetricInv S x P' R' *
            twistedMechCurv S x a α (Sum.inr b) P' * twistedMechCurv S x a σ (Sum.inl S') R' *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
    rw [Finset.sum_comm]; simp_rw [sum_PV_T3_right S hx a]
    rw [sum_const_mul]; congr 1; exact Finset.sum_comm
  have hF2 : (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl A)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ E : Fin nP, ∑ b : Fin nV, ∑ D' : Idx nP nV, ∑ T' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inl E) (Sum.inr b) * horizMetricInv S x D' T' *
            twistedMechCurv S x a α D' (Sum.inl E) * twistedMechCurv S x a σ T' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
    rw [Finset.sum_comm]; simp_rw [sum_PV_T3_left S hx a]
    rw [sum_const_mul]; congr 1; exact Finset.sum_comm
  have h3f := sum2_mul_const_mul (1 / 4 : ℝ)
    (fun A : Fin nP ↦ fun b : Fin nV ↦ horizMetricInv S x (Sum.inl A) (Sum.inr b))
    (fun A : Fin nP ↦ fun b : Fin nV ↦ ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
      (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inr b)
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
      (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inl A)
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a))
  simp_rw [checkRicciRemainder_expanded S hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, hF1, hF2, h3f]; ring

private lemma sum_VP_sigmaDeriv (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        ((1 / 2 : ℝ) * horizDeriv S (Sum.inr b) (fun y _ ↦ sigmaDeriv S y (Sum.inl A)) x a)) =
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ E : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl E) *
        pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl E)) x +
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, ∑ p : Fin nV,
        horizMetricInv S x (Sum.inr b) (Sum.inl A) *
          pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A)) x *
          sigmaDeriv S x (Sum.inr p) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hpd (b : Fin nV) (A : Fin nP) : pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl A)) x =
      (∑ R : Idx nP nV, projN S x R (Sum.inl A) *
        pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y R) x) +
      (∑ p : Fin nV, pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A)) x *
        sigmaDeriv S x (Sum.inr p)) := by
    have hev : (fun y ↦ sigmaDeriv S y (Sum.inl A)) =ᶠ[𝓝 x] fun y ↦
        ∑ R : Idx nP nV, projN S y R (Sum.inl A) * sigmaDeriv S y R := by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact (sum_projN_mul_sigmaDeriv S hy (Sum.inl A)).symm
    have hN (R) := diffAt_two S hx (contDiffOn_projN_entry S R (Sum.inl A))
    have hS (R) := diffAt_two S hx (contDiffOn_sigmaDeriv S R)
    rw [pderiv_congr_of_eventuallyEq (Sum.inr b) hev,
      pderiv_sum Finset.univ _ fun R _ ↦ (hN R).fun_mul (hS R)]
    simp_rw [pderiv_mul _ (hN _) (hS _), Finset.sum_add_distrib, add_comm]
    congr 1; rw [Fintype.sum_sum_type]
    simp only [pderiv_projN_inl_inr_eq_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have hs (b : Fin nV) : (∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl A)) x) =
      (∑ E : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl E) *
        pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl E)) x) +
      ∑ A : Fin nP, ∑ p : Fin nV, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A)) x *
        sigmaDeriv S x (Sum.inr p) := by
    calc (∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
          pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl A)) x)
        = (∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
            ∑ R : Idx nP nV, projN S x R (Sum.inl A) *
              pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y R) x) +
          ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
            ∑ p : Fin nV, pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A)) x *
              sigmaDeriv S x (Sum.inr p) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [hpd b A, mul_add]
      _ = _ := by
          congr 1
          · simp_rw [← horizMetricInv_symm S hxP (Sum.inl _) (Sum.inr b)]
            exact sum_inl_hInv_projN_mul S hx (Sum.inr b) _
          · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
  calc _ = (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
          pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl A)) x := by
        simp_rw [horizDeriv_of_indep_group, sum_projN_inr_mul, mul_const_mul]
        exact sum2_const_mul ..
    _ = _ := by
        conv_lhs => arg 2; arg 2; ext b; rw [hs b]
        rw [Finset.sum_add_distrib, mul_add]

/-- Appendix B $\mathcal V\text{–}\mathcal P$ block remainder evaluation (`main.tex` lines
1775–1805, fixing `ba` to `bA` in line 1791). -/
theorem checkRicciRemainder_VP_block (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        checkRicciRemainder S x a (Sum.inr b) (Sum.inl A)) =
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ E : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl E) *
        pderiv (Sum.inr b) (fun y ↦ sigmaDeriv S y (Sum.inl E)) x +
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, ∑ p : Fin nV,
        horizMetricInv S x (Sum.inr b) (Sum.inl A) *
          pderiv (Sum.inr b) (fun y ↦ projN S y (Sum.inr p) (Sum.inl A)) x *
          sigmaDeriv S x (Sum.inr p) -
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ D : Fin nP, ∑ E : Fin nP,
        horizMetricInv S x (Sum.inr b) (Sum.inl D) *
          horizChristoffel S x (Sum.inl E) (Sum.inr b) (Sum.inl D) * sigmaDeriv S x (Sum.inl E) -
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, ∑ q : Fin nV,
        horizMetricInv S x (Sum.inr b) (Sum.inl A) *
          horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl A) * sigmaDeriv S x (Sum.inr q) +
      (1 / 4 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inl A)
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inr b)
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a) +
      (1 / 4 : ℝ) * ∑ b : Fin nV, ∑ D : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr b) (Sum.inl D) * horizMetricInv S x D' R' *
            twistedMechCurv S x a α D' (Sum.inl D) * twistedMechCurv S x a σ R' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ +
      (1 / 4 : ℝ) * ∑ b : Fin nV, ∑ S' : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr b) (Sum.inl S') * horizMetricInv S x D' R' *
            twistedMechCurv S x a α (Sum.inr b) D' * twistedMechCurv S x a σ (Sum.inl S') R' *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have h1 := sum_VP_sigmaDeriv S hx a
  have h2 : (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        ((1 / 2 : ℝ) * ∑ E',
          checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl A)) *
            sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ D : Fin nP, ∑ E : Fin nP,
          horizMetricInv S x (Sum.inr b) (Sum.inl D) *
            horizChristoffel S x (Sum.inl E) (Sum.inr b) (Sum.inl D) *
            sigmaDeriv S x (Sum.inl E) +
      (1 / 2 : ℝ) * ∑ b : Fin nV, ∑ A : Fin nP, ∑ q : Fin nV,
          horizMetricInv S x (Sum.inr b) (Sum.inl A) *
            horizChristoffel S x (Sum.inr q) (Sum.inr b) (Sum.inl A) *
            sigmaDeriv S x (Sum.inr q) := by
    simp_rw [sum_inr_checkGamma_inl_inl_inl S hx, mul_add, mul_const_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum2_const_mul, sum2_const_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hF1 : (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inl A)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ b : Fin nV, ∑ D : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr b) (Sum.inl D) * horizMetricInv S x D' R' *
            twistedMechCurv S x a α D' (Sum.inl D) * twistedMechCurv S x a σ R' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
    simp_rw [horizMetricInv_symm S hxP (Sum.inr _) (Sum.inl _), sum_PV_T3_left S hx a]
    rw [sum_const_mul]
  have hF2 : (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr b)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inl A)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ b : Fin nV, ∑ S' : Fin nP, ∑ D' : Idx nP nV, ∑ R' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr b) (Sum.inl S') * horizMetricInv S x D' R' *
            twistedMechCurv S x a α (Sum.inr b) D' * twistedMechCurv S x a σ (Sum.inl S') R' *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
    simp_rw [horizMetricInv_symm S hxP (Sum.inr _) (Sum.inl _), sum_PV_T3_right S hx a]
    rw [sum_const_mul]
  have h3f := sum2_mul_const_mul (1 / 4 : ℝ)
    (fun b : Fin nV ↦ fun A : Fin nP ↦ horizMetricInv S x (Sum.inr b) (Sum.inl A))
    (fun b : Fin nV ↦ fun A : Fin nP ↦ ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
      (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inl A)
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
      (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inr b)
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a))
  simp_rw [checkRicciRemainder_expanded S hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, hF1, hF2, h3f]; ring

/-- Appendix B $\mathcal V\text{–}\mathcal V$ block remainder evaluation (`main.tex` lines
1812–1838). -/
theorem checkRicciRemainder_VV_block (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        checkRicciRemainder S x a (Sum.inr a') (Sum.inr b)) =
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        pderiv (Sum.inr a') (fun y ↦ sigmaDeriv S y (Sum.inr b)) x -
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ R : Fin nP,
        horizMetricInv S x (Sum.inr a') (Sum.inr b) *
          horizChristoffel S x (Sum.inl R) (Sum.inr a') (Sum.inr b) * sigmaDeriv S x (Sum.inl R) -
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ p : Fin nV,
        horizMetricInv S x (Sum.inr a') (Sum.inr b) *
          horizChristoffel S x (Sum.inr p) (Sum.inr a') (Sum.inr b) * sigmaDeriv S x (Sum.inr p) +
      (1 / 4 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inr b)
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inr a')
            (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a) +
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ E' : Idx nP nV, ∑ T' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr a') (Sum.inr b) * horizMetricInv S x E' T' *
            twistedMechCurv S x a α E' (Sum.inr a') * twistedMechCurv S x a σ T' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have h1 : (∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ((1 / 2 : ℝ) * horizDeriv S (Sum.inr a') (fun y _ ↦ sigmaDeriv S y (Sum.inr b)) x a)) =
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        pderiv (Sum.inr a') (fun y ↦ sigmaDeriv S y (Sum.inr b)) x := by
    simp_rw [horizDeriv_of_indep_group, sum_projN_inr_mul, mul_const_mul]; rw [sum2_const_mul]
  have h2 : (∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ((1 / 2 : ℝ) * ∑ E',
          checkGamma S x a (Sum.inl E') (Sum.inl (Sum.inr a')) (Sum.inl (Sum.inr b)) *
            sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ R : Fin nP,
          horizMetricInv S x (Sum.inr a') (Sum.inr b) *
            horizChristoffel S x (Sum.inl R) (Sum.inr a') (Sum.inr b) *
            sigmaDeriv S x (Sum.inl R) +
      (1 / 2 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ p : Fin nV,
          horizMetricInv S x (Sum.inr a') (Sum.inr b) *
            horizChristoffel S x (Sum.inr p) (Sum.inr a') (Sum.inr b) *
            sigmaDeriv S x (Sum.inr p) := by
    simp_rw [sum_inr_checkGamma_inl_inl_inl S hx, mul_add, mul_const_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum2_const_mul, sum2_const_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hT3 : (∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr a')) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ)) =
      (1 / 4 : ℝ) * ∑ a' : Fin nV, ∑ b : Fin nV, ∑ E' : Idx nP nV, ∑ T' : Idx nP nV,
        ∑ α : Fin nG, ∑ σ : Fin nG,
          horizMetricInv S x (Sum.inr a') (Sum.inr b) * horizMetricInv S x E' T' *
            twistedMechCurv S x a α E' (Sum.inr a') * twistedMechCurv S x a σ T' (Sum.inr b) *
            twistedMetric S.basis (orbitMetric S x) a α σ := by
    simp_rw [T3_inr_left S hx, sum_projN_inr_mul, mul_const_mul]; rw [sum2_const_mul]; congr 1
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun E' _ ↦
      Finset.sum_congr rfl fun T' _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun σ _ ↦ by ring
  have hsw : (∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr b)) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr a')) (Sum.inr μ)) =
      ∑ a' : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr a') (Sum.inr b) *
        ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inl (Sum.inr a')) *
          checkGamma S x a (Sum.inl P') (Sum.inl (Sum.inr b)) (Sum.inr μ) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
      rw [horizMetricInv_symm S hxP (Sum.inr a') (Sum.inr b)]
  have h3f := sum2_mul_const_mul (1 / 4 : ℝ)
    (fun a' b : Fin nV ↦ horizMetricInv S x (Sum.inr a') (Sum.inr b))
    (fun a' b : Fin nV ↦ ∑ μ : Fin nG, ∑ ν : Fin nG, ∑ α : Fin nG, ∑ σ : Fin nG,
      (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν * horizDeriv S (Sum.inr b)
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c ν α) x a) *
      (twistedMetricInv S.basis (orbitMetricInv S x) a α σ * horizDeriv S (Sum.inr a')
        (fun y c ↦ twistedMetric S.basis (orbitMetric S y) c σ μ) x a))
  simp_rw [checkRicciRemainder_expanded S hx, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, hsw, hT3, h3f]; ring

end RicciRemaindersBlocks

end Papers.arxiv_2302_06095

end
