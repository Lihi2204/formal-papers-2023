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

public import Papers.arxiv_2302_06095.RicciRemaindersBlocks

/-!
# Appendix B Orbit Remainder Contraction

Evaluates the orbit remainder contraction $\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$
(`main.tex` lines 1844–1895) together with its individual $\mathcal P$/$\mathcal V$ divergence
vanishing lemmas (`sum_twistedMetricInv_leftField_checkGamma_inl_V_eq_zero`,
`sum_twistedMetricInv_leftField_checkGamma_inl_P_eq_zero`) and block splitting under standard
Lean axioms.

## Main declarations

- `sum_twistedMetricInv_leftField_checkGamma_inl_V_eq_zero`,
  `sum_twistedMetricInv_leftField_checkGamma_inl_P_eq_zero`.
- `sum_twistedMetricInv_checkRicciRemainderOrbit`,
  `sum_twistedMetricInv_checkRicciRemainderOrbit_blocks`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Appendix B (lines 1844–1895).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section RicciRemaindersOrbit

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic and calculus helpers -/

private lemma sum_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    ∑ i, c * f i = c * ∑ i, f i := (Finset.mul_sum Finset.univ f c).symm

private lemma sum2_const_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (f : ι → κ → ℝ) :
    ∑ i, ∑ j, c * f i j = c * ∑ i, ∑ j, f i j := by simp_rw [sum_const_mul]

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

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma mdiffAt_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} {a : G}
    (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i) a) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ i ∈ s, f i b) a :=
  (show (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, f i from
    funext fun _ ↦ (Finset.sum_apply ..).symm) ▸ MDifferentiableAt.sum hf

private lemma sum_symm_mul_antisymm {ι : Type*} [Fintype ι] {M F : ι → ι → ℝ}
    (hM : ∀ i j, M i j = M j i) (hF : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, M i j * F i j = 0 := by
  have h : (∑ i, ∑ j, M i j * F i j) = -∑ i, ∑ j, M i j * F i j := by
    calc (∑ i, ∑ j, M i j * F i j) = ∑ j, ∑ i, M i j * F i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(M j i * F j i) := Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [hM i j, hF i j]; ring
      _ = -∑ j, ∑ i, M j i * F j i := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma sum_hInv_left_projN_mul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (I C : Idx nP nV) (t : ℝ) :
    ∑ A, horizMetricInv S x A C * (projN S x I A * t) = horizMetricInv S x I C * t := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, horizMetricInv_symm S ((mem_fullDomain S x).mp hx) _ C,
    sum_horizMetricInv_mul_projN S hx C I]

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

/-! ### 1. Appendix B orbit remainder contraction (`main.tex` lines 1844–1895) -/

/-- Individual $\mathcal V$-trace divergence term in
$\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$ vanishes (`main.tex` line 1846):
$\sum_{\alpha,\beta} \tilde d^{\alpha\beta} L_\alpha \sum_q \check\Gamma^q_{q\beta} = 0$. -/
theorem sum_twistedMetricInv_leftField_checkGamma_inl_V_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      leftField S α (fun y b ↦ ∑ q : Fin nV,
        checkGamma S y b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q)) (Sum.inr β)) x a = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hdInv (α β) : twistedMetricInv S.basis (orbitMetricInv S x) a α β =
      twistedMetricInv S.basis (orbitMetricInv S x) a β α :=
    ((twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i) a).apply
      α β).symm
  have hL (α β) : leftField S α (fun y b ↦ ∑ q : Fin nV,
        checkGamma S y b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q)) (Sum.inr β)) x a =
      -(1 / 2 : ℝ) * ∑ E : Fin nP, ∑ p : Fin nV, horizMetricInv S x (Sum.inl E) (Sum.inr p) *
        ∑ φ : Fin nG, structConst S.basis φ α β *
          ∑ σ : Fin nG, twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
            twistedMetric S.basis (orbitMetric S x) a φ σ := by
    have hfun : (fun b ↦ ∑ q : Fin nV,
          checkGamma S x b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q)) (Sum.inr β)) =
        fun b ↦ -(1 / 2 : ℝ) * ∑ E : Fin nP, ∑ p : Fin nV,
          horizMetricInv S x (Sum.inl E) (Sum.inr p) *
            ∑ σ : Fin nG, twistedMechCurv S x b σ (Sum.inl E) (Sum.inr p) *
              twistedMetric S.basis (orbitMetric S x) b β σ := funext fun b ↦ by
      rw [sum_checkGamma_inl_V_diag_inr S hx b β]; congr 1
      refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
    have hmF (σ E p) := (contMDiff_twistedMechCurv S hx σ (Sum.inl E) (Sum.inr p)).mdifferentiable
      (by simp) a
    have hmd (β' σ) := (contMDiff_twistedMetric S x β' σ).mdifferentiable (by simp) a
    have hterm (E p σ) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦
        twistedMechCurv S x b σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) b β σ) a := (hmF σ E p).mul (hmd β σ)
    have hsum_p (E p) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦
        horizMetricInv S x (Sum.inl E) (Sum.inr p) * ∑ σ,
          twistedMechCurv S x b σ (Sum.inl E) (Sum.inr p) *
            twistedMetric S.basis (orbitMetric S x) b β σ) a :=
      mdifferentiableAt_const.mul (mdiffAt_sum Finset.univ fun σ _ ↦ hterm E p σ)
    have hsum_E (E) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ p,
        horizMetricInv S x (Sum.inl E) (Sum.inr p) * ∑ σ,
          twistedMechCurv S x b σ (Sum.inl E) (Sum.inr p) *
            twistedMetric S.basis (orbitMetric S x) b β σ) a :=
      mdiffAt_sum Finset.univ fun p _ ↦ hsum_p E p
    rw [leftField_def, hfun, leftDeriv_const_mul S.basis α _ (mdiffAt_sum Finset.univ fun E _ ↦
      hsum_E E), leftDeriv_sum Finset.univ S.basis α fun E _ ↦ hsum_E E]
    congr 1; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [leftDeriv_sum Finset.univ S.basis α fun p _ ↦ hsum_p E p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [leftDeriv_const_mul S.basis α _ (mdiffAt_sum Finset.univ fun σ _ ↦ hterm E p σ),
      leftDeriv_sum Finset.univ S.basis α fun σ _ ↦ hterm E p σ]
    congr 1
    have hstep (σ) : leftDeriv S.basis α (fun b ↦ twistedMechCurv S x b σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) b β σ) a =
        (∑ φ, structConst S.basis σ φ α * twistedMechCurv S x a φ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a β σ) +
        (∑ φ, structConst S.basis φ α β * twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a φ σ) +
        (∑ φ, structConst S.basis φ α σ * twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a β φ) := by
      rw [leftDeriv_mul S.basis α (hmF σ E p) (hmd β σ), leftDeriv_twistedMechCurv S hx,
        leftDeriv_twistedMetric, Finset.sum_mul, Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← add_assoc]; congr 1
      · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hcan : (∑ σ, ∑ φ, structConst S.basis σ φ α *
          twistedMechCurv S x a φ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a β σ) +
        (∑ σ, ∑ φ, structConst S.basis φ α σ *
          twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
          twistedMetric S.basis (orbitMetric S x) a β φ) = 0 := by
      conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun φ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [structConst_antisymm S.basis σ φ α]; ring
    rw [add_right_comm, hcan, zero_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hL, mul_const_mul]; rw [sum2_const_mul, mul_eq_zero]; right
  have hexp (α β : Fin nG) : twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        (∑ E : Fin nP, ∑ p : Fin nV, horizMetricInv S x (Sum.inl E) (Sum.inr p) *
          ∑ φ : Fin nG, structConst S.basis φ α β *
            ∑ σ : Fin nG, twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
              twistedMetric S.basis (orbitMetric S x) a φ σ) =
      ∑ E : Fin nP, ∑ p : Fin nV, ∑ φ : Fin nG,
        (horizMetricInv S x (Sum.inl E) (Sum.inr p) *
          ∑ σ : Fin nG, twistedMechCurv S x a σ (Sum.inl E) (Sum.inr p) *
            twistedMetric S.basis (orbitMetric S x) a φ σ) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a α β * structConst S.basis φ α β) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [sum_comm_2_1]; refine Finset.sum_eq_zero fun E _ ↦ ?_
  rw [sum_comm_2_1]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [sum_comm_2_1]; refine Finset.sum_eq_zero fun φ _ ↦ ?_
  rw [sum2_const_mul, sum_symm_mul_antisymm hdInv (structConst_antisymm S.basis φ), mul_zero]

/-- Individual $\mathcal P$-trace divergence term in
$\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$ vanishes (`main.tex` line 1846):
$\sum_{\alpha,\beta} \tilde d^{\alpha\beta} L_\alpha \sum_B \check\Gamma^B_{B\beta} = 0$. -/
theorem sum_twistedMetricInv_leftField_checkGamma_inl_P_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      leftField S α (fun y b ↦ ∑ B : Fin nP,
        checkGamma S y b (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr β)) x a = 0 := by
  have heq (β b) : (∑ B : Fin nP, checkGamma S x b (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B))
        (Sum.inr β)) = -∑ q : Fin nV, checkGamma S x b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q))
        (Sum.inr β) := by
    have h0 := sum_checkGamma_inl_diag_inr_eq_zero S hx b β
    rw [Fintype.sum_sum_type] at h0; linarith
  have hl (α β) : leftField S α (fun y b ↦ ∑ B : Fin nP,
        checkGamma S y b (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr β)) x a =
      -leftField S α (fun y b ↦ ∑ q : Fin nV,
        checkGamma S y b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q)) (Sum.inr β)) x a := by
    simp_rw [leftField_def, show (fun b ↦ ∑ B : Fin nP, checkGamma S x b (Sum.inl (Sum.inl B))
        (Sum.inl (Sum.inl B)) (Sum.inr β)) = fun b ↦ -∑ q : Fin nV,
        checkGamma S x b (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr q)) (Sum.inr β) from
      funext fun b ↦ heq β b]
    exact leftDeriv_neg S.basis α (mdiffAt_sum Finset.univ fun q _ ↦
      (contMDiff_checkGamma S hx _ _ _).mdifferentiable (by simp) a)
  simp_rw [hl, mul_neg, Finset.sum_neg_distrib,
    sum_twistedMetricInv_leftField_checkGamma_inl_V_eq_zero S hx a, neg_zero]

private lemma sum_orbit_2_term (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      ∑ P' : Idx nP nV, ∑ D' : Idx nP nV,
        checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D') =
      -(1 / 4 : ℝ) * mechCurvSq S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let v1 (α : Fin nG) (P' D' : Idx nP nV) :=
    ∑ R2, horizMetricInv S x P' R2 * ∑ S2, projN S x S2 D' *
      ∑ τ, twistedMechCurv S x a τ S2 R2 * twistedMetric S.basis (orbitMetric S x) a α τ
  let u1 (β : Fin nG) (P' D' : Idx nP nV) :=
    ∑ S1, projN S x S1 P' * ∑ R1, horizMetricInv S x D' R1 *
      ∑ σ, twistedMechCurv S x a σ S1 R1 * twistedMetric S.basis (orbitMetric S x) a β σ
  have hPD (α β) : (∑ P', ∑ D', checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
        checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D')) =
      (1 / 4 : ℝ) * ∑ S1, ∑ R1, ∑ S2, ∑ R2, ∑ σ, ∑ τ,
        horizMetricInv S x S1 R2 * horizMetricInv S x S2 R1 *
          twistedMechCurv S x a σ S1 R1 * twistedMechCurv S x a τ S2 R2 *
          (twistedMetric S.basis (orbitMetric S x) a β σ *
            twistedMetric S.basis (orbitMetric S x) a α τ) := by
    have hpd (P' D') : checkGamma S x a (Sum.inl D') (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inl D') =
        (1 / 4 : ℝ) * (u1 β P' D' * v1 α P' D') := by
      rw [← checkGamma_inl_inl_inr_symm S x a P' D' α, checkGamma_inl_inl_inr,
        checkGamma_inl_inl_inr]
      have hu : ∑ S1, ∑ R1, ∑ σ, projN S x S1 P' * horizMetricInv S x D' R1 *
            twistedMechCurv S x a σ S1 R1 * twistedMetric S.basis (orbitMetric S x) a β σ =
          u1 β P' D' := by
        dsimp only [u1]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hv : ∑ S2, ∑ R2, ∑ τ, projN S x S2 D' * horizMetricInv S x P' R2 *
            twistedMechCurv S x a τ S2 R2 * twistedMetric S.basis (orbitMetric S x) a α τ =
          v1 α P' D' := by
        dsimp only [v1]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hu, hv]; ring
    simp_rw [hpd, sum2_const_mul]; congr 1
    have hP (P') : (∑ D', u1 β P' D' * v1 α P' D') =
        ∑ S1, ∑ R2, projN S x S1 P' * (horizMetricInv S x P' R2 *
          ∑ R1, ∑ S2, horizMetricInv S x S2 R1 *
            ((∑ σ, twistedMechCurv S x a σ S1 R1 * twistedMetric S.basis (orbitMetric S x) a β σ) *
              (∑ τ, twistedMechCurv S x a τ S2 R2 *
                twistedMetric S.basis (orbitMetric S x) a α τ))) := by
      have hd1 (D') : u1 β P' D' * v1 α P' D' =
          ∑ S1, ∑ R2, projN S x S1 P' * (horizMetricInv S x P' R2 *
            ∑ R1, ∑ S2, horizMetricInv S x D' R1 * (projN S x S2 D' *
              ((∑ σ, twistedMechCurv S x a σ S1 R1 *
                  twistedMetric S.basis (orbitMetric S x) a β σ) *
                (∑ τ, twistedMechCurv S x a τ S2 R2 *
                  twistedMetric S.basis (orbitMetric S x) a α τ)))) := by
        dsimp only [u1, v1]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S1 _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R2 _ ↦ ?_
        rw [show ∀ x1 y1 x2 y2 : ℝ, (x1 * y1) * (x2 * y2) = x1 * (x2 * (y1 * y2)) from
          fun _ _ _ _ ↦ by ring]
        congr 2; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun R1 _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S2 _ ↦ by ring
      simp_rw [hd1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S1 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R2 _ ↦ ?_
      simp_rw [← Finset.mul_sum]; congr 2
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R1 _ ↦ ?_
      conv_lhs => arg 2; ext D'; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S2 _ ↦ sum_hInv_left_projN_mul S hx S2 R1 _
    simp_rw [hP]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun S1 _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun R2 _ ↦ sum_projN_hInv_mul S hx S1 R2 _).trans ?_
    have hex (S1 R2) : horizMetricInv S x S1 R2 * ∑ R1, ∑ S2, horizMetricInv S x S2 R1 *
          ((∑ σ, twistedMechCurv S x a σ S1 R1 * twistedMetric S.basis (orbitMetric S x) a β σ) *
            (∑ τ, twistedMechCurv S x a τ S2 R2 *
              twistedMetric S.basis (orbitMetric S x) a α τ)) =
        ∑ R1, ∑ S2, ∑ σ, ∑ τ, horizMetricInv S x S1 R2 * horizMetricInv S x S2 R1 *
          twistedMechCurv S x a σ S1 R1 * twistedMechCurv S x a τ S2 R2 *
          (twistedMetric S.basis (orbitMetric S x) a β σ *
            twistedMetric S.basis (orbitMetric S x) a α τ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hex]; refine Finset.sum_congr rfl fun S1 _ ↦ ?_
    exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun R1 _ ↦ Finset.sum_comm
  simp_rw [hPD, mul_const_mul]; rw [sum2_const_mul, ← twistedMechCurvSq_eq_mechCurvSq S hx a,
    show -(1 / 4 : ℝ) * twistedMechCurvSq S x a = (1 / 4 : ℝ) * -twistedMechCurvSq S x a by ring]
  congr 1; simp_rw [Finset.mul_sum]; rw [sum_comm_2_2]
  have hcol : (∑ S1, ∑ R1, ∑ α, ∑ β, ∑ S2, ∑ R2, ∑ σ, ∑ τ,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β * (horizMetricInv S x S1 R2 *
          horizMetricInv S x S2 R1 * twistedMechCurv S x a σ S1 R1 *
          twistedMechCurv S x a τ S2 R2 * (twistedMetric S.basis (orbitMetric S x) a β σ *
            twistedMetric S.basis (orbitMetric S x) a α τ))) =
      ∑ S1, ∑ R1, ∑ S2, ∑ R2, ∑ σ, ∑ τ, horizMetricInv S x S1 R2 * horizMetricInv S x S2 R1 *
        twistedMechCurv S x a σ S1 R1 * twistedMechCurv S x a τ S2 R2 *
        (∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          twistedMetric S.basis (orbitMetric S x) a β σ *
          twistedMetric S.basis (orbitMetric S x) a α τ) := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [sum_comm_2_2]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [sum_comm_2_2]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  rw [hcol]; simp_rw [sum_twistedMetricInv_mul_twistedMetric_mul_twistedMetric S hx]
  rw [twistedMechCurvSq_def]; simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S1 _ ↦ (sum_comm_2_1 _).trans <|
    Finset.sum_congr rfl fun R2 _ ↦ Finset.sum_congr rfl fun R1 _ ↦
      Finset.sum_congr rfl fun S2 _ ↦ Finset.sum_congr rfl fun σ _ ↦
        Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [horizMetricInv_symm S hxP S2 R1, twistedMechCurv_antisymm S x a τ S2 R2]; ring

private lemma sum_orbit_3_term (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) :
    ∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      ∑ P' : Idx nP nV, ∑ μ : Fin nG,
        checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inr β) *
          checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inr μ) =
      -(1 / 4 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x B C *
        ∑ α : Fin nG, ∑ β : Fin nG, ∑ μ : Fin nG, ∑ ν : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hdInv (α β) : twistedMetricInv S.basis (orbitMetricInv S x) a α β =
      twistedMetricInv S.basis (orbitMetricInv S x) a β α :=
    ((twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i) a).apply
      α β).symm
  have hinner (α β B μ) : checkGamma S x a (Sum.inr μ) (Sum.inl B) (Sum.inr β) *
        checkGamma S x a (Sum.inl B) (Sum.inr α) (Sum.inr μ) =
      -(1 / 4 : ℝ) * ∑ C : Idx nP nV, horizMetricInv S x B C * ∑ ν : Fin nG,
        horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ α) x a *
        (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν β) x a) := by
    rw [checkGamma_inr_inl_inr, checkGamma_inl_inr_inr]
    simp_rw [horizDeriv_twistedMetric_symm S hx B a β, horizDeriv_twistedMetric_symm S hx _ a α μ]
    rw [show ∀ u v : ℝ, (1 / 2 : ℝ) * u * (-(1 / 2 : ℝ) * v) = -(1 / 4 : ℝ) * (v * u) from
      fun _ _ ↦ by ring, sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [hinner, sum2_const_mul, mul_const_mul]; rw [sum2_const_mul]; congr 1
  conv_lhs => simp only [Finset.mul_sum]
  conv_rhs => arg 2; ext B; arg 2; ext C; simp only [Finset.mul_sum]
  rw [sum_comm_2_2]; refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [hdInv β α]; ring

/-- Appendix B evaluation of the vertical remainder contraction
$\tilde d^{\alpha\beta} \check R'_{\alpha\beta}$ on `fullDomain S` for unimodular `G`
(`main.tex` lines 1844–1895). -/
theorem sum_twistedMetricInv_checkRicciRemainderOrbit
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) =
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a +
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x E C * sigmaDeriv S x C * horizChristoffel S x R E R +
      (1 / 4 : ℝ) * sigmaGradSq S x -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x B C *
        ∑ α : Fin nG, ∑ β : Fin nG, ∑ μ : Fin nG, ∑ ν : Fin nG,
          (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) -
      (1 / 4 : ℝ) * mechCurvSq S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hdInv (α β) : twistedMetricInv S.basis (orbitMetricInv S x) a α β =
      twistedMetricInv S.basis (orbitMetricInv S x) a β α :=
    ((twistedMetricInv_symm S.basis (Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i) a).apply
      α β).symm
  have hO1 : (∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        (-(∑ B, horizDeriv S B
          (fun y b ↦ checkGamma S y b (Sum.inl B) (Sum.inr α) (Sum.inr β)) x a))) =
      (1 / 2 : ℝ) * ∑ B, ∑ C, ∑ α, ∑ β,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a := by
    have hhd (B α β) : -(horizDeriv S B
          (fun y b ↦ checkGamma S y b (Sum.inl B) (Sum.inr α) (Sum.inr β)) x a) =
        (1 / 2 : ℝ) * ∑ C, horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
          horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a := by
      simp_rw [checkGamma_inl_inr_inr]
      have hmd (C) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ horizMetricInv S x B C *
          horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) x b) a :=
        mdifferentiableAt_const.mul (mdiffAt_horizDeriv_twistedMetric S hx a C α β)
      have hcd (C) := (diffAt_two S hx (contDiffOn_horizMetricInv_entry S B C)).mul
        (diffAt_horizDeriv_twistedMetric S hx a C α β)
      rw [horizDeriv_const_mul S B (-(1 / 2 : ℝ)) (mdiffAt_sum Finset.univ fun C _ ↦ hmd C),
        horizDeriv_sum S Finset.univ B (fun C _ ↦ hcd C) (fun C _ ↦ hmd C)]; ring
    have hs (α β) : twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          (∑ B, (1 / 2 : ℝ) * ∑ C, horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a) =
        (1 / 2 : ℝ) * ∑ B, ∑ C, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a := by
      rw [sum_const_mul, mul_const_mul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [← Finset.sum_neg_distrib, hhd, hs]; rw [sum2_const_mul]; congr 1
    exact sum_comm_2_2 _
  have hO2 := sum_orbit_2_term S hx a
  have hO3 := sum_orbit_3_term S hx a
  have hO4 : (∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        ∑ μ, ∑ D', checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr β) *
          checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inl D')) =
      -(1 / 4 : ℝ) * ∑ B, ∑ C, horizMetricInv S x B C * ∑ α, ∑ β, ∑ μ, ∑ ν,
        (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a) := by
    have heq : (∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          ∑ μ, ∑ D', checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr β) *
            checkGamma S x a (Sum.inr μ) (Sum.inr α) (Sum.inl D')) =
        ∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          ∑ P', ∑ μ, checkGamma S x a (Sum.inr μ) (Sum.inl P') (Sum.inr β) *
            checkGamma S x a (Sum.inl P') (Sum.inr α) (Sum.inr μ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hdInv α β]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun D' _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
        rw [checkGamma_inl_inr_inr_symm S hx, checkGamma_inr_inl_inr_symm]; ring
    rw [heq, hO3]
  have hO5 : -(∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        ∑ E', checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
          ((∑ R, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E')) =
      (1 / 2 : ℝ) * ∑ E, ∑ C, ∑ R,
          horizMetricInv S x E C * sigmaDeriv S x C * horizChristoffel S x R E R +
      (1 / 4 : ℝ) * sigmaGradSq S x := by
    have hexp (α β) : -(twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          ∑ E', checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
            ((∑ R, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E')) =
        (1 / 2 : ℝ) * ∑ E, ∑ C, horizMetricInv S x E C *
          ((∑ R, horizChristoffel S x R E R) + (1 / 2 : ℝ) * sigmaDeriv S x E) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α β) x a) := by
      have hE (E') : checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
            ((∑ R, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E') =
          -(1 / 2 : ℝ) * ∑ C, horizMetricInv S x E' C *
            ((∑ R, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E') *
            horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α β) x a := by
        rw [checkGamma_inl_inr_inr, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hE]; rw [← Finset.mul_sum, show ∀ d s : ℝ, -(d * (-(1 / 2 : ℝ) * s)) =
        (1 / 2 : ℝ) * (d * s) from fun _ _ ↦ by ring, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun E _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ ↦ by ring
    calc -∑ α, ∑ β, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            ∑ E', checkGamma S x a (Sum.inl E') (Sum.inr α) (Sum.inr β) *
              ((∑ R, horizChristoffel S x R E' R) + (1 / 2 : ℝ) * sigmaDeriv S x E')
        = (1 / 2 : ℝ) * ∑ α, ∑ β, ∑ E, ∑ C, horizMetricInv S x E C *
            ((∑ R, horizChristoffel S x R E R) + (1 / 2 : ℝ) * sigmaDeriv S x E) *
            (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
              horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b α β) x a) := by
          rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib, hexp]
          exact sum2_const_mul ..
      _ = (1 / 2 : ℝ) * ∑ E, ∑ C, horizMetricInv S x E C *
            ((∑ R, horizChristoffel S x R E R) + (1 / 2 : ℝ) * sigmaDeriv S x E) *
            sigmaDeriv S x C := by
          congr 1; rw [sum_comm_2_2]
          refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
          rw [← sum_twistedMetricInv_mul_horizDeriv_twistedMetric S hx a C, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := by
          have hs : (∑ E, ∑ C, horizMetricInv S x E C *
                ((∑ R, horizChristoffel S x R E R) + (1 / 2 : ℝ) * sigmaDeriv S x E) *
                sigmaDeriv S x C) =
              (∑ E, ∑ C, ∑ R, horizMetricInv S x E C * sigmaDeriv S x C *
                  horizChristoffel S x R E R) +
                (1 / 2 : ℝ) * sigmaGradSq S x := by
            simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
            · rw [sigmaGradSq_def, ← sum2_const_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs, mul_add]; ring
  have hd (u x1 x2 x3 x4 x5 : ℝ) :
      u * (-x1 + x2 + x3 + x4 - x5) = -(u * x1) + u * x2 + u * x3 + u * x4 - u * x5 := by ring
  have hO1' : (∑ α, ∑ β, -(twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        ∑ B, horizDeriv S B
          (fun y b ↦ checkGamma S y b (Sum.inl B) (Sum.inr α) (Sum.inr β)) x a)) =
      (1 / 2 : ℝ) * ∑ B, ∑ C, ∑ α, ∑ β,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          horizDeriv S B (fun y b ↦ horizMetricInv S y B C *
            horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a := by
    simp_rw [← mul_neg]; exact hO1
  simp_rw [checkRicciRemainderOrbit_eq_reduced S hx, hd, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [hO1', hO2, hO3, hO4]; linarith [hO5]

/-- Block splitting of `sum_twistedMetricInv_checkRicciRemainderOrbit` into $\mathcal P$ and
$\mathcal V$ indices (`main.tex` lines 1848–1887). -/
theorem sum_twistedMetricInv_checkRicciRemainderOrbit_blocks
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) =
      (1 / 2 : ℝ) * ((∑ B : Fin nP, ∑ C : Fin nP, ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S x) a α β * horizDeriv S (Sum.inl B)
            (fun y b ↦ horizMetricInv S y (Sum.inl B) (Sum.inl C) * horizDeriv S (Sum.inl C)
              (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a) +
        (∑ B : Fin nP, ∑ c : Fin nV, ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S x) a α β * horizDeriv S (Sum.inl B)
            (fun y b ↦ horizMetricInv S y (Sum.inl B) (Sum.inr c) * horizDeriv S (Sum.inr c)
              (fun z c' ↦ twistedMetric S.basis (orbitMetric S z) c' α β) y b) x a) +
        (∑ q : Fin nV, ∑ C : Fin nP, ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S x) a α β * horizDeriv S (Sum.inr q)
            (fun y b ↦ horizMetricInv S y (Sum.inr q) (Sum.inl C) * horizDeriv S (Sum.inl C)
              (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a) +
        (∑ q : Fin nV, ∑ c : Fin nV, ∑ α, ∑ β,
          twistedMetricInv S.basis (orbitMetricInv S x) a α β * horizDeriv S (Sum.inr q)
            (fun y b ↦ horizMetricInv S y (Sum.inr q) (Sum.inr c) * horizDeriv S (Sum.inr c)
              (fun z c' ↦ twistedMetric S.basis (orbitMetric S z) c' α β) y b) x a)) +
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * sigmaDeriv S x C *
          ((∑ R : Fin nP, horizChristoffel S x (Sum.inl R) E (Sum.inl R)) +
            ∑ q : Fin nV, horizChristoffel S x (Sum.inr q) E (Sum.inr q)) +
      (1 / 4 : ℝ) * sigmaGradSq S x -
      (1 / 2 : ℝ) * ((∑ B : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl B) (Sum.inl C) *
          ∑ α, ∑ β, ∑ μ, ∑ ν, (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S (Sum.inl C)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S (Sum.inl B)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a)) +
        (∑ B : Fin nP, ∑ c : Fin nV, horizMetricInv S x (Sum.inl B) (Sum.inr c) *
          ∑ α, ∑ β, ∑ μ, ∑ ν, (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S (Sum.inr c)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S (Sum.inl B)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a)) +
        (∑ q : Fin nV, ∑ C : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl C) *
          ∑ α, ∑ β, ∑ μ, ∑ ν, (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S (Sum.inl C)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S (Sum.inr q)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a)) +
        (∑ q : Fin nV, ∑ c : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr c) *
          ∑ α, ∑ β, ∑ μ, ∑ ν, (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
            horizDeriv S (Sum.inr c)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
            horizDeriv S (Sum.inr q)
              (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a))) -
      (1 / 4 : ℝ) * mechCurvSq S x := by
  rw [sum_twistedMetricInv_checkRicciRemainderOrbit S hx a]
  have hs1 := sum_idx_pair_blocks fun B C ↦ ∑ α, ∑ β,
    twistedMetricInv S.basis (orbitMetricInv S x) a α β * horizDeriv S B (fun y b ↦
      horizMetricInv S y B C *
        horizDeriv S C (fun z c ↦ twistedMetric S.basis (orbitMetric S z) c α β) y b) x a
  have hs4 := sum_idx_pair_blocks fun B C ↦ horizMetricInv S x B C * ∑ α, ∑ β, ∑ μ, ∑ ν,
    (twistedMetricInv S.basis (orbitMetricInv S x) a α β *
      horizDeriv S C (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ β) x a) *
    (twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
      horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν α) x a)
  have hs2 : (∑ E : Idx nP nV, ∑ C : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x E C * sigmaDeriv S x C * horizChristoffel S x R E R) =
      ∑ E : Idx nP nV, ∑ C : Idx nP nV, horizMetricInv S x E C * sigmaDeriv S x C *
        ((∑ R : Fin nP, horizChristoffel S x (Sum.inl R) E (Sum.inl R)) +
          ∑ q : Fin nV, horizChristoffel S x (Sum.inr q) E (Sum.inr q)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, Fintype.sum_sum_type]
  rw [hs1, hs2, hs4]

end RicciRemaindersOrbit

end Papers.arxiv_2302_06095

end
