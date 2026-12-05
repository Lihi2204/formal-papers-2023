module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.DiffeoFlowApprox
public import Papers.arxiv_2312_12903.DiffeoContinuousApprox
public import Papers.arxiv_2312_12903.MainTheorems
public import Papers.arxiv_2312_12903.DiagAffineUAP
public import Papers.arxiv_2312_12903.LieBracketApprox

/-!
# Slimmed Finite Control Families, Affine Control Systems, and Continuous UAP Corollaries

Formalization of Sections 4.2–4.5 (Corollaries 2–5) from Yifei Duan and Yongqiang Cai,
*A Minimal Control Family of Dynamical Systems for Universal Approximation* (`arXiv:2312.12903v1`,
`root.tex`, lines 895–959):

1. **Slimmed finite control families** (`root.tex:899-909`, Corollary 2
   `\label{th:th:UAP_ReLU_family_corollary}`): formalizes the paper's literal unsigned family
   $\mathcal{F}^*_0 = \{x \mapsto E_{ij} x,\ x \mapsto e_i\}$ (`unsignedFiniteLinearFamily`),
   proves that $\mathcal{H}(\mathcal{F}^*_0 \cup \{\pm \mathrm{ReLU}\})$ leaves the non-negative
   orthant $[0, \infty)^d$ invariant under non-negative flow times and therefore fails the
   $C(\Omega)$-UAP for $d \ge 1$ (`not_hasCUAP_flowHypothesisSpace_unsignedFiniteSymmReluFamily`),
   and proves Corollary 2 for the symmetrized finite generators
   $\mathcal{F}^{*, \pm}_0 = \{x \mapsto \pm E_{ij} x,\ x \mapsto \pm e_i\}$
   (`signedFiniteLinearFamily`, `signedFiniteReluFamily`, `signedFiniteSymmReluFamily`).
2. **Affine control system** (`root.tex:915-930`, Eq. `\eqref{eq:affine_control_system}` and
   Corollary 3 `\label{th:th:UAP_ReLU_family_corollary_2}`): piecewise-constant controls
   $u : [0, \tau] \to \mathbb{R}^{d^2 + d + 1}$ for $\dot x(t) = \sum_{i=1}^m u_i(t) f_i(x)$ with
   $f_i \in \mathcal{F}^*_1$ uniformly approximate every $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$
   for $d \ge 2$ (`exists_piecewiseConstControl_approx_diffZero`).
3. **$L^p$-UAP for continuous functions** (`root.tex:933-941`, Corollary 4
   `\label{th:UAP_well_function}`): for $d \ge 2$, $1 \le p < \infty$, and a restricted
   affine-invariant family $\mathcal{F}$ whose span closure contains a fully coordinate nonlinear
   Lipschitz map, $\mathcal{H}(\mathcal{F})$ has the $L^p(\Omega)$-UAP for $C(\Omega, \mathbb{R}^d)$
   (`hasLpUAP_flowHypothesisSpace_of_restrictedAffine_span`).
4. **$C$-UAP for continuous functions with extra dimensions** (`root.tex:943-958`, Corollary 5):
   for $d \ge \max(2 n_x + 1, n_y)$, $\{\beta \circ \Phi \circ \alpha \mid \Phi \in
   \mathcal{H}(\mathcal{F}_1)\}$ has the $C(\mathcal{K})$-UAP for $C(\mathcal{K}, \mathbb{R}^{n_y})$
   (`hasCUAP_projectedFlowHypothesisSpace`).

## Main declarations

* `unsignedFiniteLinearFamily`, `unsignedFiniteReluFamily`, `unsignedFiniteSymmReluFamily`,
  `not_hasCUAP_flowHypothesisSpace_unsignedFiniteSymmReluFamily`: counterexample to the literal
  unsigned Corollary 2 (`root.tex:900-909`).
* `signedFiniteLinearFamily`, `signedFiniteReluFamily`, `signedFiniteSymmReluFamily`,
  `hasCUAP_flowHypothesisSpace_signedFiniteSymmReluFamily`,
  `hasCUAP_flowHypothesisSpace_signedFiniteReluFamily`,
  `hasCUAP_flowHypothesisSpace_signedFiniteReluFamily_iff_two_le`: Corollary 2.
* `finiteReluBasis`, `PiecewiseConstControl`,
  `PiecewiseConstControl.isGloballyLipschitz_toVectorField_finiteReluBasis`,
  `exists_piecewiseConstControl_approx_diffZero`:
  Corollary 3.
* `isCoordNonlinear_of_nonempty_bounded_zeroSet`,
  `hasLpUAP_flowHypothesisSpace_of_restrictedAffine_span`: Corollary 4.
* `fixedProjectedFlowHypothesisSpace`, `projectedFlowHypothesisSpace`,
  `hasCUAP_fixedProjectedFlowHypothesisSpace`, `hasCUAP_projectedFlowHypothesisSpace`: Corollary 5
  (`root.tex:954-958`).

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Eq. (17) & Corollary 2 (`root.tex:900-909`):
    `unsignedFiniteLinearFamily`, `signedFiniteLinearFamily`, `signedFiniteReluFamily`,
    `signedFiniteSymmReluFamily`, `not_hasCUAP_flowHypothesisSpace_unsignedFiniteSymmReluFamily`,
    `hasCUAP_flowHypothesisSpace_signedFiniteSymmReluFamily`,
    `hasCUAP_flowHypothesisSpace_signedFiniteReluFamily`,
    `hasCUAP_flowHypothesisSpace_signedFiniteReluFamily_iff_two_le`.
  - Eq. (18) & Corollary 3 (`root.tex:917-930`):
    `finiteReluBasis`, `PiecewiseConstControl`,
    `PiecewiseConstControl.isGloballyLipschitz_toVectorField_finiteReluBasis`,
    `exists_piecewiseConstControl_approx_diffZero`.
  - Corollary 4 (`root.tex:936-941`):
    `hasLpUAP_flowHypothesisSpace_of_restrictedAffine_span`,
    `isCoordNonlinear_of_nonempty_bounded_zeroSet`.
  - Corollary 5 (`root.tex:954-958`): `fixedProjectedFlowHypothesisSpace`,
    `projectedFlowHypothesisSpace`, `hasCUAP_fixedProjectedFlowHypothesisSpace`,
    `hasCUAP_projectedFlowHypothesisSpace`.

## Formalization Notes

* `root.tex:900-909` (Corollary 2 `\label{th:th:UAP_ReLU_family_corollary}`): the paper defines
  $\mathcal{F}^*_0 = \{x \mapsto E_{ij} x \text{ or } x \mapsto e_i\}$ without $\pm$ signs. Because
  $\mathcal{H}(\mathcal{F})$ restricts flow durations to $\tau_r \ge 0$, every map in
  $\mathcal{H}(\mathcal{F}^*_0 \cup \{\pm \mathrm{ReLU}\})$ leaves the non-negative orthant
  $[0, \infty)^d$ invariant (`not_hasCUAP_flowHypothesisSpace_unsignedFiniteSymmReluFamily`).
  Including $\pm$ signs on $E_{ij} x$ and $e_i$ (`signedFiniteLinearFamily`) restores symmetry and
  the $C(\Omega)$-UAP (`hasCUAP_flowHypothesisSpace_signedFiniteSymmReluFamily`,
  `hasCUAP_flowHypothesisSpace_signedFiniteReluFamily_iff_two_le`).
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### Section 4.2: Slimmed Finite Control Families (Corollary 2) -/

/-- Literal unsigned finite linear/translation generator set
$\mathcal{F}^*_0 = \{x \mapsto E_{ij} x,\ x \mapsto e_i\}$ (`root.tex`, Eq. (17)). -/
noncomputable def unsignedFiniteLinearFamily (d : ℕ) : ControlFamily d :=
  { f | (∃ i j : Fin d, f = affineVecMap (Matrix.single i j 1) 0) ∨
        (∃ i : Fin d, f = affineVecMap 0 (EuclideanSpace.single i 1)) }

theorem unsignedFiniteLinearFamily_def (d : ℕ) :
    unsignedFiniteLinearFamily d =
      { f | (∃ i j : Fin d, f = affineVecMap (Matrix.single i j 1) 0) ∨
            (∃ i : Fin d, f = affineVecMap 0 (EuclideanSpace.single i 1)) } := by
  rfl

@[simp]
theorem mem_unsignedFiniteLinearFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ unsignedFiniteLinearFamily d ↔
      (∃ i j : Fin d, f = affineVecMap (Matrix.single i j 1) 0) ∨
      (∃ i : Fin d, f = affineVecMap 0 (EuclideanSpace.single i 1)) := by
  rfl

/-- Literal unsigned finite ReLU family $\mathcal{F}^*_1 = \mathcal{F}^*_0 \cup \{\mathrm{ReLU}\}$
(`root.tex`, line 904). -/
noncomputable def unsignedFiniteReluFamily (d : ℕ) : ControlFamily d :=
  unsignedFiniteLinearFamily d ∪ {reluVec d}

@[simp]
theorem mem_unsignedFiniteReluFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ unsignedFiniteReluFamily d ↔ f ∈ unsignedFiniteLinearFamily d ∨ f = reluVec d := by
  rfl

/-- Literal unsigned finite symmetric-ReLU family
$\mathcal{F}^*_2 = \mathcal{F}^*_0 \cup \{\pm \mathrm{ReLU}\}$ (`root.tex`, line 904). -/
noncomputable def unsignedFiniteSymmReluFamily (d : ℕ) : ControlFamily d :=
  unsignedFiniteLinearFamily d ∪ {reluVec d, -reluVec d}

@[simp]
theorem mem_unsignedFiniteSymmReluFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ unsignedFiniteSymmReluFamily d ↔
      f ∈ unsignedFiniteLinearFamily d ∨ f = reluVec d ∨ f = -reluVec d := by
  simp only [unsignedFiniteSymmReluFamily, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma matrix_pow_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) (k : ℕ) :
    ∀ r c, 0 ≤ (M ^ k) r c := by
  induction k with
  | zero =>
    intro r c
    by_cases hrc : r = c <;> simp [hrc]
  | succ k ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih r m) (hM m c)

private lemma matrix_exp_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) (r c : Fin d) :
    0 ≤ NormedSpace.exp M r c := by
  rw [← (Matrix.exp_series_hasSum_exp_apply M r c).tsum_eq]
  exact tsum_nonneg fun k ↦ by
    rw [Rat.smul_def]
    exact mul_nonneg (Rat.cast_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (matrix_pow_nonneg hM k r c)

private lemma nonneg_flow_unsignedFiniteSymmReluFamily {d : ℕ} {h : Vec d → Vec d}
    (hh : h ∈ flowHypothesisSpace (unsignedFiniteSymmReluFamily d))
    {x : Vec d} (hx : ∀ k : Fin d, 0 ≤ x k) :
    ∀ k : Fin d, 0 ≤ h x k := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh generalizing x with
  | id => exact hx
  | @step f g hfF hfLip τ hτ _ ih =>
    simp only [Function.comp_apply]
    have hgx : ∀ k : Fin d, 0 ≤ g x k := fun k ↦ ih hx k
    intro r
    rcases mem_unsignedFiniteSymmReluFamily_iff.mp hfF with
      (⟨i, j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl
    · rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap _ _) τ (g x), flowMap_linear]
      change 0 ≤ (NormedSpace.exp (τ • Matrix.single i j (1 : ℝ))).mulVec (g x).ofLp r
      rw [Matrix.mulVec]
      refine Finset.sum_nonneg fun c _ ↦ mul_nonneg ?_ (hgx c)
      refine matrix_exp_nonneg (fun a b ↦ ?_) r c
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      split_ifs <;> positivity
    · rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap _ _) τ (g x), flowMap_const,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hir : i = r
      · subst hir; simp; linarith [hgx i]
      · simp [Ne.symm hir, hgx r]
    · rw [flowMap_congr_proof hfLip (isGloballyLipschitz_reluVec d) τ (g x), flowMap_reluVec,
        PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply, leakyRelu_of_nonneg _ (hgx r)]
      exact mul_nonneg (Real.exp_pos τ).le (hgx r)
    · rw [flowMap_congr_proof hfLip (isGloballyLipschitz_neg (isGloballyLipschitz_reluVec d)) τ
          (g x), flowMap_neg_reluVec, PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply,
        leakyRelu_of_nonneg _ (hgx r)]
      exact mul_nonneg (Real.exp_pos (-τ)).le (hgx r)

/-- **Counterexample to the literal unsigned Corollary 2** (`root.tex:900-909`):
for every $d \ge 1$, every map $h \in \mathcal{H}(\mathcal{F}^*_0 \cup \{\pm \mathrm{ReLU}\})$
with $\mathcal{F}^*_0 = \{x \mapsto E_{ij} x,\ x \mapsto e_i\}$ preserves $[0, \infty)^d$ under
non-negative flow durations $\tau_r \ge 0$, so $\mathcal{H}(\mathcal{F}^*_2)$ cannot uniformly
approximate the orientation-preserving translation
$x \mapsto x - \mathbf{1} \in \mathrm{Diff}_0(\mathbb{R}^d)$ on $\Omega = \{0\}$. -/
theorem not_hasCUAP_flowHypothesisSpace_unsignedFiniteSymmReluFamily {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ∞ω} :
    ¬ HasCUAP ({(0 : Vec d)} : Set (Vec d)) (diffZeroFunSet d n)
        (flowHypothesisSpace (unsignedFiniteSymmReluFamily d)) := by
  intro hUAP
  let b_neg : Vec d := WithLp.toLp 2 (fun _ : Fin d ↦ (-1 : ℝ))
  let Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d :=
    { toFun := fun x ↦ x + b_neg
      invFun := fun x ↦ x - b_neg
      left_inv := fun x ↦ add_sub_cancel_right x b_neg
      right_inv := fun x ↦ sub_add_cancel x b_neg
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff]
        exact (contDiff_id.add contDiff_const).of_le le_top
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff]
        exact (contDiff_id.sub contDiff_const).of_le le_top }
  have hΦ_mem : (Φ : Vec d → Vec d) ∈ diffZeroFunSet d n := by
    rw [mem_diffZeroFunSet_iff]
    refine ⟨Φ, mem_diffZero_iff.mpr fun x ↦ ?_, rfl⟩
    have hfd : fderiv ℝ (Φ : Vec d → Vec d) x = ContinuousLinearMap.id ℝ (Vec d) := by
      have heq : (Φ : Vec d → Vec d) = fun y ↦ y + b_neg := rfl
      rw [heq]; simp
    rw [hfd]
    change LinearMap.det (LinearMap.id : Vec d →ₗ[ℝ] Vec d) > 0
    rw [LinearMap.det_id]
    exact zero_lt_one
  obtain ⟨h, hh_mem, hh_err⟩ := hasCUAP_iff.mp hUAP (Φ : Vec d → Vec d) hΦ_mem (1 / 2) (by norm_num)
  have h0_nn : 0 ≤ h 0 ⟨0, hd⟩ :=
    nonneg_flow_unsignedFiniteSymmReluFamily hh_mem (fun _ ↦ le_rfl) ⟨0, hd⟩
  have herr0 := (abs_apply_le_supVecNorm ((Φ : Vec d → Vec d) 0 - h 0) ⟨0, hd⟩).trans
    (hh_err 0 (Set.mem_singleton 0))
  have hΦ0 : (Φ : Vec d → Vec d) 0 ⟨0, hd⟩ = -1 := by
    change ((0 : Vec d) + b_neg) ⟨0, hd⟩ = -1
    simp [b_neg]
  rw [PiLp.sub_apply, hΦ0] at herr0
  linarith [(abs_le.mp herr0).1]

/-- Repaired symmetric finite linear/translation generator family
$\mathcal{F}^{*, \pm}_0 = \{x \mapsto \pm E_{ij} x,\ x \mapsto \pm e_i\}$ (`root.tex:900-909`). -/
noncomputable def signedFiniteLinearFamily (d : ℕ) : ControlFamily d :=
  { f | (∃ (s : ℝ) (i j : Fin d), (s = 1 ∨ s = -1) ∧
          f = affineVecMap (Matrix.single i j s) 0) ∨
        (∃ (s : ℝ) (i : Fin d), (s = 1 ∨ s = -1) ∧
          f = affineVecMap 0 (EuclideanSpace.single i s)) }

theorem signedFiniteLinearFamily_def (d : ℕ) :
    signedFiniteLinearFamily d =
      { f | (∃ (s : ℝ) (i j : Fin d), (s = 1 ∨ s = -1) ∧
              f = affineVecMap (Matrix.single i j s) 0) ∨
            (∃ (s : ℝ) (i : Fin d), (s = 1 ∨ s = -1) ∧
              f = affineVecMap 0 (EuclideanSpace.single i s)) } := by
  rfl

@[simp]
theorem mem_signedFiniteLinearFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ signedFiniteLinearFamily d ↔
      (∃ (s : ℝ) (i j : Fin d), (s = 1 ∨ s = -1) ∧
        f = affineVecMap (Matrix.single i j s) 0) ∨
      (∃ (s : ℝ) (i : Fin d), (s = 1 ∨ s = -1) ∧
        f = affineVecMap 0 (EuclideanSpace.single i s)) := by
  rfl

/-- Symmetrized finite ReLU family
$\mathcal{F}^{*, \pm}_1 = \mathcal{F}^{*, \pm}_0 \cup \{\mathrm{ReLU}\}$ (`root.tex:904`). -/
noncomputable def signedFiniteReluFamily (d : ℕ) : ControlFamily d :=
  signedFiniteLinearFamily d ∪ {reluVec d}

@[simp]
theorem mem_signedFiniteReluFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ signedFiniteReluFamily d ↔ f ∈ signedFiniteLinearFamily d ∨ f = reluVec d := by
  rfl

/-- Symmetrized finite symmetric-ReLU family
$\mathcal{F}^{*, \pm}_2 = \mathcal{F}^{*, \pm}_0 \cup \{\pm \mathrm{ReLU}\}$ (`root.tex:904`). -/
noncomputable def signedFiniteSymmReluFamily (d : ℕ) : ControlFamily d :=
  signedFiniteLinearFamily d ∪ {reluVec d, -reluVec d}

@[simp]
theorem mem_signedFiniteSymmReluFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ signedFiniteSymmReluFamily d ↔
      f ∈ signedFiniteLinearFamily d ∨ f = reluVec d ∨ f = -reluVec d := by
  simp only [signedFiniteSymmReluFamily, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma isLipschitz_signedFiniteLinearFamily (d : ℕ) :
    (signedFiniteLinearFamily d).IsLipschitz := by
  rw [ControlFamily.isLipschitz_iff]
  rintro f (⟨s, i, j, _, rfl⟩ | ⟨s, i, _, rfl⟩) <;> exact isGloballyLipschitz_affineVecMap _ _

private lemma isSymmetric_signedFiniteLinearFamily (d : ℕ) :
    (signedFiniteLinearFamily d).IsSymmetric := by
  rw [ControlFamily.isSymmetric_iff]
  rintro f (⟨s, i, j, hs, rfl⟩ | ⟨s, i, hs, rfl⟩)
  · refine Or.inl ⟨-s, i, j, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · ext x r
      simp only [Pi.neg_apply, PiLp.neg_apply, affineVecMap_apply, PiLp.zero_apply, add_zero,
        Matrix.single_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> ring
  · refine Or.inr ⟨-s, i, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · ext x r
      simp only [Pi.neg_apply, PiLp.neg_apply, affineVecMap_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, PiLp.single_apply]
      split_ifs <;> ring

private lemma affineVecMap_mem_span_signedFiniteLinearFamily {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) :
    affineVecMap A b ∈ Submodule.span ℝ (signedFiniteLinearFamily d) := by
  have hdecomp : affineVecMap A b =
      (∑ i : Fin d, ∑ j : Fin d, A i j • affineVecMap (Matrix.single i j 1) 0) +
      (∑ i : Fin d, b i • affineVecMap 0 (EuclideanSpace.single i 1)) := by
    ext x r
    simp only [Pi.add_apply, PiLp.add_apply, Finset.sum_apply, WithLp.ofLp_sum, Pi.smul_apply,
      affineVecMap_apply]
    have hmat : (∑ i : Fin d, ∑ j : Fin d,
        (A i j • affineVecMap (Matrix.single i j (1 : ℝ)) 0 x).ofLp r) =
        ∑ j : Fin d, A r j * x j := by
      have hrow : ∀ i : Fin d, (∑ j : Fin d,
          (A i j • affineVecMap (Matrix.single i j (1 : ℝ)) 0 x).ofLp r) =
          if i = r then ∑ j : Fin d, A r j * x j else 0 := by
        intro i
        by_cases hir : i = r
        · subst hir
          simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, affineVecMap_apply,
            PiLp.zero_apply, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j
            (fun c _ hcj ↦ by simp [Ne.symm hcj])
            (fun h ↦ (h (Finset.mem_univ j)).elim)]
          simp
        · simp only [hir, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, affineVecMap_apply,
            PiLp.zero_apply, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h0 : (∑ c : Fin d, (Matrix.single i j (1 : ℝ)) r c * x c) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by simp [hir]
          rw [h0, mul_zero]
      simp_rw [hrow]
      simp
    have hvec : (∑ i : Fin d, (b i • affineVecMap 0 (EuclideanSpace.single i (1 : ℝ)) x).ofLp r) =
        b r := by
      rw [Finset.sum_eq_single r (fun i _ hir ↦ by
        simp [affineVecMap_apply, Ne.symm hir])
        (fun h ↦ (h (Finset.mem_univ r)).elim)]
      simp [affineVecMap_apply]
    rw [hmat, hvec]
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨1, i, j, Or.inl rfl, rfl⟩)))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨1, i, Or.inl rfl, rfl⟩)))

private lemma linearFlow_approx_signedFiniteLinearFamily {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (Vec d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ ∈ flowHypothesisSpace (signedFiniteLinearFamily d), ∀ x ∈ K,
      ‖flowMap (affineVecMap A b) (isGloballyLipschitz_affineVecMap A b) τ x - ψ x‖ ≤ δ := by
  obtain ⟨m, f_i, a_i, hf_mem, ha_nn, heq⟩ :=
    exists_nonneg_linComb_of_mem_span (isSymmetric_signedFiniteLinearFamily d)
      (affineVecMap_mem_span_signedFiniteLinearFamily A b)
  obtain ⟨ψ, hψ_mem, hψ_err⟩ := flow_sum_approx (isLipschitz_signedFiniteLinearFamily d)
    m f_i hf_mem a_i ha_nn hτ hK hδ
  refine ⟨ψ, hψ_mem, fun x hx ↦ ?_⟩
  have hconv : flowMap (affineVecMap A b) (isGloballyLipschitz_affineVecMap A b) τ x =
      flowMap (fun y ↦ ∑ i : Fin m, a_i i • f_i i y)
        (isGloballyLipschitz_sum_smul (isLipschitz_signedFiniteLinearFamily d) hf_mem a_i)
        τ x := by
    have haux : ∀ (g₁ g₂ : Vec d → Vec d) (hg₁ : IsGloballyLipschitz g₁)
        (hg₂ : IsGloballyLipschitz g₂), g₁ = g₂ → flowMap g₁ hg₁ τ x = flowMap g₂ hg₂ τ x := by
      rintro g₁ g₂ hg₁ hg₂ rfl; exact flowMap_congr_proof hg₁ hg₂ τ x
    exact haux _ _ _ _ heq
  rw [hconv]; exact hψ_err x hx

/-- **Corollary 2 (Part 1, repaired symmetric generators)**
(`root.tex:906-909`):
for every $d \ge 0$, $\mathcal{H}(\mathcal{F}^{*, \pm}_2)$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_signedFiniteSymmReluFamily {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (signedFiniteSymmReluFamily d)) := by
  refine hasCUAP_flowHypothesisSpace_of_flow_approx hΩ
    (hasCUAP_flowHypothesisSpace_symmReluControlFamily hn hΩ) fun f hfF hfLip τ hτ K hK δ hδ ↦ ?_
  have hsub0 : signedFiniteLinearFamily d ⊆ signedFiniteSymmReluFamily d := subset_union_left
  rcases mem_symmReluControlFamily_iff.mp hfF with hlin | rfl | rfl
  · obtain ⟨A, b, rfl⟩ := mem_linearControlFamily_iff.mp hlin
    obtain ⟨ψ, hψ_mem, hψ_err⟩ := linearFlow_approx_signedFiniteLinearFamily A b hτ hK hδ
    refine ⟨ψ, flowHypothesisSpace_mono hsub0 hψ_mem, fun x hx ↦ ?_⟩
    rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap A b) τ x]
    exact hψ_err x hx
  · exact ⟨flowMap (reluVec d) hfLip τ,
      flowMap_mem_flowHypothesisSpace (Or.inr (Or.inl rfl)) hfLip hτ,
      fun x _ ↦ by simp [hδ.le]⟩
  · exact ⟨flowMap (-reluVec d) hfLip τ,
      flowMap_mem_flowHypothesisSpace (Or.inr (Or.inr rfl)) hfLip hτ,
      fun x _ ↦ by simp [hδ.le]⟩

/-- **Corollary 2 (Part 2, sufficiency for $d \ge 2$)**
(`root.tex:906-909`):
for $d \ge 2$, $\mathcal{H}(\mathcal{F}^{*, \pm}_1)$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_signedFiniteReluFamily {d : ℕ} (hd : 2 ≤ d) {n : ℕ∞ω}
    (hn : 1 ≤ n) {Ω : Set (Vec d)} (hΩ : IsCompact Ω) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (signedFiniteReluFamily d)) := by
  refine hasCUAP_flowHypothesisSpace_of_flow_approx hΩ
    (hasCUAP_flowHypothesisSpace_reluControlFamily hd hn hΩ) fun f hfF hfLip τ hτ K hK δ hδ ↦ ?_
  have hsub0 : signedFiniteLinearFamily d ⊆ signedFiniteReluFamily d := subset_union_left
  rcases mem_reluControlFamily_iff.mp hfF with hlin | rfl
  · obtain ⟨A, b, rfl⟩ := mem_linearControlFamily_iff.mp hlin
    obtain ⟨ψ, hψ_mem, hψ_err⟩ := linearFlow_approx_signedFiniteLinearFamily A b hτ hK hδ
    refine ⟨ψ, flowHypothesisSpace_mono hsub0 hψ_mem, fun x hx ↦ ?_⟩
    rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap A b) τ x]
    exact hψ_err x hx
  · exact ⟨flowMap (reluVec d) hfLip τ,
      flowMap_mem_flowHypothesisSpace (Or.inr rfl) hfLip hτ,
      fun x _ ↦ by simp [hδ.le]⟩

/-- **Corollary 2 (Part 3, characterization)**
(`root.tex:906-909`):
for $d \ge 1$, $\mathcal{H}(\mathcal{F}^{*, \pm}_1)$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$ on every compact domain $\Omega \subset \mathbb{R}^d$ if and
only if $d \ge 2$. -/
theorem hasCUAP_flowHypothesisSpace_signedFiniteReluFamily_iff_two_le {d : ℕ} (hd1 : 1 ≤ d)
    {n : ℕ∞ω} (hn : 1 ≤ n) :
    (∀ (Ω : Set (Vec d)), IsCompact Ω →
      HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (signedFiniteReluFamily d))) ↔ 2 ≤ d := by
  refine ⟨fun hall ↦ ?_, fun hd Ω hΩ ↦ hasCUAP_flowHypothesisSpace_signedFiniteReluFamily hd hn hΩ⟩
  by_contra hlt2
  have hd_eq : d = 1 := by omega
  subst hd_eq
  have hsub : signedFiniteReluFamily 1 ⊆ reluControlFamily 1 := by
    rintro f ((⟨s, i, j, _, rfl⟩ | ⟨s, i, _, rfl⟩) | rfl)
    · exact mem_reluControlFamily_iff.mpr (Or.inl (mem_linearControlFamily_iff.mpr ⟨_, _, rfl⟩))
    · exact mem_reluControlFamily_iff.mpr (Or.inl (mem_linearControlFamily_iff.mpr ⟨_, _, rfl⟩))
    · exact mem_reluControlFamily_iff.mpr (Or.inr rfl)
  let Ω : Set (Vec 1) := Metric.closedBall 0 1
  have hmem : ∀ r : ℝ, |r| ≤ 1 → EuclideanSpace.single (0 : Fin 1) r ∈ Ω := fun r hr ↦ by
    simp [Ω, Metric.mem_closedBall, dist_eq_norm, hr]
  exact not_hasCUAP_flowHypothesisSpace_reluControlFamily_one (by norm_num : (-1 : ℝ) < 1)
    (hmem (-1) (by norm_num)) (hmem 1 (by norm_num)) (hmem (((-1 : ℝ) + 1) / 2) (by norm_num))
    (hasCUAP_iff.mpr fun g hg ε hε ↦ by
      obtain ⟨h, hh_mem, hh_err⟩ := hasCUAP_iff.mp (hall Ω (isCompact_closedBall 0 1)) g hg ε hε
      exact ⟨h, flowHypothesisSpace_mono hsub hh_mem, hh_err⟩)

/-! ### Section 4.3: Affine Control System (Corollary 3) -/

/-- Canonical enumeration of the $m = d^2 + d + 1$ basis vector fields of $\mathcal{F}^*_1$
(`root.tex`, Eq. (18)). -/
noncomputable def finiteReluBasis (d : ℕ) (k : Fin (d * d + d + 1)) : Vec d → Vec d :=
  if hk1 : k.val < d * d then
    affineVecMap (Matrix.single ⟨k.val / d, Nat.div_lt_of_lt_mul hk1⟩
      ⟨k.val % d, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk1))⟩ 1) 0
  else if hk2 : k.val < d * d + d then
    affineVecMap 0 (EuclideanSpace.single ⟨k.val - d * d, by omega⟩ 1)
  else
    reluVec d

theorem isGloballyLipschitz_finiteReluBasis (d : ℕ) (k : Fin (d * d + d + 1)) :
    IsGloballyLipschitz (finiteReluBasis d k) := by
  dsimp only [finiteReluBasis]
  split_ifs
  · exact isGloballyLipschitz_affineVecMap _ _
  · exact isGloballyLipschitz_affineVecMap _ _
  · exact isGloballyLipschitz_reluVec d

/-- Piecewise-constant control $u : [0, \tau] \to \mathbb{R}^m$ for the affine control system
$\dot x(t) = \sum_{i=1}^m u_i(t) f_i(x)$ (`root.tex`, Eq. (18)). -/
structure PiecewiseConstControl (d m : ℕ) (τ : ℝ) where
  /-- Number of control subintervals ($q \ge 1$). -/
  numPieces : ℕ
  /-- Breakpoints $0 = s_0 \le s_1 \le \dots \le s_q = \tau$. -/
  bp : ℕ → ℝ
  /-- Constant control weights $u^{(r)} \in \mathbb{R}^m$ on subinterval $(s_r, s_{r+1})$. -/
  ctrl : ℕ → Fin m → ℝ
  /-- At least one subinterval is present. -/
  posPieces : 0 < numPieces
  /-- Initial breakpoint is $0$. -/
  bp_zero : bp 0 = 0
  /-- Terminal breakpoint is $\tau$. -/
  bp_last : bp numPieces = τ
  /-- Breakpoints are monotone nondecreasing. -/
  bp_mono : Monotone bp

/-- Associated `PiecewiseConstVectorField` for $\dot x(t) = \sum_{i=1}^m u_i(t) f_i(x)$. -/
noncomputable def PiecewiseConstControl.toVectorField {d m : ℕ} {τ : ℝ}
    (u : PiecewiseConstControl d m τ) (basis : Fin m → Vec d → Vec d) :
    PiecewiseConstVectorField d m τ where
  numPieces := u.numPieces
  bp := u.bp
  field i t x := (if h : ∃ r < u.numPieces, t ∈ Set.Icc (u.bp r) (u.bp (r + 1)) then
    u.ctrl (Classical.choose h) i else 0) • basis i x
  piece r i x := u.ctrl r i • basis i x
  posPieces := u.posPieces
  bp_zero := u.bp_zero
  bp_last := u.bp_last
  bp_mono := u.bp_mono
  eq_piece_on r hr t ht i := by
    have hex : ∃ r' < u.numPieces, t ∈ Set.Icc (u.bp r') (u.bp (r' + 1)) :=
      ⟨r, hr, Set.Ioo_subset_Icc_self ht⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hreq : Classical.choose hex = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : u.bp (Classical.choose hex + 1) ≤ u.bp r := u.bp_mono (Nat.succ_le_of_lt hlt)
        linarith [hspec.2.2, ht.1]
      · have hle : u.bp (r + 1) ≤ u.bp (Classical.choose hex) := u.bp_mono (Nat.succ_le_of_lt hgt)
        linarith [hspec.2.1, ht.2]
    rw [hreq]
  mem_pieces t ht i := by
    by_cases hex : ∃ r < u.numPieces, t ∈ Set.Icc (u.bp r) (u.bp (r + 1))
    · rw [dite_eq_left hex]
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
    · rw [dite_eq_right hex]
      exfalso
      apply hex
      have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ u.numPieces → u.bp 0 ≤ t → t ≤ u.bp k →
          ∃ r < k, t ∈ Set.Icc (u.bp r) (u.bp (r + 1)) := by
        intro k hk1
        induction k, hk1 using Nat.le_induction with
        | base =>
          intro _ h0 h1
          exact ⟨0, Nat.zero_lt_one, ⟨h0, h1⟩⟩
        | succ k hk1 ih =>
          intro hk h0 h1
          by_cases htk : t ≤ u.bp k
          · obtain ⟨r, hr, hmem⟩ := ih (Nat.le_of_succ_le hk) h0 htk
            exact ⟨r, Nat.lt_succ_of_lt hr, hmem⟩
          · push Not at htk
            exact ⟨k, Nat.lt_succ_self k, ⟨htk.le, h1⟩⟩
      have ht0 : u.bp 0 ≤ t := by have h := ht.1; rwa [← u.bp_zero] at h
      have htN : t ≤ u.bp u.numPieces := by have h := ht.2; rwa [← u.bp_last] at h
      exact hreach u.numPieces u.posPieces le_rfl ht0 htN

/-- Every linear combination of `finiteReluBasis d` is globally Lipschitz, so every
`PiecewiseConstControl` over `finiteReluBasis d` satisfies the piecewise Lipschitz condition. -/
theorem PiecewiseConstControl.isGloballyLipschitz_toVectorField_finiteReluBasis {d : ℕ} {τ : ℝ}
    (u : PiecewiseConstControl d (d * d + d + 1) τ) :
    ∀ r < (u.toVectorField (finiteReluBasis d)).numPieces,
      IsGloballyLipschitz (fun x ↦ ∑ i : Fin (d * d + d + 1),
        (u.toVectorField (finiteReluBasis d)).piece r i x) := by
  intro r _
  refine isGloballyLipschitz_sum_fin _ fun i ↦ ?_
  obtain ⟨Ki, hKi⟩ := isGloballyLipschitz_iff.mp (isGloballyLipschitz_finiteReluBasis d i)
  refine isGloballyLipschitz_iff.mpr
    ⟨‖u.ctrl r i‖₊ * Ki, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  dsimp only [PiecewiseConstControl.toVectorField]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm] using hKi.dist_le_mul x y) (norm_nonneg _)

private lemma exists_piecewiseConstControl_of_mem_signedFiniteRelu {d : ℕ} {h : Vec d → Vec d}
    (hh : h ∈ flowHypothesisSpace (signedFiniteReluFamily d)) :
    ∃ (τ : ℝ) (u : PiecewiseConstControl d (d * d + d + 1) τ),
      0 ≤ τ ∧
      ∀ (hLip : ∀ r < (u.toVectorField (finiteReluBasis d)).numPieces,
          IsGloballyLipschitz (fun x ↦ ∑ i : Fin (d * d + d + 1),
            (u.toVectorField (finiteReluBasis d)).piece r i x))
        (x : Vec d),
        (u.toVectorField (finiteReluBasis d)).exactSol hLip τ x = h x := by
  have hbasis_lip : ∀ (c : Fin (d * d + d + 1) → ℝ),
      IsGloballyLipschitz (fun x ↦ ∑ i : Fin (d * d + d + 1), c i • finiteReluBasis d i x) := by
    intro c
    refine isGloballyLipschitz_sum_fin _ fun i ↦ ?_
    obtain ⟨Ki, hKi⟩ := isGloballyLipschitz_iff.mp (isGloballyLipschitz_finiteReluBasis d i)
    refine isGloballyLipschitz_iff.mpr ⟨‖c i‖₊ * Ki, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hKi.dist_le_mul x y) (norm_nonneg _)
  have hgen : ∀ f ∈ signedFiniteReluFamily d,
      ∃ (idx : Fin (d * d + d + 1)) (sgn : ℝ), ∀ x, f x = sgn • finiteReluBasis d idx x := by
    rintro f ((⟨s, i, j, _, rfl⟩ | ⟨s, i, _, rfl⟩) | rfl)
    · let idx : Fin (d * d + d + 1) := ⟨i.val * d + j.val, by
        have hi : i.val + 1 ≤ d := i.isLt
        have hj : j.val < d := j.isLt
        nlinarith⟩
      refine ⟨idx, s, fun x ↦ ?_⟩
      have hk1 : idx.val < d * d := by
        have hi : i.val + 1 ≤ d := i.isLt
        have hj : j.val < d := j.isLt
        dsimp only [idx]; nlinarith
      have hdiv : idx.val / d = i.val := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt),
          Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : idx.val % d = j.val := by
        dsimp only [idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      ext r
      simp only [finiteReluBasis, dite_eq_left hk1, PiLp.smul_apply, smul_eq_mul,
        affineVecMap_apply, PiLp.zero_apply, add_zero, Matrix.single_apply]
      have hfin1 : (⟨idx.val / d, Nat.div_lt_of_lt_mul hk1⟩ : Fin d) = i := Fin.ext hdiv
      have hfin2 : (⟨idx.val % d, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk1))⟩ :
          Fin d) = j := Fin.ext hmod
      rw [hfin1, hfin2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> ring
    · let idx : Fin (d * d + d + 1) := ⟨d * d + i.val, by omega⟩
      refine ⟨idx, s, fun x ↦ ?_⟩
      have hk1 : ¬ idx.val < d * d := by dsimp only [idx]; omega
      have hk2 : idx.val < d * d + d := by dsimp only [idx]; omega
      have hsub : (⟨idx.val - d * d, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only [idx]; omega)
      ext r
      simp only [finiteReluBasis, dite_eq_right hk1, dite_eq_left hk2, hsub, PiLp.smul_apply,
        smul_eq_mul, affineVecMap_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_add, PiLp.single_apply]
      split_ifs <;> ring
    · refine ⟨⟨d * d + d, by omega⟩, 1, fun x ↦ ?_⟩
      simp [finiteReluBasis]
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id =>
    let u0 : PiecewiseConstControl d (d * d + d + 1) 0 :=
      { numPieces := 1
        bp := fun _ ↦ 0
        ctrl := fun _ _ ↦ 0
        posPieces := Nat.zero_lt_one
        bp_zero := rfl
        bp_last := rfl
        bp_mono := fun _ _ _ ↦ le_rfl }
    refine ⟨0, u0, le_rfl, fun hLip x ↦ ?_⟩
    rw [PiecewiseConstVectorField.exactSol_zero]
    rfl
  | @step f g hfF hfLip τ₁ hτ₁ hg ih =>
    obtain ⟨τ₂, u₂, hτ₂, hu₂⟩ := ih
    obtain ⟨idx, sgn, hf_eq⟩ := hgen f hfF
    let u : PiecewiseConstControl d (d * d + d + 1) (τ₂ + τ₁) :=
      { numPieces := u₂.numPieces + 1
        bp := fun k ↦ if k ≤ u₂.numPieces then u₂.bp k else τ₂ + τ₁
        ctrl := fun r i ↦ if r < u₂.numPieces then u₂.ctrl r i else if i = idx then sgn else 0
        posPieces := Nat.succ_pos _
        bp_zero := by simp [u₂.bp_zero]
        bp_last := by simp
        bp_mono := by
          intro a b hab
          by_cases ha : a ≤ u₂.numPieces
          · by_cases hb : b ≤ u₂.numPieces
            · simp only [ha, hb, ↓reduceIte]; exact u₂.bp_mono hab
            · simp only [ha, hb, ↓reduceIte]
              exact (u₂.bp_mono ha).trans ((le_of_eq u₂.bp_last).trans (le_add_of_nonneg_right hτ₁))
          · have hb : ¬ b ≤ u₂.numPieces := by omega
            simp only [ha, hb, ↓reduceIte]
            exact le_rfl }
    refine ⟨τ₂ + τ₁, u, add_nonneg hτ₂ hτ₁, fun hLip x ↦ ?_⟩
    let V := u.toVectorField (finiteReluBasis d)
    let V₂ := u₂.toVectorField (finiteReluBasis d)
    have hLip₂ : ∀ r < V₂.numPieces, IsGloballyLipschitz (fun y ↦ ∑ i, V₂.piece r i y) :=
      fun r _ ↦ hbasis_lip (u₂.ctrl r)
    have hstage_eq : ∀ k ≤ u₂.numPieces, ∀ t : ℝ,
        V.exactSolStage hLip k t x = V₂.exactSolStage hLip₂ k t x := by
      intro k
      induction k with
      | zero => intro _ _; rw [PiecewiseConstVectorField.exactSolStage_zero,
          PiecewiseConstVectorField.exactSolStage_zero]
      | succ k ihk =>
        intro hk t
        have hk_lt : k < u₂.numPieces := hk
        have hk_lt' : k < V.numPieces := Nat.lt_succ_of_lt hk_lt
        have hbp_k : V.bp k = V₂.bp k := ite_eq_left hk_lt.le
        have hbp_k1 : V.bp (k + 1) = V₂.bp (k + 1) := ite_eq_left hk
        rw [PiecewiseConstVectorField.exactSolStage_succ_of_lt V hLip hk_lt',
          PiecewiseConstVectorField.exactSolStage_succ_of_lt V₂ hLip₂ hk_lt, hbp_k, hbp_k1]
        split_ifs with ht_le
        · exact ihk hk_lt.le t
        · rw [ihk hk_lt.le (V₂.bp k)]
          have hpiece_eq : (fun y ↦ ∑ i : Fin (d * d + d + 1), V.piece k i y) =
              (fun y ↦ ∑ i : Fin (d * d + d + 1), V₂.piece k i y) := by
            funext y
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp [V, V₂, PiecewiseConstControl.toVectorField, u, hk_lt]
          have haux : ∀ (g₁ g₂ : Vec d → Vec d) (hg₁ : IsGloballyLipschitz g₁)
              (hg₂ : IsGloballyLipschitz g₂) (s : ℝ) (z : Vec d),
              g₁ = g₂ → flowMap g₁ hg₁ s z = flowMap g₂ hg₂ s z := by
            rintro g₁ g₂ hg₁ hg₂ s z rfl; exact flowMap_congr_proof hg₁ hg₂ s z
          exact haux _ _ _ _ _ _ hpiece_eq
    have hlast_piece : (fun y ↦ ∑ i : Fin (d * d + d + 1), V.piece u₂.numPieces i y) = f := by
      ext y
      have hsum_single :
          (∑ i : Fin (d * d + d + 1), V.piece u₂.numPieces i y) =
            sgn • finiteReluBasis d idx y := by
        rw [Finset.sum_eq_single idx
          (fun i _ hne ↦ by simp [V, PiecewiseConstControl.toVectorField, u, hne])
          (fun h ↦ (h (Finset.mem_univ idx)).elim)]
        simp [V, PiecewiseConstControl.toVectorField, u]
      rw [hsum_single, hf_eq]
    rw [PiecewiseConstVectorField.exactSol_def]
    have hnum_eq : V.numPieces = u₂.numPieces + 1 := rfl
    have hlt_last : u₂.numPieces < V.numPieces := Nat.lt_succ_self u₂.numPieces
    rw [hnum_eq, PiecewiseConstVectorField.exactSolStage_succ_of_lt V hLip hlt_last]
    have hbp_last : V.bp u₂.numPieces = τ₂ := by
      dsimp only [V, PiecewiseConstControl.toVectorField, u]
      simp [u₂.bp_last]
    have hbp_succ : V.bp (u₂.numPieces + 1) = τ₂ + τ₁ := by
      dsimp only [V, PiecewiseConstControl.toVectorField, u]
      simp
    rw [hbp_last, hbp_succ]
    have hprev : V.exactSolStage hLip u₂.numPieces τ₂ x = g x := by
      rw [hstage_eq u₂.numPieces le_rfl τ₂,
        show u₂.numPieces = V₂.numPieces from rfl,
        ← PiecewiseConstVectorField.exactSol_def]
      exact hu₂ hLip₂ x
    rcases eq_or_lt_of_le hτ₁ with rfl | hτ₁_pos
    · simp [hprev, flowMap_zero]
    · rw [ite_eq_right (not_le.mpr (by linarith : τ₂ < τ₂ + τ₁)), min_eq_left le_rfl,
        add_sub_cancel_left]
      have haux : ∀ (g₁ g₂ : Vec d → Vec d) (hg₁ : IsGloballyLipschitz g₁)
          (hg₂ : IsGloballyLipschitz g₂) (s : ℝ) (z : Vec d),
          g₁ = g₂ → flowMap g₁ hg₁ s z = flowMap g₂ hg₂ s z := by
        rintro g₁ g₂ hg₁ hg₂ s z rfl; exact flowMap_congr_proof hg₁ hg₂ s z
      rw [hprev]
      exact haux _ _ _ hfLip τ₁ (g x) hlast_piece

/-- **Corollary 3** (`root.tex:926-930`):
for any orientation-preserving diffeomorphism $\Phi \in \mathrm{Diff}_0(\mathbb{R}^d)$ with
$d \ge 2$, any compact domain $\Omega \subset \mathbb{R}^d$, and any $\varepsilon > 0$, there exists
a piecewise-constant control $u : [0, \tau] \to \mathbb{R}^{d^2 + d + 1}$ ($\tau \ge 0$) for the
affine control system $\dot x(t) = \sum_{i=1}^m u_i(t) f_i(x)$ (`root.tex`, Eq. (18)) whose flow
map uniformly approximates $\Phi$ on $\Omega$ within $\varepsilon$. -/
theorem exists_piecewiseConstControl_approx_diffZero {d : ℕ} (hd : 2 ≤ d) {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω)
    {Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d} (hΦ : Φ ∈ DiffZero d n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℝ) (u : PiecewiseConstControl d (d * d + d + 1) τ),
      0 ≤ τ ∧
      ∀ x ∈ Ω,
        supVecNorm (Φ x - (u.toVectorField (finiteReluBasis d)).exactSol
          u.isGloballyLipschitz_toVectorField_finiteReluBasis τ x) ≤ ε ∧
        ‖Φ x - (u.toVectorField (finiteReluBasis d)).exactSol
          u.isGloballyLipschitz_toVectorField_finiteReluBasis τ x‖ ≤ ε := by
  have hUAP := hasCUAP_iff_euclid.mp
    (hasCUAP_flowHypothesisSpace_signedFiniteReluFamily hd hn hΩ)
  obtain ⟨h, hh_mem, hh_err⟩ :=
    hUAP (Φ : Vec d → Vec d) (mem_diffZeroFunSet_iff.mpr ⟨Φ, hΦ, rfl⟩) ε hε
  obtain ⟨τ, u, hτ, hu⟩ := exists_piecewiseConstControl_of_mem_signedFiniteRelu hh_mem
  refine ⟨τ, u, hτ, fun x hx ↦ ?_⟩
  rw [hu u.isGloballyLipschitz_toVectorField_finiteReluBasis x]
  exact ⟨(supVecNorm_le_norm _).trans (hh_err x hx), hh_err x hx⟩

/-! ### Section 4.4: $L^p$-UAP for Continuous Functions (Corollary 4) -/

/-- Well-function nonlinearity remark (`root.tex:941`, comparing with Li et al. 2022):
if $d \ge 2$ and $f : \mathbb{R}^d \to \mathbb{R}^d$ is continuous with a nonempty, bounded zero
set $\{x \in \mathbb{R}^d \mid f_i(x) = 0\}$ for each coordinate $i$, then for every coordinate $i$
and any point $b \in \{x \mid f_i(x) = 0\}$, the slice $t \mapsto f_i(b + t e_i)$ is not affine on
$\mathbb{R}$ (in particular, every component $f_i$ is coordinate nonlinear). -/
theorem isCoordNonlinear_of_nonempty_bounded_zeroSet {d : ℕ} (hd : 2 ≤ d)
    {f : Vec d → Vec d} (hf : Continuous f)
    (hzero : ∀ i : Fin d,
      ({x : Vec d | f x i = 0}).Nonempty ∧ Bornology.IsBounded {x : Vec d | f x i = 0}) :
    ∀ i : Fin d, IsCoordNonlinear (fun x ↦ f x i) := by
  intro i
  rw [isCoordNonlinear_iff]
  intro j
  obtain ⟨⟨b, hb0⟩, hbnd⟩ := hzero i
  refine ⟨b, ?_⟩
  rw [isAffine1D_iff]
  rintro ⟨a, c, haff⟩
  have hc0 : c = 0 := by
    have h0 := haff 0
    simp only [zero_smul, zero_add] at h0
    linarith [show f b i = 0 from hb0]
  obtain ⟨R₀, hR₀⟩ := hbnd.subset_closedBall (0 : Vec d)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hnonzero_out : ∀ x : Vec d, R < ‖x‖ → f x i ≠ 0 := by
    intro x hx hfx0
    have hxB : x ∈ Metric.closedBall (0 : Vec d) R :=
      Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hfx0)
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    linarith
  rcases eq_or_ne a 0 with rfl | ha_ne
  · let t₁ : ℝ := ‖b‖ + R + 1
    have ht₁_norm : R < ‖t₁ • EuclideanSpace.single j 1 + b‖ := by
      have hrev : ‖t₁ • (EuclideanSpace.single j 1 : Vec d)‖ - ‖b‖ ≤
          ‖t₁ • EuclideanSpace.single j 1 + b‖ := by
        have htri := norm_add_le (t₁ • EuclideanSpace.single j 1 + b) (-b)
        simp only [add_neg_cancel_right, norm_neg] at htri
        linarith
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        at hrev
      dsimp only [t₁] at hrev; linarith
    have hfz := haff t₁
    rw [zero_mul, hc0, add_zero] at hfz
    exact hnonzero_out _ ht₁_norm hfz
  · have hfi_cont : Continuous (fun x : Vec d ↦ f x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hf
    let k : Fin d := ⟨1 - j.val, by omega⟩
    have hkj : k ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [k] at hval; omega
    let T : ℝ := ‖b‖ + R + 1
    have hT_pos : 0 < T := by positivity
    let xPos : Vec d := T • EuclideanSpace.single j 1 + b
    let xNeg : Vec d := (-T) • EuclideanSpace.single j 1 + b
    let eK : Vec d := EuclideanSpace.single k 1
    let yPos : Vec d := xPos + T • eK
    let yNeg : Vec d := xNeg + T • eK
    have hseg_nonzero : ∀ (p q : Vec d),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, R < ‖(1 - s) • p + s • q‖) →
        ¬ (f p i < 0 ∧ 0 < f q i) ∧ ¬ (0 < f p i ∧ f q i < 0) := by
      intro p q hnorm
      have hcont_seg : ContinuousOn (fun s : ℝ ↦ f ((1 - s) • p + s • q) i) (Set.Icc 0 1) :=
        (hfi_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
      constructor
      · rintro ⟨hp_neg, hq_pos⟩
        have h0p : f ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) i = f p i := by simp
        have h1p : f ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) i = f q i := by simp
        have hmem0 : (0 : ℝ) ∈ Set.Icc (f ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) i)
            (f ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) i) := by
          rw [h0p, h1p]; exact ⟨hp_neg.le, hq_pos.le⟩
        obtain ⟨s₀, hs₀, hzero_s⟩ :=
          intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont_seg hmem0
        exact hnonzero_out _ (hnorm s₀ hs₀) hzero_s
      · rintro ⟨hp_pos, hq_neg⟩
        have h0p : f ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) i = f p i := by simp
        have h1p : f ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) i = f q i := by simp
        have hmem0 : (0 : ℝ) ∈ Set.Icc (f ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) i)
            (f ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) i) := by
          rw [h0p, h1p]; exact ⟨hq_neg.le, hp_pos.le⟩
        obtain ⟨s₀, hs₀, hzero_s⟩ :=
          intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont_seg hmem0
        exact hnonzero_out _ (hnorm s₀ hs₀) hzero_s
    have hnorm1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, R < ‖(1 - s) • xPos + s • yPos‖ := by
      intro s hs
      have heq : (1 - s) • xPos + s • yPos =
          b + (T • EuclideanSpace.single j 1 + (s * T) • eK) := by
        dsimp only [yPos, xPos]; module
      have hcoord_j : |((1 - s) • xPos + s • yPos) j| ≤ ‖(1 - s) • xPos + s • yPos‖ :=
        (abs_apply_le_supVecNorm _ j).trans (supVecNorm_le_norm _)
      have hval_j : ((1 - s) • xPos + s • yPos) j = b j + T := by
        rw [heq]; simp [eK, hkj]
      rw [hval_j] at hcoord_j
      have habs := abs_le.mp hcoord_j
      have hbj : -‖b‖ ≤ b j :=
        (neg_le_neg ((abs_apply_le_supVecNorm b j).trans (supVecNorm_le_norm b))).trans
          (neg_abs_le (b j))
      dsimp only [T] at habs; linarith
    have hnorm2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, R < ‖(1 - s) • yPos + s • yNeg‖ := by
      intro s hs
      have heq : (1 - s) • yPos + s • yNeg =
          b + (((1 - 2 * s) * T) • EuclideanSpace.single j 1 + T • eK) := by
        dsimp only [yPos, yNeg, xPos, xNeg]; module
      have hcoord_k : |((1 - s) • yPos + s • yNeg) k| ≤ ‖(1 - s) • yPos + s • yNeg‖ :=
        (abs_apply_le_supVecNorm _ k).trans (supVecNorm_le_norm _)
      have hval_k : ((1 - s) • yPos + s • yNeg) k = b k + T := by
        rw [heq]; simp [eK, hkj.symm]
      rw [hval_k] at hcoord_k
      have habs := abs_le.mp hcoord_k
      have hbk : -‖b‖ ≤ b k :=
        (neg_le_neg ((abs_apply_le_supVecNorm b k).trans (supVecNorm_le_norm b))).trans
          (neg_abs_le (b k))
      dsimp only [T] at habs; linarith
    have hnorm3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, R < ‖(1 - s) • yNeg + s • xNeg‖ := by
      intro s hs
      have heq : (1 - s) • yNeg + s • xNeg =
          b + ((-T) • EuclideanSpace.single j 1 + ((1 - s) * T) • eK) := by
        dsimp only [yNeg, xNeg]; module
      have hcoord_j : |((1 - s) • yNeg + s • xNeg) j| ≤ ‖(1 - s) • yNeg + s • xNeg‖ :=
        (abs_apply_le_supVecNorm _ j).trans (supVecNorm_le_norm _)
      have hval_j : ((1 - s) • yNeg + s • xNeg) j = b j - T := by
        rw [heq]; simp [eK, hkj]; ring
      rw [hval_j] at hcoord_j
      have habs := abs_le.mp hcoord_j
      have hbj : b j ≤ ‖b‖ := (le_abs_self (b j)).trans
        ((abs_apply_le_supVecNorm b j).trans (supVecNorm_le_norm b))
      dsimp only [T] at habs; linarith
    have hfxPos : f xPos i = a * T := by have h1 := haff T; rw [hc0, add_zero] at h1; exact h1
    have hfxNeg : f xNeg i = -(a * T) := by
      have h1 := haff (-T); rw [hc0, add_zero] at h1; linarith
    have h12 := hseg_nonzero xPos yPos hnorm1
    have h23 := hseg_nonzero yPos yNeg hnorm2
    have h34 := hseg_nonzero yNeg xNeg hnorm3
    have hfyPos_ne : f yPos i ≠ 0 :=
      hnonzero_out yPos (by simpa using hnorm1 1 ⟨zero_le_one, le_rfl⟩)
    have hfyNeg_ne : f yNeg i ≠ 0 :=
      hnonzero_out yNeg (by simpa using hnorm2 1 ⟨zero_le_one, le_rfl⟩)
    rcases lt_or_gt_of_ne (mul_ne_zero ha_ne hT_pos.ne') with hneg_aT | hpos_aT
    · have hxPos_neg : f xPos i < 0 := by linarith
      have hxNeg_pos : 0 < f xNeg i := by linarith
      have hyPos_neg : f yPos i < 0 :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ h12.1 ⟨hxPos_neg, h⟩) hfyPos_ne
      have hyNeg_neg : f yNeg i < 0 :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ h23.1 ⟨hyPos_neg, h⟩) hfyNeg_ne
      exact h34.1 ⟨hyNeg_neg, hxNeg_pos⟩
    · have hxPos_pos : 0 < f xPos i := by linarith
      have hxNeg_neg : f xNeg i < 0 := by linarith
      have hyPos_pos : 0 < f yPos i :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ h12.2 ⟨hxPos_pos, h⟩) hfyPos_ne.symm
      have hyNeg_pos : 0 < f yNeg i :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ h23.2 ⟨hyPos_pos, h⟩) hfyNeg_ne.symm
      exact h34.2 ⟨hyNeg_pos, hxNeg_neg⟩

private lemma span_isRestrictedAffineInvariant {d : ℕ} {F : ControlFamily d}
    (hFRest : F.IsRestrictedAffineInvariant) {g : Vec d → Vec d}
    (hg : g ∈ Submodule.span ℝ F) (u v : Fin d → ℝ)
    (hu : ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) (hv : ∀ i, |v i| ≤ 1) (b : Vec d) :
    affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g ∈ Submodule.span ℝ F := by
  induction hg using Submodule.span_induction with
  | mem h hh =>
    exact Submodule.subset_span
      (ControlFamily.isRestrictedAffineInvariant_iff.mp hFRest h hh u v b hu hv)
  | zero =>
    have hz : affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b (0 : Vec d → Vec d) = 0 :=
      by ext x i; simp [affineTransform_apply]
    rw [hz]; exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b (g₁ + g₂) =
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₁ +
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₂ := by
      ext x i; simp [affineTransform_apply, Matrix.diagonal_apply]; ring
    rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih =>
    have hsmul : affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b (c • g₁) =
        c • affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₁ := by
      ext x i; simp [affineTransform_apply, Matrix.diagonal_apply]; ring
    rw [hsmul]; exact Submodule.smul_mem _ c ih

private lemma restAffineControlFamily_subset_closure_span {d : ℕ} {F : ControlFamily d}
    (hFRest : F.IsRestrictedAffineInvariant) {f : Vec d → Vec d}
    (hf_cl : ∀ (K : Set (Vec d)), IsCompact K → ∀ δ > 0,
      ∃ g ∈ Submodule.span ℝ F, ∀ x ∈ K, ‖f x - g x‖ ≤ δ)
    {w : Vec d → Vec d} (hw : w ∈ restAffineControlFamily f)
    {K : Set (Vec d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ Submodule.span ℝ F, ∀ x ∈ K, ‖w x - g x‖ ≤ δ := by
  obtain ⟨u, v, b, hu, hv, rfl⟩ := mem_restAffineControlFamily_iff.mp hw
  let T : Vec d → Vec d := fun x ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm ((Matrix.diagonal v).mulVec x.ofLp) + b
  have hT_cont : Continuous T := by
    have hlin : Continuous (fun x : Vec d ↦ (Matrix.diagonal v).mulVec x.ofLp) :=
      (Matrix.mulVecLin (Matrix.diagonal v)).continuous_of_finiteDimensional.comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hlin).add continuous_const
  obtain ⟨g₀, hg₀_mem, hg₀_close⟩ := hf_cl (T '' K) (hK.image hT_cont) δ hδ
  refine ⟨affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₀,
    span_isRestrictedAffineInvariant hFRest hg₀_mem u v hu hv b, fun x hx ↦ ?_⟩
  have hdiff : ‖affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f x -
      affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₀ x‖ ≤
      ‖f (T x) - g₀ (T x)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcoord : (affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f x -
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₀ x) i =
        u i * (f (T x) i - g₀ (T x) i) := by
      simp only [PiLp.sub_apply, affineTransform_apply, T, Matrix.diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [Real.norm_eq_abs, sq_abs]
    change ((affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f x -
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b g₀ x) i) ^ 2 ≤
      (f (T x) i - g₀ (T x) i) ^ 2
    rw [hcoord, mul_pow]
    have hui_sq : u i ^ 2 ≤ 1 := by
      rcases hu i with h | h | h <;> simp [h]
    exact mul_le_of_le_one_left (sq_nonneg _) hui_sq
  exact hdiff.trans (hg₀_close (T x) (Set.mem_image_of_mem T hx))

private lemma continuous_of_mem_flowHypothesisSpace' {d : ℕ} {F : ControlFamily d}
    {h : Vec d → Vec d} (hh : h ∈ flowHypothesisSpace F) :
    Continuous h := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id => exact continuous_id
  | @step f g _ hfLip τ _ _ ih =>
    obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp hfLip
    exact (lipschitzWith_flowMap hfLip hK τ).continuous.comp ih

private lemma hasCUAP_of_restAffineControlFamily_subset_closure_span {d : ℕ}
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F : ControlFamily d}
    (hFLip : F.IsLipschitz) (hFRest : F.IsRestrictedAffineInvariant)
    {f : Vec d → Vec d} (hfLip : IsGloballyLipschitz f) (hfFull : IsFullyCoordNonlinear f)
    (hf_cl : ∀ (K : Set (Vec d)), IsCompact K → ∀ δ > 0,
      ∃ g ∈ Submodule.span ℝ F, ∀ x ∈ K, ‖f x - g x‖ ≤ δ) :
    HasCUAP Ω (diffZeroFunSet d ∞) (flowHypothesisSpace F) := by
  have hFSymm : F.IsSymmetric := by
    rw [ControlFamily.isSymmetric_iff]
    intro g hg
    have hinv := ControlFamily.isRestrictedAffineInvariant_iff.mp hFRest g hg
      (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ Or.inl rfl) (fun _ ↦ by norm_num)
    have heq : affineTransform (Matrix.diagonal (fun _ : Fin d ↦ (-1 : ℝ)))
        (Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ))) 0 g = -g := by
      ext x i
      simp [affineTransform_apply, Matrix.diagonal_apply]
    rwa [← heq]
  have hUAP_rest := hasCUAP_iff_euclid.mp
    (hasCUAP_flowHypothesisSpace_restAffineControlFamily (n := ∞) (by simp) hΩ hfLip hfFull)
  rw [hasCUAP_iff_euclid]
  intro Φ hΦ ε hε
  obtain ⟨h_rest, hh_rest_mem, hh_rest_err⟩ := hUAP_rest Φ hΦ (ε / 2) (half_pos hε)
  obtain ⟨steps, hsteps_mem, rfl⟩ :=
    mem_flowHypothesisSpace_iff_exists_composeList.mp hh_rest_mem
  have happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ := by
    intro φ hφ
    obtain ⟨w, hw_rest, hwLip, τ, hτ, rfl⟩ := hsteps_mem φ hφ
    obtain ⟨Lw_nn, hLw_nn⟩ := isGloballyLipschitz_iff.mp hwLip
    refine ⟨(lipschitzWith_flowMap hwLip hLw_nn τ).continuous, fun K' hK' δ hδ ↦ ?_⟩
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ by simp [flowMap_zero, hδ.le]⟩
    have hLw_coe : (Lw_nn : ℝ).toNNReal = Lw_nn := Real.toNNReal_coe
    have hLw_nn' : LipschitzWith (Lw_nn : ℝ).toNNReal w := by rwa [hLw_coe]
    obtain ⟨δ_ode, hδ_ode_mem, hode_est⟩ :=
      ode_error_estimation (NNReal.coe_nonneg Lw_nn) hLw_nn' hK' hτ_pos (half_pos hδ)
    obtain ⟨g, hg_span, hg_close⟩ :=
      restAffineControlFamily_subset_closure_span hFRest hf_cl hw_rest
        (isCompact_domainEnlargement hK' w (Lw_nn : ℝ) τ) (half_pos hδ_ode_mem.1)
    obtain ⟨m, f_i, a_i, hf_mem, ha_nn, hg_eq⟩ :=
      exists_nonneg_linComb_of_mem_span hFSymm hg_span
    obtain ⟨ψ, hψ_mem, hψ_err⟩ :=
      flow_sum_approx hFLip m f_i hf_mem a_i ha_nn hτ hK' (half_pos hδ)
    have hgLip : IsGloballyLipschitz g := by
      have h1 := isGloballyLipschitz_sum_smul hFLip hf_mem a_i
      have hfun : (fun x ↦ ∑ i : Fin m, a_i i • f_i i x) = g := hg_eq.symm
      rwa [← hfun]
    refine ⟨ψ, hψ_mem, fun x hx ↦ ?_⟩
    have h1 : ‖flowMap w hwLip τ x - flowMap g hgLip τ x‖ ≤ δ / 2 := by
      have hcongr : flowMap w (isGloballyLipschitz_iff.mpr ⟨_, hLw_nn'⟩) τ x =
          flowMap w hwLip τ x := flowMap_congr_proof _ _ τ x
      rw [← hcongr]
      exact hode_est g hgLip
        (fun y hy ↦ (hg_close y hy).trans_lt (half_lt_self hδ_ode_mem.1))
        x hx τ ⟨hτ_pos.le, le_rfl⟩
    have h2 : ‖flowMap g hgLip τ x - ψ x‖ ≤ δ / 2 := by
      have hcongr : flowMap g hgLip τ x =
          flowMap (fun y ↦ ∑ i : Fin m, a_i i • f_i i y)
            (isGloballyLipschitz_sum_smul hFLip hf_mem a_i) τ x := by
        have haux : ∀ (g₁ g₂ : Vec d → Vec d) (hg₁ : IsGloballyLipschitz g₁)
            (hg₂ : IsGloballyLipschitz g₂), g₁ = g₂ → flowMap g₁ hg₁ τ x = flowMap g₂ hg₂ τ x := by
          rintro g₁ g₂ hg₁ hg₂ rfl; exact flowMap_congr_proof hg₁ hg₂ τ x
        exact haux _ _ hgLip _ hg_eq
      rw [hcongr]; exact hψ_err x hx
    rw [← sub_add_sub_cancel (flowMap w hwLip τ x) (flowMap g hgLip τ x) (ψ x)]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves δ))
  obtain ⟨h, hh_mem, hh_err⟩ :=
    approx_composeList_in_flowHypothesisSpace steps happrox hΩ (half_pos hε)
  refine ⟨h, hh_mem, fun x hx ↦ ?_⟩
  rw [← sub_add_sub_cancel (Φ x) (composeList steps x) (h x)]
  exact (norm_add_le _ _).trans
    ((add_le_add (hh_rest_err x hx) (hh_err x hx)).trans_eq (add_halves ε))

/-- **Corollary 4** (`root.tex:936-939`):
for $d \ge 2$, $1 \le p < \infty$, any continuous map $F : \mathbb{R}^d \to \mathbb{R}^d$, any
compact domain $\Omega \subset \mathbb{R}^d$, and any Lipschitz restricted affine-invariant control
family $\mathcal{F}$ whose span closure contains a fully coordinate nonlinear Lipschitz map
$f : \mathbb{R}^d \to \mathbb{R}^d$, $\mathcal{H}(\mathcal{F})$ approximates $F$ in
$L^p(\Omega)$ to arbitrary accuracy $\varepsilon > 0$ (`HasLpUAP`). -/
theorem hasLpUAP_flowHypothesisSpace_of_restrictedAffine_span {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (Vec d)} (hΩ : IsCompact Ω)
    {F_ctrl : ControlFamily d} (hFLip : F_ctrl.IsLipschitz)
    (hFRest : F_ctrl.IsRestrictedAffineInvariant)
    {f : Vec d → Vec d} (hfLip : IsGloballyLipschitz f) (hfFull : IsFullyCoordNonlinear f)
    (hf_cl : ∀ (K : Set (Vec d)), IsCompact K → ∀ δ > 0,
      ∃ g ∈ Submodule.span ℝ F_ctrl, ∀ x ∈ K, ‖f x - g x‖ ≤ δ) :
    HasLpUAP Ω p {F : Vec d → Vec d | ContinuousOn F Ω} (flowHypothesisSpace F_ctrl) := by
  rw [hasLpUAP_iff]
  intro F hF ε hε
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinvp_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  obtain ⟨Φ, hΦ_mem, hΦ_lp⟩ :=
    exists_diffZero_lp_approx_of_continuousOn hd hp hΩ hF (half_pos hε)
  have hvol_lt_top : volume Ω < ⊤ := hΩ.measure_lt_top
  let V_Ω : ℝ := (volume Ω).toReal
  have hV_nn : 0 ≤ V_Ω := ENNReal.toReal_nonneg
  let η : ℝ := (ε / 2) / (V_Ω ^ (1 / p) + 1)
  have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨F_hat, hFhat_mem, hFhat_unif⟩ :=
    hasCUAP_iff.mp (hasCUAP_of_restAffineControlFamily_subset_closure_span hΩ hFLip
      hFRest hfLip hfFull hf_cl) (Φ : Vec d → Vec d)
      (mem_diffZeroFunSet_iff.mpr ⟨Φ, hΦ_mem, rfl⟩) η hη_pos
  refine ⟨F_hat, hFhat_mem, ?_⟩
  let μ : Measure (Vec d) := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol_lt_top⟩
  let p_enn : ℝ≥0∞ := ENNReal.ofReal p
  have hp_enn : 1 ≤ p_enn := ENNReal.one_le_ofReal.mpr hp
  have hp_enn_ne0 : p_enn ≠ 0 := by positivity
  let u₁ : Vec d → ℝ := fun x ↦ supVecNorm (F x - Φ x)
  let u₂ : Vec d → ℝ := fun x ↦ supVecNorm (Φ x - F_hat x)
  have hu₁_cont : ContinuousOn u₁ Ω := by
    have hcongr : ContinuousOn u₁ Ω ↔ ContinuousOn (fun x ↦ ‖WithLp.ofLp (F x - Φ x)‖) Ω :=
      continuousOn_congr fun x _ ↦ by dsimp only [u₁]; rw [supVecNorm_def]
    exact hcongr.mpr ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn
      (hF.sub Φ.continuous.continuousOn)).norm
  have hu₂_cont : Continuous u₂ := by
    have hcongr : u₂ = fun x ↦ ‖WithLp.ofLp (Φ x - F_hat x)‖ :=
      funext fun x ↦ supVecNorm_def _
    rw [hcongr]
    exact ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (Φ.continuous.sub (continuous_of_mem_flowHypothesisSpace' hFhat_mem))).norm
  have helP_val : ∀ {w : Vec d → ℝ}, (∀ x, 0 ≤ w x) → ContinuousOn w Ω →
      MeasureTheory.eLpNorm w p_enn μ =
        (ENNReal.ofReal (∫ x in Ω, (w x) ^ p)) ^ (1 / p) := by
    intro w hw_nn hw_cont
    have hw_meas : AEStronglyMeasurable w μ := hw_cont.aestronglyMeasurable hΩ.measurableSet
    rw [MeasureTheory.eLpNorm_eq_eLpNorm' hp_enn_ne0 ENNReal.ofReal_ne_top hw_meas,
      ENNReal.toReal_ofReal hp_pos.le, MeasureTheory.eLpNorm'_eq_lintegral_eNorm]
    congr 1
    have hw_int : IntegrableOn (fun x ↦ (w x) ^ p) Ω volume :=
      (hw_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le).integrableOn_compact hΩ
    have h_eq_ae : (fun x ↦ (‖w x‖ₑ) ^ p) =ᵐ[μ] fun x ↦ ENNReal.ofReal ((w x) ^ p) := by
      filter_upwards with x
      rw [Real.eNorm_eq_ofReal (hw_nn x), ENNReal.ofReal_rpow_of_nonneg (hw_nn x) hp_pos.le]
    rw [MeasureTheory.lintegral_congr_ae h_eq_ae,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_int.integrable
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hw_nn x) _)]
  have helP_eq : ∀ {w : Vec d → ℝ}, (∀ x, 0 ≤ w x) → ContinuousOn w Ω →
      (MeasureTheory.eLpNorm w p_enn μ).toReal = (∫ x in Ω, (w x) ^ p) ^ (1 / p) := by
    intro w hw_nn hw_cont
    rw [helP_val hw_nn hw_cont, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun x ↦ Real.rpow_nonneg (hw_nn x) _)]
  have helP_ne_top : ∀ {w : Vec d → ℝ}, (∀ x, 0 ≤ w x) → ContinuousOn w Ω →
      MeasureTheory.eLpNorm w p_enn μ ≠ ⊤ := by
    intro w hw_nn hw_cont
    rw [helP_val hw_nn hw_cont]
    exact ENNReal.rpow_ne_top_of_nonneg hinvp_pos.le ENNReal.ofReal_ne_top
  have htri_pt : ∀ x, supVecNorm (F x - F_hat x) ≤ u₁ x + u₂ x := fun x ↦ by
    have h1 : F x - F_hat x = (F x - Φ x) + (Φ x - F_hat x) := by abel
    dsimp only [u₁, u₂]
    rw [h1, supVecNorm_def, supVecNorm_def, supVecNorm_def]
    simp only [WithLp.ofLp_add]
    exact norm_add_le _ _
  have helP_lhs : (∫ x in Ω, (supVecNorm (F x - F_hat x)) ^ p) ^ (1 / p) ≤
      (MeasureTheory.eLpNorm (u₁ + u₂) p_enn μ).toReal := by
    have hlhs_cont : ContinuousOn (fun x ↦ supVecNorm (F x - F_hat x)) Ω := by
      have hcongr : ContinuousOn (fun x ↦ supVecNorm (F x - F_hat x)) Ω ↔
          ContinuousOn (fun x ↦ ‖WithLp.ofLp (F x - F_hat x)‖) Ω :=
        continuousOn_congr fun x _ ↦ by rw [supVecNorm_def]
      exact hcongr.mpr ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn
        (hF.sub (continuous_of_mem_flowHypothesisSpace' hFhat_mem).continuousOn)).norm
    have hrhs_eq := helP_eq (fun x ↦ add_nonneg (supVecNorm_nonneg _) (supVecNorm_nonneg _))
      (hu₁_cont.add hu₂_cont.continuousOn)
    have heq_sum : (u₁ + u₂) = fun x ↦ u₁ x + u₂ x := rfl
    have hint1 : IntegrableOn (fun x ↦ (supVecNorm (F x - F_hat x)) ^ p) Ω volume :=
      (hlhs_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le).integrableOn_compact hΩ
    have hint2 : IntegrableOn (fun x ↦ (u₁ x + u₂ x) ^ p) Ω volume :=
      ((hu₁_cont.add hu₂_cont.continuousOn).rpow_const fun _ _ ↦
        Or.inr hp_pos.le).integrableOn_compact hΩ
    have hint_le : ∫ x in Ω, (supVecNorm (F x - F_hat x)) ^ p ≤ ∫ x in Ω, (u₁ x + u₂ x) ^ p := by
      refine MeasureTheory.integral_mono_ae hint1.integrable hint2.integrable ?_
      filter_upwards with x
      exact Real.rpow_le_rpow (supVecNorm_nonneg _) (htri_pt x) hp_pos.le
    calc (∫ x in Ω, (supVecNorm (F x - F_hat x)) ^ p) ^ (1 / p)
        ≤ (∫ x in Ω, (u₁ x + u₂ x) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (supVecNorm_nonneg _) _)
            hint_le hinvp_pos.le
      _ = (MeasureTheory.eLpNorm (u₁ + u₂) p_enn μ).toReal := by
          rw [heq_sum]; exact hrhs_eq.symm
  have hu₂_lp : (MeasureTheory.eLpNorm u₂ p_enn μ).toReal ≤ ε / 2 := by
    rw [helP_eq (fun _ ↦ supVecNorm_nonneg _) hu₂_cont.continuousOn]
    have hint_le : ∫ x in Ω, (u₂ x) ^ p ≤ V_Ω * η ^ p := by
      have hu₂_int : IntegrableOn (fun x ↦ (u₂ x) ^ p) Ω volume :=
        (hu₂_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr hp_pos.le).integrableOn_compact hΩ
      have hae : ∀ᵐ x ∂μ, (u₂ x) ^ p ≤ η ^ p := by
        rw [ae_restrict_iff' hΩ.measurableSet]
        exact Filter.Eventually.of_forall fun x hx ↦
          Real.rpow_le_rpow (supVecNorm_nonneg _) (hFhat_unif x hx) hp_pos.le
      calc ∫ x in Ω, (u₂ x) ^ p ≤ ∫ _ in Ω, η ^ p :=
            MeasureTheory.integral_mono_ae hu₂_int.integrable (integrable_const _) hae
        _ = V_Ω * η ^ p := by simp [Measure.real, V_Ω]
    calc (∫ x in Ω, (u₂ x) ^ p) ^ (1 / p)
        ≤ (V_Ω * η ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun _ ↦
            Real.rpow_nonneg (supVecNorm_nonneg _) _) hint_le hinvp_pos.le
      _ = V_Ω ^ (1 / p) * η := by
          rw [Real.mul_rpow hV_nn (Real.rpow_nonneg hη_pos.le _),
            ← Real.rpow_mul hη_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (V_Ω ^ (1 / p) + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = ε / 2 := by dsimp only [η]; field_simp
  have hu₁_ne := helP_ne_top (fun _ ↦ supVecNorm_nonneg _) hu₁_cont
  have hu₂_ne := helP_ne_top (fun _ ↦ supVecNorm_nonneg _) hu₂_cont.continuousOn
  have hmink : (MeasureTheory.eLpNorm (u₁ + u₂) p_enn μ).toReal ≤
      (MeasureTheory.eLpNorm u₁ p_enn μ).toReal + (MeasureTheory.eLpNorm u₂ p_enn μ).toReal := by
    rw [← ENNReal.toReal_add hu₁_ne hu₂_ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu₁_ne, hu₂_ne⟩)
      (MeasureTheory.eLpNorm_add_le hp_enn)
  rw [helP_eq (fun _ ↦ supVecNorm_nonneg _) hu₁_cont] at hmink
  linarith

/-! ### Section 4.5: $C$-UAP for Continuous Functions with Extra Dimensions (Corollary 5) -/

/-- Fixed-projection flow-map hypothesis space
$\mathcal{H}_{\alpha, \beta}(\mathcal{F}) =
\{\beta \circ \Phi \circ \alpha \mid \Phi \in \mathcal{H}(\mathcal{F})\}$
for fixed linear input lifting $\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$ and linear readout
$\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$ (`root.tex`, line 956). -/
def fixedProjectedFlowHypothesisSpace {n_x n_y d : ℕ}
    (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y) (F : ControlFamily d) :
    Set (Vec n_x → Vec n_y) :=
  { h | ∃ Φ ∈ flowHypothesisSpace F, h = β ∘ Φ ∘ α }

theorem fixedProjectedFlowHypothesisSpace_def {n_x n_y d : ℕ}
    (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y) (F : ControlFamily d) :
    fixedProjectedFlowHypothesisSpace α β F =
      { h | ∃ Φ ∈ flowHypothesisSpace F, h = β ∘ Φ ∘ α } := by
  rfl

@[simp]
theorem mem_fixedProjectedFlowHypothesisSpace_iff {n_x n_y d : ℕ}
    {α : Vec n_x →ₗ[ℝ] Vec d} {β : Vec d →ₗ[ℝ] Vec n_y} {F : ControlFamily d}
    {h : Vec n_x → Vec n_y} :
    h ∈ fixedProjectedFlowHypothesisSpace α β F ↔
      ∃ Φ ∈ flowHypothesisSpace F, h = β ∘ Φ ∘ α := by
  rfl

/-- Projected flow-map hypothesis space
$\mathcal{H}_{\mathrm{proj}} =
\{\beta \circ \Phi \circ \alpha \mid \Phi \in \mathcal{H}(\mathcal{F})\}$
with linear input lifting $\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$ and linear readout
$\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$ (`root.tex`, line 956). -/
def projectedFlowHypothesisSpace (n_x n_y d : ℕ) (F : ControlFamily d) :
    Set (Vec n_x → Vec n_y) :=
  { h | ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y) (Φ : Vec d → Vec d),
    Φ ∈ flowHypothesisSpace F ∧ h = β ∘ Φ ∘ α }

theorem projectedFlowHypothesisSpace_def (n_x n_y d : ℕ) (F : ControlFamily d) :
    projectedFlowHypothesisSpace n_x n_y d F =
      { h | ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y) (Φ : Vec d → Vec d),
        Φ ∈ flowHypothesisSpace F ∧ h = β ∘ Φ ∘ α } := by
  rfl

@[simp]
theorem mem_projectedFlowHypothesisSpace_iff {n_x n_y d : ℕ} {F : ControlFamily d}
    {h : Vec n_x → Vec n_y} :
    h ∈ projectedFlowHypothesisSpace n_x n_y d F ↔
      ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y) (Φ : Vec d → Vec d),
        Φ ∈ flowHypothesisSpace F ∧ h = β ∘ Φ ∘ α := by
  rfl

/-- **Corollary 5 (fixed-projection form)** (`root.tex:954-958`): for
$d \ge \max(2 n_x + 1, n_y)$, there exist fixed linear maps
$\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^d$ and $\beta : \mathbb{R}^d \to \mathbb{R}^{n_y}$
such that $\{\beta \circ \Phi \circ \alpha \mid \Phi \in \mathcal{H}(\mathcal{F}_1)\}$
has the $C(\mathcal{K})$-UAP for $C(\mathcal{K}, \mathbb{R}^{n_y})$ on every compact set
$\mathcal{K} \subset \mathbb{R}^{n_x}$. -/
theorem hasCUAP_fixedProjectedFlowHypothesisSpace {n_x n_y d : ℕ}
    (hd1 : 2 * n_x + 1 ≤ d) (hd2 : n_y ≤ d) :
    ∃ (α : Vec n_x →ₗ[ℝ] Vec d) (β : Vec d →ₗ[ℝ] Vec n_y),
      ∀ {K : Set (Vec n_x)}, IsCompact K →
        ∀ {f : Vec n_x → Vec n_y}, ContinuousOn f K →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ h ∈ fixedProjectedFlowHypothesisSpace α β (reluControlFamily d),
              ∀ x ∈ K, supVecNorm (f x - h x) ≤ ε := by
  obtain ⟨α, β, hβ_surj, hWhit⟩ :=
    exists_fixed_linear_diffZero_approx_continuousOn hd1 hd2
  refine ⟨α, β, fun {K} hK {f} hf {ε} hε ↦ ?_⟩
  have hd_pos_nat : 0 < d := by omega
  have hd_one_nat : 1 ≤ d := by omega
  rcases Nat.eq_zero_or_pos n_x with rfl | hnx_pos
  · obtain ⟨z₀, hz₀⟩ := hβ_surj (f 0)
    let Φ_shift : Vec d → Vec d :=
      flowMap (affineVecMap 0 z₀) (isGloballyLipschitz_affineVecMap 0 z₀) 1
    have hΦ_mem : Φ_shift ∈ flowHypothesisSpace (reluControlFamily d) :=
      flowMap_mem_flowHypothesisSpace
        (affineVecMap_mem_reluControlFamily 0 z₀) (isGloballyLipschitz_affineVecMap 0 z₀)
        zero_le_one
    refine ⟨β ∘ Φ_shift ∘ α,
      mem_fixedProjectedFlowHypothesisSpace_iff.mpr ⟨Φ_shift, hΦ_mem, rfl⟩, fun x _ ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    have hα0 : α 0 = 0 := map_zero α
    have hΦ0 : Φ_shift (α 0) = z₀ := by
      rw [hα0]
      dsimp only [Φ_shift]
      rw [flowMap_const]
      simp
    simp only [Function.comp_apply, hΦ0, hz₀, sub_self, supVecNorm_zero]
    exact hε.le
  · have hd_two_nat : 2 ≤ d := by omega
    obtain ⟨Φ, hΦ_mem, hΦ_err⟩ := hWhit hK hf (half_pos hε)
    let α_clm : Vec n_x →L[ℝ] Vec d := α.toContinuousLinearMap
    let β_clm : Vec d →L[ℝ] Vec n_y := β.toContinuousLinearMap
    let Ω : Set (Vec d) := α '' K
    have hΩ : IsCompact Ω := hK.image α_clm.continuous
    let C_β : ℝ := Real.sqrt d * (‖β_clm‖ + 1)
    have hCβ_pos : 0 < C_β := by positivity
    let η : ℝ := (ε / 2) / C_β
    have hη_pos : 0 < η := div_pos (half_pos hε) hCβ_pos
    have hUAP1 := hasCUAP_iff_euclid.mp
      (hasCUAP_flowHypothesisSpace_reluControlFamily hd_two_nat (n := ∞) (by simp) hΩ)
    obtain ⟨Ψ, hΨ_mem, hΨ_err⟩ :=
      hUAP1 (Φ : Vec d → Vec d) (mem_diffZeroFunSet_iff.mpr ⟨Φ, hΦ_mem, rfl⟩) η hη_pos
    refine ⟨β ∘ Ψ ∘ α, mem_fixedProjectedFlowHypothesisSpace_iff.mpr ⟨Ψ, hΨ_mem, rfl⟩,
      fun x hx ↦ ?_⟩
    have hlin_err : supVecNorm (β (Φ (α x)) - β (Ψ (α x))) ≤ ε / 2 := by
      calc supVecNorm (β (Φ (α x)) - β (Ψ (α x)))
          ≤ ‖β (Φ (α x)) - β (Ψ (α x))‖ := supVecNorm_le_norm _
        _ = ‖β_clm (Φ (α x) - Ψ (α x))‖ := by rw [← map_sub]; rfl
        _ ≤ ‖β_clm‖ * ‖Φ (α x) - Ψ (α x)‖ := β_clm.le_opNorm _
        _ ≤ (‖β_clm‖ + 1) * η :=
            mul_le_mul (by linarith) (hΨ_err (α x) (Set.mem_image_of_mem α hx))
              (norm_nonneg _) (by positivity)
        _ ≤ C_β * η := by
            have hsqrt1 : 1 ≤ Real.sqrt d := by
              rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
              norm_num
              exact Nat.one_le_cast.mpr hd_one_nat
            dsimp only [C_β]
            calc (‖β_clm‖ + 1) * η = 1 * ((‖β_clm‖ + 1) * η) := (one_mul _).symm
              _ ≤ Real.sqrt d * ((‖β_clm‖ + 1) * η) :=
                  mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
              _ = Real.sqrt d * (‖β_clm‖ + 1) * η := by ring
        _ = ε / 2 := by dsimp only [η]; field_simp
    calc supVecNorm (f x - (β ∘ Ψ ∘ α) x)
        ≤ supVecNorm (f x - β (Φ (α x))) + supVecNorm (β (Φ (α x)) - β (Ψ (α x))) := by
          have h1 : f x - (β ∘ Ψ ∘ α) x =
              (f x - β (Φ (α x))) + (β (Φ (α x)) - β (Ψ (α x))) := by
            simp only [Function.comp_apply]; abel
          rw [h1, supVecNorm_def, supVecNorm_def, supVecNorm_def]
          simp only [WithLp.ofLp_add]
          exact norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hΦ_err x hx) hlin_err
      _ = ε := add_halves ε

/-- **Corollary 5** (`root.tex:954-958`): for $d \ge \max(2 n_x + 1, n_y)$, the projected
hypothesis space $\{\beta \circ \Phi \circ \alpha \mid \Phi \in \mathcal{H}(\mathcal{F}_1)\}$
has the $C(\mathcal{K})$-UAP for $C(\mathcal{K}, \mathbb{R}^{n_y})$ on every compact set
$\mathcal{K} \subset \mathbb{R}^{n_x}$. -/
theorem hasCUAP_projectedFlowHypothesisSpace {n_x n_y d : ℕ}
    (hd1 : 2 * n_x + 1 ≤ d) (hd2 : n_y ≤ d)
    {K : Set (Vec n_x)} (hK : IsCompact K)
    {f : Vec n_x → Vec n_y} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ projectedFlowHypothesisSpace n_x n_y d (reluControlFamily d),
      ∀ x ∈ K, supVecNorm (f x - h x) ≤ ε := by
  obtain ⟨α, β, hfixed⟩ := hasCUAP_fixedProjectedFlowHypothesisSpace hd1 hd2
  obtain ⟨h, hh_mem, hh_err⟩ := hfixed hK hf hε
  obtain ⟨Φ, hΦ_mem, rfl⟩ := mem_fixedProjectedFlowHypothesisSpace_iff.mp hh_mem
  exact ⟨β ∘ Φ ∘ α, mem_projectedFlowHypothesisSpace_iff.mpr ⟨α, β, Φ, hΦ_mem, rfl⟩, hh_err⟩

end Papers.arxiv_2312_12903
