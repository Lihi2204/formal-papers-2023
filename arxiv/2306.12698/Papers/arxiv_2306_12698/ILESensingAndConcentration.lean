module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v3),
   https://arxiv.org/abs/2306.12698v3, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.FourierInterpolation
public import Papers.arxiv_2306_12698.SROPTailBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# ILE Sensing Operator, Visibility Non-Degeneracy, and $\ell_1$-Concentration

This module formalizes the discrete and generalized interferometric lensless endoscopy (ILE)
sensing operators, the continuous-to-discrete debiased equivalence, automatic visibility
$\mathrm{RIP}_{\ell_2/\ell_2}$ non-degeneracy bounds, Corollary 1 ($\ell_1$-concentration of
$\boldsymbol{\mathcal{B}}$), the Section V experimental model and TV-regularized estimator, and the
Rademacher counterexample to Assumption A.6 without $\mathbb{E}[\alpha^2] = 0$, under standard
Lean axioms:

1. **Discrete ILE sensing operator $\boldsymbol{\mathcal{B}}$ and continuous-to-discrete bridge**:
   `ileOp`, zero-sum and negative-entry properties (`sum_ileOp_eq_zero`, `exists_ileOp_neg_entry`,
   `exists_planarThreeCore_ileOp_neg_entry`), `debiasedILESensingObs`, exact debiased
   continuous-to-discrete equivalence `centerVec_sropNoisyObs_trigInterp2D_eq`, and hollow
   Frobenius-to-visibility norm identity `frobNorm_hollowPart_shapingOp_eq`.
2. **Experimental generalized ILE sensing and TV-regularized recovery (Section V-B/C)**:
   `genIleOp`, `centerVec_genSpeckleObs_eq`, discrete pixel-domain `discreteGenSpeckle`,
   `discreteGenInterferoMatrix`, `discreteGenIleOp`, `centerVec_discreteGenSpeckle_eq`,
   `estVignetting`, `tvNorm2D`, `IsNonnegTVSolution`, and `isNonnegTVSolution_zero_of_zero`.
3. **Automatic non-degeneracy bounds from visibility $\mathrm{RIP}_{\ell_2/\ell_2}$**:
   `HasVisibilityRIP.card_pos` and `HasVisibilityRIP.sparsity_lt_card_of_dc_notMem`.
4. **Concentration of $\boldsymbol{\mathcal{B}}$ in the $\ell_1$-norm (Corollary 1)**:
   `cor1ConcConst`, `measureReal_ileOp_l1_notMem_lt`, and `measureReal_ileOp_l1_notMem_lt_one`.
5. **Necessity of $\mathbb{E}[\alpha^2] = 0$ in Assumption A.6**:
   `rademacherSketch`, `integral_rademacherSketch_eq_zero`, `integral_rademacherSketch_sq_eq_one`,
   and `exists_rademacher_ileOp_eq_zero_of_isSparseVec`.

## Main declarations

- `Papers.arxiv_2306_12698.ileOp`, `Papers.arxiv_2306_12698.sum_ileOp_eq_zero`,
  `Papers.arxiv_2306_12698.exists_ileOp_neg_entry`,
  `Papers.arxiv_2306_12698.exists_planarThreeCore_ileOp_neg_entry`,
  `Papers.arxiv_2306_12698.debiasedILESensingObs`,
  `Papers.arxiv_2306_12698.centerVec_sropNoisyObs_trigInterp2D_eq`,
  `Papers.arxiv_2306_12698.frobNorm_hollowPart_shapingOp_eq`.
- `Papers.arxiv_2306_12698.genIleOp`, `Papers.arxiv_2306_12698.centerVec_genSpeckleObs_eq`,
  `Papers.arxiv_2306_12698.discreteGenIleOp`,
  `Papers.arxiv_2306_12698.centerVec_discreteGenSpeckle_eq`,
  `Papers.arxiv_2306_12698.estVignetting`, `Papers.arxiv_2306_12698.tvNorm2D`,
  `Papers.arxiv_2306_12698.IsNonnegTVSolution`.
- `Papers.arxiv_2306_12698.HasVisibilityRIP.card_pos`,
  `Papers.arxiv_2306_12698.HasVisibilityRIP.sparsity_lt_card_of_dc_notMem`.
- `Papers.arxiv_2306_12698.cor1ConcConst`,
  `Papers.arxiv_2306_12698.measureReal_ileOp_l1_notMem_lt`,
  `Papers.arxiv_2306_12698.measureReal_ileOp_l1_notMem_lt_one`.
- `Papers.arxiv_2306_12698.rademacherSketch`,
  `Papers.arxiv_2306_12698.exists_rademacher_ileOp_eq_zero_of_isSparseVec`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v3`):
- Section IV-A (`paper.tex:654-658`).
- Section IV-D (`paper.tex:713-720`): Eqs. (26)–(27).
- Section V-B/C (`paper.tex:851-881`): Eq. (36), Eq. (37).
- Appendix C (`paper.tex:1100-1130`): Corollary 1.

## Formalization Notes

- At `paper.tex:719, 1101`, the codomain of the centered sensing operator
  $\boldsymbol{\mathcal{B}}(\boldsymbol{v}) = \varpi\,\boldsymbol{\mathcal{A}}^{\mathrm{c}}(
  \mathcal{T}(\boldsymbol{F}\boldsymbol{v}))$ is written $\mathbb{R}^M_+$, whereas empirical
  centering enforces $\sum_{m=1}^M \mathcal{B}(\boldsymbol{v})_m = 0$ (`sum_ileOp_eq_zero`), so
  every nonzero output has at least one strictly negative coordinate (`exists_ileOp_neg_entry`,
  `exists_planarThreeCore_ileOp_neg_entry`); the codomain is $\mathbb{R}^M$ (`Fin M → ℝ`).
- At `paper.tex:656`, the literal conditions $\mathbb{E}[\alpha] = 0$
  and $|\alpha| = 1$ omit the pseudo-variance condition $\mathbb{E}[\alpha^2] = 0$ used in Lemma 4
  (`paper.tex:1020`, `IsSROPSketchDist.sq_mean_zero`). Real Rademacher sketches $\alpha \in
  \{\pm 1\}$ satisfy $\mathbb{E}[\alpha] = 0$ and $|\alpha| = 1$ with $\mathbb{E}[\alpha^2] = 1$,
  yet annihilate every antisymmetric 2-sparse discrete image identically across all realizations
  (`exists_rademacher_ileOp_eq_zero_of_isSparseVec`), breaking `HasRIPL2L1` with probability 1.
-/

public section

namespace Papers.arxiv_2306_12698

open PaperLib MeasureTheory ProbabilityTheory Complex Matrix Filter Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Discrete ILE Sensing Operator $\boldsymbol{\mathcal{B}}$ and Debiased Bridge -/

section ILESensingOperator

private lemma shapingOp_add {Q : ℕ} {ι : Type*} (dc : ι) (lBar : Fin Q → Fin Q → ι)
    (u₁ u₂ : ι → ℂ) :
    shapingOp dc lBar (u₁ + u₂) = shapingOp dc lBar u₁ + shapingOp dc lBar u₂ := by
  ext j k; simp only [shapingOp_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> rfl

private lemma shapingOp_real_smul {Q : ℕ} {ι : Type*} (dc : ι) (lBar : Fin Q → Fin Q → ι)
    (c : ℝ) (u : ι → ℂ) : shapingOp dc lBar ((c : ℂ) • u) = (c : ℂ) • shapingOp dc lBar u := by
  ext j k; simp only [shapingOp_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- Additivity of the empirically centered SROP operator in the matrix argument. -/
theorem centeredSropOp_add {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (J₁ J₂ : Matrix (Fin Q) (Fin Q) ℂ) :
    centeredSropOp α (J₁ + J₂) = centeredSropOp α J₁ + centeredSropOp α J₂ := by
  ext m; simp only [centeredSropOp_apply, Pi.add_apply, frobInner_add_right, Complex.add_re]

/-- Real scalar homogeneity of the empirically centered SROP operator in the matrix argument. -/
theorem centeredSropOp_real_smul {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (c : ℝ)
    (J : Matrix (Fin Q) (Fin Q) ℂ) : centeredSropOp α ((c : ℂ) • J) = c • centeredSropOp α J := by
  ext m
  simp only [centeredSropOp_apply, Pi.smul_apply, smul_eq_mul, frobInner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Discrete interferometric lensless endoscopy (ILE) linear sensing operator
$\boldsymbol{\mathcal{B}}(\boldsymbol{v}) =
\varpi\,\boldsymbol{\mathcal{A}}^{\mathrm{c}}(\mathcal{T}(\boldsymbol{F}\boldsymbol{v}))$. -/
noncomputable def ileOp {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun v := ϖ • centeredSropOp α (shapingOp dc lBar (F *ᵥ fun i ↦ (v i : ℂ)))
  map_add' v₁ v₂ := by
    rw [show (fun i : ι ↦ ((v₁ + v₂) i : ℂ)) = (fun i ↦ (v₁ i : ℂ)) + fun i ↦ (v₂ i : ℂ) by
      ext i; simp, Matrix.mulVec_add, shapingOp_add, centeredSropOp_add, smul_add]
  map_smul' c v := by
    rw [show (fun i : ι ↦ ((c • v) i : ℂ)) = (c : ℂ) • fun i ↦ (v i : ℂ) by ext i; simp,
      Matrix.mulVec_smul, shapingOp_real_smul, centeredSropOp_real_smul, RingHom.id_apply,
      smul_comm]

lemma ileOp_def {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (v : ι → ℝ) : ileOp ϖ dc lBar F α v =
      ϖ • centeredSropOp α (shapingOp dc lBar (F *ᵥ fun i ↦ (v i : ℂ))) := by rfl

@[simp] lemma ileOp_apply {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (v : ι → ℝ) (m : Fin M) : ileOp ϖ dc lBar F α v m =
      ϖ * centeredSropOp α (shapingOp dc lBar (F *ᵥ fun i ↦ (v i : ℂ))) m := by rfl

/-- Empirical centering gives every ILE output vector zero coordinate sum:
$\sum_{m=1}^M \mathcal{B}(\boldsymbol{v})_m = 0$. -/
theorem sum_ileOp_eq_zero {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (v : ι → ℝ) : ∑ m : Fin M, ileOp ϖ dc lBar F α v m = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · simp_rw [ileOp_apply, centeredSropOp_eq_centerVec_sropOp, ← Finset.mul_sum, sum_centerVec hM,
      mul_zero]

/-- Whenever $\boldsymbol{\mathcal{B}}(\boldsymbol{v}) \ne \boldsymbol{0}$, at least one coordinate
of $\boldsymbol{\mathcal{B}}(\boldsymbol{v})$ is strictly negative. -/
theorem exists_ileOp_neg_entry {Q M : ℕ} {ι : Type*} [Fintype ι]
    {ϖ : ℝ} {dc : ι} {lBar : Fin Q → Fin Q → ι} {F : Matrix ι ι ℂ}
    {α : Fin M → Fin Q → ℂ} {v : ι → ℝ} (hne : ileOp ϖ dc lBar F α v ≠ 0) :
    ∃ m : Fin M, ileOp ϖ dc lBar F α v m < 0 := by
  by_contra hnn; push Not at hnn
  exact hne (funext fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hnn m).mp
    (sum_ileOp_eq_zero ϖ dc lBar F α v) m (Finset.mem_univ m))

/-- Concrete witness on the planar 3-core MCF arrangement (`Q = 3`, `N₁ = 3`, `M = 2`) where
`ileOp` has a strictly negative entry on a non-negative 1-sparse discrete image. -/
theorem exists_planarThreeCore_ileOp_neg_entry :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    ∃ (α : Fin 2 → Fin 3 → ℂ) (v : Fin 3 × Fin 3 → ℝ) (m : Fin 2),
      (∀ m' q, ‖α m' q‖ = 1) ∧ (∀ i, 0 ≤ v i) ∧
      ileOp (shannonScale 1 9) (0, 0) (visGridIndex h3) (dftMatrix2D 3) α v m < 0 := by
  classical
  let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
  let α : Fin 2 → Fin 3 → ℂ := ![![1, 1, 1], ![1, -1, 1]]
  let v : Fin 3 × Fin 3 → ℝ := Pi.single (0, 0) 1
  have hne : ileOp (shannonScale 1 9) (0, 0) (visGridIndex h3) (dftMatrix2D 3) α v ≠ 0 := by
    intro h0; have hval := congrFun h0 0
    have hϖ : shannonScale 1 9 = 1 / 3 := by
      rw [shannonScale_def, show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    have hu (p : Fin 3 × Fin 3) : (dftMatrix2D 3 *ᵥ fun i ↦ (v i : ℂ)) p = (3 : ℂ)⁻¹ := by
      simp only [v, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (0, 0) (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one, dftMatrix2D_apply,
        dftMatrix1D_apply]
      have hsq : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      simpa using hsq
    have hJ : shapingOp (0, 0) (visGridIndex h3) (dftMatrix2D 3 *ᵥ fun i ↦ (v i : ℂ)) =
        Matrix.of fun _ _ ↦ (3 : ℂ)⁻¹ := by
      ext j k; simp only [shapingOp_apply, hu, Matrix.of_apply]; split_ifs <;> rfl
    have hs0 : sropOp α (Matrix.of fun _ _ : Fin 3 ↦ (3 : ℂ)⁻¹) 0 = 3 := by
      rw [sropOp_apply_eq_re_dotProduct]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, α]
      norm_num
    have hs1 : sropOp α (Matrix.of fun _ _ : Fin 3 ↦ (3 : ℂ)⁻¹) 1 = 1 / 3 := by
      rw [sropOp_apply_eq_re_dotProduct]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, α]
    rw [ileOp_apply, hϖ, hJ, centeredSropOp_eq_centerVec_sropOp, centerVec_apply,
      Fin.sum_univ_two, hs0, hs1] at hval; norm_num at hval
  obtain ⟨m, hm⟩ := exists_ileOp_neg_entry hne
  exact ⟨α, v, m, fun m' q ↦ by fin_cases m' <;> fin_cases q <;> simp [α],
    fun i ↦ by by_cases hi : i = (0, 0) <;> simp [v, hi], hm⟩

/-- Debiased discrete ILE sensing observation vector
$\boldsymbol{y}^{\mathrm{c}} = \boldsymbol{\mathcal{B}}(\boldsymbol{f}) +
\boldsymbol{n}^{\mathrm{c}}$. -/
noncomputable def debiasedILESensingObs {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (f : ι → ℝ) (n : Fin M → ℝ) : Fin M → ℝ :=
  ileOp ϖ dc lBar F α f + centerVec n

lemma debiasedILESensingObs_def {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (f : ι → ℝ) (n : Fin M → ℝ) :
    debiasedILESensingObs ϖ dc lBar F α f n = ileOp ϖ dc lBar F α f + centerVec n := by rfl

@[simp] lemma debiasedILESensingObs_apply {Q M : ℕ} {ι : Type*} [Fintype ι]
    (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (F : Matrix ι ι ℂ)
    (α : Fin M → Fin Q → ℂ) (f : ι → ℝ) (n : Fin M → ℝ) (m : Fin M) :
    debiasedILESensingObs ϖ dc lBar F α f n m = ileOp ϖ dc lBar F α f m + centerVec n m := by rfl

/-- **Continuous-to-Discrete Debiased Sensing Equivalence**:
under geometric distinct on-grid visibilities and odd $N_1$, empirically centering the continuous
noisy SROP observations of `trigInterp2D L N₁ f` equals the discrete debiased ILE model
$\boldsymbol{\mathcal{B}}(\boldsymbol{f}) + \boldsymbol{n}^{\mathrm{c}}$. -/
theorem centerVec_sropNoisyObs_trigInterp2D_eq {Q M : ℕ}
    {p : Fin Q → Plane2D} {lam z L : ℝ} {N₁ : ℕ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (hOdd : Odd N₁)
    (α : Fin M → Fin Q → ℂ) (f : Fin N₁ × Fin N₁ → ℝ) (n : Fin M → ℝ) :
    centerVec (sropNoisyObs α (interferometricMatrix p lam z (trigInterp2D L N₁ f)) n) =
      debiasedILESensingObs (shannonScale L (N₁ * N₁))
        (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩) (visGridIndex h) (dftMatrix2D N₁) α f n := by
  have hsrop_eq : sropNoisyObs α (interferometricMatrix p lam z (trigInterp2D L N₁ f)) n =
      sropOp α (interferometricMatrix p lam z (trigInterp2D L N₁ f)) + n := by
    ext m; exact sropNoisyObs_apply _ _ _ m
  rw [hsrop_eq, centerVec_sropNoisyObs,
    interferometricMatrix_trigInterp2D_eq_discreteInterferoMatrix h hOdd f,
    discreteInterferoMatrix_def, centeredSropOp_real_smul, debiasedILESensingObs_def, ileOp_def]

/-- Hollow Frobenius-to-visibility-sample norm identity: under `HasDistinctOnGridVisibilities`,
$\|\mathcal{T}(\boldsymbol{F}\boldsymbol{v})_{\mathrm{h}}\|_F =
\sqrt{\|\boldsymbol{\Phi}\boldsymbol{v}\|_2^2} / \sqrt{N}$ where $N = |\iota|$. -/
theorem frobNorm_hollowPart_shapingOp_eq {Q : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hcard : 0 < Fintype.card ι) {dc : ι} {lBar : Fin Q → Fin Q → ι}
    (hvis : HasDistinctOnGridVisibilities dc lBar) (F : Matrix ι ι ℂ) (v : ι → ℝ) :
    frobNorm (hollowPart (shapingOp dc lBar (F *ᵥ fun i ↦ (v i : ℂ)))) =
      Real.sqrt (visibilitySampleNormSq F (offDiagVisIndexSet lBar) v) /
        Real.sqrt (Fintype.card ι : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
  have hsum : (∑ j : Fin Q, ∑ k : Fin Q,
        ‖hollowPart (shapingOp dc lBar (F *ᵥ fun i ↦ (v i : ℂ))) j k‖ ^ 2) =
      restrictedCNormSq (offDiagVisIndexSet lBar) (F *ᵥ fun i ↦ (v i : ℂ)) := by
    rw [← hvis.sum_offDiag_norm_sq_shapingOp]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hjk : j = k <;> simp [hjk]
  rw [frobNorm_def, hsum, visibilitySampleNormSq_eq_card_mul_restrictedCNormSq,
    Real.sqrt_mul (Nat.cast_nonneg _), mul_comm,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hN_pos).ne']

end ILESensingOperator

/-! ### 2. Experimental Generalized ILE Model and TV-Regularized Recovery (Section V-B/C) -/

section ExperimentalGeneralizedModel

/-- Generalized debiased ILE sensing operator $\boldsymbol{\mathcal{B}}(h) :=
\boldsymbol{\mathcal{A}}^{\mathrm{c}}(\boldsymbol{G}[h])$ on continuous planar images. -/
noncomputable def genIleOp {Q M : ℕ} (E : Fin Q → Plane2D → ℂ) (α : Fin M → Fin Q → ℂ)
    (h : Plane2D → ℝ) : Fin M → ℝ :=
  centeredSropOp α (genInterferometricMatrix E h)

lemma genIleOp_def {Q M : ℕ} (E : Fin Q → Plane2D → ℂ) (α : Fin M → Fin Q → ℂ)
    (h : Plane2D → ℝ) :
    genIleOp E α h = centeredSropOp α (genInterferometricMatrix E h) := by rfl

/-- Reference-phase calibration invariance of the generalized debiased ILE operator. -/
theorem genIleOp_phaseCalibratedField {Q M : ℕ} (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ)
    (α : Fin M → Fin Q → ℂ) (h : Plane2D → ℝ) :
    genIleOp (phaseCalibratedField E φ₀) α h = genIleOp E α h := by
  rw [genIleOp_def, genIleOp_def, genInterferometricMatrix_phaseCalibratedField]

/-- Debiased generalized MCF-LI observation identity: empirically centering speckle projections
computed with phase-calibrated fields $\tilde{E}_q$ yields
$\boldsymbol{y}^{\mathrm{c}} = \boldsymbol{\mathcal{B}}(f) + \boldsymbol{n}^{\mathrm{c}}$. -/
theorem centerVec_genSpeckleObs_eq {Q M : ℕ} (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ)
    (α : Fin M → Fin Q → ℂ) (f : Plane2D → ℝ)
    (hInt : ∀ j k : Fin Q, Integrable (fun x : Plane2D ↦ star (E j x) * E k x * (f x : ℂ)))
    (n : Fin M → ℝ) :
    centerVec ((fun m ↦ ∫ x : Plane2D,
        genSpeckleIntensity (phaseCalibratedField E φ₀) (α m) x * f x) + n) =
      genIleOp E α f + centerVec n := by
  have hsrop : (fun m ↦ ∫ x : Plane2D,
        genSpeckleIntensity (phaseCalibratedField E φ₀) (α m) x * f x) =
      sropOp α (genInterferometricMatrix E f) := by
    ext m
    simp_rw [genSpeckleIntensity_phaseCalibratedField]
    exact integral_genSpeckleIntensity_mul_eq_sropOp E f hInt α m
  rw [hsrop, centerVec_sropNoisyObs, genIleOp_def]

/-- Discrete pixel-domain generalized speckle intensity $\tilde{S}_i(\boldsymbol{\alpha}) =
\|\sum_{q=1}^Q \alpha_q \tilde{E}_{q,i}\|^2$. -/
noncomputable def discreteGenSpeckle {Q : ℕ} {ι : Type*} (E_tilde : Fin Q → ι → ℂ) (α : Fin Q → ℂ)
    (i : ι) : ℝ :=
  ‖∑ q : Fin Q, α q * E_tilde q i‖ ^ 2

@[simp] lemma discreteGenSpeckle_apply {Q : ℕ} {ι : Type*} (E_tilde : Fin Q → ι → ℂ)
    (α : Fin Q → ℂ) (i : ι) :
    discreteGenSpeckle E_tilde α i = ‖∑ q : Fin Q, α q * E_tilde q i‖ ^ 2 := by rfl

/-- Discrete pixel-domain generalized interferometric matrix
$\tilde{\boldsymbol{G}}[\boldsymbol{h}]$ with entries
$\sum_i \tilde{E}_{j,i}^* \tilde{E}_{k,i} h_i$. -/
def discreteGenInterferoMatrix {Q : ℕ} {ι : Type*} [Fintype ι] (E_tilde : Fin Q → ι → ℂ)
    (h : ι → ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun j k ↦ ∑ i : ι, star (E_tilde j i) * E_tilde k i * (h i : ℂ)

lemma discreteGenInterferoMatrix_def {Q : ℕ} {ι : Type*} [Fintype ι] (E_tilde : Fin Q → ι → ℂ)
    (h : ι → ℝ) :
    discreteGenInterferoMatrix E_tilde h =
      Matrix.of fun j k ↦ ∑ i : ι, star (E_tilde j i) * E_tilde k i * (h i : ℂ) := by rfl

/-- Discrete pixel-domain generalized debiased sensing operator
$\tilde{\boldsymbol{\mathcal{B}}}(\boldsymbol{h}) =
\boldsymbol{\mathcal{A}}^{\mathrm{c}}(\tilde{\boldsymbol{G}}[\boldsymbol{h}])$. -/
noncomputable def discreteGenIleOp {Q M : ℕ} {ι : Type*} [Fintype ι]
    (E_tilde : Fin Q → ι → ℂ) (α : Fin M → Fin Q → ℂ) : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun h := centeredSropOp α (discreteGenInterferoMatrix E_tilde h)
  map_add' h₁ h₂ := by
    have hadd : discreteGenInterferoMatrix E_tilde (h₁ + h₂) =
        discreteGenInterferoMatrix E_tilde h₁ + discreteGenInterferoMatrix E_tilde h₂ := by
      ext j k
      simp [discreteGenInterferoMatrix_def, mul_add, Finset.sum_add_distrib]
    rw [hadd, centeredSropOp_add]
  map_smul' c h := by
    have hsmul : discreteGenInterferoMatrix E_tilde (c • h) =
        (c : ℂ) • discreteGenInterferoMatrix E_tilde h := by
      ext j k
      simp only [discreteGenInterferoMatrix_def, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsmul, centeredSropOp_real_smul, RingHom.id_apply]

lemma discreteGenIleOp_def {Q M : ℕ} {ι : Type*} [Fintype ι]
    (E_tilde : Fin Q → ι → ℂ) (α : Fin M → Fin Q → ℂ) (h : ι → ℝ) :
    discreteGenIleOp E_tilde α h = centeredSropOp α (discreteGenInterferoMatrix E_tilde h) := by rfl

/-- Debiased speckle-domain inner products equal `discreteGenIleOp E_tilde α h` without
explicitly forming the $Q \times Q$ generalized interferometric matrix $\tilde{\boldsymbol{G}}$. -/
theorem centerVec_discreteGenSpeckle_eq {Q M : ℕ} {ι : Type*} [Fintype ι]
    (E_tilde : Fin Q → ι → ℂ) (α : Fin M → Fin Q → ℂ) (h : ι → ℝ) :
    centerVec (fun m ↦ ∑ i : ι, discreteGenSpeckle E_tilde (α m) i * h i) =
      discreteGenIleOp E_tilde α h := by
  have hsrop : (fun m ↦ ∑ i : ι, discreteGenSpeckle E_tilde (α m) i * h i) =
      sropOp α (discreteGenInterferoMatrix E_tilde h) := by
    ext m
    rw [sropOp_apply_eq_re_dotProduct]
    have h_eq : ((∑ i : ι, discreteGenSpeckle E_tilde (α m) i * h i : ℝ) : ℂ) =
        dotProduct (star (α m)) ((discreteGenInterferoMatrix E_tilde h).mulVec (α m)) := by
      rw [Complex.ofReal_sum]
      have hterm (i : ι) : ((discreteGenSpeckle E_tilde (α m) i * h i : ℝ) : ℂ) =
          ∑ j : Fin Q, ∑ k : Fin Q,
            star (α m j) * ((star (E_tilde j i) * E_tilde k i * (h i : ℂ)) * α m k) := by
        rw [discreteGenSpeckle_apply, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
          ← Complex.mul_conj, mul_comm (∑ q : Fin Q, _), map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, ← Complex.star_def]; ring
      calc ∑ i : ι, ((discreteGenSpeckle E_tilde (α m) i * h i : ℝ) : ℂ)
          = ∑ i : ι, ∑ j : Fin Q, ∑ k : Fin Q,
              star (α m j) * ((star (E_tilde j i) * E_tilde k i * (h i : ℂ)) * α m k) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ j : Fin Q, ∑ i : ι, ∑ k : Fin Q,
              star (α m j) * ((star (E_tilde j i) * E_tilde k i * (h i : ℂ)) * α m k) :=
            Finset.sum_comm
        _ = ∑ j : Fin Q, ∑ k : Fin Q, ∑ i : ι,
              star (α m j) * ((star (E_tilde j i) * E_tilde k i * (h i : ℂ)) * α m k) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = dotProduct (star (α m)) ((discreteGenInterferoMatrix E_tilde h).mulVec (α m)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, discreteGenInterferoMatrix_def,
              Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h_eq)
  rw [hsrop, ← centeredSropOp_eq_centerVec_sropOp, discreteGenIleOp_def]

/-- Estimated vignetting profile $\boldsymbol{w}_i := Q^{-1} \sum_{q=1}^Q \|\tilde{E}_{q,i}\|^2$. -/
noncomputable def estVignetting {Q : ℕ} {ι : Type*} (E_tilde : Fin Q → ι → ℂ) (i : ι) : ℝ :=
  (Q : ℝ)⁻¹ * ∑ q : Fin Q, ‖E_tilde q i‖ ^ 2

lemma estVignetting_def {Q : ℕ} {ι : Type*} (E_tilde : Fin Q → ι → ℂ) (i : ι) :
    estVignetting E_tilde i = (Q : ℝ)⁻¹ * ∑ q : Fin Q, ‖E_tilde q i‖ ^ 2 := by rfl

/-- Reference-phase invariance of the estimated vignetting profile. -/
theorem estVignetting_phaseCalibrated {Q : ℕ} {ι : Type*} (E : Fin Q → ι → ℂ) (φ₀ : ι → ℝ)
    (i : ι) :
    estVignetting (fun q x ↦ E q x * Complex.exp (-Complex.I * (φ₀ x : ℂ))) i =
      estVignetting E i := by
  simp only [estVignetting_def]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : ‖Complex.exp (-Complex.I * (φ₀ i : ℂ))‖ = 1 := by
    rw [show -Complex.I * (φ₀ i : ℂ) = ((-φ₀ i : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, mul_one]

/-- Isotropic 2-D discrete Total Variation seminorm $\|\boldsymbol{f}\|_{\mathrm{TV}}$ on an
$N_1 \times N_1$ grid. -/
noncomputable def tvNorm2D {N₁ : ℕ} (f : Fin N₁ × Fin N₁ → ℝ) : ℝ :=
  ∑ i : Fin N₁, ∑ j : Fin N₁,
    Real.sqrt ((if hi : i.1 + 1 < N₁ then f (⟨i.1 + 1, hi⟩, j) - f (i, j) else 0) ^ 2 +
      (if hj : j.1 + 1 < N₁ then f (i, ⟨j.1 + 1, hj⟩) - f (i, j) else 0) ^ 2)

lemma tvNorm2D_def {N₁ : ℕ} (f : Fin N₁ × Fin N₁ → ℝ) :
    tvNorm2D f = ∑ i : Fin N₁, ∑ j : Fin N₁,
      Real.sqrt ((if hi : i.1 + 1 < N₁ then f (⟨i.1 + 1, hi⟩, j) - f (i, j) else 0) ^ 2 +
        (if hj : j.1 + 1 < N₁ then f (i, ⟨j.1 + 1, hj⟩) - f (i, j) else 0) ^ 2) := by rfl

lemma tvNorm2D_nonneg {N₁ : ℕ} (f : Fin N₁ × Fin N₁ → ℝ) : 0 ≤ tvNorm2D f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

@[simp] lemma tvNorm2D_zero {N₁ : ℕ} : tvNorm2D (0 : Fin N₁ × Fin N₁ → ℝ) = 0 := by
  simp [tvNorm2D]

/-- Non-negative TV-regularized least-squares estimator: minimizes
$\frac{1}{2M}\|\boldsymbol{y}^{\mathrm{c}} - \tilde{\mathcal{B}}(\boldsymbol{v})\|_2^2 +
\rho\,\mathrm{tv}(\boldsymbol{v})$ subject to $\boldsymbol{v} \ge 0$. -/
def IsNonnegTVSolution {ι : Type*} {M : ℕ}
    (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (ρ : ℝ) (tv : (ι → ℝ) → ℝ)
    (f_tilde : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ f_tilde i) ∧
    ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      (2 * (M : ℝ))⁻¹ * Matrix.vecL2NormSq (y_c - B f_tilde) + ρ * tv f_tilde ≤
        (2 * (M : ℝ))⁻¹ * Matrix.vecL2NormSq (y_c - B v) + ρ * tv v

lemma isNonnegTVSolution_def {ι : Type*} {M : ℕ}
    (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (ρ : ℝ) (tv : (ι → ℝ) → ℝ)
    (f_tilde : ι → ℝ) :
    IsNonnegTVSolution B y_c ρ tv f_tilde =
      ((∀ i, 0 ≤ f_tilde i) ∧
        ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
          (2 * (M : ℝ))⁻¹ * Matrix.vecL2NormSq (y_c - B f_tilde) + ρ * tv f_tilde ≤
            (2 * (M : ℝ))⁻¹ * Matrix.vecL2NormSq (y_c - B v) + ρ * tv v) := by rfl

/-- Zero-observation sanity check for `IsNonnegTVSolution` with `tvNorm2D`: when
$\boldsymbol{y}^{\mathrm{c}} = \boldsymbol{0}$ and $\rho \ge 0$, $\tilde{\boldsymbol{f}} =
\boldsymbol{0}$ is a valid non-negative TV-regularized solution. -/
theorem isNonnegTVSolution_zero_of_zero {N₁ M : ℕ}
    (B : (Fin N₁ × Fin N₁ → ℝ) →ₗ[ℝ] (Fin M → ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsNonnegTVSolution B 0 ρ tvNorm2D 0 := by
  refine ⟨fun _ ↦ le_rfl, fun v _ ↦ ?_⟩
  simp only [sub_zero, map_zero, Matrix.vecL2NormSq_zero, mul_zero, tvNorm2D_zero, add_zero,
    zero_sub, Matrix.vecL2NormSq_neg]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (Matrix.vecL2NormSq_nonneg _))
    (mul_nonneg hρ (tvNorm2D_nonneg v))

end ExperimentalGeneralizedModel

/-! ### 3. Automatic Non-Degeneracy Bounds from Visibility $\mathrm{RIP}_{\ell_2/\ell_2}$ -/

section VisibilityRIPBounds

/-- Under `HasVisibilityRIP F V₀ K₀ δ` on a nonempty index type with $K_0 > 0$ and $\delta < 1$,
the sampled visibility set $V_0$ has strictly positive cardinality. -/
theorem HasVisibilityRIP.card_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : Matrix ι ι ℂ} {V₀ : Finset ι} {K₀ : ℕ} {δ : ℝ}
    (hK₀ : 0 < K₀) (hδ : δ < 1) (hrip : HasVisibilityRIP F V₀ K₀ δ) : 0 < V₀.card := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›; let v : ι → ℝ := Pi.single i₀ 1
  have hv_sq : Matrix.vecL2NormSq v = 1 := by
    rw [Matrix.vecL2NormSq_def, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [v, hj])
      (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)]; simp [v]
  have hlow := ((hasVisibilityRIP_iff.mp hrip).2.2 v ⟨{i₀}, by simp; omega, fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; simp [v, hj]⟩).1
  rw [hv_sq, mul_one] at hlow
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hlow; simp at hlow; linarith

/-- Under `HasVisibilityRIP (dftMatrix2D N₁) V₀ K₀ δ` with $N_1 > 0$, $\delta < 1$, and DC
excluded from $V_0$ (`(0, 0) ∉ V₀`), the sparsity level satisfies $K_0 < N_1^2$. -/
theorem HasVisibilityRIP.sparsity_lt_card_of_dc_notMem {N₁ : ℕ} (hN₁ : 0 < N₁)
    {V₀ : Finset (Fin N₁ × Fin N₁)} (hdc : (⟨0, hN₁⟩, ⟨0, hN₁⟩) ∉ V₀)
    {K₀ : ℕ} {δ : ℝ} (hδ : δ < 1)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) V₀ K₀ δ) : K₀ < N₁ * N₁ := by
  by_contra hge; push Not at hge
  let dc : Fin N₁ × Fin N₁ := (⟨0, hN₁⟩, ⟨0, hN₁⟩); let v : Fin N₁ × Fin N₁ → ℝ := fun _ ↦ 1
  have hv_sq : Matrix.vecL2NormSq v = (N₁ * N₁ : ℝ) := by
    simp [Matrix.vecL2NormSq_def, v, Fintype.card_prod]
  have hN_pos : (0 : ℝ) < N₁ * N₁ := mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₁)
  have hmul_zero (l : Fin N₁ × Fin N₁) (hl : l ≠ dc) :
      (dftMatrix2D N₁ *ᵥ fun i ↦ (v i : ℂ)) l = 0 := by
    have hrow (q : Fin N₁ × Fin N₁) : (dftMatrix2D N₁)ᴴ q dc = (N₁ : ℂ)⁻¹ := by
      have hsq : (Real.sqrt N₁ : ℂ)⁻¹ * (Real.sqrt N₁ : ℂ)⁻¹ = (N₁ : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N₁),
          Complex.ofReal_natCast]
      rw [Matrix.conjTranspose_apply, dftMatrix2D_apply, dftMatrix1D_apply, dftMatrix1D_apply]
      simp [dc, star_inv₀, hsq]
    have hunit := congrFun (congrFun (dftMatrix2D_mul_conjTranspose N₁) l) dc
    rw [Matrix.mul_apply, Matrix.one_apply_ne hl] at hunit
    simp_rw [hrow, ← Finset.sum_mul] at hunit
    simpa [Matrix.mulVec, dotProduct, v] using
      (mul_eq_zero.mp hunit).resolve_right (inv_ne_zero (Nat.cast_ne_zero.mpr hN₁.ne'))
  have hvis0 : visibilitySampleNormSq (dftMatrix2D N₁) V₀ v = 0 := by
    rw [visibilitySampleNormSq_def, Finset.sum_eq_zero fun l hl ↦ by
      rw [hmul_zero l (fun heq ↦ hdc (heq ▸ hl : dc ∈ V₀)), norm_zero, zero_pow two_ne_zero],
      mul_zero]
  have hlow := ((hasVisibilityRIP_iff.mp hrip).2.2 v ⟨Finset.univ, by
    simpa [Fintype.card_prod] using hge,
    fun _ hm ↦ (hm (Finset.mem_univ _)).elim⟩).1
  rw [hv_sq, hvis0, mul_zero] at hlow; nlinarith

end VisibilityRIPBounds

/-! ### 4. Concentration of $\boldsymbol{\mathcal{B}}$ in the $\ell_1$-Norm (Corollary 1) -/

section ILEOpConcentration

/-- Positive sub-exponential rate constant $c'(\kappa)$ for $\ell_1$-concentration of
$\boldsymbol{\mathcal{B}}(\boldsymbol{f})$ at fixed $\boldsymbol{f} \in \Sigma_{K_0}$. -/
noncomputable def cor1ConcConst (κ : ℝ) : ℝ :=
  centeredSropConcConst * min ((cAlpha κ / (6 * κ ^ 2)) ^ 2) (cAlpha κ / (6 * κ ^ 2))

lemma cor1ConcConst_def (κ : ℝ) : cor1ConcConst κ =
    centeredSropConcConst * min ((cAlpha κ / (6 * κ ^ 2)) ^ 2) (cAlpha κ / (6 * κ ^ 2)) := by rfl

/-- Positivity of `cor1ConcConst κ` for $\kappa \ge 1$. -/
theorem cor1ConcConst_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < cor1ConcConst κ := by
  have ht : 0 < cAlpha κ / (6 * κ ^ 2) :=
    div_pos (cAlpha_pos (zero_lt_one.trans_le hκ)) (by positivity)
  rw [cor1ConcConst_def]; exact mul_pos centeredSropConcConst_pos (lt_min (sq_pos_of_pos ht) ht)

/-- Upper bound `cor1ConcConst κ < 1` for $\kappa \ge 1$. -/
theorem cor1ConcConst_lt_one {κ : ℝ} (hκ : 1 ≤ κ) : cor1ConcConst κ < 1 := by
  have hcs_lt : centeredSropConcConst < 1 := by
    rw [centeredSropConcConst_def, sropConcConst_def, sropSubGammaScaleConst_def]; norm_num
  have ht_lt : cAlpha κ / (6 * κ ^ 2) < 1 :=
    (div_lt_iff₀ (by positivity : 0 < 6 * κ ^ 2)).mpr (by nlinarith [cAlpha_lt_one hκ])
  have hmin_lt := (min_le_right ((cAlpha κ / (6 * κ ^ 2)) ^ 2) _).trans_lt ht_lt
  rw [cor1ConcConst_def]; nlinarith [centeredSropConcConst_pos, cor1ConcConst_pos hκ]

/-- **Concentration of $\boldsymbol{\mathcal{B}}$ in the $\ell_1$-Norm**:
under distinct conjugate-symmetric on-grid visibilities, 2-D DFT visibility
$\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_{K_0}, 1/2)$, and a unit-modulus SROP sketch with coordinate
$\psi_2$ norms bounded by $\kappa \ge 1$, any fixed $K_0$-sparse vector $\boldsymbol{f}$ satisfies
the two-sided $\ell_1$-concentration bound with failure probability strictly less than
$2 \exp(-c'(\kappa) M)$. -/
theorem measureReal_ileOp_l1_notMem_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ} (hM : 0 < M) (hN₁ : 0 < N₁)
    {L : ℝ} (hL : 0 < L) {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {κ : ℝ} (hκ : 1 ≤ κ) (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    {f : Fin N₁ × Fin N₁ → ℝ} (hf : Matrix.IsSparseVec K₀ f) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    P.real {ω | ¬ ((ϖ * cAlpha κ / (2 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ≤
        2 * ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f)} <
      2 * Real.exp (-cor1ConcConst κ * (M : ℝ)) := by
  let dc : Fin N₁ × Fin N₁ := (⟨0, hN₁⟩, ⟨0, hN₁⟩); let ϖ : ℝ := shannonScale L (N₁ * N₁)
  let V₀ : Finset (Fin N₁ × Fin N₁) := offDiagVisIndexSet lBar
  let J : Matrix (Fin Q) (Fin Q) ℂ := shapingOp dc lBar (dftMatrix2D N₁ *ᵥ fun i ↦ (f i : ℂ))
  have : Nonempty (Fin N₁ × Fin N₁) := ⟨dc⟩
  have hV₀_rpos : (0 : ℝ) < V₀.card := Nat.cast_pos.mpr (hrip.card_pos hK₀ (by norm_num))
  have hϖ_pos : 0 < ϖ := shannonScale_pos hL.ne' (Nat.mul_pos hN₁ hN₁)
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ; let t : ℝ := cAlpha κ / (6 * κ ^ 2)
  have hfrob : frobNorm (hollowPart J) =
      Real.sqrt (visibilitySampleNormSq (dftMatrix2D N₁) V₀ f) / Real.sqrt (N₁ * N₁ : ℝ) := by
    simpa [J, V₀, dc, Fintype.card_prod] using frobNorm_hollowPart_shapingOp_eq
      (by simp [Fintype.card_prod, hN₁]) hvis (dftMatrix2D N₁) f
  obtain ⟨hrip_lo, hrip_hi⟩ := (hasVisibilityRIP_iff.mp hrip).2.2 f hf
  have hfrob_lo : (Real.sqrt 2)⁻¹ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) *
      Matrix.vecL2Norm f ≤ frobNorm (hollowPart J) := by
    have hsq := Real.sqrt_le_sqrt (by linarith [(le_inv_mul_iff₀' hV₀_rpos).mp hrip_lo] :
      (V₀.card : ℝ) * ((1 / 2 : ℝ) * Matrix.vecL2NormSq f) ≤
        visibilitySampleNormSq (dftMatrix2D N₁) V₀ f)
    rw [Real.sqrt_mul hV₀_rpos.le, Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one,
      Real.sqrt_one, ← Matrix.vecL2Norm_def] at hsq
    rw [hfrob]; exact (div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg _)).trans_eq' (by ring)
  have hfrob_hi : frobNorm (hollowPart J) ≤
      Real.sqrt (3 / 2) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) *
        Matrix.vecL2Norm f := by
    have hsq := Real.sqrt_le_sqrt (by linarith [(inv_mul_le_iff₀' hV₀_rpos).mp hrip_hi] :
      visibilitySampleNormSq (dftMatrix2D N₁) V₀ f ≤
        (V₀.card : ℝ) * ((3 / 2 : ℝ) * Matrix.vecL2NormSq f))
    rw [Real.sqrt_mul hV₀_rpos.le, Real.sqrt_mul (by norm_num), ← Matrix.vecL2Norm_def] at hsq
    rw [hfrob]; exact (div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg _)).trans_eq (by ring)
  have h3t : 3 * t * κ ^ 2 = cAlpha κ / 2 := by dsimp [t]; field_simp [hκ_pos.ne']; ring
  have hc_high : (1 + 3 * t * κ ^ 2) * Real.sqrt (3 / 2) ≤ 2 := by
    have hsq32 : (3 / 2 : ℝ) * Real.sqrt (3 / 2) ≤ 2 := (sq_le_sq₀ (by positivity) zero_le_two).mp
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    exact (mul_le_mul_of_nonneg_right (by linarith [cAlpha_lt_one hκ]) (Real.sqrt_nonneg _)).trans
      hsq32
  have hsub : {ω | ¬ ((ϖ * cAlpha κ / (2 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ≤
        2 * ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f)} ⊆
      {ω | ¬ ((cAlpha κ - 3 * t * κ ^ 2) * frobNorm (hollowPart J) ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) ≤
        (1 + 3 * t * κ ^ 2) * frobNorm (hollowPart J))} := by
    intro ω hω ⟨hg_lo, hg_hi⟩; apply hω
    rw [show Matrix.vecL1Norm (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) =
        ϖ * Matrix.vecL1Norm (centeredSropOp (fun m q ↦ α m q ω) J) by
      rw [ileOp_def, Matrix.vecL1Norm_smul, abs_of_pos hϖ_pos]]
    have hvf_nn := Matrix.vecL2Norm_nonneg f; have hc_pos := cAlpha_pos hκ_pos
    refine ⟨?_, ?_⟩
    · rw [h3t] at hg_lo
      have := mul_le_mul_of_nonneg_left hfrob_lo (by positivity : 0 ≤ ϖ * (cAlpha κ / 2))
      have := mul_le_mul_of_nonneg_left hg_lo hϖ_pos.le
      linarith [show (ϖ * cAlpha κ / (2 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f =
        ϖ * (cAlpha κ / 2) * ((Real.sqrt 2)⁻¹ *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f) by ring]
    · have := mul_le_mul_of_nonneg_left hg_hi hϖ_pos.le
      have := mul_le_mul_of_nonneg_left hfrob_hi (by positivity : 0 ≤ ϖ * (1 + 3 * t * κ ^ 2))
      have := mul_le_mul_of_nonneg_right hc_high
        (by positivity : 0 ≤ ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) *
          Matrix.vecL2Norm f)
      linarith
  have hsrop := measureReal_centeredSropOp_l1_notMem_lt hM hα hκ hpsi2
    (isHermitian_shapingOp_dftMatrix2D hN₁ hcs f)
    (div_nonneg (cAlpha_pos hκ_pos).le (by positivity) : 0 ≤ t)
  exact (measureReal_mono hsub).trans_lt
    ((by rw [cor1ConcConst_def]; dsimp [t]; ring :
      -centeredSropConcConst * (M : ℝ) * min (t ^ 2) t = -cor1ConcConst κ * (M : ℝ)) ▸ hsrop)

/-- Unit-modulus $\kappa = 1$ specialization of $\ell_1$-concentration for `ileOp`, discharging
$\psi_2$-norm bounds automatically via `IsUnitModulusSketchDist.psi2ENorm_eq_one`. -/
theorem measureReal_ileOp_l1_notMem_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ} (hM : 0 < M) (hN₁ : 0 < N₁)
    {L : ℝ} (hL : 0 < L) {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {f : Fin N₁ × Fin N₁ → ℝ} (hf : Matrix.IsSparseVec K₀ f) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    P.real {ω | ¬ ((ϖ * cAlpha 1 / (2 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) f) ≤
        2 * ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm f)} <
      2 * Real.exp (-cor1ConcConst 1 * (M : ℝ)) :=
  measureReal_ileOp_l1_notMem_lt hM hN₁ hL hvis hcs hK₀ hrip hα le_rfl
    (fun m q ↦ by rw [hα.psi2ENorm_eq_one m q, ENNReal.ofReal_one]) hf

end ILEOpConcentration

/-! ### 5. Necessity of $\mathbb{E}[\alpha^2] = 0$ in Assumption A.6 (Rademacher Counterexample) -/

section RademacherCounterexample

/-- Sample space for i.i.d. real Rademacher sketching vectors $\alpha_{mq} \in \{\pm 1\}$. -/
abbrev rademacherSampleSpace (Q M : ℕ) : Type := Fin M × Fin Q → Bool

/-- Uniform Bernoulli probability measure on `Bool`. -/
noncomputable def rademacherCoordMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

lemma rademacherCoordMeasure_def :
    rademacherCoordMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `rademacherCoordMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureRademacherCoordMeasure :
    IsProbabilityMeasure rademacherCoordMeasure where
  measure_univ := by
    rw [rademacherCoordMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure for i.i.d. real Rademacher sketches. -/
noncomputable def rademacherMeasure (Q M : ℕ) : Measure (rademacherSampleSpace Q M) :=
  Measure.pi fun _ ↦ rademacherCoordMeasure

lemma rademacherMeasure_def (Q M : ℕ) :
    rademacherMeasure Q M = Measure.pi fun _ ↦ rademacherCoordMeasure := by rfl

/-- `rademacherMeasure Q M` is a probability measure for all $Q, M$. -/
instance instIsProbabilityMeasureRademacherMeasure (Q M : ℕ) :
    IsProbabilityMeasure (rademacherMeasure Q M) := by
  rw [rademacherMeasure_def]; infer_instance

/-- Real Rademacher value $\pm 1$ embedded into $\mathbb{C}$. -/
def rademacherVal (b : Bool) : ℂ := if b then 1 else -1

lemma rademacherVal_def (b : Bool) : rademacherVal b = if b then 1 else -1 := by rfl

@[simp] lemma norm_rademacherVal (b : Bool) : ‖rademacherVal b‖ = 1 := by
  cases b <;> simp [rademacherVal]

/-- Coordinatewise i.i.d. real Rademacher sketching family $\alpha_{mq}(\omega) \in \{\pm 1\}$. -/
def rademacherSketch (Q M : ℕ) (m : Fin M) (q : Fin Q) (ω : rademacherSampleSpace Q M) : ℂ :=
  rademacherVal (ω (m, q))

lemma rademacherSketch_def (Q M : ℕ) (m : Fin M) (q : Fin Q)
    (ω : rademacherSampleSpace Q M) :
    rademacherSketch Q M m q ω = rademacherVal (ω (m, q)) := by rfl

@[simp] lemma norm_rademacherSketch (Q M : ℕ) (m : Fin M) (q : Fin Q)
    (ω : rademacherSampleSpace Q M) : ‖rademacherSketch Q M m q ω‖ = 1 :=
  norm_rademacherVal (ω (m, q))

private lemma integral_rademacherCoordMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂rademacherCoordMeasure = (2 : ℝ)⁻¹ • (f false + f true) := by
  rw [rademacherCoordMeasure_def, integral_smul_measure, integral_fintype (.of_finite),
    Fintype.sum_bool, add_comm]
  simp [Measure.real]

/-- Rademacher sketches have i.i.d. coordinates across $(m, q)$. -/
theorem rademacherSketch_iIndepFun (Q M : ℕ) :
    iIndepFun (fun p : Fin M × Fin Q ↦ rademacherSketch Q M p.1 p.2) (rademacherMeasure Q M) := by
  rw [rademacherMeasure_def]
  exact iIndepFun_pi (X := fun _ : Fin M × Fin Q ↦ rademacherVal)
    fun _ ↦ (measurable_of_finite rademacherVal).aemeasurable

/-- Rademacher sketches have zero mean $\mathbb{E}[\alpha_{mq}] = 0$. -/
theorem integral_rademacherSketch_eq_zero (Q M : ℕ) (m : Fin M) (q : Fin Q) :
    ∫ ω, rademacherSketch Q M m q ω ∂(rademacherMeasure Q M) = 0 := by
  have hmp : MeasurePreserving (fun ω : rademacherSampleSpace Q M ↦ ω (m, q))
      (rademacherMeasure Q M) rademacherCoordMeasure := by
    rw [rademacherMeasure_def]
    exact measurePreserving_eval (fun _ : Fin M × Fin Q ↦ rademacherCoordMeasure) (m, q)
  have hmap := integral_map (measurable_pi_apply (m, q)).aemeasurable
    (measurable_of_finite rademacherVal).aestronglyMeasurable (μ := rademacherMeasure Q M)
  rw [hmp.map_eq] at hmap
  simp_rw [rademacherSketch_def]
  rw [← hmap, integral_rademacherCoordMeasure]; simp [rademacherVal]

/-- Rademacher sketches have non-vanishing pseudo-variance $\mathbb{E}[\alpha_{mq}^2] = 1 \ne 0$. -/
theorem integral_rademacherSketch_sq_eq_one (Q M : ℕ) (m : Fin M) (q : Fin Q) :
    ∫ ω, rademacherSketch Q M m q ω ^ 2 ∂(rademacherMeasure Q M) = 1 := by
  have hsq : (fun ω : rademacherSampleSpace Q M ↦ rademacherSketch Q M m q ω ^ 2) = fun _ ↦ 1 := by
    funext ω; simp only [rademacherSketch_def, rademacherVal]; cases ω (m, q) <;> norm_num
  rw [hsq, integral_const, probReal_univ, one_smul]

/-- **Necessity of $\mathbb{E}[\alpha^2] = 0$ in Assumption A.6**:
for every $M$ (and in particular every $M > 0$), real Rademacher sketching vectors
$\alpha_{mq} \in \{\pm 1\}$ satisfy all literally stated conditions of Assumption A.6
($\mathbb{E}[\alpha_{mq}] = 0$, $\|\alpha_{mq}\| = 1$, $\|\alpha_{mq}\|_{\psi_2} = 1$, i.i.d.)
together with on-grid visibility `HasVisibilityRIP (dftMatrix2D 3) V₀ 2 (1 / 2)` on
`planarThreeCorePos`, yet there exists a nonzero 2-sparse image $v_0 \in \Sigma_2$ with
`ileOp ... v₀ = 0` for EVERY realization $\omega$, so `HasRIPL2L1` at $K_0 = 2$ fails with
probability 1. -/
theorem exists_rademacher_ileOp_eq_zero_of_isSparseVec (M : ℕ) :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    let ϖ := shannonScale 1 9
    let V₀ := offDiagVisIndexSet (visGridIndex h3)
    iIndepFun (fun p : Fin M × Fin 3 ↦ rademacherSketch 3 M p.1 p.2) (rademacherMeasure 3 M) ∧
      (∀ m q, ∫ ω, rademacherSketch 3 M m q ω ∂(rademacherMeasure 3 M) = 0) ∧
      (∀ m q ω, ‖rademacherSketch 3 M m q ω‖ = 1) ∧
      (∀ m q, psi2ENorm (rademacherSketch 3 M m q) (rademacherMeasure 3 M) ≤ ENNReal.ofReal 1) ∧
      (∀ m q, ∫ ω, rademacherSketch 3 M m q ω ^ 2 ∂(rademacherMeasure 3 M) = 1) ∧
      HasVisibilityRIP (dftMatrix2D 3) V₀ 2 (1 / 2) ∧
      ∃ v₀ : Fin 3 × Fin 3 → ℝ, Matrix.IsSparseVec 2 v₀ ∧ v₀ ≠ 0 ∧
        (∀ ω, ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3)
          (fun m q ↦ rademacherSketch 3 M m q ω) v₀ = 0) ∧
        ∀ m₂ M₂ : ℝ, (rademacherMeasure 3 M).real {ω |
          HasRIPL2L1 (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3)
            (fun m q ↦ rademacherSketch 3 M m q ω)) 2 m₂ M₂} = 0 := by
  classical
  let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
  let ϖ := shannonScale 1 9
  let V₀ := offDiagVisIndexSet (visGridIndex h3)
  have hpsi2 (m : Fin M) (q : Fin 3) :
      psi2ENorm (rademacherSketch 3 M m q) (rademacherMeasure 3 M) ≤ ENNReal.ofReal 1 := by
    have hfun : rademacherSketch 3 M m q =
        rademacherVal ∘ fun ω : rademacherSampleSpace 3 M ↦ ω (m, q) :=
      funext fun ω ↦ rademacherSketch_def 3 M m q ω
    have hae : AEStronglyMeasurable (rademacherSketch 3 M m q) (rademacherMeasure 3 M) := by
      rw [hfun]
      exact ((measurable_of_finite rademacherVal).comp
        (measurable_pi_apply (m, q))).aestronglyMeasurable
    rw [psi2ENorm_eq_one_of_ae_norm_eq_one hae (.of_forall fun ω ↦ norm_rademacherSketch 3 M m q ω),
      ENNReal.ofReal_one]
  let v₀ : Fin 3 × Fin 3 → ℝ := Pi.single (1, 0) 1 - Pi.single (2, 0) 1
  have hv₀_sp : Matrix.IsSparseVec 2 v₀ := by
    refine ⟨{(1, 0), (2, 0)}, (Finset.card_le_two), fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [v₀, hi.1, hi.2]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h10 := congrFun h0 (1, 0)
    simp [v₀] at h10
  have hu_re (l : Fin 3 × Fin 3) : ((dftMatrix2D 3 *ᵥ fun i ↦ (v₀ i : ℂ)) l).re = 0 := by
    have hmul : (dftMatrix2D 3 *ᵥ fun i ↦ (v₀ i : ℂ)) l =
        dftMatrix2D 3 l (1, 0) - dftMatrix2D 3 l (2, 0) := by
      simp only [v₀, Matrix.mulVec, dotProduct, Pi.sub_apply]
      let p₁ : Fin 3 × Fin 3 → ℂ := Pi.single (1, 0) 1
      let p₂ : Fin 3 × Fin 3 → ℂ := Pi.single (2, 0) 1
      have hsub : (fun i : Fin 3 × Fin 3 ↦
            dftMatrix2D 3 l i * (((Pi.single (1, 0) (1 : ℝ) : Fin 3 × Fin 3 → ℝ) i -
              (Pi.single (2, 0) (1 : ℝ) : Fin 3 × Fin 3 → ℝ) i : ℝ) : ℂ)) =
          fun i ↦ dftMatrix2D 3 l i * p₁ i - dftMatrix2D 3 l i * p₂ i := by
        ext i; dsimp only [p₁, p₂]
        by_cases h1 : i = (1, 0) <;> by_cases h2 : i = (2, 0) <;> simp [h1, h2]
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_eq_single (1, 0)
        (fun b _ hb ↦ by simp [p₁, Pi.single_eq_of_ne hb]) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        Finset.sum_eq_single (2, 0)
        (fun b _ hb ↦ by simp [p₂, Pi.single_eq_of_ne hb]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [p₁, p₂]
    have hconj : dftMatrix2D 3 l (2, 0) = star (dftMatrix2D 3 l (1, 0)) := by
      have hsym1 : dftMatrix2D 3 l (2, 0) = dftMatrix2D 3 (2, 0) l := by
        rw [← Matrix.transpose_apply (dftMatrix2D 3) (2, 0) l, transpose_dftMatrix2D]
      have hsym2 : dftMatrix2D 3 l (1, 0) = dftMatrix2D 3 (1, 0) l := by
        rw [← Matrix.transpose_apply (dftMatrix2D 3) (1, 0) l, transpose_dftMatrix2D]
      have hc : dftConjIdx2D 3 (1, 0) = (2, 0) := by
        ext <;> simp [dftConjIdx2D_def, dftConjIdx1D_def]
      rw [hsym1, hsym2, star_dftMatrix2D_eq, hc]
    rw [hmul, hconj, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self]
  have hile_zero (ω : rademacherSampleSpace 3 M) :
      ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3)
        (fun m q ↦ rademacherSketch 3 M m q ω) v₀ = 0 := by
    let u := dftMatrix2D 3 *ᵥ fun i ↦ (v₀ i : ℂ)
    let J := shapingOp (0, 0) (visGridIndex h3) u
    have hJ_re (j k : Fin 3) : (J j k).re = 0 := by
      simp only [J, shapingOp_apply]; split_ifs <;> exact hu_re _
    have hsrop0 : sropOp (fun m q ↦ rademacherSketch 3 M m q ω) J = 0 := by
      ext m
      rw [sropOp_apply_eq_re_dotProduct, Pi.zero_apply]
      have him (q : Fin 3) : (rademacherSketch 3 M m q ω).im = 0 := by
        simp only [rademacherSketch_def, rademacherVal]; cases ω (m, q) <;> simp
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        him, neg_zero, hJ_re, zero_mul, mul_zero, sub_self]
    rw [ileOp_def, centeredSropOp_eq_centerVec_sropOp]
    change ϖ • centerVec (sropOp (fun m q ↦ rademacherSketch 3 M m q ω) J) = 0
    rw [hsrop0]
    have hc0 : centerVec (0 : Fin M → ℝ) = 0 := by ext m; simp
    rw [hc0, smul_zero]
  refine ⟨rademacherSketch_iIndepFun 3 M, integral_rademacherSketch_eq_zero 3 M,
    norm_rademacherSketch 3 M, hpsi2, integral_rademacherSketch_sq_eq_one 3 M,
    hasVisibilityRIP_planarThreeCorePos, v₀, hv₀_sp, hv₀_ne, hile_zero, fun m₂ M₂ ↦ ?_⟩
  have hset0 : {ω : rademacherSampleSpace 3 M |
      HasRIPL2L1 (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3)
        (fun m q ↦ rademacherSketch 3 M m q ω)) 2 m₂ M₂} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hrip
    have hlow := hrip.lower_bound hv₀_sp
    rw [hile_zero ω, Matrix.vecL1Norm_zero, mul_zero] at hlow
    have hv₀_pos : 0 < Matrix.vecL2Norm v₀ := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg v₀)
      (Ne.symm (mt Matrix.vecL2Norm_eq_zero_iff.mp hv₀_ne))
    have hmul_pos : 0 < m₂ * Matrix.vecL2Norm v₀ := mul_pos hrip.m_pos hv₀_pos
    linarith
  rw [hset0, measureReal_empty]

end RademacherCounterexample

end Papers.arxiv_2306_12698
