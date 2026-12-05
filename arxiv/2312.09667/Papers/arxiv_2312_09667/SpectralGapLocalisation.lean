module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2312_09667.ToeplitzEigenpairs
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Asymptotic Spectral Gap and Localised Interface Modes

Section 4 of arXiv:2312.09667v1 under standard Lean axioms: Floquet–Bloch dimer spectrum,
explicit bulk/gap intervals, finite periodic dimer eigenvalues and Hausdorff convergence,
Gershgorin enclosure and Chebyshev parameter regimes for `defectCapacitanceMatrix`, closed-form
eigenvector trichotomy, uniform interface localisation, and `README.md#formalization-notes`
counterexamples.
-/

public section
namespace Papers.arxiv_2312_09667
open Filter Matrix Polynomial Topology
open scoped BigOperators

/-! ## Floquet–Bloch Dimer Spectrum, Asymptotic Bulk, and Asymptotic Gap -/

private theorem blochRadicand_nonneg (β₁ β₂ θ : ℝ) :
    0 ≤ β₁ ^ 2 + 2 * β₁ * β₂ * Real.cos θ + β₂ ^ 2 := by
  have hid : β₁ ^ 2 + 2 * β₁ * β₂ * Real.cos θ + β₂ ^ 2 =
      (β₁ + β₂ * Real.cos θ) ^ 2 + (β₂ * Real.sin θ) ^ 2 := by
    linear_combination β₂ ^ 2 * (Real.cos_sq_add_sin_sq θ).symm
  rw [hid]; positivity

/-- Real spectral characterization of the `2 × 2` Floquet–Bloch dimer symbol at `θ`. -/
theorem mem_spectrum_blochDimerMatrix_iff (s₁ s₂ θ lam : ℝ) :
    (lam : ℂ) ∈ spectrum ℂ (blochDimerMatrix s₁ s₂ θ) ↔
      lam = alphaParam s₁ s₂ +
          Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2) ∨
        lam = alphaParam s₁ s₂ -
          Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp only [blochDimerMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
    zero_ne_one, smul_eq_mul, mul_one, mul_zero, zero_sub]
  have hexp_mul :
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_add : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * (Real.cos θ : ℂ) := by
    rw [mul_comm Complex.I (θ : ℂ), ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hdet_eq : ((lam : ℂ) - (alphaParam s₁ s₂ : ℂ)) * ((lam : ℂ) - (alphaParam s₁ s₂ : ℂ)) -
      -((beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        -((beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) =
      (((lam - alphaParam s₁ s₂) ^ 2 -
        (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination -(beta2 s₂ : ℂ) ^ 2 * hexp_mul - (beta1 s₁ : ℂ) * (beta2 s₂ : ℂ) * hexp_add
  set R := Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2)
  have hR2 := Real.sq_sqrt (blochRadicand_nonneg (beta1 s₁) (beta2 s₂) θ)
  rw [hdet_eq, Complex.ofReal_eq_zero, sub_eq_zero, ← hR2, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith),
    fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

private theorem blochSqrt_range {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    {t : ℝ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
      t = Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2)} =
    Set.Icc (s₁⁻¹ - s₂⁻¹) (s₁⁻¹ + s₂⁻¹) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hinv_lt : s₂⁻¹ < s₁⁻¹ := inv_strictAnti₀ hs₁ hs₁₂
  have hprod_pos : 0 < s₁⁻¹ * s₂⁻¹ := mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)
  ext t; change (∃ θ ∈ Set.Icc (-Real.pi) Real.pi, _) ↔ t ∈ Set.Icc (s₁⁻¹ - s₂⁻¹) (s₁⁻¹ + s₂⁻¹)
  constructor
  · rintro ⟨θ, -, rfl⟩; have hc := Real.cos_mem_Icc θ
    rw [show beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2 =
      s₁⁻¹ ^ 2 + 2 * (s₁⁻¹ * s₂⁻¹) * Real.cos θ + s₂⁻¹ ^ 2 by
        simp only [beta1_apply, beta2_apply]; ring]
    exact ⟨(Real.le_sqrt (by linarith) (by nlinarith [hc.1])).mpr (by nlinarith [hc.1]),
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hc.2]⟩⟩
  · rintro ⟨ht_lo, ht_hi⟩
    let c : ℝ := (t ^ 2 - s₁⁻¹ ^ 2 - s₂⁻¹ ^ 2) / (2 * (s₁⁻¹ * s₂⁻¹))
    have hc_lo : -1 ≤ c := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hc_hi : c ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    refine ⟨Real.arccos c, ⟨by linarith [Real.pi_pos, Real.arccos_nonneg c], Real.arccos_le_pi c⟩,
      ?_⟩
    rw [Real.cos_arccos hc_lo hc_hi, show beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * c +
      beta2 s₂ ^ 2 = t ^ 2 by
        simp only [beta1_apply, beta2_apply, c]
        have : 2 * (s₁⁻¹ * s₂⁻¹) ≠ 0 := by positivity
        field_simp; ring, Real.sqrt_sq (by linarith)]

/-- Explicit two-band union formula for the asymptotic spectral bulk `Σ` when `0 < s₁ < s₂`. -/
theorem asymptoticSpectralBulk_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    asymptoticSpectralBulk s₁ s₂ = Set.Icc 0 (2 / s₂) ∪ Set.Icc (2 / s₁) (2 / s₁ + 2 / s₂) := by
  have hrange := blochSqrt_range hs₁ hs₁₂
  ext lam; simp only [mem_asymptoticSpectralBulk_iff, mem_spectrum_blochDimerMatrix_iff,
    Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨θ, hθ, h⟩
    have ht : Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2) ∈
        Set.Icc (s₁⁻¹ - s₂⁻¹) (s₁⁻¹ + s₂⁻¹) := by rw [← hrange]; exact ⟨θ, hθ, rfl⟩
    simp only [Set.mem_Icc, alphaParam_apply, div_eq_mul_inv] at ht h ⊢
    rcases h with rfl | rfl <;> [exact Or.inr ⟨by linarith, by linarith⟩;
      exact Or.inl ⟨by linarith, by linarith⟩]
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · have ht : alphaParam s₁ s₂ - lam ∈ Set.Icc (s₁⁻¹ - s₂⁻¹) (s₁⁻¹ + s₂⁻¹) := by
        simp only [Set.mem_Icc, alphaParam_apply, div_eq_mul_inv] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      rw [← hrange] at ht; obtain ⟨θ, hθ, h⟩ := ht; exact ⟨θ, hθ, Or.inr (by linarith)⟩
    · have ht : lam - alphaParam s₁ s₂ ∈ Set.Icc (s₁⁻¹ - s₂⁻¹) (s₁⁻¹ + s₂⁻¹) := by
        simp only [Set.mem_Icc, alphaParam_apply, div_eq_mul_inv] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      rw [← hrange] at ht; obtain ⟨θ, hθ, h⟩ := ht; exact ⟨θ, hθ, Or.inl (by linarith)⟩

/-- Convex hull of the asymptotic spectral bulk for `0 < s₁ < s₂`. -/
theorem convexHull_asymptoticSpectralBulk_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    convexHull ℝ (asymptoticSpectralBulk s₁ s₂) = Set.Icc 0 (2 / s₁ + 2 / s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have h1 : 0 < 2 / s₂ := by positivity
  have h2 : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]
  let S := Set.Icc 0 (2 / s₂) ∪ Set.Icc (2 / s₁) (2 / s₁ + 2 / s₂)
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_Icc 0 (2 / s₁ + 2 / s₂))) fun x hx ↦ ?_
  · rintro y (⟨_, _⟩ | ⟨_, _⟩) <;> exact ⟨by linarith, by linarith⟩
  · have hseg := (convex_convexHull ℝ S).segment_subset
      (subset_convexHull ℝ S (Or.inl ⟨le_rfl, h1.le⟩))
      (subset_convexHull ℝ S (Or.inr ⟨by linarith, le_rfl⟩))
    rw [segment_eq_Icc (by positivity)] at hseg; exact hseg hx

/-- Explicit open interval `(2 / s₂, 2 / s₁)` for the asymptotic spectral gap `Γ`. -/
theorem asymptoticSpectralGap_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    asymptoticSpectralGap s₁ s₂ = Set.Ioo (2 / s₂) (2 / s₁) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have h1 : 0 < 2 / s₂ := by positivity
  have h2 : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  rw [asymptoticSpectralGap_def, convexHull_asymptoticSpectralBulk_eq hs₁ hs₁₂,
    asymptoticSpectralBulk_eq hs₁ hs₁₂]
  ext x; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ioo, not_or, not_and_or,
    not_le]
  exact ⟨fun ⟨⟨hx0, hxtop⟩, hL, hR⟩ ↦
      ⟨hL.resolve_left (not_lt.mpr hx0), hR.resolve_right (not_lt.mpr hxtop)⟩,
    fun ⟨hxL, hxR⟩ ↦ ⟨⟨by linarith, by linarith⟩, Or.inr hxL, Or.inl hxR⟩⟩

/-- Interior of the asymptotic spectral bulk `Σ` when `0 < s₁ < s₂`. -/
theorem interior_asymptoticSpectralBulk_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    interior (asymptoticSpectralBulk s₁ s₂) =
      Set.Ioo 0 (2 / s₂) ∪ Set.Ioo (2 / s₁) (2 / s₁ + 2 / s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have h2 : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal
    (fun _ hx ↦ hx.imp (fun h ↦ Set.Ioo_subset_Icc_self h) (fun h ↦ Set.Ioo_subset_Icc_self h))
    (isOpen_Ioo.union isOpen_Ioo))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ := min (ε / 2) ((2 / s₁ - 2 / s₂) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_gap : δ ≤ (2 / s₁ - 2 / s₂) / 2 := min_le_right _ _
  have hxL := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ]
    exact hδ_lt)
  have hxR := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ]; exact hδ_lt)
  rcases hball (Metric.mem_ball_self hε) with ⟨_, hx2⟩ | ⟨hx0, _⟩
  · exact Or.inl ⟨by linarith [(hxL.resolve_right fun h ↦ by linarith [h.1]).1],
      by linarith [(hxR.resolve_right fun h ↦ by linarith [h.1]).2]⟩
  · exact Or.inr ⟨by linarith [(hxL.resolve_left fun h ↦ by linarith [h.2]).1],
      by linarith [(hxR.resolve_left fun h ↦ by linarith [h.2]).2]⟩

/-- Frontier (topological boundary `∂Σ`) of the asymptotic spectral bulk when `0 < s₁ < s₂`. -/
theorem frontier_asymptoticSpectralBulk_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    frontier (asymptoticSpectralBulk s₁ s₂) = {0, 2 / s₂, 2 / s₁, 2 / s₁ + 2 / s₂} := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have h1 : 0 < 2 / s₂ := by positivity
  have h2 : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  have h3 : 2 / s₁ < 2 / s₁ + 2 / s₂ := by linarith
  have hclosed : IsClosed (asymptoticSpectralBulk s₁ s₂) := by
    rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]; exact isClosed_Icc.union isClosed_Icc
  rw [frontier, hclosed.closure_eq, interior_asymptoticSpectralBulk_eq hs₁ hs₁₂,
    asymptoticSpectralBulk_eq hs₁ hs₁₂]
  ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨hx0, hx1⟩ | ⟨hx0, hx1⟩, hnotL, hnotR⟩
    · exact (eq_or_lt_of_le hx0).elim (fun h ↦ Or.inl h.symm) fun hgt ↦
        (eq_or_lt_of_le hx1).elim (fun h ↦ Or.inr (Or.inl h)) fun hlt ↦ (hnotL ⟨hgt, hlt⟩).elim
    · exact (eq_or_lt_of_le hx0).elim (fun h ↦ Or.inr (Or.inr (Or.inl h.symm))) fun hgt ↦
        (eq_or_lt_of_le hx1).elim (fun h ↦ Or.inr (Or.inr (Or.inr h)))
          fun hlt ↦ (hnotR ⟨hgt, hlt⟩).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl ⟨le_rfl, h1.le⟩, fun h ↦ lt_irrefl 0 h.1, fun h ↦ by linarith [h.1]⟩
    · exact ⟨Or.inl ⟨h1.le, le_rfl⟩, fun h ↦ lt_irrefl _ h.2, fun h ↦ by linarith [h.1]⟩
    · exact ⟨Or.inr ⟨le_rfl, h3.le⟩, fun h ↦ by linarith [h.2], fun h ↦ lt_irrefl _ h.1⟩
    · exact ⟨Or.inr ⟨h3.le, le_rfl⟩, fun h ↦ by linarith [h.2], fun h ↦ lt_irrefl _ h.2⟩

/-! ## Spectrum and Hausdorff Convergence of Finite Periodic Dimer Chains -/

private theorem eval_U_nat_sub_one_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y = 0 ↔
      ∃ k ∈ Finset.Icc 1 (m - 1), y = Real.cos ((k : ℝ) * Real.pi / (m : ℝ)) := by
  have hm_cast : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [hm_cast, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℝ _ (by omega)),
    Polynomial.Chebyshev.roots_U_real (m - 1), Finset.mem_val, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hy⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩
  · rw [Finset.mem_range] at hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← hy, hm1]; push_cast; rfl
  · rw [Finset.mem_Icc] at hk; refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk.1
    rw [hk1, hm1, hy]

/-- Exact eigenvalues of the `2m × 2m` defectless periodic dimer capacitance matrix. -/
theorem periodicCapacitanceMatrix_eigenvalues {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (lam : ℝ) :
    lam ∈ spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂) ↔
      lam = 0 ∨ lam = 2 / s₁ ∨ ∃ k ∈ Finset.Icc 1 (m - 1),
        lam = alphaParam s₁ s₂ + Real.sqrt (beta1 s₁ ^ 2 +
            2 * beta1 s₁ * beta2 s₂ * Real.cos ((k : ℝ) * Real.pi / (m : ℝ)) + beta2 s₂ ^ 2) ∨
          lam = alphaParam s₁ s₂ - Real.sqrt (beta1 s₁ ^ 2 +
            2 * beta1 s₁ * beta2 s₂ * Real.cos ((k : ℝ) * Real.pi / (m : ℝ)) + beta2 s₂ ^ 2) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hβ₁ : beta1 s₁ ≠ 0 := by simp [beta1_apply, hs₁.ne']
  have hβ₂ : beta2 s₂ ≠ 0 := by simp [beta2_apply, hs₂.ne']
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    periodicCapacitanceMatrix_eq_evenTwoToeplitz hm s₁ s₂,
    eval_charpoly_evenTwoToeplitz hm (beta2 s₂) (beta2 s₂) (alphaParam s₁ s₂) hβ₁ hβ₂ lam]
  set α := alphaParam s₁ s₂; set β₁ := beta1 s₁; set β₂ := beta2 s₂; set y := yMap β₁ β₂ (lam - α)
  have hrec := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.U_eq ℝ (m : ℤ))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
  have hpow_m : (β₁ * β₂) ^ (m : ℤ) = (β₁ * β₂) ^ ((m : ℤ) - 1) * (β₁ * β₂) := by
    rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; congr 1; omega
  have hpow_m2 : β₂ * β₂ * β₁ ^ 2 * (β₁ * β₂) ^ ((m : ℤ) - 2) =
      (β₁ * β₂) ^ ((m : ℤ) - 1) * (β₁ * β₂) := by
    have hstep : (β₁ * β₂) ^ ((m : ℤ) - 1) = (β₁ * β₂) ^ ((m : ℤ) - 2) * (β₁ * β₂) := by
      rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; congr 1; omega
    rw [hstep]; ring
  have hy_quad : 2 * (β₁ * β₂) * y + ((β₂ + β₂) * (α - lam) + β₂ * β₂ + β₂ ^ 2) =
      lam * (lam - 2 / s₁) := by
    simp only [y, yMap_apply, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]
    have := hs₁.ne'; have := hs₂.ne'; field_simp; ring
  have hfactor : (β₁ * β₂) ^ (m : ℤ) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y +
      ((β₂ + β₂) * (α - lam) + β₂ * β₂ + β₂ ^ 2) *
        ((β₁ * β₂) ^ ((m : ℤ) - 1) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y) +
      β₂ * β₂ * β₁ ^ 2 *
        ((β₁ * β₂) ^ ((m : ℤ) - 2) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 2)).eval y) =
      (β₁ * β₂) ^ ((m : ℤ) - 1) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y *
        (lam * (lam - 2 / s₁)) := by
    linear_combination (β₁ * β₂) ^ ((m : ℤ) - 1) * (β₁ * β₂) * hrec +
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y * hpow_m +
      (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 2)).eval y * hpow_m2 +
      (β₁ * β₂) ^ ((m : ℤ) - 1) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y * hy_quad
  rw [hfactor, mul_assoc, mul_eq_zero, or_iff_right (zpow_ne_zero _ (mul_ne_zero hβ₁ hβ₂)),
    mul_eq_zero, mul_eq_zero, sub_eq_zero, eval_U_nat_sub_one_eq_zero_iff hm y]
  have hy_cos : ∀ θ : ℝ, y = Real.cos θ ↔
      lam = α + Real.sqrt (β₁ ^ 2 + 2 * β₁ * β₂ * Real.cos θ + β₂ ^ 2) ∨
        lam = α - Real.sqrt (β₁ ^ 2 + 2 * β₁ * β₂ * Real.cos θ + β₂ ^ 2) := fun θ ↦ by
    dsimp only [y]; rw [yMap_apply, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hβ₁) hβ₂)]
    set R := Real.sqrt (β₁ ^ 2 + 2 * β₁ * β₂ * Real.cos θ + β₂ ^ 2)
    have hR2 := Real.sq_sqrt (blochRadicand_nonneg β₁ β₂ θ)
    rw [show ((lam - α) ^ 2 - β₁ ^ 2 - β₂ ^ 2 = Real.cos θ * (2 * β₁ * β₂)) ↔
      (lam - α) ^ 2 = R ^ 2 by rw [hR2]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
      sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith),
      fun h ↦ h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩
  exact ⟨fun h ↦ h.elim (fun ⟨k, hk, hyk⟩ ↦ Or.inr (Or.inr ⟨k, hk, (hy_cos _).mp hyk⟩))
      (fun h' ↦ h'.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))),
    fun h ↦ h.elim (fun h0 ↦ Or.inr (Or.inl h0))
      (fun h' ↦ h'.elim (fun h2 ↦ Or.inr (Or.inr h2))
        (fun ⟨k, hk, hlam⟩ ↦ Or.inl ⟨k, hk, (hy_cos _).mpr hlam⟩))⟩

/-- Every eigenvalue of the finite periodic dimer capacitance matrix lies in `Σ`. -/
theorem spectrum_periodicCapacitanceMatrix_subset_bulk {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂) ⊆ asymptoticSpectralBulk s₁ s₂ := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂; intro lam hlam
  rcases (periodicCapacitanceMatrix_eigenvalues hm hs₁ hs₁₂ lam).mp hlam with
    rfl | rfl | ⟨k, hk, hlam⟩
  · rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]; exact Or.inl ⟨le_rfl, by positivity⟩
  · rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]
    exact Or.inr ⟨le_rfl, by linarith [show 0 < 2 / s₂ by positivity]⟩
  · rw [mem_asymptoticSpectralBulk_iff]; rw [Finset.mem_Icc] at hk
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    exact ⟨(k : ℝ) * Real.pi / (m : ℝ),
      ⟨by linarith [Real.pi_pos, show 0 ≤ (k : ℝ) * Real.pi / (m : ℝ) by positivity],
        (div_le_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩,
      (mem_spectrum_blochDimerMatrix_iff s₁ s₂ _ lam).mpr hlam⟩

private theorem blochSqrt_lipschitz {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (θ₁ θ₂ : ℝ) :
    |Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ₁ + beta2 s₂ ^ 2) -
      Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ₂ + beta2 s₂ ^ 2)| ≤
      ((s₁⁻¹ * s₂⁻¹) / (s₁⁻¹ - s₂⁻¹)) * |θ₁ - θ₂| := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hδ_pos : 0 < s₁⁻¹ - s₂⁻¹ := sub_pos.mpr (inv_strictAnti₀ hs₁ hs₁₂)
  set R₁ := Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ₁ + beta2 s₂ ^ 2)
  set R₂ := Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ₂ + beta2 s₂ ^ 2)
  have hR_lo : ∀ θ : ℝ, s₁⁻¹ - s₂⁻¹ ≤
      Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2) := fun θ ↦
    (Real.le_sqrt hδ_pos.le (blochRadicand_nonneg _ _ _)).mpr (by
      simp only [beta1_apply, beta2_apply]
      have : 0 < s₁⁻¹ * s₂⁻¹ := mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)
      nlinarith [(Real.cos_mem_Icc θ).1])
  have hsum_ge : 2 * (s₁⁻¹ - s₂⁻¹) ≤ R₁ + R₂ := by linarith [hR_lo θ₁, hR_lo θ₂]
  have hdiff_sq : R₁ ^ 2 - R₂ ^ 2 = 2 * (s₁⁻¹ * s₂⁻¹) * (Real.cos θ₁ - Real.cos θ₂) := by
    rw [Real.sq_sqrt (blochRadicand_nonneg _ _ _), Real.sq_sqrt (blochRadicand_nonneg _ _ _)]
    simp only [beta1_apply, beta2_apply]; ring
  have h1 : |R₁ - R₂| * (2 * (s₁⁻¹ - s₂⁻¹)) ≤ 2 * (s₁⁻¹ * s₂⁻¹) * |θ₁ - θ₂| := calc
    |R₁ - R₂| * (2 * (s₁⁻¹ - s₂⁻¹)) ≤ |R₁ - R₂| * (R₁ + R₂) :=
      mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    _ = |R₁ ^ 2 - R₂ ^ 2| := by rw [← abs_of_pos (by linarith : 0 < R₁ + R₂), ← abs_mul]; ring_nf
    _ = 2 * (s₁⁻¹ * s₂⁻¹) * |Real.cos θ₁ - Real.cos θ₂| := by
      rw [hdiff_sq, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * (s₁⁻¹ * s₂⁻¹) * |θ₁ - θ₂| :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ₁ θ₂) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith

private theorem hausdorffDist_periodicCapacitanceMatrix_le {m : ℕ} (hm : 2 ≤ m) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    Metric.hausdorffDist (spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂))
      (asymptoticSpectralBulk s₁ s₂) ≤ ((s₁⁻¹ * s₂⁻¹) / (s₁⁻¹ - s₂⁻¹)) * (Real.pi / (m : ℝ)) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hδ_pos : 0 < s₁⁻¹ - s₂⁻¹ := sub_pos.mpr (inv_strictAnti₀ hs₁ hs₁₂)
  have hm_pos : (0 : ℝ) < m := by positivity
  set L := (s₁⁻¹ * s₂⁻¹) / (s₁⁻¹ - s₂⁻¹)
  have hL_pos : 0 < L := div_pos (mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)) hδ_pos
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (fun x hx ↦ ⟨x, spectrum_periodicCapacitanceMatrix_subset_bulk (by omega) hs₁ hs₁₂ hx,
      by rw [dist_self]; positivity⟩) fun y hy ↦ ?_
  obtain ⟨θ₀, hθ₀, hy_spec⟩ := (mem_asymptoticSpectralBulk_iff _ _ _).mp hy
  rw [mem_spectrum_blochDimerMatrix_iff] at hy_spec
  let θ := |θ₀|; have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ₀, abs_le.mpr hθ₀⟩
  have hcos_abs : Real.cos θ = Real.cos θ₀ := by
    dsimp only [θ]; rcases le_or_gt 0 θ₀ with h | h <;>
      [rw [abs_of_nonneg h]; rw [abs_of_neg h, Real.cos_neg]]
  rw [← hcos_abs] at hy_spec
  obtain ⟨k, hk1, hkm, hk_dist⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧
      |θ - (k : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (m : ℝ) := by
    by_cases hsmall : θ ≤ Real.pi / (m : ℝ)
    · refine ⟨1, le_rfl, by omega, ?_⟩
      rw [Nat.cast_one, one_mul, abs_of_nonpos (by linarith)]; linarith [hθ_mem.1]
    · by_cases hbig : ((m - 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) ≤ θ
      · refine ⟨m - 1, by omega, le_rfl, ?_⟩; rw [abs_of_nonneg (by linarith)]
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega)
        have htop : ((m - 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) = Real.pi := by
          rw [← add_div, show ((m - 1 : ℕ) : ℝ) * Real.pi + Real.pi =
            (((m - 1 : ℕ) : ℝ) + 1) * Real.pi by ring, hm1, mul_div_cancel_left₀ _ hm_pos.ne']
        linarith [hθ_mem.2]
      · push Not at hsmall hbig; let k := ⌊θ * (m : ℝ) / Real.pi⌋₊
        have hgt1 : 1 < θ * (m : ℝ) / Real.pi :=
          (one_lt_div Real.pi_pos).mpr ((div_lt_iff₀ hm_pos).mp hsmall)
        have hlt_m1 : θ * (m : ℝ) / Real.pi < ((m - 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ Real.pi_pos]; linarith [(lt_div_iff₀ hm_pos).mp hbig]
        refine ⟨k, Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hgt1.le).ne',
          ((Nat.floor_lt (by positivity)).mpr hlt_m1).le, ?_⟩
        have h1 : (k : ℝ) * Real.pi / (m : ℝ) ≤ θ :=
          (div_le_iff₀ hm_pos).mpr ((le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity)))
        have h2 : θ < ((k : ℝ) + 1) * Real.pi / (m : ℝ) :=
          (lt_div_iff₀ hm_pos).mpr ((div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one _))
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        have : ((k : ℝ) + 1) * Real.pi / (m : ℝ) =
            (k : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
        linarith
  set R := Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θ + beta2 s₂ ^ 2)
  set θk := (k : ℝ) * Real.pi / (m : ℝ)
  set Rk := Real.sqrt (beta1 s₁ ^ 2 + 2 * beta1 s₁ * beta2 s₂ * Real.cos θk + beta2 s₂ ^ 2)
  have hk_icc : k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hk1, hkm⟩
  have hRRk : |R - Rk| ≤ L * (Real.pi / (m : ℝ)) :=
    (blochSqrt_lipschitz hs₁ hs₁₂ θ θk).trans (mul_le_mul_of_nonneg_left hk_dist hL_pos.le)
  rcases hy_spec with rfl | rfl
  · refine ⟨alphaParam s₁ s₂ + Rk,
      (periodicCapacitanceMatrix_eigenvalues (by omega) hs₁ hs₁₂ _).mpr
        (Or.inr (Or.inr ⟨k, hk_icc, Or.inl rfl⟩)), ?_⟩
    rwa [Real.dist_eq, add_sub_add_left_eq_sub]
  · refine ⟨alphaParam s₁ s₂ - Rk,
      (periodicCapacitanceMatrix_eigenvalues (by omega) hs₁ hs₁₂ _).mpr
        (Or.inr (Or.inr ⟨k, hk_icc, Or.inr rfl⟩)), ?_⟩
    rwa [Real.dist_eq, show alphaParam s₁ s₂ - R - (alphaParam s₁ s₂ - Rk) = -(R - Rk) by ring,
      abs_neg]

/-- The finite periodic dimer spectra converge in Hausdorff distance to `Σ` as `m → ∞`. -/
theorem hausdorffDist_periodicCapacitanceMatrix_tendsto_zero {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    Tendsto (fun m : ℕ ↦ Metric.hausdorffDist (spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂))
      (asymptoticSpectralBulk s₁ s₂)) atTop (nhds 0) := by
  set C := ((s₁⁻¹ * s₂⁻¹) / (s₁⁻¹ - s₂⁻¹)) * Real.pi
  have hupper : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul C (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  simpa [C, mul_div_assoc] using hausdorffDist_periodicCapacitanceMatrix_le hm hs₁ hs₁₂

/-- The closure of the union of finite periodic dimer spectra over `m ≥ 1` equals `Σ`. -/
theorem closure_iUnion_spectrum_periodicCapacitanceMatrix_eq {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    closure (⋃ (m : ℕ) (_ : 1 ≤ m), spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂)) =
      Set.Icc 0 (2 / s₂) ∪ Set.Icc (2 / s₁) (2 / s₁ + 2 / s₂) := by
  rw [← asymptoticSpectralBulk_eq hs₁ hs₁₂]
  have hclosed : IsClosed (asymptoticSpectralBulk s₁ s₂) := by
    rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]; exact isClosed_Icc.union isClosed_Icc
  have hbnd_B : Bornology.IsBounded (asymptoticSpectralBulk s₁ s₂) := by
    rw [asymptoticSpectralBulk_eq hs₁ hs₁₂]
    exact (Metric.isBounded_Icc 0 (2 / s₂)).union
      (Metric.isBounded_Icc (2 / s₁) (2 / s₁ + 2 / s₂))
  refine Set.Subset.antisymm (closure_minimal (Set.iUnion₂_subset fun m hm ↦
    spectrum_periodicCapacitanceMatrix_subset_bulk hm hs₁ hs₁₂) hclosed) fun y hy ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((hausdorffDist_periodicCapacitanceMatrix_tendsto_zero hs₁ hs₁₂).eventually (gt_mem_nhds hε))
  let m := max M 1; have hm1 : 1 ≤ m := le_max_right M 1
  have hne_S : (spectrum ℝ (periodicCapacitanceMatrix m s₁ s₂)).Nonempty :=
    ⟨0, (periodicCapacitanceMatrix_eigenvalues hm1 hs₁ hs₁₂ 0).mpr (Or.inl rfl)⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_S ⟨y, hy⟩
    (hbnd_B.subset (spectrum_periodicCapacitanceMatrix_subset_bulk hm1 hs₁ hs₁₂)) hbnd_B
  obtain ⟨x, hx, hdist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' hy (hM m (le_max_left M 1)) hfin
  exact ⟨x, Set.mem_iUnion₂.mpr ⟨m, hm1, hx⟩, by rwa [dist_comm]⟩

/-! ## Gershgorin Spectral Enclosure and Chebyshev Parameter Regimes -/

private theorem offDiagRowSum_capacitanceMatrix_eq_diag {N : ℕ} {s : Fin (N - 1) → ℝ}
    (hs : ∀ e, 0 < s e) (i : Fin N) :
    (capacitanceMatrix s).offDiagRowSum i = capacitanceMatrix s i i := by
  classical
  have hrow : ∑ j : Fin N, capacitanceMatrix s i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (capacitanceMatrix_mulVec_one s) i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow; rw [Matrix.offDiagRowSum_def]
  have hoff : ∀ j ∈ Finset.univ.erase i,
      ‖capacitanceMatrix s i j‖ = -capacitanceMatrix s i j := fun j hj ↦ by
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hle : capacitanceMatrix s i j ≤ 0 := by
      simp only [capacitanceMatrix_apply, hne, ↓reduceIte]
      split_ifs <;> [exact neg_nonpos.mpr (inv_nonneg.mpr (hs _).le);
        exact neg_nonpos.mpr (inv_nonneg.mpr (hs _).le); exact le_rfl]
    rw [Real.norm_eq_abs, abs_of_nonpos hle]
  rw [Finset.sum_congr rfl hoff, Finset.sum_neg_distrib]; linarith

/-- Gershgorin spectral enclosure for a general capacitance matrix with positive spacings. -/
theorem spectrum_capacitanceMatrix_subset_iUnion_Icc {N : ℕ} {s : Fin (N - 1) → ℝ}
    (hs : ∀ e, 0 < s e) :
    spectrum ℝ (capacitanceMatrix s) ⊆ ⋃ i : Fin N, Set.Icc 0 (2 * capacitanceMatrix s i i) := by
  intro lam hlam
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (Matrix.spectrum_subset_iUnion_gershgorinDisc (capacitanceMatrix s) hlam)
  rw [Matrix.mem_gershgorinDisc_iff, offDiagRowSum_capacitanceMatrix_eq_diag hs i,
    Real.norm_eq_abs, abs_le] at hi
  exact Set.mem_iUnion.mpr ⟨i, ⟨by linarith, by linarith⟩⟩

/-- Every eigenvalue of `defectCapacitanceMatrix m s₁ s₂` lies in `[0, 2 / s₁ + 2 / s₂]`. -/
theorem spectrum_defectCapacitanceMatrix_subset_Icc (m : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) ⊆ Set.Icc 0 (2 / s₁ + 2 / s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hinv_lt : s₂⁻¹ < s₁⁻¹ := inv_strictAnti₀ hs₁ hs₁₂
  intro lam hlam; rw [defectCapacitanceMatrix_def] at hlam
  obtain ⟨i, hlo, hhi⟩ := Set.mem_iUnion.mp
    (spectrum_capacitanceMatrix_subset_iUnion_Icc (defectDimerSpacings_pos hs₁ hs₂) hlam)
  refine ⟨hlo, hhi.trans ?_⟩; rw [capacitanceMatrix_diag, div_eq_mul_inv, div_eq_mul_inv]
  have h_each : ∀ e : Fin (4 * m), (defectDimerSpacings m s₁ s₂ e)⁻¹ ≤ s₁⁻¹ := fun e ↦ by
    simp only [defectDimerSpacings_apply]; split_ifs <;> linarith
  by_cases h1 : 0 < i.1
  · by_cases h2 : i.1 < 4 * m + 1 - 1
    · simp only [h1, h2, ↓reduceDIte]
      have hpair : (defectDimerSpacings m s₁ s₂ ⟨i.1 - 1, by omega⟩)⁻¹ +
          (defectDimerSpacings m s₁ s₂ ⟨i.1, h2⟩)⁻¹ ≤ s₁⁻¹ + s₂⁻¹ := by
        by_cases hmid : i.1 = 2 * m
        · have hL : defectDimerSpacings m s₁ s₂ ⟨i.1 - 1, by omega⟩ = s₂ := by
            simp [defectDimerSpacings_apply, show i.1 - 1 < 2 * m by omega,
              show ¬ Even (i.1 - 1) by rw [hmid, Nat.even_iff]; omega]
          have hR : defectDimerSpacings m s₁ s₂ ⟨i.1, h2⟩ = s₂ := by
            simp [defectDimerSpacings_apply, show ¬ (i.1 < 2 * m) by omega,
              show Even i.1 from ⟨m, by omega⟩]
          rw [hL, hR]; linarith
        · have hpar : Even (i.1 - 1) ↔ ¬ Even i.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
          have hiff : i.1 - 1 < 2 * m ↔ i.1 < 2 * m := by omega
          by_cases hlt : i.1 < 2 * m <;> by_cases he : Even i.1 <;>
            simp [defectDimerSpacings_apply, hiff, hlt, he, hpar] <;> linarith
      linarith
    · simp only [h1, h2, ↓reduceDIte, add_zero]
      linarith [h_each ⟨i.1 - 1, by omega⟩, inv_pos.mpr hs₂]
  · simp only [h1, ↓reduceDIte, zero_add]
    split_ifs with h2 <;>
      [linarith [h_each ⟨i.1, h2⟩, inv_pos.mpr hs₂]; linarith [inv_pos.mpr hs₁, inv_pos.mpr hs₂]]

private theorem yMap_add_one_defect {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (lam : ℝ) :
    yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) + 1 =
      (lam - 2 / s₂) * (lam - 2 / s₁) / (2 * s₁⁻¹ * s₂⁻¹) := by
  have := hs₁.ne'; have := hs₂.ne'
  simp only [yMap_apply, beta1_apply, beta2_apply, alphaParam_apply]; field_simp; ring

private theorem yMap_sub_one_defect {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (lam : ℝ) :
    yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) - 1 =
      lam * (lam - (2 / s₁ + 2 / s₂)) / (2 * s₁⁻¹ * s₂⁻¹) := by
  have := hs₁.ne'; have := hs₂.ne'
  simp only [yMap_apply, beta1_apply, beta2_apply, alphaParam_apply]; field_simp; ring

/-- On `[0, 2 / s₁ + 2 / s₂]`, the Chebyshev argument `μ = y(lam - α)` never exceeds `1`. -/
theorem yMap_defect_le_one {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hlam : lam ∈ Set.Icc 0 (2 / s₁ + 2 / s₂)) :
    yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) ≤ 1 := by
  have hsub := yMap_sub_one_defect hs₁ hs₂ lam
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hlam.1 (sub_nonpos.mpr hlam.2))
    (by positivity : 0 ≤ 2 * s₁⁻¹ * s₂⁻¹)]

/-- On `[0, 2 / s₁ + 2 / s₂]`, `1 < μ ^ 2 ↔ μ < -1 ↔ lam ∈ asymptoticSpectralGap s₁ s₂`. -/
theorem yMap_defect_gap_iff {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hlam : lam ∈ Set.Icc 0 (2 / s₁ + 2 / s₂)) :
    let μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
    (1 < μ ^ 2 ↔ μ < -1) ∧ (μ < -1 ↔ lam ∈ asymptoticSpectralGap s₁ s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂; dsimp only
  set μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
  have hle1 : μ ≤ 1 := yMap_defect_le_one hs₁ hs₂ hlam
  refine ⟨⟨fun h ↦ by by_contra hge; push Not at hge; nlinarith, fun h ↦ by nlinarith⟩, ?_⟩
  rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
  have hadd := yMap_add_one_defect hs₁ hs₂ lam
  have hden_pos : 0 < 2 * s₁⁻¹ * s₂⁻¹ := by positivity
  have hgap_ord : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  refine ⟨fun hlt ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hprod_neg : (lam - 2 / s₂) * (lam - 2 / s₁) < 0 := by
      have hdiv : (lam - 2 / s₂) * (lam - 2 / s₁) / (2 * s₁⁻¹ * s₂⁻¹) < 0 := by linarith
      nlinarith [div_mul_cancel₀ ((lam - 2 / s₂) * (lam - 2 / s₁)) hden_pos.ne']
    exact (mul_neg_iff.mp hprod_neg).elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
      fun ⟨h1, h2⟩ ↦ by exfalso; linarith
  · linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < lam - 2 / s₂)
      (by linarith : lam - 2 / s₁ < 0)) hden_pos]

/-- On `[0, 2 / s₁ + 2 / s₂]`, `μ ^ 2 = 1 ↔ lam ∈ frontier Σ` and
`μ ^ 2 < 1 ↔ lam ∈ interior Σ`. -/
theorem yMap_defect_bulk_frontier_and_interior_iff {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (hlam : lam ∈ Set.Icc 0 (2 / s₁ + 2 / s₂)) :
    let μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
    (μ ^ 2 = 1 ↔ lam ∈ frontier (asymptoticSpectralBulk s₁ s₂)) ∧
      (μ ^ 2 < 1 ↔ lam ∈ interior (asymptoticSpectralBulk s₁ s₂)) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have h1 : 0 < 2 / s₂ := by positivity
  have h2 : 2 / s₂ < 2 / s₁ := by
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (inv_strictAnti₀ hs₁ hs₁₂) zero_lt_two
  dsimp only; set μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
  have hden_nz : 2 * s₁⁻¹ * s₂⁻¹ ≠ 0 := by positivity
  have hadd := yMap_add_one_defect hs₁ hs₂ lam; have hsub := yMap_sub_one_defect hs₁ hs₂ lam
  have h_eq1 : μ ^ 2 = 1 ↔ lam ∈ frontier (asymptoticSpectralBulk s₁ s₂) := by
    rw [frontier_asymptoticSpectralBulk_eq hs₁ hs₁₂, sq_eq_one_iff]
    have hm1 : μ = 1 ↔ lam = 0 ∨ lam = 2 / s₁ + 2 / s₂ := by
      rw [show μ = 1 ↔ μ - 1 = 0 from ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, hsub,
        div_eq_zero_iff, or_iff_left hden_nz, mul_eq_zero, sub_eq_zero]
    have hneg1 : μ = -1 ↔ lam = 2 / s₂ ∨ lam = 2 / s₁ := by
      rw [show μ = -1 ↔ μ + 1 = 0 from ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, hadd,
        div_eq_zero_iff, or_iff_left hden_nz, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rw [hm1, hneg1]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨h_eq1, ?_⟩
  have hgap := (yMap_defect_gap_iff hs₁ hs₁₂ hlam).1.trans (yMap_defect_gap_iff hs₁ hs₁₂ hlam).2
  rw [asymptoticSpectralGap_eq hs₁ hs₁₂] at hgap; rw [interior_asymptoticSpectralBulk_eq hs₁ hs₁₂]
  refine ⟨fun hlt1 ↦ ?_, fun hint ↦ ?_⟩
  · have hnot_eq : lam ∉ ({0, 2 / s₂, 2 / s₁, 2 / s₁ + 2 / s₂} : Set ℝ) := by
      rw [← frontier_asymptoticSpectralBulk_eq hs₁ hs₁₂]; exact fun h ↦ hlt1.ne (h_eq1.mpr h)
    have hnot_gap : lam ∉ Set.Ioo (2 / s₂) (2 / s₁) := fun h ↦ not_lt_of_gt hlt1 (hgap.mpr h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_eq
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot_gap
    exact hnot_gap.elim (fun hle_L ↦ Or.inl ⟨lt_of_le_of_ne hlam.1 (Ne.symm hnot_eq.1),
        lt_of_le_of_ne hle_L hnot_eq.2.1⟩)
      fun hge_R ↦ Or.inr ⟨lt_of_le_of_ne hge_R (Ne.symm hnot_eq.2.2.1),
        lt_of_le_of_ne hlam.2 hnot_eq.2.2.2⟩
  · by_contra hge1; push Not at hge1; rcases eq_or_lt_of_le hge1 with heq | hgt
    · have hf := h_eq1.mp heq.symm; rw [frontier_asymptoticSpectralBulk_eq hs₁ hs₁₂] at hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> rcases hint with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have hg := hgap.mp hgt; rcases hint with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hg.1, hg.2]

/-! ## Closed-Form Eigenvector Trichotomy and Exponential Interface Localisation -/

/-- Canonical `m`-independent initial value `c₁` of the even-index sublattice recurrence. -/
noncomputable def evenProfileInitC1 (s₁ s₂ lam : ℝ) : ℝ := alphaParam s₁ s₂ - lam
/-- Canonical `m`-independent initial value `c₂` of the even-index sublattice recurrence. -/
noncomputable def evenProfileInitC2 (s₁ s₂ lam : ℝ) : ℝ :=
  qHat (alphaParam s₁ s₂ + beta2 s₂ - lam) (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) 1
    (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂))
/-- Canonical `m`-independent initial value `d₁` of the odd-index sublattice recurrence. -/
noncomputable def oddProfileInitC1 (s₁ s₂ lam : ℝ) : ℝ :=
  -((alphaParam s₁ s₂ - lam) / beta1 s₁) * (alphaParam s₁ s₂ + beta2 s₂ - lam)
/-- Canonical `m`-independent initial value `d₂` of the odd-index sublattice recurrence. -/
noncomputable def oddProfileInitC2 (s₁ s₂ lam : ℝ) : ℝ :=
  -((alphaParam s₁ s₂ - lam) / beta1 s₁) * pHat (alphaParam s₁ s₂ + beta2 s₂ - lam)
    (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) 1
    (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂))

theorem evenProfileInitC1_def (s₁ s₂ : ℝ) :
    evenProfileInitC1 s₁ s₂ = fun lam ↦ alphaParam s₁ s₂ - lam := by rfl
theorem evenProfileInitC2_def (s₁ s₂ : ℝ) :
    evenProfileInitC2 s₁ s₂ = fun lam ↦ qHat (alphaParam s₁ s₂ + beta2 s₂ - lam)
      (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) 1
      (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)) := by rfl
theorem oddProfileInitC1_def (s₁ s₂ : ℝ) :
    oddProfileInitC1 s₁ s₂ = fun lam ↦
      -((alphaParam s₁ s₂ - lam) / beta1 s₁) * (alphaParam s₁ s₂ + beta2 s₂ - lam) := by rfl
theorem oddProfileInitC2_def (s₁ s₂ : ℝ) :
    oddProfileInitC2 s₁ s₂ = fun lam ↦ -((alphaParam s₁ s₂ - lam) / beta1 s₁) *
      pHat (alphaParam s₁ s₂ + beta2 s₂ - lam) (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) 1
        (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)) := by rfl

@[simp] theorem evenProfileInitC1_apply (s₁ s₂ lam : ℝ) :
    evenProfileInitC1 s₁ s₂ lam = alphaParam s₁ s₂ - lam := by rfl
@[simp] theorem evenProfileInitC2_apply (s₁ s₂ lam : ℝ) :
    evenProfileInitC2 s₁ s₂ lam =
      qHat (alphaParam s₁ s₂ + beta2 s₂ - lam) (alphaParam s₁ s₂ - lam)
        (beta2 s₂ / beta1 s₁) 1 (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)) := by rfl
@[simp] theorem oddProfileInitC1_apply (s₁ s₂ lam : ℝ) :
    oddProfileInitC1 s₁ s₂ lam =
      -((alphaParam s₁ s₂ - lam) / beta1 s₁) * (alphaParam s₁ s₂ + beta2 s₂ - lam) := by rfl
@[simp] theorem oddProfileInitC2_apply (s₁ s₂ lam : ℝ) :
    oddProfileInitC2 s₁ s₂ lam = -((alphaParam s₁ s₂ - lam) / beta1 s₁) *
      pHat (alphaParam s₁ s₂ + beta2 s₂ - lam) (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) 1
        (yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)) := by rfl

private theorem twoTermRec_hyperbolic {u : ℕ → ℝ} {μ r : ℝ}
    (hrec : ∀ k, u (k + 2) = 2 * μ * u (k + 1) - u k)
    (hr_eq : r ^ 2 - 2 * μ * r + 1 = 0) (hr_nz : r ≠ 0) (hr2_ne : r ^ 2 - 1 ≠ 0) (M j : ℕ)
    (hj : j ≤ M) :
    u (M - j) = (r ^ (1 - (M : ℤ)) * (u 0 * r - u 1) / (r ^ 2 - 1)) * r ^ (j : ℤ) +
      (r ^ (M : ℤ) * (u 1 * r - u 0) / (r ^ 2 - 1)) * r ^ (-(j : ℤ)) := by
  let α₀ := (u 1 * r - u 0) / (r ^ 2 - 1); let β₀ := r * (u 0 * r - u 1) / (r ^ 2 - 1)
  have hclosed : ∀ k : ℕ, u k = α₀ * r ^ (k : ℤ) + β₀ * r ^ (-(k : ℤ)) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | n
      · simp only [Nat.cast_zero, zpow_zero, neg_zero, mul_one, α₀, β₀]; field_simp; ring
      · rw [zero_add]
        simp only [Nat.cast_one, zpow_one, _root_.zpow_neg, α₀, β₀]; field_simp; ring
      · rw [hrec n, ih (n + 1) (by omega), ih n (by omega),
          show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
          show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, zpow_add_one₀ hr_nz,
          show r ^ ((n : ℤ) + 2) = r ^ (n : ℤ) * r ^ 2 by simpa using zpow_add₀ hr_nz (n : ℤ) 2,
          show r ^ (-((n : ℤ) + 1)) = r ^ (-(n : ℤ)) * r⁻¹ by
            rw [neg_add, zpow_add₀ hr_nz, _root_.zpow_neg_one],
          show r ^ (-((n : ℤ) + 2)) = r ^ (-(n : ℤ)) * (r⁻¹) ^ 2 by
            rw [neg_add, zpow_add₀ hr_nz]; simp [_root_.zpow_neg, inv_pow]]
        have hr_inv : 2 * μ * r⁻¹ - 1 = (r⁻¹) ^ 2 := by field_simp; linarith [hr_eq]
        linear_combination -α₀ * r ^ (n : ℤ) * hr_eq + β₀ * r ^ (-(n : ℤ)) * hr_inv
  rw [hclosed (M - j), Int.ofNat_sub hj, sub_eq_add_neg, neg_add_rev, neg_neg,
    zpow_add₀ hr_nz (M : ℤ) (-(j : ℤ)), zpow_add₀ hr_nz (j : ℤ) (-(M : ℤ)),
    show r ^ (1 - (M : ℤ)) = r * r ^ (-(M : ℤ)) by rw [sub_eq_add_neg, zpow_add₀ hr_nz, zpow_one]]
  dsimp only [α₀, β₀]; ring

private theorem twoTermRec_trig {u : ℕ → ℝ} {μ θ : ℝ}
    (hrec : ∀ k, u (k + 2) = 2 * μ * u (k + 1) - u k) (hcos : Real.cos θ = μ)
    (hsin : Real.sin θ ≠ 0) (M j : ℕ) (hj : j ≤ M) :
    let α₀ := u 0; let β₀ := (u 1 - u 0 * μ) / Real.sin θ
    let A := α₀ * Real.cos ((M : ℝ) * θ) + β₀ * Real.sin ((M : ℝ) * θ)
    let B := α₀ * Real.sin ((M : ℝ) * θ) - β₀ * Real.cos ((M : ℝ) * θ)
    u (M - j) = A * Real.cos ((j : ℝ) * θ) + B * Real.sin ((j : ℝ) * θ) ∧
      A ^ 2 + B ^ 2 = α₀ ^ 2 + β₀ ^ 2 := by
  let α₀ := u 0; let β₀ := (u 1 - u 0 * μ) / Real.sin θ
  have hclosed : ∀ k : ℕ, u k = α₀ * Real.cos ((k : ℝ) * θ) + β₀ * Real.sin ((k : ℝ) * θ) :=
    fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | n
      · simp [α₀]
      · rw [zero_add]; simp only [Nat.cast_one, one_mul, hcos, α₀, β₀]; field_simp; ring
      · rw [hrec n, ih (n + 1) (by omega), ih n (by omega),
          show ((n + 1 + 1 : ℕ) : ℝ) * θ = (((n + 1 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
          show (n : ℝ) * θ = (((n + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
          Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, hcos]; ring
  refine ⟨by rw [hclosed (M - j), show ((M - j : ℕ) : ℝ) * θ = (M : ℝ) * θ - (j : ℝ) * θ by
      rw [Nat.cast_sub hj]; ring, Real.cos_sub, Real.sin_sub]; dsimp only [α₀, β₀]; ring,
    by linear_combination (u 0 ^ 2 + ((u 1 - u 0 * μ) / Real.sin θ) ^ 2) *
      (Real.cos_sq_add_sin_sq ((M : ℝ) * θ))⟩

private theorem twoTermRec_parabolic {u : ℕ → ℝ} {r : ℝ}
    (hrec : ∀ k, u (k + 2) = 2 * r * u (k + 1) - u k) (hr2 : r ^ 2 = 1) (M j : ℕ) (hj : j ≤ M) :
    u (M - j) = (r ^ (1 - (M : ℤ)) * (u 0 * (M : ℝ) * r - u 0 * r - u 1 * (M : ℝ)) /
        ((M : ℝ) * r ^ 2 - (M : ℝ) - r ^ 2)) * r ^ j +
      (r ^ (M : ℤ) * (u 1 * r - u 0) / ((M : ℝ) * r ^ 2 - (M : ℝ) - r ^ 2)) *
        r ^ j * (j : ℝ) := by
  have hr_nz : r ≠ 0 := fun h ↦ by rw [h] at hr2; norm_num at hr2
  have hclosed : ∀ k : ℕ, u k = r ^ k * (u 0 + (u 1 * r - u 0) * (k : ℝ)) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | n
      · simp
      · rw [zero_add, pow_one, Nat.cast_one, mul_one]; linear_combination -u 1 * hr2
      · rw [hrec n, ih (n + 1) (by omega), ih n (by omega), pow_succ r (n + 1), pow_succ r n]
        push_cast; linear_combination (2 * r ^ n * (u 0 + (u 1 * r - u 0) * ((n : ℝ) + 1)) -
          r ^ n * (u 0 + (u 1 * r - u 0) * ((n : ℝ) + 2))) * hr2
  rw [hclosed (M - j), Nat.cast_sub hj,
    show (M : ℝ) * r ^ 2 - (M : ℝ) - r ^ 2 = -1 by rw [hr2]; ring]
  have hpow_split : r ^ (M - j) = r ^ M * r ^ j := by
    have hj2 : r ^ j * r ^ j = 1 := by rw [← mul_pow, ← sq, hr2, one_pow]
    calc r ^ (M - j) = (r ^ (M - j) * r ^ j) * r ^ j := by rw [mul_assoc, hj2, mul_one]
      _ = r ^ M * r ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hz1M : r ^ (1 - (M : ℤ)) = r * r ^ M := by
    rw [sub_eq_add_neg, zpow_add₀ hr_nz, zpow_one, _root_.zpow_neg, zpow_natCast,
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow, ← sq, hr2, one_pow])]
  have hdiv : ∀ x : ℝ, x / (-1 : ℝ) = -x := fun x ↦ by ring
  rw [hpow_split, zpow_natCast, hz1M, hdiv, hdiv]
  linear_combination (u 0 * (1 - (M : ℝ)) * r ^ M * r ^ j) * hr2.symm

/-- Factorization of `evenProfileInitC2 s₁ s₂ lam` by `alphaParam s₁ s₂ - lam`. -/
theorem evenProfileInitC2_factor {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (lam : ℝ) :
    evenProfileInitC2 s₁ s₂ lam = (alphaParam s₁ s₂ - lam) *
      (2 * yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) +
        (beta2 s₂ - (lam - alphaParam s₁ s₂)) / beta1 s₁) := by
  have hβ₁ : beta1 s₁ ≠ 0 := by simp [beta1_apply, hs₁.ne']
  have hβ₂ : beta2 s₂ ≠ 0 := by simp [beta2_apply, hs₂.ne']
  rw [evenProfileInitC2_apply, qHat_one, yMap_apply]; field_simp; ring

/-- Non-vanishing of the growing exponential prefactor numerator `c₂ * r - c₁` across `Γ`. -/
theorem evenProfile_hyperbolic_num_ne_zero {s₁ s₂ lam r : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hlam_gap : lam ∈ asymptoticSpectralGap s₁ s₂) (hlam_ne : lam ≠ alphaParam s₁ s₂)
    (hr_eq : r ^ 2 - 2 * yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) * r + 1 = 0)
    (hr_lt : r < -1) :
    evenProfileInitC2 s₁ s₂ lam * r - evenProfileInitC1 s₁ s₂ lam ≠ 0 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hβ₁_neg : beta1 s₁ < 0 := by simp [beta1_apply, hs₁]
  rw [evenProfileInitC2_factor hs₁ hs₂ lam, evenProfileInitC1_apply]
  have hfac : (alphaParam s₁ s₂ - lam) *
      (2 * yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) +
        (beta2 s₂ - (lam - alphaParam s₁ s₂)) / beta1 s₁) * r - (alphaParam s₁ s₂ - lam) =
      (alphaParam s₁ s₂ - lam) * r * (r + (beta2 s₂ - (lam - alphaParam s₁ s₂)) / beta1 s₁) := by
    linear_combination (lam - alphaParam s₁ s₂) * hr_eq
  rw [hfac]; rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo] at hlam_gap
  have hratio_lt : (beta2 s₂ - (lam - alphaParam s₁ s₂)) / beta1 s₁ < 1 := by
    rw [div_lt_iff_of_neg hβ₁_neg, one_mul, alphaParam_apply, beta1_apply, beta2_apply]
    have : lam < 2 * s₁⁻¹ := by simpa [div_eq_mul_inv] using hlam_gap.2
    linarith
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlam_ne.symm) (by linarith)) (by linarith)

/-- Closed-form eigenvector trichotomy for `defectCapacitanceMatrix` across `1 < y²`, `y² < 1`,
and `y² = 1`. -/
theorem defectCapacitanceMatrix_eigenvector_trichotomy {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) {lam : ℝ} {v : Fin (4 * m + 1) → ℝ}
    (hv_nz : v ≠ 0) (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    let μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
    let s := v ⟨0, by omega⟩ / (alphaParam s₁ s₂ - lam)
    let c₁ := s * evenProfileInitC1 s₁ s₂ lam; let c₂ := s * evenProfileInitC2 s₁ s₂ lam
    let d₁ := s * oddProfileInitC1 s₁ s₂ lam; let d₂ := s * oddProfileInitC2 s₁ s₂ lam
    ∃ σ ∈ ({0, 1} : Set ℕ), v = s • defectEigenvectorProfile m s₁ s₂ lam σ ∧
      (1 < μ ^ 2 →
        let r := μ - Real.sqrt (μ ^ 2 - 1)
        let A := r ^ (1 - (m : ℤ)) * (c₁ * r - c₂) / (r ^ 2 - 1)
        let B := r ^ (m : ℤ) * (c₂ * r - c₁) / (r ^ 2 - 1)
        let Atilde := r ^ (2 - (m : ℤ)) * (d₁ * r - d₂) / (r ^ 2 - 1)
        let Btilde := r ^ ((m : ℤ) - 1) * (d₂ * r - d₁) / (r ^ 2 - 1)
        r < -1 ∧ 1 < |r| ∧ r ^ 2 - 2 * μ * r + 1 = 0 ∧ c₂ * r - c₁ ≠ 0 ∧
          (∀ j : ℕ, (hj : j ≤ m) →
            v ⟨2 * m - 2 * j, by omega⟩ = A * r ^ (j : ℤ) + B * r ^ (-(j : ℤ)) ∧
            v ⟨2 * m + 2 * j, by omega⟩ = (-1 : ℝ) ^ σ * (A * r ^ (j : ℤ) + B * r ^ (-(j : ℤ)))) ∧
          (∀ j : ℕ, (hj : j < m) →
            v ⟨2 * m - 2 * j - 1, by omega⟩ = Atilde * r ^ (j : ℤ) + Btilde * r ^ (-(j : ℤ)) ∧
            v ⟨2 * m + 2 * j + 1, by omega⟩ =
              (-1 : ℝ) ^ σ * (Atilde * r ^ (j : ℤ) + Btilde * r ^ (-(j : ℤ))))) ∧
      (μ ^ 2 < 1 →
        let θ := Real.arccos μ
        θ ∈ Set.Ioo 0 Real.pi ∧ ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 ∧
          ∃ A B Atilde Btilde : ℝ,
            A ^ 2 + B ^ 2 = c₁ ^ 2 + ((c₂ - c₁ * μ) / Real.sin θ) ^ 2 ∧
            Atilde ^ 2 + Btilde ^ 2 = d₁ ^ 2 + ((d₂ - d₁ * μ) / Real.sin θ) ^ 2 ∧
            (∀ j : ℕ, (hj : j ≤ m) →
              v ⟨2 * m - 2 * j, by omega⟩ =
                A * Real.cos ((j : ℝ) * θ) + B * Real.sin ((j : ℝ) * θ) ∧
              v ⟨2 * m + 2 * j, by omega⟩ =
                (-1 : ℝ) ^ σ * (A * Real.cos ((j : ℝ) * θ) + B * Real.sin ((j : ℝ) * θ))) ∧
            (∀ j : ℕ, (hj : j < m) →
              v ⟨2 * m - 2 * j - 1, by omega⟩ =
                Atilde * Real.cos ((j : ℝ) * θ) + Btilde * Real.sin ((j : ℝ) * θ) ∧
              v ⟨2 * m + 2 * j + 1, by omega⟩ =
                (-1 : ℝ) ^ σ *
                  (Atilde * Real.cos ((j : ℝ) * θ) + Btilde * Real.sin ((j : ℝ) * θ)))) ∧
      (μ ^ 2 = 1 →
        let r := μ
        let A := r ^ (1 - (m : ℤ)) * (c₁ * (m : ℝ) * r - c₁ * r - c₂ * (m : ℝ)) /
          ((m : ℝ) * r ^ 2 - (m : ℝ) - r ^ 2)
        let B := r ^ (m : ℤ) * (c₂ * r - c₁) / ((m : ℝ) * r ^ 2 - (m : ℝ) - r ^ 2)
        let Atilde := r ^ (1 - ((m - 1 : ℕ) : ℤ)) *
          (d₁ * ((m - 1 : ℕ) : ℝ) * r - d₁ * r - d₂ * ((m - 1 : ℕ) : ℝ)) /
          (((m - 1 : ℕ) : ℝ) * r ^ 2 - ((m - 1 : ℕ) : ℝ) - r ^ 2)
        let Btilde := r ^ ((m - 1 : ℕ) : ℤ) * (d₂ * r - d₁) /
          (((m - 1 : ℕ) : ℝ) * r ^ 2 - ((m - 1 : ℕ) : ℝ) - r ^ 2)
        r ∈ ({-1, 1} : Set ℝ) ∧
          (∀ j : ℕ, (hj : j ≤ m) →
            v ⟨2 * m - 2 * j, by omega⟩ = A * r ^ j + B * r ^ j * (j : ℝ) ∧
            v ⟨2 * m + 2 * j, by omega⟩ = (-1 : ℝ) ^ σ * (A * r ^ j + B * r ^ j * (j : ℝ))) ∧
          (∀ j : ℕ, (hj : j < m) →
            v ⟨2 * m - 2 * j - 1, by omega⟩ = Atilde * r ^ j + Btilde * r ^ j * (j : ℝ) ∧
            v ⟨2 * m + 2 * j + 1, by omega⟩ =
              (-1 : ℝ) ^ σ * (Atilde * r ^ j + Btilde * r ^ j * (j : ℝ)))) := by
  dsimp only; set μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
  set s := v ⟨0, by omega⟩ / (alphaParam s₁ s₂ - lam)
  have hEig : Module.End.HasEigenvalue (Matrix.toLin' (defectCapacitanceMatrix m s₁ s₂)) lam :=
    Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv), hv_nz⟩)
  have hlam_Icc := spectrum_defectCapacitanceMatrix_subset_Icc m hs₁ hs₁₂
    (by rwa [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum])
  have hlam_ne : lam ≠ alphaParam s₁ s₂ :=
    fun h ↦ not_hasEigenvalue_alphaParam_defectCapacitanceMatrix hm hs₁ hs₁₂ (h ▸ hEig)
  obtain ⟨⟨c', hc'_nz, σ, hσ, hv_c'⟩, -, -⟩ :=
    eigenvectors_of_defectCapacitanceMatrix hm hs₁ hs₁₂ hv_nz hv
  have hc'_eq_s : c' = s := by
    have hv0 := congrFun hv_c' ⟨0, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply, zero_le, ↓reduceDIte,
      oddTwoToeplitzVec_apply, Even.zero, ↓reduceIte, Nat.zero_div, qHat_zero] at hv0
    dsimp only [s]; rw [hv0, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlam_ne.symm)]
  subst hc'_eq_s
  let uEven : ℕ → ℝ := fun k ↦ s * qHat (alphaParam s₁ s₂ + beta2 s₂ - lam)
    (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) k μ
  let uOdd : ℕ → ℝ := fun k ↦ s * (-((alphaParam s₁ s₂ - lam) / beta1 s₁) *
    pHat (alphaParam s₁ s₂ + beta2 s₂ - lam) (alphaParam s₁ s₂ - lam) (beta2 s₂ / beta1 s₁) k μ)
  have huE0 : uEven 0 = s * evenProfileInitC1 s₁ s₂ lam := by
    simp only [uEven, qHat_zero, evenProfileInitC1_apply]
  have huE1 : uEven 1 = s * evenProfileInitC2 s₁ s₂ lam := by
    simp only [uEven, evenProfileInitC2_apply]; rfl
  have huO0 : uOdd 0 = s * oddProfileInitC1 s₁ s₂ lam := by
    simp only [uOdd, pHat_zero, oddProfileInitC1_apply]
  have huO1 : uOdd 1 = s * oddProfileInitC2 s₁ s₂ lam := by
    simp only [uOdd, oddProfileInitC2_apply]; rfl
  have huEven_rec : ∀ k, uEven (k + 2) = 2 * μ * uEven (k + 1) - uEven k := fun k ↦ by
    dsimp only [uEven]; rw [qHat_add_two]; ring
  have huOdd_rec : ∀ k, uOdd (k + 2) = 2 * μ * uOdd (k + 1) - uOdd k := fun k ↦ by
    dsimp only [uOdd]; rw [pHat_add_two]; ring
  have hv_even_left : ∀ j : ℕ, (hj : j ≤ m) → v ⟨2 * m - 2 * j, by omega⟩ = uEven (m - j) := by
    intro j hj; rw [hv_c']; simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
      show 2 * m - 2 * j ≤ 2 * m by omega, ↓reduceDIte, oddTwoToeplitzVec_apply,
      show Even (2 * m - 2 * j) from ⟨m - j, by omega⟩, ↓reduceIte,
      show (2 * m - 2 * j) / 2 = m - j by omega, uEven, μ]
  have hv_even_right : ∀ j : ℕ, (hj : j ≤ m) →
      v ⟨2 * m + 2 * j, by omega⟩ = (-1 : ℝ) ^ σ * uEven (m - j) := by
    intro j hj; by_cases hj0 : j = 0
    · subst hj0; rcases hσ with rfl | rfl
      · simpa using hv_even_left 0 (by omega)
      · have hS_comm : defectCapacitanceMatrix m s₁ s₂ * antiDiagMatrix (4 * m + 1) =
            antiDiagMatrix (4 * m + 1) * defectCapacitanceMatrix m s₁ s₂ := by
          nth_rw 1 [← antiDiagMatrix_conj_defectCapacitanceMatrix m s₁ s₂]
          simp [Matrix.mul_assoc]
        have hSv_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ (antiDiagMatrix (4 * m + 1) *ᵥ v) =
            lam • (antiDiagMatrix (4 * m + 1) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, hS_comm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
        have hSv0 : (antiDiagMatrix (4 * m + 1) *ᵥ v + v) ⟨0, by omega⟩ = 0 := by
          rw [Pi.add_apply, antiDiagMatrix_mulVec_apply,
            show (⟨0, by omega⟩ : Fin (4 * m + 1)).rev = ⟨4 * m, by omega⟩ from Fin.ext (by simp),
            hv_c']
          simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
            show ¬ (4 * m ≤ 2 * m) by omega, ↓reduceDIte, Nat.sub_self, zero_le, pow_one]; ring
        have hzero := eq_zero_of_mulVec_eq_smul_of_tridiagonal (by omega)
          (defectCapacitanceMatrix m s₁ s₂)
          (fun p q _ ↦ by
            rw [defectCapacitanceMatrix_def]
            exact capacitanceMatrix_eq_zero_of_dist _
              (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) (by omega))
          (fun e ↦ by
            rw [defectCapacitanceMatrix_def, capacitanceMatrix_superdiag]
            exact neg_ne_zero.mpr
              (inv_ne_zero (defectDimerSpacings_pos hs₁ (lt_trans hs₁ hs₁₂) e).ne'))
          (by rw [Matrix.mulVec_add, hSv_eig, hv, smul_add]) hSv0
        have hmid := congrFun hzero ⟨2 * m, by omega⟩
        rw [Pi.add_apply, antiDiagMatrix_mulVec_apply, Pi.zero_apply,
          show (⟨2 * m, by omega⟩ : Fin (4 * m + 1)).rev = ⟨2 * m, by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]; omega)] at hmid
        have huM : uEven m = v ⟨2 * m, by omega⟩ := by
          simpa using (hv_even_left 0 (by omega)).symm
        simp [huM, show v ⟨2 * m, by omega⟩ = 0 by linarith]
    · rw [hv_c']; simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
        show ¬ (2 * m + 2 * j ≤ 2 * m) by omega, ↓reduceDIte,
        show 4 * m - (2 * m + 2 * j) = 2 * m - 2 * j by omega, oddTwoToeplitzVec_apply,
        show Even (2 * m - 2 * j) from ⟨m - j, by omega⟩, ↓reduceIte,
        show (2 * m - 2 * j) / 2 = m - j by omega, uEven, μ]; ring
  have hv_odd_left : ∀ j : ℕ, (hj : j < m) →
      v ⟨2 * m - 2 * j - 1, by omega⟩ = uOdd (m - 1 - j) := fun j hj ↦ by
    rw [hv_c']; simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
      show 2 * m - 2 * j - 1 ≤ 2 * m by omega, ↓reduceDIte, oddTwoToeplitzVec_apply,
      show ¬ Even (2 * m - 2 * j - 1) by rw [Nat.even_iff]; omega, ↓reduceIte,
      show (2 * m - 2 * j - 1) / 2 = m - 1 - j by omega, uOdd, μ]
  have hv_odd_right : ∀ j : ℕ, (hj : j < m) →
      v ⟨2 * m + 2 * j + 1, by omega⟩ = (-1 : ℝ) ^ σ * uOdd (m - 1 - j) := fun j hj ↦ by
    rw [hv_c']; simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply,
      show ¬ (2 * m + 2 * j + 1 ≤ 2 * m) by omega, ↓reduceDIte,
      show 4 * m - (2 * m + 2 * j + 1) = 2 * m - 2 * j - 1 by omega, oddTwoToeplitzVec_apply,
      show ¬ Even (2 * m - 2 * j - 1) by rw [Nat.even_iff]; omega, ↓reduceIte,
      show (2 * m - 2 * j - 1) / 2 = m - 1 - j by omega, uOdd, μ]; ring
  refine ⟨σ, hσ, hv_c', ?_, ?_, ?_⟩
  · intro hμ_gt
    have hgap_pair := yMap_defect_gap_iff hs₁ hs₁₂ hlam_Icc
    have hμ_lt : μ < -1 := hgap_pair.1.mp hμ_gt; set r := μ - Real.sqrt (μ ^ 2 - 1)
    have hr_lt : r < -1 := by
      dsimp [r]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < μ ^ 2 - 1)]
    have hr_eq : r ^ 2 - 2 * μ * r + 1 = 0 := by
      dsimp only [r]; linear_combination Real.sq_sqrt (by linarith : 0 ≤ μ ^ 2 - 1)
    have hEven_hyp := twoTermRec_hyperbolic huEven_rec hr_eq (by linarith) (by nlinarith) m
    have hOdd_hyp := twoTermRec_hyperbolic huOdd_rec hr_eq (by linarith) (by nlinarith) (m - 1)
    refine ⟨hr_lt, by rw [abs_of_neg (by linarith)]; linarith, hr_eq, ?_, ?_, ?_⟩
    · rw [show s * evenProfileInitC2 s₁ s₂ lam * r - s * evenProfileInitC1 s₁ s₂ lam =
          s * (evenProfileInitC2 s₁ s₂ lam * r - evenProfileInitC1 s₁ s₂ lam) by ring]
      exact mul_ne_zero hc'_nz
        (evenProfile_hyperbolic_num_ne_zero hs₁ hs₁₂ (hgap_pair.2.mp hμ_lt) hlam_ne hr_eq hr_lt)
    · intro j hj; have hj_eq := hEven_hyp j hj; rw [huE0, huE1] at hj_eq
      exact ⟨(hv_even_left j hj).trans hj_eq,
        (hv_even_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) hj_eq)⟩
    · intro j hj; have hj_eq := hOdd_hyp j (by omega)
      rw [huO0, huO1, show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
        show (1 : ℤ) - ((m : ℤ) - 1) = 2 - (m : ℤ) by ring] at hj_eq
      exact ⟨(hv_odd_left j hj).trans hj_eq,
        (hv_odd_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) hj_eq)⟩
  · intro hμ_lt1; have hμ_bounds : -1 < μ ∧ μ < 1 := ⟨by nlinarith, by nlinarith⟩
    set θ := Real.arccos μ
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hμ_bounds.2
    have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr hμ_bounds.1
    have hcos_θ : Real.cos θ = μ := Real.cos_arccos hμ_bounds.1.le hμ_bounds.2.le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hEven_tr := twoTermRec_trig huEven_rec hcos_θ hsin_pos.ne' m
    have hOdd_tr := twoTermRec_trig huOdd_rec hcos_θ hsin_pos.ne' (m - 1)
    let βE := (uEven 1 - uEven 0 * μ) / Real.sin θ; let βO := (uOdd 1 - uOdd 0 * μ) / Real.sin θ
    refine ⟨⟨hθ_pos, hθ_lt_pi⟩, by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ,
      uEven 0 * Real.cos ((m : ℝ) * θ) + βE * Real.sin ((m : ℝ) * θ),
      uEven 0 * Real.sin ((m : ℝ) * θ) - βE * Real.cos ((m : ℝ) * θ),
      uOdd 0 * Real.cos (((m - 1 : ℕ) : ℝ) * θ) + βO * Real.sin (((m - 1 : ℕ) : ℝ) * θ),
      uOdd 0 * Real.sin (((m - 1 : ℕ) : ℝ) * θ) - βO * Real.cos (((m - 1 : ℕ) : ℝ) * θ),
      by rw [← huE0, ← huE1]; exact (hEven_tr 0 (by omega)).2,
      by rw [← huO0, ← huO1]; exact (hOdd_tr 0 (by omega)).2,
      fun j hj ↦ ⟨(hv_even_left j hj).trans (hEven_tr j hj).1,
        (hv_even_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) (hEven_tr j hj).1)⟩,
      fun j hj ↦ ⟨(hv_odd_left j hj).trans (hOdd_tr j (by omega)).1,
        (hv_odd_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) (hOdd_tr j (by omega)).1)⟩⟩
  · intro hμ_eq1
    have hEven_p := twoTermRec_parabolic huEven_rec hμ_eq1 m
    have hOdd_p := twoTermRec_parabolic huOdd_rec hμ_eq1 (m - 1)
    refine ⟨by rcases sq_eq_one_iff.mp hμ_eq1 with h | h <;> simp [h],
      fun j hj ↦ by have hj_eq := hEven_p j hj; rw [huE0, huE1] at hj_eq; exact
        ⟨(hv_even_left j hj).trans hj_eq,
          (hv_even_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) hj_eq)⟩,
      fun j hj ↦ by have hj_eq := hOdd_p j (by omega); rw [huO0, huO1] at hj_eq; exact
        ⟨(hv_odd_left j hj).trans hj_eq,
          (hv_odd_right j hj).trans (congrArg ((-1 : ℝ) ^ σ * ·) hj_eq)⟩⟩

/-! ## Errata Counterexample for Folded `|2m - 2j|` Indexing and Omitted Parity Sign -/

private noncomputable def sampleDefectVec2 (lam σ : ℝ) : Fin 9 → ℝ :=
  ![1, 1 - lam, 2 * lam ^ 2 - 5 * lam + 1, -2 * lam ^ 3 + 8 * lam ^ 2 - 8 * lam + 1,
    4 * lam ^ 4 - 22 * lam ^ 3 + 36 * lam ^ 2 - 16 * lam + 1,
    σ * (-2 * lam ^ 3 + 8 * lam ^ 2 - 8 * lam + 1), σ * (2 * lam ^ 2 - 5 * lam + 1),
    σ * (1 - lam), σ]

private theorem defect2_mulVec_sample (lam σ : ℝ)
    (hmid : -(1 / 2) * (-2 * lam ^ 3 + 8 * lam ^ 2 - 8 * lam + 1) * (1 + σ) +
      (1 - lam) * (4 * lam ^ 4 - 22 * lam ^ 3 + 36 * lam ^ 2 - 16 * lam + 1) = 0)
    (hsym : σ = 1 ∨ (σ = -1 ∧ 4 * lam ^ 4 - 22 * lam ^ 3 + 36 * lam ^ 2 - 16 * lam + 1 = 0)) :
    defectCapacitanceMatrix 2 1 2 *ᵥ sampleDefectVec2 lam σ = lam • sampleDefectVec2 lam σ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2]
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring
  · simp only [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff, Fin.val_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num; linear_combination hmid
  · simp only [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff, Fin.val_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num; rcases hsym with rfl | ⟨rfl, hv4⟩ <;> [ring; linear_combination -hv4]
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring
  · simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply, defectDimerSpacings_apply,
      sampleDefectVec2, Nat.even_iff]; ring

/-- Counterexample refuting folded `|2m - 2j|` indexing and unsigned mirror parity on
`defectCapacitanceMatrix 2 1 2`. -/
theorem defect_eigenvector_abs_index_fold_counterexample :
    (∃ lam ∈ asymptoticSpectralGap 1 2, ∃ v : Fin 9 → ℝ, v ≠ 0 ∧
      defectCapacitanceMatrix 2 1 2 *ᵥ v = lam • v ∧
      ¬ ∃ r A B : ℝ, 1 ≤ |r| ∧ ∀ j : ℕ, (hj : j ≤ 4) →
        v ⟨Int.natAbs (4 - 2 * (j : ℤ)), by omega⟩ = A * r ^ (j : ℤ) + B * r ^ (-(j : ℤ))) ∧
    (∃ lam ∈ interior (asymptoticSpectralBulk 1 2), ∃ w : Fin 9 → ℝ, w ≠ 0 ∧
      defectCapacitanceMatrix 2 1 2 *ᵥ w = lam • w ∧
      w ⟨8, by decide⟩ = -w ⟨0, by decide⟩ ∧ w ⟨8, by decide⟩ ≠ w ⟨0, by decide⟩) := by
  let gOdd : ℝ → ℝ := fun t ↦ 4 * t ^ 4 - 22 * t ^ 3 + 36 * t ^ 2 - 16 * t + 1
  let gEven : ℝ → ℝ := fun t ↦ -(-2 * t ^ 3 + 8 * t ^ 2 - 8 * t + 1) + (1 - t) * gOdd t
  constructor
  · have hcont : ContinuousOn gEven (Set.Icc 1 (3 / 2)) := by dsimp only [gEven, gOdd]; fun_prop
    have h1 : gEven 1 = 1 := by dsimp only [gEven, gOdd]; norm_num
    have h2 : gEven (3 / 2) = -(9 / 4) := by dsimp only [gEven, gOdd]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Icc (gEven (3 / 2)) (gEven 1) := by
      rw [h1, h2]; constructor <;> norm_num
    obtain ⟨lam, hlam_Icc, hlam_root⟩ :=
      intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3 / 2) hcont h0_mem
    have hlam_gt1 : 1 < lam := lt_of_le_of_ne hlam_Icc.1 fun h ↦ by
      rw [← h, h1] at hlam_root; norm_num at hlam_root
    have hlam_lt : lam < 3 / 2 := lt_of_le_of_ne hlam_Icc.2 fun h ↦ by
      rw [h, h2] at hlam_root; norm_num at hlam_root
    refine ⟨lam, by
        rw [asymptoticSpectralGap_eq (by norm_num) (by norm_num)]
        exact ⟨by linarith, by linarith⟩,
      sampleDefectVec2 lam 1,
      fun h0 ↦ by have := congrFun h0 0; simp [sampleDefectVec2] at this,
      defect2_mulVec_sample lam 1
        (by dsimp only [gEven, gOdd] at hlam_root; linear_combination hlam_root) (Or.inl rfl),
      ?_⟩
    rintro ⟨r, A, B, hr_abs, hfit⟩
    have h0 : sampleDefectVec2 lam 1 4 = A + B := by simpa using hfit 0 (by omega)
    have h1' : sampleDefectVec2 lam 1 2 = A * r + B * r⁻¹ := by
      simpa [_root_.zpow_neg] using hfit 1 (by omega)
    have h2' : sampleDefectVec2 lam 1 0 = A * r ^ 2 + B * (r ^ 2)⁻¹ := by
      simpa [_root_.zpow_neg] using hfit 2 (by omega)
    have h3 : sampleDefectVec2 lam 1 2 = A * r ^ 3 + B * (r ^ 3)⁻¹ := by
      simpa [_root_.zpow_neg] using hfit 3 (by omega)
    obtain ⟨v2, hv2⟩ : ∃ x : ℝ, x = 2 * lam ^ 2 - 5 * lam + 1 := ⟨_, rfl⟩
    obtain ⟨v4, hv4⟩ : ∃ x : ℝ, x = gOdd lam := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ x : ℝ, x = (lam - 3 / 2) ^ 2 - 5 / 4 := ⟨_, rfl⟩
    rw [show sampleDefectVec2 lam 1 4 = v4 from hv4.symm] at h0
    rw [show sampleDefectVec2 lam 1 2 = v2 from hv2.symm] at h1' h3
    rw [show sampleDefectVec2 lam 1 0 = 1 from rfl] at h2'
    have hv4_eq : v4 = 2 * μ * v2 - 1 := by rw [hv4, hv2, hμ]; dsimp only [gOdd]; ring
    have hv2_le : v2 ≤ -2 := by rw [hv2]; nlinarith
    have hμ_lo : -(5 / 4 : ℝ) < μ := by rw [hμ]; nlinarith
    have hμ_hi : μ < -1 := by rw [hμ]; nlinarith
    have hr_nz : r ≠ 0 := fun h ↦ by rw [h, abs_zero] at hr_abs; norm_num at hr_abs
    by_cases hr2 : r ^ 2 = 1
    · rw [hr2, mul_one, inv_one, mul_one] at h2'; nlinarith
    · have hB_eq : B = A * r ^ 4 := by
        have hdiff : (r ^ 2 - 1) * (B - A * r ^ 4) = 0 := by
          have : r ^ 3 * (A * r + B * r⁻¹ - (A * r ^ 3 + B * (r ^ 3)⁻¹)) =
              (r ^ 2 - 1) * (B - A * r ^ 4) := by field_simp; ring
          rw [← this, sub_eq_zero.mpr (h1'.symm.trans h3), mul_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hr2))
      rw [hB_eq] at h0 h1' h2'
      have hAr2 : 2 * A * r ^ 2 = 1 := by field_simp at h2'; linarith
      have hv4_quad : v4 = 2 * v2 ^ 2 - 1 := by
        have h1s : v2 * r = A * r ^ 2 * (r ^ 2 + 1) := by
          field_simp at h1'; linear_combination r * h1'
        have h0s : v4 = A * (1 + r ^ 4) := by linear_combination h0
        have h1s' : 2 * v2 * r = r ^ 2 + 1 := by linear_combination 2 * h1s + (r ^ 2 + 1) * hAr2
        have h2v2 : 2 * v2 = r + r⁻¹ := by rw [eq_comm]; field_simp; linarith [h1s']
        have hsq : (r + r⁻¹) ^ 2 - 2 = r ^ 2 + (r ^ 2)⁻¹ := by field_simp; ring
        have h0s' : 2 * v4 * r ^ 2 = r ^ 4 + 1 := by
          linear_combination 2 * r ^ 2 * h0s + (1 + r ^ 4) * hAr2
        have h2v4 : 2 * v4 = r ^ 2 + (r ^ 2)⁻¹ := by rw [eq_comm]; field_simp; linarith [h0s']
        nlinarith
      nlinarith
  · have hcont : ContinuousOn gOdd (Set.Icc 0 (1 / 2)) := by dsimp only [gOdd]; fun_prop
    have h0 : gOdd 0 = 1 := by dsimp only [gOdd]; norm_num
    have h1 : gOdd (1 / 2) = -(1 / 2) := by dsimp only [gOdd]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Icc (gOdd (1 / 2)) (gOdd 0) := by
      rw [h0, h1]; constructor <;> norm_num
    obtain ⟨lam, hlam_Icc, hlam_root⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont h0_mem
    have hlam_gt0 : 0 < lam := lt_of_le_of_ne hlam_Icc.1 fun h ↦ by
      rw [← h, h0] at hlam_root; norm_num at hlam_root
    have hlam_lt : lam < 1 / 2 := lt_of_le_of_ne hlam_Icc.2 fun h ↦ by
      rw [h, h1] at hlam_root; norm_num at hlam_root
    refine ⟨lam, by
        rw [interior_asymptoticSpectralBulk_eq (by norm_num) (by norm_num)]
        exact Or.inl ⟨hlam_gt0, by linarith⟩,
      sampleDefectVec2 lam (-1),
      fun h0 ↦ by have := congrFun h0 0; simp [sampleDefectVec2] at this,
      defect2_mulVec_sample lam (-1)
        (by dsimp only [gOdd] at hlam_root; linear_combination (1 - lam) * hlam_root)
        (Or.inr ⟨rfl, hlam_root⟩),
      by simp [sampleDefectVec2], by norm_num [sampleDefectVec2]⟩

end Papers.arxiv_2312_09667
