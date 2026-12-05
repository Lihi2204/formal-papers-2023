module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Bergqvist, "Necessary conditions on
   the support of RP-measures", arXiv:2304.03072 (v1), https://arxiv.org/abs/2304.03072v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03072.ConjugationTransfer

/-!
# Half-Plane Support Obstructions for RP-Measures

This module formalizes the half-plane support obstructions and bidisc examples of Section 2
(Lemma 3 through Example 1) of Linus Bergqvist, *Necessary conditions on the support of
RP-measures* (`arXiv:2304.03072v1`, `main.tex`), building on
`Papers.arxiv_2304_03072.ConjugationTransfer` under standard Lean axioms:
* closed rotated half-planes $H_\varepsilon^\theta$ (`rotatedHalfPlane`), non-vanishing of
  boundary integrals over half-plane preimages, and resulting support obstructions for positive
  measures in $A_{\vec{0}}(\mathbb{T}^n)^\perp$ and positive RP-measures on $\mathbb{T}^n$
  ($n \ge 2$);
* concrete bidisc linear-arc and positive-slope strip exclusions under the universal exponential
  covering homomorphism `Complex.polytorusExpCover 2`; and
* compiling counterexamples witnessing the necessity of $n \ge 2$ and $\mu \ne 0$ in Theorem 2
  and Example 1.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_03072`:
* Rotated half-planes and conjugation preimages:
  `rotatedHalfPlane`, `rotatedHalfPlane_def`, `mem_rotatedHalfPlane_iff`,
  `isClosed_rotatedHalfPlane`, `convex_rotatedHalfPlane`, `polytorusLastConj_preimage_eq_setOf`.
* Bidisc linear-arc sets:
  `bidiscLinearArcSet`, `bidiscLinearArcSet_def`, `mem_bidiscLinearArcSet_iff`.
* Half-plane integral non-vanishing and support obstructions:
  `integral_ne_zero_of_support_subset_preimage_rotatedHalfPlane`,
  `not_support_subset_preimage_rotatedHalfPlane_of_isPosAnnihilatingMeasure`,
  `not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure`,
  `not_support_subset_preimage_levelSet_of_isPosRPMeasure`.
* Bidisc linear-arc and slope-strip examples:
  `not_support_subset_bidiscLinearArcSet_of_isPosRPMeasure`,
  `not_support_subset_bidiscSlopeStrip_of_isPosRPMeasure`.
* Sharpness and errata disproofs:
  `exists_counterexample_support_of_rp_dim_one`,
  `isPosRPMeasure_zero_and_support_subset`.

## Source correspondence

In `main.tex` (`arXiv:2304.03072v1`):
* Closed rotated half-plane $H_\varepsilon^\theta$ (lines 279--285):
  `rotatedHalfPlane`, `rotatedHalfPlane_def`, `mem_rotatedHalfPlane_iff`,
  `isClosed_rotatedHalfPlane`, `convex_rotatedHalfPlane`.
* Lemma 3 (`\label{integral convex set can't vanish}`, lines 288--294):
  `integral_ne_zero_of_support_subset_preimage_rotatedHalfPlane`.
* Lemma 4 (`\label{convex support annihilate A_00}`, lines 310--312):
  `not_support_subset_preimage_rotatedHalfPlane_of_isPosAnnihilatingMeasure`.
* Theorem 2 (`\label{support of RP}`, lines 324--332):
  `polytorusLastConj_preimage_eq_setOf`,
  `not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure`,
  `not_support_subset_preimage_levelSet_of_isPosRPMeasure`.
* Example 1 (lines 336--349):
  `bidiscLinearArcSet`, `bidiscLinearArcSet_def`, `mem_bidiscLinearArcSet_iff`,
  `not_support_subset_bidiscLinearArcSet_of_isPosRPMeasure`,
  `not_support_subset_bidiscSlopeStrip_of_isPosRPMeasure`.

## Formalization Notes

1. **Dimension $n \ge 2$ in Theorem 2**: In `main.tex` lines 324--330
   (`arXiv:2304.03072v1`), the dimension bound $n \ge 2$ is omitted. At $n = 1$, the unit point
   mass $\delta_1$ on $\mathbb{T}^1$ is a non-zero positive RP-measure supported in
   $T_1^{-1}(z_1^{-1}(H_{1/2}^0))$. Disproved in `exists_counterexample_support_of_rp_dim_one`;
   repaired by requiring `2 ≤ n`.
2. **Non-zero measure hypothesis $\mu \ne 0$ in Theorem 2 and Example 1
   part 2**: In `main.tex` lines 325 and 343 (`arXiv:2304.03072v1`), "non-zero" is omitted before
   "positive RP-measure" (whereas it is stated explicitly in Lemma 1, Lemma 2, Lemma 3, Lemma 4,
   and Example 1 part 1). The zero measure $0$ is a positive RP-measure with empty support
   $\emptyset \subseteq E$ for every subset $E \subseteq \mathbb{T}^n$. Disproved in
   `isPosRPMeasure_zero_and_support_subset`; repaired by requiring `μ ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_03072

open Complex MeasureTheory Metric PaperLib.PolydiscBoundary Set Topology
open scoped ENNReal NNReal

/-! ### Closed Rotated Half-Planes $H_\varepsilon^\theta$ -/

section RotatedHalfPlane

/-- The closed rotated half-plane
$H_\varepsilon^\theta = \{e^{i\theta} z \in \mathbb{C} : \mathrm{Re}(z) \ge \varepsilon\}$. -/
@[expose] def rotatedHalfPlane (ε θ : ℝ) : Set ℂ :=
  {w : ℂ | ∃ z : ℂ, ε ≤ z.re ∧ w = Complex.exp (Complex.I * θ) * z}

lemma rotatedHalfPlane_def (ε θ : ℝ) :
    rotatedHalfPlane ε θ =
      {w : ℂ | ∃ z : ℂ, ε ≤ z.re ∧ w = Complex.exp (Complex.I * θ) * z} := rfl

@[simp, grind =] lemma mem_rotatedHalfPlane_iff {ε θ : ℝ} {w : ℂ} :
    w ∈ rotatedHalfPlane ε θ ↔ ε ≤ (Complex.exp (-(Complex.I * θ)) * w).re := by
  rw [rotatedHalfPlane_def, mem_ofPred_eq]
  refine ⟨?_, fun hw ↦ ⟨Complex.exp (-(Complex.I * θ)) * w, hw, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    have hexp : Complex.exp (-(Complex.I * θ)) * (Complex.exp (Complex.I * θ) * z) = z := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rwa [hexp]
  · rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Every rotated half-plane $H_\varepsilon^\theta$ is closed in $\mathbb{C}$. -/
theorem isClosed_rotatedHalfPlane (ε θ : ℝ) : IsClosed (rotatedHalfPlane ε θ) := by
  have heq : rotatedHalfPlane ε θ =
      {w : ℂ | ε ≤ (Complex.exp (-(Complex.I * θ)) * w).re} := by
    ext w; exact mem_rotatedHalfPlane_iff
  rw [heq]
  exact isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_const.mul continuous_id))

/-- Every rotated half-plane $H_\varepsilon^\theta$ is convex over $\mathbb{R}$. -/
theorem convex_rotatedHalfPlane (ε θ : ℝ) : Convex ℝ (rotatedHalfPlane ε θ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_rotatedHalfPlane_iff] at hx hy ⊢
  have hlin : (Complex.exp (-(Complex.I * θ)) * (a • x + b • y)).re =
      a * (Complex.exp (-(Complex.I * θ)) * x).re +
        b * (Complex.exp (-(Complex.I * θ)) * y).re := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  calc ε = (a + b) * ε := by rw [hab, one_mul]
    _ = a * ε + b * ε := add_mul a b ε
    _ ≤ a * (Complex.exp (-(Complex.I * θ)) * x).re +
          b * (Complex.exp (-(Complex.I * θ)) * y).re :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Explicit coordinate-conjugation description of the preimage $T_n^{-1}(S)$ under
`Complex.polytorusLastConj`: $T_n^{-1}(S)$ consists of all tuples obtained from elements
$\zeta \in S$ by conjugating the last coordinate when $n \ge 1$. -/
theorem polytorusLastConj_preimage_eq_setOf {n : ℕ} (S : Set (Fin n → Circle)) :
    polytorusLastConj n ⁻¹' S =
      {w : Fin n → Circle | ∃ ζ ∈ S,
        ∀ i : Fin n, (w i : ℂ) = if i.1 + 1 = n then star (ζ i : ℂ) else (ζ i : ℂ)} := by
  ext w
  simp only [mem_preimage, mem_ofPred_eq]
  refine ⟨fun hw ↦ ⟨polytorusLastConj n w, hw, fun i ↦ ?_⟩, ?_⟩
  · have hwi : w i = polytorusLastConj n (polytorusLastConj n w) i :=
      (congr_fun (polytorusLastConj_apply_polytorusLastConj n w) i).symm
    rw [hwi, polytorusLastConj_apply]
    split_ifs with hi
    · rw [Circle.coe_inv_eq_conj, Complex.star_def]
    · rfl
  · rintro ⟨ζ, hζ, hw⟩
    have hweq : w = polytorusLastConj n ζ := by
      ext i
      rw [hw i, polytorusLastConj_apply]
      split_ifs with hi
      · rw [Circle.coe_inv_eq_conj, Complex.star_def]
      · rfl
    rwa [hweq, polytorusLastConj_apply_polytorusLastConj]

end RotatedHalfPlane

/-! ### Bidisc Linear-Arc Sets under the Exponential Covering -/

section BidiscLinearArc

/-- The bidisc linear-arc subset
$S_{m, k}(\theta, w) = \{\Phi(v_1, -v_2) \in \mathbb{T}^2 :
e^{i(k v_1 + m v_2)} = e^{i\omega} \text{ for some } \omega \in [\theta - w, \theta + w]\}$. -/
@[expose] def bidiscLinearArcSet (k m : ℕ) (θ w : ℝ) : Set (Fin 2 → Circle) :=
  {ζ | ∃ v₁ v₂ : ℝ, ζ = polytorusExpCover 2 ![v₁, -v₂] ∧
    ∃ ω ∈ Set.Icc (θ - w) (θ + w),
      Complex.exp (Complex.I * ((k : ℝ) * v₁ + (m : ℝ) * v₂)) = Complex.exp (Complex.I * ω)}

lemma bidiscLinearArcSet_def (k m : ℕ) (θ w : ℝ) :
    bidiscLinearArcSet k m θ w =
      {ζ | ∃ v₁ v₂ : ℝ, ζ = polytorusExpCover 2 ![v₁, -v₂] ∧
        ∃ ω ∈ Set.Icc (θ - w) (θ + w),
          Complex.exp (Complex.I * ((k : ℝ) * v₁ + (m : ℝ) * v₂)) =
            Complex.exp (Complex.I * ω)} := rfl

@[simp, grind =] lemma mem_bidiscLinearArcSet_iff {k m : ℕ} {θ w : ℝ} {ζ : Fin 2 → Circle} :
    ζ ∈ bidiscLinearArcSet k m θ w ↔
      ∃ v₁ v₂ : ℝ, ζ = polytorusExpCover 2 ![v₁, -v₂] ∧
        ∃ ω ∈ Set.Icc (θ - w) (θ + w),
          Complex.exp (Complex.I * ((k : ℝ) * v₁ + (m : ℝ) * v₂)) =
            Complex.exp (Complex.I * ω) := Iff.rfl

end BidiscLinearArc

/-! ### Half-Plane Integral Non-Vanishing and Support Obstructions -/

section HalfPlaneObstructions

/-- For any continuous function $f \in C(\mathbb{T}^n, \mathbb{C})$ and any non-zero finite
positive Borel measure $\mu$ on $\mathbb{T}^n$ whose support is contained in
$f^{-1}(H_\varepsilon^\theta)$ with $\varepsilon > 0$, the integral
$\int_{\mathbb{T}^n} f(\zeta) \, d\mu(\zeta)$ is non-zero. -/
theorem integral_ne_zero_of_support_subset_preimage_rotatedHalfPlane {n : ℕ}
    (f : C(Fin n → Circle, ℂ)) {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    (hμ_ne : μ ≠ 0) {ε : ℝ} (θ : ℝ) (hε : 0 < ε)
    (hsupp : μ.support ⊆ f ⁻¹' rotatedHalfPlane ε θ) :
    ∫ ζ, f ζ ∂μ ≠ 0 := fun hint ↦ by
  let u : ℂ := Complex.exp (-(Complex.I * θ))
  have hf_int : Integrable f μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have hg_int : Integrable (fun ζ ↦ u * f ζ) μ := hf_int.const_mul u
  have hre_zero : (∫ ζ, (u * f ζ).re ∂μ) = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hg_int
    change (∫ ζ, (u * f ζ).re ∂μ) = (∫ ζ, u * f ζ ∂μ).re at hcomm
    rw [hcomm, integral_const_mul, hint, mul_zero, Complex.zero_re]
  have hsupp_ae : ∀ᵐ ζ ∂μ, ζ ∈ μ.support := Measure.measure_compl_support
  have hae : ∀ᵐ ζ ∂μ, ε ≤ (u * f ζ).re :=
    hsupp_ae.mono fun ζ hζ ↦ mem_rotatedHalfPlane_iff.mp (hsupp hζ)
  have hle : ∫ _, ε ∂μ ≤ ∫ ζ, (u * f ζ).re ∂μ :=
    integral_mono_ae (integrable_const ε) (Complex.reCLM.integrable_comp hg_int) hae
  rw [integral_const, smul_eq_mul, hre_zero] at hle
  have huniv_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ_ne) (measure_ne_top μ Set.univ)
  linarith [mul_pos huniv_pos hε]

/-- No non-zero positive Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$ has support
contained in $f^{-1}(H_\varepsilon^\theta)$ for any $f \in A_{\vec{0}}(\mathbb{T}^n)$,
$\varepsilon > 0$, and $\theta \in \mathbb{R}$. -/
theorem not_support_subset_preimage_rotatedHalfPlane_of_isPosAnnihilatingMeasure {n : ℕ}
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0)
    (hμ : IsPosAnnihilatingMeasure
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ)
    {f : C(Fin n → Circle, ℂ)} (hf : f ∈ polydiscZeroAxesSubmodule n)
    {ε : ℝ} (θ : ℝ) (hε : 0 < ε) :
    ¬ μ.support ⊆ f ⁻¹' rotatedHalfPlane ε θ := fun hsupp ↦ by
  rw [isPosAnnihilatingMeasure_iff] at hμ
  obtain ⟨hfin, hann⟩ := hμ
  exact integral_ne_zero_of_support_subset_preimage_rotatedHalfPlane f hμ_ne θ hε hsupp (hann f hf)

/-- For $n \ge 2$, no non-zero positive RP-measure on $\mathbb{T}^n$ has support contained in
$T_n^{-1}(f^{-1}(H_\varepsilon^\theta))$ for any $f \in A_{\vec{0}}(\mathbb{T}^n)$,
$\varepsilon > 0$, and $\theta \in \mathbb{R}$. -/
theorem not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ)
    {f : C(Fin n → Circle, ℂ)} (hf : f ∈ polydiscZeroAxesSubmodule n)
    {ε : ℝ} (θ : ℝ) (hε : 0 < ε) :
    ¬ μ.support ⊆ polytorusLastConj n ⁻¹' (f ⁻¹' rotatedHalfPlane ε θ) :=
  no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure hn
    (fun _ hν_ne hν ↦
      not_support_subset_preimage_rotatedHalfPlane_of_isPosAnnihilatingMeasure hν_ne hν hf θ hε)
    hμ_ne hμ

/-- For $n \ge 2$, no non-zero positive RP-measure on $\mathbb{T}^n$ has support contained in
$T_n^{-1}(\{\zeta \in \mathbb{T}^n : f(\zeta) = \alpha\})$ for any
$f \in A_{\vec{0}}(\mathbb{T}^n)$ and $\alpha \ne 0$. -/
theorem not_support_subset_preimage_levelSet_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ)
    {f : C(Fin n → Circle, ℂ)} (hf : f ∈ polydiscZeroAxesSubmodule n)
    {α : ℂ} (hα : α ≠ 0) :
    ¬ μ.support ⊆ polytorusLastConj n ⁻¹' {ζ : Fin n → Circle | f ζ = α} :=
  no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure hn
    (fun _ hν_ne hν ↦ not_support_subset_levelSet_of_isPosAnnihilatingMeasure hν_ne hν hf hα)
    hμ_ne hμ

end HalfPlaneObstructions

/-! ### Bidisc Linear-Arc and Slope-Strip Support Exclusions -/

section BidiscExamples

/-- For integers $k, m \ge 1$, angle $\theta \in \mathbb{R}$, and half-width $0 \le w < \pi / 2$,
no non-zero positive RP-measure on $\mathbb{T}^2$ has support contained in
`bidiscLinearArcSet k m θ w`. -/
theorem not_support_subset_bidiscLinearArcSet_of_isPosRPMeasure {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (θ : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi / 2)
    {μ : Measure (Fin 2 → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    ¬ μ.support ⊆ bidiscLinearArcSet k m θ w := fun hsupp ↦ by
  let f : C(Fin 2 → Circle, ℂ) := polytorusMonomial fun i ↦ (![k, m] i : ℤ)
  have hf : f ∈ polydiscZeroAxesSubmodule 2 :=
    polytorusPosMonomial_mem_polydiscZeroAxesSubmodule fun i ↦ by
      fin_cases i <;> simp [hk, hm]
  have hcos_pos : 0 < Real.cos w :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans_le hw0, hw⟩
  refine not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure (by decide) hμ_ne hμ hf θ
    hcos_pos (hsupp.trans fun ζ hζ ↦ ?_)
  rw [mem_bidiscLinearArcSet_iff] at hζ
  obtain ⟨v₁, v₂, rfl, ω, ⟨hω_lo, hω_hi⟩, hω_exp⟩ := hζ
  rw [mem_preimage, mem_preimage, mem_rotatedHalfPlane_iff]
  have hconj : polytorusLastConj 2 (polytorusExpCover 2 ![v₁, -v₂]) =
      polytorusExpCover 2 ![v₁, v₂] := by
    ext i
    fin_cases i <;> simp
  have hf_val : f (polytorusExpCover 2 ![v₁, v₂]) = Complex.exp (Complex.I * ω) := by
    dsimp only [f]
    rw [polytorusMonomial_apply, Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      polytorusExpCover_apply, zpow_natCast, Circle.coe_exp, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    rw [← hω_exp]
    congr 1
    push_cast
    ring
  rw [hconj, hf_val]
  have hprod : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * ω) =
      Complex.exp (((ω - θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (ω - θ)]
  have habs_le : |ω - θ| ≤ w := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, habs_le.trans (hw.le.trans (half_le_self Real.pi_pos.le))⟩
    ⟨hw0, hw.le.trans (half_le_self Real.pi_pos.le)⟩ habs_le

/-- For any integer $k \ge 1$, angle $\theta \in \mathbb{R}$, and half-width $0 \le w < \pi / 2$,
no non-zero positive RP-measure on $\mathbb{T}^2$ has support contained in the positive-slope
strip $\{\Phi(v_1, k v_1 - \omega) : v_1 \in [0, 2\pi),\, \omega \in [\theta - w, \theta + w]\}$. -/
theorem not_support_subset_bidiscSlopeStrip_of_isPosRPMeasure {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < Real.pi / 2)
    {μ : Measure (Fin 2 → Circle)} (hμ_ne : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    ¬ μ.support ⊆ {ζ : Fin 2 → Circle |
      ∃ v₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ ω ∈ Set.Icc (θ - w) (θ + w),
        ζ = polytorusExpCover 2 ![v₁, (k : ℝ) * v₁ - ω]} := fun hsupp ↦ by
  refine not_support_subset_bidiscLinearArcSet_of_isPosRPMeasure hk le_rfl θ hw0 hw hμ_ne hμ
    (hsupp.trans fun ζ hζ ↦ ?_)
  obtain ⟨v₁, _, ω, hω, rfl⟩ := hζ
  rw [mem_bidiscLinearArcSet_iff]
  refine ⟨v₁, ω - (k : ℝ) * v₁, ?_, ω, hω, ?_⟩
  · congr 1; ext i; fin_cases i <;> simp
  · congr 2; push_cast; ring

end BidiscExamples

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- At dimension $n = 1$, the unit point mass $\nu = \delta_1$ is a non-zero positive RP-measure
whose support is contained in $T_1^{-1}(z_1^{-1}(H_{1/2}^0))$ for the zero-axes coordinate function
$z_1 \in A_{\vec{0}}(\mathbb{T}^1)$, $\varepsilon = 1/2 > 0$, and $\theta = 0 \in [0, 2\pi)$. -/
theorem exists_counterexample_support_of_rp_dim_one :
    ∃ (ν : Measure (Fin 1 → Circle)) (f : C(Fin 1 → Circle, ℂ)) (ε θ : ℝ),
      ν ≠ 0 ∧ IsPosRPMeasure ν ∧
      f ∈ polydiscZeroAxesSubmodule 1 ∧
      0 < ε ∧ θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      ν.support ⊆ polytorusLastConj 1 ⁻¹' (f ⁻¹' rotatedHalfPlane ε θ) := by
  refine ⟨Measure.dirac 1, polytorusDiagChar 1, 1 / 2, 0,
    Measure.dirac_ne_zero, isPosRPMeasure_dirac_one,
    mem_polydiscZeroAxesSubmodule_iff.mpr
      ⟨1, (polydiscBoundaryAlg 1).one_mem, (mul_one _).symm⟩,
    by norm_num, ⟨le_rfl, mul_pos zero_lt_two Real.pi_pos⟩, ?_⟩
  have hone_mem : (1 : Fin 1 → Circle) ∈ polytorusLastConj 1 ⁻¹'
      (polytorusDiagChar 1 ⁻¹' rotatedHalfPlane (1 / 2) 0) := by
    have hconj1 : polytorusLastConj 1 1 = 1 := by ext i; simp
    rw [mem_preimage, hconj1, mem_preimage, polytorusDiagChar_apply, Fin.prod_univ_one,
      Pi.one_apply, Circle.coe_one, mem_rotatedHalfPlane_iff]
    norm_num
  refine (Measure.support_subset_of_isClosed isClosed_singleton ?_).trans
    (singleton_subset_iff.mpr hone_mem)
  rw [mem_ae_iff, Measure.dirac_apply' 1 isClosed_singleton.isOpen_compl.measurableSet]
  simp

/-- For every dimension $n \in \mathbb{N}$ and every subset $E \subseteq \mathbb{T}^n$, the zero
measure on $\mathbb{T}^n$ is a positive RP-measure whose support is contained in $E$. -/
theorem isPosRPMeasure_zero_and_support_subset (n : ℕ) (E : Set (Fin n → Circle)) :
    IsPosRPMeasure (0 : Measure (Fin n → Circle)) ∧
      (0 : Measure (Fin n → Circle)).support ⊆ E := by
  refine ⟨isPosRPMeasure_iff_forall_isMixedMultiIndex.mpr fun _ _ ↦ integral_zero_measure _, ?_⟩
  rw [Measure.support_zero]
  exact empty_subset E

end ErrataCounterexamples

end Papers.arxiv_2304_03072
