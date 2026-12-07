module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Defant, D. Galicer, M. Mansilla, M.
   Mastyło, S. Muro, "Projection constants for spaces of Dirichlet polynomials",
   arXiv:2302.00231, https://arxiv.org/abs/2302.00231, DOI:
   https://doi.org/10.1007/s00208-023-02781-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
public import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.CompactAbelianProjection.PolytorusAsymptotics
public import PaperLib.Analysis.CompactAbelianProjection.RudinAveraging
public import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial
public import PaperLib.Analysis.CompactAbelianProjection.Weissler
public import Papers.arxiv_2302_00231.DirichletPolynomials

/-!
# Comparing Sidon Constants and Projection Constants

Section 4 (lines 1641–1778) of Defant, Galicer, Mansilla, Mastyło, and Muro,
*Projection constants for spaces of Dirichlet polynomials*
(`main.tex`, `arXiv:2302.00231`), formalized directly on
`PaperLib.Analysis.CompactAbelianProjection.*` and
`Papers.arxiv_2302_00231.DirichletPolynomials`.

## Main declarations

- `Papers.arxiv_2302_00231.sidonConstant_eq_monomialBasisConstant_trigPoly`,
  `Papers.arxiv_2302_00231.sidonConstant_eq_iSup_unimodular_trigPoly`,
  `Papers.arxiv_2302_00231.sum_norm_le_sidonConstant_mul_norm`,
  `Papers.arxiv_2302_00231.sidonConstant_le_iff_forall_sum_norm_le`,
  `Papers.arxiv_2302_00231.sidonConstant_polytorus_eq_unconditional`,
  `Papers.arxiv_2302_00231.sidonConstant_analyticCircle_one_to_d_bounds`,
  `Papers.arxiv_2302_00231.sidonConstant_analyticCircle_zero_to_d_bounds`,
  `Papers.arxiv_2302_00231.projectionConstant_analyticCircle_one_to_d`,
  `Papers.arxiv_2302_00231.projectionConstant_analyticCircle_one_to_d_vs_zero_to_d`,
  `Papers.arxiv_2302_00231.smoothBoundedSumExpFinset_one_two_witness`,
  `Papers.arxiv_2302_00231.sidon_polytorus_m_eq_one_refutation`,
  `Papers.arxiv_2302_00231.sidon_vs_pred_projection_polytorus_hypercontractive`,
  `Papers.arxiv_2302_00231.monomialBasisConstant_ordinary_boundedSumExp_equiv_pred`,
  `Papers.arxiv_2302_00231.monomialBasisConstant_ordinary_eq_dirichletSidonConstant`,
  `Papers.arxiv_2302_00231.ordinaryLe_sidon_asymptotic_vs_projection`,
  `Papers.arxiv_2302_00231.ordinaryOmegaShell_sidon_vs_projection`.

## Source correspondence (`main.tex`, L1641–1778)

- Eq. (27) and unconditionality display (L1643–1663):
  `sidonConstant_eq_monomialBasisConstant_trigPoly`, `sidonConstant_eq_iSup_unimodular_trigPoly`,
  `sum_norm_le_sidonConstant_mul_norm`, `sidonConstant_le_iff_forall_sum_norm_le`,
  `sidonConstant_polytorus_eq_unconditional`.
- Univariate analytic Sidon displays and 1D contrast (L1674–1698):
  `sidonConstant_analyticCircle_one_to_d_bounds`,
  `sidonConstant_analyticCircle_zero_to_d_bounds`,
  `projectionConstant_analyticCircle_one_to_d`,
  `projectionConstant_analyticCircle_one_to_d_vs_zero_to_d`.
- Eq. (28) and Bohr transfer (L1703–1739): `smoothBoundedSumExpFinset_one_two_witness`,
  `sidon_polytorus_m_eq_one_refutation`, `sidon_vs_pred_projection_polytorus_hypercontractive`,
  `monomialBasisConstant_ordinary_boundedSumExp_equiv_pred`.
- Full-interval DFOOS asymptotic display and homogeneous shells (L1591–1594, L1742–1776):
  `monomialBasisConstant_ordinary_eq_dirichletSidonConstant`,
  `ordinaryLe_sidon_asymptotic_vs_projection`, `ordinaryOmegaShell_sidon_vs_projection`.

## Formalization Notes

5. **Hypercontractive binomial shift (Eq. (28), L1706–1717 & L1734–1738; Note 5 in
   `README.md#formalization-notes`)**: L1706 claims
   $\chi_{\mathrm{mon}}(\mathrm{Trig}_{\le m}(\mathbb{T}^n)) \sim_{C^m} \sqrt{\binom{n+m}{m}}$
   and L1736–1737 repeats $\sqrt{\binom{n+m}{m}}$ (writing $N_1(m,n)$ for $N_1(\le m,n)$); both
   fail at $m=1$ (`sidon_polytorus_m_eq_one_refutation`). Sharp scaling for $m,n \ge 1$ uses
   $\sqrt{\binom{n+m-1}{m-1}}$ and $\lambda_{\mathbb{C}}(\mathrm{Trig}_{\le m-1}(\mathbb{T}^n))$
   (`sidon_vs_pred_projection_polytorus_hypercontractive`,
   `monomialBasisConstant_ordinary_boundedSumExp_equiv_pred`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open NormedSpace (projectionConstant)
open PaperLib
open PaperLib.PontryaginDual (trigPolySubmodule)
open PontryaginDual (sidonConstant torusSpectrum analyticCircleSpectrum
  analyticCircleSpectrumZero)
open DirichletPolynomial (monomialBasisConstant ordinarySubmodule ordinaryLeSubmodule
  posNatCutoffFinset)
open DirichletGroup (injective_log_posNat)
open SteinhausMultiplicative (dirichletSidonConstant omegaShell)
open scoped ENNReal lp

namespace Papers.arxiv_2302_00231

/-! ### 1. Sidon Constant and Unconditional Monomial Basis Constant -/

section SidonUnconditional
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Equality `PontryaginDual.sidonConstant Γ = ‖(trigPolyUnconditionalBasis Γ).multiplier‖`. -/
theorem sidonConstant_eq_monomialBasisConstant_trigPoly (Γ : Finset (PontryaginDual G)) :
    sidonConstant Γ = ‖(PontryaginDual.trigPolyUnconditionalBasis Γ).multiplier‖ :=
  PontryaginDual.sidonConstant_eq_norm_multiplier Γ

/-- Unimodular multiplier supremum characterization of `PontryaginDual.sidonConstant Γ`. -/
theorem sidonConstant_eq_iSup_unimodular_trigPoly {Γ : Finset (PontryaginDual G)}
    (hΓ : Γ.Nonempty) : sidonConstant Γ = ⨆ a : {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1},
      ‖(PontryaginDual.trigPolyUnconditionalBasis Γ).multiplier a.1‖ :=
  PontryaginDual.sidonConstant_eq_iSup_unimodular_multiplier hΓ

/-- Sidon coefficient-sum inequality for $\sum_{\gamma \in \Gamma} c_\gamma \gamma$ on `G`. -/
theorem sum_norm_le_sidonConstant_mul_norm (Γ : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) : ∑ γ ∈ Γ, ‖c γ‖ ≤
      sidonConstant Γ * ‖(∑ γ ∈ Γ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ))‖ := by
  classical
  let p : trigPolySubmodule Γ := ⟨∑ γ ∈ Γ, c γ • PontryaginDual.toContinuousMap γ,
    PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule Γ c⟩
  have hsum : ∑ γ ∈ Γ, ‖c γ‖ = ∑ γ ∈ Γ, ‖PontryaginDual.fourierCoeff (p : C(G, ℂ)) γ‖ :=
    Finset.sum_congr rfl fun γ hγ ↦ by
      change _ = ‖PontryaginDual.fourierCoeff
        ((∑ χ ∈ Γ, c χ • PontryaginDual.toContinuousMap χ : C(G, ℂ)) : G → ℂ) γ‖
      rw [PontryaginDual.fourierCoeff_sum_smul_toContinuousMap]; simp only [hγ, ↓reduceIte]
  rw [hsum]; exact PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm p

/-- Tight characterization of `PontryaginDual.sidonConstant Γ ≤ C` (`0 ≤ C`). -/
theorem sidonConstant_le_iff_forall_sum_norm_le {Γ : Finset (PontryaginDual G)} {C : ℝ}
    (hC : 0 ≤ C) : sidonConstant Γ ≤ C ↔ ∀ c : PontryaginDual G → ℂ,
      ∑ γ ∈ Γ, ‖c γ‖ ≤ C * ‖(∑ γ ∈ Γ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ))‖ := by
  refine ⟨fun h c ↦ (sum_norm_le_sidonConstant_mul_norm Γ c).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun hc ↦ ?_⟩
  rw [PontryaginDual.sidonConstant_le_iff hC]; intro p
  have hb := hc (PontryaginDual.fourierCoeff (p : C(G, ℂ)))
  rwa [← PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.2] at hb

end SidonUnconditional

/-- Polytorus equality `sidonConstant (torusSpectrum Γ) = ‖multiplier‖`. -/
theorem sidonConstant_polytorus_eq_unconditional {n : ℕ} (Γ : Finset (Fin n → ℤ)) :
    sidonConstant (torusSpectrum Γ) =
      ‖(PontryaginDual.trigPolyUnconditionalBasis (torusSpectrum Γ)).multiplier‖ :=
  PontryaginDual.sidonConstant_eq_norm_multiplier (torusSpectrum Γ)

/-! ### 2. Univariate Analytic Contrast: Sidon vs Projection Constants -/

/-- **Rudin–Shapiro and Parseval bounds** on $\{1, \dots, d\}$ ($d \ge 1$). -/
theorem sidonConstant_analyticCircle_one_to_d_bounds {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) / √2 ≤ sidonConstant (analyticCircleSpectrum d) ∧
      sidonConstant (analyticCircleSpectrum d) ≤ √(d : ℝ) :=
  let h := PontryaginDual.sidonConstant_analyticCircleSpectrum_bounds hd; ⟨h.1, h.2.2⟩

/-- **Fejér–Zadoff–Chu and Szász two-sided bounds** on $\{0, \dots, d\}$ ($d \ge 1$):
$\sqrt{d}/\sqrt{2} \le \mathrm{Sid}(\{0, \dots, d\}) \le \sqrt{d}$. -/
theorem sidonConstant_analyticCircle_zero_to_d_bounds {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) / √2 ≤ sidonConstant (analyticCircleSpectrumZero d) ∧
      sidonConstant (analyticCircleSpectrumZero d) ≤ √(d : ℝ) :=
  ⟨(PontryaginDual.sidonConstant_analyticCircleSpectrumZero_elementary_bounds hd).1,
    PontryaginDual.sidonConstant_analyticCircleSpectrumZero_le_sqrt hd⟩

/-- Exact shift identity $\lambda_{\mathbb{C}}(\mathrm{Trig}_{\{1,\dots,d\}}(\mathbb{T})) =
L_{d - 1}^+$ for all $d \ge 1$. -/
theorem projectionConstant_analyticCircle_one_to_d {d : ℕ} (hd : 1 ≤ d) :
    projectionConstant ℂ (trigPolySubmodule (analyticCircleSpectrum d)) =
      ENNReal.ofReal (Circle.analyticLebesgueConst (d - 1)) := by
  rw [PontryaginDual.projectionConstant_trigPolySubmodule, Circle.analyticLebesgueConst_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  rw [PontryaginDual.dirichletKernel_apply, PontryaginDual.analyticCircleSpectrum_def,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, PontryaginDual.zpowHom_apply, Circle.coe_zpow]
  have hsum : ∑ k ∈ Finset.Icc (1 : ℤ) (d : ℤ), (z : ℂ) ^ k =
      (z : ℂ) * Circle.analyticDirichletKernel (d - 1) z := by
    rw [Circle.analyticDirichletKernel_def, show d - 1 + 1 = d by omega, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k - 1).toNat)
      (fun k hk ↦ Finset.mem_range.mpr (by grind [Finset.mem_Icc.mp hk]))
      (fun a ha b hb hab ↦ by grind [Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb])
      (fun r hr ↦ ⟨(r : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega,
        by grind [Finset.mem_range.mp hr]⟩, by grind⟩) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← zpow_natCast (z : ℂ), ← zpow_one_add₀ (Circle.coe_ne_zero z)]
    exact congrArg ((z : ℂ) ^ ·) (by omega)
  rw [hsum, norm_mul, Circle.norm_coe, one_mul]

/-- **Univariate projection-constant contrast**: both
$\lambda_{\mathbb{C}}(\mathrm{Trig}_{\{1,\dots,d\}}(\mathbb{T}))$ and
$\lambda_{\mathbb{C}}(\mathrm{Trig}_{\{0,\dots,d\}}(\mathbb{T}))$ have order $1 + \log d$
for all $d \ge 1$. -/
theorem projectionConstant_analyticCircle_one_to_d_vs_zero_to_d :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ d : ℕ, 1 ≤ d →
      c₁ * (1 + Real.log (d : ℝ)) ≤
          (projectionConstant ℂ (trigPolySubmodule (analyticCircleSpectrum d))).toReal ∧
        (projectionConstant ℂ (trigPolySubmodule (analyticCircleSpectrum d))).toReal ≤
          c₂ * (1 + Real.log (d : ℝ)) ∧
        c₁ * (1 + Real.log (d : ℝ)) ≤
          (projectionConstant ℂ (trigPolySubmodule (analyticCircleSpectrumZero d))).toReal ∧
        (projectionConstant ℂ (trigPolySubmodule (analyticCircleSpectrumZero d))).toReal ≤
          c₂ * (1 + Real.log (d : ℝ)) := by
  obtain ⟨hpow, c₁, c₂, hc₁, hc₁₂, hbounds⟩ := projectionConstant_ordinary_boundedMaxExp_equiv
  have hL : ∀ m : ℕ, 1 ≤ m → c₁ * (1 + Real.log (m : ℝ)) ≤ Circle.analyticLebesgueConst m ∧
      Circle.analyticLebesgueConst m ≤ c₂ * (1 + Real.log (m : ℝ)) := fun m hm ↦ by
    have hb := hbounds m 1 hm
    rwa [hpow m 1, pow_one, pow_one, pow_one, pow_one,
      ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg m)] at hb
  let c₁' : ℝ := min (c₁ / 2) 1
  let c₂' : ℝ := max c₂ 1
  have hc₁' : 0 < c₁' := lt_min (by positivity) zero_lt_one
  refine ⟨c₁', c₂', hc₁', (min_le_right _ _).trans (le_max_right _ _), fun d hd ↦ ?_⟩
  rw [projectionConstant_analyticCircle_one_to_d hd, PontryaginDual.analyticCircleSpectrumZero_def,
    PontryaginDual.projectionConstant_analyticCircle,
    ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg (d - 1)),
    ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg d)]
  have h1d : 0 ≤ 1 + Real.log (d : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hd))
  obtain ⟨hz_lo, hz_hi⟩ := hL d hd
  have hc₁'_le : c₁' ≤ c₁ := (min_le_left _ _).trans (by linarith)
  have hz_lo' := (mul_le_mul_of_nonneg_right hc₁'_le h1d).trans hz_lo
  have hz_hi' := hz_hi.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) h1d)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.sub_self, Circle.analyticLebesgueConst_zero, Nat.cast_one, Real.log_one,
      add_zero, mul_one] at hz_lo' hz_hi' ⊢
    exact ⟨min_le_right _ _, le_max_right _ _, hz_lo', hz_hi'⟩
  · have hdm1 : 1 ≤ d - 1 := by omega
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h := Real.log_le_log (by positivity)
      (show (d : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : d ≤ 2 * (d - 1)))
    rw [Real.log_mul two_ne_zero (Nat.cast_pos.mpr hdm1).ne'] at h
    obtain ⟨h_lo, h_hi⟩ := hL (d - 1) hdm1
    have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hdm1)
      (show ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) by exact_mod_cast (Nat.sub_le d 1))
    have hlog_nn : 0 ≤ Real.log ((d - 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hdm1)
    refine ⟨?_, (h_hi.trans (mul_le_mul_of_nonneg_left (by linarith) (hc₁.le.trans hc₁₂))).trans
      (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) h1d), hz_lo', hz_hi'⟩
    calc c₁' * (1 + Real.log (d : ℝ))
        ≤ (c₁ / 2) * (2 * (1 + Real.log ((d - 1 : ℕ) : ℝ))) :=
          mul_le_mul (min_le_left _ _) (by linarith) h1d (by positivity)
      _ = c₁ * (1 + Real.log ((d - 1 : ℕ) : ℝ)) := by ring
      _ ≤ Circle.analyticLebesgueConst (d - 1) := h_lo

/-! ### 3. Multivariate Hypercontractive Comparison -/

private lemma image_subtype_one_le {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    (J.subtype (fun n ↦ 1 ≤ n)).image Subtype.val = J := by
  ext n; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hn⟩ ↦ hn, fun hn ↦ ⟨hJ n hn, hn⟩⟩

private lemma primeExpVec_eq_zero_of_mem_smoothBoundedSumExpFinset {m n k : ℕ}
    (hk : k ∈ smoothBoundedSumExpFinset m n) {l : ℕ} (hl : n ≤ l) :
    DirichletGroup.primeExpVec k l = 0 := by
  rw [DirichletGroup.primeExpVec_apply, ← SteinhausMultiplicative.nthPrime_def]
  by_contra hne
  have hmem : SteinhausMultiplicative.nthPrime l ∈ k.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact Int.natCast_ne_zero.mp hne
  obtain ⟨j, hj⟩ := (mem_smoothBoundedSumExpFinset.mp hk).2.1 _ hmem
  have := SteinhausMultiplicative.nthPrime_strictMono.injective hj; omega

private lemma monomialBasisConstant_smoothBoundedSumExpFinset_eq (m n : ℕ) :
    monomialBasisConstant injective_log_posNat
      ((smoothBoundedSumExpFinset m n).subtype (fun k ↦ 1 ≤ k)) =
      sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) := by
  rw [DirichletGroup.monomialBasisConstant_ordinary_eq_torus_sidonConstant (r := n)
      (fun k hk _ hl ↦ primeExpVec_eq_zero_of_mem_smoothBoundedSumExpFinset
        (Finset.mem_subtype.mp hk) hl),
    image_subtype_one_le (fun _ hk ↦ (mem_smoothBoundedSumExpFinset.mp hk).1),
    ordinaryDelta_smoothBoundedSumExpFinset]

private lemma projectionConstant_ordinarySubmodule_smoothBoundedSumExpFinset_eq (m n : ℕ) :
    projectionConstant ℂ (ordinarySubmodule (smoothBoundedSumExpFinset m n)) =
      projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusAnalyticL1Ball m n))) := by
  rw [(DirichletGroup.ordinaryBohrTorusEquiv
      (fun _ hk ↦ (mem_smoothBoundedSumExpFinset.mp hk).1)
      (fun _ hk _ hl ↦ primeExpVec_eq_zero_of_mem_smoothBoundedSumExpFinset
        hk hl)).projectionConstant_eq,
    ordinaryDelta_smoothBoundedSumExpFinset]

/-- Concrete `[Nontrivial]` witness: `smoothBoundedSumExpFinset 1 2 = {1, 2, 3}`, `4` is excluded,
and `ordinarySubmodule (smoothBoundedSumExpFinset 1 2)` is nontrivial. -/
theorem smoothBoundedSumExpFinset_one_two_witness :
    smoothBoundedSumExpFinset 1 2 = {1, 2, 3} ∧ 4 ∉ smoothBoundedSumExpFinset 1 2 ∧
      Nontrivial (ordinarySubmodule (smoothBoundedSumExpFinset 1 2)) := by
  have hp0 := SteinhausMultiplicative.nthPrime_zero
  have hp1 := SteinhausMultiplicative.nthPrime_one
  have hS : smoothBoundedSumExpFinset 1 2 = {1, 2, 3} := by
    ext k; rw [smoothBoundedSumExpFinset_def, Finset.mem_image, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨α, hα, rfl⟩
      rw [mem_torusAnalyticL1Ball, Fin.sum_univ_two] at hα
      have h0 : 0 ≤ α 0 := hα.1 0; have h1 : 0 ≤ α 1 := hα.1 1
      rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, hp0, hp1]
      rcases (by omega : α 0 = 0 ∨ α 0 = 1) with ha0 | ha0 <;>
        rcases (by omega : α 1 = 0 ∨ α 1 = 1) with ha1 | ha1 <;>
        grind
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨fun j ↦ if j = 0 then 1 else 0, mem_torusAnalyticL1Ball.mpr
          ⟨fun j ↦ by fin_cases j <;> norm_num, by simp⟩, by simp [Fin.prod_univ_two, hp0]⟩
      · exact ⟨fun j ↦ if j = 1 then 1 else 0, mem_torusAnalyticL1Ball.mpr
          ⟨fun j ↦ by fin_cases j <;> norm_num, by simp⟩, by simp [Fin.prod_univ_two, hp1]⟩
  refine ⟨hS, by rw [hS]; decide, ?_⟩
  rw [DirichletPolynomial.ordinarySubmodule_def, DirichletPolynomial.nontrivial_submodule_iff, hS]
  exact ⟨1, by simp⟩

/-- **Refutation of $\sqrt{\binom{n + m}{m}}$ Sidon scaling at $m = 1$**: both
$\mathrm{Sid}(\Lambda_1(\le 1, n))$ and $\chi_{\mathrm{mon}}(\mathcal{H}_\infty^{N_1(\le 1, n)})$
equal `1`, whereas $\sqrt{\binom{n + 1}{1}} = \sqrt{n + 1} \to \infty$. -/
theorem sidon_polytorus_m_eq_one_refutation :
    (∀ n : ℕ, sidonConstant (torusSpectrum (torusAnalyticL1Ball 1 n)) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → sidonConstant (torusSpectrum (torusAnalyticL1Sphere 1 n)) = 1) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → √((Nat.choose (n + 1) 1 : ℕ) : ℝ) ≤
      C * sidonConstant (torusSpectrum (torusAnalyticL1Ball 1 n))) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → √((Nat.choose (n + 1) 1 : ℕ) : ℝ) ≤
      C * monomialBasisConstant injective_log_posNat
        ((smoothBoundedSumExpFinset 1 n).subtype (fun k ↦ 1 ≤ k))) := by
  refine ⟨PontryaginDual.sidonConstant_torusAnalyticL1Ball_one,
    fun _ hn ↦ PontryaginDual.sidonConstant_torusAnalyticL1Sphere_one hn,
    PontryaginDual.not_exists_sqrt_choose_le_sidonConstant_torusAnalyticL1Ball_one, ?_⟩
  simp_rw [monomialBasisConstant_smoothBoundedSumExpFinset_eq]
  exact PontryaginDual.not_exists_sqrt_choose_le_sidonConstant_torusAnalyticL1Ball_one

/-- **Sharp hypercontractive polytorus comparison**: for $m, n \ge 1$, both
$\mathrm{Sid}(\Lambda_1(m, n))$ and $\mathrm{Sid}(\Lambda_1(\le m, n))$ are equivalent up to $C^m$
factors to $\sqrt{\binom{n + m - 1}{m - 1}}$,
$\lambda_{\mathbb{C}}(\mathrm{Trig}_{\Lambda_1(\le m - 1, n)}(\mathbb{T}^n))$, and
$((n + m)/m)^{(m - 1)/2}$. -/
theorem sidon_vs_pred_projection_polytorus_hypercontractive :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      let sSph := sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n))
      let sBall := sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))
      let pPred := (projectionConstant ℂ
        (trigPolySubmodule (torusSpectrum (torusAnalyticL1Ball (m - 1) n)))).toReal
      let bPred := √(Nat.choose (n + m - 1) (m - 1) : ℝ)
      let rPow := (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)
      sSph ≤ sBall ∧ (C ^ (-(m : ℤ)) * bPred ≤ sSph ∧ sBall ≤ C ^ m * bPred) ∧
        (C ^ (-(m : ℤ)) * pPred ≤ sSph ∧ sBall ≤ C ^ m * pPred) ∧
        (C ^ (-(m : ℤ)) * rPow ≤ sSph ∧ sBall ≤ C ^ m * rPow) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hchain⟩ := PontryaginDual.bohnenblust_hille_polytorus_sidon_chain
  obtain ⟨C₃, hC₃, hbin⟩ := PontryaginDual.sidonConstant_torusAnalyticL1Ball_equiv_sqrt_choose
  obtain ⟨C₄, hC₄, hint⟩ := PontryaginDual.sidonConstant_torusAnalyticL1Ball_equiv_integral_pred
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hinv : ∀ {K : ℝ} (m : ℕ), 1 ≤ K → K ≤ C → C ^ (-(m : ℤ)) ≤ K ^ (-(m : ℤ)) :=
    fun m hK hKC ↦ by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hK) m) (pow_le_pow_left₀ (by linarith) hKC m)
  refine ⟨C, hC₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun m n hm hn ↦ ?_⟩
  obtain ⟨hr1, hmid, hr2⟩ := hchain m n hm hn; obtain ⟨hb1, _, hb2⟩ := hbin m n hm hn
  obtain ⟨hi1, _, hi2⟩ := hint m n hm hn
  have hp_eq : (projectionConstant ℂ (trigPolySubmodule (torusSpectrum
      (torusAnalyticL1Ball (m - 1) n)))).toReal = ∫ z : Fin n → Circle,
        ‖∑ α ∈ torusAnalyticL1Ball (m - 1) n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) := by
    rw [PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hmid, ⟨(mul_le_mul_of_nonneg_right (hinv m hC₃ hC3) (by positivity)).trans hb1,
      hb2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) hC3 m) (by positivity))⟩,
    ⟨by rw [hp_eq]; exact (mul_le_mul_of_nonneg_right (hinv m hC₄ hC4) (by positivity)).trans hi1,
      by rw [hp_eq]; exact hi2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) hC4 m) (by positivity))⟩,
    ⟨(mul_le_mul_of_nonneg_right (hinv m hC₁ hC1) (by positivity)).trans hr1,
      hr2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hC2 m)
        (by positivity))⟩⟩

/-- **Ordinary Dirichlet transfer of the hypercontractive equivalence**: for $m, n \ge 1$,
$\chi_{\mathrm{mon}}(\mathcal{H}_\infty^{N_1(\le m, n)})$ equals $\mathrm{Sid}(\Lambda_1(\le m, n))$
and is equivalent up to $C^m$ factors to both
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_1(\le m - 1, n)})$ and
$\sqrt{\binom{n + m - 1}{m - 1}}$. -/
theorem monomialBasisConstant_ordinary_boundedSumExp_equiv_pred :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      let chi := monomialBasisConstant injective_log_posNat
        ((smoothBoundedSumExpFinset m n).subtype (fun k ↦ 1 ≤ k))
      let pPred := (projectionConstant ℂ
        (ordinarySubmodule (smoothBoundedSumExpFinset (m - 1) n))).toReal
      let bPred := √(Nat.choose (n + m - 1) (m - 1) : ℝ)
      chi = sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ∧
        (C ^ (-(m : ℤ)) * pPred ≤ chi ∧ chi ≤ C ^ m * pPred) ∧
        (C ^ (-(m : ℤ)) * bPred ≤ chi ∧ chi ≤ C ^ m * bPred) := by
  obtain ⟨C, hC, hpol⟩ := sidon_vs_pred_projection_polytorus_hypercontractive
  refine ⟨C, hC, fun m n hm hn ↦ ?_⟩
  obtain ⟨hmid, ⟨hb1, hb2⟩, ⟨hp1, hp2⟩, _⟩ := hpol m n hm hn
  dsimp only; rw [monomialBasisConstant_smoothBoundedSumExpFinset_eq,
    projectionConstant_ordinarySubmodule_smoothBoundedSumExpFinset_eq]
  exact ⟨rfl, ⟨hp1.trans hmid, hp2⟩, ⟨hb1.trans hmid, hb2⟩⟩

/-! ### 4. Ordinary Dirichlet Polynomials: Full-Interval and $m$-Homogeneous Comparisons -/

private lemma truncExpVec_eq_ordinaryPrimeExpTrunc (r n : ℕ) :
    SteinhausMultiplicative.truncExpVec r n = DirichletGroup.ordinaryPrimeExpTrunc r n := by
  ext j; rw [SteinhausMultiplicative.truncExpVec_apply, DirichletGroup.ordinaryPrimeExpTrunc_apply,
    SteinhausMultiplicative.primeExpFinsupp_apply, SteinhausMultiplicative.nthPrime_def,
    DirichletGroup.primeExpVec_apply]

private lemma primeExpFinsupp_eq_zero_iff (n k : ℕ) :
    SteinhausMultiplicative.primeExpFinsupp n k = 0 ↔ DirichletGroup.primeExpVec n k = 0 := by
  rw [SteinhausMultiplicative.primeExpFinsupp_apply, SteinhausMultiplicative.nthPrime_def,
    DirichletGroup.primeExpVec_apply]

/-- Exact identification between `DirichletPolynomial.monomialBasisConstant` on
`Jpos : Finset {n : ℕ // 1 ≤ n}` and `SteinhausMultiplicative.dirichletSidonConstant` on
`Jpos.image Subtype.val`. -/
theorem monomialBasisConstant_ordinary_eq_dirichletSidonConstant
    (Jpos : Finset {n : ℕ // 1 ≤ n}) :
    monomialBasisConstant injective_log_posNat Jpos =
      dirichletSidonConstant (Jpos.image Subtype.val) := by
  classical
  obtain ⟨r, hr⟩ := SteinhausMultiplicative.exists_prime_index_bound (Jpos.image Subtype.val)
  have hr' : ∀ n ∈ Jpos, ∀ k ≥ r, DirichletGroup.primeExpVec n.1 k = 0 := fun n hn k hk ↦
    (primeExpFinsupp_eq_zero_iff n.1 k).mp (hr n.1 (Finset.mem_image_of_mem Subtype.val hn) k hk)
  have himg := (DirichletGroup.ordinaryDelta_def r (Jpos.image Subtype.val)).symm ▸
    Finset.image_congr fun n _ ↦ truncExpVec_eq_ordinaryPrimeExpTrunc r n
  rw [DirichletGroup.monomialBasisConstant_ordinary_eq_torus_sidonConstant hr',
    SteinhausMultiplicative.dirichletSidonConstant_eq_torus_sidonConstant hr, himg]

/-- **Full-interval ordinary Dirichlet Sidon asymptotic vs Harper's projection constant**:
finite-prime polytorus equalities on $\mathbb{T}^{\pi(\lfloor x \rfloor)}$ for both
$\chi_{\mathrm{mon}}(\mathcal{H}_\infty^{\le x})$ and
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le x})$, the logarithmic Sidon asymptotic
$\log(\sqrt{x} / \chi_{\mathrm{mon}}(\mathcal{H}_\infty^{\le x})) /
\sqrt{\log x \log\log x} \to 1 / \sqrt{2}$, and Harper's projection-constant bounds
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le x}) \asymp \sqrt{x} / (\log\log x)^{1/4}$ for
$x \ge 16$. -/
theorem ordinaryLe_sidon_asymptotic_vs_projection :
    (∀ x : ℝ,
      let r := Nat.primeCounting ⌊x⌋₊
      let Δ := DirichletGroup.ordinaryDelta r (posNatCutoffFinset x)
      monomialBasisConstant injective_log_posNat
          ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)) =
        sidonConstant (torusSpectrum Δ) ∧
      monomialBasisConstant injective_log_posNat
          ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)) =
        dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) ∧
      projectionConstant ℂ (ordinaryLeSubmodule x) =
        projectionConstant ℂ (trigPolySubmodule (torusSpectrum Δ))) ∧
    Tendsto (fun x : ℝ ↦ Real.log (√x / dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊)) /
        √(Real.log x * Real.log (Real.log x))) atTop (𝓝 (1 / √2)) ∧
    Tendsto (fun x : ℝ ↦ Real.log (√x / monomialBasisConstant injective_log_posNat
          ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n))) /
        √(Real.log x * Real.log (Real.log x))) atTop (𝓝 (1 / √2)) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 16 ≤ x →
      c * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) ≤
          (projectionConstant ℂ (ordinaryLeSubmodule x)).toReal ∧
        (projectionConstant ℂ (ordinaryLeSubmodule x)).toReal ≤
          C * √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4) := by
  have himg : ∀ x : ℝ,
      ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)).image Subtype.val = posNatCutoffFinset x :=
    fun x ↦ image_subtype_one_le fun _ hn ↦ (DirichletPolynomial.mem_posNatCutoffFinset.mp hn).1
  have hmon_dir : ∀ x : ℝ, monomialBasisConstant injective_log_posNat
      ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)) =
      dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) := fun x ↦ by
    rw [monomialBasisConstant_ordinary_eq_dirichletSidonConstant, himg x,
      DirichletPolynomial.posNatCutoffFinset_def]
  have htorus : ∀ x : ℝ,
      let r := Nat.primeCounting ⌊x⌋₊
      let Δ := DirichletGroup.ordinaryDelta r (posNatCutoffFinset x)
      monomialBasisConstant injective_log_posNat
          ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)) =
        sidonConstant (torusSpectrum Δ) ∧
      monomialBasisConstant injective_log_posNat
          ((posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n)) =
        dirichletSidonConstant (Finset.Icc 1 ⌊x⌋₊) ∧
      projectionConstant ℂ (ordinaryLeSubmodule x) =
        projectionConstant ℂ (trigPolySubmodule (torusSpectrum Δ)) := fun x ↦ by
    have hr : ∀ n ∈ (posNatCutoffFinset x).subtype (fun n ↦ 1 ≤ n),
        ∀ k ≥ Nat.primeCounting ⌊x⌋₊, DirichletGroup.primeExpVec n.1 k = 0 := fun n hn k hk ↦ by
      have hn' := Finset.mem_subtype.mp hn
      rw [DirichletPolynomial.posNatCutoffFinset_def, Finset.mem_Icc] at hn'
      exact (primeExpFinsupp_eq_zero_iff n.1 k).mp
        (SteinhausMultiplicative.primeExpFinsupp_eq_zero_of_le hn'.2 hk)
    refine ⟨?_, hmon_dir x, (ordinaryLeBohrEquiv x).projectionConstant_eq⟩
    rw [DirichletGroup.monomialBasisConstant_ordinary_eq_torus_sidonConstant hr, himg x]
  obtain ⟨⟨c, C, hc, hcC, hh⟩, _⟩ := projectionConstant_ordinaryLe_harper_bounds
  exact ⟨htorus, SteinhausMultiplicative.dfos_dirichlet_sidon_asymptotic,
    by simpa only [hmon_dir] using SteinhausMultiplicative.dfos_dirichlet_sidon_asymptotic,
    c, C, hc, hcC, fun x hx ↦ by simpa only [mul_div_assoc] using hh x hx⟩

/-- **$m$-Homogeneous ordinary Dirichlet Sidon vs projection constant comparison** ($m \ge 1$):
finite-prime polytorus equalities on $\mathbb{T}^{\pi(N_1(m, x))}$ and countable-torus equality for
$\chi_{\mathrm{mon}}(\mathcal{H}_\infty^{N_1(m, x)})$ and
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_1(m, x)})$, Balasubramanian–Calado–Queffélec Sidon
bounds, and fixed-$m$ projection-constant bounds on `omegaShell m x` under standard Lean
axioms. -/
theorem ordinaryOmegaShell_sidon_vs_projection {m : ℕ} (hm : 1 ≤ m) :
    (∀ x : ℝ,
      let r := primeCountingFinset (omegaShell m x)
      let Δ := DirichletGroup.ordinaryDelta r (omegaShell m x)
      monomialBasisConstant injective_log_posNat
          ((omegaShell m x).subtype (fun n ↦ 1 ≤ n)) =
        sidonConstant (torusSpectrum Δ) ∧
      monomialBasisConstant injective_log_posNat
          ((omegaShell m x).subtype (fun n ↦ 1 ≤ n)) =
        dirichletSidonConstant (omegaShell m x) ∧
      projectionConstant ℂ (ordinarySubmodule (omegaShell m x)) =
        projectionConstant ℂ (trigPolySubmodule (torusSpectrum Δ))) ∧
    (∃ x₀ c₁ c₂ : ℝ, 3 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₁ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)) ≤
          dirichletSidonConstant (omegaShell m x) ∧
        dirichletSidonConstant (omegaShell m x) ≤
          c₂ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2))) ∧
    (∃ x₁ d₁ d₂ : ℝ, 16 ≤ x₁ ∧ 0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ x : ℝ, x₁ ≤ x →
      d₁ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
          (projectionConstant ℂ (ordinarySubmodule (omegaShell m x))).toReal ∧
        (projectionConstant ℂ (ordinarySubmodule (omegaShell m x))).toReal ≤
          d₂ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) /
            ((m - 1).factorial : ℝ))) := by
  refine ⟨fun x ↦ ?_,
    SteinhausMultiplicative.balasubramanian_calado_queffelec_homogeneous_sidon_bounds m hm,
    (projectionConstant_ordinary_omegaShell_fixed_m hm).1⟩
  have h1 : ∀ n ∈ omegaShell m x, 1 ≤ n :=
    fun _ hn ↦ (SteinhausMultiplicative.mem_omegaShell.mp hn).1
  have hr : ∀ n ∈ omegaShell m x, ∀ k ≥ primeCountingFinset (omegaShell m x),
      DirichletGroup.primeExpVec n k = 0 := fun n hn k hk ↦
    (primeExpFinsupp_eq_zero_iff n k).mp
      (SteinhausMultiplicative.primeExpFinsupp_eq_zero_of_le le_rfl
        ((le_primeCountingFinset hn).trans hk))
  refine ⟨?_, ?_, (DirichletGroup.ordinaryBohrTorusEquiv h1 hr).projectionConstant_eq⟩
  · rw [DirichletGroup.monomialBasisConstant_ordinary_eq_torus_sidonConstant
      (fun n hn ↦ hr n.1 (Finset.mem_subtype.mp hn)), image_subtype_one_le h1]
  · rw [monomialBasisConstant_ordinary_eq_dirichletSidonConstant, image_subtype_one_le h1]

end Papers.arxiv_2302_00231

end

end
