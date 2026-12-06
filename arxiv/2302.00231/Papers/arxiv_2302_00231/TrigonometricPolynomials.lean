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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Projection Constants of Trigonometric Polynomials on Compact Abelian Groups

Formalization of Sections 1.1 and 2 of Andreas Defant, Daniel Galicer, Martín Mansilla,
Mieczysław Mastyło, and Santiago Muro, *Projection constants for spaces of Dirichlet polynomials*
(`main.tex`, `arXiv:2302.00231`), built directly on the shared
harmonic-analysis and projection-constant declarations in
`PaperLib.Analysis.CompactAbelianProjection`.

## Main declarations

- **Section 1.1 ($\ell_1^n(\mathbb{C})$)**:
  `Papers.arxiv_2302_00231.projectionConstant_complex_l1_eq_torus_and_bessel`,
  `Papers.arxiv_2302_00231.tendsto_projectionConstant_complex_l1_div_sqrt`.
- **Sections 2 & 2.1 (Rudin averaging & Fourier projection)**:
  `Papers.arxiv_2302_00231.rudin_averaging_projection`,
  `Papers.arxiv_2302_00231.trigPoly_fourierProjection_unique_and_minimal`.
- **Section 2.2.1 ($\Lambda(2)$-sets, $B_2$-sets, Weissler's inequality, polytorus)**:
  `Papers.arxiv_2302_00231.projectionConstant_trigPoly_of_lambdaTwo`,
  `Papers.arxiv_2302_00231.lambdaTwo_of_card_mul_fiber_le`,
  `Papers.arxiv_2302_00231.lambdaTwo_of_isMulSidon`,
  `Papers.arxiv_2302_00231.projectionConstant_trigPoly_of_card_mul_fiber_le`,
  `Papers.arxiv_2302_00231.projectionConstant_trigPoly_of_isMulSidon`,
  `Papers.arxiv_2302_00231.weissler_polytorus_inequality`,
  `Papers.arxiv_2302_00231.projectionConstant_polytorus_formula`,
  `Papers.arxiv_2302_00231.projectionConstant_polytorus_analytic_bounds`,
  `Papers.arxiv_2302_00231.card_torusAnalyticL1Sphere_eq_and_le`.
- **Section 2.2.2 (Product groups & Lozinski–Kharshiladze variants)**:
  `Papers.arxiv_2302_00231.prop_product_noninjective_counterexample`,
  `Papers.arxiv_2302_00231.projectionConstant_product_zpow_box`,
  `Papers.arxiv_2302_00231.projectionConstant_product_zpow_rect`,
  `Papers.arxiv_2302_00231.lebesgueConst_standard_bounds`,
  `Papers.arxiv_2302_00231.analyticCircle_sub_log_bounded_and_not_tendsto_zero`,
  `Papers.arxiv_2302_00231.projectionConstant_torusSymBox_eq_prod`,
  `Papers.arxiv_2302_00231.projectionConstant_torusAnalyticLInfBall_eq_pow`,
  `Papers.arxiv_2302_00231.projectionConstant_torusAnalyticLInfBall_two_mul`,
  `Papers.arxiv_2302_00231.projectionConstant_torusAnalyticLInfBall_two_mul_add_one_bounds`,
  `Papers.arxiv_2302_00231.projectionConstant_torusAnalyticLInfBall_equiv`,
  `Papers.arxiv_2302_00231.tendsto_projectionConstant_torusSymLInfBall_div_log_pow`,
  `Papers.arxiv_2302_00231.tendsto_projectionConstant_torusAnalyticLInfBall_div_log_pow`.
- **Section 2.2.3 (Spherical Lebesgue constants)**:
  `Papers.arxiv_2302_00231.projectionConstant_spherical_le_sqrt_card`,
  `Papers.arxiv_2302_00231.cor_spherical_dim_one_counterexample`,
  `Papers.arxiv_2302_00231.projectionConstant_spherical_bounds`.

## Source correspondence

Corresponds to `main.tex` (Sections 1.1 & 2, lines 418–1129):
- `\label{kadets1}` (L435–437): `NormedSpace.projectionConstant_le_sqrt_finrank`,
  `Submodule.relativeProjectionConstant_le_sqrt_finrank` (`PaperLib.Analysis.BanachLocalTheory`).
- `\label{grunbuschC-B}` (L451–454), `\label{koenigschuetttomczak}` (L477–480, $p = 1$):
  `projectionConstant_complex_l1_eq_torus_and_bessel`,
  `tendsto_projectionConstant_complex_l1_div_sqrt`.
- `\label{C(G)proj}` (L588–597), `\label{rudy}` (L631–652):
  `trigPoly_fourierProjection_unique_and_minimal`, `rudin_averaging_projection`.
- `\label{corB2}` (L788–794), `\label{B2}` (L813–825):
  `projectionConstant_trigPoly_of_lambdaTwo`, `lambdaTwo_of_card_mul_fiber_le`,
  `lambdaTwo_of_isMulSidon`, `projectionConstant_trigPoly_of_card_mul_fiber_le`,
  `projectionConstant_trigPoly_of_isMulSidon`.
- `\label{weis}` (L831–838), `\label{manydimensionsB}` (L847–856), `\label{cardi}` (L859–863):
  `weissler_polytorus_inequality`, `projectionConstant_polytorus_formula`,
  `projectionConstant_polytorus_analytic_bounds`, `card_torusAnalyticL1Sphere_eq_and_le`.
- `\label{LoKa}` (L875–877), `\label{product}` (L884–895), `\label{product corollary}` (L918–927),
  `\label{Lebconst}` (L940–943), `\label{Lozinski-Kharshiladze}` (L948–954), `\label{LoKha}`
  (L976–987), `\label{limit formula}` (L1016–1025):
  `analyticCircle_sub_log_bounded_and_not_tendsto_zero`, `prop_product_noninjective_counterexample`,
  `projectionConstant_product_zpow_box`, `projectionConstant_product_zpow_rect`,
  `lebesgueConst_standard_bounds`, `projectionConstant_torusSymBox_eq_prod`,
  `projectionConstant_torusAnalyticLInfBall_eq_pow`,
  `projectionConstant_torusAnalyticLInfBall_two_mul`,
  `projectionConstant_torusAnalyticLInfBall_two_mul_add_one_bounds`,
  `projectionConstant_torusAnalyticLInfBall_equiv`,
  `tendsto_projectionConstant_torusSymLInfBall_div_log_pow`,
  `tendsto_projectionConstant_torusAnalyticLInfBall_div_log_pow`.
- `\label{s-set}` (L1067–1078) & unlabelled spherical corollary (L1104–1109):
  `projectionConstant_spherical_le_sqrt_card`, `cor_spherical_dim_one_counterexample`,
  `projectionConstant_spherical_bounds`.

## Formalization Notes

1. **Missing power-injectivity (`\label{product}`, L884–895; `\label{product corollary}`,
   L918–927)**: Forming $E = \{\gamma^\alpha : \alpha \in \prod_j I_j\} \subseteq \widehat{G}$
   collapses duplicate powers unless $k \mapsto \gamma_j^k$ is injective on $I_j$. On
   $G = \mathbb{T}^1$ with $\gamma_1 = 1$, $I_1 = \{-1, 0, 1\}$, $\lambda_{\mathbb{C}}(C_E(G)) = 1
   \ne 3$ (`prop_product_noninjective_counterexample`). Repaired under factorwise
   `Set.InjOn (fun k : ℤ ↦ γ j ^ k) (I j : Set ℤ)` in `projectionConstant_product_zpow_box` and
   `projectionConstant_product_zpow_rect`.
2. **Missing dimension guard $n \ge 2$ in the spherical corollary (L1104–1109)**: At $n = 1$,
   $m^{(n-1)/2} = 1$, whereas $\lambda_{\mathbb{C}}(C_{J_2(\le m, 1)}(\mathbb{T})) = L_m \to \infty$
   (`cor_spherical_dim_one_counterexample`). Repaired for $n \ge 2$ in
   `projectionConstant_spherical_bounds`.
3. **Univariate analytic remainder (`\label{LoKa}`, L875–877)**: For analytic degree-$\le m$
   polynomials on $\mathbb{T}$, $L_m^+ - \frac{4}{\pi^2}\log(m + 1)$ is bounded by $4$ rather than
   $o(1)$ (`analyticCircle_sub_log_bounded_and_not_tendsto_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open NormedSpace (projectionConstant)
open PaperLib
open PaperLib.PontryaginDual (trigPolySubmodule piSpectrum zpowSpectrum fourierProjection)
open PontryaginDual (torusSpectrum torusEuclideanBall)
open scoped ENNReal

namespace Papers.arxiv_2302_00231

/-! ### 1. Complex $\ell_1^n(\mathbb{C})$ Projection Constant -/

/-- Torus-integral and Bessel-integral formulas for $\lambda_{\mathbb{C}}(\ell_1^n(\mathbb{C}))$. -/
theorem projectionConstant_complex_l1_eq_torus_and_bessel (n : ℕ) :
    projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) =
        ENNReal.ofReal (∫ z : Fin n → Circle, ‖∑ k : Fin n, (z k : ℂ)‖
          ∂TauCeti.haarProb (Fin n → Circle)) ∧
      projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ n) / t ^ 2) := by
  have hb := PontryaginDual.projectionConstant_piLp_one_complex n
  exact ⟨hb.trans (congrArg ENNReal.ofReal
    (Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow n).symm), hb⟩

/-- Exact $\frac{\sqrt{\pi}}{2}\sqrt{n}$ limit for $\lambda_{\mathbb{C}}(\ell_1^n(\mathbb{C}))$. -/
theorem tendsto_projectionConstant_complex_l1_div_sqrt :
    Tendsto
      (fun n : ℕ ↦ (projectionConstant ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))).toReal / √(n : ℝ))
      atTop (𝓝 (√Real.pi / 2)) :=
  PontryaginDual.tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt

/-! ### 2. Rudin's Averaging Theorem and Minimal Fourier Projections -/

/-- **Rudin's averaging theorem**: Haar averaging of a continuous linear retraction `Q : Y →L[𝕜] X`
along a strongly continuous representation `π` of a compact Borel group `G` preserving a complete
submodule `X` yields a `G`-equivariant retraction `P` with
$\|P\| \le \|Q\| (\sup_{a \in G} \|\pi(a)\|)^2$, and `X.relativeProjectionConstant = ‖P‖ₑ` when
`π` acts isometrically and `P` is the unique `G`-equivariant retraction onto `X`. -/
theorem rudin_averaging_projection {𝕜 G Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (π : ContRepresentation 𝕜 G Y)
    (hcont : ∀ y : Y, Continuous fun a : G ↦ π a y) (X : Submodule 𝕜 Y) [CompleteSpace X]
    (hinv : ∀ a : G, ∀ x ∈ X, π a x ∈ X) (Q : Y →L[𝕜] X) (hQ : ∀ x : X, Q x = x) :
    let P : Y →L[𝕜] X := π.rudinAverage hcont X hinv Q
    (∀ y : Y, (P y : Y) = ∫ a : G, π a⁻¹ (Q (π a y) : Y) ∂TauCeti.haarProb G) ∧
      (∀ x : X, P x = x) ∧
      (∀ (a : G) (y : Y), (P (π a y) : Y) = π a (P y)) ∧
      ‖P‖ ≤ ‖Q‖ * (⨆ a : G, ‖π a‖) ^ 2 ∧
      ((∀ (a : G) (y : Y), ‖π a y‖ = ‖y‖) →
        (∀ R : Y →L[𝕜] X, (∀ x : X, R x = x) →
          (∀ (a : G) (y : Y), (R (π a y) : Y) = π a (R y)) → R = P) →
        X.relativeProjectionConstant = ‖P‖ₑ) := by
  intro P
  have hret : ∀ x : X, P x = x := π.rudinAverage_retraction hcont X hinv hQ
  exact ⟨π.coe_rudinAverage_apply hcont X hinv Q, hret,
    π.coe_rudinAverage_equivariant hcont X hinv Q, π.norm_rudinAverage_le hcont X hinv Q,
    fun hiso huniq ↦ Submodule.relativeProjectionConstant_eq_of_unique_equivariant
      π hcont hiso X hinv P hret huniq⟩

/-- For any compact commutative topological Borel group `G` and finite spectrum `E`,
`fourierProjection E` is the unique `G`-equivariant retraction onto `trigPolySubmodule E`, and its
norm equals both the projection constant and the Dirichlet-kernel Haar $L^1$ integral. -/
theorem trigPoly_fourierProjection_unique_and_minimal {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (E : Finset (PontryaginDual G)) :
    (∀ p : trigPolySubmodule E, fourierProjection E p = p) ∧
      (∀ (a : G) (f : C(G, ℂ)),
        (fourierProjection E (ContinuousMap.leftRegularRep ℂ G a f) : C(G, ℂ)) =
          ContinuousMap.leftRegularRep ℂ G a (fourierProjection E f)) ∧
      (∀ P : C(G, ℂ) →L[ℂ] trigPolySubmodule E,
        (∀ p : trigPolySubmodule E, P p = p) →
        (∀ (a : G) (f : C(G, ℂ)),
          (P (ContinuousMap.leftRegularRep ℂ G a f) : C(G, ℂ)) =
            ContinuousMap.leftRegularRep ℂ G a (P f)) →
        P = fourierProjection E) ∧
      projectionConstant ℂ (trigPolySubmodule E) = ‖fourierProjection E‖ₑ ∧
      projectionConstant ℂ (trigPolySubmodule E) =
        ENNReal.ofReal (∫ x : G, ‖∑ γ ∈ E, (γ x : ℂ)‖ ∂TauCeti.haarProb G) := by
  refine ⟨PontryaginDual.fourierProjection_retraction E,
    PontryaginDual.fourierProjection_equivariant E,
    fun P hret heq ↦ PontryaginDual.eq_fourierProjection_of_equivariant_retraction P hret heq,
    PontryaginDual.projectionConstant_trigPolySubmodule_eq_norm_fourierProjection E, ?_⟩
  rw [PontryaginDual.projectionConstant_trigPolySubmodule]
  simp_rw [PontryaginDual.dirichletKernel_apply]

/-! ### 3. $\Lambda(2)$-Sets, $B_2$-Sets, Weissler's Inequality, and Polytorus Bounds -/

section LambdaTwoAndWeissler

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Two-sided projection-constant bounds for a finite $\Lambda(2)$-set `E` with constant `C₂ > 0`:
$\sqrt{|E|} / C_2 \le \lambda_{\mathbb{C}}(C_E(G)) \le \sqrt{|E|}$. -/
theorem projectionConstant_trigPoly_of_lambdaTwo {E : Finset (PontryaginDual G)} {C₂ : ℝ}
    (hC₂ : 0 < C₂)
    (hΛ2 : ∀ P : trigPolySubmodule E,
      √(∫ x : G, ‖(P : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
        C₂ * ∫ x : G, ‖(P : C(G, ℂ)) x‖ ∂TauCeti.haarProb G) :
    ENNReal.ofReal (√(E.card : ℝ) / C₂) ≤ projectionConstant ℂ (trigPolySubmodule E) ∧
      projectionConstant ℂ (trigPolySubmodule E) ≤ ENNReal.ofReal √(E.card : ℝ) :=
  ⟨PontryaginDual.ofReal_sqrt_card_div_le_projectionConstant_of_lambdaTwo hC₂ fun c ↦
      hΛ2 ⟨∑ γ ∈ E, c γ • PontryaginDual.toContinuousMap γ,
        PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule E c⟩,
    PontryaginDual.projectionConstant_trigPolySubmodule_le_sqrt_card E⟩

/-- $N$-representation $\Lambda(2)$ inequality on `trigPolySubmodule E`:
$\|P\|_{L^2(\mu_G)} \le \sqrt{N} \|P\|_{L^1(\mu_G)}$. -/
theorem lambdaTwo_of_card_mul_fiber_le
    {E : Finset (PontryaginDual G)} {N : ℕ}
    (hN : ∀ γ : PontryaginDual G,
      Set.ncard {p : PontryaginDual G × PontryaginDual G |
        p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 * p.2 = γ} ≤ N)
    (P : trigPolySubmodule E) :
    √(∫ x : G, ‖(P : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
      √(N : ℝ) * ∫ x : G, ‖(P : C(G, ℂ)) x‖ ∂TauCeti.haarProb G := by
  classical
  have hN' : ∀ γ : PontryaginDual G, ((E ×ˢ E).filter fun p ↦ p.1 * p.2 = γ).card ≤ N := by
    intro γ
    have hcoe : (((E ×ˢ E).filter fun p ↦ p.1 * p.2 = γ : Finset _) :
        Set (PontryaginDual G × PontryaginDual G)) =
        {p : PontryaginDual G × PontryaginDual G | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 * p.2 = γ} := by
      ext p; simp [Finset.mem_product, and_assoc]
    rw [← Set.ncard_coe_finset, hcoe]
    exact hN γ
  have hrep := PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule P.2
  have hbound := PontryaginDual.lambdaTwo_of_card_mul_fiber_le hN'
    (PontryaginDual.fourierCoeff (P : C(G, ℂ)))
  rwa [← hrep] at hbound

/-- Every finite multiplicative Sidon ($B_2$) set `E` satisfies the $\Lambda(2)$ inequality with
constant $\sqrt{2}$ on `trigPolySubmodule E`. -/
theorem lambdaTwo_of_isMulSidon {E : Finset (PontryaginDual G)}
    (hE : IsMulSidon (E : Set (PontryaginDual G))) (P : trigPolySubmodule E) :
    √(∫ x : G, ‖(P : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
      √2 * ∫ x : G, ‖(P : C(G, ℂ)) x‖ ∂TauCeti.haarProb G := by
  classical
  have hfiber : ∀ γ : PontryaginDual G,
      Set.ncard {p : PontryaginDual G × PontryaginDual G |
        p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 * p.2 = γ} ≤ 2 := by
    intro γ
    set F := (E ×ˢ E).filter fun p ↦ p.1 * p.2 = γ
    have hcoe : (F : Set (PontryaginDual G × PontryaginDual G)) =
        {p : PontryaginDual G × PontryaginDual G | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 * p.2 = γ} := by
      ext p; simp [F, Finset.mem_product, and_assoc]
    rw [← hcoe, Set.ncard_coe_finset]
    rcases F.eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
    · simp [hF]
    · have hp₀_mem := Finset.mem_filter.mp hp₀
      have hp₀_prod := Finset.mem_product.mp hp₀_mem.1
      have hsub : F ⊆ ({p₀, (p₀.2, p₀.1)} : Finset _) := fun p hp ↦ by
        have hp_mem := Finset.mem_filter.mp hp
        have hp_prod := Finset.mem_product.mp hp_mem.1
        rcases hE hp_prod.1 hp_prod.2 hp₀_prod.1 hp₀_prod.2 (hp_mem.2.trans hp₀_mem.2.symm) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have h := lambdaTwo_of_card_mul_fiber_le (N := 2) hfiber P
  norm_num at h
  exact h

/-- Two-sided projection-constant bounds for finite $N$-representation spectra (`1 ≤ N`). -/
theorem projectionConstant_trigPoly_of_card_mul_fiber_le
    {E : Finset (PontryaginDual G)} {N : ℕ} (hN_pos : 1 ≤ N)
    (hN : ∀ γ : PontryaginDual G,
      Set.ncard {p : PontryaginDual G × PontryaginDual G |
        p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 * p.2 = γ} ≤ N) :
    ENNReal.ofReal (√(E.card : ℝ) / √(N : ℝ)) ≤ projectionConstant ℂ (trigPolySubmodule E) ∧
      projectionConstant ℂ (trigPolySubmodule E) ≤ ENNReal.ofReal √(E.card : ℝ) :=
  projectionConstant_trigPoly_of_lambdaTwo
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_pos)))
    (lambdaTwo_of_card_mul_fiber_le hN)

/-- Two-sided projection-constant bounds for finite multiplicative Sidon ($B_2$) spectra. -/
theorem projectionConstant_trigPoly_of_isMulSidon {E : Finset (PontryaginDual G)}
    (hE : IsMulSidon (E : Set (PontryaginDual G))) :
    ENNReal.ofReal (√(E.card : ℝ) / √2) ≤ projectionConstant ℂ (trigPolySubmodule E) ∧
      projectionConstant ℂ (trigPolySubmodule E) ≤ ENNReal.ofReal √(E.card : ℝ) :=
  projectionConstant_trigPoly_of_lambdaTwo (Real.sqrt_pos.mpr two_pos)
    (lambdaTwo_of_isMulSidon hE)

private lemma coe_finset_prod_circle {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Circle.coe_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

/-- **Weissler's inequality on the polytorus**: for every analytic trigonometric polynomial `P`
supported on `torusAnalyticL1Ball m n`,
$2^{-m/2} (\int_{\mathbb{T}^n} |P(z)|^2\,dz)^{1/2} \le \int_{\mathbb{T}^n} |P(z)|\,dz$. -/
theorem weissler_polytorus_inequality (m n : ℕ)
    (P : trigPolySubmodule (torusSpectrum (torusAnalyticL1Ball m n))) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) *
        √(∫ z : Fin n → Circle, ‖(P : C(Fin n → Circle, ℂ)) z‖ ^ 2
          ∂TauCeti.haarProb (Fin n → Circle)) ≤
      ∫ z : Fin n → Circle, ‖(P : C(Fin n → Circle, ℂ)) z‖
        ∂TauCeti.haarProb (Fin n → Circle) := by
  let g : C(Fin n → Circle, ℂ) := P
  let S : Finset (Fin n → ℤ) := torusAnalyticL1Ball m n
  let c : (Fin n → ℤ) → ℂ := fun α ↦
    PontryaginDual.fourierCoeff g (PontryaginDual.piChar fun j ↦ PontryaginDual.zpowHom (α j))
  have hP_eval : ∀ z : Fin n → Circle,
      g z = ∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) := fun z ↦ by
    have hrep : g = ∑ γ ∈ torusSpectrum S,
        PontryaginDual.fourierCoeff g γ • PontryaginDual.toContinuousMap γ :=
      PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule P.2
    rw [congrArg (fun f : C(Fin n → Circle, ℂ) ↦ f z) hrep, ContinuousMap.coe_sum,
      Finset.sum_apply, PontryaginDual.torusSpectrum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, ContinuousMap.smul_apply,
      PontryaginDual.toContinuousMap_apply, smul_eq_mul, PontryaginDual.piChar_apply,
      PontryaginDual.zpowHom_apply, coe_finset_prod_circle, Circle.coe_zpow, c]
  change (2 : ℝ) ^ (-(m : ℝ) / 2) *
      √(∫ z : Fin n → Circle, ‖g z‖ ^ 2 ∂TauCeti.haarProb (Fin n → Circle)) ≤
    ∫ z : Fin n → Circle, ‖g z‖ ∂TauCeti.haarProb (Fin n → Circle)
  simp_rw [hP_eval]; rw [Circle.integral_norm_sq_trigPoly_pi S c]
  have hpow : (2 : ℝ) ^ (-(m : ℝ) / 2) = √((2 : ℝ)⁻¹ ^ m) := by
    rw [← show ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (2 : ℝ)⁻¹ ^ m by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
        show -(m : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow],
      Real.sqrt_sq (Real.rpow_nonneg two_pos.le _)]
  rw [hpow, ← Real.sqrt_mul (by positivity), Finset.mul_sum]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun α hα ↦ ?_)).trans
    (Circle.weissler_pi S (fun α hα ↦ (mem_torusAnalyticL1Ball.mp hα).1) c)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (mem_torusAnalyticL1Ball_iff_natAbs.mp hα).2) (sq_nonneg _)

/-- Haar-integral formula for the projection constant of any finite-spectrum subspace on
$\mathbb{T}^n$. -/
theorem projectionConstant_polytorus_formula {n : ℕ} (J : Finset (Fin n → ℤ)) :
    projectionConstant ℂ (trigPolySubmodule (torusSpectrum J)) =
      ENNReal.ofReal (∫ z : Fin n → Circle, ‖∑ α ∈ J, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) :=
  PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum J

/-- Two-sided projection-constant bounds for any finite analytic spectrum
$\Lambda \subseteq \Lambda_1(\le m, n)$ on $\mathbb{T}^n$. -/
theorem projectionConstant_polytorus_analytic_bounds {m n : ℕ} {Λ : Finset (Fin n → ℤ)}
    (hΛ : Λ ⊆ torusAnalyticL1Ball m n) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / 2) * √(Λ.card : ℝ)) ≤
        projectionConstant ℂ (trigPolySubmodule (torusSpectrum Λ)) ∧
      projectionConstant ℂ (trigPolySubmodule (torusSpectrum Λ)) ≤
        ENNReal.ofReal √(Λ.card : ℝ) := by
  rw [PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum]
  have h := Circle.analytic_l1_subset_bounds hΛ
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

/-- Exact binomial cardinality and exponential-power upper bound for `torusAnalyticL1Sphere m n`
(`1 ≤ m`, `1 ≤ n`). -/
theorem card_torusAnalyticL1Sphere_eq_and_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (torusAnalyticL1Sphere m n).card = Nat.choose (n + m - 1) m ∧
      ((torusAnalyticL1Sphere m n).card : ℝ) ≤ Real.exp m * (1 + (n : ℝ) / (m : ℝ)) ^ m := by
  have hcard := card_torusAnalyticL1Sphere m hn
  exact ⟨hcard, hcard ▸ choose_torusAnalyticL1Sphere_le_exp_mul_pow hm hn⟩

end LambdaTwoAndWeissler

/-! ### 4. Products of Groups and Lozinski–Kharshiladze Variants -/

/-- **Counterexample to unguarded cyclic product-group factorization**: on `Fin 1 → Circle` with
`γ _ = 1` and `I = {-1, 0, 1}`, the trigonometric subspace is nontrivial with projection constant
`1`, whereas the product of uncollapsed power-sum integrals equals `3 ≠ 1`. -/
theorem prop_product_noninjective_counterexample :
    let γ : Fin 1 → PontryaginDual Circle := fun _ ↦ 1
    let I : Finset ℤ := Finset.Icc (-(1 : ℤ)) 1
    let E : Finset (PontryaginDual (Fin 1 → Circle)) :=
      piSpectrum fun j : Fin 1 ↦ zpowSpectrum (γ j) I
    Nontrivial (trigPolySubmodule E) ∧
      projectionConstant ℂ (trigPolySubmodule E) = 1 ∧
      (∏ j : Fin 1, ENNReal.ofReal
        (∫ x : Circle, ‖∑ k ∈ I, (γ j x : ℂ) ^ k‖ ∂TauCeti.haarProb Circle)) = 3 ∧
      projectionConstant ℂ (trigPolySubmodule E) ≠
        ∏ j : Fin 1, ENNReal.ofReal
          (∫ x : Circle, ‖∑ k ∈ I, (γ j x : ℂ) ^ k‖ ∂TauCeti.haarProb Circle) := by
  intro γ I E
  have hspec : zpowSpectrum (1 : PontryaginDual Circle) I = {1} :=
    PaperLib.PontryaginDual.zpowSpectrum_one_of_nonempty ⟨0, by simp [I]⟩
  have hproj_circle : projectionConstant ℂ
      (trigPolySubmodule (zpowSpectrum (1 : PontryaginDual Circle) I)) = 1 := by
    rw [hspec, PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule]
    have hnorm1 : ∀ z : Circle,
        ‖PaperLib.PontryaginDual.dirichletKernel ({1} : Finset (PontryaginDual Circle)) z‖ = 1 :=
      fun z ↦ by
        rw [PaperLib.PontryaginDual.dirichletKernel_singleton,
          PontryaginDual.toContinuousMap_apply, PontryaginDual.one_apply,
          Circle.coe_one, norm_one]
    simp_rw [hnorm1]; rw [integral_const]; simp
  have hsum_circle : ∀ z : Circle,
      ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖ = 3 := fun z ↦ by
    have hI3 : ∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k = 3 := by
      simp only [PontryaginDual.one_apply, Circle.coe_one, one_zpow, Finset.sum_const]
      have hcard : I.card = 3 := by decide
      rw [hcard]; norm_num
    rw [hI3]; norm_num
  have hint_circle : ENNReal.ofReal (∫ z : Circle,
      ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖ ∂TauCeti.haarProb Circle) = 3 := by
    simp_rw [hsum_circle]; rw [integral_const]; simp
  have hE_ne : E.Nonempty := ⟨PontryaginDual.piChar fun _ ↦ 1,
    PontryaginDual.mem_piSpectrum_iff.mpr ⟨fun _ ↦ 1, fun _ ↦
      PontryaginDual.mem_zpowSpectrum_iff.mpr ⟨0, by simp [I], zpow_zero _⟩, rfl⟩⟩
  have hproj : projectionConstant ℂ (trigPolySubmodule E) = 1 := by
    rw [PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum, Fin.prod_univ_one]
    dsimp only [γ]; exact hproj_circle
  have hint : (∏ j : Fin 1, ENNReal.ofReal
      (∫ x : Circle, ‖∑ k ∈ I, (γ j x : ℂ) ^ k‖ ∂TauCeti.haarProb Circle)) = 3 := by
    rw [Fin.prod_univ_one]; dsimp only [γ]; exact hint_circle
  exact ⟨PontryaginDual.nontrivial_trigPolySubmodule_iff.mpr hE_ne, hproj, hint, by
    rw [hproj, hint]; norm_num⟩

/-- **Product-group factorization for symmetric cyclic power boxes** under factorwise
power-injectivity on `Finset.Icc (-(m : ℤ)) (m : ℤ)`. -/
theorem projectionConstant_product_zpow_box {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ j, CommGroup (G j)] [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
    [∀ j, CompactSpace (G j)] [∀ j, MeasurableSpace (G j)] [∀ j, BorelSpace (G j)]
    (γ : ∀ j, PontryaginDual (G j)) (m : ℕ)
    (hinj : ∀ j, InjOn (fun k : ℤ ↦ γ j ^ k) (Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ)) :
    projectionConstant ℂ
        (trigPolySubmodule (piSpectrum fun j ↦ zpowSpectrum (γ j) (Finset.Icc (-(m : ℤ)) m))) =
      ∏ j, ENNReal.ofReal
        (∫ x : G j, ‖∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (γ j x : ℂ) ^ k‖
          ∂TauCeti.haarProb (G j)) :=
  PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum_zpowSpectrum
    γ (fun _ ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)) hinj

/-- **Product-group factorization for rectangular cyclic power spectra** under factorwise
power-injectivity on `I j`. -/
theorem projectionConstant_product_zpow_rect {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ j, CommGroup (G j)] [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
    [∀ j, CompactSpace (G j)] [∀ j, MeasurableSpace (G j)] [∀ j, BorelSpace (G j)]
    (γ : ∀ j, PontryaginDual (G j)) (I : ι → Finset ℤ)
    (hinj : ∀ j, InjOn (fun k : ℤ ↦ γ j ^ k) (I j : Set ℤ)) :
    projectionConstant ℂ (trigPolySubmodule (piSpectrum fun j ↦ zpowSpectrum (γ j) (I j))) =
      ∏ j, ENNReal.ofReal (∫ x : G j, ‖∑ k ∈ I j, (γ j x : ℂ) ^ k‖ ∂TauCeti.haarProb (G j)) :=
  PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum_zpowSpectrum γ I hinj

/-- Strict two-sided bounds on the symmetric Lebesgue constants for every $m \ge 1$:
$\frac{4}{\pi^2}\log(m + 1) < L_m < 3 + \log m$. -/
theorem lebesgueConst_standard_bounds {m : ℕ} (hm : 1 ≤ m) :
    4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) < Circle.lebesgueConst m ∧
      Circle.lebesgueConst m < 3 + Real.log (m : ℝ) := by
  refine ⟨Circle.lebesgueConst_gt_four_div_pi_sq_mul_log m, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hcs := Circle.integral_norm_dirichlet_le_sqrt_card (torusSymLInfBall 1 1)
    rw [MeasureTheory.integral_norm_torusSymLInfBall, pow_one, card_torusSymLInfBall] at hcs
    have hsq : √(((2 * 1 + 1) ^ 1 : ℕ) : ℝ) ^ 2 < 3 ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    have hsqrt : √(((2 * 1 + 1) ^ 1 : ℕ) : ℝ) < 3 :=
      by nlinarith [Real.sqrt_nonneg (((2 * 1 + 1) ^ 1 : ℕ) : ℝ)]
    have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
    linarith
  · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hfejer := Circle.lebesgueConst_le_three_add_four_div_pi_sq_mul_log m
    have h4pi : 4 / Real.pi ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos Real.pi_pos) two_pos]; nlinarith [Real.pi_gt_three]
    have hlog_lt : Real.log ((m : ℝ) + 1) < 2 * Real.log (m : ℝ) := by
      have h := Real.log_lt_log (by positivity) (show (m : ℝ) + 1 < (m : ℝ) ^ 2 by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hprod : 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) < Real.log (m : ℝ) :=
      (mul_lt_mul'' h4pi hlog_lt (by positivity) (Real.log_nonneg (by linarith))).trans_eq (by ring)
    linarith

private lemma one_le_analyticLebesgueConst (m : ℕ) : 1 ≤ Circle.analyticLebesgueConst m := by
  have : Nontrivial (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1))) :=
    PontryaginDual.nontrivial_trigPolySubmodule_torusSpectrum_iff.mpr ⟨0, by simp⟩
  have h1 := NormedSpace.one_le_projectionConstant (𝕜 := ℂ)
    (E := trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1)))
  rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall, pow_one, ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Circle.analyticLebesgueConst_nonneg m)).mp h1

private lemma one_le_lebesgueConst (m : ℕ) : 1 ≤ Circle.lebesgueConst m :=
  Circle.analyticLebesgueConst_two_mul m ▸ one_le_analyticLebesgueConst (2 * m)

/-- Uniform boundedness by `4` and non-vanishing of the univariate analytic Lebesgue remainder
$\lambda_{\mathbb{C}}(C_{\{0,\dots,m\}}(\mathbb{T})) - \frac{4}{\pi^2}\log(m + 1)$. -/
theorem analyticCircle_sub_log_bounded_and_not_tendsto_zero :
    (∀ m : ℕ,
      |(projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1)))).toReal
        - 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)| ≤ 4) ∧
      ¬ Tendsto (fun m : ℕ ↦
        (projectionConstant ℂ
          (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1)))).toReal -
          4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)) atTop (𝓝 0) := by
  simp_rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall, pow_one,
    ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg _)]
  exact ⟨Circle.abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le,
    Circle.not_tendsto_analyticLebesgueConst_sub_log_zero⟩

/-- Multivariate Lozinski–Kharshiladze formula for anisotropic symmetric boxes on $\mathbb{T}^n$:
$\lambda_{\mathbb{C}}(C_{I_{\mathbf{d}}}(\mathbb{T}^n)) = \prod_{j=1}^n L_{d_j}$. -/
theorem projectionConstant_torusSymBox_eq_prod {n : ℕ} (d : Fin n → ℕ) :
    projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusSymBox d))) =
      ∏ j : Fin n, ENNReal.ofReal (Circle.lebesgueConst (d j)) :=
  PontryaginDual.projectionConstant_torusSymBox d

/-- Analytic Lozinski–Kharshiladze cube identity on $\mathbb{T}^n$:
$\lambda_{\mathbb{C}}(C_{\Lambda_\infty(\le m, n)}(\mathbb{T}^n)) = (L_m^+)^n$. -/
theorem projectionConstant_torusAnalyticLInfBall_eq_pow (m n : ℕ) :
    projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m n))) =
      ENNReal.ofReal (Circle.analyticLebesgueConst m) ^ n :=
  PontryaginDual.projectionConstant_torusAnalyticLInfBall m n

/-- Even-degree analytic cube identity on $\mathbb{T}^n$:
$\lambda_{\mathbb{C}}(C_{\Lambda_\infty(\le 2m, n)}(\mathbb{T}^n)) = L_m^n$. -/
theorem projectionConstant_torusAnalyticLInfBall_two_mul (m n : ℕ) :
    projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall (2 * m) n))) =
      ENNReal.ofReal (Circle.lebesgueConst m) ^ n := by
  rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall, Circle.analyticLebesgueConst_two_mul]

/-- Odd-degree analytic cube bounds on $\mathbb{T}^n$:
$(L_m - 1)^n \le \lambda_{\mathbb{C}}(C_{\Lambda_\infty(\le 2m + 1, n)}(\mathbb{T}^n)) \le
(L_m + 1)^n$. -/
theorem projectionConstant_torusAnalyticLInfBall_two_mul_add_one_bounds (m n : ℕ) :
    ENNReal.ofReal ((Circle.lebesgueConst m - 1) ^ n) ≤
        projectionConstant ℂ
          (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall (2 * m + 1) n))) ∧
      projectionConstant ℂ
          (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall (2 * m + 1) n))) ≤
        ENNReal.ofReal ((Circle.lebesgueConst m + 1) ^ n) := by
  rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall,
    ← ENNReal.ofReal_pow (Circle.analyticLebesgueConst_nonneg _)]
  have hdisc := abs_le.mp (Circle.abs_analyticLebesgueConst_two_mul_add_one_sub_le m)
  exact ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_lebesgueConst m))
      (by linarith [hdisc.1]) n),
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Circle.analyticLebesgueConst_nonneg _)
      (by linarith [hdisc.2]) n)⟩

/-- Hypercontractive equivalence for analytic cubes on $\mathbb{T}^n$: there exist universal
constants $0 < c_1 \le c_2$ such that for all $m \ge 1$ and $n \in \mathbb{N}$,
$c_1^n (1 + \log m)^n \le \lambda_{\mathbb{C}}(C_{\Lambda_\infty(\le m, n)}(\mathbb{T}^n)) \le
c_2^n (1 + \log m)^n$. -/
theorem projectionConstant_torusAnalyticLInfBall_equiv :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (m n : ℕ), 1 ≤ m →
        c₁ ^ n * (1 + Real.log (m : ℝ)) ^ n ≤
            (projectionConstant ℂ
              (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m n)))).toReal ∧
          (projectionConstant ℂ
            (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m n)))).toReal ≤
            c₂ ^ n * (1 + Real.log (m : ℝ)) ^ n := by
  refine ⟨2 / (3 * Real.pi ^ 2), 5, by positivity, ?_, fun m n hm ↦ ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  · rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall,
      ← ENNReal.ofReal_pow (Circle.analyticLebesgueConst_nonneg m),
      ENNReal.toReal_ofReal (pow_nonneg (Circle.analyticLebesgueConst_nonneg m) n),
      ← mul_pow, ← mul_pow]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
    have hdisc := abs_le.mp (Circle.abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le m)
    have h1 := one_le_analyticLebesgueConst m
    have hlb1 : 2 / (3 * Real.pi ^ 2) * (1 + Real.log (m : ℝ)) ≤
        Circle.analyticLebesgueConst m := by
      have hc1_le : 2 / (3 * Real.pi ^ 2) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
      have hmul_le : 2 / (3 * Real.pi ^ 2) * Real.log (m : ℝ) ≤
          2 / (3 * Real.pi ^ 2) * Real.log ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (by linarith)) (by positivity)
      have hlin : (5 / 6 : ℝ) * 1 +
          (1 / 6 : ℝ) * (4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) - 4) =
          1 / 6 + 2 / (3 * Real.pi ^ 2) * Real.log ((m : ℝ) + 1) := by ring
      rw [mul_add, mul_one]; linarith [h1, hdisc.1, hlin, hc1_le, hmul_le]
    have hub1 : Circle.analyticLebesgueConst m ≤ 5 * (1 + Real.log (m : ℝ)) := by
      have h4pi : 4 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
      have hlog_ub : Real.log ((m : ℝ) + 1) ≤ 1 + Real.log (m : ℝ) := by
        have h := Real.log_le_log (by positivity) (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by linarith)
        rw [Real.log_mul two_ne_zero hm_pos.ne'] at h; linarith [Real.log_two_lt_d9]
      have hmul : 4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) ≤ 1 + Real.log (m : ℝ) :=
        (mul_le_of_le_one_left (Real.log_nonneg (by linarith)) h4pi).trans hlog_ub
      linarith [hdisc.2]
    exact ⟨pow_le_pow_left₀ (by positivity) hlb1 n,
      pow_le_pow_left₀ (Circle.analyticLebesgueConst_nonneg m) hub1 n⟩

private lemma tendsto_div_log_of_div_log_add_one {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun m : ℕ ↦ f m / Real.log ((m : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ f m / Real.log (m : ℝ)) atTop (𝓝 L) := by
  have hlog_atTop : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hub : Tendsto (fun m : ℕ ↦ 1 + Real.log 2 / Real.log (m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_atTop)
  have hratio : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      exact (one_le_div (Real.log_pos hm1)).mpr (Real.log_le_log (by linarith) (by linarith))
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
      have hle : Real.log ((m : ℝ) + 1) ≤ Real.log (m : ℝ) + Real.log 2 := by
        have h := Real.log_le_log (by positivity) (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by linarith)
        rw [Real.log_mul two_ne_zero (by linarith)] at h; linarith
      calc Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)
          ≤ (Real.log (m : ℝ) + Real.log 2) / Real.log (m : ℝ) :=
            div_le_div_of_nonneg_right hle hlog_pos.le
        _ = 1 + Real.log 2 / Real.log (m : ℝ) := by rw [add_div, div_self hlog_pos.ne']
  have hmul : Tendsto (fun m : ℕ ↦
      (f m / Real.log ((m : ℝ) + 1)) * (Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)))
      atTop (𝓝 L) := by
    simpa [mul_one] using hf.mul hratio
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact div_mul_div_cancel₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))).ne'

/-- Exact logarithmic limit formula for symmetric cubes $J_\infty(\le m, n)$ on $\mathbb{T}^n$. -/
theorem tendsto_projectionConstant_torusSymLInfBall_div_log_pow (n : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusSymLInfBall m n)))).toReal /
          (Real.log (m : ℝ)) ^ n)
      atTop (𝓝 ((4 / Real.pi ^ 2) ^ n)) := by
  simp_rw [PontryaginDual.projectionConstant_torusSymLInfBall,
    ← ENNReal.ofReal_pow (Circle.lebesgueConst_nonneg _),
    ENNReal.toReal_ofReal (pow_nonneg (Circle.lebesgueConst_nonneg _) n), ← div_pow]
  exact (tendsto_div_log_of_div_log_add_one Circle.tendsto_lebesgueConst_div_log).pow n

/-- Exact logarithmic limit formula for analytic cubes $\Lambda_\infty(\le m, n)$ on
$\mathbb{T}^n$. -/
theorem tendsto_projectionConstant_torusAnalyticLInfBall_div_log_pow (n : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (projectionConstant ℂ
          (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m n)))).toReal /
          (Real.log (m : ℝ)) ^ n)
      atTop (𝓝 ((4 / Real.pi ^ 2) ^ n)) := by
  simp_rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall,
    ← ENNReal.ofReal_pow (Circle.analyticLebesgueConst_nonneg _),
    ENNReal.toReal_ofReal (pow_nonneg (Circle.analyticLebesgueConst_nonneg _) n), ← div_pow]
  exact (tendsto_div_log_of_div_log_add_one Circle.tendsto_analyticLebesgueConst_div_log).pow n

/-! ### 5. Spherical Lebesgue Constants -/

/-- Elementary $\sqrt{|J_2(\le m, n)|}$ upper bound and dimension identity for spherical
trigonometric polynomial subspaces on $\mathbb{T}^n$. -/
theorem projectionConstant_spherical_le_sqrt_card (m n : ℕ) :
    projectionConstant ℂ (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n))) ≤
        ENNReal.ofReal √((torusEuclideanBall (m : ℝ) n).card : ℝ) ∧
      Module.finrank ℂ (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n))) =
        (torusEuclideanBall (m : ℝ) n).card :=
  ⟨by simpa [PontryaginDual.card_torusSpectrum] using
        PontryaginDual.projectionConstant_trigPolySubmodule_le_sqrt_card
          (torusSpectrum (torusEuclideanBall (m : ℝ) n)),
    by rw [PontryaginDual.finrank_trigPolySubmodule, PontryaginDual.card_torusSpectrum]⟩

/-- **Sharpness counterexample at $n = 1$ for spherical projection-constant bounds**: at $n = 1$,
$m^{(1-1)/2} = 1$, whereas $\lambda_{\mathbb{C}}(C_{J_2(\le m, 1)}(\mathbb{T})) = L_m \to \infty$,
so no constant $C$ bounds the projection constant by $C m^{(1-1)/2}$ for all $m \ge 1$. -/
theorem cor_spherical_dim_one_counterexample :
    ¬ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      (projectionConstant ℂ
        (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) 1)))).toReal ≤
        C * (m : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  simp_rw [PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact PontryaginDual.not_exists_spherical_upper_bound_dim_one

/-- **Two-sided spherical projection-constant bounds** for every dimension $n \ge 2$: there exist
constants $0 < C_1 < C_2$ depending on $n$ such that for all $m \ge 1$,
$C_1 m^{(n-1)/2} \le \lambda_{\mathbb{C}}(C_{J_2(\le m, n)}(\mathbb{T}^n)) \le
C_2 m^{(n-1)/2}$. -/
theorem projectionConstant_spherical_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧
      ∀ m : ℕ, 1 ≤ m →
        C₁ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) ≤
            (projectionConstant ℂ
              (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n)))).toReal ∧
          (projectionConstant ℂ
            (trigPolySubmodule (torusSpectrum (torusEuclideanBall (m : ℝ) n)))).toReal ≤
            C₂ * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, hbounds⟩ := PontryaginDual.babenko_spherical_lebesgue_bounds hn
  refine ⟨C₁, C₂, hC₁, hC₁₂, fun m hm ↦ ?_⟩
  rw [PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hbounds m hm

end Papers.arxiv_2302_00231

end

end
