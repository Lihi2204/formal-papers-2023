module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.DisplacementVectors.QuadDirichlet

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Best Ellipsoids, Scaling Reduction, Table of Norms, and Remark 1 Erratum

Best ellipsoid norms, quantitative Dirichlet bound constants $M_{\|\cdot\|}$, scaling reduction to
normalized first weight $a = 1$, explicit evaluations for diagonal quadratic, Euclidean, maximum,
and $\ell^p$ norms on $\mathbb{R}^2$, and formal resolution of Remark 1 / Corollary 1 (`Erratum 1`).

1. **Best ellipsoid API (`ellipsoidBoundConstant`, `IsEllipsoidBounds`, `bestEllipsoidVal`,
   `IsBestEllipsoid`)**: defines the ellipsoid bound constant
   $M(a, c, D) = (4 a c / (4 D^2 - 1))^{1/4}$, the two-sided comparison predicate
   $\sqrt{a u_0^2 + c u_1^2} \le N(u) \le D \sqrt{a u_0^2 + c u_1^2}$, the optimal value
   $M_N = \sup M(a, c, D)$, existence of ellipsoid bounds and attaining best ellipsoids via
   compactness for every definite seminorm $N$, and positivity $0 < M_N$.
2. **Scaling reduction (`proposition_one`, `isBestEllipsoid_inv_sqrt_smul`,
   `exists_scale_isBestEllipsoid_fst_eq_one`)**: invariance of `TauCeti.IsBestApproxSeq` and
   covariant scaling of `IsBestEllipsoid`, `bestEllipsoidVal`, `TauCeti.longDisplacement`, and
   closed target intervals under positive norm rescaling $N \mapsto r \cdot N$, plus the unit-weight
   normalization $r = a^{-1/2}$ yielding $a' = 1$.
3. **$\ell^p$ norms and explicit best ellipsoid table (`lpSeminorm`)**: realizes the $\ell^p$
   seminorm (`1 ≤ p`) via `PiLp` / `WithLp.linearEquiv`, proves definiteness and the $\ell^2$
   identification, and establishes exact `IsBestEllipsoid` parameters and `bestEllipsoidVal`
   formulas for general diagonal quadratic seminorms, $\ell^2$, $\ell^\infty$, $\ell^p$ ($2 < p$),
   and $\ell^p$ ($1 \le p < 2$).
4. **Remark 1 / Corollary 1 resolution (`Erratum 1`) and concrete `[Nontrivial]` witnesses**:
   confirms $\gamma_N \le M_N$ for Euclidean-scaled norms ($a = c > 0$) and
   $\gamma_N^{\mathrm{asymp}} \le M_N$ for all diagonal quadratic norms, disproves the claimed
   equality $\gamma_N = M_N$ and $\gamma_N \in \mathbb{D}_{2, N}$ at $(a, c) = (1/100, 1)$, and
   exhibits concrete positive and negative witnesses.

## Main declarations

- **Best ellipsoid API**: `ellipsoidBoundConstant`, `ellipsoidBoundConstant_def`,
  `ellipsoidBoundConstant_pos`, `ellipsoidBoundConstant_nonneg`,
  `ellipsoidBoundConstant_pow_four`, `ellipsoidBoundConstant_mul_sq`,
  `ellipsoidBoundConstant_le_of_le`, `IsEllipsoidBounds`, `isEllipsoidBounds_def`,
  `isEllipsoidBounds_iff`, `isEllipsoidBounds_iff_diagQuadSeminorm`,
  `IsEllipsoidBounds.isDefinite`, `IsEllipsoidBounds.diagQuadSeminorm_le`,
  `IsEllipsoidBounds.le_mul_diagQuadSeminorm`, `bestEllipsoidVal`, `bestEllipsoidVal_def`,
  `bddAbove_ellipsoidBoundSet`, `bestEllipsoidVal_nonneg`,
  `ellipsoidBoundConstant_le_bestEllipsoidVal`, `IsBestEllipsoid`, `isBestEllipsoid_def`,
  `isBestEllipsoid_iff`, `isBestEllipsoid_iff_isGreatest`, `IsBestEllipsoid.bestEllipsoidVal_eq`,
  `isBestEllipsoid_of_bounds_of_forall_le`, `exists_isEllipsoidBounds`, `exists_isBestEllipsoid`,
  `bestEllipsoidVal_pos`.
- **Scaling reduction**: `isEllipsoidBounds_nnreal_smul_iff`, `bestEllipsoidVal_nnreal_smul`,
  `isBestEllipsoid_nnreal_smul_iff`, `proposition_one`, `isBestEllipsoid_inv_sqrt_smul`,
  `exists_scale_isBestEllipsoid_fst_eq_one`, `nnreal_smul_longDisplacement_eq`,
  `nnreal_smul_mem_image_iff`, `nnreal_smul_longDisplacement_mem_image_iff`,
  `image_mul_subset_Icc_bestEllipsoidVal`, `Icc_nnreal_smul_subset_Icc_bestEllipsoidVal`,
  `nnreal_smul_mem_Icc_iff`.
- **$\ell^p$ seminorm & table**: `lpSeminorm`, `lpSeminorm_def`, `lpSeminorm_apply`,
  `lpSeminorm_finTwo_apply`, `lpSeminorm_rpow`, `lpSeminorm_sq`, `isDefinite_lpSeminorm`,
  `lpSeminorm_two_eq_diagQuad`,
  `isBestEllipsoid_diagQuadSeminorm`, `bestEllipsoidVal_diagQuadSeminorm`,
  `isBestEllipsoid_lpSeminorm_two`, `bestEllipsoidVal_lpSeminorm_two`,
  `isBestEllipsoid_normSeminorm`, `bestEllipsoidVal_normSeminorm`,
  `isBestEllipsoid_lpSeminorm_gt_two`, `bestEllipsoidVal_lpSeminorm_gt_two`,
  `isBestEllipsoid_lpSeminorm_lt_two`, `bestEllipsoidVal_lpSeminorm_lt_two`.
- **Remark 1 / Erratum 1 & concrete witnesses**:
  `diagQuadSeminorm_asympDirichletConst_le_bestEllipsoidVal`,
  `diagQuadSeminorm_self_uniformDirichletConst_le_bestEllipsoidVal`,
  `uniformDirichletConst_lpSeminorm_two_le_bestEllipsoidVal`,
  `erratum1_bestEllipsoidVal_lt_uniformDirichletConst`, `not_isEllipsoidBounds_degenerate`,
  `not_isBestEllipsoid_normSeminorm_subopt`, `lpSeminorm_three_witness`, `lpSeminorm_one_witness`.

## Source correspondence

- `main.tex`, lines 152–158 (eq. (2)–(3)):
  `ellipsoidBoundConstant`, `IsEllipsoidBounds`, `bestEllipsoidVal`, `IsBestEllipsoid`,
  `exists_isEllipsoidBounds`, `exists_isBestEllipsoid`, `bestEllipsoidVal_pos`.
- `main.tex`, lines 197–217 (eq. (4)):
  `lpSeminorm`, `isBestEllipsoid_lpSeminorm_two`, `bestEllipsoidVal_lpSeminorm_two`,
  `isBestEllipsoid_normSeminorm`, `bestEllipsoidVal_normSeminorm`,
  `isBestEllipsoid_lpSeminorm_gt_two`, `bestEllipsoidVal_lpSeminorm_gt_two`,
  `isBestEllipsoid_lpSeminorm_lt_two`, `bestEllipsoidVal_lpSeminorm_lt_two`.
- `main.tex`, lines 220–233 (Remark 1 & Corollary 1):
  `isBestEllipsoid_diagQuadSeminorm`, `bestEllipsoidVal_diagQuadSeminorm`,
  `diagQuadSeminorm_asympDirichletConst_le_bestEllipsoidVal`,
  `diagQuadSeminorm_self_uniformDirichletConst_le_bestEllipsoidVal`,
  `erratum1_bestEllipsoidVal_lt_uniformDirichletConst`.
- `main.tex`, lines 309–327 (Propositions 1–2):
  `isEllipsoidBounds_nnreal_smul_iff`, `bestEllipsoidVal_nnreal_smul`,
  `isBestEllipsoid_nnreal_smul_iff`, `proposition_one`, `isBestEllipsoid_inv_sqrt_smul`,
  `exists_scale_isBestEllipsoid_fst_eq_one`, and displacement/interval scaling lemmas.

-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Best Ellipsoid API -/

section BestEllipsoidAPI

private lemma pow_four_rpow_one_fourth {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx]
  norm_num

/-- Quantitative ellipsoid bound constant $M(a, c, D) := (4 a c / (4 D^2 - 1))^{1/4}$. -/
noncomputable def ellipsoidBoundConstant (a c D : ℝ) : ℝ :=
  (4 * a * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ)

/-- Definitional unfolding of `ellipsoidBoundConstant`. -/
theorem ellipsoidBoundConstant_def (a c D : ℝ) :
    ellipsoidBoundConstant a c D = (4 * a * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ) := rfl

/-- Positivity of `ellipsoidBoundConstant a c D` for `0 < a`, `0 < c`, and `1 ≤ D`. -/
theorem ellipsoidBoundConstant_pos {a c D : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 1 ≤ D) :
    0 < ellipsoidBoundConstant a c D := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  exact Real.rpow_pos_of_pos (div_pos (by positivity) hden) _

/-- Nonnegativity of `ellipsoidBoundConstant a c D` for `0 ≤ a`, `0 ≤ c`, and `1 ≤ D`. -/
theorem ellipsoidBoundConstant_nonneg {a c D : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 1 ≤ D) :
    0 ≤ ellipsoidBoundConstant a c D := by
  have hden : 0 ≤ 4 * D ^ 2 - 1 := by nlinarith
  exact Real.rpow_nonneg (div_nonneg (by positivity) hden) _

/-- Fourth power of `ellipsoidBoundConstant a c D` for `0 ≤ a`, `0 ≤ c`, and `1 ≤ D`. -/
theorem ellipsoidBoundConstant_pow_four {a c D : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 1 ≤ D) :
    ellipsoidBoundConstant a c D ^ 4 = 4 * a * c / (4 * D ^ 2 - 1) := by
  have hden : 0 ≤ 4 * D ^ 2 - 1 := by nlinarith
  exact pow_four_rpow_one_fourth (div_nonneg (by positivity) hden)

/-- Scaling both quadratic weights `(a, c)` by `r ^ 2` (`0 ≤ r`) scales
`ellipsoidBoundConstant` by `r`. -/
theorem ellipsoidBoundConstant_mul_sq {r a c D : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hD : 1 ≤ D) :
    ellipsoidBoundConstant (r ^ 2 * a) (r ^ 2 * c) D = r * ellipsoidBoundConstant a c D := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  have hfrac : 0 ≤ 4 * a * c / (4 * D ^ 2 - 1) := div_nonneg (by positivity) hden.le
  rw [ellipsoidBoundConstant_def, ellipsoidBoundConstant_def,
    show 4 * (r ^ 2 * a) * (r ^ 2 * c) / (4 * D ^ 2 - 1) =
      r ^ 4 * (4 * a * c / (4 * D ^ 2 - 1)) by ring,
    Real.mul_rpow (pow_nonneg hr 4) hfrac, ← Real.rpow_natCast r 4, ← Real.rpow_mul hr]
  norm_num

/-- Monotonicity of `ellipsoidBoundConstant` in `a * c` (increasing) and `D` (decreasing) over
the valid domain `0 < a, 0 < c, 1 ≤ D`. -/
theorem ellipsoidBoundConstant_le_of_le {a c D a' c' D' : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hD : 1 ≤ D) (ha' : 0 < a') (hc' : 0 < c') (hD' : 1 ≤ D')
    (hac : a * c ≤ a' * c') (hDD : D' ≤ D) :
    ellipsoidBoundConstant a c D ≤ ellipsoidBoundConstant a' c' D' := by
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith
  have hden' : 0 < 4 * D' ^ 2 - 1 := by nlinarith
  have hden_le : 4 * D' ^ 2 - 1 ≤ 4 * D ^ 2 - 1 := by nlinarith
  have hfrac : 4 * a * c / (4 * D ^ 2 - 1) ≤ 4 * a' * c' / (4 * D' ^ 2 - 1) := by
    calc 4 * a * c / (4 * D ^ 2 - 1)
        ≤ 4 * a' * c' / (4 * D ^ 2 - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ ≤ 4 * a' * c' / (4 * D' ^ 2 - 1) :=
          div_le_div_of_nonneg_left (by positivity) hden' hden_le
  exact Real.rpow_le_rpow (div_nonneg (by positivity) hden.le) hfrac (by norm_num)

/-- Two-sided diagonal ellipsoid comparison bounds for `N : Seminorm ℝ (Fin 2 → ℝ)`:
`0 < a`, `0 < c`, `1 ≤ D`, and
`√(a u₀² + c u₁²) ≤ N u ≤ D √(a u₀² + c u₁²)` for all `u : Fin 2 → ℝ`. -/
def IsEllipsoidBounds (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ 1 ≤ D ∧ ∀ u : Fin 2 → ℝ,
    Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) ≤ N u ∧
      N u ≤ D * Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2)

/-- Definitional unfolding of `IsEllipsoidBounds`. -/
theorem isEllipsoidBounds_def (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) :
    IsEllipsoidBounds N a c D =
      (0 < a ∧ 0 < c ∧ 1 ≤ D ∧ ∀ u : Fin 2 → ℝ,
        Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) ≤ N u ∧
          N u ≤ D * Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2)) := rfl

/-- Characterization of `IsEllipsoidBounds`. -/
@[simp, grind =]
theorem isEllipsoidBounds_iff (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) :
    IsEllipsoidBounds N a c D ↔
      0 < a ∧ 0 < c ∧ 1 ≤ D ∧ ∀ u : Fin 2 → ℝ,
        Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) ≤ N u ∧
          N u ≤ D * Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) := Iff.rfl

/-- Equivalence between `IsEllipsoidBounds` and two-sided comparison against
`TauCeti.diagQuadSeminorm a c ha.le hc.le`. -/
theorem isEllipsoidBounds_iff_diagQuadSeminorm (N : Seminorm ℝ (Fin 2 → ℝ)) {a c D : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IsEllipsoidBounds N a c D ↔
      1 ≤ D ∧ ∀ u : Fin 2 → ℝ,
        TauCeti.diagQuadSeminorm a c ha.le hc.le u ≤ N u ∧
          N u ≤ D * TauCeti.diagQuadSeminorm a c ha.le hc.le u := by
  simp only [isEllipsoidBounds_iff, TauCeti.diagQuadSeminorm_apply, ha, hc, true_and]

namespace IsEllipsoidBounds

variable {N : Seminorm ℝ (Fin 2 → ℝ)} {a c D : ℝ}

/-- First weight positivity from `IsEllipsoidBounds`. -/
theorem a_pos (h : IsEllipsoidBounds N a c D) : 0 < a := h.1

/-- Second weight positivity from `IsEllipsoidBounds`. -/
theorem c_pos (h : IsEllipsoidBounds N a c D) : 0 < c := h.2.1

/-- Distortion bound `1 ≤ D` from `IsEllipsoidBounds`. -/
theorem one_le_D (h : IsEllipsoidBounds N a c D) : 1 ≤ D := h.2.2.1

/-- Lower ellipsoid bound at any vector `u : Fin 2 → ℝ`. -/
theorem lower_le (h : IsEllipsoidBounds N a c D) (u : Fin 2 → ℝ) :
    Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) ≤ N u := (h.2.2.2 u).1

/-- Upper ellipsoid bound at any vector `u : Fin 2 → ℝ`. -/
theorem le_upper (h : IsEllipsoidBounds N a c D) (u : Fin 2 → ℝ) :
    N u ≤ D * Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) := (h.2.2.2 u).2

/-- Any seminorm admitting `IsEllipsoidBounds` is definite. -/
theorem isDefinite (h : IsEllipsoidBounds N a c D) : N.IsDefinite := by
  intro u hu
  have hle : TauCeti.diagQuadSeminorm a c h.a_pos.le h.c_pos.le u ≤ N u := by
    simpa [TauCeti.diagQuadSeminorm_apply] using h.lower_le u
  have h0 : TauCeti.diagQuadSeminorm a c h.a_pos.le h.c_pos.le u = 0 :=
    le_antisymm (hle.trans_eq hu) (apply_nonneg _ u)
  exact TauCeti.isDefinite_diagQuadSeminorm h.a_pos h.c_pos u h0

/-- Weight bound `a ≤ (N ![1, 0]) ^ 2` from `IsEllipsoidBounds`. -/
theorem fst_le_apply_sq (h : IsEllipsoidBounds N a c D) : a ≤ (N ![1, 0]) ^ 2 := by
  have h1 := h.lower_le ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
  simpa [Real.sq_sqrt h.a_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2

/-- Weight bound `c ≤ (N ![0, 1]) ^ 2` from `IsEllipsoidBounds`. -/
theorem snd_le_apply_sq (h : IsEllipsoidBounds N a c D) : c ≤ (N ![0, 1]) ^ 2 := by
  have h1 := h.lower_le ![0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, zero_add] at h1
  simpa [Real.sq_sqrt h.c_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg c) h1 2

/-- Lower comparison against `TauCeti.diagQuadSeminorm` from `IsEllipsoidBounds`. -/
theorem diagQuadSeminorm_le (h : IsEllipsoidBounds N a c D) (u : Fin 2 → ℝ) :
    TauCeti.diagQuadSeminorm a c h.a_pos.le h.c_pos.le u ≤ N u := by
  simpa [TauCeti.diagQuadSeminorm_apply] using h.lower_le u

/-- Upper comparison against `D * TauCeti.diagQuadSeminorm` from `IsEllipsoidBounds`. -/
theorem le_mul_diagQuadSeminorm (h : IsEllipsoidBounds N a c D) (u : Fin 2 → ℝ) :
    N u ≤ D * TauCeti.diagQuadSeminorm a c h.a_pos.le h.c_pos.le u := by
  simpa [TauCeti.diagQuadSeminorm_apply] using h.le_upper u

end IsEllipsoidBounds

/-- Optimal ellipsoid constant $M_N$, defined as the supremum of
`ellipsoidBoundConstant a c D` over all valid comparison parameters `(a, c, D)` for `N`. -/
noncomputable def bestEllipsoidVal (N : Seminorm ℝ (Fin 2 → ℝ)) : ℝ :=
  sSup {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧ m = ellipsoidBoundConstant a c D}

/-- Definitional unfolding of `bestEllipsoidVal`. -/
theorem bestEllipsoidVal_def (N : Seminorm ℝ (Fin 2 → ℝ)) :
    bestEllipsoidVal N =
      sSup {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧ m = ellipsoidBoundConstant a c D} :=
  rfl

/-- Upper bound on the ellipsoid set: every valid comparison `(a, c, D)` for `N` satisfies
`ellipsoidBoundConstant a c D ≤ (4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 / 3) ^ (1 / 4 : ℝ)`. -/
theorem bddAbove_ellipsoidBoundSet (N : Seminorm ℝ (Fin 2 → ℝ)) :
    BddAbove
      {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧ m = ellipsoidBoundConstant a c D} := by
  refine ⟨(4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 / 3) ^ (1 / 4 : ℝ), ?_⟩
  rintro m ⟨a, c, D, h, rfl⟩
  have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith [h.one_le_D]
  have h3 : (3 : ℝ) ≤ 4 * D ^ 2 - 1 := by nlinarith [h.one_le_D]
  have hnum : 4 * a * c ≤ 4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 := by
    have ha_le := h.fst_le_apply_sq
    have hc_le := h.snd_le_apply_sq
    nlinarith only [ha_le, hc_le, h.a_pos, h.c_pos]
  have hfrac : 4 * a * c / (4 * D ^ 2 - 1) ≤ 4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 / 3 := by
    calc 4 * a * c / (4 * D ^ 2 - 1)
        ≤ 4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 / (4 * D ^ 2 - 1) :=
          div_le_div_of_nonneg_right hnum hden.le
      _ ≤ 4 * (N ![1, 0]) ^ 2 * (N ![0, 1]) ^ 2 / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
  exact Real.rpow_le_rpow (div_nonneg (by nlinarith [h.a_pos, h.c_pos]) hden.le) hfrac
    (by norm_num)

/-- `bestEllipsoidVal N` is always nonnegative. -/
theorem bestEllipsoidVal_nonneg (N : Seminorm ℝ (Fin 2 → ℝ)) : 0 ≤ bestEllipsoidVal N := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨a, c, D, h, rfl⟩
  exact ellipsoidBoundConstant_nonneg h.a_pos.le h.c_pos.le h.one_le_D

/-- Any valid ellipsoid comparison `(a, c, D)` bounds `bestEllipsoidVal N` from below by
`ellipsoidBoundConstant a c D`. -/
theorem ellipsoidBoundConstant_le_bestEllipsoidVal {N : Seminorm ℝ (Fin 2 → ℝ)} {a c D : ℝ}
    (h : IsEllipsoidBounds N a c D) : ellipsoidBoundConstant a c D ≤ bestEllipsoidVal N :=
  le_csSup (bddAbove_ellipsoidBoundSet N) ⟨a, c, D, h, rfl⟩

/-- Predicate expressing that `(a, c, D)` realizes a **best ellipsoid norm** for `N`: it
satisfies `IsEllipsoidBounds N a c D` and maximizes `ellipsoidBoundConstant`. -/
def IsBestEllipsoid (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) : Prop :=
  IsEllipsoidBounds N a c D ∧ ellipsoidBoundConstant a c D = bestEllipsoidVal N

/-- Definitional unfolding of `IsBestEllipsoid`. -/
theorem isBestEllipsoid_def (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) :
    IsBestEllipsoid N a c D =
      (IsEllipsoidBounds N a c D ∧ ellipsoidBoundConstant a c D = bestEllipsoidVal N) := rfl

/-- Characterization of `IsBestEllipsoid`. -/
@[simp, grind =]
theorem isBestEllipsoid_iff (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) :
    IsBestEllipsoid N a c D ↔
      IsEllipsoidBounds N a c D ∧ ellipsoidBoundConstant a c D = bestEllipsoidVal N := Iff.rfl

/-- Greatest-element characterization of `IsBestEllipsoid`. -/
theorem isBestEllipsoid_iff_isGreatest (N : Seminorm ℝ (Fin 2 → ℝ)) (a c D : ℝ) :
    IsBestEllipsoid N a c D ↔
      IsEllipsoidBounds N a c D ∧
        IsGreatest
          {m : ℝ | ∃ a' c' D' : ℝ,
            IsEllipsoidBounds N a' c' D' ∧ m = ellipsoidBoundConstant a' c' D'}
          (ellipsoidBoundConstant a c D) := by
  constructor
  · rintro ⟨h, heq⟩
    refine ⟨h, ⟨a, c, D, h, rfl⟩, fun m hm ↦ ?_⟩
    rw [heq]
    exact le_csSup (bddAbove_ellipsoidBoundSet N) hm
  · rintro ⟨h, hgr⟩
    refine ⟨h, le_antisymm (ellipsoidBoundConstant_le_bestEllipsoidVal h) ?_⟩
    exact csSup_le ⟨ellipsoidBoundConstant a c D, a, c, D, h, rfl⟩ hgr.2

namespace IsBestEllipsoid

variable {N : Seminorm ℝ (Fin 2 → ℝ)} {a c D : ℝ}

/-- Extracting `IsEllipsoidBounds` from `IsBestEllipsoid`. -/
theorem isEllipsoidBounds (h : IsBestEllipsoid N a c D) : IsEllipsoidBounds N a c D := h.1

/-- Any seminorm admitting a best ellipsoid is definite. -/
theorem isDefinite (h : IsBestEllipsoid N a c D) : N.IsDefinite := h.1.isDefinite

/-- Evaluating `bestEllipsoidVal N` from a best ellipsoid witness. -/
theorem bestEllipsoidVal_eq (h : IsBestEllipsoid N a c D) :
    bestEllipsoidVal N = ellipsoidBoundConstant a c D := h.2.symm

end IsBestEllipsoid

/-- Convenience constructor for `IsBestEllipsoid` from `IsEllipsoidBounds` and maximality over
all valid comparison triples. -/
theorem isBestEllipsoid_of_bounds_of_forall_le {N : Seminorm ℝ (Fin 2 → ℝ)} {a c D : ℝ}
    (h : IsEllipsoidBounds N a c D)
    (hle : ∀ a' c' D' : ℝ, IsEllipsoidBounds N a' c' D' →
      ellipsoidBoundConstant a' c' D' ≤ ellipsoidBoundConstant a c D) :
    IsBestEllipsoid N a c D := by
  refine (isBestEllipsoid_iff_isGreatest N a c D).mpr ⟨h, ⟨a, c, D, h, rfl⟩, ?_⟩
  rintro _ ⟨a', c', D', h', rfl⟩
  exact hle a' c' D' h'

/-- Every definite seminorm on `Fin 2 → ℝ` admits valid ellipsoid comparison parameters
`(a, c, D)`. -/
theorem exists_isEllipsoidBounds {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    ∃ a c D : ℝ, IsEllipsoidBounds N a c D := by
  let N₀ := TauCeti.diagQuadSeminorm 1 1 zero_le_one zero_le_one
  have hN₀ : N₀.IsDefinite := TauCeti.isDefinite_diagQuadSeminorm one_pos one_pos
  obtain ⟨k, K, hk, hK, hle⟩ := Seminorm.exists_pos_le_le hN₀ hN
  have hkK : k ≤ K := by
    have h1 := hle ![1, 0]
    have hN₀_one : N₀ ![1, 0] = 1 := by simp [N₀]
    rw [hN₀_one, mul_one, mul_one] at h1
    exact h1.1.trans h1.2
  refine ⟨k ^ 2, k ^ 2, K / k, sq_pos_of_pos hk, sq_pos_of_pos hk, (one_le_div hk).mpr hkK,
    fun u ↦ ?_⟩
  have hsqrt_eq : Real.sqrt (k ^ 2 * u 0 ^ 2 + k ^ 2 * u 1 ^ 2) = k * N₀ u := by
    rw [show k ^ 2 * u 0 ^ 2 + k ^ 2 * u 1 ^ 2 = k ^ 2 * (1 * u 0 ^ 2 + 1 * u 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
    simp [N₀]
  rw [hsqrt_eq]
  refine ⟨(hle u).1, (hle u).2.trans_eq ?_⟩
  field_simp [hk.ne']

/-- Every definite seminorm on `Fin 2 → ℝ` attains its `bestEllipsoidVal` at some best ellipsoid
`(a, c, D)`. -/
theorem exists_isBestEllipsoid {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    ∃ a c D : ℝ, IsBestEllipsoid N a c D := by
  obtain ⟨a₀, c₀, D₀, h₀⟩ := exists_isEllipsoidBounds hN
  let m₀ : ℝ := ellipsoidBoundConstant a₀ c₀ D₀
  have hm₀_pos : 0 < m₀ := ellipsoidBoundConstant_pos h₀.a_pos h₀.c_pos h₀.one_le_D
  let a_hi : ℝ := (N ![1, 0]) ^ 2
  let c_hi : ℝ := (N ![0, 1]) ^ 2
  have ha_hi_pos : 0 < a_hi := h₀.a_pos.trans_le h₀.fst_le_apply_sq
  have hc_hi_pos : 0 < c_hi := h₀.c_pos.trans_le h₀.snd_le_apply_sq
  let a_lo : ℝ := 3 * m₀ ^ 4 / (4 * c_hi)
  let c_lo : ℝ := 3 * m₀ ^ 4 / (4 * a_hi)
  let D_hi : ℝ := a_hi * c_hi / m₀ ^ 4 + 1
  have ha_lo_pos : 0 < a_lo := by positivity
  have hc_lo_pos : 0 < c_lo := by positivity
  have hD_hi_ge : 1 ≤ D_hi := by
    dsimp [D_hi]; linarith [show 0 ≤ a_hi * c_hi / m₀ ^ 4 by positivity]
  let B : Set (ℝ × ℝ × ℝ) := Icc a_lo a_hi ×ˢ (Icc c_lo c_hi ×ˢ Icc 1 D_hi)
  let K : Set (ℝ × ℝ × ℝ) :=
    B ∩ {p : ℝ × ℝ × ℝ | ∀ u : Fin 2 → ℝ,
      Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2) ≤ N u ∧
        N u ≤ p.2.2 * Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)}
  have hmem_K : ∀ {a c D : ℝ}, IsEllipsoidBounds N a c D →
      m₀ ≤ ellipsoidBoundConstant a c D → (a, c, D) ∈ K := by
    intro a c D h hm
    have ha_le : a ≤ a_hi := h.fst_le_apply_sq
    have hc_le : c ≤ c_hi := h.snd_le_apply_sq
    have hden : 0 < 4 * D ^ 2 - 1 := by nlinarith only [h.one_le_D]
    have h3 : 3 ≤ 4 * D ^ 2 - 1 := by nlinarith only [h.one_le_D]
    have hpow : m₀ ^ 4 ≤ 4 * a * c / (4 * D ^ 2 - 1) := by
      have h4 := pow_le_pow_left₀ hm₀_pos.le hm 4
      rwa [ellipsoidBoundConstant_pow_four h.a_pos.le h.c_pos.le h.one_le_D] at h4
    have hmul : m₀ ^ 4 * (4 * D ^ 2 - 1) ≤ 4 * a * c := (le_div_iff₀ hden).mp hpow
    have h3m : 3 * m₀ ^ 4 ≤ 4 * a * c :=
      ((mul_le_mul_of_nonneg_left h3 (pow_nonneg hm₀_pos.le 4)).trans_eq' (mul_comm _ _)).trans
        hmul
    have ha_lo : a_lo ≤ a := by
      dsimp [a_lo]; rw [div_le_iff₀ (mul_pos (by norm_num) hc_hi_pos)]
      calc 3 * m₀ ^ 4 ≤ 4 * a * c := h3m
        _ ≤ 4 * a * c_hi := mul_le_mul_of_nonneg_left hc_le (mul_nonneg (by norm_num) h.a_pos.le)
        _ = a * (4 * c_hi) := by ring
    have hc_lo : c_lo ≤ c := by
      dsimp [c_lo]; rw [div_le_iff₀ (mul_pos (by norm_num) ha_hi_pos)]
      calc 3 * m₀ ^ 4 ≤ 4 * a * c := h3m
        _ = 4 * c * a := by ring
        _ ≤ 4 * c * a_hi := mul_le_mul_of_nonneg_left ha_le (mul_nonneg (by norm_num) h.c_pos.le)
        _ = c * (4 * a_hi) := by ring
    have hD_le : D ≤ D_hi := by
      have hac_hi : 4 * a * c ≤ 4 * a_hi * c_hi :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha_le (by norm_num)) hc_le h.c_pos.le
          (mul_nonneg (by norm_num) ha_hi_pos.le)
      have hD2 : D ^ 2 ≤ D_hi := by
        have h4D : m₀ ^ 4 * (4 * D ^ 2 - 1) ≤ 4 * a_hi * c_hi := hmul.trans hac_hi
        have hdiv : 4 * D ^ 2 - 1 ≤ 4 * a_hi * c_hi / m₀ ^ 4 :=
          (le_div_iff₀' (pow_pos hm₀_pos 4)).mpr h4D
        have hdiv_eq : 4 * a_hi * c_hi / m₀ ^ 4 = 4 * (a_hi * c_hi / m₀ ^ 4) := by ring
        dsimp [D_hi]; linarith only [hdiv, hdiv_eq]
      exact (le_self_pow₀ h.one_le_D (by norm_num : 2 ≠ 0)).trans hD2
    exact ⟨⟨⟨ha_lo, ha_le⟩, ⟨hc_lo, hc_le⟩, ⟨h.one_le_D, hD_le⟩⟩, h.2.2.2⟩
  have hK_bounds : ∀ p ∈ K, IsEllipsoidBounds N p.1 p.2.1 p.2.2 := fun p hp ↦
    ⟨ha_lo_pos.trans_le hp.1.1.1, hc_lo_pos.trans_le hp.1.2.1.1, hp.1.2.2.1, hp.2⟩
  have hK_ne : K.Nonempty := ⟨(a₀, c₀, D₀), hmem_K h₀ le_rfl⟩
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS_closed : IsClosed {p : ℝ × ℝ × ℝ | ∀ u : Fin 2 → ℝ,
      Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2) ≤ N u ∧
        N u ≤ p.2.2 * Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)} := by
    have heq : {p : ℝ × ℝ × ℝ | ∀ u : Fin 2 → ℝ,
        Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2) ≤ N u ∧
          N u ≤ p.2.2 * Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)} =
        ⋂ u : Fin 2 → ℝ,
          ({p : ℝ × ℝ × ℝ | Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2) ≤ N u} ∩
            {p : ℝ × ℝ × ℝ | N u ≤ p.2.2 * Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)}) := by
      ext p; simp
    rw [heq]
    refine isClosed_iInter fun u ↦ IsClosed.inter ?_ ?_
    · have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)) :=
        ((continuous_fst.mul continuous_const).add
          ((continuous_fst.comp continuous_snd).mul continuous_const)).sqrt
      exact isClosed_le hcont continuous_const
    · have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
          p.2.2 * Real.sqrt (p.1 * u 0 ^ 2 + p.2.1 * u 1 ^ 2)) :=
        (continuous_snd.comp continuous_snd).mul
          (((continuous_fst.mul continuous_const).add
            ((continuous_fst.comp continuous_snd).mul continuous_const)).sqrt)
      exact isClosed_le continuous_const hcont
  have hK_compact : IsCompact K := hB_compact.inter_right hS_closed
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ellipsoidBoundConstant p.1 p.2.1 p.2.2) K := by
    intro p hp
    have hpb := hK_bounds p hp
    have hden_ne : 4 * p.2.2 ^ 2 - 1 ≠ 0 := by nlinarith only [hpb.one_le_D]
    have hinner : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 4 * q.1 * q.2.1 / (4 * q.2.2 ^ 2 - 1)) p :=
      ContinuousAt.div
        (((continuousAt_const.mul continuousAt_fst).mul (continuousAt_fst.comp continuousAt_snd)))
        ((continuousAt_const.mul ((continuousAt_snd.comp continuousAt_snd).pow 2)).sub
          continuousAt_const)
        hden_ne
    exact (ContinuousAt.rpow_const hinner (Or.inr (by norm_num))).continuousWithinAt
  obtain ⟨⟨a, c, D⟩, hmem, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hf_cont
  have hbd := hK_bounds (a, c, D) hmem
  refine ⟨a, c, D, isBestEllipsoid_of_bounds_of_forall_le hbd fun a' c' D' h' ↦ ?_⟩
  rcases le_total (ellipsoidBoundConstant a' c' D') m₀ with hle_m₀ | hm₀_le
  · exact hle_m₀.trans (hmax (hmem_K h₀ le_rfl))
  · exact hmax (hmem_K h' hm₀_le)

/-- For any definite seminorm `N` on `Fin 2 → ℝ`, `0 < bestEllipsoidVal N`. -/
theorem bestEllipsoidVal_pos {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    0 < bestEllipsoidVal N := by
  obtain ⟨a, c, D, h⟩ := exists_isBestEllipsoid hN
  rw [← h.2]
  exact ellipsoidBoundConstant_pos h.1.a_pos h.1.c_pos h.1.one_le_D

end BestEllipsoidAPI

/-! ### Section 2: Scaling Reduction (`a = 1`) -/

section ScalingReduction

/-- Scaling a seminorm by `0 < r : ℝ≥0` scales ellipsoid comparison weights `(a, c)` by
`(r : ℝ) ^ 2` while keeping `D` fixed. -/
theorem isEllipsoidBounds_nnreal_smul_iff (N : Seminorm ℝ (Fin 2 → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (a c D : ℝ) :
    IsEllipsoidBounds (r • N) ((r : ℝ) ^ 2 * a) ((r : ℝ) ^ 2 * c) D ↔
      IsEllipsoidBounds N a c D := by
  have hrR : (0 : ℝ) < r := hr
  have hr2 : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos hrR
  have hsqrt (u : Fin 2 → ℝ) :
      Real.sqrt ((r : ℝ) ^ 2 * a * u 0 ^ 2 + (r : ℝ) ^ 2 * c * u 1 ^ 2) =
        (r : ℝ) * Real.sqrt (a * u 0 ^ 2 + c * u 1 ^ 2) := by
    rw [show (r : ℝ) ^ 2 * a * u 0 ^ 2 + (r : ℝ) ^ 2 * c * u 1 ^ 2 =
        (r : ℝ) ^ 2 * (a * u 0 ^ 2 + c * u 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrR.le]
  simp only [isEllipsoidBounds_iff, smul_apply, NNReal.smul_def, smul_eq_mul, hsqrt,
    mul_pos_iff_of_pos_left hr2]
  constructor
  · rintro ⟨ha, hc, hD, h⟩
    refine ⟨ha, hc, hD, fun u ↦ ?_⟩
    have hu := h u
    exact ⟨(mul_le_mul_iff_right₀ hrR).mp hu.1,
      (mul_le_mul_iff_right₀ hrR).mp (hu.2.trans_eq (by ring))⟩
  · rintro ⟨ha, hc, hD, h⟩
    refine ⟨ha, hc, hD, fun u ↦ ?_⟩
    have hu := h u
    exact ⟨mul_le_mul_of_nonneg_left hu.1 hrR.le,
      (mul_le_mul_of_nonneg_left hu.2 hrR.le).trans_eq (by ring)⟩

/-- Scaling a seminorm by any `r : ℝ≥0` scales `bestEllipsoidVal` linearly by `(r : ℝ)`. -/
theorem bestEllipsoidVal_nnreal_smul (N : Seminorm ℝ (Fin 2 → ℝ)) (r : ℝ≥0) :
    bestEllipsoidVal (r • N) = (r : ℝ) * bestEllipsoidVal N := by
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · obtain rfl : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    have hempty :
        {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds ((0 : ℝ≥0) • N) a c D ∧
          m = ellipsoidBoundConstant a c D} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a c D h _
      have h0 := h.isDefinite ![1, 0] (by simp)
      simpa using congr_fun h0 0
    rw [bestEllipsoidVal_def, hempty, Real.sSup_empty, NNReal.coe_zero, zero_mul]
  · have hr_nn : 0 < r := hr_pos
    have hr2 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    have hset :
        {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds (r • N) a c D ∧
          m = ellipsoidBoundConstant a c D} =
          (fun m : ℝ ↦ (r : ℝ) * m) ''
            {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧
              m = ellipsoidBoundConstant a c D} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨a', c', D, h', rfl⟩
        let a : ℝ := a' / (r : ℝ) ^ 2
        let c : ℝ := c' / (r : ℝ) ^ 2
        have ha' : (r : ℝ) ^ 2 * a = a' := mul_div_cancel₀ a' hr2
        have hc' : (r : ℝ) ^ 2 * c = c' := mul_div_cancel₀ c' hr2
        have hN : IsEllipsoidBounds N a c D :=
          (isEllipsoidBounds_nnreal_smul_iff N hr_nn a c D).mp (by rwa [ha', hc'])
        refine ⟨ellipsoidBoundConstant a c D, ⟨a, c, D, hN, rfl⟩, ?_⟩
        rw [← ellipsoidBoundConstant_mul_sq r.coe_nonneg hN.a_pos.le hN.c_pos.le hN.one_le_D,
          ha', hc']
      · rintro ⟨m₀, ⟨a, c, D, h, rfl⟩, rfl⟩
        have hsm := (isEllipsoidBounds_nnreal_smul_iff N hr_nn a c D).mpr h
        exact ⟨(r : ℝ) ^ 2 * a, (r : ℝ) ^ 2 * c, D, hsm,
          (ellipsoidBoundConstant_mul_sq r.coe_nonneg h.a_pos.le h.c_pos.le h.one_le_D).symm⟩
    have hbdd_img : BddAbove ((fun m : ℝ ↦ (r : ℝ) * m) ''
        {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧ m = ellipsoidBoundConstant a c D}) := by
      rw [← hset]
      exact bddAbove_ellipsoidBoundSet (r • N)
    rw [bestEllipsoidVal_def, bestEllipsoidVal_def, hset]
    rcases Set.eq_empty_or_nonempty
        {m : ℝ | ∃ a c D : ℝ, IsEllipsoidBounds N a c D ∧ m = ellipsoidBoundConstant a c D} with
        hempty | hne
    · rw [hempty, Set.image_empty, Real.sSup_empty, mul_zero]
    · refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ (mul_nonneg r.coe_nonneg (bestEllipsoidVal_nonneg N))
        rintro _ ⟨m, hm, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_ellipsoidBoundSet N) hm) r.coe_nonneg
      · rw [← le_div_iff₀' hr_pos]
        refine csSup_le hne fun m hm ↦ (le_div_iff₀' hr_pos).mpr ?_
        exact le_csSup hbdd_img ⟨m, hm, rfl⟩

/-- Scaling a seminorm by `0 < r : ℝ≥0` preserves `IsBestEllipsoid` with weights `(r ^ 2 * a,
r ^ 2 * c)` and the same distortion `D`. -/
theorem isBestEllipsoid_nnreal_smul_iff (N : Seminorm ℝ (Fin 2 → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (a c D : ℝ) :
    IsBestEllipsoid (r • N) ((r : ℝ) ^ 2 * a) ((r : ℝ) ^ 2 * c) D ↔
      IsBestEllipsoid N a c D := by
  have hrR : (0 : ℝ) < r := hr
  simp only [isBestEllipsoid_iff, isEllipsoidBounds_nnreal_smul_iff N hr,
    bestEllipsoidVal_nnreal_smul]
  refine and_congr_right fun h ↦ ?_
  rw [ellipsoidBoundConstant_mul_sq r.coe_nonneg h.a_pos.le h.c_pos.le h.one_le_D,
    mul_eq_mul_left_iff, or_iff_left hrR.ne']

/-- Simultaneous invariance of best approximation sequences and covariant scaling of best
ellipsoid parameters under positive scalar rescaling `N ↦ r • N`. -/
theorem proposition_one (N : Seminorm ℝ (Fin 2 → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (v : Fin 2 → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (a c D : ℝ) :
    (TauCeti.IsBestApproxSeq (r • N) v q p ↔ TauCeti.IsBestApproxSeq N v q p) ∧
      (IsBestEllipsoid (r • N) ((r : ℝ) ^ 2 * a) ((r : ℝ) ^ 2 * c) D ↔
        IsBestEllipsoid N a c D) :=
  ⟨TauCeti.isBestApproxSeq_nnreal_smul_iff N hr v q p,
   isBestEllipsoid_nnreal_smul_iff N hr a c D⟩

/-- Rescaling a best ellipsoid `(a, c, D)` for `N` by `r = (Real.sqrt a)⁻¹` yields a best
ellipsoid for `r • N` with first weight equal to `1`, second weight `c / a`, and distortion `D`.
-/
theorem isBestEllipsoid_inv_sqrt_smul {N : Seminorm ℝ (Fin 2 → ℝ)} {a c D : ℝ}
    (h : IsBestEllipsoid N a c D) :
    IsBestEllipsoid ((Real.sqrt a)⁻¹.toNNReal • N) 1 (c / a) D := by
  have ha : 0 < a := h.1.a_pos
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hr_pos : 0 < (Real.sqrt a)⁻¹.toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hsqrt)
  have hcoe : ((Real.sqrt a)⁻¹.toNNReal : ℝ) = (Real.sqrt a)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hsqrt.le)
  have h1 : ((Real.sqrt a)⁻¹.toNNReal : ℝ) ^ 2 * a = 1 := by
    rw [hcoe, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have hc : ((Real.sqrt a)⁻¹.toNNReal : ℝ) ^ 2 * c = c / a := by
    rw [hcoe, inv_pow, Real.sq_sqrt ha.le, inv_mul_eq_div]
  rw [← h1, ← hc]
  exact (isBestEllipsoid_nnreal_smul_iff N hr_pos a c D).mpr h

/-- Every definite seminorm on `Fin 2 → ℝ` admits a positive rescaling `r • N` with a best
ellipsoid whose first weight equals `1`. -/
theorem exists_scale_isBestEllipsoid_fst_eq_one {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : N.IsDefinite) :
    ∃ (r : ℝ≥0) (c' D' : ℝ), 0 < r ∧ IsBestEllipsoid (r • N) 1 c' D' := by
  obtain ⟨a, c, D, h⟩ := exists_isBestEllipsoid hN
  have hr_pos : 0 < (Real.sqrt a)⁻¹.toNNReal :=
    Real.toNNReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr h.1.a_pos))
  exact ⟨(Real.sqrt a)⁻¹.toNNReal, c / a, D, hr_pos, isBestEllipsoid_inv_sqrt_smul h⟩

/-- Scaling a seminorm by `r : ℝ≥0` scales the norm of `TauCeti.longDisplacement` by `(r : ℝ)`.
-/
theorem nnreal_smul_longDisplacement_eq {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (r : ℝ≥0)
    (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ) (n : ℕ) :
    (r • N) (TauCeti.longDisplacement d v q p n) =
      (r : ℝ) * N (TauCeti.longDisplacement d v q p n) := rfl

/-- Membership of `(r • N) u` in a positively scaled set `(r * ·) '' I` is equivalent to
membership of `N u` in `I`. -/
theorem nnreal_smul_mem_image_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (I : Set ℝ) (u : Fin d → ℝ) :
    (r • N) u ∈ (fun t : ℝ ↦ (r : ℝ) * t) '' I ↔ N u ∈ I := by
  have hrR : (0 : ℝ) < r := hr
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul, Set.mem_image]
  exact ⟨fun ⟨t, ht, hEq⟩ ↦ (mul_left_cancel₀ hrR.ne' hEq) ▸ ht,
    fun hu ↦ ⟨N u, hu, rfl⟩⟩

/-- Scaled norm membership of `TauCeti.longDisplacement` in `(r * ·) '' I` reduces to unscaled
membership in `I`. -/
theorem nnreal_smul_longDisplacement_mem_image_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    {r : ℝ≥0} (hr : 0 < r) (I : Set ℝ) (v : Fin d → ℝ) (q : ℕ → ℕ) (p : ℕ → Fin d → ℤ)
    (n : ℕ) :
    (r • N) (TauCeti.longDisplacement d v q p n) ∈ (fun t : ℝ ↦ (r : ℝ) * t) '' I ↔
      N (TauCeti.longDisplacement d v q p n) ∈ I :=
  nnreal_smul_mem_image_iff N hr I (TauCeti.longDisplacement d v q p n)

/-- Scaling a subset of `[0, bestEllipsoidVal N]` by `(r : ℝ)` yields a subset of
`[0, bestEllipsoidVal (r • N)]`. -/
theorem image_mul_subset_Icc_bestEllipsoidVal (N : Seminorm ℝ (Fin 2 → ℝ)) (r : ℝ≥0)
    {I : Set ℝ} (hI : I ⊆ Set.Icc 0 (bestEllipsoidVal N)) :
    (fun t : ℝ ↦ (r : ℝ) * t) '' I ⊆ Set.Icc 0 (bestEllipsoidVal (r • N)) := by
  rintro _ ⟨t, ht, rfl⟩
  have hle := hI ht
  rw [bestEllipsoidVal_nnreal_smul]
  exact ⟨mul_nonneg r.coe_nonneg hle.1, mul_le_mul_of_nonneg_left hle.2 r.coe_nonneg⟩

/-- Closed-interval specialization of `image_mul_subset_Icc_bestEllipsoidVal`. -/
theorem Icc_nnreal_smul_subset_Icc_bestEllipsoidVal (N : Seminorm ℝ (Fin 2 → ℝ)) (r : ℝ≥0)
    {u w : ℝ} (hI : Set.Icc u w ⊆ Set.Icc 0 (bestEllipsoidVal N)) :
    Set.Icc ((r : ℝ) * u) ((r : ℝ) * w) ⊆ Set.Icc 0 (bestEllipsoidVal (r • N)) := by
  intro y hy
  rw [bestEllipsoidVal_nnreal_smul]
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · simp only [← hr0, zero_mul] at hy ⊢
    exact ⟨hy.1, hy.2⟩
  · have hdiv : y / (r : ℝ) ∈ Set.Icc u w :=
      ⟨(le_div_iff₀' hr_pos).mpr hy.1, (div_le_iff₀' hr_pos).mpr hy.2⟩
    have hbd := hI hdiv
    exact ⟨(mul_nonneg hr_pos.le hbd.1).trans_eq (mul_div_cancel₀ y hr_pos.ne'),
      (mul_div_cancel₀ y hr_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hbd.2 hr_pos.le)⟩

/-- Closed-interval membership equivalence under positive norm scaling `N ↦ r • N`. -/
theorem nnreal_smul_mem_Icc_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (a b : ℝ) (u : Fin d → ℝ) :
    (r • N) u ∈ Set.Icc ((r : ℝ) * a) ((r : ℝ) * b) ↔ N u ∈ Set.Icc a b := by
  have hrR : (0 : ℝ) < r := hr
  simp only [Set.mem_Icc, smul_apply, NNReal.smul_def, smul_eq_mul,
    mul_le_mul_iff_right₀ hrR]

end ScalingReduction

/-! ### Section 3: $\ell^p$ Seminorms and Explicit Table of Best Ellipsoids -/

section LpAndTable

/-- The $\ell^p$ seminorm on `Fin d → ℝ` (`1 ≤ p`), induced from Mathlib's `PiLp`. -/
noncomputable def lpSeminorm (d : ℕ) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Fin d → ℝ) :=
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))).comp
    (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin d → ℝ)).symm.toLinearMap

/-- Definitional unfolding of `lpSeminorm`. -/
theorem lpSeminorm_def (d : ℕ) (p : ℝ) (hp : 1 ≤ p) (u : Fin d → ℝ) :
    lpSeminorm d p hp u = ‖WithLp.toLp (ENNReal.ofReal p) u‖ := rfl

/-- Closed-form coordinate evaluation of `lpSeminorm d p hp`. -/
@[simp, grind =]
theorem lpSeminorm_apply (d : ℕ) (p : ℝ) (hp : 1 ≤ p) (u : Fin d → ℝ) :
    lpSeminorm d p hp u = (∑ i : Fin d, |u i| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [lpSeminorm_def, PiLp.norm_eq_sum (by simpa [htoReal] using hp_pos)]
  simp only [htoReal, Real.norm_eq_abs]

/-- Coordinate evaluation of `lpSeminorm 2 p hp`. -/
theorem lpSeminorm_finTwo_apply (p : ℝ) (hp : 1 ≤ p) (u : Fin 2 → ℝ) :
    lpSeminorm 2 p hp u = (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
  rw [lpSeminorm_apply, Fin.sum_univ_two]

/-- Raising `lpSeminorm d p hp u` to the `p`-th power recovers `∑ i, |u i| ^ p`. -/
theorem lpSeminorm_rpow (d : ℕ) (p : ℝ) (hp : 1 ≤ p) (u : Fin d → ℝ) :
    lpSeminorm d p hp u ^ p = ∑ i : Fin d, |u i| ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsum_nn : 0 ≤ ∑ i : Fin d, |u i| ^ p := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [lpSeminorm_apply, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Squared coordinate sum formula for `lpSeminorm d 2`. -/
theorem lpSeminorm_sq (d : ℕ) (u : Fin d → ℝ) :
    lpSeminorm d 2 (by norm_num) u ^ 2 = ∑ i : Fin d, u i ^ 2 := by
  have h := lpSeminorm_rpow d 2 (by norm_num) u
  simpa [sq_abs] using h

/-- For every `d : ℕ` and `1 ≤ p`, `lpSeminorm d p hp` is definite. -/
theorem isDefinite_lpSeminorm (d : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    (lpSeminorm d p hp).IsDefinite := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro u hu
  rw [lpSeminorm_def, norm_eq_zero] at hu
  exact WithLp.toLp_injective (ENNReal.ofReal p) (by simpa using hu)

/-- In dimension `2`, `lpSeminorm 2 2` coincides with `TauCeti.diagQuadSeminorm 1 1`. -/
theorem lpSeminorm_two_eq_diagQuad :
    lpSeminorm 2 2 (by norm_num) = TauCeti.diagQuadSeminorm 1 1 zero_le_one zero_le_one := by
  ext u
  rw [lpSeminorm_finTwo_apply, TauCeti.diagQuadSeminorm_apply, Real.sqrt_eq_rpow]
  simp [sq_abs]

/-- Every diagonal quadratic seminorm `TauCeti.diagQuadSeminorm a c` (`0 < a, 0 < c`) has
`(a, c, 1)` as a best ellipsoid. -/
theorem isBestEllipsoid_diagQuadSeminorm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsBestEllipsoid (TauCeti.diagQuadSeminorm a c ha.le hc.le) a c 1 := by
  have hbd : IsEllipsoidBounds (TauCeti.diagQuadSeminorm a c ha.le hc.le) a c 1 := by
    refine ⟨ha, hc, le_rfl, fun u ↦ ?_⟩
    rw [TauCeti.diagQuadSeminorm_apply, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  refine isBestEllipsoid_of_bounds_of_forall_le hbd fun a' c' D' h' ↦ ?_
  have ha'_le : a' ≤ a := by
    have h1 := h'.fst_le_apply_sq
    simpa [TauCeti.diagQuadSeminorm_apply, Real.sq_sqrt ha.le] using h1
  have hc'_le : c' ≤ c := by
    have h1 := h'.snd_le_apply_sq
    simpa [TauCeti.diagQuadSeminorm_apply, Real.sq_sqrt hc.le] using h1
  exact ellipsoidBoundConstant_le_of_le h'.a_pos h'.c_pos h'.one_le_D ha hc le_rfl
    (mul_le_mul ha'_le hc'_le h'.c_pos.le ha.le) h'.one_le_D

/-- Explicit `bestEllipsoidVal` for `TauCeti.diagQuadSeminorm a c` (`0 < a, 0 < c`):
`(4 * a * c / 3) ^ (1 / 4 : ℝ)`. -/
theorem bestEllipsoidVal_diagQuadSeminorm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    bestEllipsoidVal (TauCeti.diagQuadSeminorm a c ha.le hc.le) =
      (4 * a * c / 3) ^ (1 / 4 : ℝ) := by
  rw [(isBestEllipsoid_diagQuadSeminorm ha hc).bestEllipsoidVal_eq, ellipsoidBoundConstant_def]
  norm_num

/-- The Euclidean norm `lpSeminorm 2 2` has `(1, 1, 1)` as a best ellipsoid. -/
theorem isBestEllipsoid_lpSeminorm_two :
    IsBestEllipsoid (lpSeminorm 2 2 (by norm_num)) 1 1 1 := by
  rw [lpSeminorm_two_eq_diagQuad]
  exact isBestEllipsoid_diagQuadSeminorm one_pos one_pos

/-- Explicit `bestEllipsoidVal` for the planar Euclidean norm:
`Real.sqrt (2 / Real.sqrt 3)`. -/
theorem bestEllipsoidVal_lpSeminorm_two :
    bestEllipsoidVal (lpSeminorm 2 2 (by norm_num)) = Real.sqrt (2 / Real.sqrt 3) := by
  rw [lpSeminorm_two_eq_diagQuad, bestEllipsoidVal_diagQuadSeminorm one_pos one_pos,
    Real.sqrt_eq_rpow]
  have hbase : (4 * (1 : ℝ) * 1 / 3) = (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hbase, ← Real.rpow_natCast (2 / Real.sqrt 3) 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The maximum norm `normSeminorm ℝ (Fin 2 → ℝ)` has `(1 / 2, 1 / 2, Real.sqrt 2)` as a best
ellipsoid. -/
theorem isBestEllipsoid_normSeminorm :
    IsBestEllipsoid (normSeminorm ℝ (Fin 2 → ℝ)) (1 / 2) (1 / 2) (Real.sqrt 2) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hD : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hbd : IsEllipsoidBounds (normSeminorm ℝ (Fin 2 → ℝ)) (1 / 2) (1 / 2) (Real.sqrt 2) := by
    refine ⟨h12, h12, hD, fun u ↦ ?_⟩
    have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
    have h1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
    have h0sq : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs (u 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs (u 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    change Real.sqrt ((1 / 2 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 1 ^ 2) ≤ ‖u‖ ∧
      ‖u‖ ≤ Real.sqrt 2 * Real.sqrt ((1 / 2 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 1 ^ 2)
    refine ⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg u, by linarith⟩, ?_⟩
    have hprod : Real.sqrt 2 * Real.sqrt ((1 / 2 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 1 ^ 2) =
        Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    rw [hprod]
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      fin_cases i <;> exact Real.le_sqrt_of_sq_le (by
        simp [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  refine isBestEllipsoid_of_bounds_of_forall_le hbd fun a' c' D' h' ↦ ?_
  have h11 : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0)
  have h10 : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have h01 : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1)
  have ha'c' : 0 ≤ a' + c' := by linarith [h'.a_pos, h'.c_pos]
  have hsum : a' + c' ≤ 1 := by
    have hlow := h'.lower_le ![1, 1]
    change _ ≤ ‖(![1, 1] : Fin 2 → ℝ)‖ at hlow
    rw [h11] at hlow
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      Real.sq_sqrt ha'c'] at hsq
    exact hsq
  have hD0 : 1 ≤ D' ^ 2 * a' := by
    have hup := h'.le_upper ![1, 0]
    change ‖(![1, 0] : Fin 2 → ℝ)‖ ≤ _ at hup
    rw [h10] at hup
    have hsq := pow_le_pow_left₀ zero_le_one hup 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, mul_pow,
      Real.sq_sqrt h'.a_pos.le] at hsq
    exact hsq
  have hD1 : 1 ≤ D' ^ 2 * c' := by
    have hup := h'.le_upper ![0, 1]
    change ‖(![0, 1] : Fin 2 → ℝ)‖ ≤ _ at hup
    rw [h01] at hup
    have hsq := pow_le_pow_left₀ zero_le_one hup 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, zero_add, mul_pow,
      Real.sq_sqrt h'.c_pos.le] at hsq
    exact hsq
  have hsum_sq : (a' + c') ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ ha'c' hsum 2
  have hac : a' * c' ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    nlinarith only [hsum_sq, sq_nonneg (a' - c')]
  have hD2 : 2 ≤ D' ^ 2 := by nlinarith only [hD0, hD1, hsum]
  have hDD : Real.sqrt 2 ≤ D' := Real.sqrt_le_iff.mpr ⟨by linarith [h'.one_le_D], hD2⟩
  exact ellipsoidBoundConstant_le_of_le h'.a_pos h'.c_pos h'.one_le_D h12 h12 hD hac hDD

/-- Explicit `bestEllipsoidVal` for `normSeminorm ℝ (Fin 2 → ℝ)`: `(7 : ℝ) ^ (-(1 / 4 : ℝ))`. -/
theorem bestEllipsoidVal_normSeminorm :
    bestEllipsoidVal (normSeminorm ℝ (Fin 2 → ℝ)) = (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [isBestEllipsoid_normSeminorm.bestEllipsoidVal_eq, ellipsoidBoundConstant_def,
    Real.sq_sqrt (by norm_num),
    show 4 * (1 / 2 : ℝ) * (1 / 2 : ℝ) / (4 * 2 - 1) = (7 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

private lemma lp_norm_le_l2_of_two_le {p : ℝ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ p + y ^ p) ^ (1 / p) ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have hp_pos : 0 < p := by linarith
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    simp [hx0, hy0, hp_pos.ne']
  · have hM_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    let M : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hM2 : x ^ 2 + y ^ 2 = M ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hsum_one : (x / M) ^ 2 + (y / M) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hM2, div_self (pow_ne_zero 2 hM_pos.ne')]
    have hxM_le : x / M ≤ 1 := by
      have : (x / M) ^ 2 ≤ 1 := by linarith [sq_nonneg (y / M)]
      nlinarith [div_nonneg hx hM_pos.le]
    have hyM_le : y / M ≤ 1 := by
      have : (y / M) ^ 2 ≤ 1 := by linarith [sq_nonneg (x / M)]
      nlinarith [div_nonneg hy hM_pos.le]
    have hxp : (x / M) ^ p ≤ (x / M) ^ 2 := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [zero_div, hp_pos.ne']
      · rw [← Real.rpow_natCast (x / M) 2]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hM_pos) hxM_le
          (by norm_num; exact hp)
    have hyp : (y / M) ^ p ≤ (y / M) ^ 2 := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [zero_div, hp_pos.ne']
      · rw [← Real.rpow_natCast (y / M) 2]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hy_pos hM_pos) hyM_le
          (by norm_num; exact hp)
    have hdiv_le : (x / M) ^ p + (y / M) ^ p ≤ 1 := by linarith
    have hpow_le : x ^ p + y ^ p ≤ M ^ p := by
      rw [Real.div_rpow hx hM_pos.le, Real.div_rpow hy hM_pos.le, ← add_div,
        div_le_one (Real.rpow_pos_of_pos hM_pos p)] at hdiv_le
      exact hdiv_le
    calc (x ^ p + y ^ p) ^ (1 / p)
        ≤ (M ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hpow_le (one_div_nonneg.mpr hp_pos.le)
      _ = M := by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma l2_le_lp_norm_of_le_two {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  by_cases h0 : x ^ p + y ^ p = 0
  · have hx0 : x = 0 := by
      by_contra hne
      have : 0 < x ^ p := Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) p
      linarith [Real.rpow_nonneg hy p]
    have hy0 : y = 0 := by
      by_contra hne
      have : 0 < y ^ p := Real.rpow_pos_of_pos (lt_of_le_of_ne hy (Ne.symm hne)) p
      linarith [Real.rpow_nonneg hx p]
    simp [hx0, hy0, hp0.ne']
  · let L : ℝ := (x ^ p + y ^ p) ^ (1 / p)
    have hL_pos : 0 < L := Real.rpow_pos_of_pos
      (lt_of_le_of_ne (by positivity) (Ne.symm h0)) _
    have hLp : L ^ p = x ^ p + y ^ p := by
      dsimp [L]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hsum_one : (x / L) ^ p + (y / L) ^ p = 1 := by
      rw [Real.div_rpow hx hL_pos.le, Real.div_rpow hy hL_pos.le, ← add_div, ← hLp,
        div_self (Real.rpow_pos_of_pos hL_pos p).ne']
    have hxL_le : x / L ≤ 1 := by
      have : (x / L) ^ p ≤ 1 := by linarith [Real.rpow_nonneg (div_nonneg hy hL_pos.le) p]
      by_contra hgt
      push Not at hgt
      have h1 : 1 < (x / L) ^ p := Real.one_lt_rpow hgt hp0
      linarith
    have hyL_le : y / L ≤ 1 := by
      have : (y / L) ^ p ≤ 1 := by linarith [Real.rpow_nonneg (div_nonneg hx hL_pos.le) p]
      by_contra hgt
      push Not at hgt
      have h1 : 1 < (y / L) ^ p := Real.one_lt_rpow hgt hp0
      linarith
    have hx2 : (x / L) ^ 2 ≤ (x / L) ^ p := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [zero_div, hp0.ne']
      · rw [← Real.rpow_natCast (x / L) 2]
        exact Real.rpow_le_rpow_of_exponent_ge
          (div_pos hx_pos hL_pos) hxL_le (by norm_num; exact hp2)
    have hy2 : (y / L) ^ 2 ≤ (y / L) ^ p := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [zero_div, hp0.ne']
      · rw [← Real.rpow_natCast (y / L) 2]
        exact Real.rpow_le_rpow_of_exponent_ge
          (div_pos hy_pos hL_pos) hyL_le (by norm_num; exact hp2)
    have hdiv_le : (x / L) ^ 2 + (y / L) ^ 2 ≤ 1 := by linarith
    have hsq_le : x ^ 2 + y ^ 2 ≤ L ^ 2 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos hL_pos 2)] at hdiv_le
      exact hdiv_le
    exact Real.sqrt_le_iff.mpr ⟨hL_pos.le, hsq_le⟩

private lemma rpow_mean_le_mean_rpow {q : ℝ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2) ^ q ≤ (x ^ q + y ^ q) / 2 := by
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa [smul_eq_mul, div_eq_mul_inv, add_mul, mul_comm] using hconv

private lemma lp_norm_one_one_eval (p : ℝ) (hp : 1 ≤ p) :
    lpSeminorm 2 p hp ![1, 1] = 2 ^ (1 / p) := by
  rw [lpSeminorm_finTwo_apply]
  norm_num

private lemma lp_norm_one_zero_eval (p : ℝ) (hp : 1 ≤ p) :
    lpSeminorm 2 p hp ![1, 0] = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [lpSeminorm_finTwo_apply]
  simp [hp0]

private lemma lp_norm_zero_one_eval (p : ℝ) (hp : 1 ≤ p) :
    lpSeminorm 2 p hp ![0, 1] = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [lpSeminorm_finTwo_apply]
  simp [hp0]

/-- Best ellipsoid parameters for the $\ell^p$ norm (`2 < p`) on `Fin 2 → ℝ`:
`a = c = 2 ^ (2 / p - 1)`, `D = 2 ^ (1 / 2 - 1 / p)`. -/
theorem isBestEllipsoid_lpSeminorm_gt_two {p : ℝ} (hp : 2 < p) :
    IsBestEllipsoid (lpSeminorm 2 p (by linarith))
      (2 ^ (2 / p - 1)) (2 ^ (2 / p - 1)) (2 ^ (1 / 2 - 1 / p)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let a : ℝ := 2 ^ (2 / p - 1)
  let D : ℝ := 2 ^ (1 / 2 - 1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hD_exp : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos, one_div_lt_one_div hp_pos two_pos]
    exact hp
  have hD_ge : 1 ≤ D := Real.one_le_rpow one_le_two hD_exp.le
  have hbd : IsEllipsoidBounds (lpSeminorm 2 p hp1) a a D := by
    refine ⟨ha_pos, ha_pos, hD_ge, fun u ↦ ?_⟩
    rw [lpSeminorm_finTwo_apply]
    have hD_mul : D * Real.sqrt (a * u 0 ^ 2 + a * u 1 ^ 2) =
        Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
      have ha_sqrt : Real.sqrt a = 2 ^ (1 / p - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [show a * u 0 ^ 2 + a * u 1 ^ 2 = a * (u 0 ^ 2 + u 1 ^ 2) by ring,
        Real.sqrt_mul ha_pos.le, ha_sqrt, ← mul_assoc, ← Real.rpow_add two_pos,
        show (1 / 2 - 1 / p) + (1 / p - 1 / 2) = 0 by ring, Real.rpow_zero, one_mul]
    have hupper :
        (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) ≤ D * Real.sqrt (a * u 0 ^ 2 + a * u 1 ^ 2) := by
      rw [hD_mul, ← sq_abs (u 0), ← sq_abs (u 1)]
      exact lp_norm_le_l2_of_two_le hp.le (abs_nonneg _) (abs_nonneg _)
    have hlower : Real.sqrt (a * u 0 ^ 2 + a * u 1 ^ 2) ≤ (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
      have hp2 : 1 ≤ p / 2 := by linarith
      have hconv := rpow_mean_le_mean_rpow hp2 (sq_nonneg (u 0)) (sq_nonneg (u 1))
      have h0pow : (u 0 ^ 2) ^ (p / 2) = |u 0| ^ p := by
        rw [← sq_abs (u 0), ← Real.rpow_natCast |u 0| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      have h1pow : (u 1 ^ 2) ^ (p / 2) = |u 1| ^ p := by
        rw [← sq_abs (u 1), ← Real.rpow_natCast |u 1| 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      rw [h0pow, h1pow] at hconv
      have hroot := Real.rpow_le_rpow (by positivity) hconv (one_div_nonneg.mpr hp_pos.le)
      have hLHS : (((u 0 ^ 2 + u 1 ^ 2) / 2) ^ (p / 2)) ^ (1 / p) * 2 ^ (1 / p) =
          Real.sqrt (a * u 0 ^ 2 + a * u 1 ^ 2) := by
        rw [← Real.rpow_mul (by positivity), show (p / 2) * (1 / p) = 1 / 2 by
          field_simp [hp_pos.ne'], ← Real.sqrt_eq_rpow]
        have h2sqrt : (2 : ℝ) ^ (1 / p) = Real.sqrt (2 ^ (2 / p)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
          congr 1; ring
        rw [h2sqrt, mul_comm, ← Real.sqrt_mul (by positivity)]
        congr 1
        dsimp [a]
        rw [Real.rpow_sub two_pos, Real.rpow_one]
        ring
      have hRHS : ((|u 0| ^ p + |u 1| ^ p) / 2) ^ (1 / p) * 2 ^ (1 / p) =
          (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
        rw [← Real.mul_rpow (by positivity) two_pos.le, div_mul_cancel₀ _ two_ne_zero]
      have hmul := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg two_pos.le (1 / p))
      rwa [hLHS, hRHS] at hmul
    exact ⟨hlower, hupper⟩
  refine isBestEllipsoid_of_bounds_of_forall_le hbd fun a' c' D' h' ↦ ?_
  have ha'c' : 0 ≤ a' + c' := by linarith [h'.a_pos, h'.c_pos]
  have hsum : a' + c' ≤ 2 ^ (2 / p) := by
    have hlow := h'.lower_le ![1, 1]
    rw [lp_norm_one_one_eval p hp1] at hlow
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
    have hpow2 : ((2 : ℝ) ^ (1 / p)) ^ 2 = 2 ^ (2 / p) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul two_pos.le]
      push_cast; congr 1; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      Real.sq_sqrt ha'c', hpow2] at hsq
    exact hsq
  have hD0 : 1 ≤ D' ^ 2 * a' := by
    have hup := h'.le_upper ![1, 0]
    rw [lp_norm_one_zero_eval p hp1] at hup
    have hsq := pow_le_pow_left₀ zero_le_one hup 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, mul_pow,
      Real.sq_sqrt h'.a_pos.le] at hsq
    exact hsq
  have hD1 : 1 ≤ D' ^ 2 * c' := by
    have hup := h'.le_upper ![0, 1]
    rw [lp_norm_zero_one_eval p hp1] at hup
    have hsq := pow_le_pow_left₀ zero_le_one hup 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, zero_add, mul_pow,
      Real.sq_sqrt h'.c_pos.le] at hsq
    exact hsq
  have hac : a' * c' ≤ a * a := by
    have ham : 4 * a' * c' ≤ (a' + c') ^ 2 := by nlinarith [sq_nonneg (a' - c')]
    have hsq2 : (a' + c') ^ 2 ≤ ((2 : ℝ) ^ (2 / p)) ^ 2 :=
      pow_le_pow_left₀ ha'c' hsum 2
    have h4aa : 4 * (a * a) = ((2 : ℝ) ^ (2 / p)) ^ 2 := by
      dsimp [a]
      rw [← Real.rpow_natCast (2 ^ (2 / p)) 2, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add two_pos]
      push_cast; congr 1; ring
    nlinarith only [ham, hsq2, h4aa]
  have hD2 : D ^ 2 ≤ D' ^ 2 := by
    have h2 : 2 ≤ D' ^ 2 * (a' + c') := by linarith
    have hmul : D' ^ 2 * (a' + c') ≤ D' ^ 2 * 2 ^ (2 / p) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg D')
    have hdiv : 2 * (2 : ℝ) ^ (-(2 / p)) ≤ D' ^ 2 := by
      rw [Real.rpow_neg two_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      exact h2.trans hmul
    have hDeq : D ^ 2 = 2 * (2 : ℝ) ^ (-(2 / p)) := by
      dsimp [D]
      rw [← Real.rpow_natCast (2 ^ (1 / 2 - 1 / p)) 2, ← Real.rpow_mul two_pos.le]
      push_cast
      rw [show (1 / 2 - 1 / p) * (2 : ℝ) = 1 + -(2 / p) by ring, Real.rpow_add two_pos,
        Real.rpow_one]
    linarith
  have hDD : D ≤ D' := (pow_le_pow_iff_left₀ (zero_le_one.trans hD_ge)
    (by linarith [h'.one_le_D]) (by norm_num : 2 ≠ 0)).mp hD2
  exact ellipsoidBoundConstant_le_of_le h'.a_pos h'.c_pos h'.one_le_D ha_pos ha_pos hD_ge hac hDD

/-- Explicit `bestEllipsoidVal` for the $\ell^p$ norm (`2 < p`) on `Fin 2 → ℝ`:
`8 ^ (1 / (2 * p)) * (8 - 4 ^ (1 / p)) ^ (-(1 / 4 : ℝ))`. -/
theorem bestEllipsoidVal_lpSeminorm_gt_two {p : ℝ} (hp : 2 < p) :
    bestEllipsoidVal (lpSeminorm 2 p (by linarith)) =
      8 ^ (1 / (2 * p)) * (8 - 4 ^ (1 / p)) ^ (-(1 / 4 : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  have h4p_lt : (4 : ℝ) ^ (1 / p) < 8 := by
    have h1 : (4 : ℝ) ^ (1 / p) ≤ 4 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [one_div_le_one_div hp_pos two_pos]; exact hp.le)
    have h42 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h8sub : 0 < 8 - (4 : ℝ) ^ (1 / p) := sub_pos.mpr h4p_lt
  rw [(isBestEllipsoid_lpSeminorm_gt_two hp).bestEllipsoidVal_eq, ellipsoidBoundConstant_def]
  have hnum : 4 * (2 : ℝ) ^ (2 / p - 1) * (2 : ℝ) ^ (2 / p - 1) = 2 ^ (4 / p) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, mul_assoc, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1; ring
  have hden : 4 * ((2 : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 - 1 =
      (2 : ℝ) ^ (-(2 / p)) * (8 - (4 : ℝ) ^ (1 / p)) := by
    have hpow : ((2 : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 = 2 ^ (1 - 2 / p) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
      push_cast; congr 1; ring
    have h4p : (4 : ℝ) ^ (1 / p) = 2 ^ (2 / p) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [hpow, h4p, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
      show (2 : ℝ) + (1 - 2 / p) = 3 + -(2 / p) by ring, Real.rpow_add two_pos,
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, mul_sub, ← Real.rpow_add two_pos,
      neg_add_cancel, Real.rpow_zero]
    ring
  have hfrac : 4 * (2 : ℝ) ^ (2 / p - 1) * (2 : ℝ) ^ (2 / p - 1) /
      (4 * ((2 : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 - 1) =
      (2 : ℝ) ^ (6 / p) * (8 - (4 : ℝ) ^ (1 / p))⁻¹ := by
    rw [hnum, hden, div_mul_eq_div_div, div_eq_mul_inv (2 ^ (4 / p)),
      ← Real.rpow_neg two_pos.le, neg_neg, ← Real.rpow_add two_pos,
      show 4 / p + 2 / p = 6 / p by ring, div_eq_mul_inv]
  rw [hfrac, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (inv_nonneg.mpr h8sub.le),
    ← Real.rpow_neg_one (8 - (4 : ℝ) ^ (1 / p)), ← Real.rpow_mul h8sub.le, neg_one_mul]
  congr 1
  rw [← Real.rpow_mul two_pos.le,
    show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  congr 1; ring

/-- Best ellipsoid parameters for the $\ell^p$ norm (`1 ≤ p < 2`) on `Fin 2 → ℝ`:
`a = c = 1`, `D = 2 ^ (1 / p - 1 / 2)`. -/
theorem isBestEllipsoid_lpSeminorm_lt_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    IsBestEllipsoid (lpSeminorm 2 p hp1) 1 1 (2 ^ (1 / p - 1 / 2)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let D : ℝ := 2 ^ (1 / p - 1 / 2)
  have hD_exp : 0 < 1 / p - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div two_pos hp_pos]
    exact hp2
  have hD_ge : 1 ≤ D := Real.one_le_rpow one_le_two hD_exp.le
  have hbd : IsEllipsoidBounds (lpSeminorm 2 p hp1) 1 1 D := by
    refine ⟨one_pos, one_pos, hD_ge, fun u ↦ ?_⟩
    rw [lpSeminorm_finTwo_apply, one_mul, one_mul]
    have hlower : Real.sqrt (u 0 ^ 2 + u 1 ^ 2) ≤ (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
      rw [← sq_abs (u 0), ← sq_abs (u 1)]
      exact l2_le_lp_norm_of_le_two hp_pos hp2.le (abs_nonneg _) (abs_nonneg _)
    have hupper : (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) ≤ D * Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
      have hq : 1 ≤ 2 / p := (one_le_div hp_pos).mpr hp2.le
      have hconv := rpow_mean_le_mean_rpow hq
        (Real.rpow_nonneg (abs_nonneg (u 0)) p) (Real.rpow_nonneg (abs_nonneg (u 1)) p)
      have h0pow : (|u 0| ^ p) ^ (2 / p) = u 0 ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two, sq_abs]
      have h1pow : (|u 1| ^ p) ^ (2 / p) = u 1 ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two, sq_abs]
      rw [h0pow, h1pow] at hconv
      have hroot := Real.rpow_le_rpow (by positivity) hconv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hLHS : (((|u 0| ^ p + |u 1| ^ p) / 2) ^ (2 / p)) ^ (1 / 2 : ℝ) =
          (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) * 2 ^ (-(1 / p)) := by
        rw [← Real.rpow_mul (by positivity), show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring,
          div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_neg_one, ← Real.rpow_mul two_pos.le, neg_one_mul]
      have hRHS : ((u 0 ^ 2 + u 1 ^ 2) / 2) ^ (1 / 2 : ℝ) =
          Real.sqrt (u 0 ^ 2 + u 1 ^ 2) * 2 ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          ← Real.rpow_neg_one, ← Real.rpow_mul two_pos.le, neg_one_mul]
      rw [hLHS, hRHS] at hroot
      have hmul := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg two_pos.le (1 / p))
      have hLHS_mul : ((|u 0| ^ p + |u 1| ^ p) ^ (1 / p) * 2 ^ (-(1 / p))) * 2 ^ (1 / p) =
          (|u 0| ^ p + |u 1| ^ p) ^ (1 / p) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hRHS_mul : (Real.sqrt (u 0 ^ 2 + u 1 ^ 2) * 2 ^ (-(1 / 2 : ℝ))) * 2 ^ (1 / p) =
          D * Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, mul_comm (Real.sqrt _)]
        congr 1; dsimp [D]; congr 1; ring
      rwa [hLHS_mul, hRHS_mul] at hmul
    exact ⟨hlower, hupper⟩
  refine isBestEllipsoid_of_bounds_of_forall_le hbd fun a' c' D' h' ↦ ?_
  have ha'_le : a' ≤ 1 := by
    have h1 := h'.fst_le_apply_sq
    rwa [lp_norm_one_zero_eval p hp1, one_pow] at h1
  have hc'_le : c' ≤ 1 := by
    have h1 := h'.snd_le_apply_sq
    rwa [lp_norm_zero_one_eval p hp1, one_pow] at h1
  have hD2 : D ^ 2 ≤ D' ^ 2 := by
    have hup := h'.le_upper ![1, 1]
    rw [lp_norm_one_one_eval p hp1] at hup
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg two_pos.le _) hup 2
    have hpow2 : ((2 : ℝ) ^ (1 / p)) ^ 2 = 2 ^ (2 / p) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul two_pos.le]
      push_cast; congr 1; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at hsq
    rw [hpow2, mul_pow, Real.sq_sqrt (by linarith [h'.a_pos, h'.c_pos])] at hsq
    have hsum_le : a' + c' ≤ 2 := by linarith
    have h2D : 2 ^ (2 / p) ≤ D' ^ 2 * 2 :=
      hsq.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg D'))
    have hDeq : D ^ 2 = 2 ^ (2 / p) / 2 := by
      dsimp [D]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p - 1 / 2)) 2, ← Real.rpow_mul two_pos.le]
      push_cast
      rw [show (1 / p - 1 / 2) * (2 : ℝ) = 2 / p - 1 by ring, Real.rpow_sub two_pos, Real.rpow_one]
    rw [hDeq]
    exact (div_le_iff₀ two_pos).mpr h2D
  have hDD : D ≤ D' := (pow_le_pow_iff_left₀ (zero_le_one.trans hD_ge)
    (by linarith [h'.one_le_D]) (by norm_num : 2 ≠ 0)).mp hD2
  exact ellipsoidBoundConstant_le_of_le h'.a_pos h'.c_pos h'.one_le_D one_pos one_pos hD_ge
    (mul_le_mul ha'_le hc'_le h'.c_pos.le zero_le_one) hDD

/-- Explicit `bestEllipsoidVal` for the $\ell^p$ norm (`1 ≤ p < 2`) on `Fin 2 → ℝ`:
`Real.sqrt 2 * (2 ^ (1 + 2 / p) - 1) ^ (-(1 / 4 : ℝ))`. -/
theorem bestEllipsoidVal_lpSeminorm_lt_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    bestEllipsoidVal (lpSeminorm 2 p hp1) =
      Real.sqrt 2 * (2 ^ (1 + 2 / p) - 1) ^ (-(1 / 4 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hexp_gt : 2 < 1 + 2 / p := by
    have : 1 < 2 / p := (one_lt_div hp_pos).mpr hp2
    linarith
  have hpow_gt : (4 : ℝ) < 2 ^ (1 + 2 / p) := by
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ < 2 ^ (1 + 2 / p) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_gt
  have hden_pos : 0 < (2 : ℝ) ^ (1 + 2 / p) - 1 := by linarith
  rw [(isBestEllipsoid_lpSeminorm_lt_two hp1 hp2).bestEllipsoidVal_eq, ellipsoidBoundConstant_def]
  have hden_eq : 4 * ((2 : ℝ) ^ (1 / p - 1 / 2)) ^ 2 - 1 = 2 ^ (1 + 2 / p) - 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p - 1 / 2)) 2, ← Real.rpow_mul two_pos.le]
    push_cast
    rw [show (1 / p - 1 / 2) * (2 : ℝ) = 2 / p - 1 by ring,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 2; ring
  rw [mul_one, mul_one, hden_eq, div_eq_mul_inv,
    Real.mul_rpow (by norm_num) (inv_nonneg.mpr hden_pos.le),
    ← Real.rpow_neg_one (2 ^ (1 + 2 / p) - 1), ← Real.rpow_mul hden_pos.le, neg_one_mul]
  congr 1
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le, Real.sqrt_eq_rpow]
  norm_num

end LpAndTable

/-! ### Section 4: Remark 1 Resolution (`Erratum 1`) and Concrete `[Nontrivial]` Witnesses -/

section ErratumAndWitnesses

/-- Unconditional asymptotic upper bound $\gamma_N^{\mathrm{asymp}} \le M_N$ for every diagonal
quadratic seminorm `TauCeti.diagQuadSeminorm a c` (`0 < a`, `0 < c`). -/
theorem diagQuadSeminorm_asympDirichletConst_le_bestEllipsoidVal {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) :
    TauCeti.asympDirichletConst (TauCeti.diagQuadSeminorm a c ha.le hc.le) ≤
      bestEllipsoidVal (TauCeti.diagQuadSeminorm a c ha.le hc.le) := by
  rw [bestEllipsoidVal_diagQuadSeminorm ha hc]
  exact TauCeti.asympDirichletConst_diagQuadSeminorm_le ha hc

/-- For Euclidean-scaled diagonal norms (`a = c > 0`), the uniform Dirichlet constant also
satisfies $\gamma_N \le M_N$. -/
theorem diagQuadSeminorm_self_uniformDirichletConst_le_bestEllipsoidVal {a : ℝ} (ha : 0 < a) :
    TauCeti.uniformDirichletConst (TauCeti.diagQuadSeminorm a a ha.le ha.le) ≤
      bestEllipsoidVal (TauCeti.diagQuadSeminorm a a ha.le ha.le) := by
  rw [bestEllipsoidVal_diagQuadSeminorm ha ha, show 4 * a * a / 3 = 4 * a ^ 2 / 3 by ring]
  exact TauCeti.uniformDirichletConst_diagQuadSeminorm_self_le ha

/-- For the planar Euclidean norm `lpSeminorm 2 2`, the uniform Dirichlet constant satisfies
$\gamma_N \le M_N$. -/
theorem uniformDirichletConst_lpSeminorm_two_le_bestEllipsoidVal :
    TauCeti.uniformDirichletConst (lpSeminorm 2 2 (by norm_num)) ≤
      bestEllipsoidVal (lpSeminorm 2 2 (by norm_num)) := by
  rw [lpSeminorm_two_eq_diagQuad]
  exact diagQuadSeminorm_self_uniformDirichletConst_le_bestEllipsoidVal one_pos

/-- Strict separation for the anisotropic diagonal quadratic norm
`TauCeti.diagQuadSeminorm (1 / 100) 1`: `bestEllipsoidVal N < TauCeti.uniformDirichletConst N`
and `TauCeti.uniformDirichletConst N ∉ TauCeti.dirichletSpectrum 2 N`, refuting the unconditional
equality `bestEllipsoidVal N = TauCeti.uniformDirichletConst N` and `TauCeti.dirichletSpectrum 2 N =
Set.Icc 0 (TauCeti.uniformDirichletConst N)` when `a ≠ c`. -/
theorem erratum1_bestEllipsoidVal_lt_uniformDirichletConst :
    let N := TauCeti.diagQuadSeminorm (1 / 100) 1 (by norm_num) zero_le_one
    bestEllipsoidVal N < TauCeti.uniformDirichletConst N ∧
      TauCeti.uniformDirichletConst N ∉ TauCeti.dirichletSpectrum 2 N := by
  intro N
  have hval : bestEllipsoidVal N = (4 * (1 / 100 : ℝ) * 1 / 3) ^ (1 / 4 : ℝ) :=
    bestEllipsoidVal_diagQuadSeminorm (by norm_num) one_pos
  have hlt : bestEllipsoidVal N < TauCeti.uniformDirichletConst N := by
    rw [hval]
    exact TauCeti.lt_uniformDirichletConst_diagQuad_separation
  refine ⟨hlt, fun hmem ↦ ?_⟩
  have hsub := TauCeti.dirichletSpectrum_diagQuadSeminorm_subset (by norm_num : (0 : ℝ) < 1 / 100)
    one_pos hmem
  have hle : TauCeti.uniformDirichletConst N ≤ bestEllipsoidVal N := by
    rw [hval]
    exact hsub.2
  linarith

/-- Negative witness: the degenerate seminorm `TauCeti.diagQuadSeminorm 1 0` admits no valid
ellipsoid comparison bounds. -/
theorem not_isEllipsoidBounds_degenerate (a c D : ℝ) :
    ¬ IsEllipsoidBounds (TauCeti.diagQuadSeminorm 1 0 zero_le_one le_rfl) a c D := by
  intro h
  have h1 := h.snd_le_apply_sq
  have h0 : TauCeti.diagQuadSeminorm 1 0 zero_le_one le_rfl ![0, 1] = 0 := by simp
  rw [h0, zero_pow two_ne_zero] at h1
  linarith [h.c_pos]

/-- Negative optimality witness: for `normSeminorm ℝ (Fin 2 → ℝ)`, the parameters
`(1 / 2, 1 / 2, 2)` satisfy `IsEllipsoidBounds` yet fail `IsBestEllipsoid`. -/
theorem not_isBestEllipsoid_normSeminorm_subopt :
    IsEllipsoidBounds (normSeminorm ℝ (Fin 2 → ℝ)) (1 / 2) (1 / 2) 2 ∧
      ¬ IsBestEllipsoid (normSeminorm ℝ (Fin 2 → ℝ)) (1 / 2) (1 / 2) 2 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hopt := isBestEllipsoid_normSeminorm.1
  refine ⟨⟨h12, h12, by norm_num, fun u ↦ ⟨hopt.lower_le u, (hopt.le_upper u).trans ?_⟩⟩, ?_⟩
  · have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg _)
  · intro hbest
    rw [isBestEllipsoid_iff, bestEllipsoidVal_normSeminorm, ellipsoidBoundConstant_def] at hbest
    have h4 := congrArg (· ^ 4) hbest.2
    rw [pow_four_rpow_one_fourth (by norm_num),
      show ((7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 7⁻¹ by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
        norm_num] at h4
    norm_num at h4

/-- Concrete positive witness for `2 < p` at `p = 3`: `lpSeminorm 2 3` is definite, attains
`IsBestEllipsoid` at `(2 ^ (-1 / 3), 2 ^ (-1 / 3), 2 ^ (1 / 6))`, and has positive
`bestEllipsoidVal` matching the closed-form evaluation. -/
theorem lpSeminorm_three_witness :
    let N := lpSeminorm 2 3 (by norm_num)
    N.IsDefinite ∧
      IsBestEllipsoid N (2 ^ (-(1 / 3 : ℝ))) (2 ^ (-(1 / 3 : ℝ))) (2 ^ (1 / 6 : ℝ)) ∧
      bestEllipsoidVal N = 8 ^ (1 / 6 : ℝ) * (8 - 4 ^ (1 / 3 : ℝ)) ^ (-(1 / 4 : ℝ)) ∧
      0 < bestEllipsoidVal N := by
  intro N
  have hN : N.IsDefinite := isDefinite_lpSeminorm 2 3 (by norm_num)
  have hbest : IsBestEllipsoid N (2 ^ (-(1 / 3 : ℝ))) (2 ^ (-(1 / 3 : ℝ))) (2 ^ (1 / 6 : ℝ)) := by
    have h := isBestEllipsoid_lpSeminorm_gt_two (by norm_num : (2 : ℝ) < 3)
    rw [show (2 : ℝ) / 3 - 1 = -(1 / 3 : ℝ) by norm_num,
      show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num] at h
    exact h
  have hval : bestEllipsoidVal N =
      8 ^ (1 / 6 : ℝ) * (8 - 4 ^ (1 / 3 : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    have h := bestEllipsoidVal_lpSeminorm_gt_two (by norm_num : (2 : ℝ) < 3)
    rw [show (1 : ℝ) / (2 * 3) = 1 / 6 by norm_num,
      show (1 : ℝ) / 3 = (1 / 3 : ℝ) by norm_num] at h
    exact h
  exact ⟨hN, hbest, hval, bestEllipsoidVal_pos hN⟩

/-- Concrete positive witness for `1 ≤ p < 2` at the taxicab norm `p = 1`: `lpSeminorm 2 1` is
definite, attains `IsBestEllipsoid` at `(1, 1, Real.sqrt 2)`, and has `bestEllipsoidVal N =
Real.sqrt 2 * 7 ^ (-1 / 4)`. -/
theorem lpSeminorm_one_witness :
    let N := lpSeminorm 2 1 le_rfl
    N.IsDefinite ∧
      IsBestEllipsoid N 1 1 (Real.sqrt 2) ∧
      bestEllipsoidVal N = Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      0 < bestEllipsoidVal N := by
  intro N
  have hN : N.IsDefinite := isDefinite_lpSeminorm 2 1 le_rfl
  have hbest : IsBestEllipsoid N 1 1 (Real.sqrt 2) := by
    have h := isBestEllipsoid_lpSeminorm_lt_two (p := 1) le_rfl (by norm_num)
    rw [show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    exact h
  have hval : bestEllipsoidVal N = Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h := bestEllipsoidVal_lpSeminorm_lt_two (p := 1) le_rfl (by norm_num)
    rw [show (1 : ℝ) + 2 / 1 = 3 by norm_num,
      show (2 : ℝ) ^ (3 : ℝ) - 1 = 7 by norm_num] at h
    exact h
  exact ⟨hN, hbest, hval, bestEllipsoidVal_pos hN⟩

end ErratumAndWitnesses

end Papers.arxiv_2308_03049
