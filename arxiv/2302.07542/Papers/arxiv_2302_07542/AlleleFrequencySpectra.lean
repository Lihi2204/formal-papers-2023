module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_07542.PopulationScaling

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Unfolded and Folded Allele Frequency Spectra on Unordered Pairs

This module formalizes Section 3.2 (unfolded and folded allele frequency spectra on unordered
vertex pairs, Corollary 1 `cor:edgesum`, the auxiliary edge selection kernel, and interior and
boundary-layer asymptotics) of Kaj, Mugal, and Müller (`arXiv:2302.07542`).

## Main declarations

* `Papers.arxiv_2302_07542.unorderedPairDensity`,
  `Papers.arxiv_2302_07542.foldedMinorDensity`,
  `Papers.arxiv_2302_07542.edgeSelectionKernel`:
  unfolded and folded allele frequency densities on unordered vertex pairs and the auxiliary edge
  selection kernel.
* `Papers.arxiv_2302_07542.unorderedPairDensity_interior_eq_of_detailedBalance`,
  `Papers.arxiv_2302_07542.foldedMinorDensity_interior_eq_of_detailedBalance`:
  interior representations of unfolded and folded spectra under scaled boundary detailed balance
  (Corollary 1 `cor:edgesum`).
* `Papers.arxiv_2302_07542.unorderedPairDensity_zero_layer_eq`,
  `Papers.arxiv_2302_07542.unorderedPairDensity_zero_layer_sub_isBigO_one_div`,
  `Papers.arxiv_2302_07542.unorderedPairDensity_zero_layer_sub_isBigO`,
  `Papers.arxiv_2302_07542.unorderedPairDensity_one_layer_eq`,
  `Papers.arxiv_2302_07542.unorderedPairDensity_one_layer_sub_isBigO_one_div`,
  `Papers.arxiv_2302_07542.unorderedPairDensity_one_layer_sub_isBigO`,
  `Papers.arxiv_2302_07542.foldedMinorDensity_zero_layer_eq`,
  `Papers.arxiv_2302_07542.foldedMinorDensity_zero_layer_sub_isBigO_one_div`,
  `Papers.arxiv_2302_07542.foldedMinorDensity_zero_layer_sub_isBigO`:
  exact representations and sharp $O(1 / N)$ boundary-layer asymptotics of unfolded and folded
  allele frequency spectra (Corollary 1 `cor:edgesum`).
-/

public section

namespace Papers.arxiv_2302_07542

section UndirectedEdgeSpectra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unordered-pair polymorphic density $\mu_N(\langle u, v \rangle, 1 - y, y) =
\mu_N(u, v, y) + \mu_N(v, u, 1 - y)$ when type $v$ has frequency $y$ and type $u$ has
frequency $1 - y$ (Section 3.2, line 612). -/
noncomputable def unorderedPairDensity (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (OmegaN N : ℝ) (u v : V) (y : ℝ) : ℝ :=
  approxInteriorDensity lam gamma eta OmegaN N u v y +
    approxInteriorDensity lam gamma eta OmegaN N v u (1 - y)

/-- Folded minor-allele density $\mu_{\mathrm{fold}}(\langle u, v \rangle, y) =
\mu_N(\langle u, v \rangle, 1 - y, y) + \mu_N(\langle v, u \rangle, 1 - y, y)$ for
$0 < y \le 1/2$ (Section 3.2, line 616). -/
noncomputable def foldedMinorDensity (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (OmegaN N : ℝ) (u v : V) (y : ℝ) : ℝ :=
  unorderedPairDensity lam gamma eta OmegaN N u v y +
    unorderedPairDensity lam gamma eta OmegaN N v u y

/-- Interior representation of the unordered-pair density for $1 / N < y < 1 - 1 / N$
(Corollary 1 `cor:edgesum`, eq. 1):
$$\mu_N(\langle u, v \rangle, 1 - y, y) = \frac{2\eta_u \lambda_{uv}}{\Omega_N}
\frac{e^{2\gamma_{uv} y}}{y(1 - y)}.$$ -/
theorem unorderedPairDensity_interior_eq_of_detailedBalance
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN N : ℝ} {u v : V} {y : ℝ}
    (huv : u ≠ v) (hN : 1 < N) (hy_lo : 1 / N < y) (hy_hi : y < 1 - 1 / N)
    (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    unorderedPairDensity lam gamma eta OmegaN N u v y =
      (2 * eta u * lam u v / OmegaN) * (Real.exp (2 * gamma u v * y) / (y * (1 - y))) := by
  have hNpos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hNpos
  have hy0 : 0 < y := h1N_pos.trans hy_lo
  have hy1 : y < 1 := by linarith
  have h1y_lo : 1 / N < 1 - y := by linarith
  have h1y_hi : 1 - y < 1 := by linarith
  have h1y0 : 0 < 1 - y := sub_pos.mpr hy1
  simp only [unorderedPairDensity, approxInteriorDensity_def, huv, huv.symm, ↓reduceIte,
    hy_lo, hy1, and_self, h1y_lo, h1y_hi]
  have hbal := hdb.2.2 u v huv
  rw [hanti v u] at hbal ⊢
  by_cases hg : gamma u v = 0
  · rw [hg, neg_zero, scaledFixationFactor_zero, mul_one, mul_one] at hbal
    simp only [hg, neg_zero, scaledInteriorKernel_def, ↓reduceIte, mul_zero, zero_mul,
      Real.exp_zero]
    rw [show 2 * eta v * lam v u = 2 * eta u * lam u v by linear_combination 2 * hbal]
    by_cases hOmega : OmegaN = 0
    · simp [hOmega]
    · field_simp [hOmega, hy0.ne', h1y0.ne']; ring
  · have hng : -gamma u v ≠ 0 := neg_ne_zero.mpr hg
    rw [scaledFixationFactor_neg] at hbal
    have hηv : eta v * lam v u * Real.exp (-2 * gamma u v) = eta u * lam u v :=
      (mul_left_inj' (scaledFixationFactor_ne_zero (gamma u v))).mp
        (by simpa [mul_assoc] using hbal)
    simp only [scaledInteriorKernel_def, hg, hng, ↓reduceIte, sub_sub_cancel]
    rw [scaledFixationFactor_of_ne_zero hg, scaledFixationFactor_of_ne_zero hng]
    have h2g : 2 * gamma u v ≠ 0 := mul_ne_zero two_ne_zero hg
    have h2ng : 2 * -gamma u v ≠ 0 := mul_ne_zero two_ne_zero hng
    have hE_ne : Real.exp (-2 * gamma u v) ≠ 0 := Real.exp_ne_zero _
    have hden1 : 1 - Real.exp (-2 * gamma u v) ≠ 0 := fun heq ↦ h2g (by
      linarith [Real.exp_injective (by linarith [Real.exp_zero] :
        Real.exp (-2 * gamma u v) = Real.exp 0)])
    have hexp1 : Real.exp (-2 * gamma u v) * Real.exp (2 * gamma u v * y) =
        Real.exp (-2 * gamma u v * (1 - y)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * gamma u v) * Real.exp (-2 * -gamma u v * y) =
        Real.exp (-2 * gamma u v * (1 - y)) := by rw [← Real.exp_add]; congr 1; ring
    have hEy_inv : Real.exp (2 * gamma u v * y) =
        (Real.exp (-2 * gamma u v))⁻¹ * Real.exp (-2 * gamma u v * (1 - y)) := by
      rw [← hexp1]; field_simp [hE_ne]
    have hE_inv : Real.exp (-2 * -gamma u v) = (Real.exp (-2 * gamma u v))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hEy_neg : Real.exp (-2 * -gamma u v * y) =
        (Real.exp (-2 * gamma u v))⁻¹ * Real.exp (-2 * gamma u v * (1 - y)) := by
      rw [← hexp2]; field_simp [hE_ne]
    have hden2' : 1 - (Real.exp (-2 * gamma u v))⁻¹ =
        -((Real.exp (-2 * gamma u v))⁻¹ * (1 - Real.exp (-2 * gamma u v))) := by
      field_simp [hE_ne]; ring
    have hηv' : 2 * eta v * lam v u =
        2 * eta u * lam u v * (Real.exp (-2 * gamma u v))⁻¹ := by
      have h2 : 2 * eta v * lam v u * Real.exp (-2 * gamma u v) = 2 * eta u * lam u v := by
        linear_combination 2 * hηv
      rw [← h2]; field_simp [hE_ne]
    rw [hηv', hEy_inv, hE_inv, hEy_neg, hden2']
    by_cases hOmega : OmegaN = 0
    · simp [hOmega]
    · have hden1' : 1 - Real.exp (-(gamma u v * 2)) ≠ 0 := by convert hden1 using 3; ring
      have hden1'' : 1 - Real.exp (-(2 * gamma u v)) ≠ 0 := by convert hden1 using 3; ring
      field_simp [hOmega, hden1, hden1', hE_ne, h2g, h2ng, hy0.ne', h1y0.ne']
      field_simp [hden1'']; ring

/-- Interior representation of the folded minor-allele density for $1 / N < y \le 1 / 2$
(Corollary 1 `cor:edgesum`, eq. 2):
$$\mu_{\mathrm{fold}}(\langle u, v \rangle, y) = \frac{2\eta_u \lambda_{uv}}{\Omega_N}
\frac{e^{2\gamma_{uv} y} + e^{2\gamma_{uv}(1 - y)}}{y(1 - y)}.$$ -/
theorem foldedMinorDensity_interior_eq_of_detailedBalance
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN N : ℝ} {u v : V} {y : ℝ}
    (huv : u ≠ v) (hN : 2 < N) (hy_lo : 1 / N < y) (hy_hi : y ≤ 1 / 2)
    (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    foldedMinorDensity lam gamma eta OmegaN N u v y =
      (2 * eta u * lam u v / OmegaN) *
        ((Real.exp (2 * gamma u v * y) + Real.exp (2 * gamma u v * (1 - y))) / (y * (1 - y))) := by
  have hN1 : 1 < N := by linarith
  have hy_hi' : y < 1 - 1 / N := by linarith [one_div_lt_one_div_of_lt zero_lt_two hN]
  have hexp : Real.exp (2 * gamma u v) * Real.exp (2 * -gamma u v * y) =
      Real.exp (2 * gamma u v * (1 - y)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold foldedMinorDensity
  rw [unorderedPairDensity_interior_eq_of_detailedBalance huv hN1 hy_lo hy_hi' hanti hdb,
    unorderedPairDensity_interior_eq_of_detailedBalance huv.symm hN1 hy_lo hy_hi' hanti hdb,
    hanti v u, mul_assoc 2 (eta v), hdb.reverse_mul_eq hanti huv]
  linear_combination (2 * eta u * lam u v / OmegaN / (y * (1 - y))) * hexp

omit [Fintype V] [DecidableEq V] in
/-- Auxiliary edge selection factor $J_{uv}(y) = \frac{1 - e^{-2\gamma(1-y)}}{2\gamma(1-y)}$ for
$\gamma \ne 0$, extended continuously at $\gamma = 0$ by $1$ (proof of Theorem 2, line 951). -/
@[expose] noncomputable def edgeSelectionKernel (gamma y : ℝ) : ℝ :=
  if gamma = 0 then 1
  else (1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma * (1 - y))

omit [Fintype V] [DecidableEq V] in
lemma edgeSelectionKernel_def (gamma y : ℝ) :
    edgeSelectionKernel gamma y =
      if gamma = 0 then 1
      else (1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma * (1 - y)) := rfl

omit [Fintype V] [DecidableEq V] in
lemma scaledInteriorKernel_eq_mul_edgeSelectionKernel (gamma : ℝ) {y : ℝ} (hy0 : y ≠ 0) :
    scaledInteriorKernel gamma y =
      scaledFixationFactor gamma * edgeSelectionKernel gamma y / y := by
  rw [scaledInteriorKernel_def, edgeSelectionKernel_def]
  by_cases hg : gamma = 0
  · simp [hg, scaledFixationFactor_zero]
  · simp only [hg, ↓reduceIte]
    by_cases h1y : 1 - y = 0
    · simp [h1y]
    · field_simp [mul_ne_zero two_ne_zero hg, hy0, h1y]

/-- Exact representation of the unordered-pair density in the lower boundary layer
$0 < y < 1 / N$ (Corollary 1 `cor:edgesum`, line 664):
$$\mu_N(\langle u, v \rangle, 1 - y, y) = \frac{2\eta_u \lambda_{uv}}{\Omega_N}
\left\{(N - \omega_{\gamma_{uv}}) + e^{2\gamma_{uv}} \omega_{-\gamma_{uv}}
\frac{J_{-\gamma_{uv}}(1 - y)}{1 - y}\right\}.$$ -/
theorem unorderedPairDensity_zero_layer_eq
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN N : ℝ} {u v : V} {y : ℝ}
    (huv : u ≠ v) (hN : 2 < N) (hy0 : 0 < y) (hy_hi : y < 1 / N)
    (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    unorderedPairDensity lam gamma eta OmegaN N u v y =
      (2 * eta u * lam u v / OmegaN) *
        ((N - scaledFixationFactor (gamma u v)) +
          Real.exp (2 * gamma u v) * scaledFixationFactor (-gamma u v) *
            edgeSelectionKernel (-gamma u v) (1 - y) / (1 - y)) := by
  have h1N_half : 1 / N < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  have hnot_gt : ¬(1 / N < y ∧ y < 1) := fun h ↦ by linarith [h.1]
  have h1y_lo : 1 / N < 1 - y := by linarith
  have h1y_hi : 1 - y < 1 := by linarith
  have h1y_ne : 1 - y ≠ 0 := (by linarith : 0 < 1 - y).ne'
  simp only [unorderedPairDensity, approxInteriorDensity_def, huv, huv.symm, ↓reduceIte,
    hnot_gt, hy0, hy_hi, and_self, h1y_lo, h1y_hi]
  rw [hanti v u, mul_assoc 2 (eta v), hdb.reverse_mul_eq hanti huv,
    scaledInteriorKernel_eq_mul_edgeSelectionKernel (-gamma u v) h1y_ne]
  ring

/-- Exact representation of the unordered-pair density in the upper boundary layer
$1 - 1 / N < y < 1$ (Corollary 1 `cor:edgesum`, line 671):
$$\mu_N(\langle u, v \rangle, 1 - y, y) = \frac{2\eta_u \lambda_{uv}}{\Omega_N}
\left\{e^{2\gamma_{uv}}(N - \omega_{-\gamma_{uv}}) +
\omega_{\gamma_{uv}} \frac{J_{\gamma_{uv}}(y)}{y}\right\}.$$ -/
theorem unorderedPairDensity_one_layer_eq
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN N : ℝ} {u v : V} {y : ℝ}
    (huv : u ≠ v) (hN : 2 < N) (hy_lo : 1 - 1 / N < y) (hy1 : y < 1)
    (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    unorderedPairDensity lam gamma eta OmegaN N u v y =
      (2 * eta u * lam u v / OmegaN) *
        (Real.exp (2 * gamma u v) * (N - scaledFixationFactor (-gamma u v)) +
          scaledFixationFactor (gamma u v) * edgeSelectionKernel (gamma u v) y / y) := by
  have h1N_half : 1 / N < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  have hy_lo' : 1 / N < y := by linarith
  have hy0 : y ≠ 0 := (lt_trans (one_div_pos.mpr (by linarith : 0 < N)) hy_lo').ne'
  have hnot_gt : ¬(1 / N < 1 - y ∧ 1 - y < 1) := fun h ↦ by linarith [h.1]
  have h1y0 : 0 < 1 - y := sub_pos.mpr hy1
  have h1y_hi : 1 - y < 1 / N := by linarith
  simp only [unorderedPairDensity, approxInteriorDensity_def, huv, huv.symm, ↓reduceIte,
    hy_lo', hy1, and_self, hnot_gt, h1y0, h1y_hi]
  rw [hanti v u, mul_assoc 2 (eta v), hdb.reverse_mul_eq hanti huv,
    scaledInteriorKernel_eq_mul_edgeSelectionKernel (gamma u v) hy0]
  ring

/-- Exact representation of the folded minor-allele density in the boundary layer
$0 < y < 1 / N$ (Corollary 1 `cor:edgesum`, line 638). -/
theorem foldedMinorDensity_zero_layer_eq
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN N : ℝ} {u v : V} {y : ℝ}
    (huv : u ≠ v) (hN : 2 < N) (hy0 : 0 < y) (hy_hi : y < 1 / N)
    (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    foldedMinorDensity lam gamma eta OmegaN N u v y =
      (2 * eta u * lam u v / OmegaN) *
        ((N - scaledFixationFactor (gamma u v)) +
          Real.exp (2 * gamma u v) * (N - scaledFixationFactor (-gamma u v)) +
          Real.exp (2 * gamma u v) * scaledFixationFactor (-gamma u v) *
            edgeSelectionKernel (-gamma u v) (1 - y) / (1 - y) +
          scaledFixationFactor (gamma u v) *
            edgeSelectionKernel (gamma u v) (1 - y) / (1 - y)) := by
  have hexp : Real.exp (2 * gamma u v) * Real.exp (2 * -gamma u v) = 1 := by
    rw [← Real.exp_add, show 2 * gamma u v + 2 * -gamma u v = 0 by ring, Real.exp_zero]
  unfold foldedMinorDensity
  rw [unorderedPairDensity_zero_layer_eq huv hN hy0 hy_hi hanti hdb,
    unorderedPairDensity_zero_layer_eq huv.symm hN hy0 hy_hi hanti hdb,
    hanti v u, neg_neg, mul_assoc 2 (eta v), hdb.reverse_mul_eq hanti huv]
  linear_combination ((2 * eta u * lam u v / OmegaN) * scaledFixationFactor (gamma u v) *
    edgeSelectionKernel (gamma u v) (1 - y) / (1 - y)) * hexp

private lemma abs_exp_sub_one_add_le {x : ℝ} (hx : x ≤ 1 / 2) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  have h1mx : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' h1mx).mpr hmul
  have hdiff : 1 / (1 - x) - (1 + x) = x ^ 2 / (1 - x) := by field_simp [h1mx.ne']; ring
  have hdiv : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
  linarith

private lemma edgeSelectionKernel_one_sub_div_sub_one_isBigO (g : ℝ) {t : ℕ → ℝ}
    (ht : ∀ᶠ N : ℕ in Filter.atTop, 0 < t N ∧ t N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦ edgeSelectionKernel g (1 - t N) / (1 - t N) - 1)
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  by_cases hg : g = 0
  · subst hg
    refine ⟨2, ?_⟩
    filter_upwards [ht, Filter.eventually_ge_atTop 2] with N ⟨ht0, htN⟩ hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hx_le : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hN2
    have h1mt : 0 < 1 - t N := by linarith
    have hrew : edgeSelectionKernel 0 (1 - t N) / (1 - t N) - 1 = t N / (1 - t N) := by
      rw [edgeSelectionKernel_def]; simp only [↓reduceIte]; field_simp [h1mt.ne']; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht0.le h1mt.le), abs_of_pos (one_div_pos.mpr hNpos),
        div_le_iff₀ h1mt]
    nlinarith
  · refine ⟨4 + 4 * |g|, ?_⟩
    filter_upwards [ht, Filter.eventually_ge_atTop (max 2 (⌈4 * |g|⌉₊ + 1))] with N ⟨ht0, htN⟩ hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
    have hNpos : (0 : ℝ) < N := by linarith
    have h4g : 4 * |g| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      have h1 : ⌈4 * |g|⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast (by omega : ⌈4 * |g|⌉₊ ≤ N))
    set x : ℝ := 1 / (N : ℝ)
    have hx_pos : 0 < x := one_div_pos.mpr hNpos
    have hx_le : x ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hN2
    have h1mt : 0 < 1 - t N := by linarith
    set a : ℝ := -g
    have ha : a ≠ 0 := neg_ne_zero.mpr hg
    set u : ℝ := 2 * a * t N
    have hu_nonneg : 0 ≤ 2 * |g| * t N := by positivity
    have hu_eq : |u| = 2 * |g| * t N := by
      simp only [u, abs_mul, abs_two, a, abs_neg, abs_of_pos ht0]
    have h4gt_le1 : 4 * |g| * t N ≤ 1 := by
      have h1 : 4 * |g| * t N ≤ 4 * |g| * x := mul_le_mul_of_nonneg_left htN.le (by positivity)
      have h2 : 4 * |g| * x ≤ 1 := by
        dsimp only [x]; rw [mul_one_div, div_le_iff₀ hNpos]; linarith
      linarith
    have hu_abs : |u| ≤ 1 / 2 := by linarith
    have hq_est : |(Real.exp u - 1) / (2 * a * t N) - 1| ≤ 4 * |g| * t N := by
      have hrew : (Real.exp u - 1) / (2 * a * t N) - 1 =
          (Real.exp u - (1 + u)) / (2 * a * t N) := by
        dsimp only [u]; field_simp [ha, ht0.ne']; ring
      rw [hrew, abs_div, abs_mul, abs_mul, abs_two, show |a| = |g| from abs_neg g, abs_of_pos ht0]
      calc |Real.exp u - (1 + u)| / (2 * |g| * t N)
          ≤ (2 * u ^ 2) / (2 * |g| * t N) :=
            div_le_div_of_nonneg_right
              (abs_exp_sub_one_add_le ((le_abs_self u).trans hu_abs)) hu_nonneg
        _ = 4 * |g| * t N := by
            have husq : u ^ 2 = 4 * |g| ^ 2 * t N ^ 2 := by dsimp only [u, a]; rw [sq_abs]; ring
            rw [husq]; field_simp [(abs_pos.mpr hg).ne', ht0.ne']
    have hq_abs : |(Real.exp u - 1) / (2 * a * t N)| ≤ 2 := by
      have htri := abs_sub_abs_le_abs_sub ((Real.exp u - 1) / (2 * a * t N)) 1
      rw [abs_one] at htri; linarith
    have hinv_est : |(1 - t N)⁻¹ - 1| ≤ 2 * t N := by
      rw [show (1 - t N)⁻¹ - 1 = t N / (1 - t N) by field_simp [h1mt.ne']; ring,
        abs_of_nonneg (div_nonneg ht0.le h1mt.le), div_le_iff₀ h1mt]
      nlinarith [htN, hx_le]
    have hdiff : edgeSelectionKernel g (1 - t N) / (1 - t N) - 1 =
        ((Real.exp u - 1) / (2 * a * t N)) * ((1 - t N)⁻¹ - 1) +
          ((Real.exp u - 1) / (2 * a * t N) - 1) := by
      rw [edgeSelectionKernel_def]; simp only [hg, ↓reduceIte]; dsimp only [u, a]
      rw [show -2 * g * (1 - (1 - t N)) = 2 * -g * t N by ring]
      field_simp [hg, ha, ht0.ne', h1mt.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos, hdiff]
    calc |((Real.exp u - 1) / (2 * a * t N)) * ((1 - t N)⁻¹ - 1) +
          ((Real.exp u - 1) / (2 * a * t N) - 1)|
        ≤ |(Real.exp u - 1) / (2 * a * t N)| * |(1 - t N)⁻¹ - 1| +
            |(Real.exp u - 1) / (2 * a * t N) - 1| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (2 * t N) + 4 * |g| * t N :=
          add_le_add (mul_le_mul hq_abs hinv_est (abs_nonneg _) zero_le_two) hq_est
      _ ≤ (4 + 4 * |g|) * x := by
          rw [show 2 * (2 * t N) + 4 * |g| * t N = (4 + 4 * |g|) * t N by ring]
          exact mul_le_mul_of_nonneg_left htN.le (by positivity)

private lemma exp_mul_scaledFixationFactor_neg (g : ℝ) :
    Real.exp (2 * g) * scaledFixationFactor (-g) = scaledFixationFactor g := by
  rw [scaledFixationFactor_neg, ← mul_assoc, ← Real.exp_add]; simp

private lemma isBigO_one_div_one :
    (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  tendsto_one_div_atTop_nhds_zero_nat.isBigO_one ℝ

private lemma inv_approxNorm_isBigO_one {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    (fun N : ℕ ↦ (approxNorm lam gamma eta (N : ℝ))⁻¹)
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  set c₀ : ℝ := 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg zero_le_two <|
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hdb.1 u) (hlam u v)
  rcases eq_or_lt_of_le hc₀_nn with hc₀_eq | hc₀_pos
  · have hsum0 : ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v = 0 := by linarith
    have hterm0 : ∀ u : V, ∀ v ∈ Finset.univ.erase u, eta u * lam u v = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hdb.1 u) (hlam u v))] at hsum0
      intro u v hv
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
        mul_nonneg (hdb.1 u) (hlam u w))).mp (hsum0 u (Finset.mem_univ u)) v hv
    have hOmega_one : ∀ N : ℝ, approxNorm lam gamma eta N = 1 := fun N ↦ by
      rw [approxNorm_def]
      have hsum : (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v))) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ by
          rw [hterm0 u v hv, zero_mul]
      rw [hsum, mul_zero, add_zero]
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun N ↦ ?_⟩
    rw [hOmega_one]; simp
  · set c₁ : ℝ := 1 + 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta u * lam u v * (1 + selectionSkewIntegral (gamma u v))
    have hdecomp : ∀ N : ℝ, approxNorm lam gamma eta N = c₀ * Real.log N + c₁ := fun N ↦ by
      rw [approxNorm_def]; dsimp only [c₀, c₁]
      have hsplit : (∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v))) =
          (∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v) * Real.log N +
            ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              eta u * lam u v * (1 + selectionSkewIntegral (gamma u v)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit]; ring
    have hlog_top : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ approxNorm lam gamma eta (N : ℝ) := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop ((1 - c₁) / c₀))] with N hN
      rw [hdecomp]
      have h1 : 1 - c₁ ≤ c₀ * Real.log (N : ℝ) := (div_le_iff₀' hc₀_pos).mp hN
      linarith
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hev] with N hN
    have hpos : 0 < approxNorm lam gamma eta (N : ℝ) := lt_of_lt_of_le zero_lt_one hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), abs_one, one_mul]
    exact inv_le_one_of_one_le₀ hN

/-- General $O(1 / N)$ boundary-layer asymptotic at $0 < y_N < 1 / N$ for any normalization
sequence $\Omega_N$ with $\Omega_N^{-1} = O(1)$ (covering `approxNorm`, `stationaryNorm`, and
constant $\Omega_N = 1$ as in the proof of Corollary 1 `cor:edgesum`, line 666). -/
theorem unorderedPairDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN : ℕ → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hOmega : (fun N : ℕ ↦ (OmegaN N)⁻¹) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (OmegaN N) N u v (y N) -
        (2 * eta u * lam u v / OmegaN N) * (N : ℝ))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have hprod := hOmega.mul
    ((edgeSelectionKernel_one_sub_div_sub_one_isBigO (-gamma u v) hy).const_mul_left
      (2 * eta u * lam u v * scaledFixationFactor (gamma u v)))
  refine hprod.congr' ?_ (Filter.Eventually.of_forall fun N ↦ one_mul _)
  filter_upwards [hy, Filter.eventually_ge_atTop 3] with N ⟨hy0, hy_hi⟩ hN
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  rw [unorderedPairDensity_zero_layer_eq huv hN2 hy0 hy_hi hanti hdb,
    exp_mul_scaledFixationFactor_neg]; ring

/-- Sharp $O(1 / N)$ boundary-layer asymptotic at $0 < y_N < 1 / N$ with the Proposition 1
normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line 666): since
$e^{2\gamma_{uv}}\omega_{-\gamma_{uv}} = \omega_{\gamma_{uv}}$ (`scaledFixationFactor_neg`),
the $O(1)$ constant terms $-\omega_{\gamma_{uv}}$ and $+\omega_{\gamma_{uv}}$ cancel
identically, and $\Omega_N^{-1} = O(1)$. -/
theorem unorderedPairDensity_zero_layer_sub_isBigO_one_div
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) * (N : ℝ))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
  unorderedPairDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO huv hanti hdb
    (inv_approxNorm_isBigO_one hlam hdb) hy

/-- Boundary-layer $O(1)$ remainder bound at $0 < y_N < 1 / N$ with the Proposition 1
normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line 666). -/
theorem unorderedPairDensity_zero_layer_sub_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) * (N : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (unorderedPairDensity_zero_layer_sub_isBigO_one_div huv hlam hanti hdb hy).trans
    isBigO_one_div_one

/-- General $O(1 / N)$ boundary-layer asymptotic at $1 - 1 / N < y_N < 1$ for any normalization
sequence $\Omega_N$ with $\Omega_N^{-1} = O(1)$ (Corollary 1 `cor:edgesum`, line 673). -/
theorem unorderedPairDensity_one_layer_sub_isBigO_one_div_of_inv_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN : ℕ → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hOmega : (fun N : ℕ ↦ (OmegaN N)⁻¹) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 1 - 1 / (N : ℝ) < y N ∧ y N < 1) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (OmegaN N) N u v (y N) -
        (2 * eta u * lam u v / OmegaN N) * ((N : ℝ) * Real.exp (2 * gamma u v)))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have ht : ∀ᶠ N : ℕ in Filter.atTop, 0 < 1 - y N ∧ 1 - y N < 1 / (N : ℝ) := by
    filter_upwards [hy] with N ⟨hy_lo, hy1⟩; exact ⟨sub_pos.mpr hy1, by linarith⟩
  have hprod := hOmega.mul
    ((edgeSelectionKernel_one_sub_div_sub_one_isBigO (gamma u v) ht).const_mul_left
      (2 * eta u * lam u v * scaledFixationFactor (gamma u v)))
  refine hprod.congr' ?_ (Filter.Eventually.of_forall fun N ↦ one_mul _)
  filter_upwards [hy, Filter.eventually_ge_atTop 3] with N ⟨hy_lo, hy1⟩ hN
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  rw [sub_sub_cancel, unorderedPairDensity_one_layer_eq huv hN2 hy_lo hy1 hanti hdb]
  linear_combination (2 * eta u * lam u v / OmegaN N) * exp_mul_scaledFixationFactor_neg (gamma u v)

/-- Sharp $O(1 / N)$ boundary-layer asymptotic at $1 - 1 / N < y_N < 1$ with the Proposition 1
normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line 673). -/
theorem unorderedPairDensity_one_layer_sub_isBigO_one_div
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 1 - 1 / (N : ℝ) < y N ∧ y N < 1) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) *
          ((N : ℝ) * Real.exp (2 * gamma u v)))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
  unorderedPairDensity_one_layer_sub_isBigO_one_div_of_inv_isBigO huv hanti hdb
    (inv_approxNorm_isBigO_one hlam hdb) hy

/-- Boundary-layer $O(1)$ remainder bound at $1 - 1 / N < y_N < 1$ with the Proposition 1
normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line 673). -/
theorem unorderedPairDensity_one_layer_sub_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 1 - 1 / (N : ℝ) < y N ∧ y N < 1) :
    (fun N : ℕ ↦
      unorderedPairDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) *
          ((N : ℝ) * Real.exp (2 * gamma u v)))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (unorderedPairDensity_one_layer_sub_isBigO_one_div huv hlam hanti hdb hy).trans
    isBigO_one_div_one

/-- General $O(1 / N)$ folded minor-allele boundary-layer asymptotic at $0 < y_N < 1 / N$ for any
normalization sequence $\Omega_N$ with $\Omega_N^{-1} = O(1)$ (Corollary 1 `cor:edgesum`, line
638). -/
theorem foldedMinorDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {OmegaN : ℕ → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hOmega : (fun N : ℕ ↦ (OmegaN N)⁻¹) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      foldedMinorDensity lam gamma eta (OmegaN N) N u v (y N) -
        (2 * eta u * lam u v / OmegaN N) * ((N : ℝ) * (1 + Real.exp (2 * gamma u v))))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  refine ((unorderedPairDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO huv hanti hdb
    hOmega hy).add
    (unorderedPairDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO huv.symm hanti hdb
      hOmega hy)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with N
  dsimp only [foldedMinorDensity]
  rw [mul_assoc 2 (eta v), hdb.reverse_mul_eq hanti huv]; ring

/-- Sharp $O(1 / N)$ folded minor-allele boundary-layer asymptotic at $0 < y_N < 1 / N$ with the
Proposition 1 normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line
638). -/
theorem foldedMinorDensity_zero_layer_sub_isBigO_one_div
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      foldedMinorDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) *
          ((N : ℝ) * (1 + Real.exp (2 * gamma u v))))
      =O[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
  foldedMinorDensity_zero_layer_sub_isBigO_one_div_of_inv_isBigO huv hanti hdb
    (inv_approxNorm_isBigO_one hlam hdb) hy

/-- Folded minor-allele boundary-layer $O(1)$ remainder bound at $0 < y_N < 1 / N$ with the
Proposition 1 normalization $\Omega_N = \text{approxNorm}$ (Corollary 1 `cor:edgesum`, line
638). -/
theorem foldedMinorDensity_zero_layer_sub_isBigO
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {u v : V} {y : ℕ → ℝ}
    (huv : u ≠ v) (hlam : ∀ a b, 0 ≤ lam a b) (hanti : IsAntisymmetricSelection gamma)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    (hy : ∀ᶠ N : ℕ in Filter.atTop, 0 < y N ∧ y N < 1 / (N : ℝ)) :
    (fun N : ℕ ↦
      foldedMinorDensity lam gamma eta (approxNorm lam gamma eta N) N u v (y N) -
        (2 * eta u * lam u v / approxNorm lam gamma eta N) *
          ((N : ℝ) * (1 + Real.exp (2 * gamma u v))))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (foldedMinorDensity_zero_layer_sub_isBigO_one_div huv hlam hanti hdb hy).trans
    isBigO_one_div_one

end UndirectedEdgeSpectra

end Papers.arxiv_2302_07542
