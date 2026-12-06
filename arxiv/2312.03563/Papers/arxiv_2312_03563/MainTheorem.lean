module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs
public import Papers.arxiv_2312_03563.HighDegreeNeighborhood
public import Papers.arxiv_2312_03563.LowDegreeColoring
public import Papers.arxiv_2312_03563.MaxDegree

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Three-Step List Coloring and Main Theorem (Theorem 1)

This module completes the formalization of Frieze and Raut (`arXiv:2312.03563`) in Lean with
standard axioms: Section 3's three-stage greedy list coloring of $G^2 = G_{n, c/n}^2$ using
lists of size $\lfloor (1 + 3\theta(n)^{1/3})\Delta(G) \rfloor$, Theorem 1
establishing $\chi(G^2) \sim \chi_\ell(G^2) \sim \Delta(G) \sim \log n / \log\log n$ w.h.p., and
an explicit finite nontriviality witness on $P_4$ under `sparseGnp`.

## Main declarations

- `holdsWhp_isChoosable_graphSquare_targetListSize`,
  `holdsWhp_listChromaticNumber_graphSquare_le_targetListSize`: Section 3 greedy list coloring of
  $G^2$, proving `(graphSquare G).IsChoosable ⌊targetListSize n G⌋₊` and
  `(graphSquare G).listChromaticNumber ≤ targetListSize n G` w.h.p.
- `holdsWhp_main_th1`: Theorem 1, establishing w.h.p. the finite sandwich
  $\Delta(G) + 1 \le \chi(G^2) \le \chi_\ell(G^2) \le \lfloor (1 + 3\theta^{1/3})\Delta(G) \rfloor$
  together with all six asymptotic equivalences $\chi(G^2) \sim \chi_\ell(G^2) \sim \Delta(G)
  \sim \log n / \log\log n$.
- `holdsWhp_chromaticNumber_div_listChromaticNumber_asymp`,
  `holdsWhp_chromaticNumber_graphSquare_asymp`,
  `holdsWhp_listChromaticNumber_graphSquare_asymp`: projection corollaries for the individual
  asymptotic equivalences of Theorem 1.
- `sparseProb_pos_and_lt_one`, `exists_nontrivial_sparseGnp_graphSquare_witness`: intended-domain
  non-vacuity witnesses confirming $0 < \mathrm{sparseProb}\,c\,n < 1$ for $0 < c < n$ and
  exhibiting $P_4$ with $\Delta + 1 = \chi(P_4^2) = \chi_\ell(P_4^2) = 3$, $P_4^2 \neq \top$, and
  strictly positive `sparseGnp 1 4` singleton mass.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Theorem 1, lines 235–240; Figure 1, lines 245–319): `holdsWhp_main_th1`,
  `holdsWhp_chromaticNumber_div_listChromaticNumber_asymp`,
  `holdsWhp_chromaticNumber_graphSquare_asymp`, `holdsWhp_listChromaticNumber_graphSquare_asymp`.
- Section 3 (Steps 1–3 greedy list coloring, lines 622–635):
  `holdsWhp_isChoosable_graphSquare_targetListSize`,
  `holdsWhp_listChromaticNumber_graphSquare_le_targetListSize`.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Section 3 Three-Step Greedy List Coloring -/

private lemma tendsto_thetaParam_rpow_one_third_zero :
    Tendsto (fun n : ℕ ↦ (thetaParam n) ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) (nhds 0) (nhds ((0 : ℝ) ^ ((1 : ℝ) / 3))) :=
    (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))).tendsto
  rw [Real.zero_rpow (by norm_num)] at h0
  exact h0.comp tendsto_thetaParam_zero

private lemma tendsto_thetaParam_rpow_one_sixth_zero :
    Tendsto (fun n : ℕ ↦ (thetaParam n) ^ ((1 : ℝ) / 6)) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 6)) (nhds 0) (nhds ((0 : ℝ) ^ ((1 : ℝ) / 6))) :=
    (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 6) (Or.inr (by norm_num))).tendsto
  rw [Real.zero_rpow (by norm_num)] at h0
  exact h0.comp tendsto_thetaParam_zero

private lemma tendsto_log_div_log_log_sq_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 2) atTop atTop := by
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x ^ 2) atTop atTop := by
    refine Tendsto.congr' (f₁ := fun x : ℝ ↦ (Real.log x ^ 2 / x)⁻¹)
      (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [inv_div]) ?_
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (zero_lt_one.trans hx)
  exact hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_three_step_list_budget {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      0 < thetaParam n ∧
        ∀ G : SimpleGraph (Fin n), friezeKaronskiLower n ≤ (maxDeg G : ℝ) →
          ((⌊deltaOneBound n G⌋₊ +
            (⌊(6 + 2 * c) * epsParam n * (maxDeg G : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤
              targetListSize n G := by
  have hθ_le1 := (tendsto_order.mp tendsto_thetaParam_zero).2 1 one_pos
  have hθ_half := (tendsto_order.mp tendsto_thetaParam_zero).2 (2 / 3 : ℝ) (by norm_num)
  have hθ16 := (tendsto_order.mp tendsto_thetaParam_rpow_one_sixth_zero).2
    (1 / (2 * (6 + 2 * c))) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1, eventually_thetaParam_pos,
    eventually_friezeKaronskiLower_pos, hθ_le1, hθ_half, hθ16,
    tendsto_log_div_log_log_sq_atTop.eventually_ge_atTop 4] with
    n hn2 hll hlll1 hθ_pos hF_pos hθ1 hθ_half hθ16_lt hL_sq
  refine ⟨hθ_pos, fun G hlow ↦ ?_⟩
  set L : ℝ := Real.log (n : ℝ)
  set ℓ : ℝ := Real.log L
  set ℓ₃ : ℝ := Real.log ℓ
  set θ : ℝ := thetaParam n
  set ε : ℝ := epsParam n
  set Δ : ℝ := (maxDeg G : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have hθ_eq : θ = 4 * ℓ₃ / ℓ := thetaParam_def n
  have hθ_ge_inv : 1 / ℓ ≤ θ := by
    rw [hθ_eq]
    exact div_le_div_of_nonneg_right (by linarith) hll.le
  have hθ_le_13 : θ ≤ θ ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1.le (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hF_lb : (1 / 2 : ℝ) * (L / ℓ) ≤ friezeKaronskiLower n := by
    rw [friezeKaronskiLower_def]
    have h3 : 3 * ℓ₃ / ℓ ≤ 1 / 2 := by
      have : ℓ₃ / ℓ = θ / 4 := by rw [hθ_eq]; ring
      rw [mul_div_assoc, this]
      linarith
    calc (1 / 2 : ℝ) * (L / ℓ) = (L / ℓ) * (1 - 1 / 2) := by ring
      _ ≤ (L / ℓ) * (1 - 3 * ℓ₃ / ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL_pos.le hll.le)
  have h2_le_prod : 2 ≤ θ ^ ((1 : ℝ) / 3) * Δ := by
    have h1 : (2 : ℝ) ≤ (1 / ℓ) * ((1 / 2 : ℝ) * (L / ℓ)) := by
      have heq : (1 / ℓ) * ((1 / 2 : ℝ) * (L / ℓ)) = (1 / 2 : ℝ) * (L / ℓ ^ 2) := by ring
      rw [heq]
      linarith
    have h2 : (1 / ℓ) * ((1 / 2 : ℝ) * (L / ℓ)) ≤ θ ^ ((1 : ℝ) / 3) * friezeKaronskiLower n :=
      mul_le_mul (hθ_ge_inv.trans hθ_le_13) hF_lb (by positivity)
        (Real.rpow_nonneg hθ_pos.le _)
    have h3 : θ ^ ((1 : ℝ) / 3) * friezeKaronskiLower n ≤ θ ^ ((1 : ℝ) / 3) * Δ :=
      mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hθ_pos.le _)
    exact h1.trans (h2.trans h3)
  have heps_split : ε = θ ^ ((1 : ℝ) / 3) * θ ^ ((1 : ℝ) / 6) := by
    dsimp only [ε]
    rw [epsParam_eq_rpow, ← Real.rpow_add hθ_pos]
    congr 1
    norm_num
  have hcoeff_16 : (6 + 2 * c) * θ ^ ((1 : ℝ) / 6) ≤ 1 / 2 := by
    have hpos : 0 < 6 + 2 * c := by positivity
    calc (6 + 2 * c) * θ ^ ((1 : ℝ) / 6)
        ≤ (6 + 2 * c) * (1 / (2 * (6 + 2 * c))) := by gcongr
      _ = 1 / 2 := by field_simp [show 6 + 2 * c ≠ 0 by positivity]
  have hr_bound : (6 + 2 * c) * ε * Δ ≤ (1 / 2 : ℝ) * (θ ^ ((1 : ℝ) / 3) * Δ) := by
    have hnn : 0 ≤ θ ^ ((1 : ℝ) / 3) * Δ := mul_nonneg (Real.rpow_nonneg hθ_pos.le _)
      (Nat.cast_nonneg _)
    calc (6 + 2 * c) * ε * Δ
        = ((6 + 2 * c) * θ ^ ((1 : ℝ) / 6)) * (θ ^ ((1 : ℝ) / 3) * Δ) := by
          rw [heps_split]; ring
      _ ≤ (1 / 2 : ℝ) * (θ ^ ((1 : ℝ) / 3) * Δ) := mul_le_mul_of_nonneg_right hcoeff_16 hnn
  have hδ₁_nn : 0 ≤ deltaOneBound n G := by
    rw [deltaOneBound_def]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg two_pos.le
      (Real.rpow_nonneg hθ_pos.le _))) (Nat.cast_nonneg _)
  have hr_nn : 0 ≤ (6 + 2 * c) * epsParam n * (maxDeg G : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (epsParam_def n ▸ Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)
  push_cast
  have hf₁ : (⌊deltaOneBound n G⌋₊ : ℝ) ≤ deltaOneBound n G := Nat.floor_le hδ₁_nn
  have hf₂ : (⌊(6 + 2 * c) * epsParam n * (maxDeg G : ℝ)⌋₊ : ℝ) ≤
      (6 + 2 * c) * ε * Δ := Nat.floor_le hr_nn
  have htarget_eq : targetListSize n G =
      deltaOneBound n G + (1 / 2 : ℝ) * (θ ^ ((1 : ℝ) / 3) * Δ) +
        (1 / 2 : ℝ) * (θ ^ ((1 : ℝ) / 3) * Δ) := by
    rw [targetListSize_def, deltaOneBound_def]
    dsimp only [θ, Δ]
    ring
  have h1_le : (1 : ℝ) ≤ (1 / 2 : ℝ) * (θ ^ ((1 : ℝ) / 3) * Δ) := by linarith
  linarith

/-- **Section 3 Three-Step Greedy List Coloring**: w.h.p. $G^2$ for $G \sim G_{n, c/n}$ is
$\lfloor (1 + 3\theta(n)^{1/3})\Delta(G) \rfloor$-choosable. -/
theorem holdsWhp_isChoosable_graphSquare_targetListSize {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ (graphSquare G).IsChoosable ⌊targetListSize n G⌋₊) := by
  have hall := (((holdsWhp_squareNbrCountIn_vEpsSet_le hc).and
    (holdsWhp_squareNbrCountIn_wEpsSet_le hc)).and
    (holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three hc)).and
    (holdsWhp_lower_le_maxDeg hc)
  refine hall.mono_eventually ?_
  filter_upwards [eventually_three_step_list_budget hc, eventually_epsParam_pos] with
    n ⟨hθ_pos, hbud⟩ heps G ⟨⟨⟨hcor1, hcor2⟩, hdens⟩, hlow⟩
  have hsum : ⌊deltaOneBound n G⌋₊ +
      (⌊2 * (((6 + 2 * c) / 2) * epsParam n * (maxDeg G : ℝ))⌋₊ + 1) ≤
        ⌊targetListSize n G⌋₊ := by
    have heq : 2 * (((6 + 2 * c) / 2) * epsParam n * (maxDeg G : ℝ)) =
        (6 + 2 * c) * epsParam n * (maxDeg G : ℝ) := by ring
    rw [heq]
    exact Nat.le_floor (hbud G hlow)
  exact isChoosable_graphSquare_of_three_step hsum
    (fun v _ ↦ Nat.le_floor (hcor1 v))
    (fun v hv ↦ Nat.le_floor (hcor2 v hv))
    fun S hdisj ↦ (hdens S hdisj).trans (by
      have h3 : (3 : ℝ) ≤ (6 + 2 * c) / 2 := by linarith
      have hnn : 0 ≤ epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by positivity
      calc 3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)
          = 3 * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by ring
        _ ≤ ((6 + 2 * c) / 2) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 hnn
        _ = ((6 + 2 * c) / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring)

/-- **List-Chromatic Upper Bound**: w.h.p.
$\chi_\ell(G^2) \le (1 + 3\theta(n)^{1/3})\Delta(G)$ for $G \sim G_{n, c/n}$. -/
theorem holdsWhp_listChromaticNumber_graphSquare_le_targetListSize {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ ((graphSquare G).listChromaticNumber : ℝ) ≤ targetListSize n G) := by
  refine (holdsWhp_isChoosable_graphSquare_targetListSize hc).mono_eventually ?_
  filter_upwards [eventually_thetaParam_pos] with n hθ_pos G hch
  have hle : (graphSquare G).listChromaticNumber ≤ ⌊targetListSize n G⌋₊ :=
    ((graphSquare G).listChromaticNumber_le_iff _).mpr hch
  have htarget_nn : 0 ≤ targetListSize n G := by
    rw [targetListSize_def]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (Real.rpow_nonneg hθ_pos.le _))) (Nat.cast_nonneg _)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le htarget_nn)

/-! ### 2. Main Theorem and Asymptotic Equivalences -/

/-- **Theorem 1**: For $p = c/n$ with constant $c > 0$ and $G \sim G_{n, p}$,
with high probability as $n \to \infty$, the square graph $G_2 = G^2$ satisfies
$\Delta(G) + 1 \le \chi(G_2) \le \chi_\ell(G_2) \le \lfloor (1 + 3\theta(n)^{1/3})\Delta(G) \rfloor$
and simultaneously $\chi(G_2) \sim \chi_\ell(G_2) \sim \Delta(G) \sim \frac{\log n}{\log\log n}$
(recorded for every $\varepsilon > 0$ via all six pairwise relative-ratio bounds
$|\cdot / \cdot - 1| \le \varepsilon$). -/
theorem holdsWhp_main_th1 {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HoldsWhp c (fun n G ↦
      (graphSquare G).chromaticNumber ≠ ⊤ ∧
      1 ≤ maxDeg G ∧
      maxDeg G + 1 ≤ (graphSquare G).chromaticNumber.toNat ∧
      (graphSquare G).chromaticNumber.toNat ≤ (graphSquare G).listChromaticNumber ∧
      (graphSquare G).listChromaticNumber ≤ ⌊targetListSize n G⌋₊ ∧
      |((graphSquare G).chromaticNumber.toNat : ℝ) /
          ((graphSquare G).listChromaticNumber : ℝ) - 1| ≤ ε ∧
      |((graphSquare G).chromaticNumber.toNat : ℝ) / (maxDeg G : ℝ) - 1| ≤ ε ∧
      |((graphSquare G).listChromaticNumber : ℝ) / (maxDeg G : ℝ) - 1| ≤ ε ∧
      |(maxDeg G : ℝ) / (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε ∧
      |((graphSquare G).chromaticNumber.toNat : ℝ) /
          (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε ∧
      |((graphSquare G).listChromaticNumber : ℝ) /
          (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε) := by
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_eps4 : δ ≤ ε / 4 := min_le_left _ _
  have hall := ((holdsWhp_isChoosable_graphSquare_targetListSize hc).and
    (holdsWhp_one_le_maxDeg hc)).and (holdsWhp_maxDeg_asymp hc hδ_pos)
  refine hall.mono_eventually ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos, eventually_thetaParam_pos,
    (tendsto_order.mp tendsto_thetaParam_rpow_one_third_zero).2 (δ / 3) (by positivity)] with
    n hn2 hll hθ_pos hθ13 G ⟨⟨hchoos, hmax1⟩, hasymp⟩
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hntop : (graphSquare G).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, (graphSquare G).colorable_of_fintype⟩
  have hlo : maxDeg G + 1 ≤ (graphSquare G).chromaticNumber.toNat :=
    maxDeg_add_one_le_chromaticNumber_graphSquare G
  have hmid : (graphSquare G).chromaticNumber.toNat ≤ (graphSquare G).listChromaticNumber :=
    chromaticNumber_graphSquare_le_listChromaticNumber G
  have hhi : (graphSquare G).listChromaticNumber ≤ ⌊targetListSize n G⌋₊ :=
    ((graphSquare G).listChromaticNumber_le_iff _).mpr hchoos
  set r : ℝ := 3 * (thetaParam n) ^ ((1 : ℝ) / 3)
  set Δ : ℝ := (maxDeg G : ℝ)
  set χ : ℝ := ((graphSquare G).chromaticNumber.toNat : ℝ)
  set χl : ℝ := ((graphSquare G).listChromaticNumber : ℝ)
  set qFK : ℝ := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) (Real.rpow_nonneg hθ_pos.le _)
  have hr_le : r ≤ δ := by dsimp only [r]; linarith
  have hr_le_eps : r ≤ ε := hr_le.trans (hδ_eps4.trans (by linarith))
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr hmax1
  have hΔ_le_χ : Δ ≤ χ := by
    dsimp only [Δ, χ]
    exact_mod_cast (by omega : maxDeg G ≤ (graphSquare G).chromaticNumber.toNat)
  have hχ_le_χl : χ ≤ χl := by dsimp only [χ, χl]; exact_mod_cast hmid
  have hχ_pos : 0 < χ := lt_of_lt_of_le hΔ_pos hΔ_le_χ
  have hχl_pos : 0 < χl := lt_of_lt_of_le hχ_pos hχ_le_χl
  have hχl_le_target : χl ≤ (1 + r) * Δ := by
    have hfl : χl ≤ (⌊targetListSize n G⌋₊ : ℝ) := Nat.cast_le.mpr hhi
    have hnn : 0 ≤ targetListSize n G := by
      rw [targetListSize_def]; exact mul_nonneg (by linarith) hΔ_pos.le
    exact hfl.trans ((Nat.floor_le hnn).trans_eq (targetListSize_def n G))
  have hχ_div_χl : |χ / χl - 1| ≤ ε := by
    have hup : χ / χl ≤ 1 := (div_le_one hχl_pos).mpr hχ_le_χl
    have hlow_mul : (1 - r) * χl ≤ χ := by
      have h1 : (1 - r) * χl ≤ (1 - r) * ((1 + r) * Δ) := by
        rcases le_or_gt (1 - r) 0 with hr1 | hr1
        · exact (mul_nonpos_of_nonpos_of_nonneg hr1 hχl_pos.le).trans
            (by nlinarith [hr_le, hδ_half, hΔ_pos])
        · exact mul_le_mul_of_nonneg_left hχl_le_target hr1.le
      nlinarith [sq_nonneg r]
    have hlow : 1 - r ≤ χ / χl := (le_div_iff₀ hχl_pos).mpr hlow_mul
    rw [abs_le]
    constructor <;> linarith
  have hχ_div_Δ : |χ / Δ - 1| ≤ ε := by
    have h1 : 1 ≤ χ / Δ := (one_le_div hΔ_pos).mpr hΔ_le_χ
    have h2 : χ / Δ ≤ 1 + r := (div_le_iff₀ hΔ_pos).mpr (hχ_le_χl.trans hχl_le_target)
    rw [abs_le]
    constructor <;> linarith
  have hχl_div_Δ : |χl / Δ - 1| ≤ ε := by
    have h1 : 1 ≤ χl / Δ := (one_le_div hΔ_pos).mpr (hΔ_le_χ.trans hχ_le_χl)
    have h2 : χl / Δ ≤ 1 + r := (div_le_iff₀ hΔ_pos).mpr hχl_le_target
    rw [abs_le]
    constructor <;> linarith
  have hqFK_pos : 0 < qFK := div_pos (Real.log_pos (by exact_mod_cast hn2)) hll
  have hΔ_div_qFK : |Δ / qFK - 1| ≤ δ := hasymp
  have hΔ_qFK_bounds : 1 - δ ≤ Δ / qFK ∧ Δ / qFK ≤ 1 + δ := abs_le.mp hΔ_div_qFK |>.imp
    (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hΔ_div_qFK_eps : |Δ / qFK - 1| ≤ ε := hΔ_div_qFK.trans (hδ_eps4.trans (by linarith))
  have hprod_ub : (1 + r) * (1 + δ) ≤ 1 + ε := by
    have hrδ : r * δ ≤ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_right (hr_le.trans hδ_half) hδ_pos.le
    nlinarith
  have hχ_div_qFK : |χ / qFK - 1| ≤ ε := by
    have h1 : 1 - δ ≤ χ / qFK := by
      have : Δ / qFK ≤ χ / qFK := div_le_div_of_nonneg_right hΔ_le_χ hqFK_pos.le
      linarith
    have h2 : χ / qFK ≤ 1 + ε := by
      have hdiv : χ / qFK ≤ (1 + r) * (Δ / qFK) := by
        calc χ / qFK ≤ ((1 + r) * Δ) / qFK :=
              div_le_div_of_nonneg_right (hχ_le_χl.trans hχl_le_target) hqFK_pos.le
          _ = (1 + r) * (Δ / qFK) := by ring
      have hmul : (1 + r) * (Δ / qFK) ≤ (1 + r) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hΔ_qFK_bounds.2 (by linarith)
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hχl_div_qFK : |χl / qFK - 1| ≤ ε := by
    have h1 : 1 - δ ≤ χl / qFK := by
      have : Δ / qFK ≤ χl / qFK := div_le_div_of_nonneg_right (hΔ_le_χ.trans hχ_le_χl) hqFK_pos.le
      linarith
    have h2 : χl / qFK ≤ 1 + ε := by
      have hdiv : χl / qFK ≤ (1 + r) * (Δ / qFK) := by
        calc χl / qFK ≤ ((1 + r) * Δ) / qFK :=
              div_le_div_of_nonneg_right hχl_le_target hqFK_pos.le
          _ = (1 + r) * (Δ / qFK) := by ring
      have hmul : (1 + r) * (Δ / qFK) ≤ (1 + r) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hΔ_qFK_bounds.2 (by linarith)
      linarith
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hntop, hmax1, hlo, hmid, hhi, hχ_div_χl, hχ_div_Δ, hχl_div_Δ,
    hΔ_div_qFK_eps, hχ_div_qFK, hχl_div_qFK⟩

/-- Corollary of Theorem 1: w.h.p. $\chi(G^2) \sim \chi_\ell(G^2)$. -/
theorem holdsWhp_chromaticNumber_div_listChromaticNumber_asymp
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HoldsWhp c (fun _ G ↦
      |((graphSquare G).chromaticNumber.toNat : ℝ) /
          ((graphSquare G).listChromaticNumber : ℝ) - 1| ≤ ε) :=
  (holdsWhp_main_th1 hc hε).mono fun _ _ h ↦ h.2.2.2.2.2.1

/-- Corollary of Theorem 1: w.h.p. $\chi(G^2) \sim \log n / \log\log n$. -/
theorem holdsWhp_chromaticNumber_graphSquare_asymp
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HoldsWhp c (fun n G ↦
      |((graphSquare G).chromaticNumber.toNat : ℝ) /
          (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε) :=
  (holdsWhp_main_th1 hc hε).mono fun _ _ h ↦ h.2.2.2.2.2.2.2.2.2.1

/-- Corollary of Theorem 1: w.h.p. $\chi_\ell(G^2) \sim \log n / \log\log n$. -/
theorem holdsWhp_listChromaticNumber_graphSquare_asymp
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HoldsWhp c (fun n G ↦
      |((graphSquare G).listChromaticNumber : ℝ) /
          (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε) :=
  (holdsWhp_main_th1 hc hε).mono fun _ _ h ↦ h.2.2.2.2.2.2.2.2.2.2

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Non-degeneracy of the sparse edge probability: for $0 < c < n$,
`0 < (sparseProb c n : ℝ) < 1`. -/
theorem sparseProb_pos_and_lt_one {c : ℝ} {n : ℕ} (hc : 0 < c) (hcn : c < (n : ℝ)) :
    0 < (sparseProb c n : ℝ) ∧ (sparseProb c n : ℝ) < 1 := by
  rw [sparseProb_coe_eq hc.le hcn.le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := hc.trans hcn
  exact ⟨div_pos hc hn_pos, (div_lt_one hn_pos).mpr hcn⟩

/-- Intended-domain non-vacuity witness: the $4$-vertex path graph $P_4$ on `Fin 4` satisfies
`G ≠ ⊥`, `G ≠ ⊤`, `graphSquare G ≠ ⊤`, `maxDeg G = 2`,
`maxDeg G + 1 = (graphSquare G).chromaticNumber.toNat = (graphSquare G).listChromaticNumber = 3`,
and carries strictly positive singleton mass in `(0, 1)` under `sparseGnp 1 4`. -/
theorem exists_nontrivial_sparseGnp_graphSquare_witness :
    ∃ G : SimpleGraph (Fin 4),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ graphSquare G ≠ ⊤ ∧
      maxDeg G = 2 ∧
      maxDeg G + 1 = (graphSquare G).chromaticNumber.toNat ∧
      (graphSquare G).chromaticNumber.toNat = (graphSquare G).listChromaticNumber ∧
      (graphSquare G).listChromaticNumber = 3 ∧
      0 < (sparseGnp 1 4).real {G} ∧ (sparseGnp 1 4).real {G} < 1 := by
  let P4 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let : DecidableRel P4.Adj := fun u v ↦ inferInstanceAs
    (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))
  have hne_bot : P4 ≠ ⊥ := by
    intro h
    have hadj : P4.Adj 0 1 := Or.inl rfl
    rw [h] at hadj
    simp at hadj
  have hne_top : P4 ≠ ⊤ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := by decide
    rw [← h] at hadj
    simp [P4] at hadj
  have hsq_ne_top : graphSquare P4 ≠ ⊤ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 3 := by decide
    rw [← h, graphSquare_adj] at hadj
    rcases hadj.2 with h03 | ⟨w, h0w, hw3⟩
    · simp [P4] at h03
    · fin_cases w <;> simp [P4] at h0w hw3
  have hmax : maxDeg P4 = 2 := by
    rw [maxDeg_eq_maxDegree]
    apply le_antisymm
    · refine P4.maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_
      fin_cases v <;> decide
    · exact P4.degree_le_maxDegree 1
  have hchoos : (graphSquare P4).IsChoosable 3 := by
    classical
    have hdeg0 : (graphSquare P4).degree 0 ≤ 2 := by
      have hsub : (graphSquare P4).neighborFinset 0 ⊆ ({1, 2} : Finset (Fin 4)) := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset, graphSquare_adj] at hv
        rcases hv.2 with h0v | ⟨w, h0w, hwv⟩
        · fin_cases v <;> simp_all [P4]
        · fin_cases w <;> fin_cases v <;> simp_all [P4]
      rw [← (graphSquare P4).card_neighborFinset_eq_degree 0]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hcompl : ((graphSquare P4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).IsChoosable 3 := by
      have hset : ({(0 : Fin 4)}ᶜ : Set (Fin 4)) =
          ((Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp
      have hcard : Nat.card (({(0 : Fin 4)}ᶜ : Set (Fin 4))) = 3 := by
        rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
        decide
      have hc0 := ((graphSquare P4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).isChoosable_nat_card
      rwa [hcard] at hc0
    exact isChoosable_succ_of_degree_le hdeg0 hcompl
  have hχl_le3 : (graphSquare P4).listChromaticNumber ≤ 3 :=
    ((graphSquare P4).listChromaticNumber_le_iff 3).mpr hchoos
  have hlo : maxDeg P4 + 1 ≤ (graphSquare P4).chromaticNumber.toNat :=
    maxDeg_add_one_le_chromaticNumber_graphSquare P4
  have hmid : (graphSquare P4).chromaticNumber.toNat ≤ (graphSquare P4).listChromaticNumber :=
    chromaticNumber_graphSquare_le_listChromaticNumber P4
  have hprob_eq : (sparseGnp 1 4).real {P4} = (1 / 4 : ℝ) ^ 3 * (3 / 4 : ℝ) ^ 3 := by
    rw [sparseGnp_def, SimpleGraph.binomialRandom_real_singleton]
    have hp4 : (sparseProb 1 4 : ℝ) = 1 / 4 := by
      rw [sparseProb_coe_eq (c := 1) (n := 4) zero_le_one (by norm_num)]
      norm_num
    have hedge : P4.edgeSet.ncard = 3 := by
      rw [← P4.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    have hch : Nat.choose 4 2 = 6 := by decide
    rw [hp4, hedge, Fintype.card_fin, hch]
    norm_num
  refine ⟨P4, hne_bot, hne_top, hsq_ne_top, hmax, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hprob_eq]; norm_num
  · rw [hprob_eq]; norm_num

end Papers.arxiv_2312_03563
