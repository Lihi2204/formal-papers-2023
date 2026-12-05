module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.HausdorffSGDFinite
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Topology.MetricSpace.BoxDimension

/-!
# Appendix B: Hausdorff-Dimension Generalization Bounds for Continuous-Time SGD

Formalization of the covering-event formulation (`main.tex`, ll. 605–639) and unconditional
asymptotic recovery of the Hausdorff / upper-box dimension generalization bound of Şimşekli et al.
`[Theorem 2]` (`sec:HausdorffSGD`, Appendix B, `main.tex`
ll. 582–639) under standard Lean axioms, together with a concrete `dimH = 1` non-vacuity witness
on `[0, 1]`. The finite-sample grid covering bound (`eq:HausdorffNumber2`) is proved in
`Papers/arxiv-2303.05369/HausdorffSGDFinite.lean`.

## Main declarations

* `Papers.«arxiv-2303.05369».prob_supTrajAbsGenError_le_of_coveringEvent`: finite-sample
  covering-event formulation (`main.tex` ll. 605–615).
* `Papers.«arxiv-2303.05369».prob_supTrajAbsGenError_le_of_dimH`: unconditional asymptotic recovery
  of `[simsekli2020hausdorff, Theorem 2]` from a.s. $\dim_H(K) = \overline{\dim}_B(K) < \infty$.
* `Papers.«arxiv-2303.05369».exists_nontrivial_hausdorffSGD_witness`: concrete non-vacuity witness
  on `[0, 1]` inside `EuclideanSpace ℝ (Fin 1)` with `dimH = upperBoxDim = 1`.

## Source correspondence

* Eq. `(eq:HausdorffNumber2)` & Proof of `[simsekli2020hausdorff, Theorem 2]` (`main.tex`,
  ll. 598–639): `prob_supTrajAbsGenError_le_of_coveringEvent`,
  `prob_supTrajAbsGenError_le_of_dimH`.

## Source notes

* Theorem 2 (`main.tex`, l. 598) holds asymptotically for `n` sufficiently large (step `(a)`,
  l. 612, and eq. `(eq:HausdorffNumber)`, l. 607); `prob_supTrajAbsGenError_le_of_coveringEvent`
  records the finite-`n` hypothesis on the good covering event `E_tilde`, and
  `prob_supTrajAbsGenError_le_of_dimH` establishes the `∀ᶠ n in Filter.atTop` statement from
  almost-sure equality of Hausdorff and upper box-counting dimension.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Topology

section HausdorffDimensionBound

/-- **Covering-event continuous-time SGD dimension bound** (`main.tex`, ll. 605–639):
for fixed `n ≥ 1`, `d ≥ 1`, rational `0 < ε`, and any good event `E_tilde` of probability at least
`1 - δ / 2` on which `W_set` is bounded, `log N_ε(W_{S|U}) ≤ (dim_bd + 1) log^2(n 𝔏^2)`, and
step `(a)` (`main.tex` l. 612) holds,
$$\mathbb{P}_{U, S}\!\left(\sup_{w \in \mathcal{W}_{S|U}} |\mathrm{gen}(S, w)| >
2\sqrt{\frac{(\mathrm{dim}_{\mathrm{bd}} + 1)\log^2(n\mathfrak{L}^2)}{n} +
\frac{\log(7M/\delta)}{n}}\right) \le \delta.$$ -/
theorem prob_supTrajAbsGenError_le_of_coveringEvent {U Z : Type*}
    [MeasurableSpace U] [MeasurableSpace Z] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P_U : Measure U) [IsProbabilityMeasure P_U]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {𝔏 : ℝ} (h𝔏 : 0 < 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * dist w wh)
    (W_set : U → (k : ℕ) → (Fin k → Z) → Set (EuclideanSpace ℝ (Fin d)))
    (hsup_meas : Measurable fun p : U × (ℕ → Z) ↦
      supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2)))
    (hgrid_meas : ∀ (k : ℕ), 1 ≤ k → ∀ (r : ℚ), 0 < r → ∀ (j : Fin d → ℤ),
      MeasurableSet {p : U × (ℕ → Z) |
        j ∈ sgdGridIndices d (r : ℝ) (W_set p.1 k (sgdPrefix k p.2))})
    {M : ℝ} (hM : 1 ≤ M)
    (hM_coup : ∀ u : U, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
      (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) M)
    {ε : ℚ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ)
    (dim_bd : U × (ℕ → Z) → ℝ)
    (E_tilde : Set (U × (ℕ → Z)))
    (hE_prob : (P_U.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) E_tildeᶜ ≤ ENNReal.ofReal (δ / 2))
    (hE_bdd : ∀ p ∈ E_tilde, Bornology.IsBounded (W_set p.1 n (sgdPrefix n p.2)))
    (hE_cov : ∀ p ∈ E_tilde,
      Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) ≤
        (dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2)
    (hstep_a : ∀ p ∈ E_tilde,
      ((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2 + Real.log (4 * M * (n : ℝ) / δ)) /
          (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) ≤
        4 * ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
          Real.log (7 * M / δ) / (n : ℝ)))) :
    let P_inf : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ ↦ μ
    (P_U.prod P_inf) {p : U × (ℕ → Z) |
      2 * Real.sqrt ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
        Real.log (7 * M / δ) / (n : ℝ))) <
        supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))} ≤
      ENNReal.ofReal δ := by
  intro P_inf
  let B_ev : Set (U × (ℕ → Z)) := {p : U × (ℕ → Z) |
    Bornology.IsBounded (W_set p.1 n (sgdPrefix n p.2)) ∧
    Real.sqrt ((Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
      Real.log (2 * M * (n : ℝ) / (δ / 2))) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)) <
      supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))}
  have hsub : {p : U × (ℕ → Z) |
      2 * Real.sqrt ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
        Real.log (7 * M / δ) / (n : ℝ))) <
        supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))} ⊆
      E_tildeᶜ ∪ B_ev := by
    intro p hp
    by_cases hpE : p ∈ E_tilde
    · right
      refine ⟨hE_bdd p hpE, ?_⟩
      have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        linarith
      have hdiv_eq : 2 * M * (n : ℝ) / (δ / 2) = 4 * M * (n : ℝ) / δ := by ring
      have hcov_le := hE_cov p hpE
      have ha_le := hstep_a p hpE
      have hinner_le :
          (Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
            Real.log (2 * M * (n : ℝ) / (δ / 2))) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) ≤
          4 * ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
            Real.log (7 * M / δ) / (n : ℝ))) := by
        rw [hdiv_eq]
        calc (Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
              Real.log (4 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)
            ≤ ((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2 +
                Real.log (4 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) := by
                gcongr
          _ ≤ 4 * ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
                Real.log (7 * M / δ) / (n : ℝ))) := ha_le
      have hsqrt_le :
          Real.sqrt ((Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
            Real.log (2 * M * (n : ℝ) / (δ / 2))) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)) ≤
          2 * Real.sqrt ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
            Real.log (7 * M / δ) / (n : ℝ))) := by
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc Real.sqrt ((Real.log (sgdGridCoverCard d (ε : ℝ) (W_set p.1 n (sgdPrefix n p.2)) : ℝ) +
                Real.log (2 * M * (n : ℝ) / (δ / 2))) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ))
            ≤ Real.sqrt (4 * ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
                Real.log (7 * M / δ) / (n : ℝ)))) := Real.sqrt_le_sqrt hinner_le
          _ = 2 * Real.sqrt ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
                Real.log (7 * M / δ) / (n : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num), hsqrt4]
      exact hsqrt_le.trans_lt hp
    · left; exact hpE
  have hB_prob : (P_U.prod P_inf) B_ev ≤ ENNReal.ofReal (δ / 2) :=
    prob_supTrajAbsGenError_le_of_sgdGridCover hd hn P_U μ hℓ hℓ01 h𝔏.le hLip W_set hsup_meas
      hgrid_meas hM hM_coup hε (half_pos hδ)
  calc (P_U.prod P_inf) {p : U × (ℕ → Z) |
        2 * Real.sqrt ((((dim_bd p + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) / (n : ℝ) +
          Real.log (7 * M / δ) / (n : ℝ))) <
          supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))}
      ≤ (P_U.prod P_inf) (E_tildeᶜ ∪ B_ev) := measure_mono hsub
    _ ≤ (P_U.prod P_inf) E_tildeᶜ + (P_U.prod P_inf) B_ev := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hE_prob hB_prob
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

private lemma eventually_log_quad_dominates {𝔏 : ℝ} (h𝔏 : 0 < 𝔏) {A : ℝ} (hA : 0 < A)
    (s B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ 1 ≤ (n : ℝ) * 𝔏 ^ 2 ∧
      B + s * Real.log (2 * (n : ℝ) * 𝔏 ^ 2) ≤ A * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2 := by
  let C : ℝ := |B + s * Real.log 2| + |s| + 1
  let M₀ : ℝ := max 1 (C / A)
  let N₀ : ℕ := max 1 (Nat.ceil (Real.exp M₀ / 𝔏 ^ 2))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ((Nat.ceil (Real.exp M₀ / 𝔏 ^ 2) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (le_max_right 1 (Nat.ceil (Real.exp M₀ / 𝔏 ^ 2))).trans hn
  have hL2_pos : 0 < 𝔏 ^ 2 := pow_pos h𝔏 2
  have hexp_le : Real.exp M₀ ≤ (n : ℝ) * 𝔏 ^ 2 := by
    have h1 : Real.exp M₀ / 𝔏 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans hn_ceil
    exact (div_le_iff₀ hL2_pos).mp h1
  have hM0_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hx_ge_M0 : M₀ ≤ Real.log ((n : ℝ) * 𝔏 ^ 2) := by
    rw [← Real.log_exp M₀]
    exact Real.log_le_log (Real.exp_pos M₀) hexp_le
  have hx_ge1 : 1 ≤ Real.log ((n : ℝ) * 𝔏 ^ 2) := hM0_ge1.trans hx_ge_M0
  have hnL2_ge1 : 1 ≤ (n : ℝ) * 𝔏 ^ 2 :=
    (Real.one_le_exp (by linarith)).trans hexp_le
  refine ⟨hn1, hnL2_ge1, ?_⟩
  set x : ℝ := Real.log ((n : ℝ) * 𝔏 ^ 2)
  have hlog2 : Real.log (2 * (n : ℝ) * 𝔏 ^ 2) = Real.log 2 + x := by
    rw [show 2 * (n : ℝ) * 𝔏 ^ 2 = 2 * ((n : ℝ) * 𝔏 ^ 2) by ring]
    exact Real.log_mul two_ne_zero (by positivity)
  have hCA : C ≤ A * x := by
    have h1 : C / A ≤ x := (le_max_right _ _).trans hx_ge_M0
    exact ((div_le_iff₀ hA).mp h1).trans_eq (mul_comm x A)
  have hB_le : B + s * Real.log 2 ≤ |B + s * Real.log 2| * x := by
    calc B + s * Real.log 2 ≤ |B + s * Real.log 2| := le_abs_self _
      _ = |B + s * Real.log 2| * 1 := (mul_one _).symm
      _ ≤ |B + s * Real.log 2| * x := by gcongr
  have hs_le : s * x ≤ |s| * x := by
    exact mul_le_mul_of_nonneg_right (le_abs_self s) (by linarith)
  have hx0 : 0 ≤ x := by linarith
  calc B + s * Real.log (2 * (n : ℝ) * 𝔏 ^ 2)
      = (B + s * Real.log 2) + s * x := by rw [hlog2]; ring
    _ ≤ |B + s * Real.log 2| * x + |s| * x := add_le_add hB_le hs_le
    _ = (|B + s * Real.log 2| + |s|) * x := by ring
    _ ≤ C * x := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hx0
    _ ≤ (A * x) * x := mul_le_mul_of_nonneg_right hCA hx0
    _ = A * x ^ 2 := by ring

/-- **Continuous-time SGD Hausdorff-dimension generalization bound** (`main.tex`,
`[simsekli2020hausdorff, Theorem 2]`, ll. 598–639):
for a `0`-`1` valued, `𝔏`-Lipschitz loss `ℓ` (`0 < 𝔏`), under Assumption `a:M` (`HasSGDMCoupling`),
whenever the trajectory `W_set u n (sgdPrefix n ω)` lies in `K u ω` with almost-surely finite
equal Hausdorff and upper-box dimension `dimH (K u ω) = Metric.upperBoxDim (K u ω) < ⊤`,
for all sufficiently large `n`:
$$\mathbb{P}_{U, S}\!\left(\sup_{w \in \mathcal{W}_{S|U}} |\mathrm{gen}(S, w)| >
2\sqrt{\frac{(\dim_H(K) + 1)\log^2(n\mathfrak{L}^2)}{n} +
\frac{\log(7M/\delta)}{n}}\right) \le \delta.$$ -/
theorem prob_supTrajAbsGenError_le_of_dimH {U Z : Type*}
    [MeasurableSpace U] [MeasurableSpace Z] {d : ℕ} (hd : 1 ≤ d)
    (P_U : Measure U) [IsProbabilityMeasure P_U]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {𝔏 : ℝ} (h𝔏 : 0 < 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * dist w wh)
    (W_set : U → (k : ℕ) → (Fin k → Z) → Set (EuclideanSpace ℝ (Fin d)))
    (hsup_meas : ∀ k : ℕ, 1 ≤ k → Measurable fun p : U × (ℕ → Z) ↦
      supTrajAbsGenError μ ℓ (sgdPrefix k p.2) (W_set p.1 k (sgdPrefix k p.2)))
    (hgrid_meas : ∀ (k : ℕ), 1 ≤ k → ∀ (r : ℚ), 0 < r → ∀ (j : Fin d → ℤ),
      MeasurableSet {p : U × (ℕ → Z) |
        j ∈ sgdGridIndices d (r : ℝ) (W_set p.1 k (sgdPrefix k p.2))})
    {M : ℝ} (hM : 1 ≤ M)
    (hM_coup : ∀ u : U, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
      (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) M)
    (K : U → (ℕ → Z) → Set (EuclideanSpace ℝ (Fin d)))
    (hW_sub : ∀ u k ω, 1 ≤ k → W_set u k (sgdPrefix k ω) ⊆ K u ω)
    (hdim_meas : Measurable fun p : U × (ℕ → Z) ↦ dimH (K p.1 p.2))
    (hae_dim : ∀ᵐ p : U × (ℕ → Z) ∂(P_U.prod (Measure.infinitePi fun _ : ℕ ↦ μ)),
      dimH (K p.1 p.2) = Metric.upperBoxDim (K p.1 p.2) ∧ Metric.upperBoxDim (K p.1 p.2) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    let P_inf : Measure (ℕ → Z) := Measure.infinitePi fun _ : ℕ ↦ μ
    ∀ᶠ n : ℕ in Filter.atTop,
      (P_U.prod P_inf) {p : U × (ℕ → Z) |
        2 * Real.sqrt ((((dimH (K p.1 p.2)).toReal + 1) * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2) /
            (n : ℝ) + Real.log (7 * M / δ) / (n : ℝ)) <
          supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))} ≤
        ENNReal.ofReal δ := by
  intro P_inf
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact Filter.Eventually.of_forall fun _ ↦ prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  let E (k : ℕ) : Set (U × (ℕ → Z)) :=
    {p : U × (ℕ → Z) | dimH (K p.1 p.2) < ⊤} ∩
      ⋂ (m : ℕ), ⋂ (_ : k ≤ m), ⋂ (_ : 1 ≤ m), ⋂ (_ : (1 : ℝ) ≤ (m : ℝ) * 𝔏 ^ 2),
        ⋂ (r : ℚ), ⋂ (_ : (1 : ℝ) / (2 * (m : ℝ) * 𝔏 ^ 2) < (r : ℝ)),
          ⋂ (_ : (r : ℝ) ≤ 1 / ((m : ℝ) * 𝔏 ^ 2)),
            ({p : U × (ℕ → Z) |
              sgdGridCount d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) < ⊤} ∩
             {p : U × (ℕ → Z) |
              Real.log ((sgdGridCount d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2))).toReal) ≤
                ((dimH (K p.1 p.2)).toReal + 1) * Real.log ((m : ℝ) * 𝔏 ^ 2) ^ 2})
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    refine (measurableSet_lt hdim_meas measurable_const).inter ?_
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun hm ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr_lo ↦
          MeasurableSet.iInter fun _ ↦ ?_
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : 0 < r :=
      Rat.cast_pos.mp ((by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) * 𝔏 ^ 2)).trans_lt hr_lo)
    have hcnt_m : Measurable fun p : U × (ℕ → Z) ↦
        sgdGridCount d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) :=
      measurable_sgdGridCount_of_meas inferInstance fun j ↦ hgrid_meas m hm r hr_pos j
    have hrhs_m : Measurable fun p : U × (ℕ → Z) ↦
        ((dimH (K p.1 p.2)).toReal + 1) * Real.log ((m : ℝ) * 𝔏 ^ 2) ^ 2 :=
      ((hdim_meas.ennreal_toReal.add measurable_const).mul measurable_const)
    exact (measurableSet_lt hcnt_m measurable_const).inter
      (measurableSet_le hcnt_m.ennreal_toReal.log hrhs_m)
  have hE_mono : Monotone E := by
    intro k₁ k₂ hk p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    simp only [Set.mem_iInter] at hp2 ⊢
    intro m hm hm1 hmL r hr1 hr2
    exact hp2 m (hk.trans hm) hm1 hmL r hr1 hr2
  have hfull_sub : {p : U × (ℕ → Z) |
      dimH (K p.1 p.2) = Metric.upperBoxDim (K p.1 p.2) ∧ Metric.upperBoxDim (K p.1 p.2) < ⊤} ⊆
      ⋃ k : ℕ, E k := by
    rintro p ⟨heq_dim, hlt_top⟩
    have hdim_lt : dimH (K p.1 p.2) < ⊤ := heq_dim ▸ hlt_top
    have hbox_lt : Metric.upperBoxDim (K p.1 p.2) <
        ((dimH (K p.1 p.2)).toNNReal : ℝ≥0∞) + (1 / 2 : ℝ≥0) := by
      have hcoe : ((dimH (K p.1 p.2)).toNNReal : ℝ≥0∞) = dimH (K p.1 p.2) :=
        ENNReal.coe_toNNReal hdim_lt.ne
      rw [← heq_dim, ← hcoe]
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (by norm_num))
    obtain ⟨s, hs_lt, C, hBox⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hbox_lt
    have hs_real_lt : (s : ℝ) < (dimH (K p.1 p.2)).toReal + 1 := by
      have hs_nnreal : s < (dimH (K p.1 p.2)).toNNReal + 1 / 2 := by
        simpa [ENNReal.coe_add] using ENNReal.coe_lt_coe.mp hs_lt
      have hs_r : (s : ℝ) < ((dimH (K p.1 p.2)).toNNReal : ℝ) + 1 / 2 := by
        exact_mod_cast hs_nnreal
      change (s : ℝ) < (dimH (K p.1 p.2)).toReal + 1 / 2 at hs_r
      linarith
    let A : ℝ := (dimH (K p.1 p.2)).toReal + 1
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let K_cov : ℝ := max 1 ((Nat.ceil (3 * Real.sqrt d) + 1 : ℝ) ^ d * (C : ℝ) * 2 ^ (s : ℝ))
    have hK_cov_ge1 : 1 ≤ K_cov := le_max_left _ _
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (eventually_log_quad_dominates h𝔏 hA_pos (s : ℝ) (Real.log K_cov))
    refine Set.mem_iUnion.mpr ⟨k, hdim_lt, ?_⟩
    simp only [Set.mem_iInter]
    intro m hm hm1 hmL r hr_lo hr_hi
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hr_real_pos : (0 : ℝ) < (r : ℝ) :=
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) * 𝔏 ^ 2)).trans_lt hr_lo
    have hr_real_le1 : (r : ℝ) ≤ 1 := hr_hi.trans (div_le_one_of_le₀ hmL (by positivity))
    let r_half : ℝ≥0 := Real.toNNReal ((r : ℝ) / 2)
    have hr_half_pos : 0 < r_half := Real.toNNReal_pos.mpr (half_pos hr_real_pos)
    have hr_half_le1 : r_half ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ (half_pos hr_real_pos).le]
      linarith
    have hBox_r := (Metric.hasBoxScaling_iff.mp hBox).2 hr_half_pos hr_half_le1
    have hcov_lt_top : Metric.coveringNumber r_half (K p.1 p.2) ≠ ⊤ := by
      intro htop
      have h1 : ENat.toENNReal ⊤ ≤ ↑(C * r_half⁻¹ ^ (s : ℝ)) := htop ▸ hBox_r
      simp only [ENat.toENNReal_top, top_le_iff] at h1
      exact ENNReal.coe_ne_top h1
    obtain ⟨hK_fin, hK_card⟩ :=
      sgdGridIndices_ncard_le_mul_coveringNumber hd hr_real_pos hcov_lt_top
    have hW_fin : (sgdGridIndices d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2))).Finite :=
      hK_fin.subset (sgdGridIndices_mono_set (hW_sub p.1 m p.2 hm1))
    refine ⟨sgdGridCount_lt_top_iff.mpr hW_fin, ?_⟩
    change Real.log (sgdGridCount d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2))).toReal ≤
      ((dimH (K p.1 p.2)).toReal + 1) * Real.log ((m : ℝ) * 𝔏 ^ 2) ^ 2
    rw [sgdGridCount_toReal_eq hW_fin]
    have hW_card_le : sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) ≤
        sgdGridCoverCard d (r : ℝ) (K p.1 p.2) :=
      sgdGridCoverCard_mono (hW_sub p.1 m p.2 hm1) hK_fin
    by_cases hcard0 : sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) = 0
    · rw [hcard0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    have hcard_pos : (0 : ℝ) < sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    have hcov_real : ((Metric.coveringNumber r_half (K p.1 p.2)).toNat : ℝ) ≤
        (C : ℝ) * ((r : ℝ) / 2)⁻¹ ^ (s : ℝ) := by
      have h1 : ((Metric.coveringNumber r_half (K p.1 p.2)).toNat : ℝ≥0∞) =
          (Metric.coveringNumber r_half (K p.1 p.2) : ℝ≥0∞) := by
        simpa using congrArg ENat.toENNReal (ENat.natCast_toNat hcov_lt_top)
      have h2 : ((Metric.coveringNumber r_half (K p.1 p.2)).toNat : ℝ≥0) ≤
          C * r_half⁻¹ ^ (s : ℝ) := by
        exact_mod_cast h1.trans_le hBox_r
      have h3 : ((Metric.coveringNumber r_half (K p.1 p.2)).toNat : ℝ) ≤
          ((C * r_half⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h2
      simpa [r_half, Real.coe_toNNReal _ (half_pos hr_real_pos).le] using h3
    have hinv_le : ((r : ℝ) / 2)⁻¹ ≤ 2 * (2 * (m : ℝ) * 𝔏 ^ 2) := by
      have hr_inv : (r : ℝ)⁻¹ ≤ 2 * (m : ℝ) * 𝔏 ^ 2 := by
        rw [inv_le_comm₀ hr_real_pos (by positivity)]
        simpa [one_div] using hr_lo.le
      have : ((r : ℝ) / 2)⁻¹ = 2 * (r : ℝ)⁻¹ := by field_simp
      rw [this]
      linarith
    have hrpow_le : ((r : ℝ) / 2)⁻¹ ^ (s : ℝ) ≤ 2 ^ (s : ℝ) * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ) := by
      calc ((r : ℝ) / 2)⁻¹ ^ (s : ℝ)
          ≤ (2 * (2 * (m : ℝ) * 𝔏 ^ 2)) ^ (s : ℝ) :=
            Real.rpow_le_rpow (by positivity) hinv_le s.coe_nonneg
        _ = 2 ^ (s : ℝ) * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hcard_bound : (sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) : ℝ) ≤
        K_cov * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ) := by
      calc (sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) : ℝ)
          ≤ (sgdGridCoverCard d (r : ℝ) (K p.1 p.2) : ℝ) := by exact_mod_cast hW_card_le
        _ ≤ (Nat.ceil (3 * Real.sqrt d) + 1 : ℝ) ^ d *
              ((Metric.coveringNumber r_half (K p.1 p.2)).toNat : ℝ) := by
            have hcast := Nat.cast_le (α := ℝ).mpr hK_card
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcast
        _ ≤ (Nat.ceil (3 * Real.sqrt d) + 1 : ℝ) ^ d *
              ((C : ℝ) * ((r : ℝ) / 2)⁻¹ ^ (s : ℝ)) := by gcongr
        _ ≤ (Nat.ceil (3 * Real.sqrt d) + 1 : ℝ) ^ d *
              ((C : ℝ) * (2 ^ (s : ℝ) * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ))) := by gcongr
        _ = ((Nat.ceil (3 * Real.sqrt d) + 1 : ℝ) ^ d * (C : ℝ) * 2 ^ (s : ℝ)) *
              (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ) := by ring
        _ ≤ K_cov * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ) := by
            gcongr
            exact le_max_right _ _
    have hlog_le : Real.log (sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) : ℝ) ≤
        Real.log K_cov + (s : ℝ) * Real.log (2 * (m : ℝ) * 𝔏 ^ 2) := by
      calc Real.log (sgdGridCoverCard d (r : ℝ) (W_set p.1 m (sgdPrefix m p.2)) : ℝ)
          ≤ Real.log (K_cov * (2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ)) :=
            Real.log_le_log hcard_pos hcard_bound
        _ = Real.log K_cov + Real.log ((2 * (m : ℝ) * 𝔏 ^ 2) ^ (s : ℝ)) :=
            Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne'
        _ = Real.log K_cov + (s : ℝ) * Real.log (2 * (m : ℝ) * 𝔏 ^ 2) := by
            rw [Real.log_rpow (by positivity)]
    exact hlog_le.trans (hk m hm).2.2
  have hcompl_zero : (P_U.prod P_inf) (⋂ k : ℕ, (E k)ᶜ) = 0 := by
    rw [← Set.compl_iUnion]
    exact measure_mono_null (Set.compl_subset_compl.mpr hfull_sub) (ae_iff.mp hae_dim)
  have htend : Filter.Tendsto (fun k : ℕ ↦ (P_U.prod P_inf) (E k)ᶜ) Filter.atTop (𝓝 0) := by
    rw [← hcompl_zero]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).compl.nullMeasurableSet)
      (fun _ _ h ↦ Set.compl_subset_compl.mpr (hE_mono h)) ⟨0, measure_ne_top _ _⟩
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))))
  have hE₀_prob : (P_U.prod P_inf) (E k₀)ᶜ ≤ ENNReal.ofReal (δ / 2) := (hk₀ k₀ le_rfl).le
  have hev_step : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ 1 ≤ (n : ℝ) * 𝔏 ^ 2 ∧
      (4 / 𝔏 + |Real.log (2 * 𝔏 ^ 2)|) + 1 * Real.log (2 * (n : ℝ) * 𝔏 ^ 2) ≤
        3 * Real.log ((n : ℝ) * 𝔏 ^ 2) ^ 2 :=
    eventually_log_quad_dominates h𝔏 (by norm_num : (0 : ℝ) < 3) 1
      (4 / 𝔏 + |Real.log (2 * 𝔏 ^ 2)|)
  have hev_k0 : ∀ᶠ n : ℕ in Filter.atTop, k₀ ≤ n := Filter.eventually_atTop.mpr ⟨k₀, fun _ h ↦ h⟩
  filter_upwards [hev_step, hev_k0] with n ⟨hn1, hnL2, hdom⟩ hnk0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    linarith
  have hbtwn : (1 : ℝ) / (2 * (n : ℝ) * 𝔏 ^ 2) < 1 / ((n : ℝ) * 𝔏 ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [show (0 : ℝ) < (n : ℝ) * 𝔏 ^ 2 by positivity]
  obtain ⟨ε, hε_lo, hε_hi⟩ := exists_rat_btwn hbtwn
  have hε_pos : (0 : ℚ) < ε :=
    Rat.cast_pos.mp ((by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) * 𝔏 ^ 2)).trans_lt hε_lo)
  refine prob_supTrajAbsGenError_le_of_coveringEvent hd hn1 P_U μ hℓ hℓ01 h𝔏 hLip W_set
    (hsup_meas n hn1) hgrid_meas hM hM_coup hε_pos hδ (fun p ↦ (dimH (K p.1 p.2)).toReal) (E k₀)
    hE₀_prob ?_ ?_ ?_
  · intro p hp
    have hp2 := hp.2
    simp only [Set.mem_iInter] at hp2
    have hcnt := (hp2 n hnk0 hn1 hnL2 ε hε_lo hε_hi.le).1
    exact (isBounded_iff_sgdGridIndices_finite hd (Rat.cast_pos.mpr hε_pos)).mpr
      (sgdGridCount_lt_top_iff.mp hcnt)
  · intro p hp
    have hp2 := hp.2
    simp only [Set.mem_iInter] at hp2
    have hp_ev := hp2 n hnk0 hn1 hnL2 ε hε_lo hε_hi.le
    rw [← sgdGridCount_toReal_eq (sgdGridCount_lt_top_iff.mp hp_ev.1)]
    exact hp_ev.2
  · intro p _
    set D : ℝ := (dimH (K p.1 p.2)).toReal
    have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
    set Ln : ℝ := Real.log ((n : ℝ) * 𝔏 ^ 2)
    have h2n1_ge_n : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      linarith
    have hD_term : ((D + 1) * Ln ^ 2) / (2 * (n : ℝ) - 1) ≤
        4 * ((D + 1) * Ln ^ 2 / (n : ℝ)) - 3 * (Ln ^ 2 / (n : ℝ)) := by
      have h1 : ((D + 1) * Ln ^ 2) / (2 * (n : ℝ) - 1) ≤ (D + 1) * Ln ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn_pos h2n1_ge_n
      have h2 : Ln ^ 2 / (n : ℝ) ≤ (D + 1) * Ln ^ 2 / (n : ℝ) := by
        calc Ln ^ 2 / (n : ℝ) = 1 * (Ln ^ 2 / (n : ℝ)) := (one_mul _).symm
          _ ≤ (D + 1) * (Ln ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (D + 1) * Ln ^ 2 / (n : ℝ) := by ring
      linarith
    have hMδ_gt : 1 < 4 * M / δ := by rw [one_lt_div hδ]; nlinarith
    have hMδ_le : 4 * M / δ ≤ 7 * M / δ := by gcongr; norm_num
    have hlogM_le : Real.log (4 * M / δ) / (2 * (n : ℝ) - 1) ≤
        4 * (Real.log (7 * M / δ) / (n : ℝ)) := by
      have hlog4_pos : 0 < Real.log (4 * M / δ) := Real.log_pos hMδ_gt
      have hlog7_pos : 0 < Real.log (7 * M / δ) :=
        hlog4_pos.trans_le (Real.log_le_log (by positivity) hMδ_le)
      calc Real.log (4 * M / δ) / (2 * (n : ℝ) - 1)
          ≤ Real.log (4 * M / δ) / (n : ℝ) :=
            div_le_div_of_nonneg_left hlog4_pos.le hn_pos h2n1_ge_n
        _ ≤ Real.log (7 * M / δ) / (n : ℝ) := by
            gcongr
        _ ≤ 4 * (Real.log (7 * M / δ) / (n : ℝ)) := by
            have : 0 ≤ Real.log (7 * M / δ) / (n : ℝ) := by positivity
            linarith
    have hlog_split : Real.log (4 * M * (n : ℝ) / δ) = Real.log (4 * M / δ) + Real.log (n : ℝ) := by
      rw [show 4 * M * (n : ℝ) / δ = (4 * M / δ) * (n : ℝ) by ring]
      exact Real.log_mul (by positivity) hn_pos.ne'
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hrem_le : Real.log (n : ℝ) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ) ≤
        3 * (Ln ^ 2 / (n : ℝ)) := by
      have hlogn_div : Real.log (n : ℝ) / (2 * (n : ℝ) - 1) ≤ Real.log (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left hlogn_nn hn_pos h2n1_ge_n
      have h4Lε : 4 * 𝔏 * (ε : ℝ) ≤ (4 / 𝔏) / (n : ℝ) := by
        calc 4 * 𝔏 * (ε : ℝ) ≤ 4 * 𝔏 * (1 / ((n : ℝ) * 𝔏 ^ 2)) := by gcongr
          _ = (4 / 𝔏) / (n : ℝ) := by field_simp [h𝔏.ne', hn_pos.ne']
      have hlog2n : Real.log (n : ℝ) ≤ |Real.log (2 * 𝔏 ^ 2)| + Real.log (2 * (n : ℝ) * 𝔏 ^ 2) := by
        have hmul : Real.log (2 * (n : ℝ) * 𝔏 ^ 2) = Real.log (n : ℝ) + Real.log (2 * 𝔏 ^ 2) := by
          rw [show 2 * (n : ℝ) * 𝔏 ^ 2 = (n : ℝ) * (2 * 𝔏 ^ 2) by ring]
          exact Real.log_mul hn_pos.ne' (by positivity)
        linarith [neg_abs_le (Real.log (2 * 𝔏 ^ 2))]
      calc Real.log (n : ℝ) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)
          ≤ Real.log (n : ℝ) / (n : ℝ) + (4 / 𝔏) / (n : ℝ) := add_le_add hlogn_div h4Lε
        _ = (Real.log (n : ℝ) + 4 / 𝔏) / (n : ℝ) := by ring
        _ ≤ ((4 / 𝔏 + |Real.log (2 * 𝔏 ^ 2)|) + 1 * Real.log (2 * (n : ℝ) * 𝔏 ^ 2)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [hlog2n]) hn_pos.le
        _ ≤ (3 * Ln ^ 2) / (n : ℝ) := by gcongr
        _ = 3 * (Ln ^ 2 / (n : ℝ)) := by ring
    calc ((D + 1) * Ln ^ 2 + Real.log (4 * M * (n : ℝ) / δ)) / (2 * (n : ℝ) - 1) +
          4 * 𝔏 * (ε : ℝ)
        = ((D + 1) * Ln ^ 2) / (2 * (n : ℝ) - 1) +
            Real.log (4 * M / δ) / (2 * (n : ℝ) - 1) +
            (Real.log (n : ℝ) / (2 * (n : ℝ) - 1) + 4 * 𝔏 * (ε : ℝ)) := by
          rw [hlog_split]; ring
      _ ≤ (4 * ((D + 1) * Ln ^ 2 / (n : ℝ)) - 3 * (Ln ^ 2 / (n : ℝ))) +
            4 * (Real.log (7 * M / δ) / (n : ℝ)) + 3 * (Ln ^ 2 / (n : ℝ)) :=
          add_le_add (add_le_add hD_term hlogM_le) hrem_le
      _ = 4 * (((D + 1) * Ln ^ 2) / (n : ℝ) + Real.log (7 * M / δ) / (n : ℝ)) := by ring

/-- Concrete non-vacuity witness for `prob_supTrajAbsGenError_le_of_dimH`: on `d = 1`, `U = Unit`,
`Z = Bool` with symmetric Bernoulli measure `μ`, compact unit interval
`K₀ ⊆ EuclideanSpace ℝ (Fin 1)` satisfying `dimH K₀ = 1` and `upperBoxDim K₀ = 1`, and
`1`-Lipschitz `[0, 1]`-valued loss `ℓ`, all hypotheses of `prob_supTrajAbsGenError_le_of_dimH`
hold jointly with `M = 1` and `𝔏 = 1`, yielding the asymptotic `dimH = 1` generalization tail
bound. -/
theorem exists_nontrivial_hausdorffSGD_witness :
    ∃ (P_U : Measure Unit) (μ : Measure Bool)
      (ℓ : Bool → EuclideanSpace ℝ (Fin 1) → ℝ)
      (W_set : Unit → (k : ℕ) → (Fin k → Bool) → Set (EuclideanSpace ℝ (Fin 1)))
      (K : Unit → (ℕ → Bool) → Set (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P_U ∧ IsProbabilityMeasure μ ∧
      (∀ u ω, dimH (K u ω) = 1 ∧ Metric.upperBoxDim (K u ω) = 1) ∧
      (∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z w wh, |ℓ z w - ℓ z wh| ≤ 1 * dist w wh) ∧
      (∀ u : Unit, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
        (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) 1) ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
        (P_U.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) {p : Unit × (ℕ → Bool) |
          2 * Real.sqrt ((((dimH (K p.1 p.2)).toReal + 1) * Real.log (n : ℝ) ^ 2) / (n : ℝ) +
            Real.log (7 * 1 / δ) / (n : ℝ)) <
            supTrajAbsGenError μ ℓ (sgdPrefix n p.2) (W_set p.1 n (sgdPrefix n p.2))} ≤
          ENNReal.ofReal δ := by
  let P_U : Measure Unit := Measure.dirac ()
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hPU_prob : IsProbabilityMeasure P_U := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  let embed1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
  have hembed_iso : Isometry embed1 := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [EuclideanSpace.dist_eq]
    simp only [embed1, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change Real.sqrt (dist x y ^ 2) = dist x y
    exact Real.sqrt_sq (dist_nonneg : 0 ≤ dist x y)
  let K₀ : Set (EuclideanSpace ℝ (Fin 1)) := embed1 '' Set.Icc (0 : ℝ) 1
  have hK₀_dimH : dimH K₀ = 1 := by
    rw [hembed_iso.dimH_image]
    have hint : (interior (Set.Icc (0 : ℝ) 1)).Nonempty :=
      ⟨1 / 2, by rw [interior_Icc]; norm_num⟩
    have hdim := Real.dimH_of_nonempty_interior hint
    simpa [Module.finrank_self] using hdim
  have hK₀_box : Metric.upperBoxDim K₀ = 1 := by
    have hbi := (hembed_iso.biLipschitzOnWith (s := Set.Icc (0 : ℝ) 1)).upperBoxDim_image
    simpa [K₀] using hbi.trans Metric.upperBoxDim_Icc_zero_one
  let clamp01 : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_mem : ∀ x, clamp01 x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_le : ∀ x y, clamp01 x - clamp01 y ≤ |x - y| := by
    intro x y
    have hmin : min 1 x ≤ clamp01 y + |x - y| := by
      rcases min_choice 1 y with h | h
      · calc min 1 x ≤ 1 := min_le_left _ _
          _ = min 1 y := h.symm
          _ ≤ clamp01 y := le_max_right _ _
          _ ≤ clamp01 y + |x - y| := le_add_of_nonneg_right (abs_nonneg _)
      · calc min 1 x ≤ x := min_le_right _ _
          _ ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
          _ = min 1 y + |x - y| := by rw [h]
          _ ≤ clamp01 y + |x - y| := add_le_add (le_max_right _ _) le_rfl
    have hmax : clamp01 x ≤ clamp01 y + |x - y| :=
      max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) hmin
    linarith
  have hclamp_lip : ∀ x y, |clamp01 x - clamp01 y| ≤ |x - y| := fun x y ↦
    abs_le.mpr ⟨by linarith [hclamp_le y x, abs_sub_comm x y], hclamp_le x y⟩
  let ℓ : Bool → EuclideanSpace ℝ (Fin 1) → ℝ := fun b w ↦
    if b then clamp01 (w 0) else 1 - clamp01 (w 0)
  have hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1 := by
    intro z w
    rcases z with _ | _
    · have hc := hclamp_mem (w 0)
      simp only [ℓ, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · simpa [ℓ] using hclamp_mem (w 0)
  have hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 1 * dist w wh := by
    intro z w wh
    have hcoord : |w 0 - wh 0| ≤ dist w wh := by
      have h1 := PiLp.norm_apply_le (w - wh) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1
    have hcl := (hclamp_lip (w 0) (wh 0)).trans hcoord
    rcases z with _ | _
    · simp only [ℓ, Bool.false_eq_true, ↓reduceIte]
      have hsub : (1 - clamp01 (w 0)) - (1 - clamp01 (wh 0)) =
          -(clamp01 (w 0) - clamp01 (wh 0)) := by ring
      rw [hsub, abs_neg]
      linarith
    · simpa [ℓ] using hcl
  have hℓ_meas : Measurable (Function.uncurry ℓ) := by
    have hcoord_c : Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hclamp_c : Continuous fun w : EuclideanSpace ℝ (Fin 1) ↦ clamp01 (w 0) :=
      continuous_const.max (continuous_const.min hcoord_c)
    have hb : ∀ b : Bool, Measurable fun w : EuclideanSpace ℝ (Fin 1) ↦ ℓ b w := by
      rintro (_ | _)
      · exact (continuous_const.sub hclamp_c).measurable
      · exact hclamp_c.measurable
    intro S hS
    have heq : Function.uncurry ℓ ⁻¹' S = ⋃ b : Bool, {b} ×ˢ ((fun w ↦ ℓ b w) ⁻¹' S) := by
      ext ⟨b, w⟩
      simp [Function.uncurry_apply_pair]
    rw [heq]
    exact MeasurableSet.iUnion fun b ↦ (measurableSet_singleton b).prod (hb b hS)
  let W_set : Unit → (k : ℕ) → (Fin k → Bool) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ _ _ ↦ K₀
  let K : Unit → (ℕ → Bool) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ K₀
  have hCoup : ∀ u : Unit, HasSGDMCoupling (Measure.infinitePi fun _ : ℕ ↦ μ)
      (sgdEmpRiskSigma ℓ) (sgdGridSigma (fun k s ↦ W_set u k s)) 1 := by
    intro u
    rw [hasSGDMCoupling_iff]
    refine ⟨le_rfl, fun A B _ hB ↦ ?_⟩
    rw [sgdGridSigma_def] at hB
    have hB_triv : B = ∅ ∨ B = Set.univ := by
      refine MeasurableSpace.generateFrom_induction _
        (fun S _ ↦ S = ∅ ∨ S = Set.univ) ?_ (Or.inl rfl) ?_ ?_ B hB
      · rintro _ ⟨n, _, r, _, j, rfl⟩ _
        by_cases hmem : j ∈ sgdGridIndices 1 (r : ℝ) K₀
        · right; ext ω; simp [W_set, hmem]
        · left; ext ω; simp [W_set, hmem]
      · intro t _ ih
        rcases ih with rfl | rfl <;> simp
      · intro f _ ih
        by_cases h : ∃ i, f i = Set.univ
        · obtain ⟨i, hi⟩ := h
          right; exact Set.eq_univ_of_univ_subset (hi ▸ Set.subset_iUnion f i)
        · left; ext ω; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          intro i
          rcases ih i with h0 | hu
          · simp [h0]
          · exact absurd hu (not_exists.mp h i)
    rcases hB_triv with rfl | rfl
    · simp
    · simp
  refine ⟨P_U, μ, ℓ, W_set, K, hPU_prob, hμ_prob,
    fun _ _ ↦ ⟨hK₀_dimH, hK₀_box⟩, hℓ01, hLip, hCoup, ?_⟩
  intro δ hδ
  have hsup_meas : ∀ k : ℕ, 1 ≤ k → Measurable fun p : Unit × (ℕ → Bool) ↦
      supTrajAbsGenError μ ℓ (sgdPrefix k p.2) (W_set p.1 k (sgdPrefix k p.2)) := fun k _ ↦
    ((Measurable.of_discrete (f := fun s : Fin k → Bool ↦ supTrajAbsGenError μ ℓ s K₀)).comp
      (measurable_sgdPrefix k)).comp measurable_snd
  have hgrid_meas : ∀ (k : ℕ), 1 ≤ k → ∀ (r : ℚ), 0 < r → ∀ (j : Fin 1 → ℤ),
      MeasurableSet {p : Unit × (ℕ → Bool) |
        j ∈ sgdGridIndices 1 (r : ℝ) (W_set p.1 k (sgdPrefix k p.2))} := by
    intro k _ r _ j
    by_cases hmem : j ∈ sgdGridIndices 1 (r : ℝ) K₀
    · simp only [W_set, hmem, Set.ofPred_true, MeasurableSet.univ]
    · simp only [W_set, hmem, Set.ofPred_false, MeasurableSet.empty]
  have hres := prob_supTrajAbsGenError_le_of_dimH (hd := le_rfl) P_U μ hℓ_meas hℓ01
    (by norm_num : (0 : ℝ) < 1) hLip W_set hsup_meas hgrid_meas (M := 1) le_rfl hCoup K
    (fun _ _ _ _ ↦ le_rfl) (measurable_const (a := dimH K₀))
    (ae_of_all _ fun _ ↦
      ⟨hK₀_dimH.trans hK₀_box.symm, by rw [hK₀_box]; exact ENNReal.one_lt_top⟩)
    hδ
  simpa [mul_one, one_pow] using hres

end HausdorffDimensionBound

end Papers.arxiv_2303_05369
