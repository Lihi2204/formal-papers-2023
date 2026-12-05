module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Estimators
public import Papers.arxiv_2311_15128.HolderMISE

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Minimax Product-KDE MISE Rates and Optimal Window-Scaling Exponents

Minimax mean-integrated squared error (MISE) convergence rate $O(w^{-2\gamma / (2\gamma + d)})$
for multivariate product kernel density estimators at the optimal bandwidth
$h_i(w) = w^{-1 / (2\gamma + d)}$, univariate and rectangular-kernel specializations, an explicit
bridge to `IsLOODensityEstimator` and `mise` (`productKDE_isLOODensityEstimator`,
`mise_productKDE_eq`, `exists_rectKernel_looEstimator_mise_bound`), and the induced optimal
window-scaling exponent $\kappa^* = (2\gamma + d) / (4\gamma + d)$ and delay rate
$\rho^* = 2\gamma / (4\gamma + d)$.

## Main declarations

- `Papers.arxiv_2311_15128.exists_productKDEMISE_le_rpow`,
  `Papers.arxiv_2311_15128.sSup_productKDEMISE_le_rpow`,
  `Papers.arxiv_2311_15128.exists_productKDEMISE_le_rpow_dim_one`,
  `Papers.arxiv_2311_15128.exists_productKDEMISE_rectKernel_le_rpow`.
- `Papers.arxiv_2311_15128.productKDE_isLOODensityEstimator`,
  `Papers.arxiv_2311_15128.mise_productKDE_eq`,
  `Papers.arxiv_2311_15128.exists_rectKernel_looEstimator_mise_bound`.
- `Papers.arxiv_2311_15128.kdeWindowRate`,
  `Papers.arxiv_2311_15128.isGreatest_kdeWindowRate_Ioo`,
  `Papers.arxiv_2311_15128.kdeWindowRate_eq_optimal_iff`.

## Source correspondence

From `main.tex`:

- Example II.1 (`\label{ex:kde_order1}`, lines 264–285):
  `exists_productKDEMISE_le_rpow`, `sSup_productKDEMISE_le_rpow`,
  `exists_productKDEMISE_le_rpow_dim_one`, `productKDE_isLOODensityEstimator`,
  `mise_productKDE_eq`, `exists_rectKernel_looEstimator_mise_bound`.
- Example IV.1 (`\label{opt:rate_wla}`, lines 861–869): `kdeWindowRate`,
  `isGreatest_kdeWindowRate_Ioo`, `kdeWindowRate_eq_optimal_iff`.

## Formalization Notes

See `ProductKernel.lean` and `README.md#formalization-notes` for why Example II.1 /
Example IV.1 cannot satisfy a uniform lower support bound `\eqref{eq:compact_support}` on
continuous Lebesgue densities (`not_exists_continuous_probDensity_bounded_below_on_support`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2311_15128

/-! ### Multivariate product-KDE minimax MISE rate $O(w^{-2\gamma / (2\gamma + d)})$ -/

/-- **Multivariate product-KDE minimax MISE rate**: for $d \ge 1$, $\gamma > 0$, $L > 0$,
and compactly supported order-$\lfloor\gamma\rfloor$ kernel $K \in L^2(\mathbb{R})$, setting
$h_i(w) = w^{-1 / (2\gamma + d)}$ yields $C > 0$ independent of $w$ and $p$ such that
$\mathrm{MISE}(p, \widehat{p}_w) \le C\,w^{-2\gamma / (2\gamma + d)}$ for all $w \ge 1$ and
$p \in \mathrm{IsCompactHolderDensity}\,\gamma\,L\,R$. -/
theorem exists_productKDEMISE_le_rpow {d : ℕ} (hd : 1 ≤ d) {γ L R R_K : ℝ} (hγ : 0 < γ)
    (hL : 0 < L) (hRK : 0 < R_K) {K : ℝ → ℝ} (hK : IsOrderKernel K ⌊γ⌋₊)
    (hK2 : MemLp K 2 volume) (hK_supp : Function.support K ⊆ Set.Icc (-R_K) R_K) :
    ∃ C > 0, ∀ w : ℕ, 1 ≤ w → ∀ p : EuclideanSpace ℝ (Fin d) → ℝ,
      IsCompactHolderDensity γ L R p →
        productKDEMISE K (fun _ ↦ (w : ℝ) ^ (-(1 / (2 * γ + (d : ℝ))))) w p ≤
          C * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + Real.sqrt d * R_K)
  let B₀ : ℝ := L * (Real.sqrt d * R_K) ^ γ * (∫ t, |K t|) ^ d
  let C : ℝ := volume.real S * B₀ ^ 2 + (∫ u, K u ^ 2) ^ d + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ volume.real S * B₀ ^ 2 := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h2 : 0 ≤ (∫ u, K u ^ 2) ^ d := pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) d
    linarith
  refine ⟨C, hC_pos, fun w hw p hp ↦ ?_⟩
  let h₀ : ℝ := (w : ℝ) ^ (-(1 / (2 * γ + (d : ℝ))))
  have hw_one : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hw_pos : 0 < (w : ℝ) := lt_of_lt_of_le zero_lt_one hw_one
  have hden_pos : 0 < 2 * γ + (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hh₀_le_one : h₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw_one
    (neg_nonpos.mpr (div_nonneg zero_le_one hden_pos.le))
  have hbound : productKDEMISE K (fun _ ↦ h₀) w p ≤
      volume.real S * B₀ ^ 2 * h₀ ^ (2 * γ) + (∫ u, K u ^ 2) ^ d / ((w : ℝ) * h₀ ^ d) :=
    productKDEMISE_le_add_of_isotropic hγ hL hRK hK hK2 hK_supp hw
      (Real.rpow_pos_of_pos hw_pos _) hh₀_le_one hp
  have hterm1 : h₀ ^ (2 * γ) = (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
    rw [← Real.rpow_mul hw_pos.le]; congr 1; ring
  have hterm2 : (∫ u, K u ^ 2) ^ d / ((w : ℝ) * h₀ ^ d) =
      (∫ u, K u ^ 2) ^ d * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
    rw [div_eq_mul_inv]
    congr 1
    have hexp : -(1 + (-(1 / (2 * γ + (d : ℝ)))) * (d : ℝ)) =
        -(2 * γ / (2 * γ + (d : ℝ))) := by field_simp [hden_pos.ne']; ring
    calc ((w : ℝ) * h₀ ^ d)⁻¹
        = ((w : ℝ) ^ (1 : ℝ) * (w : ℝ) ^ ((-(1 / (2 * γ + (d : ℝ)))) * (d : ℝ)))⁻¹ := by
            rw [Real.rpow_one, ← Real.rpow_natCast h₀ d, ← Real.rpow_mul hw_pos.le]
      _ = (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
            rw [← Real.rpow_add hw_pos, ← Real.rpow_neg hw_pos.le, hexp]
  rw [hterm1, hterm2] at hbound
  refine hbound.trans ?_
  have hrp_nn : 0 ≤ (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := Real.rpow_nonneg hw_pos.le _
  have hcoef : volume.real S * B₀ ^ 2 + (∫ u, K u ^ 2) ^ d ≤ C := by simp [C]
  nlinarith

/-- **Uniform supremum MISE rate over `IsCompactHolderDensity`**: over any nonempty compactly
supported $\gamma$-Hölder density class, the supremum MISE at $h_i(w) = w^{-1 / (2\gamma + d)}$ is
bounded above and satisfies
$\sup_p \mathrm{MISE}(p, \widehat{p}_w) \le C\,w^{-2\gamma / (2\gamma + d)}$. -/
theorem sSup_productKDEMISE_le_rpow {d : ℕ} (hd : 1 ≤ d) {γ L R R_K : ℝ} (hγ : 0 < γ)
    (hL : 0 < L) (hRK : 0 < R_K) {K : ℝ → ℝ} (hK : IsOrderKernel K ⌊γ⌋₊)
    (hK2 : MemLp K 2 volume) (hK_supp : Function.support K ⊆ Set.Icc (-R_K) R_K)
    (hnonempty : {p : EuclideanSpace ℝ (Fin d) → ℝ | IsCompactHolderDensity γ L R p}.Nonempty) :
    ∃ C > 0, ∀ w : ℕ, 1 ≤ w →
      let bw : Fin d → ℝ := fun _ ↦ (w : ℝ) ^ (-(1 / (2 * γ + (d : ℝ))))
      BddAbove ((fun p ↦ productKDEMISE K bw w p) '' {p | IsCompactHolderDensity γ L R p}) ∧
        sSup ((fun p ↦ productKDEMISE K bw w p) '' {p | IsCompactHolderDensity γ L R p}) ≤
          C * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_productKDEMISE_le_rpow hd hγ hL hRK hK hK2 hK_supp
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩
  intro bw
  have hub : ∀ y ∈ (fun p ↦ productKDEMISE K bw w p) '' {p | IsCompactHolderDensity γ L R p},
      y ≤ C * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) := by
    rintro _ ⟨p, hp, rfl⟩; exact hC w hw p hp
  exact ⟨⟨_, hub⟩, csSup_le (hnonempty.image _) hub⟩

/-- **Univariate ($d = 1$) $\gamma$-Hölder MISE rate $O(w^{-2\gamma / (2\gamma + 1)})$**. -/
theorem exists_productKDEMISE_le_rpow_dim_one {γ L R R_K : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hRK : 0 < R_K) {K : ℝ → ℝ} (hK : IsOrderKernel K ⌊γ⌋₊)
    (hK2 : MemLp K 2 volume) (hK_supp : Function.support K ⊆ Set.Icc (-R_K) R_K) :
    ∃ C > 0, ∀ w : ℕ, 1 ≤ w → ∀ p : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsCompactHolderDensity γ L R p →
        productKDEMISE K (fun _ ↦ (w : ℝ) ^ (-(1 / (2 * γ + 1)))) w p ≤
          C * (w : ℝ) ^ (-(2 * γ / (2 * γ + 1))) := by
  simpa using exists_productKDEMISE_le_rpow (d := 1) le_rfl hγ hL hRK hK hK2 hK_supp

/-- **Concrete nonnegative-kernel MISE rate for $0 < \gamma < 2$**: `rectKernel` satisfies
`IsDensityKernel rectKernel` and achieves the minimax MISE rate
$O(w^{-2\gamma / (2\gamma + d)})$. -/
theorem exists_productKDEMISE_rectKernel_le_rpow {d : ℕ} (hd : 1 ≤ d) {γ L R : ℝ}
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hL : 0 < L) :
    IsDensityKernel rectKernel ∧
      ∃ C > 0, ∀ w : ℕ, 1 ≤ w → ∀ p : EuclideanSpace ℝ (Fin d) → ℝ,
        IsCompactHolderDensity γ L R p →
          productKDEMISE rectKernel (fun _ ↦ (w : ℝ) ^ (-(1 / (2 * γ + (d : ℝ))))) w p ≤
            C * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ)))) :=
  ⟨isDensityKernel_rectKernel,
    exists_productKDEMISE_le_rpow hd hγ₀ hL zero_lt_one
      (isOrderKernel_rectKernel_of_lt_two hγ₀.le hγ₂) memLp_rectKernel_two
      support_rectKernel_subset⟩

/-! ### Bridge to `IsLOODensityEstimator` and `Estimators.mise` -/

/-- Any measurable probability density kernel `K` with positive bandwidth schedule `bw` produces a
genuine leave-one-out / sliding-window density estimator with respect to `volume`. -/
theorem productKDE_isLOODensityEstimator {d : ℕ} {K : ℝ → ℝ} (hK : IsDensityKernel K)
    (hK_meas : Measurable K) {bw : ℕ → Fin d → ℝ} (hbw : ∀ w, 1 ≤ w → ∀ i, 0 < bw w i) :
    IsLOODensityEstimator (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun w X x ↦ productKDE K (bw w) X x) := by
  intro w hw
  have hbw_w := hbw w hw
  have huncurry : Measurable (Function.uncurry fun X : Fin w → EuclideanSpace ℝ (Fin d) ↦
      fun x ↦ productKDE K (bw w) X x) := by
    simp_rw [Function.uncurry_def, productKDE_apply]
    exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_productScaledKernel hK_meas (bw w)).comp
        (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst))
  refine ⟨huncurry, fun s ↦ ⟨?_, productKDE_nonneg hK hbw_w s,
    integrable_productKDE hK.integrable hbw_w s, integral_productKDE_eq_one hK hw hbw_w s⟩⟩
  simp_rw [productKDE_apply]
  exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_productScaledKernel hK_meas (bw w)).comp (measurable_id.sub measurable_const)

private lemma integrable_productScaledKernel_sq {d : ℕ} {K : ℝ → ℝ} (hK2 : MemLp K 2 volume)
    {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ productScaledKernel K h u ^ 2) volume := by
  have h1 : ∀ i : Fin d, Integrable (fun t : ℝ ↦ scaledKernel K (h i) t ^ 2) volume := fun i ↦ by
    have hs : (fun t : ℝ ↦ scaledKernel K (h i) t ^ 2) =
        fun t ↦ (h i)⁻¹ ^ 2 * K (t / h i) ^ 2 :=
      funext fun t ↦ by simp [scaledKernel_apply, mul_pow]
    exact hs ▸ (hK2.integrable_sq.comp_div (hh i).ne').const_mul _
  have heq : (fun v : Fin d → ℝ ↦ productScaledKernel K h (WithLp.toLp 2 v) ^ 2) =
      fun v ↦ ∏ i : Fin d, scaledKernel K (h i) (v i) ^ 2 :=
    funext fun v ↦ by rw [productScaledKernel_eq_prod_scaledKernel, ← Finset.prod_pow]
  have hinter : Integrable (fun v : Fin d → ℝ ↦
      productScaledKernel K h (WithLp.toLp 2 v) ^ 2) volume :=
    heq ▸ Integrable.fintype_prod (ι := Fin d) (μ := fun _ ↦ volume) h1
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).symm.mpr hinter

/-- Exact identity between `Estimators.mise` under `volume` and `HolderMISE.productKDEMISE` for
any density kernel `K ∈ L^2` and density `p ∈ L^2`. -/
theorem mise_productKDE_eq {d : ℕ} {K : ℝ → ℝ} (hK : IsDensityKernel K) (hK_meas : Measurable K)
    (hK2 : MemLp K 2 volume) {bw : ℕ → Fin d → ℝ} (hbw : ∀ w, 1 ≤ w → ∀ i, 0 < bw w i)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity volume p) (hp2 : MemLp p 2 volume)
    {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    mise (volume : Measure (EuclideanSpace ℝ (Fin d))) p
      (fun m X x ↦ productKDE K (bw m) X x) w n =
      ENNReal.ofReal (productKDEMISE K (bw w) w p) := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let T : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun m X x ↦ productKDE K (bw m) X x
  have hT := productKDE_isLOODensityEstimator hK hK_meas hbw
  let wt : (ℕ → EuclideanSpace ℝ (Fin d)) → Fin w → EuclideanSpace ℝ (Fin d) :=
    fun ω j ↦ seqObs d (n - w + j.1) ω
  have hwt_meas : Measurable wt :=
    Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)
  have hmap_wt : (iidSeqMeasure volume p).map wt = iidSampleMeasure p w := by
    have hprod := congrArg (Measure.map Prod.fst)
      (map_windowTuple_prod_seqObs_iidSeqMeasure hp hwn)
    rw [Measure.map_map measurable_fst (hwt_meas.prodMk (measurable_seqObs d n)),
      Measure.map_fst_prod, measure_univ, one_smul] at hprod
    exact hprod
  have hT_uncurry : Measurable (fun q : (Fin w → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ T w q.1 q.2) := by
    change Measurable (Function.uncurry (T w))
    exact hT.measurable_uncurry hw
  have huncurry_F : Measurable (fun q : (Fin w → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ (T w q.1 q.2 - p q.2) ^ 2) :=
    (hT_uncurry.sub (hp.measurable.comp measurable_snd)).pow_const 2
  have hK_sq := integrable_productScaledKernel_sq hK2 (hbw w hw)
  let C_K : ℝ := ∫ u, productScaledKernel K (bw w) u ^ 2 ∂volume
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hX_sq : ∀ X : Fin w → EuclideanSpace ℝ (Fin d),
      Integrable (fun x ↦ (T w X x - p x) ^ 2) volume ∧
      ∫ x, (T w X x - p x) ^ 2 ∂volume ≤ 2 * C_K + 2 * ∫ x, p x ^ 2 ∂volume := fun X ↦ by
    have hm_x : Measurable (fun x ↦ (T w X x - p x) ^ 2) :=
      ((hT.isProbDensity hw X).measurable.sub hp.measurable).pow_const 2
    have hterm_sq : ∀ j : Fin w,
        Integrable (fun x ↦ productScaledKernel K (bw w) (x - X j) ^ 2) volume ∧
        ∫ x, productScaledKernel K (bw w) (x - X j) ^ 2 ∂volume = C_K := fun j ↦
      ⟨hK_sq.comp_sub_right (X j),
        integral_sub_right_eq_self (fun u ↦ productScaledKernel K (bw w) u ^ 2) (X j)⟩
    have hdom_int : Integrable (fun x ↦ 2 * ((w : ℝ)⁻¹ *
        ∑ j : Fin w, productScaledKernel K (bw w) (x - X j) ^ 2) + 2 * p x ^ 2) volume :=
      (((integrable_finsetSum Finset.univ fun j _ ↦
        (hterm_sq j).1).const_mul _).const_mul 2).add (hp2.integrable_sq.const_mul 2)
    have hpt_le : ∀ x, (T w X x - p x) ^ 2 ≤
        2 * ((w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K (bw w) (x - X j) ^ 2) +
        2 * p x ^ 2 := fun x ↦ by
      have hsq_sub : (T w X x - p x) ^ 2 ≤ 2 * T w X x ^ 2 + 2 * p x ^ 2 := by
        nlinarith [sq_nonneg (T w X x + p x)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin w ↦ (1 : ℝ))
        (fun j ↦ productScaledKernel K (bw w) (x - X j))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hT_sq : T w X x ^ 2 ≤
          (w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K (bw w) (x - X j) ^ 2 := by
        change ((w : ℝ)⁻¹ * ∑ j : Fin w, productScaledKernel K (bw w) (x - X j)) ^ 2 ≤ _
        rw [mul_pow]
        refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq ?_
        rw [sq, ← mul_assoc, show (w : ℝ)⁻¹ * (w : ℝ)⁻¹ * (w : ℝ) = (w : ℝ)⁻¹ by
          field_simp [hw_pos.ne']]
      linarith
    have hint : Integrable (fun x ↦ (T w X x - p x) ^ 2) volume :=
      hdom_int.mono' hm_x.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le x)
    refine ⟨hint, (integral_mono hint hdom_int hpt_le).trans_eq ?_⟩
    rw [integral_add (((integrable_finsetSum Finset.univ fun j _ ↦
        (hterm_sq j).1).const_mul _).const_mul 2) (hp2.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hterm_sq j).1,
      Finset.sum_congr rfl fun j _ ↦ (hterm_sq j).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hw_pos.ne', integral_const_mul]
  let G : (Fin w → EuclideanSpace ℝ (Fin d)) → ℝ := fun X ↦ ∫ x, (T w X x - p x) ^ 2 ∂volume
  have hF_swap : StronglyMeasurable (Function.uncurry fun x (X : Fin w → EuclideanSpace ℝ (Fin d)) ↦
      (T w X x - p x) ^ 2) := (huncurry_F.comp measurable_swap).stronglyMeasurable
  have hG_sm : StronglyMeasurable G := hF_swap.integral_prod_left
  have _ : IsProbabilityMeasure (iidSampleMeasure p w) := by
    rw [iidSampleMeasure_def]
    change IsProbabilityMeasure (Measure.pi fun _ : Fin w ↦ densityMeasure volume p)
    infer_instance
  have hG_int : Integrable G (iidSampleMeasure p w) := by
    refine (integrable_const (2 * C_K + 2 * ∫ x, p x ^ 2 ∂volume)).mono'
      hG_sm.aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hX_sq X).2
  have hinner : ∀ X : Fin w → EuclideanSpace ℝ (Fin d),
      ∫⁻ x, ENNReal.ofReal ((T w X x - p x) ^ 2) ∂volume = ENNReal.ofReal (G X) := fun X ↦
    (ofReal_integral_eq_lintegral_ofReal (hX_sq X).1 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hlint_meas : Measurable (fun X : Fin w → EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ x, ENNReal.ofReal ((T w X x - p x) ^ 2) ∂volume) :=
    huncurry_F.ennreal_ofReal.lintegral_prod_right'
  have heq_win :
      (fun ω ↦ ∫⁻ x, ENNReal.ofReal ((windowEstimate (fun m X x ↦ productKDE K (bw m) X x)
        w n ω x - p x) ^ 2) ∂volume) =
      fun ω ↦ ∫⁻ x, ENNReal.ofReal ((T w (wt ω) x - p x) ^ 2) ∂volume := rfl
  rw [mise_def, heq_win, ← lintegral_map hlint_meas hwt_meas, hmap_wt, lintegral_congr hinner]
  exact (ofReal_integral_eq_lintegral_ofReal hG_int
    (ae_of_all _ fun X ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm

/-- **Genuine `IsLOODensityEstimator` MISE rate theorem**: for $d \ge 1$, $0 < \gamma < 2$,
$L > 0$, $R > 0$, the rectangular product KDE at $h_i(w) = w^{-1/(2\gamma + d)}$ is an
`IsLOODensityEstimator volume` achieving `Estimators.mise ≤ ENNReal.ofReal (C * w^{-2γ/(2γ+d)})`
uniformly over `IsCompactHolderDensity γ L R`. -/
theorem exists_rectKernel_looEstimator_mise_bound {d : ℕ} (hd : 1 ≤ d) {γ L R : ℝ}
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hL : 0 < L) :
    let bw : ℕ → Fin d → ℝ := fun w _ ↦ (w : ℝ) ^ (-(1 / (2 * γ + (d : ℝ))))
    let T : (w : ℕ) → (Fin w → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun w X x ↦ productKDE rectKernel (bw w) X x
    IsLOODensityEstimator (volume : Measure (EuclideanSpace ℝ (Fin d))) T ∧
      ∃ C > 0, ∀ w : ℕ, 1 ≤ w → ∀ n, w < n → ∀ p : EuclideanSpace ℝ (Fin d) → ℝ,
        IsCompactHolderDensity γ L R p →
          IsProbDensity volume p ∧
          mise (volume : Measure (EuclideanSpace ℝ (Fin d))) p T w n ≤
            ENNReal.ofReal (C * (w : ℝ) ^ (-(2 * γ / (2 * γ + (d : ℝ))))) := by
  intro bw T
  have hbw : ∀ w, 1 ≤ w → ∀ i : Fin d, 0 < bw w i := fun w hw _ ↦
    Real.rpow_pos_of_pos (by exact_mod_cast hw) _
  obtain ⟨_, C, hC_pos, hC⟩ := exists_productKDEMISE_rectKernel_le_rpow hd hγ₀ hγ₂ hL
  refine ⟨productKDE_isLOODensityEstimator isDensityKernel_rectKernel measurable_rectKernel hbw,
    C, hC_pos, fun w hw n hwn p hp ↦ ?_⟩
  have hp_prob : IsProbDensity volume p := ⟨hp.1, hp.2.1, hp.integrable, hp.2.2.1⟩
  obtain ⟨M, hM⟩ := hp.2.2.2.2.1.continuous.bddAbove_range_of_hasCompactSupport hp.hasCompactSupport
  have hp2 : MemLp p 2 volume := by
    refine (memLp_two_iff_integrable_sq hp.1.aestronglyMeasurable).mpr ?_
    exact (hp.integrable.const_mul M).mono' (hp.1.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hM (mem_range_self x)) (hp.2.1 x))
  refine ⟨hp_prob, (mise_productKDE_eq isDensityKernel_rectKernel measurable_rectKernel
    memLp_rectKernel_two hbw hp_prob hp2 hw hwn).symm ▸ ENNReal.ofReal_le_ofReal (hC w hw p hp)⟩

/-! ### Optimal window-scaling exponent $\kappa^*$ and quickest-detection delay rate $\rho^*$ -/

/-- Window-limited quickest-detection rate function
$\rho_\kappa = \min\bigl\{\frac{2\gamma}{2\gamma + d}\,\kappa,\; 1 - \kappa\bigr\}$. -/
def kdeWindowRate (γ : ℝ) (d : ℕ) (κ : ℝ) : ℝ :=
  min (2 * γ / (2 * γ + (d : ℝ)) * κ) (1 - κ)

/-- Unfolding lemma for `kdeWindowRate`. -/
lemma kdeWindowRate_def (γ : ℝ) (d : ℕ) (κ : ℝ) :
    kdeWindowRate γ d κ = min (2 * γ / (2 * γ + (d : ℝ)) * κ) (1 - κ) := rfl

@[simp, grind =]
lemma kdeWindowRate_apply (γ : ℝ) (d : ℕ) (κ : ℝ) :
    kdeWindowRate γ d κ = min (2 * γ / (2 * γ + (d : ℝ)) * κ) (1 - κ) := rfl

/-- Uniqueness of the optimal window exponent: for $\gamma > 0$ and $d \ge 1$,
`kdeWindowRate γ d κ = 2 * γ / (4 * γ + d)` iff $\kappa = (2\gamma + d) / (4\gamma + d)$. -/
theorem kdeWindowRate_eq_optimal_iff {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) (κ : ℝ) :
    kdeWindowRate γ d κ = 2 * γ / (4 * γ + (d : ℝ)) ↔
      κ = (2 * γ + (d : ℝ)) / (4 * γ + (d : ℝ)) := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden2 : 0 < 2 * γ + (d : ℝ) := by linarith
  have hden4 : 0 < 4 * γ + (d : ℝ) := by linarith
  set κ_opt : ℝ := (2 * γ + (d : ℝ)) / (4 * γ + (d : ℝ))
  have h1 : 2 * γ / (2 * γ + (d : ℝ)) * κ_opt = 2 * γ / (4 * γ + (d : ℝ)) := by
    simp only [κ_opt]; field_simp [hden2.ne', hden4.ne']
  have h2 : 1 - κ_opt = 2 * γ / (4 * γ + (d : ℝ)) := by
    simp only [κ_opt]; field_simp [hden4.ne']; ring
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, kdeWindowRate_apply, h1, h2, min_self]⟩
  rw [kdeWindowRate_apply] at heq
  have hleft : 2 * γ / (2 * γ + (d : ℝ)) * κ_opt ≤ 2 * γ / (2 * γ + (d : ℝ)) * κ := by
    rw [h1]; exact heq ▸ min_le_left _ _
  have hright : 1 - κ_opt ≤ 1 - κ := by rw [h2]; exact heq ▸ min_le_right _ _
  exact le_antisymm (by linarith) (le_of_mul_le_mul_left hleft (div_pos (by linarith) hden2))

/-- For $\gamma > 0$ and $d \ge 1$, $\kappa^* = (2\gamma + d) / (4\gamma + d) \in (0, 1)$ achieves
the maximum delay convergence rate $\rho^* = 2\gamma / (4\gamma + d)$ over $\kappa \in (0, 1)$. -/
theorem isGreatest_kdeWindowRate_Ioo {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    (2 * γ + (d : ℝ)) / (4 * γ + (d : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsGreatest (kdeWindowRate γ d '' Set.Ioo (0 : ℝ) 1) (2 * γ / (4 * γ + (d : ℝ))) := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden2 : 0 < 2 * γ + (d : ℝ) := by linarith
  have hden4 : 0 < 4 * γ + (d : ℝ) := by linarith
  set κ_opt : ℝ := (2 * γ + (d : ℝ)) / (4 * γ + (d : ℝ))
  have hκ_mem : κ_opt ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hden2 hden4, (div_lt_one hden4).mpr (by linarith)⟩
  have hval := (kdeWindowRate_eq_optimal_iff hd hγ κ_opt).mpr rfl
  refine ⟨hκ_mem, ⟨⟨κ_opt, hκ_mem, hval⟩, fun _ ⟨κ, _, h⟩ ↦ h ▸ ?_⟩⟩
  rcases le_total κ κ_opt with hle | hge
  · exact (min_le_left _ _).trans <| (mul_le_mul_of_nonneg_left hle
      (div_nonneg (by linarith) hden2.le)).trans_eq (by simp [κ_opt]; field_simp [hden2.ne'])
  · exact (min_le_right _ _).trans <| (sub_le_sub_left hge 1).trans_eq
      (by simp [κ_opt]; field_simp [hden4.ne']; ring)

end Papers.arxiv_2311_15128

end
