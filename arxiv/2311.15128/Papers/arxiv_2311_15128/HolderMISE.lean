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

public import Papers.arxiv_2311_15128.ProductKernel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Density

/-!
# Multivariate Product-KDE Bias–Variance Decomposition and Finite-Sample MISE Bounds

Product sample laws `iidSampleMeasure`, mean-integrated squared error `productKDEMISE`,
multivariate Taylor expansion and order-$\ell$ moment cancellation, and the explicit isotropic
finite-sample bias–variance bound `productKDEMISE_le_add_of_isotropic` for compactly supported
$\gamma$-Hölder probability densities.

## Main declarations

- `Papers.arxiv_2311_15128.iidSampleMeasure`, `Papers.arxiv_2311_15128.productKDEMISE`,
  `Papers.arxiv_2311_15128.productKDEMISE_nonneg`,
  `Papers.arxiv_2311_15128.productKDEMISE_le_add_of_isotropic`.

## Source correspondence

From `main.tex`:

- Example II.1 (`\label{ex:kde}`, lines
  264–285): `iidSampleMeasure`, `productKDEMISE`, `productKDEMISE_le_add_of_isotropic`.

## Formalization Notes

None (see `ProductKernel.lean` for the positivity and support lower-bound obstructions).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2311_15128

private lemma integrable_euclideanSpace_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable f volume ↔ Integrable (fun v : Fin d → ℝ ↦ f (WithLp.toLp 2 v)) volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).symm

private lemma integral_euclideanSpace_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u, f u ∂volume = ∫ v : Fin d → ℝ, f (WithLp.toLp 2 v) ∂volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp' f).symm

/-! ### Multivariate product-KDE bias–variance decomposition -/

/-- Product law on `Fin w → EuclideanSpace ℝ (Fin d)` of $w$ i.i.d. observations with
density $p$. -/
def iidSampleMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℕ) :
    Measure (Fin w → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin w ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)

/-- Unfolding lemma for `iidSampleMeasure`. -/
lemma iidSampleMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℕ) :
    iidSampleMeasure p w =
      Measure.pi fun _ : Fin w ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y) := rfl

/-- When $p$ satisfies `IsCompactHolderDensity γ L R p`, `iidSampleMeasure p w` is a Borel
probability measure. -/
theorem IsCompactHolderDensity.isProbabilityMeasure_iidSampleMeasure {d : ℕ} {γ L R : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) (w : ℕ) :
    IsProbabilityMeasure (iidSampleMeasure p w) := by
  have : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) :=
    hp.isProbabilityMeasure_withDensity
  rw [iidSampleMeasure_def]; infer_instance

/-- Mean-integrated squared error
$\mathrm{MISE}(p, \widehat{p}_w) = \mathbb{E}_p\bigl[\int_{\mathbb{R}^d}
(\widehat{p}_w(\omega; x) - p(x))^2\,\mathrm{d}x\bigr]$ of `productKDE` over $w$ i.i.d. samples. -/
def productKDEMISE {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (w : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ω, (∫ x, (productKDE K h ω x - p x) ^ 2 ∂volume) ∂iidSampleMeasure p w

/-- Unfolding lemma for `productKDEMISE`. -/
lemma productKDEMISE_def {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (w : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    productKDEMISE K h w p =
      ∫ ω, (∫ x, (productKDE K h ω x - p x) ^ 2 ∂volume) ∂iidSampleMeasure p w := rfl

/-- Nonnegativity of `productKDEMISE`. -/
theorem productKDEMISE_nonneg {d : ℕ} (K : ℝ → ℝ) (h : Fin d → ℝ) (w : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ productKDEMISE K h w p :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma productKDEMISE_congr_ae {d : ℕ} {K₁ K₂ : ℝ → ℝ} (hae : K₁ =ᵐ[volume] K₂)
    {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) (w : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    productKDEMISE K₁ h w p = productKDEMISE K₂ h w p := by
  rw [productKDEMISE_def, productKDEMISE_def]
  refine congrArg (integral (iidSampleMeasure p w)) (funext fun ω ↦ integral_congr_ae ?_)
  have hcoord : ∀ (j : Fin w) (i : Fin d), ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      K₁ ((x - ω j).ofLp i / h i) = K₂ ((x - ω j).ofLp i / h i) := fun j i ↦ by
    have hqmp := (((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (hh i).ne')).comp
      (quasiMeasurePreserving_add_right volume (-((ω j).ofLp i)))).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) i)).comp
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving
    exact (hqmp.ae_eq_comp hae).mono fun x hx ↦ by
      simpa [Function.comp_apply, sub_eq_add_neg, div_eq_inv_mul] using hx
  filter_upwards [eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦ hcoord j i] with x hx
  have hkde : productKDE K₁ h ω x = productKDE K₂ h ω x := by
    simp only [productKDE_apply, productScaledKernel_apply]
    exact congrArg ((w : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦
      congrArg ((∏ i : Fin d, (h i)⁻¹) * ·) (Finset.prod_congr rfl fun i _ ↦ hx j i))
  rw [hkde]

private lemma iteratedDeriv_line_sub {d ℓ m : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ ℓ p) (hm : m ≤ ℓ) (x z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ p (x - s • z)) t =
      iteratedFDeriv ℝ m p (x - t • z) (fun _ : Fin m ↦ -z) := by
  let Lz : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight (-z)
  have hfun : (fun s : ℝ ↦ p (x - s • z)) = (fun y ↦ p (x + y)) ∘ Lz := by
    ext s; simp [Lz, sub_eq_add_neg]
  have hsh : ContDiff ℝ ℓ (fun y ↦ p (x + y)) := hp.comp (contDiff_const.add contDiff_id)
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℝ),
    Lz.iteratedFDeriv_comp_right hsh t (mod_cast hm), iteratedFDeriv_comp_add_left]
  have hpt : x + Lz t = x - t • z := by simp [Lz, sub_eq_add_neg]
  rw [hpt]; simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, Lz]

private lemma abs_taylor_remainder_le_of_isCompactHolderDensity {d : ℕ} {γ L R : ℝ} (hγ : 0 < γ)
    (hL : 0 ≤ L) {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p)
    (x z : EuclideanSpace ℝ (Fin d)) :
    |p (x - z) - p x - ∑ m ∈ Finset.Icc 1 ⌊γ⌋₊,
        ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p x (fun _ : Fin m ↦ -z))| ≤
      L * ‖z‖ ^ γ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [sub_zero, neg_zero, sub_self, zero_sub, abs_neg, norm_zero, Real.zero_rpow hγ.ne',
      mul_zero]
    have hsum0 : (∑ m ∈ Finset.Icc 1 ⌊γ⌋₊,
        ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p x (fun _ : Fin m ↦ 0))) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [ContinuousMultilinearMap.map_coord_zero _ ⟨0, (Finset.mem_Icc.mp hm).1⟩ rfl, mul_zero]
    rw [hsum0, abs_zero]
  · rcases Nat.eq_zero_or_pos ⌊γ⌋₊ with hℓ0 | hℓ_pos
    · have hbd := hp.2.2.2.2.2 (x - z) x
      rw [hℓ0] at *
      have h0eq : ‖p (x - z) - p x‖ = ‖iteratedFDeriv ℝ 0 p (x - z) - iteratedFDeriv ℝ 0 p x‖ := by
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
          LinearIsometryEquiv.norm_map]
      simpa [sub_sub_cancel_left] using h0eq.trans_le hbd
    · set ℓ : ℕ := ⌊γ⌋₊
      set α : ℝ := γ - (ℓ : ℝ)
      set n : ℕ := ℓ - 1
      have hn1 : n + 1 = ℓ := Nat.sub_add_cancel hℓ_pos
      set g : ℝ → ℝ := fun t ↦ p (x - t • z)
      have hg_cd : ContDiff ℝ ℓ g :=
        hp.2.2.2.2.1.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
      obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one
        (hn1 ▸ hg_cd.contDiffOn : ContDiffOn ℝ (n + 1 : ℕ) g (uIcc 0 1))
      have htaylor : taylorWithinEval g n (uIcc 0 1) 0 1 =
          g 0 + ∑ m ∈ Finset.Icc 1 n, (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0 := by
        rw [taylor_within_apply]
        have hcongr : ∀ k ∈ Finset.range (n + 1),
            (((k.factorial : ℝ)⁻¹ * (1 - (0 : ℝ)) ^ k) • iteratedDerivWithin k g (uIcc 0 1) 0) =
              (k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0 := fun k hk ↦ by
          have hkℓ : k ≤ ℓ := by have := Finset.mem_range.mp hk; omega
          rw [sub_zero, one_pow, mul_one, smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv (𝕜 := ℝ),
            iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc zero_ne_one)
              (hg_cd.contDiffAt.of_le (mod_cast hkℓ)) left_mem_uIcc]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]; rfl
      have hrem_eq : g 1 - g 0 - ∑ m ∈ Finset.Icc 1 ℓ, (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0 =
          (iteratedDeriv ℓ g ξ - iteratedDeriv ℓ g 0) / (ℓ.factorial : ℝ) := by
        have hsp : (∑ m ∈ Finset.Icc 1 ℓ, (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0) =
            (∑ m ∈ Finset.Icc 1 n, (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0) +
              (ℓ.factorial : ℝ)⁻¹ * iteratedDeriv ℓ g 0 := by
          rw [← hn1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
        rw [hn1, sub_zero, one_pow, mul_one, htaylor, div_eq_inv_mul] at hlag
        rw [hsp, div_eq_inv_mul]; linarith
      have hsum_eq : (∑ m ∈ Finset.Icc 1 ℓ, (m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0) =
          ∑ m ∈ Finset.Icc 1 ℓ,
            ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p x (fun _ : Fin m ↦ -z)) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [iteratedDeriv_line_sub hp.2.2.2.2.1 (Finset.mem_Icc.mp hm).2 x z 0, zero_smul,
            sub_zero]
      have hg1 : g 1 = p (x - z) := by simp [g]
      have hg0 : g 0 = p x := by simp [g]
      have hfac_abs : |(ℓ.factorial : ℝ)| = (ℓ.factorial : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
      rw [← hg1, ← hg0, ← hsum_eq, hrem_eq, abs_div, hfac_abs]
      have hd_diff : |iteratedDeriv ℓ g ξ - iteratedDeriv ℓ g 0| ≤ L * ‖z‖ ^ γ := by
        rw [iteratedDeriv_line_sub hp.2.2.2.2.1 le_rfl x z ξ,
          iteratedDeriv_line_sub hp.2.2.2.2.1 le_rfl x z 0, zero_smul, sub_zero,
          ← sub_apply, ← Real.norm_eq_abs]
        have hop := (iteratedFDeriv ℝ ℓ p (x - ξ • z) - iteratedFDeriv ℝ ℓ p x).le_opNorm
          (fun _ : Fin ℓ ↦ -z)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg] at hop
        have hξ01 : ξ ∈ Set.Ioo (0 : ℝ) 1 := by simpa [uIoo_of_lt zero_lt_one] using hξ
        have hξ_norm : ‖x - ξ • z - x‖ ≤ ‖z‖ := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hξ01.1.le]
          exact mul_le_of_le_one_left (norm_nonneg z) hξ01.2.le
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        calc ‖(iteratedFDeriv ℝ ℓ p (x - ξ • z) - iteratedFDeriv ℝ ℓ p x) (fun _ ↦ -z)‖
            ≤ ‖iteratedFDeriv ℝ ℓ p (x - ξ • z) - iteratedFDeriv ℝ ℓ p x‖ * ‖z‖ ^ ℓ := hop
          _ ≤ (L * ‖x - ξ • z - x‖ ^ α) * ‖z‖ ^ ℓ :=
              mul_le_mul_of_nonneg_right (hp.2.2.2.2.2 _ _) (pow_nonneg hzn.le ℓ)
          _ ≤ (L * ‖z‖ ^ α) * ‖z‖ ^ ℓ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hξ_norm
                (sub_nonneg.mpr (Nat.floor_le hγ.le))) hL) (pow_nonneg hzn.le ℓ)
          _ = L * ‖z‖ ^ γ := by
              rw [mul_assoc, ← Real.rpow_natCast ‖z‖ ℓ, ← Real.rpow_add hzn,
                sub_add_cancel γ (ℓ : ℝ)]
      exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos ℓ)).trans hd_diff

private lemma multilinear_diag_integrable_and_integral_zero {d ℓ m : ℕ} {K : ℝ → ℝ}
    (hK : IsOrderKernel K ℓ) (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        M (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i)) volume ∧
      ∫ u : EuclideanSpace ℝ (Fin d),
        M (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i) ∂volume = 0 := by
  let cnt (r : Fin m → Fin d) (i : Fin d) : ℕ :=
    (Finset.univ.filter fun a : Fin m ↦ r a = i).card
  have hexpand : ∀ u : EuclideanSpace ℝ (Fin d),
      M (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i) =
        ∑ r : Fin m → Fin d, M (fun a ↦ EuclideanSpace.single (r a) 1) *
          ∏ i : Fin d, (u.ofLp i ^ cnt r i * K (u.ofLp i)) := fun u ↦ by
    have hu_sum : u = ∑ i : Fin d, u.ofLp i • EuclideanSpace.single i 1 := by
      ext j; simp [Pi.single_apply]
    have hMu : M (fun _ ↦ u) = M (fun _ ↦ ∑ i : Fin d, u.ofLp i • EuclideanSpace.single i 1) :=
      congrArg (fun v ↦ M (fun _ ↦ v)) hu_sum
    rw [hMu, M.map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hprod_eq : (∏ a : Fin m, u.ofLp (r a)) * (∏ i : Fin d, K (u.ofLp i)) =
        ∏ i : Fin d, (u.ofLp i ^ cnt r i * K (u.ofLp i)) := by
      rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin m)) r (fun i ↦ u.ofLp i),
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_const _, ← Finset.prod_mul_distrib]
    rw [M.map_smul_univ, smul_eq_mul, mul_comm _ (M _), mul_assoc, hprod_eq]
  have hterm : ∀ r : Fin m → Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (u.ofLp i ^ cnt r i * K (u.ofLp i))) volume ∧
      ∫ u : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, (u.ofLp i ^ cnt r i * K (u.ofLp i))) ∂volume = 0 := fun r ↦ by
    have hc_le : ∀ i, cnt r i ≤ ℓ := fun i ↦
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)).trans hmℓ
    have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (u.ofLp i ^ cnt r i * K (u.ofLp i))) volume :=
      integrable_euclideanSpace_iff.mpr
        (Integrable.fintype_prod_dep fun i ↦ hK.integrable_pow_mul (hc_le i))
    have hsum_c : ∑ i : Fin d, cnt r i = m := by
      simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
        (f := r) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, 1 ≤ cnt r i₀ := by
      by_contra! h0
      have : ∑ i : Fin d, cnt r i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (h0 i)
      omega
    refine ⟨hint, ?_⟩
    rw [integral_euclideanSpace_eq]
    change ∫ v : Fin d → ℝ, ∏ i : Fin d, (v i ^ cnt r i * K (v i)) = 0
    rw [integral_fintype_prod_volume_eq_prod fun i t ↦ t ^ cnt r i * K t]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hK.integral_pow_mul_eq_zero hi₀ (hc_le i₀))
  simp_rw [hexpand]
  refine ⟨integrable_finsetSum Finset.univ fun r _ ↦ (hterm r).1.const_mul _, ?_⟩
  rw [integral_finsetSum Finset.univ fun r _ ↦ (hterm r).1.const_mul _]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [integral_const_mul, (hterm r).2, mul_zero]

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} {R_K : ℝ} (hRK : 0 ≤ R_K)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i : Fin d, |u.ofLp i| ≤ R_K) :
    ‖u‖ ≤ Real.sqrt d * R_K := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ (d : ℝ) * R_K ^ 2 := by
    calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, R_K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hRK] using hu i)
      _ = (d : ℝ) * R_K ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hRK])

private lemma convolution_bias_bound_and_support {d : ℕ} {γ L R R_K : ℝ} (hγ : 0 < γ)
    (hL : 0 < L) (hRK : 0 < R_K) {K : ℝ → ℝ} (hK_meas : Measurable K)
    (hK : IsOrderKernel K ⌊γ⌋₊) (hK_supp : Function.support K ⊆ Set.Icc (-R_K) R_K)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      |(∫ y, p y * productScaledKernel K (fun _ ↦ h₀) (x - y) ∂volume) - p x| ≤
        (L * (Real.sqrt d * R_K) ^ γ * (∫ t, |K t|) ^ d) * h₀ ^ γ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ Metric.closedBall 0 (R + Real.sqrt d * R_K) →
        (∫ y, p y * productScaledKernel K (fun _ ↦ h₀) (x - y) ∂volume) - p x = 0) := by
  have hchg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, p y * productScaledKernel K (fun _ ↦ h₀) (x - y) ∂volume =
        ∫ u, p (x - h₀ • u) * (∏ i : Fin d, K (u.ofLp i)) ∂volume := fun x ↦ by
    let F : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ p y * productScaledKernel K (fun _ ↦ h₀) (x - y)
    have hsub : ∫ y, F y ∂volume = ∫ z, F (x - z) ∂volume := by
      have h1 : ∫ z, F (x + (-1 : ℝ) • z) ∂volume = ∫ w, F (x + w) ∂volume := by
        rw [Measure.integral_comp_smul volume (fun w ↦ F (x + w)) (-1)]
        simp [abs_inv, abs_pow]
      have h2 : (fun z ↦ F (x - z)) = fun z ↦ F (x + (-1 : ℝ) • z) :=
        funext fun z ↦ by simp [sub_eq_add_neg]
      rw [h2, h1, integral_add_left_eq_self F x]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ p (x - h₀ • u) * ∏ i : Fin d, K (u.ofLp i)
    have hsmul : ∀ z, F (x - z) = (h₀⁻¹) ^ d * g (h₀⁻¹ • z) := fun z ↦ by
      simp only [F, sub_sub_cancel, productScaledKernel_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, g, smul_smul, mul_inv_cancel₀ hh₀.ne', one_smul]
      rw [Finset.prod_congr rfl fun i _ ↦ show K (z.ofLp i / h₀) = K ((h₀⁻¹ • z).ofLp i) by
        simp [div_eq_inv_mul]]; ring
    rw [hsub]; simp_rw [hsmul]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hh₀.le,
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero d hh₀.ne'), one_mul]
  constructor
  · intro x; rw [hchg x]
    set ℓ : ℕ := ⌊γ⌋₊
    let P : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      p x + ∑ m ∈ Finset.Icc 1 ℓ,
        (m.factorial : ℝ)⁻¹ * ((-h₀) ^ m * iteratedFDeriv ℝ m p x (fun _ : Fin m ↦ u))
    let R_rem : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ p (x - h₀ • u) - P u
    have hK_abs_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, |K (u.ofLp i)|) volume :=
      integrable_euclideanSpace_iff.mpr (Integrable.fintype_prod fun _ ↦ hK.1.abs)
    have hK_prod_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, K (u.ofLp i)) volume :=
      integrable_euclideanSpace_iff.mpr (Integrable.fintype_prod fun _ ↦ hK.1)
    have hK_prod_val : ∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, K (u.ofLp i)) ∂volume = 1 := by
      rw [integral_euclideanSpace_eq]
      change ∫ v : Fin d → ℝ, ∏ i : Fin d, K (v i) = 1
      rw [integral_fintype_prod_volume_eq_pow K, Fintype.card_fin, hK.2.1, one_pow]
    have hP_int_val : Integrable (fun u ↦ P u * ∏ i : Fin d, K (u.ofLp i)) volume ∧
        ∫ u, P u * (∏ i : Fin d, K (u.ofLp i)) ∂volume = p x := by
      have hexp : (fun u ↦ P u * ∏ i : Fin d, K (u.ofLp i)) = fun u ↦
          p x * (∏ i : Fin d, K (u.ofLp i)) +
            ∑ m ∈ Finset.Icc 1 ℓ, ((m.factorial : ℝ)⁻¹ * (-h₀) ^ m) *
              (iteratedFDeriv ℝ m p x (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i)) := by
        ext u; simp only [P, add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have htm : ∀ m ∈ Finset.Icc 1 ℓ,
          Integrable (fun u ↦ ((m.factorial : ℝ)⁻¹ * (-h₀) ^ m) *
            (iteratedFDeriv ℝ m p x (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i))) volume ∧
          ∫ u, ((m.factorial : ℝ)⁻¹ * (-h₀) ^ m) *
            (iteratedFDeriv ℝ m p x (fun _ ↦ u) * ∏ i : Fin d, K (u.ofLp i)) ∂volume = 0 := by
        intro m hm
        obtain ⟨hi, hz⟩ := multilinear_diag_integrable_and_integral_zero hK
          (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 (iteratedFDeriv ℝ m p x)
        exact ⟨hi.const_mul _, by rw [integral_const_mul, hz, mul_zero]⟩
      rw [hexp]
      refine ⟨(hK_prod_int.const_mul (p x)).add
        (integrable_finsetSum _ fun m hm ↦ (htm m hm).1), ?_⟩
      rw [integral_add (hK_prod_int.const_mul (p x))
        (integrable_finsetSum _ fun m hm ↦ (htm m hm).1), integral_const_mul, hK_prod_val, mul_one,
        integral_finsetSum _ fun m hm ↦ (htm m hm).1, Finset.sum_eq_zero fun m hm ↦ (htm m hm).2,
        add_zero]
    have hR_pt : ∀ u : EuclideanSpace ℝ (Fin d),
        ‖R_rem u * ∏ i : Fin d, K (u.ofLp i)‖ ≤
          (L * (Real.sqrt d * R_K) ^ γ * h₀ ^ γ) * ∏ i : Fin d, |K (u.ofLp i)| := fun u ↦ by
      by_cases hprod : (∏ i : Fin d, K (u.ofLp i)) = 0
      · rw [hprod, mul_zero, norm_zero]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      · have hu_norm : ‖u‖ ≤ Real.sqrt d * R_K := norm_le_sqrt_mul_of_coord_le hRK.le fun i ↦
          abs_le.mpr (hK_supp fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0))
        have hP_eq : P u = p x + ∑ m ∈ Finset.Icc 1 ℓ,
            ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m p x (fun _ : Fin m ↦ -(h₀ • u))) := by
          simp only [P]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show (fun _ : Fin m ↦ -(h₀ • u)) = fun _ ↦ (-h₀) • u from
            funext fun _ ↦ (neg_smul h₀ u).symm, ContinuousMultilinearMap.map_smul_univ]
          simp [Finset.prod_const, smul_eq_mul]
        have hrem_bd : |R_rem u| ≤ L * (Real.sqrt d * R_K) ^ γ * h₀ ^ γ := by
          calc |R_rem u| ≤ L * ‖h₀ • u‖ ^ γ := by
                simpa only [R_rem, hP_eq, sub_add_eq_sub_sub] using
                  abs_taylor_remainder_le_of_isCompactHolderDensity hγ hL.le hp x (h₀ • u)
            _ = L * ‖u‖ ^ γ * h₀ ^ γ := by
                rw [norm_smul, Real.norm_of_nonneg hh₀.le, Real.mul_rpow hh₀.le (norm_nonneg u)]
                ring
            _ ≤ L * (Real.sqrt d * R_K) ^ γ * h₀ ^ γ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg u) hu_norm hγ.le) hL.le)
                  (Real.rpow_nonneg hh₀.le _)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right hrem_bd (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hR_meas : Measurable (fun u ↦ R_rem u * ∏ i : Fin d, K (u.ofLp i)) := by
      have hP_meas : Measurable P := measurable_const.add <| Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul <| measurable_const.mul <|
          (iteratedFDeriv ℝ m p x).cont.measurable.comp (Measurable.of_eval fun _ ↦ measurable_id)
      exact ((hp.1.comp (measurable_const.sub (measurable_const_smul h₀))).sub hP_meas).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ hK_meas.comp
          ((measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable))
    have hR_int : Integrable (fun u ↦ R_rem u * ∏ i : Fin d, K (u.ofLp i)) volume :=
      (hK_abs_int.const_mul _).mono' hR_meas.aestronglyMeasurable (ae_of_all _ hR_pt)
    have hsplit : (fun u ↦ p (x - h₀ • u) * ∏ i : Fin d, K (u.ofLp i)) =
        fun u ↦ P u * (∏ i : Fin d, K (u.ofLp i)) + R_rem u * ∏ i : Fin d, K (u.ofLp i) :=
      funext fun _ ↦ by simp only [R_rem]; ring
    rw [hsplit, integral_add hP_int_val.1 hR_int, hP_int_val.2, add_sub_cancel_left,
      ← Real.norm_eq_abs]
    refine ((norm_integral_le_integral_norm _).trans
      (integral_mono hR_int.norm (hK_abs_int.const_mul _) hR_pt)).trans_eq ?_
    rw [integral_const_mul, integral_euclideanSpace_eq]
    change (L * (Real.sqrt d * R_K) ^ γ * h₀ ^ γ) *
      (∫ v : Fin d → ℝ, ∏ i : Fin d, (fun t ↦ |K t|) (v i)) = _
    rw [integral_fintype_prod_volume_eq_pow (fun t ↦ |K t|), Fintype.card_fin]; ring
  · intro x hx; rw [hchg x]
    have hx_norm : R + Real.sqrt d * R_K < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    have hp_x : p x = 0 := by
      by_contra hne
      linarith [mem_closedBall_zero_iff.mp (hp.2.2.2.1 hne),
        show (0 : ℝ) ≤ Real.sqrt d * R_K by positivity]
    have hint0 : ∀ u : EuclideanSpace ℝ (Fin d),
        p (x - h₀ • u) * (∏ i : Fin d, K (u.ofLp i)) = 0 := fun u ↦ by
      by_cases hprod : (∏ i : Fin d, K (u.ofLp i)) = 0
      · simp [hprod]
      · have hu_norm : ‖h₀ • u‖ ≤ Real.sqrt d * R_K := by
          rw [norm_smul, Real.norm_of_nonneg hh₀.le]
          refine (mul_le_mul hh₁ (norm_le_sqrt_mul_of_coord_le hRK.le fun i ↦
            abs_le.mpr (hK_supp fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)))
            (norm_nonneg u) zero_le_one).trans_eq (one_mul _)
        have hp_sub : p (x - h₀ • u) = 0 := by
          by_contra hne
          linarith [mem_closedBall_zero_iff.mp (hp.2.2.2.1 hne), norm_le_norm_sub_add x (h₀ • u)]
        simp [hp_sub]
    simp [hint0, hp_x]

private lemma scaled_sq_integrable_and_integral {d : ℕ} {K₀ : ℝ → ℝ} (hK₀2 : MemLp K₀ 2 volume)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    Integrable (fun u ↦ productScaledKernel K₀ (fun _ : Fin d ↦ h₀) u ^ 2) volume ∧
      ∫ u, productScaledKernel K₀ (fun _ : Fin d ↦ h₀) u ^ 2 ∂volume =
        (h₀ ^ d)⁻¹ * (∫ t, K₀ t ^ 2) ^ d := by
  have hsq_prod : ∀ v : Fin d → ℝ,
      productScaledKernel K₀ (fun _ : Fin d ↦ h₀) (WithLp.toLp 2 v) ^ 2 =
        ∏ i : Fin d, scaledKernel K₀ h₀ (v i) ^ 2 := fun v ↦ by
    rw [productScaledKernel_eq_prod_scaledKernel, ← Finset.prod_pow]
  have h1_int : Integrable (fun s ↦ scaledKernel K₀ h₀ s ^ 2) volume := by
    have hs : (fun t ↦ scaledKernel K₀ h₀ t ^ 2) = fun t ↦ h₀⁻¹ ^ 2 * K₀ (t / h₀) ^ 2 :=
      funext fun t ↦ by simp [scaledKernel_apply, mul_pow]
    exact hs ▸ (hK₀2.integrable_sq.comp_div hh₀.ne').const_mul _
  refine ⟨?_, ?_⟩
  · rw [integrable_euclideanSpace_iff]; simp_rw [hsq_prod]
    exact Integrable.fintype_prod (ι := Fin d) (μ := fun _ ↦ volume) fun _ ↦ h1_int
  · rw [integral_euclideanSpace_eq]; simp_rw [hsq_prod]
    rw [integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun s ↦ scaledKernel K₀ h₀ s ^ 2)]
    have h1d : ∫ t, scaledKernel K₀ h₀ t ^ 2 = h₀⁻¹ * ∫ t, K₀ t ^ 2 := by
      simp_rw [scaledKernel_apply, mul_pow]
      rw [integral_const_mul, Measure.integral_comp_div (fun t ↦ K₀ t ^ 2) h₀,
        abs_of_pos hh₀, smul_eq_mul]; field_simp [hh₀.ne']
    rw [h1d, Fintype.card_fin, mul_pow, inv_pow]

private lemma pointwise_mse_le_and_memLp {d w : ℕ} {γ L R : ℝ} {K₀ : ℝ → ℝ}
    (hK₀_meas : Measurable K₀) (hK₀2 : MemLp K₀ 2 volume) (hw : 1 ≤ w) {h₀ : ℝ} (hh₀ : 0 < h₀)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ productKDE K₀ (fun _ ↦ h₀) ω x) 2 (iidSampleMeasure p w) ∧
      (∫ ω, productKDE K₀ (fun _ ↦ h₀) ω x ∂iidSampleMeasure p w =
        ∫ y, p y * productScaledKernel K₀ (fun _ ↦ h₀) (x - y) ∂volume) ∧
      ∫ ω, (productKDE K₀ (fun _ ↦ h₀) ω x - p x) ^ 2 ∂iidSampleMeasure p w ≤
        (∫ ω, productKDE K₀ (fun _ ↦ h₀) ω x ∂iidSampleMeasure p w - p x) ^ 2 +
          (w : ℝ)⁻¹ * ∫ y, p y * productScaledKernel K₀ (fun _ ↦ h₀) (x - y) ^ 2 ∂volume := by
  let hvec : Fin d → ℝ := fun _ ↦ h₀
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
  have : IsProbabilityMeasure ν := hp.isProbabilityMeasure_withDensity
  let μ_p := iidSampleMeasure p w
  have : IsProbabilityMeasure μ_p := hp.isProbabilityMeasure_iidSampleMeasure w
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  obtain ⟨M_p, hM_p⟩ := hp.2.2.2.2.1.continuous.bddAbove_range_of_hasCompactSupport
    hp.hasCompactSupport
  have hscaled_sq_int := (scaled_sq_integrable_and_integral (d := d) hK₀2 hh₀).1
  have heval_mp : ∀ j : Fin w, MeasurePreserving (fun ω : Fin w → EuclideanSpace ℝ (Fin d) ↦ ω j)
      μ_p ν := fun j ↦ measurePreserving_eval (fun _ : Fin w ↦ ν) j
  have heval_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (j : Fin w),
      ∫ ω, g (ω j) ∂μ_p = ∫ y, p y * g y ∂volume := fun {g} hg j ↦ by
    calc ∫ ω, g (ω j) ∂μ_p
        = ∫ y, g y ∂(μ_p.map fun ω ↦ ω j) :=
          (integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ y, p y * g y ∂volume := by
          rw [(heval_mp j).map_eq,
            TauCeti.Probability.integral_withDensity_ofReal hp.1.aemeasurable
              (ae_of_all _ hp.2.1)]; rfl
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ productScaledKernel K₀ hvec (x - y)
  have hg_m : Measurable g :=
    (measurable_productScaledKernel hK₀_meas hvec).comp (measurable_const.sub measurable_id)
  have hW_lp : ∀ j : Fin w, MemLp (fun ω ↦ productScaledKernel K₀ hvec (x - ω j)) 2 μ_p :=
    fun j ↦ by
      refine (memLp_two_iff_integrable_sq
        (hg_m.comp (measurable_pi_apply j)).aestronglyMeasurable).mpr ?_
      have hg2_vol : Integrable (fun y ↦ g y ^ 2) volume := by
        have hneg := ((integrable_comp_smul_iff volume
          (fun u ↦ productScaledKernel K₀ hvec u ^ 2) (R := -1) (by norm_num)).mpr
          hscaled_sq_int).comp_sub_right x
        refine hneg.congr (ae_of_all _ fun y ↦ ?_)
        simp [g, hvec]
      have hg2_nu : Integrable (fun y ↦ g y ^ 2) ν := by
        rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hp.1.aemeasurable
          (ae_of_all _ hp.2.1)]
        refine (hg2_vol.const_mul M_p).mono'
          (hp.1.smul (hg_m.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.2.1 y) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hM_p (mem_range_self y)) (sq_nonneg _)
      rw [← (heval_mp j).map_eq] at hg2_nu
      exact (integrable_map_measure (hg_m.pow_const 2).aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp hg2_nu
  have hKDE_lp : MemLp (fun ω ↦ productKDE K₀ hvec ω x) 2 μ_p :=
    (memLp_finsetSum Finset.univ fun j _ ↦ hW_lp j).const_mul (w : ℝ)⁻¹
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hKDE_lp, ?_, ?_⟩
  · simp only [productKDE_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      (hW_lp j).integrable one_le_two, Finset.sum_congr rfl fun j _ ↦ heval_int hg_m j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hw0]
  · set Z : (Fin w → EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦ productKDE K₀ hvec ω x
    have hZ1 : Integrable Z μ_p := hKDE_lp.integrable one_le_two
    have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ_p := hKDE_lp.integrable_sq
    have hdecomp : ∫ ω, (Z ω - p x) ^ 2 ∂μ_p = (∫ ω, Z ω ∂μ_p - p x) ^ 2 + Var[Z; μ_p] := by
      have hexp : (fun ω ↦ (Z ω - p x) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * p x * Z ω) + p x ^ 2 :=
        funext fun _ ↦ by ring
      rw [hexp, integral_add (f := fun ω ↦ Z ω ^ 2 - 2 * p x * Z ω) (g := fun _ ↦ p x ^ 2)
        (hZ2.sub (hZ1.const_mul _)) (integrable_const _),
        integral_sub hZ2 (hZ1.const_mul _), integral_const_mul, integral_const, probReal_univ,
        one_smul, variance_eq_sub hKDE_lp]
      change (∫ ω, Z ω ^ 2 ∂μ_p) - 2 * p x * (∫ ω, Z ω ∂μ_p) + p x ^ 2 =
        (∫ ω, Z ω ∂μ_p - p x) ^ 2 + ((∫ ω, Z ω ^ 2 ∂μ_p) - (∫ ω, Z ω ∂μ_p) ^ 2); ring
    have hindep := iIndepFun_pi (μ := fun _ : Fin w ↦ ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hfn : Z = (w : ℝ)⁻¹ • ∑ j : Fin w, fun ω ↦ productScaledKernel K₀ hvec (x - ω j) :=
      funext fun ω ↦ by simp [Z, productKDE_apply]
    rw [hdecomp]; refine add_le_add le_rfl ?_
    rw [hfn, variance_smul, IndepFun.variance_sum (fun j _ ↦ hW_lp j)
      (fun i _ j _ hij ↦ (hindep.indepFun hij).comp hg_m hg_m)]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin w)),
        Var[fun ω ↦ productScaledKernel K₀ hvec (x - ω j); μ_p] ≤
          ∫ y, p y * productScaledKernel K₀ hvec (x - y) ^ 2 ∂volume := fun j _ ↦ by
      rw [variance_eq_sub (hW_lp j)]
      exact (sub_le_self _ (sq_nonneg _)).trans_eq (heval_int (hg_m.pow_const 2) j)
    have hs := Finset.sum_le_sum hj
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq
      (by rw [sq, mul_assoc, inv_mul_cancel_left₀ hw0])

private lemma productKDEMISE_le_of_measurable {d : ℕ} {γ L R R_K : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hRK : 0 < R_K) {K₀ : ℝ → ℝ} (hK₀_meas : Measurable K₀) (hK₀ : IsOrderKernel K₀ ⌊γ⌋₊)
    (hK₀2 : MemLp K₀ 2 volume) (hK₀_supp : Function.support K₀ ⊆ Set.Icc (-R_K) R_K)
    {w : ℕ} (hw : 1 ≤ w) {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) :
    productKDEMISE K₀ (fun _ ↦ h₀) w p ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt d * R_K)) *
          (L * (Real.sqrt d * R_K) ^ γ * (∫ t, |K₀ t|) ^ d) ^ 2 * h₀ ^ (2 * γ) +
        (∫ u, K₀ u ^ 2) ^ d / ((w : ℝ) * h₀ ^ d) := by
  let hvec : Fin d → ℝ := fun _ ↦ h₀
  let μ_p := iidSampleMeasure p w
  have : IsProbabilityMeasure μ_p := hp.isProbabilityMeasure_iidSampleMeasure w
  obtain ⟨hscaled_sq_int, hscaled_sq_val⟩ := scaled_sq_integrable_and_integral (d := d) hK₀2 hh₀
  have hpt := fun x ↦ pointwise_mse_le_and_memLp hK₀_meas hK₀2 hw hh₀ hp x
  obtain ⟨hbias_pt, hbias_supp⟩ :=
    convolution_bias_bound_and_support hγ hL hRK hK₀_meas hK₀ hK₀_supp hp hh₀ hh₁
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + Real.sqrt d * R_K)
  set B₀ : ℝ := L * (Real.sqrt d * R_K) ^ γ * (∫ t, |K₀ t|) ^ d
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (mul_nonneg hL.le (by positivity))
    (pow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) d)
  have hbias_dom : ∀ x, (∫ ω, productKDE K₀ hvec ω x ∂μ_p - p x) ^ 2 ≤
      S.indicator (fun _ ↦ B₀ ^ 2 * h₀ ^ (2 * γ)) x := fun x ↦ by
    rw [(hpt x).2.1]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      refine (sq_le_sq.mpr ((hbias_pt x).trans_eq (abs_of_nonneg (by positivity)).symm)).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hh₀.le γ 2]; push_cast; ring_nf
    · rw [Set.indicator_of_notMem hx, hbias_supp x hx, sq, zero_mul]
  have hS_int : Integrable (S.indicator fun _ ↦ B₀ ^ 2 * h₀ ^ (2 * γ)) volume :=
    (integrableOn_const (isCompact_closedBall 0 _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hprod_m : Measurable (fun q : (Fin w → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ productKDE K₀ hvec q.1 q.2) :=
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_productScaledKernel hK₀_meas hvec).comp
        (measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst))
  have hbias_int : Integrable (fun x ↦ (∫ ω, productKDE K₀ hvec ω x ∂μ_p - p x) ^ 2) volume :=
    hS_int.mono' ((hprod_m.stronglyMeasurable.integral_prod_left.measurable.sub hp.1).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbias_dom x)
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ p q.1 * productScaledKernel K₀ hvec (q.2 - q.1) ^ 2
  have hG_m : Measurable G := (hp.1.comp measurable_fst).mul
    (((measurable_productScaledKernel hK₀_meas hvec).comp
      (measurable_snd.sub measurable_fst)).pow_const 2)
  have hG_nn : ∀ q, 0 ≤ G q := fun q ↦ mul_nonneg (hp.2.1 q.1) (sq_nonneg _)
  have hG_val_x : ∀ y, ∫ x, G (y, x) ∂volume = p y * ((h₀ ^ d)⁻¹ * (∫ t, K₀ t ^ 2) ^ d) :=
    fun y ↦ by
      simp only [G]; rw [integral_const_mul,
        integral_sub_right_eq_self (fun u ↦ productScaledKernel K₀ hvec u ^ 2) y, hscaled_sq_val]
  have hG_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff hG_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ (hscaled_sq_int.comp_sub_right y).const_mul (p y), ?_⟩
    have hnorm : (fun y ↦ ∫ x, ‖G (y, x)‖ ∂volume) =
        fun y ↦ p y * ((h₀ ^ d)⁻¹ * (∫ t, K₀ t ^ 2) ^ d) :=
      funext fun y ↦ (congrArg (integral volume)
        (funext fun x ↦ Real.norm_of_nonneg (hG_nn (y, x)))).trans (hG_val_x y)
    exact hnorm ▸ hp.integrable.mul_const _
  have hvar_dom_int : Integrable (fun x ↦ (w : ℝ)⁻¹ *
      ∫ y, p y * productScaledKernel K₀ hvec (x - y) ^ 2 ∂volume) volume := by
    have hr := hG_int.integral_norm_prod_right
    have heq : (fun x ↦ ∫ y, ‖G (y, x)‖ ∂volume) =
        fun x ↦ ∫ y, p y * productScaledKernel K₀ hvec (x - y) ^ 2 ∂volume :=
      funext fun x ↦ congrArg (integral volume) (funext fun y ↦ Real.norm_of_nonneg (hG_nn (y, x)))
    exact (heq ▸ hr).const_mul _
  let F_mse : (Fin w → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ (productKDE K₀ hvec q.1 q.2 - p q.2) ^ 2
  have hF_m : Measurable F_mse := (hprod_m.sub (hp.1.comp measurable_snd)).pow_const 2
  have hmse_dom : ∀ x, ∫ ω, F_mse (ω, x) ∂μ_p ≤
      (∫ ω, productKDE K₀ hvec ω x ∂μ_p - p x) ^ 2 +
        (w : ℝ)⁻¹ * ∫ y, p y * productScaledKernel K₀ hvec (x - y) ^ 2 ∂volume :=
    fun x ↦ (hpt x).2.2
  have hmse_x_int : Integrable (fun x ↦ ∫ ω, F_mse (ω, x) ∂μ_p) volume :=
    (hbias_int.add hvar_dom_int).mono'
      hF_m.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact hmse_dom x)
  have hF_prod_int : Integrable F_mse (μ_p.prod volume) := by
    rw [integrable_prod_iff' hF_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ ((hpt x).1.sub (memLp_const (p x))).integrable_sq, ?_⟩
    have heq : (fun x ↦ ∫ ω, ‖F_mse (ω, x)‖ ∂μ_p) = fun x ↦ ∫ ω, F_mse (ω, x) ∂μ_p :=
      funext fun x ↦ congrArg (integral μ_p) (funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    rwa [heq]
  rw [productKDEMISE_def, (integral_prod F_mse hF_prod_int).symm.trans
    (integral_prod_symm F_mse hF_prod_int)]
  refine ((integral_mono hmse_x_int (hbias_int.add hvar_dom_int) hmse_dom).trans_eq
    (integral_add hbias_int hvar_dom_int)).trans (add_le_add ?_ ?_)
  · refine (integral_mono hbias_int hS_int hbias_dom).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]; ring
  · refine le_of_eq ?_
    rw [integral_const_mul, ← integral_prod_symm G hG_int, integral_prod G hG_int]
    simp_rw [hG_val_x]
    rw [integral_mul_const, hp.2.2.1, one_mul, div_eq_mul_inv, mul_inv]; ring

/-- **Explicit finite-sample isotropic bias–variance MISE bound**: for $0 < \gamma$, $0 < L$,
$0 < R_K$, order-$\lfloor\gamma\rfloor$ kernel $K \in L^2(\mathbb{R})$ supported in $[-R_K, R_K]$,
sample size $1 \le w$, bandwidth $0 < h_0 \le 1$, and
$p \in \mathrm{IsCompactHolderDensity}\,\gamma\,L\,R$, the MISE is bounded by an $O(h_0^{2\gamma})$
integrated squared bias term plus an $O((w h_0^d)^{-1})$ integrated variance term. -/
theorem productKDEMISE_le_add_of_isotropic {d : ℕ} {γ L R R_K : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hRK : 0 < R_K) {K : ℝ → ℝ} (hK : IsOrderKernel K ⌊γ⌋₊)
    (hK2 : MemLp K 2 volume) (hK_supp : Function.support K ⊆ Set.Icc (-R_K) R_K)
    {w : ℕ} (hw : 1 ≤ w) {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsCompactHolderDensity γ L R p) :
    productKDEMISE K (fun _ ↦ h₀) w p ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt d * R_K)) *
          (L * (Real.sqrt d * R_K) ^ γ * (∫ t, |K t|) ^ d) ^ 2 * h₀ ^ (2 * γ) +
        (∫ u, K u ^ 2) ^ d / ((w : ℝ) * h₀ ^ d) := by
  set K₀ : ℝ → ℝ := (Set.Icc (-R_K) R_K).indicator (hK.1.1.mk K)
  have hae : K =ᵐ[volume] K₀ := by
    filter_upwards [hK.1.1.ae_eq_mk] with u hu
    by_cases hmem : u ∈ Set.Icc (-R_K) R_K
    · simp [K₀, Set.indicator_of_mem hmem, hu]
    · have hKu : K u = 0 := by by_contra hne; exact hmem (hK_supp hne)
      simp [K₀, Set.indicator_of_notMem hmem, hKu]
  have habs_eq : ∫ t, |K₀ t| = ∫ t, |K t| :=
    integral_congr_ae (hae.symm.mono fun _ hu ↦ by dsimp; rw [hu])
  have hsq_eq : ∫ u, K₀ u ^ 2 = ∫ u, K u ^ 2 :=
    integral_congr_ae (hae.symm.mono fun _ hu ↦ by dsimp; rw [hu])
  rw [productKDEMISE_congr_ae hae (fun _ ↦ hh₀) w p, ← habs_eq, ← hsq_eq]
  exact productKDEMISE_le_of_measurable hγ hL hRK
    (hK.1.1.stronglyMeasurable_mk.measurable.indicator measurableSet_Icc)
    (hK.congr_ae hae) (hK2.ae_eq hae) Set.support_indicator_subset hw hh₀ hh₁ hp

end Papers.arxiv_2311_15128

end
