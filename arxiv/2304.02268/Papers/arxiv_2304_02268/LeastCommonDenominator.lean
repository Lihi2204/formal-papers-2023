module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Götze, Andrei Yu. Zaitsev,
   "Improved applications of Arak's inequalities to the Littlewood-Offord problem",
   arXiv:2304.02268, https://arxiv.org/abs/2304.02268. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ArakInequality.Esseen
public import PaperLib.Probability.ArakInequality.SymmReduction
public import Papers.arxiv_2304_02268.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 3: The Method of the Least Common Denominator

Complete, unconditional formalization (in Lean with standard axioms) of the results proved in
Section 3 of F. Götze and A. Yu. Zaitsev, *Improved applications of Arak's inequalities to the
Littlewood–Offord problem* (`arXiv:2304.02268`):
* `Papers.arxiv_2304_02268.lemma4_esseen_multivariate` (Lemma 4, multivariate Esseen bound),
* `Papers.arxiv_2304_02268.lcdCondition_of_le_essentialLCD` (equation `(55)` $\implies$ `(53)`),
* `Papers.arxiv_2304_02268.theorem19_companion_lcd_bound` (Theorem 19, companion compound
  Poisson concentration bound via the least common denominator),
 * `Papers.arxiv_2304_02268.theorem20_lcd_lambda_bound` (Theorem 20, weighted-sum concentration
   bound with $\lambda_d(\tau D)$),
 * `Papers.arxiv_2304_02268.theorem21_lcd_tail_bound` (Theorem 21, weighted-sum concentration
   bound with $p(\tau D)$),
 * `Papers.arxiv_2304_02268.theorem22_eliseeva_truncMoment_lcd_bound` (Theorem 22, weighted-sum
   concentration bound with truncated second moment $M(\tau D)$),
 * `Papers.arxiv_2304_02268.symmTruncMoment_ge_symmTailProb` ($M(\tau D) \ge p(\tau D)$), and
 * `Papers.arxiv_2304_02268.theorem20_orthonormal_basis_witness` (non-degenerate concrete
   Euclidean witness).

 ## Source correspondence

 Corresponds to `main.tex` (`arXiv:2304.02268`), Section 3:
 * Essential LCD implication (`main.tex:1166-1175`, equations `(55)`, `(53)`):
   `lcdCondition_of_le_essentialLCD`.
 * Lemma 4 (`main.tex:1185-1191`): `lemma4_esseen_multivariate`.
 * Theorem 19 (`main.tex:1148-1161`, proof `main.tex:1195-1233`):
   `theorem19_companion_lcd_bound`.
 * Theorem 20 (`main.tex:1239-1244`): `theorem20_lcd_lambda_bound`.
 * Theorem 21 (`main.tex:1250-1255`): `theorem21_lcd_tail_bound`.
 * Theorem 22 (`main.tex:1267-1272`):
   `theorem22_eliseeva_truncMoment_lcd_bound`.
 * Truncated moment comparison (`main.tex:1275`): `symmTruncMoment_ge_symmTailProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02268

/-! ### 1. Lemma 4 (Multivariate Esseen Inequality) and Essential LCD Implication -/

/-- **Lemma 4** (`main.tex:1185-1191`, Esséen 1968):
for any Borel probability measure $F$ on $\mathbb{R}^d$ and $\tau > 0$,
$Q(F, \tau) \le (4 \max(1, \sqrt{d}))^d \tau^d \int_{\|t\| \le 1/\tau} |\widehat{F}(t)|\,dt$. -/
theorem lemma4_esseen_multivariate {d : ℕ} (F : Measure (Euc d)) [IsProbabilityMeasure F]
    {τ : ℝ} (hτ : 0 < τ) :
    concFunc F τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * τ ^ d *
        ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ :=
  concFunc_le_integral_charFun_euclidean F hτ

/-- Essential least common denominator implication (`main.tex:1166-1175`, eq. `(55)` $\implies$
`(53)`): if $\alpha, \gamma > 0$ and $0 < D \le D_{\gamma, \alpha}(a)$, then `lcdCondition a α γ D`
holds. -/
theorem lcdCondition_of_le_essentialLCD {d n : ℕ} (a : Fin n → Euc d) {α γ D : ℝ}
    (hα : 0 < α) (hD_le : D ≤ essentialLCD a γ α) :
    lcdCondition a α γ D := by
  rw [lcdCondition_def]
  intro m t ht
  rcases eq_or_ne t 0 with rfl | ht_ne
  · have hzero : ‖tDotA (0 : Euc d) a‖ = 0 := by
      simp [EuclideanSpace.norm_eq]
    rw [hzero, mul_zero, min_eq_left hα.le]
    exact Real.sqrt_nonneg _
  · by_contra hlt
    push Not at hlt
    let f : ℝ → ℝ := fun η ↦
      Real.sqrt (∑ k : Fin n, (inner ℝ ((η • t) : Euc d) (a k) - (m k : ℝ)) ^ 2) -
        min (γ * ‖tDotA (η • t) a‖) α
    have hf_cont : Continuous f := by
      have h1 : Continuous fun η : ℝ ↦
          Real.sqrt (∑ k : Fin n, (inner ℝ ((η • t) : Euc d) (a k) - (m k : ℝ)) ^ 2) := by
        simp_rw [real_inner_smul_left]
        fun_prop
      have h2 : Continuous fun η : ℝ ↦ min (γ * ‖tDotA (η • t) a‖) α := by
        have hdot : Continuous fun η : ℝ ↦ tDotA (η • t) a :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by
            simp_rw [tDotA_apply, real_inner_smul_left]
            fun_prop)
        exact (continuous_const.mul hdot.norm).min continuous_const
      exact h1.sub h2
    have hf1 : f 1 < 0 := by
      dsimp only [f]
      rw [one_smul]
      linarith
    have hnhds : ∀ᶠ η in 𝓝 (1 : ℝ), f η < 0 := hf_cont.continuousAt.eventually (gt_mem_nhds hf1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    set η : ℝ := 1 - min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := by
      dsimp only [η]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
    have hη_lt1 : η < 1 := by
      have hmin_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
      dsimp only [η]; linarith
    have hη_dist : dist η 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have hmin_le : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp only [η]; linarith
    have hfη : f η < 0 := hδ hη_dist
    let S : Set ℝ := {θ : ℝ | 0 < θ ∧ ∃ u : Euc d, ‖u‖ = θ ∧
      distToIntLattice (tDotA u a) < min (γ * ‖tDotA u a‖) α}
    have ht_norm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have hmem : ‖η • t‖ ∈ S := by
      refine ⟨norm_pos_iff.mpr (smul_ne_zero hη_pos.ne' ht_ne), η • t, rfl, ?_⟩
      have hdist_le : distToIntLattice (tDotA (η • t) a) ≤
          Real.sqrt (∑ k : Fin n, (inner ℝ (η • t) (a k) - (m k : ℝ)) ^ 2) := by
        simpa [tDotA_apply] using distToIntLattice_le_norm_sub_int (tDotA (η • t) a) m
      dsimp only [f] at hfη
      linarith
    have hsinf_le : essentialLCD a γ α ≤ ‖η • t‖ := by
      rw [essentialLCD_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hmem
    have hnorm_lt_D : ‖η • t‖ < D := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      calc η * ‖t‖ < 1 * ‖t‖ := mul_lt_mul_of_pos_right hη_lt1 ht_norm_pos
        _ = ‖t‖ := one_mul _
        _ ≤ D := ht
    linarith

/-! ### 2. Jordan's Inequality and Characteristic Function Bound (`main.tex:1204-1222`) -/

/-- Concavity lower bound $\frac{2}{\pi} y \le \sin y$ for $0 \le y \le \pi / 2$. -/
private lemma two_mul_div_pi_le_sin {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Real.pi / 2) :
    2 * y / Real.pi ≤ Real.sin y := by
  have h1 := Real.mul_le_sin hy0 hy
  have h2 : 2 * y / Real.pi = 2 / Real.pi * y := by ring
  rwa [h2]

/-- Jordan's cosine inequality (`main.tex:1205`):
$1 - \cos x \ge \frac{2}{\pi^2} x^2$ for $|x| \le \pi$. -/
private lemma jordan_one_sub_cos_ge {x : ℝ} (hx : |x| ≤ Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf0 : 0 ≤ |x| / 2 := by positivity
  have hhalf : |x| / 2 ≤ Real.pi / 2 := by linarith
  have hsin := two_mul_div_pi_le_sin hhalf0 hhalf
  have hsin_eq : Real.sin (|x| / 2) = |Real.sin (x / 2)| := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg hx0]))]
    · rw [abs_of_neg hx0, neg_div, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
          (by linarith [abs_of_neg hx0]))]
  have hsq : (2 * (|x| / 2) / Real.pi) ^ 2 ≤ (Real.sin (x / 2)) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← hsin_eq]
    exact pow_le_pow_left₀ (by positivity) hsin 2
  have hcos : 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul (x / 2)
    have h2' : 2 * (x / 2) = x := by ring
    rw [h2'] at h2
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  rw [hcos]
  have halg : 2 * x ^ 2 / Real.pi ^ 2 = 2 * (2 * (|x| / 2) / Real.pi) ^ 2 := by
    rw [div_pow, mul_pow, div_pow, sq_abs]
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Periodic lower bound (`main.tex:1207`):
$1 - \cos x \ge 8 \cdot \mathrm{sqDistInt}(x / (2\pi))$ for all $x \in \mathbb{R}$. -/
private lemma one_sub_cos_ge_eight_mul_sqDistInt (x : ℝ) :
    8 * sqDistInt (x / (2 * Real.pi)) ≤ 1 - Real.cos x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set m : ℤ := round (x / (2 * Real.pi))
  set y : ℝ := x - 2 * Real.pi * (m : ℝ)
  have hy_abs : |y| ≤ Real.pi := by
    have hr := abs_sub_round (x / (2 * Real.pi))
    have hy_eq : y = (2 * Real.pi) * (x / (2 * Real.pi) - (m : ℝ)) := by
      dsimp only [y, m]; field_simp [hpi.ne']
    rw [hy_eq, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hcos_eq : Real.cos x = Real.cos y := by
    have hx_eq : x = y + (m : ℝ) * (2 * Real.pi) := by dsimp only [y]; ring
    rw [hx_eq, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq, sqDistInt_eq_round]
  have hy_sq : y ^ 2 = (2 * Real.pi) ^ 2 * (x / (2 * Real.pi) - (m : ℝ)) ^ 2 := by
    dsimp only [y, m]; field_simp [hpi.ne']
  have hj := jordan_one_sub_cos_ge hy_abs
  rw [hy_sq] at hj
  refine le_trans ?_ hj
  have hconst : 2 * ((2 * Real.pi) ^ 2 * (x / (2 * Real.pi) - (m : ℝ)) ^ 2) / Real.pi ^ 2 =
      8 * (x / (2 * Real.pi) - (m : ℝ)) ^ 2 := by
    field_simp [hpi.ne']
    ring
  rw [hconst]

/-- Characteristic-function lattice-distance bound (`main.tex:1215`, eq. `(59)`):
for $b \ge 0$ and $t \in \mathbb{R}^d$,
$\|\widehat{H^b}(t)\| \le \exp(-4 b \cdot \mathrm{dist}((t / (2\pi)) \cdot a, \mathbb{Z}^n)^2)$. -/
private lemma norm_charFun_companion_le_exp_dist {d n : ℕ} (a : Fin n → Euc d) (b : ℝ≥0)
    (t : Euc d) :
    ‖charFun (companionInfDivLaw a b) t‖ ≤
      Real.exp (-4 * (b : ℝ) *
        (distToIntLattice (tDotA ((2 * Real.pi)⁻¹ • t) a)) ^ 2) := by
  rw [charFun_companionInfDivLaw, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  rw [sq_distToIntLattice]
  have hsum : 8 * ∑ k : Fin n, sqDistInt (tDotA ((2 * Real.pi)⁻¹ • t) a k) ≤
      ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have harg : tDotA ((2 * Real.pi)⁻¹ • t) a k = inner ℝ t (a k) / (2 * Real.pi) := by
      rw [tDotA_apply, real_inner_smul_left, div_eq_inv_mul]
    rw [harg]
    exact one_sub_cos_ge_eight_mul_sqDistInt (inner ℝ t (a k))
  nlinarith [NNReal.coe_nonneg b]

/-! ### 3. Multivariate Positive-Definite Gaussian Integral (`main.tex:1227-1230`) -/

private lemma ofLp_sum {d : ℕ} (s : Finset (Fin d)) (f : Fin d → Euc d) :
    (∑ i ∈ s, f i).ofLp = ∑ i ∈ s, (f i).ofLp := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    ext j
    simp [ih]

/-- Spectral diagonalization of a symmetric positive-definite matrix $M$ via an orthonormal
eigenbasis, giving positive eigenvalues `ev` and a measure-preserving measurable equivalence
`iso : (Fin d → ℝ) ≃ᵐ Euc d` diagonalizing the quadratic form. -/
private lemma exists_measurePreserving_posDef_quadratic {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∃ (ev : Fin d → ℝ) (iso : (Fin d → ℝ) ≃ᵐ Euc d),
      (∀ i : Fin d, 0 < ev i) ∧
      M.det = ∏ i : Fin d, ev i ∧
      MeasurePreserving iso volume volume ∧
      ∀ u : Fin d → ℝ, (iso u).ofLp ⬝ᵥ (M *ᵥ (iso u).ofLp) = ∑ i : Fin d, ev i * (u i) ^ 2 := by
  have hH : M.IsHermitian := hM.isHermitian
  let b : OrthonormalBasis (Fin d) ℝ (Euc d) := hH.eigenvectorBasis
  let ev : Fin d → ℝ := hH.eigenvalues
  have hev_pos : ∀ i : Fin d, 0 < ev i := by
    intro i
    have heig : ev i = ⇑(b i) ⬝ᵥ (M *ᵥ ⇑(b i)) := by
      simpa [ev, b] using hH.eigenvalues_eq i
    rw [heig]
    have hbi_ne : (b i : Euc d) ≠ 0 := b.orthonormal.ne_zero i
    let x : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm ⇑(b i)
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hbi_ne
      ext j
      exact congr_fun (congr_arg DFunLike.coe hx0) j
    have hpos := hM.2 hx_ne
    have hsum_eq : (x.sum fun r xr ↦ x.sum fun c xc ↦ star xr * M r c * xc) =
        ⇑(b i) ⬝ᵥ (M *ᵥ ⇑(b i)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [x, Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, Finsupp.sum_fintype,
        mul_zero, implies_true, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rwa [← hsum_eq]
  have hdet : M.det = ∏ i : Fin d, ev i := by
    simpa [ev] using hH.det_eq_prod_eigenvalues
  let iso : (Fin d → ℝ) ≃ᵐ Euc d :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans
      b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving iso volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin d)
    have h2 : MeasurePreserving b.repr.symm volume volume :=
      b.repr.symm.measurePreserving
    exact h2.comp h1
  refine ⟨ev, iso, hev_pos, hdet, hmp, fun u ↦ ?_⟩
  have hiso : iso u = ∑ i : Fin d, u i • b i := by
    apply b.repr.injective
    have hleft : b.repr (iso u) = WithLp.toLp 2 u := b.repr.apply_symm_apply _
    rw [hleft, map_sum]
    ext j
    simp [b.repr_self, Pi.single_apply]
  have hmul : M *ᵥ (iso u).ofLp = (∑ i : Fin d, (ev i * u i) • b i).ofLp := by
    rw [hiso, ofLp_sum, Matrix.mulVec_sum]
    have hterm : ∀ i : Fin d, M *ᵥ (u i • b i).ofLp = ((ev i * u i) • b i).ofLp := by
      intro i
      change M *ᵥ (u i • (b i).ofLp) = ((ev i * u i) • b i).ofLp
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i]
      ext j
      change u i * (ev i * (b i).ofLp j) = (ev i * u i) * (b i).ofLp j
      ring
    simp_rw [hterm]
    exact (ofLp_sum Finset.univ _).symm
  have hinner : (iso u).ofLp ⬝ᵥ (M *ᵥ (iso u).ofLp) =
      inner ℝ (iso u) (∑ i : Fin d, (ev i * u i) • b i) := by
    rw [hmul]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, hiso, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Direct integrability of the multivariate positive-definite Gaussian on $\mathbb{R}^d$. -/
private lemma integrable_exp_neg_posDef_quadratic {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    Integrable (fun t : Euc d ↦ Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) volume := by
  obtain ⟨ev, iso, hev_pos, _hdet, hmp, hquad⟩ := exists_measurePreserving_posDef_quadratic hM
  have hint_1d : ∀ i : Fin d, Integrable (fun x : ℝ ↦ Real.exp (-(ev i * x ^ 2))) volume :=
    fun i ↦ by simpa [neg_mul] using integrable_exp_neg_mul_sq (hev_pos i)
  have hint_pi : Integrable (fun u : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(ev i * (u i) ^ 2)))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    MeasureTheory.Integrable.fintype_prod hint_1d
  refine (hmp.integrable_comp_emb iso.measurableEmbedding).mp ?_
  have heq : (fun t : Euc d ↦ Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) ∘ iso =
      fun u : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(ev i * (u i) ^ 2)) := by
    ext u
    simp only [Function.comp_apply, hquad, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [heq]
  exact hint_pi

/-- Multivariate positive-definite Gaussian integral on $\mathbb{R}^d$:
for any symmetric positive-definite $d \times d$ real matrix $M$,
$\int_{t \in \mathbb{R}^d} \exp(-\langle t, M t \rangle)\,dt = \pi^{d/2} / \sqrt{\det M}$. -/
private lemma integral_exp_neg_posDef_quadratic {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∫ t : Euc d, Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp))) =
      Real.pi ^ ((d : ℝ) / 2) / Real.sqrt M.det := by
  obtain ⟨ev, iso, hev_pos, hdet, hmp, hquad⟩ := exists_measurePreserving_posDef_quadratic hM
  have h1d : ∀ i : Fin d, (∫ x : ℝ, Real.exp (-(ev i * x ^ 2))) = Real.sqrt (Real.pi / ev i) :=
    fun i ↦ by simpa [neg_mul] using integral_gaussian (ev i)
  rw [← hmp.integral_comp']
  simp_rw [hquad, ← Finset.sum_neg_distrib, Real.exp_sum]
  change (∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(ev i * x i ^ 2))
    ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i x ↦ Real.exp (-(ev i * x ^ 2)))]
  have hprod_eq : (∏ i : Fin d, ∫ x : ℝ, Real.exp (-(ev i * x ^ 2))) =
      ∏ i : Fin d, Real.sqrt (Real.pi / ev i) := by
    congr 1; ext i; exact h1d i
  rw [hprod_eq]
  have hprod_sqrt : ∏ i : Fin d, Real.sqrt (Real.pi / ev i) =
      Real.sqrt (∏ i : Fin d, (Real.pi / ev i)) := by
    symm
    exact Real.sqrt_prod Finset.univ fun i _ ↦ div_nonneg Real.pi_pos.le (hev_pos i).le
  rw [hprod_sqrt, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← hdet, Real.sqrt_div (pow_nonneg Real.pi_pos.le d), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

/-! ### 4. Theorem 19: Companion Compound Poisson LCD Bound -/

/-- Dimensional constant in Theorem 19. -/
def lcdConstant (d : ℕ) : ℝ :=
  ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
    (4 * max 1 (Real.sqrt d)) ^ d * (2 * Real.pi)⁻¹ ^ d *
      max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d)

private lemma posDef_smul_weightGramMatrix {d n : ℕ} (a : Fin n → Euc d)
    (hdet : 0 < (weightGramMatrix a).det) {s : ℝ} (hs : 0 < s) :
    (s • weightGramMatrix a).PosDef := by
  have hA_psd : (weightGramMatrix a).PosSemidef := posSemidef_weightGramMatrix a
  have hA_herm : (weightGramMatrix a).IsHermitian := hA_psd.isHermitian
  refine ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial,
      weightGramMatrix_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, fun x hx ↦ ?_⟩
  have hsmul : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (s • weightGramMatrix a) i j * xj) =
      s * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * weightGramMatrix a i j * xj) := by
    simp only [Matrix.smul_apply, smul_eq_mul, star_trivial, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsmul]
  refine mul_pos hs ?_
  let ba : OrthonormalBasis (Fin d) ℝ (Euc d) := hA_herm.eigenvectorBasis
  let eva : Fin d → ℝ := hA_herm.eigenvalues
  have heva_pos : ∀ i : Fin d, 0 < eva i := by
    intro i
    have heig : eva i = ⇑(ba i) ⬝ᵥ (weightGramMatrix a *ᵥ ⇑(ba i)) := by
      simpa [eva, ba] using hA_herm.eigenvalues_eq i
    have hnn : 0 ≤ eva i := by
      rw [heig]
      let xi : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm ⇑(ba i)
      have hpos := hA_psd.2 xi
      have hsum_eq : (xi.sum fun r xr ↦ xi.sum fun c xc ↦ star xr * weightGramMatrix a r c * xc) =
          ⇑(ba i) ⬝ᵥ (weightGramMatrix a *ᵥ ⇑(ba i)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [xi, Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial,
          Finsupp.sum_fintype, mul_zero, implies_true, dotProduct, Matrix.mulVec,
          Finset.mul_sum, mul_assoc]
      rwa [← hsum_eq]
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hdet0 : (weightGramMatrix a).det = 0 := by
      rw [hA_herm.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
    linarith
  let v : Euc d := WithLp.toLp 2 ⇑x
  let c : Fin d → ℝ := (ba.repr v).ofLp
  have hv_decomp : v = ∑ i : Fin d, c i • ba i := by
    apply ba.repr.injective
    rw [map_sum]; ext j; simp [c, ba.repr_self, Pi.single_apply]
  have hq_eq : (x.sum fun r xr ↦ x.sum fun s xs ↦ star xr * weightGramMatrix a r s * xs) =
      ∑ i : Fin d, eva i * (c i) ^ 2 := by
    have hsum_v : (x.sum fun r xr ↦ x.sum fun s xs ↦ star xr * weightGramMatrix a r s * xs) =
        v.ofLp ⬝ᵥ (weightGramMatrix a *ᵥ v.ofLp) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [v, star_trivial, Finsupp.sum_fintype,
        mul_zero, implies_true, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hmul : weightGramMatrix a *ᵥ v.ofLp = (∑ i : Fin d, (eva i * c i) • ba i).ofLp := by
      rw [hv_decomp, ofLp_sum, Matrix.mulVec_sum]
      have hterm : ∀ i : Fin d,
          weightGramMatrix a *ᵥ (c i • ba i).ofLp = ((eva i * c i) • ba i).ofLp := fun i ↦ by
        change weightGramMatrix a *ᵥ (c i • (ba i).ofLp) = ((eva i * c i) • ba i).ofLp
        rw [Matrix.mulVec_smul, hA_herm.mulVec_eigenvectorBasis i]
        ext j; change c i * (eva i * (ba i).ofLp j) = (eva i * c i) * (ba i).ofLp j; ring
      simp_rw [hterm]
      exact (ofLp_sum Finset.univ _).symm
    rw [hsum_v, hmul]
    have hcomm : v.ofLp ⬝ᵥ (∑ j : Fin d, (eva j * c j) • ba j).ofLp =
        inner ℝ v (∑ j : Fin d, (eva j * c j) • ba j) := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, hv_decomp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ba.orthonormal.1 i, one_pow, mul_one]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right,
        ba.orthonormal.2 hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hq_eq]
  have hc_ne : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hx; ext j
    have hv0 : v = 0 := by rw [hv_decomp]; simp [hall]
    exact congr_fun (congr_arg WithLp.ofLp hv0) j
  obtain ⟨i₀, hi₀⟩ := hc_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (heva_pos i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (heva_pos i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma volume_real_closedBall_le_cube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.closedBall (0 : Euc d) R) ≤ (2 * R) ^ d := by
  let Qbox : Set (Euc d) := {t : Euc d | ∀ j, t j ∈ Set.Icc (-R) R}
  have hB_sub_Q : Metric.closedBall (0 : Euc d) R ⊆ Qbox := fun t ht j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t j).trans ht)
  have hvol_Q : volume.real Qbox = (2 * R) ^ d := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin d)
    have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R) = Qbox := by
      ext t; simp only [Set.mem_preimage, Qbox, Set.mem_univ_pi]; rfl
    have hbox_le : -R ≤ R := by linarith
    rw [measureReal_def, ← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    change ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R)).toReal = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, Real.volume_real_Icc_of_le hbox_le]
    congr 1; ring
  exact (measureReal_mono hB_sub_Q (by
    rw [measureReal_def] at hvol_Q
    by_contra htop
    rw [htop, ENNReal.toReal_top] at hvol_Q
    linarith [pow_pos (show 0 < 2 * R by positivity) d])).trans_eq hvol_Q

/-- **Theorem 19** (`main.tex:1148-1161`, proof `main.tex:1195-1233`):
let $\alpha, b, D > 0$ and $0 < \gamma < 1$. Assume that `lcdCondition a α γ D` holds and
$0 < \det \mathbb{A}$ (so $\mathbb{A}$ is positive definite). Then
$$Q(H^b, 1/D) \le C_{\mathrm{LCD}}(d)\,\biggl(\Bigl(\frac{1}{\gamma D \sqrt{b}}\Bigr)^d
\frac{1}{\sqrt{\det \mathbb{A}}} + \exp(-4 b \alpha^2)\biggr).$$ -/
theorem theorem19_companion_lcd_bound {d n : ℕ} (a : Fin n → Euc d) {α γ D : ℝ} (b : ℝ≥0)
    (hα : 0 < α) (hb : 0 < (b : ℝ)) (hD : 0 < D) (hγ : 0 < γ)
    (hlcd : lcdCondition a α γ D) (hdet : 0 < (weightGramMatrix a).det) :
    concFunc (companionInfDivLaw a b) (1 / D) ≤
      lcdConstant d *
        ((1 / (γ * D * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
          Real.exp (-4 * (b : ℝ) * α ^ 2)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hesseen := concFunc_le_integral_charFun_euclidean_scale (companionInfDivLaw a b)
    h2pi (one_div_pos.mpr hD)
  have hscale_div : (1 / D) / (2 * Real.pi) = (2 * Real.pi * D)⁻¹ := by
    field_simp [hD.ne', h2pi.ne']
  have hrad_div : (2 * Real.pi) / (1 / D) = 2 * Real.pi * D := by
    field_simp [hD.ne']
  rw [hscale_div, hrad_div] at hesseen
  let B : Set (Euc d) := Metric.closedBall (0 : Euc d) (2 * Real.pi * D)
  have hB_comp : IsCompact B := isCompact_closedBall 0 (2 * Real.pi * D)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    ((b : ℝ) * γ ^ 2 / Real.pi ^ 2) • weightGramMatrix a
  have hM_pd : M.PosDef :=
    posDef_smul_weightGramMatrix a hdet (by positivity)
  have hpt : ∀ t ∈ B, ‖charFun (companionInfDivLaw a b) t‖ ≤
      Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp))) + Real.exp (-4 * (b : ℝ) * α ^ 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    let u : Euc d := (2 * Real.pi)⁻¹ • t
    have hu_norm : ‖u‖ ≤ D := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h2pi).le]
      calc (2 * Real.pi)⁻¹ * ‖t‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * D) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = D := by field_simp [h2pi.ne']
    have hdist_ge : min (γ * ‖tDotA u a‖) α ≤ distToIntLattice (tDotA u a) := by
      rw [distToIntLattice_eq_round]
      rw [lcdCondition_def] at hlcd
      simpa [tDotA_apply] using hlcd (fun k ↦ round (tDotA u a k)) u hu_norm
    have hmin_nn : 0 ≤ min (γ * ‖tDotA u a‖) α := le_min (by positivity) hα.le
    have hsq_ge : (min (γ * ‖tDotA u a‖) α) ^ 2 ≤ (distToIntLattice (tDotA u a)) ^ 2 :=
      pow_le_pow_left₀ hmin_nn hdist_ge 2
    have hcf : ‖charFun (companionInfDivLaw a b) t‖ ≤
        Real.exp (-4 * (b : ℝ) * (distToIntLattice (tDotA u a)) ^ 2) :=
      norm_charFun_companion_le_exp_dist a b t
    have hexp1 : Real.exp (-4 * (b : ℝ) * (distToIntLattice (tDotA u a)) ^ 2) ≤
        Real.exp (-4 * (b : ℝ) * (min (γ * ‖tDotA u a‖) α) ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hquad_eq : t.ofLp ⬝ᵥ (M *ᵥ t.ofLp) = 4 * (b : ℝ) * (γ * ‖tDotA u a‖) ^ 2 := by
      have hu_dot : ‖tDotA u a‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖tDotA t a‖ ^ 2 := by
        dsimp only [u]
        rw [norm_sq_tDotA, norm_sq_tDotA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left]
        ring
      dsimp only [M]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_weightGramMatrix_mulVec, mul_pow, hu_dot]
      field_simp [Real.pi_pos.ne']
      ring
    refine hcf.trans (hexp1.trans ?_)
    rcases le_total (γ * ‖tDotA u a‖) α with hle | hge
    · have hneg : -4 * (b : ℝ) * (γ * ‖tDotA u a‖) ^ 2 = -(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)) := by
        linarith [hquad_eq]
      rw [min_eq_left hle, hneg]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right hge]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hM_int : Integrable (fun t : Euc d ↦ Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) volume :=
    integrable_exp_neg_posDef_quadratic hM_pd
  have hcf_cont : Continuous fun t : Euc d ↦ ‖charFun (companionInfDivLaw a b) t‖ := by
    have heq : (fun t : Euc d ↦ ‖charFun (companionInfDivLaw a b) t‖) =
        fun t : Euc d ↦
          Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k)))) := by
      ext t
      rw [charFun_companionInfDivLaw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [heq]
    have hsum_cont : Continuous fun t : Euc d ↦
        ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k))) := by
      suffices ∀ s : Finset (Fin n), Continuous fun t : Euc d ↦
          ∑ k ∈ s, (1 - Real.cos (inner ℝ t (a k))) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons k s hk ih =>
        simp_rw [Finset.sum_cons]
        exact (continuous_const.sub
          (Real.continuous_cos.comp (continuous_id.inner continuous_const))).add ih
    exact Real.continuous_exp.comp (continuous_const.mul hsum_cont)
  have hcf_int : IntegrableOn (fun t : Euc d ↦ ‖charFun (companionInfDivLaw a b) t‖) B volume :=
    hcf_cont.continuousOn.integrableOn_compact hB_comp
  have hrhs_int : IntegrableOn (fun t : Euc d ↦
      Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp))) + Real.exp (-4 * (b : ℝ) * α ^ 2)) B volume :=
    hM_int.integrableOn.add (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
  have hint_le : ∫ t in B, ‖charFun (companionInfDivLaw a b) t‖ ≤
      (∫ t : Euc d, Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) +
        (volume.real B) * Real.exp (-4 * (b : ℝ) * α ^ 2) := by
    calc ∫ t in B, ‖charFun (companionInfDivLaw a b) t‖
        ≤ ∫ t in B, (Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp))) +
            Real.exp (-4 * (b : ℝ) * α ^ 2)) :=
          setIntegral_mono_on hcf_int hrhs_int Metric.isClosed_closedBall.measurableSet hpt
      _ = (∫ t in B, Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) +
            (∫ _t in B, Real.exp (-4 * (b : ℝ) * α ^ 2)) :=
          integral_add hM_int.integrableOn
            (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
      _ ≤ (∫ t : Euc d, Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) +
            (volume.real B) * Real.exp (-4 * (b : ℝ) * α ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]
          refine add_le_add_left ?_ _
          exact setIntegral_le_integral hM_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hvol_B : volume.real B ≤ (4 * Real.pi * D) ^ d := by
    refine (volume_real_closedBall_le_cube (mul_pos h2pi hD)).trans_eq ?_
    congr 1; ring
  have hgauss := integral_exp_neg_posDef_quadratic hM_pd
  have hdet_M : M.det = ((b : ℝ) * γ ^ 2 / Real.pi ^ 2) ^ d * (weightGramMatrix a).det := by
    dsimp only [M]
    rw [Matrix.det_smul, Fintype.card_fin]
  have hgauss_simp : Real.pi ^ ((d : ℝ) / 2) / Real.sqrt M.det =
      Real.pi ^ ((3 * (d : ℝ)) / 2) *
        ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) := by
    rw [hdet_M, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (((b : ℝ) * γ ^ 2 / Real.pi ^ 2) ^ d),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hpow_base : ((b : ℝ) * γ ^ 2 / Real.pi ^ 2) ^ ((d : ℝ) * (1 / 2)) =
        (Real.sqrt (b : ℝ) * γ / Real.pi) ^ d := by
      have hsq_eq : (b : ℝ) * γ ^ 2 / Real.pi ^ 2 = (Real.sqrt (b : ℝ) * γ / Real.pi) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hb.le]
      have hexp2 : (2 : ℝ) * ((d : ℝ) * (1 / 2)) = (d : ℝ) := by ring
      rw [hsq_eq, ← Real.rpow_natCast (Real.sqrt (b : ℝ) * γ / Real.pi) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, hexp2, Real.rpow_natCast]
    rw [hpow_base]
    have hpi_split : Real.pi ^ ((3 * (d : ℝ)) / 2) =
        Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ d := by
      rw [← Real.rpow_natCast Real.pi d, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    rw [hpi_split, div_pow, mul_pow, one_div, inv_pow, mul_pow]
    have hne1 : (Real.sqrt (b : ℝ)) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr hb).ne'
    have hne2 : γ ^ d ≠ 0 := pow_ne_zero d hγ.ne'
    have hne3 : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_pos.ne'
    have hne4 : Real.sqrt (weightGramMatrix a).det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
    field_simp [hne1, hne2, hne3, hne4]
  have hD_factor : ((2 * Real.pi * D)⁻¹) ^ d *
      (Real.pi ^ ((3 * (d : ℝ)) / 2) *
        ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
        (4 * Real.pi * D) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2)) ≤
      (2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) *
        ((1 / (γ * D * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
          Real.exp (-4 * (b : ℝ) * α ^ 2)) := by
    have hterm1 : ((2 * Real.pi * D)⁻¹) ^ d *
        (Real.pi ^ ((3 * (d : ℝ)) / 2) *
          ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹)) =
        (2 * Real.pi)⁻¹ ^ d * Real.pi ^ ((3 * (d : ℝ)) / 2) *
          ((1 / (γ * D * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) := by
      have h1 : (2 * Real.pi * D)⁻¹ = (2 * Real.pi)⁻¹ * D⁻¹ := by
        rw [mul_inv_rev, mul_comm]
      have h2 : 1 / (γ * D * Real.sqrt (b : ℝ)) = D⁻¹ * (1 / (γ * Real.sqrt (b : ℝ))) := by
        field_simp [hD.ne', hγ.ne', (Real.sqrt_pos.mpr hb).ne']
      rw [h1, h2, mul_pow, mul_pow]
      ring
    have hterm2 : ((2 * Real.pi * D)⁻¹) ^ d * ((4 * Real.pi * D) ^ d *
        Real.exp (-4 * (b : ℝ) * α ^ 2)) =
        (2 * Real.pi)⁻¹ ^ d * (4 * Real.pi) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2) := by
      rw [← mul_assoc, ← mul_pow]
      have hcancel : (2 * Real.pi * D)⁻¹ * (4 * Real.pi * D) = (2 * Real.pi)⁻¹ * (4 * Real.pi) := by
        field_simp [hD.ne', Real.pi_pos.ne']
      rw [hcancel, mul_pow]
    rw [mul_add, hterm1, hterm2, mul_add]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  calc concFunc (companionInfDivLaw a b) (1 / D)
      ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
          (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
          ∫ t in B, ‖charFun (companionInfDivLaw a b) t‖ := hesseen
    _ ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
          (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
          (Real.pi ^ ((3 * (d : ℝ)) / 2) *
            ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
            (4 * Real.pi * D) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∫ t in B, ‖charFun (companionInfDivLaw a b) t‖
            ≤ (∫ t : Euc d, Real.exp (-(t.ofLp ⬝ᵥ (M *ᵥ t.ofLp)))) +
                (volume.real B) * Real.exp (-4 * (b : ℝ) * α ^ 2) := hint_le
          _ ≤ Real.pi ^ ((3 * (d : ℝ)) / 2) *
                ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                (4 * Real.pi * D) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2) := by
              rw [hgauss, hgauss_simp]
              gcongr
    _ ≤ lcdConstant d *
          ((1 / (γ * D * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
            Real.exp (-4 * (b : ℝ) * α ^ 2)) := by
        dsimp only [lcdConstant]
        calc ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
              (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
              (Real.pi ^ ((3 * (d : ℝ)) / 2) *
                ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                (4 * Real.pi * D) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2))
            = (((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
                (4 * max 1 (Real.sqrt d)) ^ d) *
                (((2 * Real.pi * D)⁻¹) ^ d *
                  (Real.pi ^ ((3 * (d : ℝ)) / 2) *
                    ((1 / (γ * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                    (4 * Real.pi * D) ^ d * Real.exp (-4 * (b : ℝ) * α ^ 2))) := by ring
          _ ≤ (((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
                (4 * max 1 (Real.sqrt d)) ^ d) *
                ((2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) *
                  ((1 / (γ * D * Real.sqrt (b : ℝ))) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
                    Real.exp (-4 * (b : ℝ) * α ^ 2))) :=
              mul_le_mul_of_nonneg_left hD_factor (by positivity)
          _ = _ := by ring

/-! ### 5. Theorems 20 & 21 and Truncated Moment Comparison -/

/-- **Theorem 20** (`main.tex:1239-1244`):
under the hypotheses of Theorem 19, for any probability measure $\mu$ on $\mathbb{R}$ and any
$\tau > 0$ such that $\lambda = \lambda_d(\tau D) > 0$,
$$Q(F_a, \tau) \le C_d\,\frac{1}{\lambda_d(\tau D)}
\biggl(\Bigl(\frac{1}{\gamma D \sqrt{\lambda_d(\tau D)}}\Bigr)^d \frac{1}{\sqrt{\det \mathbb{A}}}
+ \exp\bigl(-4 \lambda_d(\tau D) \alpha^2\bigr)\biggr).$$ -/
theorem theorem20_lcd_lambda_bound {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {α γ D τ : ℝ}
    (hα : 0 < α) (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ)
    (hlcd : lcdCondition a α γ D) (hdet : 0 < (weightGramMatrix a).det)
    (hlam : 0 < symmLambda d (symmLaw μ) (τ * D)) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d *
          (symmLambda d (symmLaw μ) (τ * D))⁻¹ *
            ((1 / (γ * D * Real.sqrt (symmLambda d (symmLaw μ) (τ * D)))) ^ d *
              (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-4 * symmLambda d (symmLaw μ) (τ * D) * α ^ 2)) := by
  have hdiv : τ / (1 / D) = τ * D := by field_simp [hD.ne']
  have hred := concFunc_weightedSumLaw_le_companion_lambda μ a (one_div_pos.mpr hD) hτ
    (by rwa [hdiv])
  simp_rw [hdiv] at hred
  let bl : ℝ≥0 := ⟨symmLambda d (symmLaw μ) (τ * D), hlam.le⟩
  have ht19 := theorem19_companion_lcd_bound a bl hα hlam hD hγ hlcd hdet
  calc concFunc (weightedSumLaw μ a) τ
      ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ * D))⁻¹ *
          concFunc (companionInfDivLaw a bl) (1 / D) := hred
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ * D))⁻¹ *
          (lcdConstant d *
            ((1 / (γ * D * Real.sqrt (symmLambda d (symmLaw μ) (τ * D)))) ^ d *
              (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-4 * symmLambda d (symmLaw μ) (τ * D) * α ^ 2))) :=
        mul_le_mul_of_nonneg_left ht19 (by positivity)
    _ = _ := by ring

/-- **Theorem 21** (`main.tex:1250-1255`):
under the hypotheses of Theorem 19, for any probability measure $\mu$ on $\mathbb{R}$ and any
$\tau > 0$ such that $p(\tau D) > 0$,
$$Q(F_a, \tau) \le C_d\,\biggl(\Bigl(\frac{1}{\gamma D \sqrt{p(\tau D)}}\Bigr)^d
\frac{1}{\sqrt{\det \mathbb{A}}} + \exp\bigl(-4 p(\tau D) \alpha^2\bigr)\biggr).$$ -/
theorem theorem21_lcd_tail_bound {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {α γ D τ : ℝ}
    (hα : 0 < α) (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ)
    (hlcd : lcdCondition a α γ D) (hdet : 0 < (weightGramMatrix a).det)
    (hp : 0 < symmTailProb (symmLaw μ) (τ * D)) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d *
          ((1 / (γ * D * Real.sqrt (symmTailProb (symmLaw μ) (τ * D)))) ^ d *
            (Real.sqrt (weightGramMatrix a).det)⁻¹ +
            Real.exp (-4 * symmTailProb (symmLaw μ) (τ * D) * α ^ 2)) := by
  have hdiv : τ / (1 / D) = τ * D := by field_simp [hD.ne']
  have hred := concFunc_weightedSumLaw_le_companion_tail μ a (one_div_pos.mpr hD) hτ
  simp_rw [hdiv] at hred
  let bp : ℝ≥0 := ⟨symmTailProb (symmLaw μ) (τ * D), hp.le⟩
  have ht19 := theorem19_companion_lcd_bound a bp hα hp hD hγ hlcd hdet
  calc concFunc (weightedSumLaw μ a) τ
      ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          concFunc (companionInfDivLaw a bp) (1 / D) := hred
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (lcdConstant d *
            ((1 / (γ * D * Real.sqrt (symmTailProb (symmLaw μ) (τ * D)))) ^ d *
              (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-4 * symmTailProb (symmLaw μ) (τ * D) * α ^ 2))) :=
        mul_le_mul_of_nonneg_left ht19 (by positivity)
    _ = _ := by ring

/-- Truncated second moment comparison (`main.tex:1275`):
$p(\tau D) \le M(\tau D)$ for $\tau, D > 0$. -/
theorem symmTruncMoment_ge_symmTailProb (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    symmTailProb (symmLaw μ) (τ * D) ≤ symmTruncMoment (symmLaw μ) (τ * D) :=
  symmTailProb_le_symmTruncMoment (symmLaw μ) (mul_pos hτ hD)

/-! ### 6. Theorem 22: Eliseeva's Truncated-Moment LCD Bound -/

private lemma norm_charFun_weightedSumLaw_le_lcd {d n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → Euc d) (s : Euc d) :
    ‖charFun (weightedSumLaw μ a) s‖ ≤
      Real.exp (-(1 / 2 : ℝ) *
        ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • s) (a k)))) ∂(symmLaw μ)) := by
  rw [charFun_weightedSumLaw, norm_prod]
  have hterm : ∀ k : Fin n, ‖charFun μ (inner ℝ (a k) s)‖ ≤
      Real.exp (-(1 / 2 : ℝ) * ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ)) := by
    intro k
    have hsq : ‖charFun μ (inner ℝ (a k) s)‖ ^ 2 =
        ∫ z : ℝ, Real.cos (inner ℝ (a k) s * z) ∂(symmLaw μ) := by
      have h1 := charFun_symmLaw μ (inner ℝ (a k) s)
      have h2 := charFun_symmLaw_eq_integral_cos μ (inner ℝ (a k) s)
      exact_mod_cast h1.symm.trans h2
    have hcos_eq : ∫ z : ℝ, Real.cos (inner ℝ (a k) s * z) ∂(symmLaw μ) =
        1 - ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ) := by
      have hint_cos : Integrable (fun z : ℝ ↦ Real.cos (inner ℝ (z • s) (a k))) (symmLaw μ) :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul]
      have hcongr : ∫ z : ℝ, Real.cos (inner ℝ (a k) s * z) ∂(symmLaw μ) =
          ∫ z : ℝ, Real.cos (inner ℝ (z • s) (a k)) ∂(symmLaw μ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [real_inner_smul_left, real_inner_comm s (a k), mul_comm]
      linarith
    have hexp_sq : ‖charFun μ (inner ℝ (a k) s)‖ ^ 2 ≤
        Real.exp (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ)) := by
      rw [hsq, hcos_eq]
      linarith [Real.add_one_le_exp (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ))]
    have hsqrt := Real.sqrt_le_sqrt hexp_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at hsqrt
    exact hsqrt.trans_eq (by congr 1; ring)
  calc ∏ k : Fin n, ‖charFun μ (inner ℝ (a k) s)‖
      ≤ ∏ k : Fin n, Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hterm k
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∑ k : Fin n, ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • s) (a k))) ∂(symmLaw μ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • s) (a k)))) ∂(symmLaw μ)) := by
        congr 2
        refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
        exact (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (inner ℝ (z • s) (a k))])]
          linarith [Real.neg_one_le_cos (inner ℝ (z • s) (a k))])

private lemma setIntegral_closedBall_smul_lcd {d : ℕ} {s r : ℝ} (hs : 0 < s) (f : Euc d → ℝ) :
    ∫ t in Metric.closedBall (0 : Euc d) r, f (s • t) =
      (s⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) (s * r), f u := by
  have h1 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Euc d))
    ((Metric.closedBall (0 : Euc d) (s * r)).indicator f) s
  simp only [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hs, smul_eq_mul] at h1
  have hind_eq : (fun x : Euc d ↦
      (Metric.closedBall (0 : Euc d) (s * r)).indicator f (s • x)) =
      (Metric.closedBall (0 : Euc d) r).indicator (fun x ↦ f (s • x)) := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) r
    · have hsx : s • x ∈ Metric.closedBall (0 : Euc d) (s * r) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        exact mul_le_mul_of_nonneg_left hx hs.le
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hsx]
    · have hsx : s • x ∉ Metric.closedBall (0 : Euc d) (s * r) := by
        intro h
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le] at h
        exact hx (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact le_of_mul_le_mul_left h hs))
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hsx]
  rw [hind_eq, integral_indicator Metric.isClosed_closedBall.measurableSet,
    integral_indicator Metric.isClosed_closedBall.measurableSet] at h1
  rwa [inv_pow]

/-- Dimensional constant in Theorem 22. -/
def eliseevaConstant (d : ℕ) : ℝ :=
  (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
    (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d * (Real.sqrt 2) ^ d

/-- **Theorem 22** (`main.tex:1267-1272`, Eliseeva 2013):
under the hypotheses of Theorem 19, for any probability measure $\mu$ on $\mathbb{R}$ and any
$\tau > 0$ such that $M(\tau D) > 0$,
$$Q(F_a, \tau) \le C_d\,\biggl(\Bigl(\frac{1}{\gamma D \sqrt{M(\tau D)}}\Bigr)^d
\frac{1}{\sqrt{\det \mathbb{A}}} + \exp\bigl(-2 M(\tau D) \alpha^2\bigr)\biggr).$$ -/
theorem theorem22_eliseeva_truncMoment_lcd_bound {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {α γ D τ : ℝ}
    (hα : 0 < α) (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ)
    (hlcd : lcdCondition a α γ D) (hdet : 0 < (weightGramMatrix a).det)
    (hM : 0 < symmTruncMoment (symmLaw μ) (τ * D)) :
    concFunc (weightedSumLaw μ a) τ ≤
      eliseevaConstant d *
        ((1 / (γ * D * Real.sqrt (symmTruncMoment (symmLaw μ) (τ * D)))) ^ d *
          (Real.sqrt (weightGramMatrix a).det)⁻¹ +
          Real.exp (-2 * symmTruncMoment (symmLaw μ) (τ * D) * α ^ 2)) := by
  let G : Measure ℝ := symmLaw μ
  set u₀ : ℝ := τ * D
  have hu₀ : 0 < u₀ := mul_pos hτ hD
  set M₀ : ℝ := symmTruncMoment G u₀
  set p₀ : ℝ := symmTailProb G u₀
  let Sle : Set ℝ := {z : ℝ | |z| ≤ u₀}
  let Sgt : Set ℝ := {z : ℝ | u₀ < |z|}
  have hSle_meas : MeasurableSet Sle := measurableSet_le continuous_abs.measurable measurable_const
  have hSgt_meas : MeasurableSet Sgt := measurableSet_lt measurable_const continuous_abs.measurable
  have hsplit_fn : (fun z : ℝ ↦ min (z ^ 2 / u₀ ^ 2) 1) =
      fun z : ℝ ↦ Sle.indicator (fun x ↦ x ^ 2 / u₀ ^ 2) z + Sgt.indicator (1 : ℝ → ℝ) z := by
    ext z
    by_cases hz : |z| ≤ u₀
    · have hnot : ¬ u₀ < |z| := not_lt.mpr hz
      have hsq : z ^ 2 / u₀ ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hu₀), ← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg z) hz 2
      simp [Sle, Sgt, hz, hnot, min_eq_left hsq]
    · have hgt : u₀ < |z| := lt_of_not_ge hz
      have hsq : 1 ≤ z ^ 2 / u₀ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hu₀), ← sq_abs z]
        exact pow_le_pow_left₀ hu₀.le hgt.le 2
      simp [Sle, Sgt, hz, hgt, min_eq_right hsq]
  have hint_Sle : Integrable (Sle.indicator fun x : ℝ ↦ x ^ 2 / u₀ ^ 2) G := by
    refine (integrable_const (1 : ℝ)).mono'
      (((continuous_pow 2).measurable.div_const (u₀ ^ 2)).indicator hSle_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Sle
    · have hz' : |z| ≤ u₀ := hz
      rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity),
        div_le_one (sq_pos_of_pos hu₀), ← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) hz' 2
    · simp [Set.indicator_of_notMem hz]
  have hint_Sgt : Integrable (Sgt.indicator (1 : ℝ → ℝ)) G :=
    (integrable_const (1 : ℝ)).indicator hSgt_meas
  set M₁ : ℝ := ∫ z : ℝ, Sle.indicator (fun x ↦ x ^ 2 / u₀ ^ 2) z ∂G
  have hM₀_eq : M₀ = M₁ + p₀ := by
    change symmTruncMoment G u₀ = _
    rw [symmTruncMoment_def, hsplit_fn, integral_add hint_Sle hint_Sgt,
      integral_indicator_one hSgt_meas]
    rfl
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rcases le_or_gt (M₀ / 2) p₀ with hp_half | hp_lt
  · -- Case 1: Tail probability dominates `M₀ / 2` -> apply Theorem 21 directly
    have hp_pos : 0 < p₀ := by linarith
    have ht21 := theorem21_lcd_tail_bound μ a hα hD hγ hτ hlcd hdet hp_pos
    have hsqrt_le : Real.sqrt (M₀ / 2) ≤ Real.sqrt p₀ := Real.sqrt_le_sqrt hp_half
    have hterm1 : (1 / (γ * D * Real.sqrt p₀)) ^ d ≤
        (Real.sqrt 2) ^ d * (1 / (γ * D * Real.sqrt M₀)) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [Real.sqrt_div hM.le 2] at hsqrt_le
      have h1 : 1 / (γ * D * Real.sqrt p₀) ≤ 1 / (γ * D * (Real.sqrt M₀ / Real.sqrt 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
      refine h1.trans_eq ?_
      have hsqrtM_ne : Real.sqrt M₀ ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hγ.ne', hD.ne', hsqrtM_ne, hsqrt2_ne]
    have hterm2 : Real.exp (-4 * p₀ * α ^ 2) ≤
        (Real.sqrt 2) ^ d * Real.exp (-2 * M₀ * α ^ 2) := by
      have hexp : Real.exp (-4 * p₀ * α ^ 2) ≤ Real.exp (-2 * M₀ * α ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hsqrt2_ge1))
    refine ht21.trans ?_
    dsimp only [eliseevaConstant, u₀, M₀, p₀, G]
    have hpre_nn : 0 ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d := by
      dsimp only [lcdConstant]; positivity
    calc (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
            (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d *
            ((1 / (γ * D * Real.sqrt p₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-4 * p₀ * α ^ 2))
        ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
            (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * lcdConstant d *
            ((Real.sqrt 2) ^ d * (1 / (γ * D * Real.sqrt M₀)) ^ d *
              (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              (Real.sqrt 2) ^ d * Real.exp (-2 * M₀ * α ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hterm2) hpre_nn
          exact mul_le_mul_of_nonneg_right hterm1 (by positivity)
      _ = _ := by ring
  · -- Case 2: Truncated small-jump integral `M₁ ≥ M₀ / 2` -> Fourier-LCD Gaussian bound
    have hM₁_half : M₀ / 2 ≤ M₁ := by linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hesseen := concFunc_le_integral_charFun_euclidean_scale (weightedSumLaw μ a) h2pi hτ
    let B : Set (Euc d) := Metric.closedBall (0 : Euc d) (2 * Real.pi * D)
    have hB_comp : IsCompact B := isCompact_closedBall 0 (2 * Real.pi * D)
    have hsmul_rad : u₀⁻¹ * (2 * Real.pi * D) = 2 * Real.pi / τ := by
      dsimp only [u₀]; field_simp [hτ.ne', hD.ne']
    have hchg := setIntegral_closedBall_smul_lcd (d := d) (s := u₀⁻¹) (r := 2 * Real.pi * D)
      (inv_pos.mpr hu₀) (fun s : Euc d ↦ ‖charFun (weightedSumLaw μ a) s‖)
    rw [hsmul_rad, inv_inv] at hchg
    have hrad_factor : (τ / (2 * Real.pi)) ^ d * (u₀ ^ d)⁻¹ = ((2 * Real.pi * D)⁻¹) ^ d := by
      rw [← inv_pow, ← mul_pow]
      congr 1
      dsimp only [u₀]
      field_simp [hτ.ne', hD.ne', h2pi.ne']
    have hesseen_B : concFunc (weightedSumLaw μ a) τ ≤
        ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
          (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
          ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ := by
      have hdiv_chg : ∫ s in Metric.closedBall (0 : Euc d) (2 * Real.pi / τ),
            ‖charFun (weightedSumLaw μ a) s‖ =
          (u₀ ^ d)⁻¹ * ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ := by
        have hpos_pow : 0 < u₀ ^ d := pow_pos hu₀ d
        exact (eq_inv_mul_iff_mul_eq₀ hpos_pow.ne').mpr hchg.symm
      rw [hdiv_chg] at hesseen
      refine hesseen.trans_eq ?_
      calc ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
              (4 * max 1 (Real.sqrt d)) ^ d * (τ / (2 * Real.pi)) ^ d *
              ((u₀ ^ d)⁻¹ * ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖)
          = ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
              (4 * max 1 (Real.sqrt d)) ^ d * ((τ / (2 * Real.pi)) ^ d * (u₀ ^ d)⁻¹) *
              ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ := by ring
        _ = _ := by rw [hrad_factor]
    set beff : ℝ := M₀ / 2
    have hbeff : 0 < beff := half_pos hM
    let Mmat : Matrix (Fin d) (Fin d) ℝ :=
      (beff * γ ^ 2 / Real.pi ^ 2) • weightGramMatrix a
    have hpt_B : ∀ t ∈ B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ ≤
        Real.exp (-4 * beff *
          (min (γ * ‖tDotA ((2 * Real.pi)⁻¹ • t) a‖) α) ^ 2) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      let u : Euc d := (2 * Real.pi)⁻¹ • t
      have hu_norm : ‖u‖ ≤ D := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h2pi).le]
        calc (2 * Real.pi)⁻¹ * ‖t‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * D) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = D := by field_simp [h2pi.ne']
      have hcf := norm_charFun_weightedSumLaw_le_lcd μ a (u₀⁻¹ • t)
      refine hcf.trans (Real.exp_le_exp.mpr ?_)
      have hpt_z : ∀ z : ℝ,
          8 * (min (γ * ‖tDotA u a‖) α) ^ 2 *
              Sle.indicator (fun x ↦ x ^ 2 / u₀ ^ 2) z ≤
            ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • (u₀⁻¹ • t)) (a k))) := by
        intro z
        by_cases hz : z ∈ Sle
        · have hz' : |z| ≤ u₀ := hz
          rw [Set.indicator_of_mem hz]
          let v : Euc d := (z / u₀) • u
          have hz_div_le1 : |z / u₀| ≤ 1 := by
            rw [abs_div, abs_of_pos hu₀]
            exact (div_le_one hu₀).mpr hz'
          have hv_norm : ‖v‖ ≤ D := by
            dsimp only [v]
            rw [norm_smul, Real.norm_eq_abs]
            calc |z / u₀| * ‖u‖ ≤ 1 * D :=
                  mul_le_mul hz_div_le1 hu_norm (norm_nonneg _) zero_le_one
              _ = D := one_mul D
          have hlcd_v : min (γ * ‖tDotA v a‖) α ≤ distToIntLattice (tDotA v a) := by
            rw [distToIntLattice_eq_round]
            rw [lcdCondition_def] at hlcd
            simpa [tDotA_apply] using hlcd (fun k ↦ round (tDotA v a k)) v hv_norm
          have hv_dot_norm : ‖tDotA v a‖ = (|z| / u₀) * ‖tDotA u a‖ := by
            have hv_dot : tDotA v a = (z / u₀) • tDotA u a := by
              ext k; simp [v, tDotA_apply, real_inner_smul_left]
            rw [hv_dot, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu₀]
          have hmin_scale : (|z| / u₀) * min (γ * ‖tDotA u a‖) α ≤
              min (γ * ‖tDotA v a‖) α := by
            rw [hv_dot_norm]
            have h1 : |z| / u₀ ≤ 1 := by
              simpa [abs_div, abs_of_pos hu₀] using hz_div_le1
            refine le_min ?_ ?_
            · calc (|z| / u₀) * min (γ * ‖tDotA u a‖) α
                  ≤ (|z| / u₀) * (γ * ‖tDotA u a‖) :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
                _ = γ * ((|z| / u₀) * ‖tDotA u a‖) := by ring
            · calc (|z| / u₀) * min (γ * ‖tDotA u a‖) α
                  ≤ 1 * α := mul_le_mul h1 (min_le_right _ _)
                    (le_min (by positivity) hα.le) zero_le_one
                _ = α := one_mul α
          have hsq_min : (z ^ 2 / u₀ ^ 2) * (min (γ * ‖tDotA u a‖) α) ^ 2 ≤
              (distToIntLattice (tDotA v a)) ^ 2 := by
            have hnn : 0 ≤ (|z| / u₀) * min (γ * ‖tDotA u a‖) α :=
              mul_nonneg (by positivity) (le_min (by positivity) hα.le)
            have hsq := pow_le_pow_left₀ hnn (hmin_scale.trans hlcd_v) 2
            have hlhs_eq : (z ^ 2 / u₀ ^ 2) * (min (γ * ‖tDotA u a‖) α) ^ 2 =
                ((|z| / u₀) * min (γ * ‖tDotA u a‖) α) ^ 2 := by
              rw [← sq_abs z]
              dsimp only [u₀]
              field_simp [hτ.ne', hD.ne']
            exact (le_of_eq hlhs_eq).trans hsq
          have hcos_sum : 8 * (distToIntLattice (tDotA v a)) ^ 2 ≤
              ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • (u₀⁻¹ • t)) (a k))) := by
            rw [sq_distToIntLattice, Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have harg : tDotA v a k = inner ℝ (z • (u₀⁻¹ • t)) (a k) / (2 * Real.pi) := by
              dsimp only [v, u]
              rw [tDotA_apply, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, real_inner_smul_left]
              field_simp [hu₀.ne', h2pi.ne']
            rw [harg]
            exact one_sub_cos_ge_eight_mul_sqDistInt _
          linarith
        · rw [Set.indicator_of_notMem hz, mul_zero]
          exact Finset.sum_nonneg fun k _ ↦ by
            linarith [Real.cos_le_one (inner ℝ (z • (u₀⁻¹ • t)) (a k))]
      have hint_rhs : Integrable
          (fun z : ℝ ↦ ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • (u₀⁻¹ • t)) (a k)))) G :=
        integrable_finsetSum Finset.univ fun k _ ↦
          (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg
              (by linarith [Real.cos_le_one (inner ℝ (z • (u₀⁻¹ • t)) (a k))])]
            linarith [Real.neg_one_le_cos (inner ℝ (z • (u₀⁻¹ • t)) (a k))])
      have hint_le := integral_mono (hint_Sle.const_mul _) hint_rhs hpt_z
      rw [integral_const_mul] at hint_le
      change 8 * (min (γ * ‖tDotA u a‖) α) ^ 2 * M₁ ≤ _ at hint_le
      have hbeff_M₁ : beff ≤ M₁ := hM₁_half
      have hmin_sq_nn : 0 ≤ (min (γ * ‖tDotA u a‖) α) ^ 2 := sq_nonneg _
      nlinarith
    -- Apply the Gaussian + constant ball bound from Theorem 19's proof structure
    have hM_pd : Mmat.PosDef :=
      posDef_smul_weightGramMatrix a hdet (by positivity)
    have hpt_split : ∀ t ∈ B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ ≤
        Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp))) + Real.exp (-2 * M₀ * α ^ 2) := by
      intro t ht
      refine (hpt_B t ht).trans ?_
      have hquad_eq : t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp) =
          4 * beff * (γ * ‖tDotA ((2 * Real.pi)⁻¹ • t) a‖) ^ 2 := by
        have hu_dot : ‖tDotA ((2 * Real.pi)⁻¹ • t) a‖ ^ 2 =
            (2 * Real.pi)⁻¹ ^ 2 * ‖tDotA t a‖ ^ 2 := by
          rw [norm_sq_tDotA, norm_sq_tDotA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_left]; ring
        dsimp only [Mmat]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_weightGramMatrix_mulVec, mul_pow, hu_dot]
        field_simp [Real.pi_pos.ne']; ring
      rcases le_total (γ * ‖tDotA ((2 * Real.pi)⁻¹ • t) a‖) α with hle | hge
      · rw [min_eq_left hle, show -4 * beff * (γ * ‖tDotA ((2 * Real.pi)⁻¹ • t) a‖) ^ 2 =
          -(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp)) by linarith [hquad_eq]]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right hge, show -4 * beff * α ^ 2 = -2 * M₀ * α ^ 2 by
          dsimp only [beff]; ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hM_int : Integrable
        (fun t : Euc d ↦ Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp)))) volume :=
      integrable_exp_neg_posDef_quadratic hM_pd
    have hcf_int : IntegrableOn
        (fun t : Euc d ↦ ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖) B volume :=
      (continuous_charFun.norm.comp
        (continuous_const_smul u₀⁻¹)).continuousOn.integrableOn_compact hB_comp
    have hrhs_int : IntegrableOn (fun t : Euc d ↦
        Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp))) + Real.exp (-2 * M₀ * α ^ 2)) B volume :=
      hM_int.integrableOn.add (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
    have hint_le : ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ ≤
        (∫ t : Euc d, Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp)))) +
          (volume.real B) * Real.exp (-2 * M₀ * α ^ 2) := by
      calc ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖
          ≤ ∫ t in B, (Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp))) +
              Real.exp (-2 * M₀ * α ^ 2)) :=
            setIntegral_mono_on hcf_int hrhs_int Metric.isClosed_closedBall.measurableSet hpt_split
        _ = (∫ t in B, Real.exp (-(t.ofLp ⬝ᵥ (Mmat *ᵥ t.ofLp)))) +
              (∫ _t in B, Real.exp (-2 * M₀ * α ^ 2)) :=
            integral_add hM_int.integrableOn
              (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
        _ ≤ _ := by
            rw [setIntegral_const, smul_eq_mul]
            exact add_le_add_left
              (setIntegral_le_integral hM_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)) _
    have hvol_B : volume.real B ≤ (4 * Real.pi * D) ^ d := by
      refine (volume_real_closedBall_le_cube (mul_pos h2pi hD)).trans_eq ?_
      congr 1; ring
    have hgauss := integral_exp_neg_posDef_quadratic hM_pd
    have hdet_M : Mmat.det = (beff * γ ^ 2 / Real.pi ^ 2) ^ d * (weightGramMatrix a).det := by
      dsimp only [Mmat]; rw [Matrix.det_smul, Fintype.card_fin]
    have hgauss_simp : Real.pi ^ ((d : ℝ) / 2) / Real.sqrt Mmat.det =
        Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
          ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) := by
      rw [hdet_M, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((beff * γ ^ 2 / Real.pi ^ 2) ^ d),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hpow_base : (beff * γ ^ 2 / Real.pi ^ 2) ^ ((d : ℝ) * (1 / 2)) =
          (Real.sqrt M₀ * γ / (Real.sqrt 2 * Real.pi)) ^ d := by
        have hsq_eq : beff * γ ^ 2 / Real.pi ^ 2 =
            (Real.sqrt M₀ * γ / (Real.sqrt 2 * Real.pi)) ^ 2 := by
          dsimp only [beff]
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt zero_le_two]
          ring
        have hexp2 : (2 : ℝ) * ((d : ℝ) * (1 / 2)) = (d : ℝ) := by ring
        rw [hsq_eq, ← Real.rpow_natCast (Real.sqrt M₀ * γ / (Real.sqrt 2 * Real.pi)) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, hexp2, Real.rpow_natCast]
      rw [hpow_base]
      have hpi_split : Real.pi ^ ((3 * (d : ℝ)) / 2) =
          Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ d := by
        rw [← Real.rpow_natCast Real.pi d, ← Real.rpow_add Real.pi_pos]
        congr 1; ring
      rw [hpi_split, div_pow, mul_pow, mul_pow, one_div, inv_pow, mul_pow]
      have hne1 : (Real.sqrt M₀) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr hM).ne'
      have hne2 : γ ^ d ≠ 0 := pow_ne_zero d hγ.ne'
      have hne3 : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_pos.ne'
      have hne4 : Real.sqrt (weightGramMatrix a).det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
      have hne5 : (Real.sqrt 2) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hne1, hne2, hne3, hne4, hne5]
    have hD_factor : ((2 * Real.pi * D)⁻¹) ^ d *
        (Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
          ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
          (4 * Real.pi * D) ^ d * Real.exp (-2 * M₀ * α ^ 2)) ≤
        (2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) *
          (Real.sqrt 2) ^ d *
          ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
            Real.exp (-2 * M₀ * α ^ 2)) := by
      have hterm1 : ((2 * Real.pi * D)⁻¹) ^ d *
          (Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
            ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹)) =
          (2 * Real.pi)⁻¹ ^ d * Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
            ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) := by
        have h1 : (2 * Real.pi * D)⁻¹ = (2 * Real.pi)⁻¹ * D⁻¹ := by rw [mul_inv_rev, mul_comm]
        have h2 : 1 / (γ * D * Real.sqrt M₀) = D⁻¹ * (1 / (γ * Real.sqrt M₀)) := by
          field_simp [hD.ne', hγ.ne', (Real.sqrt_pos.mpr hM).ne']
        rw [h1, h2, mul_pow, mul_pow]; ring
      have hterm2 : ((2 * Real.pi * D)⁻¹) ^ d * ((4 * Real.pi * D) ^ d *
          Real.exp (-2 * M₀ * α ^ 2)) =
          (2 * Real.pi)⁻¹ ^ d * (4 * Real.pi) ^ d * Real.exp (-2 * M₀ * α ^ 2) := by
        rw [← mul_assoc, ← mul_pow]
        have hcancel : (2 * Real.pi * D)⁻¹ * (4 * Real.pi * D) =
            (2 * Real.pi)⁻¹ * (4 * Real.pi) := by field_simp [hD.ne', Real.pi_pos.ne']
        rw [hcancel, mul_pow]
      rw [mul_add, hterm1, hterm2, mul_add]
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hge1 : (1 : ℝ) ≤ (Real.sqrt 2) ^ d := one_le_pow₀ hsqrt2_ge1
        calc (2 * Real.pi)⁻¹ ^ d * (4 * Real.pi) ^ d
            ≤ (2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ ≤ (2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) *
                (Real.sqrt 2) ^ d :=
              le_mul_of_one_le_right (by positivity) hge1
    have hpre_ge1 : (1 : ℝ) ≤ (4 * max 1 (Real.sqrt d)) ^ d *
        (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (4 * max 1 (Real.sqrt d)) ^ d :=
        one_le_pow₀ (by linarith [le_max_left (1 : ℝ) (Real.sqrt d)])
      have h2 : (1 : ℝ) ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d :=
        one_le_pow₀ (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast le_max_left 1 (Nat.ceil (Real.sqrt d)))
      simpa using mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity))
        h3 zero_le_one (by positivity)
    have hstep1 : concFunc (weightedSumLaw μ a) τ ≤
        lcdConstant d * (Real.sqrt 2) ^ d *
          ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
            Real.exp (-2 * M₀ * α ^ 2)) := by
      calc concFunc (weightedSumLaw μ a) τ
          ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
              (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
              ∫ t in B, ‖charFun (weightedSumLaw μ a) (u₀⁻¹ • t)‖ := hesseen_B
        _ ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
              (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
              (Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
                ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                (4 * Real.pi * D) ^ d * Real.exp (-2 * M₀ * α ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine hint_le.trans ?_
            rw [hgauss, hgauss_simp]
            gcongr
        _ ≤ lcdConstant d * (Real.sqrt 2) ^ d *
              ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
                Real.exp (-2 * M₀ * α ^ 2)) := by
            dsimp only [lcdConstant]
            calc ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
                  (4 * max 1 (Real.sqrt d)) ^ d * ((2 * Real.pi * D)⁻¹) ^ d *
                  (Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
                    ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                    (4 * Real.pi * D) ^ d * Real.exp (-2 * M₀ * α ^ 2))
                = (((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
                    (4 * max 1 (Real.sqrt d)) ^ d) *
                    (((2 * Real.pi * D)⁻¹) ^ d *
                      (Real.pi ^ ((3 * (d : ℝ)) / 2) * (Real.sqrt 2) ^ d *
                        ((1 / (γ * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹) +
                        (4 * Real.pi * D) ^ d * Real.exp (-2 * M₀ * α ^ 2))) := by ring
              _ ≤ (((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ d *
                    (4 * max 1 (Real.sqrt d)) ^ d) *
                    ((2 * Real.pi)⁻¹ ^ d * max (Real.pi ^ ((3 * (d : ℝ)) / 2)) ((4 * Real.pi) ^ d) *
                      (Real.sqrt 2) ^ d *
                      ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
                        Real.exp (-2 * M₀ * α ^ 2))) :=
                  mul_le_mul_of_nonneg_left hD_factor (by positivity)
              _ = _ := by ring
    refine hstep1.trans ?_
    dsimp only [eliseevaConstant, u₀, M₀, G]
    have hrhs_nn : 0 ≤ lcdConstant d * (Real.sqrt 2) ^ d *
        ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
          Real.exp (-2 * M₀ * α ^ 2)) := by
      dsimp only [lcdConstant]; positivity
    calc lcdConstant d * (Real.sqrt 2) ^ d *
            ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-2 * M₀ * α ^ 2))
        = 1 * (lcdConstant d * (Real.sqrt 2) ^ d *
            ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-2 * M₀ * α ^ 2))) := (one_mul _).symm
      _ ≤ ((4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
            (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d) *
          (lcdConstant d * (Real.sqrt 2) ^ d *
            ((1 / (γ * D * Real.sqrt M₀)) ^ d * (Real.sqrt (weightGramMatrix a).det)⁻¹ +
              Real.exp (-2 * M₀ * α ^ 2))) :=
          mul_le_mul_of_nonneg_right hpre_ge1 hrhs_nn
      _ = _ := by ring

/-! ### 7. Non-Degenerate Concrete Euclidean Witness -/

/-- Non-degenerate concrete witness in $\mathbb{R}^2$ (`d = 2, n = 2`) with standard orthonormal
basis weights $a_k = e_k$ and unit-rate Poisson law $e(\delta_1)$,
simultaneously satisfying `lcdCondition`, $\det \mathbb{A} = 1 > 0$, $p(\tau D) > 0$,
$\lambda_2(\tau D) > 0$, $M(\tau D) > 0$, and Theorems 20, 21, and 22. -/
theorem theorem20_orthonormal_basis_witness :
    let a : Fin 2 → Euc 2 := fun k ↦ WithLp.toLp 2 (Pi.single k (1 : ℝ))
    let μ : Measure ℝ :=
      TauCeti.Probability.compoundPoissonMeasure (1 : ℝ≥0) (Measure.dirac (1 : ℝ))
    lcdCondition a (1 / 4) (1 / 2) (1 / 4) ∧
      (weightGramMatrix a).det = 1 ∧
      0 < symmTailProb (symmLaw μ) (1 * (1 / 4)) ∧
      0 < symmLambda 2 (symmLaw μ) (1 * (1 / 4)) ∧
      0 < symmTruncMoment (symmLaw μ) (1 * (1 / 4)) ∧
      concFunc (weightedSumLaw μ a) 1 ≤
        eliseevaConstant 2 *
          ((1 / ((1 / 2) * (1 / 4) * Real.sqrt (symmTruncMoment (symmLaw μ) (1 * (1 / 4))))) ^ 2 *
            (Real.sqrt (weightGramMatrix a).det)⁻¹ +
            Real.exp (-2 * symmTruncMoment (symmLaw μ) (1 * (1 / 4)) * (1 / 4) ^ 2)) := by
  intro a μ
  have hinner_a : ∀ (t : Euc 2) (k : Fin 2), inner ℝ t (a k) = t k := by
    intro t k
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;> simp [a]
  have hlcd : lcdCondition a (1 / 4) (1 / 2) (1 / 4) := by
    rw [lcdCondition_def]
    intro m t ht
    have hdot_eq : ‖tDotA t a‖ = ‖t‖ := by
      have heq : tDotA t a = t := by ext k; rw [tDotA_apply, hinner_a]
      rw [heq]
    rw [hdot_eq]
    have hsq_ge : ‖t‖ ^ 2 ≤ ∑ k : Fin 2, (inner ℝ t (a k) - (m k : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hinner_a, Real.norm_eq_abs, sq_abs]
      have htk : |t k| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t k).trans ht
      by_cases hmk : m k = 0
      · simp [hmk]
      · have hm1 : (1 : ℝ) ≤ |(m k : ℝ)| := by exact_mod_cast Int.one_le_abs hmk
        have hdiff : |t k| ≤ |t k - (m k : ℝ)| := by
          have htri : |(m k : ℝ)| ≤ |t k| + |t k - (m k : ℝ)| := by
            calc |(m k : ℝ)| = |t k - (t k - (m k : ℝ))| := by ring_nf
              _ ≤ |t k| + |t k - (m k : ℝ)| := abs_sub _ _
          linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        simpa [sq_abs] using hsq
    calc min (1 / 2 * ‖t‖) (1 / 4)
        ≤ 1 / 2 * ‖t‖ := min_le_left _ _
      _ ≤ ‖t‖ := by linarith [norm_nonneg t]
      _ = Real.sqrt (‖t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg t)).symm
      _ ≤ Real.sqrt (∑ k : Fin 2, (inner ℝ t (a k) - (m k : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_ge
  have hgram : weightGramMatrix a = 1 := by
    ext i j
    rw [weightGramMatrix_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [a]
  have hdet : (weightGramMatrix a).det = 1 := by rw [hgram, Matrix.det_one]
  have hp_pos : 0 < symmTailProb (symmLaw μ) (1 * (1 / 4)) := by
    let G : Measure ℝ := symmLaw μ
    by_contra hp_not
    push Not at hp_not
    have hp_zero : symmTailProb G (1 * (1 / 4)) = 0 :=
      le_antisymm hp_not (by rw [symmTailProb_def]; exact measureReal_nonneg)
    rw [symmTailProb_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at hp_zero
    have hG_tail : G {z : ℝ | 1 * (1 / 4) < |z|} = 0 :=
      hp_zero.resolve_right (measure_ne_top G _)
    have hae : ∀ᵐ z ∂G, |z| ≤ 1 / 4 := by
      rw [ae_iff]
      convert hG_tail using 2
      ext z; simp only [Set.mem_ofPred_eq, not_le]; norm_num
    have hcf_μ : charFun μ Real.pi = ((Real.exp (-2) : ℝ) : ℂ) := by
      dsimp only [μ]
      rw [TauCeti.Probability.charFun_compoundPoissonMeasure]
      have hdir : charFun (Measure.dirac (1 : ℝ)) Real.pi = -1 := by
        rw [charFun_apply_real, integral_dirac' _ _ (by fun_prop)]
        simp [Complex.exp_mul_I]
      rw [hdir, Complex.ofReal_exp]
      congr 1
      norm_num
    have hcos_int : ∫ z : ℝ, Real.cos (Real.pi * z) ∂G = Real.exp (-4) := by
      have hsq : ‖charFun μ Real.pi‖ ^ 2 = ∫ z : ℝ, Real.cos (Real.pi * z) ∂G := by
        exact_mod_cast (charFun_symmLaw μ Real.pi).symm.trans
          (charFun_symmLaw_eq_integral_cos μ Real.pi)
      rw [← hsq, hcf_μ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        sq, ← Real.exp_add]
      congr 1
      norm_num
    have hcos_ge : ∀ᵐ z ∂G, Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * z) := by
      filter_upwards [hae] with z hz
      have hmul : Real.pi * |z| ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * |z|) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hmul
      have h2 : Real.cos (Real.pi * |z|) = Real.cos (Real.pi * z) := by
        rw [← Real.cos_abs (Real.pi * z), abs_mul, abs_of_pos Real.pi_pos]
      exact h1.trans_eq h2
    have hint_cos : Integrable (fun z : ℝ ↦ Real.cos (Real.pi * z)) G :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hle := integral_mono_ae (integrable_const (Real.cos (Real.pi / 4))) hint_cos hcos_ge
    rw [integral_const, probReal_univ, one_smul, hcos_int, Real.cos_pi_div_four] at hle
    have hexp_le : Real.exp (-4) ≤ 1 / 5 := by
      have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he4
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have hlam_pos : 0 < symmLambda 2 (symmLaw μ) (1 * (1 / 4)) :=
    lt_of_lt_of_le hp_pos (symmTailProb_le_symmLambda 2 (symmLaw μ) (by norm_num))
  have hM_pos : 0 < symmTruncMoment (symmLaw μ) (1 * (1 / 4)) :=
    lt_of_lt_of_le hp_pos (symmTailProb_le_symmTruncMoment (symmLaw μ) (by norm_num))
  exact ⟨hlcd, hdet, hp_pos, hlam_pos, hM_pos,
    theorem22_eliseeva_truncMoment_lcd_bound μ a (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hlcd (by linarith) hM_pos⟩

end Papers.arxiv_2304_02268
