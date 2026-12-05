module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652,
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.Dilation
public import Papers.arxiv_2303_11652.Kernels
public import Papers.arxiv_2303_11652.Minkowski

/-!
# Boundedness of $p$-Adic Hardy--Hilbert Type Integral Operators on Block Spaces

This module formalizes the $p$-adic Hardy--Hilbert type integral operator $\mathscr{T}^p$ and its
classical specializations ($p$-adic Hilbert operator $H^p$, $p$-adic Hardy operator $\mathcal{H}^p$,
generalized Pólya operator $\mathscr{D}^p$, and $p$-adic Hardy--Littlewood--Pólya operator
$\mathscr{P}^p$), together with Theorems 3.2--3.5 and Remark 3.1 of `arXiv:2303.11652` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11652.hardyHilbertOp`, `Papers.arxiv_2303_11652.padicHilbertOp`,
  `Papers.arxiv_2303_11652.padicHardyOp`, `Papers.arxiv_2303_11652.padicPolyaGenOp`,
  `Papers.arxiv_2303_11652.padicHLPOp`:
  the $p$-adic Hardy--Hilbert type integral operator and its four specializations
  (`\label{Hilbert}`, and $\lambda = 0$).
* `Papers.arxiv_2303_11652.integrable_hardyHilbertOp_slice`:
  unconditional pointwise Bochner integrability of
  $y \mapsto K(\|x\|_p, \|y\|_p) f(y)$ on $\mathbb{Q}_p^*$ for every $x \in \mathbb{Q}_p^*$ and
  $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$.
* `Papers.arxiv_2303_11652.hardyHilbertOp_eq_tsum_sphere_integral`:
  spherical shell Bochner integral representation.
* `Papers.arxiv_2303_11652.memPuncturedCentralBlock_hardyHilbertOp`,
  `Papers.arxiv_2303_11652.puncturedCentralBlockNorm_hardyHilbertOp_le`,
  `Papers.arxiv_2303_11652.hardyHilbertCLM`:
  Theorem 3.2, boundedness of $\mathscr{T}^p$ on
  $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ with constant $C_{r,\alpha}$.
* `Papers.arxiv_2303_11652.padicHilbertOp_bounded`,
  `Papers.arxiv_2303_11652.padicHardyOp_bounded`,
  `Papers.arxiv_2303_11652.padicPolyaGenOp_bounded`,
  `Papers.arxiv_2303_11652.padicHLPOp_bounded`:
  Theorems 3.3, 3.4, 3.5, and Remark 3.1.
* `Papers.arxiv_2303_11652.joint_intended_domain_nonvacuity`:
  non-vacuity verification on a nontrivial block element in $\mathfrak{B}_{3, 1/3}(\mathbb{Q}_2^*)$.

## Source correspondence

* `main.tex` (Section 1, lines 102--137; Section 3, lines 381--490):
  - Operators (`\label{eq3}`, lines 103--136):
    `hardyHilbertOp`, `padicHilbertOp`, `padicHardyOp`, `padicPolyaGenOp`, `padicHLPOp`.
  - Main boundedness theorem (Theorem 3.2, lines
    381--417): `integrable_hardyHilbertOp_slice`, `hardyHilbertOp_eq_tsum_sphere_integral`,
    `memPuncturedCentralBlock_hardyHilbertOp`, `puncturedCentralBlockNorm_hardyHilbertOp_le`,
    `hardyHilbertCLM`.
  - $p$-adic Hilbert inequality (Theorem 3.3, lines 421--439): `padicHilbertOp_bounded`.
  - $p$-adic Hardy inequality (Theorem 3.4, lines 443--457): `padicHardyOp_bounded`.
  - Generalized Pólya inequality (Theorem 3.5, lines 459--483):
    `padicPolyaGenOp_bounded`.
  - Hardy--Littlewood--Pólya inequality (Remark 3.1, lines 485--489): `padicHLPOp_bounded`.

## Formalization Notes

None for Section 3 operator estimates (note that in Theorems 3.3, 3.4, 3.5, and Remark 3.1,
$0 < C_{r,\alpha}$ holds unconditionally because the $k = 0$ series term is strictly positive).
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma one_sub_prime_inv_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_prime_real p))

private lemma padicHaar_centralBall_ne_top (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma integral_puncturedHaar_eq (p : ℕ) [Fact p.Prime] (g : PuncturedPadic p → ℂ) :
    ∫ y : PuncturedPadic p, g y ∂(puncturedHaar p) =
      ∫ y : ℚ_[p], extendPuncturedZero p g y ∂(padicHaar p) := by
  have hemb := measurableEmbedding_puncturedPadicVal p
  rw [← map_puncturedPadicVal_puncturedHaar p,
    hemb.integral_map (extendPuncturedZero p g)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (extendPuncturedZero_coe p g y).symm)

private lemma lintegral_enorm_puncturedHaar_eq (p : ℕ) [Fact p.Prime]
    (g : PuncturedPadic p → ℂ) :
    ∫⁻ y : PuncturedPadic p, ‖g y‖ₑ ∂(puncturedHaar p) =
      ∫⁻ y : ℚ_[p], ‖extendPuncturedZero p g y‖ₑ ∂(padicHaar p) := by
  have hemb := measurableEmbedding_puncturedPadicVal p
  rw [← map_puncturedPadicVal_puncturedHaar p,
    hemb.lintegral_map (fun y : ℚ_[p] ↦ ‖extendPuncturedZero p g y‖ₑ)]
  exact lintegral_congr (fun y ↦ by rw [extendPuncturedZero_coe p g y])

/-! ### $p$-Adic Hardy--Hilbert Type Integral Operators -/

section Operators

variable (p : ℕ) [Fact p.Prime]

/-- $p$-adic Hardy--Hilbert type integral operator:
$(\mathscr{T}^p f)(x) = \int_{\mathbb{Q}_p^*} K(|x|_p, |y|_p) f(y)\, dy$ for
$x \in \mathbb{Q}_p^*$. -/
@[expose] noncomputable def hardyHilbertOp (K : ℝ → ℝ → ℝ) (f : PuncturedPadic p → ℂ)
    (x : PuncturedPadic p) : ℂ :=
  ∫ y : PuncturedPadic p, (K ‖x.1‖ ‖y.1‖ : ℂ) * f y ∂(puncturedHaar p)

@[simp, grind =]
theorem hardyHilbertOp_apply (K : ℝ → ℝ → ℝ) (f : PuncturedPadic p → ℂ)
    (x : PuncturedPadic p) :
    hardyHilbertOp p K f x =
      ∫ y : PuncturedPadic p, (K ‖x.1‖ ‖y.1‖ : ℂ) * f y ∂(puncturedHaar p) := rfl

/-- $p$-adic Hilbert operator:
$(H^p f)(x) = \int_{\mathbb{Q}_p^*} \frac{f(y)}{|x|_p + |y|_p}\, dy$. -/
@[expose] noncomputable def padicHilbertOp (f : PuncturedPadic p → ℂ) (x : PuncturedPadic p) : ℂ :=
  ∫ y : PuncturedPadic p, ((1 / (‖x.1‖ + ‖y.1‖) : ℝ) : ℂ) * f y ∂(puncturedHaar p)

theorem padicHilbertOp_eq_hardyHilbertOp (f : PuncturedPadic p → ℂ) :
    padicHilbertOp p f = hardyHilbertOp p hilbertKernel f := rfl

/-- $p$-adic Hardy operator:
$(\mathcal{H}^p f)(x) = \frac{1}{|x|_p} \int_{|y|_p \le |x|_p} f(y)\, dy$. -/
@[expose] noncomputable def padicHardyOp (f : PuncturedPadic p → ℂ) (x : PuncturedPadic p) : ℂ :=
  ((‖x.1‖ : ℂ)⁻¹) *
    ∫ y in {y : ℚ_[p] | ‖y‖ ≤ ‖x.1‖}, extendPuncturedZero p f y ∂(padicHaar p)

theorem padicHardyOp_eq_hardyHilbertOp (f : PuncturedPadic p → ℂ) :
    padicHardyOp p f = hardyHilbertOp p hardyKernel f := by
  ext x
  rw [hardyHilbertOp_apply, integral_puncturedHaar_eq]
  have hae : extendPuncturedZero p
      (fun y : PuncturedPadic p ↦ (hardyKernel ‖x.1‖ ‖y.1‖ : ℂ) * f y) =ᵐ[padicHaar p]
      ({y : ℚ_[p] | ‖y‖ ≤ ‖x.1‖}).indicator
        (fun y ↦ ((‖x.1‖ : ℂ)⁻¹) * extendPuncturedZero p f y) := by
    filter_upwards [padicHaar_compl_zero_ae p] with y (hy_ne : y ≠ 0)
    simp only [extendPuncturedZero_coe p _ ⟨y, hy_ne⟩, hardyKernel_def]
    by_cases hle : ‖y‖ ≤ ‖x.1‖
    · simp [hle, extendPuncturedZero_coe p f ⟨y, hy_ne⟩]
    · simp [hle]
  rw [integral_congr_ae hae,
    integral_indicator (isClosed_le continuous_norm continuous_const).measurableSet,
    integral_const_mul, padicHardyOp]

/-- Generalized $p$-adic Hardy--Littlewood--Pólya operator:
$(\mathscr{D}^p f)(x) = \int_{\mathbb{Q}_p^*}
\frac{(|x|_p |y|_p)^{\lambda/2}}{\max\{|x|_p, |y|_p\}^{\lambda + 1}} f(y)\, dy$. -/
@[expose] noncomputable def padicPolyaGenOp (lam : ℝ) (f : PuncturedPadic p → ℂ)
    (x : PuncturedPadic p) : ℂ :=
  ∫ y : PuncturedPadic p,
    (((‖x.1‖ * ‖y.1‖) ^ (lam / 2) / max ‖x.1‖ ‖y.1‖ ^ (lam + 1) : ℝ) : ℂ) * f y
      ∂(puncturedHaar p)

theorem padicPolyaGenOp_eq_hardyHilbertOp (lam : ℝ) (f : PuncturedPadic p → ℂ) :
    padicPolyaGenOp p lam f = hardyHilbertOp p (polyaGenKernel lam) f := rfl

/-- $p$-adic Hardy--Littlewood--Pólya operator ($\lambda = 0$ case):
$(\mathscr{P}^p f)(x) = \int_{\mathbb{Q}_p^*} \frac{f(y)}{\max\{|x|_p, |y|_p\}}\, dy$. -/
@[expose] noncomputable def padicHLPOp (f : PuncturedPadic p → ℂ) (x : PuncturedPadic p) : ℂ :=
  ∫ y : PuncturedPadic p, ((1 / max ‖x.1‖ ‖y.1‖ : ℝ) : ℂ) * f y ∂(puncturedHaar p)

theorem padicHLPOp_eq_polyaGenOp_zero (f : PuncturedPadic p → ℂ) :
    padicHLPOp p f = padicPolyaGenOp p 0 f := by
  ext x
  simp [padicHLPOp, padicPolyaGenOp]

theorem padicHLPOp_eq_hardyHilbertOp (f : PuncturedPadic p → ℂ) :
    padicHLPOp p f = hardyHilbertOp p hlpKernel f := rfl

end Operators

/-! ### Pointwise Bochner Integrability via Lemma 2.4 and Kernel Morrey Slices -/

section PointwiseIntegrability

variable (p : ℕ) [Fact p.Prime]

/-- Unconditional pointwise Bochner integrability of $y \mapsto K(\|x\|_p, \|y\|_p) f(y)$ on
$\mathbb{Q}_p^*$ for every $x \in \mathbb{Q}_p^*$ and
$f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$
when $1 < r < \infty$, $\alpha \ge 0$, and $C_{r,\alpha} < \infty$. -/
theorem integrable_hardyHilbertOp_slice {r α : ℝ} (hr : 1 < r) (hα : 0 ≤ α)
    {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α)
    {f : PuncturedPadic p → ℂ} (hf : MemPuncturedCentralBlock p r α f)
    (x : PuncturedPadic p) :
    Integrable (fun y : PuncturedPadic p ↦ (K ‖x.1‖ ‖y.1‖ : ℂ) * f y) (puncturedHaar p) := by
  have hr_conj : r.HolderConjugate (r.conjExponent) := Real.HolderConjugate.conjExponent hr
  have hr_conj' : (r.conjExponent).HolderConjugate r := hr_conj.symm
  have hslice_morrey : MemCentralMorrey p (r.conjExponent) α (kernelSlice p K x) :=
    memCentralMorrey_kernelSlice p hr_conj hα hK hsum x
  have hf_ext : MemCentralBlock p r α (extendPuncturedZero p f) :=
    ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr hf.1,
      by rw [eCentralBlockNorm_extendPuncturedZero]; exact hf.2⟩
  have hint_Qp :
      Integrable (fun y : ℚ_[p] ↦ kernelSlice p K x y * extendPuncturedZero p f y)
        (padicHaar p) :=
    integrable_mul_of_memCentralMorrey_memCentralBlock p hr_conj' hα hslice_morrey hf_ext
  have hmeas_Qp :
      AEStronglyMeasurable
        (extendPuncturedZero p (fun y : PuncturedPadic p ↦ (K ‖x.1‖ ‖y.1‖ : ℂ) * f y))
        (padicHaar p) := by
    refine hint_Qp.1.congr ?_
    filter_upwards [padicHaar_compl_zero_ae p] with y hy0
    have hy_ne : y ≠ 0 := by simpa using hy0
    simp only [kernelSlice_of_ne_zero p K x hy_ne, extendPuncturedZero_coe p _ ⟨y, hy_ne⟩]
  refine ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mp hmeas_Qp, ?_⟩
  rw [HasFiniteIntegral, lintegral_enorm_puncturedHaar_eq]
  have hlin_eq :
      (∫⁻ y : ℚ_[p],
        ‖extendPuncturedZero p (fun y : PuncturedPadic p ↦ (K ‖x.1‖ ‖y.1‖ : ℂ) * f y) y‖ₑ
          ∂(padicHaar p)) =
        ∫⁻ y : ℚ_[p], ‖kernelSlice p K x y * extendPuncturedZero p f y‖ₑ ∂(padicHaar p) := by
    refine lintegral_congr_ae ?_
    filter_upwards [padicHaar_compl_zero_ae p] with y hy0
    have hy_ne : y ≠ 0 := by simpa using hy0
    simp only [kernelSlice_of_ne_zero p K x hy_ne, extendPuncturedZero_coe p _ ⟨y, hy_ne⟩]
  rw [hlin_eq]
  exact hint_Qp.2

end PointwiseIntegrability

/-! ### Continuity of Dilations on $\mathbb{Q}_p^*$, Shell Representation, and Main Theorems -/

section MainTheorems

variable (p : ℕ) [Fact p.Prime]

/-- Punctured $p$-adic sphere $S_k^* = \{\tau \in \mathbb{Q}_p^* : \|\tau\|_p = p^k\}$. -/
@[expose] noncomputable def puncturedSphere (k : ℤ) : Set (PuncturedPadic p) :=
  (Subtype.val : PuncturedPadic p → ℚ_[p]) ⁻¹' centralSphere p k

theorem isCompact_puncturedSphere (k : ℤ) : IsCompact (puncturedSphere p k) := by
  have himg : (Subtype.val : PuncturedPadic p → ℚ_[p]) '' puncturedSphere p k =
      centralSphere p k := by
    ext x
    simp only [puncturedSphere, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun hx0 ↦ ?_, hx⟩⟩
    rw [hx0, mem_centralSphere_iff, norm_zero] at hx
    exact (zpow_pos (prime_pos p) k).ne hx
  have hind : Topology.IsInducing (Subtype.val : {x : ℚ_[p] | x ≠ 0} → ℚ_[p]) :=
    Topology.IsInducing.subtypeVal
  rw [hind.isCompact_iff]
  exact himg ▸ isCompact_centralSphere p k

theorem measurableSet_puncturedSphere (k : ℤ) : MeasurableSet (puncturedSphere p k) :=
  (isCompact_puncturedSphere p k).measurableSet

theorem puncturedHaar_puncturedSphere (k : ℤ) :
    puncturedHaar p (puncturedSphere p k) = (p : ℝ≥0∞) ^ k * (1 - (p : ℝ≥0∞)⁻¹) := by
  rw [puncturedHaar_def, MeasurableEmbedding.comap_apply (measurableEmbedding_puncturedPadicVal p)]
  have himg : (Subtype.val : PuncturedPadic p → ℚ_[p]) '' puncturedSphere p k =
      centralSphere p k := by
    ext x
    simp only [puncturedSphere, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun hx0 ↦ ?_, hx⟩⟩
    rw [hx0, mem_centralSphere_iff, norm_zero] at hx
    exact (zpow_pos (prime_pos p) k).ne hx
  rw [himg, padicHaar_centralSphere]

private lemma eventuallyEq_padicDilation_of_mem_localSchwartz
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) (τ₀ : PuncturedPadic p) :
    ∀ᶠ τ : PuncturedPadic p in 𝓝 τ₀, padicDilation p τ.1 φ = padicDilation p τ₀.1 φ := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  obtain ⟨M, hM⟩ := exists_support_subset_centralBall_of_mem_localSchwartz p hφ
  obtain ⟨L, hL⟩ := exists_coset_const_of_mem_localSchwartz p hφ
  let m₀ : ℤ := -τ₀.1.valuation
  have hn0 : ‖τ₀.1‖ = (p : ℝ) ^ m₀ := Padic.norm_eq_zpow_neg_valuation τ₀.2
  let N : ℤ := min (m₀ - 1) (L - M + m₀)
  let δ : ℝ := (p : ℝ) ^ N
  have hδ : 0 < δ := zpow_pos hp0 N
  filter_upwards [Metric.ball_mem_nhds τ₀ hδ] with τ hτ
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hτ
  have hdiff_lt_m1 : ‖τ.1 - τ₀.1‖ < (p : ℝ) ^ (m₀ - 1) :=
    hτ.trans_le (zpow_le_zpow_right₀ hp1.le (min_le_left _ _))
  have hm1_lt_m0 : (p : ℝ) ^ (m₀ - 1) < (p : ℝ) ^ m₀ :=
    zpow_lt_zpow_right₀ hp1 (by omega)
  have hne_norm : ‖τ.1 - τ₀.1‖ ≠ ‖τ₀.1‖ := by linarith
  have hnorm_τ : ‖τ.1‖ = (p : ℝ) ^ m₀ := by
    have hsum : τ.1 = (τ.1 - τ₀.1) + τ₀.1 := by abel
    rw [hsum, padic_norm_add_eq_max_of_ne p hne_norm, max_eq_right (by linarith)]
    exact hn0
  ext x
  simp only [padicDilation_apply]
  by_cases hx : ‖x‖ ≤ (p : ℝ) ^ (M - m₀)
  · have hstep : τ.1 * x - τ₀.1 * x ∈ centralBall p L := by
      rw [mem_centralBall_iff, ← sub_mul, norm_mul]
      have hdiff_le : ‖τ.1 - τ₀.1‖ ≤ (p : ℝ) ^ (L - M + m₀) :=
        hτ.le.trans (zpow_le_zpow_right₀ hp1.le (min_le_right _ _))
      calc ‖τ.1 - τ₀.1‖ * ‖x‖
        _ ≤ (p : ℝ) ^ (L - M + m₀) * (p : ℝ) ^ (M - m₀) :=
            mul_le_mul hdiff_le hx (norm_nonneg x) (zpow_nonneg hp0.le _)
        _ = (p : ℝ) ^ ((L - M + m₀) + (M - m₀)) := (zpow_add₀ hp0.ne' _ _).symm
        _ = (p : ℝ) ^ L := by congr 1; ring
    simpa [add_sub_cancel] using hL (τ₀.1 * x) (τ.1 * x - τ₀.1 * x) hstep
  · push Not at hx
    have hgt1 : (p : ℝ) ^ M < ‖τ.1 * x‖ := by
      rw [norm_mul, hnorm_τ,
        show M = m₀ + (M - m₀) by ring, zpow_add₀ hp0.ne']
      exact mul_lt_mul_of_pos_left hx (zpow_pos hp0 m₀)
    have hgt2 : (p : ℝ) ^ M < ‖τ₀.1 * x‖ := by
      rw [norm_mul, hn0,
        show M = m₀ + (M - m₀) by ring, zpow_add₀ hp0.ne']
      exact mul_lt_mul_of_pos_left hx (zpow_pos hp0 m₀)
    have h1 : φ (τ.1 * x) = 0 := Function.notMem_support.mp fun hxs ↦
      not_le_of_gt hgt1 ((mem_centralBall_iff p).mp (hM hxs))
    have h2 : φ (τ₀.1 * x) = 0 := Function.notMem_support.mp fun hxs ↦
      not_le_of_gt hgt2 ((mem_centralBall_iff p).mp (hM hxs))
    rw [h1, h2]

private lemma ae_padicDilation_iff' {τ : ℚ_[p]} (hτ : τ ≠ 0)
    {P : ℚ_[p] → Prop} :
    (∀ᵐ x ∂(padicHaar p), P (τ * x)) ↔ ∀ᵐ y ∂(padicHaar p), P y := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := (Homeomorph.mulLeft₀ τ hτ).toMeasurableEquiv
  have hc : ENNReal.ofReal ‖τ‖⁻¹ ≠ 0 :=
    pos_iff_ne_zero.mp (ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr hτ)))
  rw [show (∀ᵐ x ∂(padicHaar p), P (τ * x)) ↔ ∀ᵐ x ∂(padicHaar p), P (e x) from Iff.rfl,
    ← e.measurableEmbedding.ae_map_iff (p := P)]
  change (∀ᵐ x ∂((padicHaar p).map (τ * ·)), P x) ↔ ∀ᵐ y ∂(padicHaar p), P y
  rw [map_mul_left_padicHaar p hτ]
  simp only [Filter.Eventually, MeasureTheory.mem_ae_iff, smul_apply,
    smul_eq_mul, mul_eq_zero, hc, false_or]

/-- Continuity of $\tau \mapsto \mathcal{D}_\tau^* v$ on $\mathbb{Q}_p^*$ for every
$v \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem continuous_puncturedDilationCLM_apply {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (v : PuncturedCentralBlockSpace p r α) :
    Continuous (fun τ : PuncturedPadic p ↦ puncturedDilationCLM p r α τ v) := by
  have hr : 1 ≤ r := Fact.out
  have hα : 0 ≤ α := Fact.out
  let e := centralBlockLinearIsometryEquivPunctured p r α
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  have hn0 : 0 < ‖τ₀.1‖ := norm_pos_iff.mpr τ₀.2
  let C₀ : ℝ := ‖τ₀.1‖ ^ (-(1 / r + α))
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos hn0 _
  let δ₁ : ℝ := (ε / 3) / C₀
  have hδ₁_pos : 0 < δ₁ := div_pos (by linarith) hC₀_pos
  obtain ⟨φ, hφ, hφ_lt⟩ := exists_localSchwartz_approx_centralBlockSpace p (e.symm v) hδ₁_pos
  let uφ := CentralBlockSpace.ofFn φ (memCentralBlock_of_localSchwartz p hr hα hφ)
  let vφ : PuncturedCentralBlockSpace p r α := e uφ
  have hvφ_dist : ‖v - vφ‖ < δ₁ := by
    have heq : ‖v - vφ‖ = ‖e.symm v - uφ‖ := by
      have : e.symm (v - vφ) = e.symm v - uφ := by
        rw [map_sub]
        simp [vφ]
      rw [← e.symm.norm_map, this]
    rwa [heq]
  have hev := eventuallyEq_padicDilation_of_mem_localSchwartz p hφ τ₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ‖τ₀.1‖ δ₂, lt_min hn0 hδ₂_pos, fun τ hτ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hτ
  have hlt_n0 : ‖τ.1 - τ₀.1‖ < ‖τ₀.1‖ := lt_of_lt_of_le hτ (min_le_left _ _)
  have hlt_δ2 : dist τ τ₀ < δ₂ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact lt_of_lt_of_le hτ (min_le_right _ _)
  have hnorm_eq : ‖τ.1‖ = ‖τ₀.1‖ := by
    have hsum : τ.1 = (τ.1 - τ₀.1) + τ₀.1 := by abel
    rw [hsum, padic_norm_add_eq_max_of_ne p hlt_n0.ne, max_eq_right hlt_n0.le]
  have hvφ_ae : (vφ.toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p]
      restrictPunctured p φ := by
    have h1 := PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p uφ.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p uφ)
    have h2 : restrictPunctured p uφ.toAEEqFun =ᵐ[puncturedHaar p] restrictPunctured p φ := by
      filter_upwards [(ae_puncturedHaar_iff p (P := fun y ↦ uφ.toAEEqFun y = φ y)).mpr
        (CentralBlockSpace.coeFn_ofFn φ (memCentralBlock_of_localSchwartz p hr hα hφ))]
        with y hy
      exact hy
    exact h1.trans h2
  have hvφ_ext_ae : extendPuncturedZero p vφ.toAEEqFun =ᵐ[padicHaar p] φ := by
    refine (ae_puncturedHaar_iff p (P := fun y ↦
      extendPuncturedZero p vφ.toAEEqFun y = φ y)).mp ?_
    filter_upwards [hvφ_ae] with x hx
    rw [extendPuncturedZero_coe p _ x, hx, restrictPunctured_apply]
  have hdil_ae (σ : PuncturedPadic p) :
      puncturedDilation p σ vφ.toAEEqFun =ᵐ[puncturedHaar p]
        restrictPunctured p (padicDilation p σ.1 φ) := by
    have hae_padic : ∀ᵐ y ∂(padicHaar p),
        extendPuncturedZero p vφ.toAEEqFun (σ.1 * y) = φ (σ.1 * y) :=
      (ae_padicDilation_iff' p σ.2
        (P := fun z ↦ extendPuncturedZero p vφ.toAEEqFun z = φ z)).mpr hvφ_ext_ae
    filter_upwards [(ae_puncturedHaar_iff p (P := fun y ↦
      extendPuncturedZero p vφ.toAEEqFun (σ.1 * y) = φ (σ.1 * y))).mpr hae_padic] with x hx
    change vφ.toAEEqFun ⟨σ.1 * x.1, mul_ne_zero σ.2 x.2⟩ = φ (σ.1 * x.1)
    rwa [← extendPuncturedZero_coe p vφ.toAEEqFun ⟨σ.1 * x.1, mul_ne_zero σ.2 x.2⟩]
  have hdil_vφ : puncturedDilationCLM p r α τ vφ = puncturedDilationCLM p r α τ₀ vφ := by
    apply PuncturedCentralBlockSpace.ext
    apply AEEqFun.ext
    have h1 := puncturedDilationCLM_coeFn_ae p r α τ vφ
    have h2 := puncturedDilationCLM_coeFn_ae p r α τ₀ vφ
    filter_upwards [h1, h2, hdil_ae τ, hdil_ae τ₀] with x hx1 hx2 hx1' hx2'
    rw [hx1, hx1', hx2, hx2', restrictPunctured_apply, restrictPunctured_apply, hδ₂ hlt_δ2]
  have hdiff_eq :
      puncturedDilationCLM p r α τ v - puncturedDilationCLM p r α τ₀ v =
        puncturedDilationCLM p r α τ (v - vφ) + puncturedDilationCLM p r α τ₀ (vφ - v) := by
    rw [map_sub, map_sub, hdil_vφ]
    abel
  rw [dist_eq_norm, hdiff_eq]
  have hb1 : ‖puncturedDilationCLM p r α τ (v - vφ)‖ < ε / 3 := by
    rw [norm_puncturedDilationCLM_apply, hnorm_eq]
    calc C₀ * ‖v - vφ‖
      _ < C₀ * δ₁ := mul_lt_mul_of_pos_left hvφ_dist hC₀_pos
      _ = ε / 3 := mul_div_cancel₀ _ hC₀_pos.ne'
  have hb2 : ‖puncturedDilationCLM p r α τ₀ (vφ - v)‖ < ε / 3 := by
    rw [norm_puncturedDilationCLM_apply, norm_sub_rev]
    calc C₀ * ‖v - vφ‖
      _ < C₀ * δ₁ := mul_lt_mul_of_pos_left hvφ_dist hC₀_pos
      _ = ε / 3 := mul_div_cancel₀ _ hC₀_pos.ne'
  calc ‖puncturedDilationCLM p r α τ (v - vφ) + puncturedDilationCLM p r α τ₀ (vφ - v)‖
    _ ≤ ‖puncturedDilationCLM p r α τ (v - vφ)‖ +
          ‖puncturedDilationCLM p r α τ₀ (vφ - v)‖ := norm_add_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add hb1 hb2
    _ < ε := by linarith

/-- Spherical shell Bochner integral $\int_{\tau \in S^k} \mathcal{D}_\tau^* v\, d\tau \in
\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
noncomputable def shellDilationIntegral {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (k : ℤ) (v : PuncturedCentralBlockSpace p r α) :
    PuncturedCentralBlockSpace p r α :=
  ∫ τ in puncturedSphere p k, puncturedDilationCLM p r α τ v ∂(puncturedHaar p)

theorem integrableOn_puncturedDilationCLM_puncturedSphere {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (k : ℤ) (v : PuncturedCentralBlockSpace p r α) :
    IntegrableOn (fun τ : PuncturedPadic p ↦ puncturedDilationCLM p r α τ v)
      (puncturedSphere p k) (puncturedHaar p) := by
  have : IsFiniteMeasureOnCompacts (puncturedHaar p) :=
    { lt_top_of_isCompact := fun K hK ↦ by
        have hK' : IsCompact ((Subtype.val : PuncturedPadic p → ℚ_[p]) '' K) :=
          hK.image continuous_subtype_val
        obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall (0 : ℚ_[p])
        obtain ⟨N, hRN⟩ := exists_nat_gt R
        have hKB : (Subtype.val : PuncturedPadic p → ℚ_[p]) '' K ⊆ centralBall p (N : ℤ) :=
          fun x hx ↦ by
            rw [mem_centralBall_iff, zpow_natCast]
            have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
            have hNp : (N : ℝ) ≤ (p : ℝ) ^ N := by
              have h2 : N ≤ p ^ N := (Nat.lt_two_pow_self).le.trans
                (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
              exact_mod_cast h2
            exact hxR.trans (hRN.le.trans hNp)
        refine (measure_mono ((Set.subset_preimage_image Subtype.val K).trans
          (Set.preimage_mono hKB))).trans_lt ?_
        rw [← puncturedCentralBall_def, puncturedHaar_puncturedCentralBall]
        exact (padicHaar_centralBall_ne_top p N).lt_top }
  exact (continuous_puncturedDilationCLM_apply p v).continuousOn.integrableOn_compact
    (isCompact_puncturedSphere p k)

theorem norm_shellDilationIntegral_le {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (k : ℤ) (v : PuncturedCentralBlockSpace p r α) :
    ‖shellDilationIntegral p k v‖ ≤
      2 * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖ := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos p
  have h1 := norm_setIntegral_puncturedCentralBlockSpace_le p (puncturedHaar p)
    (puncturedSphere p k) (fun τ ↦ puncturedDilationCLM p r α τ v)
  have hconst : ∀ τ ∈ puncturedSphere p k,
      ‖puncturedDilationCLM p r α τ v‖ =
        (p : ℝ) ^ (-(k : ℝ) * (1 / r + α)) * ‖v‖ := by
    intro τ hτ
    have hnτ : ‖τ.1‖ = (p : ℝ) ^ k := (mem_centralSphere_iff p).mp hτ
    rw [norm_puncturedDilationCLM_apply, hnτ, ← Real.rpow_intCast (p : ℝ) k,
      ← Real.rpow_mul hp0.le]
    congr 2; ring
  rw [setIntegral_congr_fun (measurableSet_puncturedSphere p k) hconst,
    MeasureTheory.setIntegral_const, smul_eq_mul] at h1
  have hmeas_real : (puncturedHaar p).real (puncturedSphere p k) =
      (p : ℝ) ^ (k : ℝ) * (1 - (p : ℝ)⁻¹) := by
    rw [Measure.real, puncturedHaar_puncturedSphere, ENNReal.toReal_mul]
    have hz : ((p : ℝ≥0∞) ^ k).toReal = (p : ℝ) ^ (k : ℝ) := by
      rw [← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]
    have hsub : (1 - (p : ℝ≥0∞)⁻¹).toReal = 1 - (p : ℝ)⁻¹ := by
      rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr (by
        exact_mod_cast (Fact.out : p.Prime).one_lt.le)) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hz, hsub]
  rw [hmeas_real] at h1
  refine h1.trans ?_
  have hpow_eq :
      (p : ℝ) ^ (k : ℝ) * (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (-(k : ℝ) * (1 / r + α)) * ‖v‖) =
        (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖ := by
    have hp_mul : (p : ℝ) ^ (k : ℝ) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α)) =
        (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) := by
      rw [← Real.rpow_add hp0]; congr 1; ring
    calc (p : ℝ) ^ (k : ℝ) * (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (-(k : ℝ) * (1 / r + α)) * ‖v‖)
      _ = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (k : ℝ) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α))) * ‖v‖ := by
          ring
      _ = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖ := by rw [hp_mul]
  rw [hpow_eq]
  have hnonneg : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖ :=
    mul_nonneg (mul_nonneg h1sub_pos.le (Real.rpow_nonneg hp0.le _)) (norm_nonneg v)
  linarith

/-- Spherical shell Bochner series $\sum_{k \in \mathbb{Z}} \mathcal{K}(1, p^k)
\int_{\tau \in S^k} \mathcal{D}_\tau^* v\, d\tau$ in
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
noncomputable def hardyHilbertShellSeriesSum {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (K : ℝ → ℝ → ℝ) (v : PuncturedCentralBlockSpace p r α) :
    PuncturedCentralBlockSpace p r α :=
  ∑' k : ℤ, ((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v

private lemma summable_hardyHilbertShellSeries {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α)
    (v : PuncturedCentralBlockSpace p r α) :
    Summable (fun k : ℤ ↦ ((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  refine Summable.of_norm ?_
  have hbound (k : ℤ) :
      ‖((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v‖ ≤
        (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * hardyHilbertSeriesTerm p K r α k := by
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hK.nonneg zero_lt_one (zpow_pos hp0 k))]
    calc K 1 ((p : ℝ) ^ k) * ‖shellDilationIntegral p k v‖
      _ ≤ K 1 ((p : ℝ) ^ k) *
            (2 * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_shellDilationIntegral_le p k v)
            (hK.nonneg zero_lt_one (zpow_pos hp0 k))
      _ = (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * hardyHilbertSeriesTerm p K r α k := by
          rw [hardyHilbertSeriesTerm_def]; ring
  have hsum' : Summable (hardyHilbertSeriesTerm p K r α) := hsum
  exact (Summable.mul_left (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) hsum').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hbound

private lemma measurable_kernel_prod_norm (K : ℝ → ℝ → ℝ) :
    Measurable (fun z : ℚ_[p] × ℚ_[p] ↦
      by classical exact if z.1 = 0 ∨ z.2 = 0 then (0 : ℂ) else (K ‖z.1‖ ‖z.2‖ : ℂ)) := by
  classical
  let g : ℚ_[p] × ℚ_[p] → ℂ := fun z ↦
    if z.1 = 0 ∨ z.2 = 0 then (0 : ℂ) else (K ‖z.1‖ ‖z.2‖ : ℂ)
  change Measurable g
  intro U _
  have hsplit : g ⁻¹' U =
      (g ⁻¹' U ∩ {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0}) ∪
        (g ⁻¹' U ∩ {z : ℚ_[p] × ℚ_[p] | ¬(z.1 = 0 ∨ z.2 = 0)}) :=
    (inter_union_compl _ _).symm
  rw [hsplit]
  have hzero_set : MeasurableSet {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} :=
    (measurableSet_singleton 0 |>.preimage measurable_fst).union
      (measurableSet_singleton 0 |>.preimage measurable_snd)
  refine MeasurableSet.union ?_ ?_
  · by_cases h0 : (0 : ℂ) ∈ U
    · have heq : g ⁻¹' U ∩ {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} =
          {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
        intro hz
        simp [g, hz, h0]
      rw [heq]; exact hzero_set
    · have heq : g ⁻¹' U ∩ {z : ℚ_[p] × ℚ_[p] | z.1 = 0 ∨ z.2 = 0} = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and]
        intro hgx hz
        simp [g, hz, h0] at hgx
      rw [heq]; exact MeasurableSet.empty
  · refine IsOpen.measurableSet ?_
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ ⟨hxyU, hxy0⟩
    push Not at hxy0
    refine ⟨centralSphere p (-x.valuation) ×ˢ centralSphere p (-y.valuation), ?_,
      (isOpen_centralSphere p (-x.valuation)).prod (isOpen_centralSphere p (-y.valuation)),
      ⟨(mem_centralSphere_iff p).mpr (Padic.norm_eq_zpow_neg_valuation hxy0.1),
       (mem_centralSphere_iff p).mpr (Padic.norm_eq_zpow_neg_valuation hxy0.2)⟩⟩
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    have hnx' : ‖x'‖ = (p : ℝ) ^ (-x.valuation) := (mem_centralSphere_iff p).mp hx'
    have hny' : ‖y'‖ = (p : ℝ) ^ (-y.valuation) := (mem_centralSphere_iff p).mp hy'
    have hx'_ne : x' ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnx'; exact (zpow_pos (prime_pos p) _).ne hnx'
    have hy'_ne : y' ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hny'; exact (zpow_pos (prime_pos p) _).ne hny'
    have hnormx : ‖x'‖ = ‖x‖ := hnx'.trans (Padic.norm_eq_zpow_neg_valuation hxy0.1).symm
    have hnormy : ‖y'‖ = ‖y‖ := hny'.trans (Padic.norm_eq_zpow_neg_valuation hxy0.2).symm
    refine ⟨?_, by simp [hx'_ne, hy'_ne]⟩
    change g (x', y') ∈ U
    have hgx : g (x, y) ∈ U := hxyU
    simp only [g, hxy0.1, hxy0.2, or_self, ↓reduceIte] at hgx
    simp only [g, hx'_ne, hy'_ne, or_self, ↓reduceIte, hnormx, hnormy]
    exact hgx

private lemma extendPuncturedZero_hardyHilbertOp_eq (K : ℝ → ℝ → ℝ)
    (f : PuncturedPadic p → ℂ) (x : ℚ_[p]) :
    extendPuncturedZero p (hardyHilbertOp p K f) x =
      ∫ y : ℚ_[p],
        (by classical exact if x = 0 ∨ y = 0 then (0 : ℂ) else (K ‖x‖ ‖y‖ : ℂ)) *
          extendPuncturedZero p f y ∂(padicHaar p) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [extendPuncturedZero_coe p _ ⟨x, hx0⟩, hardyHilbertOp_apply, integral_puncturedHaar_eq]
    refine integral_congr_ae ?_
    filter_upwards [padicHaar_compl_zero_ae p] with y (hy_ne : y ≠ 0)
    simp [hx0, hy_ne, extendPuncturedZero_coe p _ ⟨y, hy_ne⟩]

/-- Spherical shell Bochner integral representation and pointwise a.e.
identification of $\mathscr{T}^p v$ with $\sum_{k \in \mathbb{Z}} \mathcal{K}(1, p^k)
\int_{S^k} \mathcal{D}_\tau^* v\, d\tau$. -/
theorem hardyHilbertOp_eq_tsum_sphere_integral {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (hr : 1 < r) {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K)
    (hsum : SummableHardyHilbertKernel p K r α)
    (v : PuncturedCentralBlockSpace p r α) :
    (hardyHilbertShellSeriesSum p K v).toAEEqFun =ᵐ[puncturedHaar p]
      hardyHilbertOp p K v.toAEEqFun := by
  classical
  have hα : 0 ≤ α := Fact.out
  have hp0 : (0 : ℝ) < p := prime_pos p
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos p
  let W := hardyHilbertShellSeriesSum p K v
  have hW_sum := summable_hardyHilbertShellSeries p hK hsum v
  have hW_ext : MemCentralBlock p r α (extendPuncturedZero p W.toAEEqFun) :=
    memCentralBlock_extend_toAEEqFun p W
  have hv_ext : MemCentralBlock p r α (extendPuncturedZero p v.toAEEqFun) :=
    memCentralBlock_extend_toAEEqFun p v
  let f : ℚ_[p] → ℂ := extendPuncturedZero p v.toAEEqFun
  let T_ext : ℚ_[p] → ℂ := extendPuncturedZero p (hardyHilbertOp p K v.toAEEqFun)
  have hT_meas : AEStronglyMeasurable T_ext (padicHaar p) := by
    have hprod_meas : AEStronglyMeasurable
        (fun z : ℚ_[p] × ℚ_[p] ↦
          (by classical exact if z.1 = 0 ∨ z.2 = 0 then (0 : ℂ) else (K ‖z.1‖ ‖z.2‖ : ℂ)) * f z.2)
        ((padicHaar p).prod (padicHaar p)) :=
      (measurable_kernel_prod_norm p K).aestronglyMeasurable.mul
        (hv_ext.1.comp_snd)
    have heq : T_ext = fun x : ℚ_[p] ↦
        ∫ y : ℚ_[p],
          (by classical exact if x = 0 ∨ y = 0 then (0 : ℂ) else (K ‖x‖ ‖y‖ : ℂ)) * f y
            ∂(padicHaar p) := by
      ext x; exact extendPuncturedZero_hardyHilbertOp_eq p K v.toAEEqFun x
    rw [heq]
    exact hprod_meas.integral_prod_right'
  have hT_int_compact {M_set : Set ℚ_[p]} (hM : IsCompact M_set)
      (hM0 : M_set ⊆ puncturedPadic p) :
      IntegrableOn T_ext M_set (padicHaar p) := by
    obtain ⟨A, B, _, hAB⟩ :=
      exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hM hM0
    have hr_conj : r.HolderConjugate (r.conjExponent) := Real.HolderConjugate.conjExponent hr
    have hC_sum_ne_top : (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)) ≠ ⊤ := by
      have heH := (eHardyHilbertConst_lt_top_iff_summable p hK r α).mpr hsum
      rw [eHardyHilbertConst_def] at heH
      have hc0 : ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) ≠ 0 :=
        pos_iff_ne_zero.mp (ENNReal.ofReal_pos.mpr (by positivity))
      intro htop
      rw [htop, ENNReal.mul_top hc0] at heH
      exact lt_irrefl ⊤ heH
    let C_K : ℝ := ((1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
      (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal) *
      centralBlockNorm p r α f
    let C_bound : ℝ := max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α)))
      ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) * max C_K 0
    have hM_ne_top : padicHaar p M_set ≠ ⊤ :=
      ((measure_mono (hAB.trans Set.sdiff_subset)).trans_lt
        (padicHaar_centralBall_ne_top p B).lt_top).ne
    refine (integrableOn_const hM_ne_top (C := C_bound)).mono' hT_meas.restrict ?_
    filter_upwards [ae_restrict_mem hM.measurableSet] with x hxM
    have hx0 : x ≠ 0 := hM0 hxM
    dsimp only [T_ext]
    rw [extendPuncturedZero_coe p _ ⟨x, hx0⟩, hardyHilbertOp_apply]
    have hslice := memCentralMorrey_kernelSlice p hr_conj hα hK hsum ⟨x, hx0⟩
    have hholder := norm_integral_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr_conj.symm hα
      hslice hv_ext
    have hint_eq :
        ∫ y : PuncturedPadic p, (K ‖x‖ ‖y.1‖ : ℂ) * v.toAEEqFun y ∂(puncturedHaar p) =
          ∫ y : ℚ_[p], kernelSlice p K ⟨x, hx0⟩ y * f y ∂(padicHaar p) := by
      rw [integral_puncturedHaar_eq]
      refine integral_congr_ae ?_
      filter_upwards [padicHaar_compl_zero_ae p] with y (hy0 : y ≠ 0)
      simp only [extendPuncturedZero_coe p _ ⟨y, hy0⟩, kernelSlice_of_ne_zero p K ⟨x, hx0⟩ hy0, f]
    rw [hint_eq]
    refine hholder.trans ?_
    have hmor_le : centralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩) ≤
        ‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
          (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal := by
      rw [centralMorreyNorm_def]
      have htop1 : ENNReal.ofReal (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent)) *
          (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_sum_ne_top
      calc (eCentralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩)).toReal
        _ ≤ (ENNReal.ofReal (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent)) *
              ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal :=
            ENNReal.toReal_mono htop1
              (eCentralMorreyNorm_kernelSlice_le p hr_conj hα hK ⟨x, hx0⟩)
        _ = ‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
              (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hnx_le : ‖x‖ ^ (-(1 / r + α)) ≤
        max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) := by
      have hxAB := hAB hxM
      have hgtA : (p : ℝ) ^ A < ‖x‖ := not_le.mp ((mem_centralBall_iff p).not.mp hxAB.2)
      have hexp_neg : -(1 / r + α) ≤ 0 := by
        have : 0 < 1 / r + α := by positivity
        linarith
      calc ‖x‖ ^ (-(1 / r + α))
        _ ≤ ((p : ℝ) ^ A) ^ (-(1 / r + α)) :=
            Real.rpow_le_rpow_of_nonpos (zpow_pos hp0 A) hgtA.le hexp_neg
        _ = (p : ℝ) ^ (-(A : ℝ) * (1 / r + α)) := by
            rw [← Real.rpow_intCast (p : ℝ) A, ← Real.rpow_mul hp0.le]; congr 1; ring
        _ ≤ max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) :=
            le_max_left _ _
    have hCK_nonneg : 0 ≤ C_K := by
      dsimp only [C_K]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1sub_pos.le _) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg
    calc centralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩) *
          centralBlockNorm p r α f
      _ ≤ (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
            (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal) *
          centralBlockNorm p r α f :=
          mul_le_mul_of_nonneg_right hmor_le ENNReal.toReal_nonneg
      _ = ‖x‖ ^ (-(1 / r + α)) * C_K := by dsimp only [C_K]; ring
      _ ≤ max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) *
            max C_K 0 :=
          mul_le_mul hnx_le (le_max_left C_K 0) hCK_nonneg (by positivity)
  have hW_eq_T : extendPuncturedZero p W.toAEEqFun =ᵐ[padicHaar p] T_ext := by
    refine ae_eq_of_forall_compact_punctured_setIntegral_eq p
      (fun {M_set} hM hM0 ↦ by
        obtain ⟨_, B, _, hAB⟩ :=
          exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hM hM0
        have hfin : (padicHaar p).restrict M_set Set.univ < ⊤ := by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono (hAB.trans Set.sdiff_subset)).trans_lt
            (padicHaar_centralBall_ne_top p B).lt_top
        have : IsFiniteMeasure ((padicHaar p).restrict M_set) := ⟨hfin⟩
        exact (hW_ext.memLp_compact_punctured p Fact.out Fact.out hM hM0).integrable
          (ENNReal.one_le_ofReal.mpr Fact.out))
      (fun hM hM0 ↦ hT_int_compact hM hM0)
      fun {M_set} hM hM0 ↦ ?_
    let Λ := puncturedCentralBlockSetIntegralCLM p r α hM hM0
    have hΛ_W : Λ W =
        ∑' k : ℤ, ((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) * Λ (shellDilationIntegral p k v) := by
      have h1 := Λ.map_tsum hW_sum
      simpa [W, hardyHilbertShellSeriesSum, smul_eq_mul] using h1
    have hΛ_apply (w : PuncturedCentralBlockSpace p r α) :
        Λ w = ∫ x in M_set, extendPuncturedZero p w.toAEEqFun x ∂(padicHaar p) :=
      puncturedCentralBlockSetIntegralCLM_apply p r α hM hM0 w
    have hΛ_shell (k : ℤ) :
        Λ (shellDilationIntegral p k v) =
          ∫ τ in puncturedSphere p k,
            ∫ x in M_set, f (τ.1 * x) ∂(padicHaar p) ∂(puncturedHaar p) := by
      rw [shellDilationIntegral,
        ← Λ.integral_comp_comm (μ := (puncturedHaar p).restrict (puncturedSphere p k))
          (integrableOn_puncturedDilationCLM_puncturedSphere p k v)]
      refine setIntegral_congr_fun (measurableSet_puncturedSphere p k) fun τ _ ↦ ?_
      rw [hΛ_apply]
      have hae_x :
          extendPuncturedZero p ((puncturedDilationCLM p r α τ v).toAEEqFun) =ᵐ[padicHaar p]
            fun x ↦ f (τ.1 * x) := by
        refine (ae_puncturedHaar_iff p (P := fun x ↦
          extendPuncturedZero p ((puncturedDilationCLM p r α τ v).toAEEqFun) x =
            f (τ.1 * x))).mp ?_
        filter_upwards [puncturedDilationCLM_coeFn_ae p r α τ v] with y hy
        rw [extendPuncturedZero_coe p _ y, hy, puncturedDilation_apply]
        exact (extendPuncturedZero_coe p _ ⟨τ.1 * y.1, mul_ne_zero τ.2 y.2⟩).symm
      exact setIntegral_congr_ae hM.measurableSet (hae_x.mono fun x hx _ ↦ hx)
    let μM := (padicHaar p).restrict M_set
    obtain ⟨A, B, _, hAB⟩ :=
      exists_centralBall_annulus_of_isCompact_subset_puncturedPadic p hM hM0
    have hfinM : μM Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hAB.trans Set.sdiff_subset)).trans_lt
        (padicHaar_centralBall_ne_top p B).lt_top
    have : IsFiniteMeasure μM := ⟨hfinM⟩
    have hK_meas : Measurable (fun τ : PuncturedPadic p ↦ (K 1 ‖τ.1‖ : ℂ)) := by
      have hk1 : Measurable (fun τ : PuncturedPadic p ↦
          by classical exact if (1 : ℚ_[p]) = 0 ∨ τ.1 = 0 then (0 : ℂ)
            else (K ‖(1 : ℚ_[p])‖ ‖τ.1‖ : ℂ)) :=
        (measurable_kernel_prod_norm p K).comp
          (measurable_const.prodMk measurable_subtype_coe)
      have heq : (fun τ : PuncturedPadic p ↦
          by classical exact if (1 : ℚ_[p]) = 0 ∨ τ.1 = 0 then (0 : ℂ)
            else (K ‖(1 : ℚ_[p])‖ ‖τ.1‖ : ℂ)) =
          fun τ : PuncturedPadic p ↦ (K 1 ‖τ.1‖ : ℂ) := by
        ext τ
        have h1_ne : (1 : ℚ_[p]) ≠ 0 := one_ne_zero
        simp [h1_ne, τ.2]
      rwa [heq] at hk1
    have hprod_int :
        Integrable (fun z : PuncturedPadic p × ℚ_[p] ↦
          (K 1 ‖z.1.1‖ : ℂ) * f (z.1.1 * z.2)) ((puncturedHaar p).prod μM) := by
      obtain ⟨f₀, hf₀_sm, hf₀_ae⟩ := hv_ext.1
      obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hf₀_ae)
      have hmul_meas : Measurable (fun z : PuncturedPadic p × ℚ_[p] ↦ z.1.1 * z.2) :=
        (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
      have hmeas_prod : AEStronglyMeasurable
          (fun z : PuncturedPadic p × ℚ_[p] ↦ (K 1 ‖z.1.1‖ : ℂ) * f (z.1.1 * z.2))
          ((puncturedHaar p).prod μM) := by
        have hK_fst : StronglyMeasurable
            (fun z : PuncturedPadic p × ℚ_[p] ↦ (K 1 ‖z.1.1‖ : ℂ)) :=
          hK_meas.stronglyMeasurable.comp_measurable measurable_fst
        have hf₀_comp : StronglyMeasurable
            (fun z : PuncturedPadic p × ℚ_[p] ↦ f₀ (z.1.1 * z.2)) :=
          hf₀_sm.comp_measurable hmul_meas
        have hsm : StronglyMeasurable
            (fun z : PuncturedPadic p × ℚ_[p] ↦ (K 1 ‖z.1.1‖ : ℂ) * f₀ (z.1.1 * z.2)) :=
          hK_fst.mul hf₀_comp
        refine ⟨_, hsm, ?_⟩
        let E_prod : Set (PuncturedPadic p × ℚ_[p]) := {z | z.1.1 * z.2 ∈ N}
        have hE_meas : MeasurableSet E_prod := hN_meas.preimage hmul_meas
        have hE_null : ((puncturedHaar p).prod μM) E_prod = 0 := by
          rw [Measure.prod_apply hE_meas]
          have hae0 : (fun τ : PuncturedPadic p ↦ μM (Prod.mk τ ⁻¹' E_prod)) =ᵐ[puncturedHaar p]
              0 := by
            refine Eventually.of_forall fun τ ↦ ?_
            change μM (Prod.mk τ ⁻¹' E_prod) = 0
            have hpre : Prod.mk τ ⁻¹' E_prod = τ.1⁻¹ • N := by
              ext x
              simp only [E_prod, mem_preimage, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
              exact ⟨fun hx ↦ ⟨τ.1 * x, hx, inv_mul_cancel_left₀ τ.2 x⟩,
                fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by rwa [mul_inv_cancel_left₀ τ.2]⟩
            rw [hpre]
            refine le_antisymm ?_ zero_le
            exact (Measure.restrict_apply_le _ _).trans <| by
              rw [padicHaar_smul, hN_null, mul_zero]
          rw [lintegral_congr_ae hae0]
          exact lintegral_zero
        have hE_compl : ∀ᵐ z ∂((puncturedHaar p).prod μM), z ∉ E_prod :=
          compl_mem_ae_iff.mpr hE_null
        filter_upwards [hE_compl] with z hz
        have hfz : f (z.1.1 * z.2) = f₀ (z.1.1 * z.2) := by
          by_contra hne
          exact hz (hN_sub hne)
        simp [hfz]
      have hslice_meas (x : ℚ_[p]) (hx0 : x ≠ 0) :
          AEStronglyMeasurable
            (fun τ : PuncturedPadic p ↦ (K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x))
            (puncturedHaar p) := by
        have hsm_x : StronglyMeasurable
            (fun τ : PuncturedPadic p ↦ (K 1 ‖τ.1‖ : ℂ) * f₀ (τ.1 * x)) :=
          (hK_meas.stronglyMeasurable).mul
            (hf₀_sm.comp_measurable (measurable_subtype_coe.mul measurable_const))
        refine ⟨_, hsm_x, ?_⟩
        have hae_x : ∀ᵐ y ∂(padicHaar p), f (y * x) = f₀ (y * x) := by
          have hnull_x : padicHaar p {y : ℚ_[p] | f (y * x) ≠ f₀ (y * x)} = 0 := by
            refine le_antisymm ?_ zero_le
            have hsub_x : {y : ℚ_[p] | f (y * x) ≠ f₀ (y * x)} ⊆ x⁻¹ • N := by
              intro y hy
              simp only [mem_ofPred_eq, ne_eq] at hy
              simp only [mem_smul_set, smul_eq_mul]
              exact ⟨y * x, hN_sub hy, by rw [mul_comm y x, inv_mul_cancel_left₀ hx0]⟩
            exact (measure_mono hsub_x).trans <| by
              rw [padicHaar_smul, hN_null, mul_zero]
          exact ae_iff.mpr hnull_x
        filter_upwards [(ae_puncturedHaar_iff p).mpr hae_x] with τ hτ
        simp [hτ]
      have hchange (x : ℚ_[p]) (hx0 : x ≠ 0) :
          ∫⁻ τ : PuncturedPadic p, ‖(K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x)‖ₑ ∂(puncturedHaar p) =
            ∫⁻ y : ℚ_[p], ‖kernelSlice p K ⟨x, hx0⟩ y * f y‖ₑ ∂(padicHaar p) := by
        have hemb := measurableEmbedding_puncturedPadicVal p
        have h_lhs :
            (∫⁻ τ : PuncturedPadic p, ‖(K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x)‖ₑ ∂(puncturedHaar p)) =
              ∫⁻ τ : ℚ_[p], ‖(K 1 ‖τ‖ : ℂ) * f (τ * x)‖ₑ ∂(padicHaar p) := by
          rw [← map_puncturedPadicVal_puncturedHaar p,
            hemb.lintegral_map (fun u : ℚ_[p] ↦ ‖(K 1 ‖u‖ : ℂ) * f (u * x)‖ₑ)]
        rw [h_lhs, lintegral_mul_left_padicHaar p hx0
          (fun y : ℚ_[p] ↦ ‖kernelSlice p K ⟨x, hx0⟩ y * f y‖ₑ),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [padicHaar_compl_zero_ae p] with τ hτ0
        have hτ_ne : τ ≠ 0 := by simpa using hτ0
        have hxτ_ne : x * τ ≠ 0 := mul_ne_zero hx0 hτ_ne
        rw [kernelSlice_of_ne_zero p K ⟨x, hx0⟩ hxτ_ne,
          hK.apply_eq_inv_mul (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hxτ_ne),
          norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx0), mul_comm x τ]
        have hnonneg : 0 ≤ ‖x‖⁻¹ * K 1 ‖τ‖ :=
          mul_nonneg (inv_nonneg.mpr (norm_nonneg x))
            (hK.nonneg zero_lt_one (norm_pos_iff.mpr hτ_ne))
        have hnonneg' : 0 ≤ K 1 ‖τ‖ := hK.nonneg zero_lt_one (norm_pos_iff.mpr hτ_ne)
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hnonneg',
          ← ENNReal.ofReal_mul (norm_nonneg x)]
        congr 1
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_mul]
      change Integrable (fun z : PuncturedPadic p × ℚ_[p] ↦
        (K 1 ‖z.1.1‖ : ℂ) * f (z.1.1 * z.2)) ((puncturedHaar p).prod μM)
      rw [integrable_prod_iff' hmeas_prod]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem hM.measurableSet] with x hxM
        have hx0 : x ≠ 0 := hM0 hxM
        refine ⟨hslice_meas x hx0, ?_⟩
        rw [HasFiniteIntegral, hchange x hx0]
        have hint_Qp := integrable_mul_of_memCentralMorrey_memCentralBlock p
          (Real.HolderConjugate.conjExponent hr).symm hα
          (memCentralMorrey_kernelSlice p (Real.HolderConjugate.conjExponent hr)
            hα hK hsum ⟨x, hx0⟩)
          hv_ext
        exact hint_Qp.2
      · have hr_conj : r.HolderConjugate (r.conjExponent) := Real.HolderConjugate.conjExponent hr
        have hC_sum_ne_top :
            (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)) ≠ ⊤ := by
          have heH := (eHardyHilbertConst_lt_top_iff_summable p hK r α).mpr hsum
          rw [eHardyHilbertConst_def] at heH
          have hc0 : ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) ≠ 0 :=
            pos_iff_ne_zero.mp (ENNReal.ofReal_pos.mpr (by positivity))
          intro htop; rw [htop, ENNReal.mul_top hc0] at heH; exact lt_irrefl ⊤ heH
        let C_K : ℝ := ((1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
          (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal) *
          centralBlockNorm p r α f
        let C_bound : ℝ := max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α)))
          ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) * max C_K 0
        have hswap_meas :
            AEStronglyMeasurable
              (fun z : ℚ_[p] × PuncturedPadic p ↦ ‖(K 1 ‖z.2.1‖ : ℂ) * f (z.2.1 * z.1)‖)
              (μM.prod (puncturedHaar p)) :=
          AEStronglyMeasurable.comp_measurable
            (g := fun z : PuncturedPadic p × ℚ_[p] ↦ ‖(K 1 ‖z.1.1‖ : ℂ) * f (z.1.1 * z.2)‖)
            (f := Prod.swap)
            (by rw [Measure.prod_swap]; exact hmeas_prod.norm) measurable_swap
        have hM_ne_top : padicHaar p M_set ≠ ⊤ :=
          ((measure_mono (hAB.trans Set.sdiff_subset)).trans_lt
            (padicHaar_centralBall_ne_top p B).lt_top).ne
        refine (integrableOn_const hM_ne_top (C := C_bound)).mono'
          (AEStronglyMeasurable.integral_prod_right' hswap_meas) ?_
        filter_upwards [ae_restrict_mem hM.measurableSet] with x hxM
        have hx0 : x ≠ 0 := hM0 hxM
        have hprod_slice_meas :
            AEStronglyMeasurable (fun y : ℚ_[p] ↦ ‖kernelSlice p K ⟨x, hx0⟩ y * f y‖)
              (padicHaar p) :=
          ((aestronglyMeasurable_kernelSlice p K ⟨x, hx0⟩).mul
            (hv_ext.1 : AEStronglyMeasurable f (padicHaar p))).norm
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hslice_meas x hx0).norm,
          lintegral_congr (fun τ ↦ ofReal_norm _), hchange x hx0,
          ← lintegral_congr (fun y ↦ ofReal_norm _),
          ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hprod_slice_meas]
        have hslice := memCentralMorrey_kernelSlice p hr_conj hα hK hsum ⟨x, hx0⟩
        have hholder :=
          integral_norm_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr_conj.symm hα
            hslice hv_ext
        refine hholder.trans ?_
        have hmor_le : centralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩) ≤
            ‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
              (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal := by
          rw [centralMorreyNorm_def]
          have htop1 :
              ENNReal.ofReal (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent)) *
                (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_sum_ne_top
          calc (eCentralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩)).toReal
            _ ≤ (ENNReal.ofReal (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent)) *
                  ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal :=
                ENNReal.toReal_mono htop1
                  (eCentralMorreyNorm_kernelSlice_le p hr_conj hα hK ⟨x, hx0⟩)
            _ = ‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
                  (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        have hnx_le : ‖x‖ ^ (-(1 / r + α)) ≤
            max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) := by
          have hxAB := hAB hxM
          have hgtA : (p : ℝ) ^ A < ‖x‖ := not_le.mp ((mem_centralBall_iff p).not.mp hxAB.2)
          have hpos : 0 < 1 / r + α := by positivity
          have hexp_neg : -(1 / r + α) ≤ 0 := by linarith
          calc ‖x‖ ^ (-(1 / r + α))
            _ ≤ ((p : ℝ) ^ A) ^ (-(1 / r + α)) :=
                Real.rpow_le_rpow_of_nonpos (zpow_pos hp0 A) hgtA.le hexp_neg
            _ = (p : ℝ) ^ (-(A : ℝ) * (1 / r + α)) := by
                rw [← Real.rpow_intCast (p : ℝ) A, ← Real.rpow_mul hp0.le]; congr 1; ring
            _ ≤ max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) :=
                le_max_left _ _
        have hCK_nonneg : 0 ≤ C_K := by
          dsimp only [C_K]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1sub_pos.le _) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
        calc centralMorreyNorm p (r.conjExponent) α (kernelSlice p K ⟨x, hx0⟩) *
              centralBlockNorm p r α f
          _ ≤ (‖x‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r.conjExponent) *
                (∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)).toReal) *
              centralBlockNorm p r α f :=
              mul_le_mul_of_nonneg_right hmor_le ENNReal.toReal_nonneg
          _ = ‖x‖ ^ (-(1 / r + α)) * C_K := by dsimp only [C_K]; ring
          _ ≤ max ((p : ℝ) ^ (-(A : ℝ) * (1 / r + α))) ((p : ℝ) ^ (-(B : ℝ) * (1 / r + α))) *
                max C_K 0 :=
              mul_le_mul hnx_le (le_max_left C_K 0) hCK_nonneg (by positivity)
    have hdisj_sph : Pairwise (Function.onFun Disjoint (puncturedSphere p)) :=
      fun i j hij ↦ (pairwiseDisjoint_centralSphere p hij).preimage Subtype.val
    have hunion_sph : (⋃ k : ℤ, puncturedSphere p k) = Set.univ := by
      ext τ
      simp only [puncturedSphere, mem_iUnion, mem_preimage, mem_univ, iff_true]
      have hmem : τ.1 ∈ puncturedPadic p := τ.2
      rw [← iUnion_centralSphere p, mem_iUnion] at hmem
      exact hmem
    have h_shell_sum :
        (∑' k : ℤ, ((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) *
          ∫ τ in puncturedSphere p k, ∫ x in M_set, f (τ.1 * x) ∂(padicHaar p) ∂(puncturedHaar p)) =
          ∫ τ : PuncturedPadic p,
            ∫ x in M_set, (K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x) ∂(padicHaar p) ∂(puncturedHaar p) := by
      have hint_τ := hprod_int.integral_prod_left
      rw [← setIntegral_univ, ← hunion_sph,
        integral_iUnion (measurableSet_puncturedSphere p) hdisj_sph hint_τ.integrableOn]
      refine tsum_congr fun k ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_puncturedSphere p k) fun τ hτ ↦ ?_
      dsimp only [μM]
      have hnτ : ‖τ.1‖ = (p : ℝ) ^ k := (mem_centralSphere_iff p).mp hτ
      rw [hnτ, ← integral_const_mul]
    have h_inner_x (x : ℚ_[p]) (hx0 : x ≠ 0) :
        (∫ τ : PuncturedPadic p, (K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x) ∂(puncturedHaar p)) =
          T_ext x := by
      dsimp only [T_ext]
      rw [extendPuncturedZero_coe p _ ⟨x, hx0⟩, hardyHilbertOp_apply]
      have hemb := measurableEmbedding_puncturedPadicVal p
      have h_lhs :
          (∫ τ : PuncturedPadic p, (K 1 ‖τ.1‖ : ℂ) * f (τ.1 * x) ∂(puncturedHaar p)) =
            ∫ τ : ℚ_[p], (K 1 ‖τ‖ : ℂ) * f (τ * x) ∂(padicHaar p) := by
        rw [← map_puncturedPadicVal_puncturedHaar p,
          hemb.integral_map (fun u : ℚ_[p] ↦ (K 1 ‖u‖ : ℂ) * f (u * x))]
      have h_rhs :
          (∫ y : PuncturedPadic p, (K ‖(⟨x, hx0⟩ : PuncturedPadic p).1‖ ‖y.1‖ : ℂ) * v.toAEEqFun y
            ∂(puncturedHaar p)) =
            ∫ y : ℚ_[p], kernelSlice p K ⟨x, hx0⟩ y * f y ∂(padicHaar p) := by
        rw [← map_puncturedPadicVal_puncturedHaar p,
          hemb.integral_map (fun y : ℚ_[p] ↦ kernelSlice p K ⟨x, hx0⟩ y * f y)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [kernelSlice_of_ne_zero p K ⟨x, hx0⟩ y.2, f, extendPuncturedZero_coe p _ y]
      have h_rhs_dil :
          (∫ y : ℚ_[p], kernelSlice p K ⟨x, hx0⟩ y * f y ∂(padicHaar p)) =
            ∫ τ : ℚ_[p], (K 1 ‖τ‖ : ℂ) * f (τ * x) ∂(padicHaar p) := by
        rw [integral_mul_left_padicHaar p hx0, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [padicHaar_compl_zero_ae p] with τ hτ0
        have hτ_ne : τ ≠ 0 := by simpa using hτ0
        have hxτ_ne : x * τ ≠ 0 := mul_ne_zero hx0 hτ_ne
        rw [kernelSlice_of_ne_zero p K ⟨x, hx0⟩ hxτ_ne,
          hK.apply_eq_inv_mul (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hxτ_ne),
          norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx0), mul_comm x τ]
        simp only [Complex.real_smul]
        push_cast
        have hx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
        calc (‖x‖ : ℂ) * ((‖x‖ : ℂ)⁻¹ * (K 1 ‖τ‖ : ℂ) * f (τ * x))
          _ = (K 1 ‖τ‖ : ℂ) * f (τ * x) := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hx_c, one_mul]
      exact h_lhs.trans (h_rhs_dil.symm.trans h_rhs.symm)
    rw [← puncturedCentralBlockSetIntegralCLM_apply p r α hM hM0, hΛ_W]
    simp_rw [hΛ_shell]
    rw [h_shell_sum, integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hM.measurableSet fun x hxM ↦ ?_
    exact h_inner_x x (hM0 hxM)
  change ∀ᵐ x ∂(puncturedHaar p),
    (hardyHilbertShellSeriesSum p K v).toAEEqFun x = hardyHilbertOp p K v.toAEEqFun x
  rw [ae_puncturedHaar_iff' p (Q := fun x ↦
    (hardyHilbertShellSeriesSum p K v).toAEEqFun x = hardyHilbertOp p K v.toAEEqFun x)]
  filter_upwards [hW_eq_T, padicHaar_compl_zero_ae p] with x hx _ hy
  simpa only [T_ext, extendPuncturedZero_coe p _ ⟨x, hy⟩] using hx

/-- **Theorem 3.2 (`\label{thm1}`, boundedness of $p$-adic Hardy--Hilbert type integral
operator on block spaces):** if $1 < r < \infty$, $\alpha > 0$, and $C_{r,\alpha} < \infty$,
then $\mathscr{T}^p f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ for every
$f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem memPuncturedCentralBlock_hardyHilbertOp {r α : ℝ} (hr : 1 < r) (hα : 0 < α)
    {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α)
    {f : PuncturedPadic p → ℂ} (hf : MemPuncturedCentralBlock p r α f) :
    MemPuncturedCentralBlock p r α (hardyHilbertOp p K f) := by
  have : Fact (1 ≤ r) := ⟨hr.le⟩
  have : Fact (0 ≤ α) := ⟨hα.le⟩
  let v := PuncturedCentralBlockSpace.ofFn f hf
  let W := hardyHilbertShellSeriesSum p K v
  have h1 : hardyHilbertOp p K f = hardyHilbertOp p K v.toAEEqFun := by
    ext x
    rw [hardyHilbertOp_apply, hardyHilbertOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [PuncturedCentralBlockSpace.coeFn_ofFn f hf] with y hy
    rw [hy]
  rw [h1]
  have hae := hardyHilbertOp_eq_tsum_sphere_integral p hr hK hsum v
  exact ⟨W.toAEEqFun.aestronglyMeasurable.congr hae,
    by rw [← ePuncturedCentralBlockNorm_congr_ae p hae]; exact W.mem⟩

/-- **Theorem 3.2 (`\label{thm1}`, norm inequality):**
$\|\mathscr{T}^p f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
C_{r,\alpha} \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}$ for all
$f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem puncturedCentralBlockNorm_hardyHilbertOp_le {r α : ℝ} (hr : 1 < r) (hα : 0 < α)
    {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α)
    {f : PuncturedPadic p → ℂ} (hf : MemPuncturedCentralBlock p r α f) :
    puncturedCentralBlockNorm p r α (hardyHilbertOp p K f) ≤
      hardyHilbertConst p K r α * puncturedCentralBlockNorm p r α f := by
  have : Fact (1 ≤ r) := ⟨hr.le⟩
  have : Fact (0 ≤ α) := ⟨hα.le⟩
  have hp0 : (0 : ℝ) < p := prime_pos p
  let v := PuncturedCentralBlockSpace.ofFn f hf
  let W := hardyHilbertShellSeriesSum p K v
  have h1 : hardyHilbertOp p K f = hardyHilbertOp p K v.toAEEqFun := by
    ext x
    rw [hardyHilbertOp_apply, hardyHilbertOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [PuncturedCentralBlockSpace.coeFn_ofFn f hf] with y hy
    rw [hy]
  rw [h1, puncturedCentralBlockNorm_def,
    ← ePuncturedCentralBlockNorm_congr_ae p (hardyHilbertOp_eq_tsum_sphere_integral p hr hK hsum v),
    ← PuncturedCentralBlockSpace.norm_def]
  have hW_sum := summable_hardyHilbertShellSeries p hK hsum v
  have hterm_le (k : ℤ) :
      ‖((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v‖ ≤
        (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * hardyHilbertSeriesTerm p K r α k := by
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hK.nonneg zero_lt_one (zpow_pos hp0 k))]
    calc K 1 ((p : ℝ) ^ k) * ‖shellDilationIntegral p k v‖
      _ ≤ K 1 ((p : ℝ) ^ k) *
            (2 * (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_shellDilationIntegral_le p k v)
            (hK.nonneg zero_lt_one (zpow_pos hp0 k))
      _ = (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * hardyHilbertSeriesTerm p K r α k := by
          rw [hardyHilbertSeriesTerm_def]; ring
  have hsum' : Summable (hardyHilbertSeriesTerm p K r α) := hsum
  have hW_sum_norm :
      Summable (fun k : ℤ ↦ ‖((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v‖) :=
    (Summable.mul_left (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) hsum').of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_le
  have hnorm_le : ‖W‖ ≤
      ∑' k : ℤ, ‖((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v‖ := by
    refine le_of_tendsto' hW_sum.hasSum.norm fun s ↦ ?_
    exact (norm_sum_le s _).trans (hW_sum_norm.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
  refine hnorm_le.trans ?_
  calc ∑' k : ℤ, ‖((K 1 ((p : ℝ) ^ k) : ℝ) : ℂ) • shellDilationIntegral p k v‖
    _ ≤ ∑' k : ℤ, (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * hardyHilbertSeriesTerm p K r α k :=
        hW_sum_norm.tsum_le_tsum hterm_le
          (Summable.mul_left (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) hsum')
    _ = (2 * (1 - (p : ℝ)⁻¹) * ‖v‖) * ∑' k : ℤ, hardyHilbertSeriesTerm p K r α k := tsum_mul_left
    _ = hardyHilbertConst p K r α * puncturedCentralBlockNorm p r α f := by
        rw [hardyHilbertConst_def, PuncturedCentralBlockSpace.norm_ofFn]; ring

/-- Continuous linear operator realization of $\mathscr{T}^p$ on
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
noncomputable def hardyHilbertCLM {r α : ℝ} [Fact (1 ≤ r)] [Fact (0 ≤ α)]
    (hr : 1 < r) (hα : 0 < α)
    {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α) :
    PuncturedCentralBlockSpace p r α →L[ℂ] PuncturedCentralBlockSpace p r α :=
  let T_op (w : PuncturedCentralBlockSpace p r α) : PuncturedCentralBlockSpace p r α :=
    PuncturedCentralBlockSpace.ofFn (hardyHilbertOp p K w.toAEEqFun)
      (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
        ⟨w.toAEEqFun.aestronglyMeasurable, w.mem⟩)
  LinearMap.mkContinuous
    { toFun := T_op
      map_add' := fun u v ↦ by
        apply PuncturedCentralBlockSpace.ext
        apply AEEqFun.ext
        have h1 := PuncturedCentralBlockSpace.coeFn_ofFn
          (hardyHilbertOp p K (u + v).toAEEqFun)
          (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
            ⟨(u + v).toAEEqFun.aestronglyMeasurable, (u + v).mem⟩)
        have h2 := AEEqFun.coeFn_add (T_op u).toAEEqFun (T_op v).toAEEqFun
        have h3 := PuncturedCentralBlockSpace.coeFn_ofFn
          (hardyHilbertOp p K u.toAEEqFun)
          (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
            ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩)
        have h4 := PuncturedCentralBlockSpace.coeFn_ofFn
          (hardyHilbertOp p K v.toAEEqFun)
          (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
            ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩)
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        change (T_op (u + v)).toAEEqFun x = (T_op u + T_op v).toAEEqFun x
        rw [PuncturedCentralBlockSpace.toAEEqFun_add, hx2, Pi.add_apply]
        dsimp only [T_op] at hx1 hx3 hx4 ⊢
        rw [hx1, hx3, hx4, hardyHilbertOp_apply, hardyHilbertOp_apply, hardyHilbertOp_apply]
        have hu_int := integrable_hardyHilbertOp_slice p hr hα.le hK hsum
          ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩ x
        have hv_int := integrable_hardyHilbertOp_slice p hr hα.le hK hsum
          ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩ x
        rw [← integral_add hu_int hv_int]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun] with y hy
        rw [PuncturedCentralBlockSpace.toAEEqFun_add, hy, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        apply PuncturedCentralBlockSpace.ext
        apply AEEqFun.ext
        have h1 := PuncturedCentralBlockSpace.coeFn_ofFn
          (hardyHilbertOp p K (c • v).toAEEqFun)
          (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
            ⟨(c • v).toAEEqFun.aestronglyMeasurable, (c • v).mem⟩)
        have h2 := AEEqFun.coeFn_smul c (T_op v).toAEEqFun
        have h3 := PuncturedCentralBlockSpace.coeFn_ofFn
          (hardyHilbertOp p K v.toAEEqFun)
          (memPuncturedCentralBlock_hardyHilbertOp p hr hα hK hsum
            ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        change (T_op (c • v)).toAEEqFun x = (c • T_op v).toAEEqFun x
        rw [PuncturedCentralBlockSpace.toAEEqFun_smul, hx2, Pi.smul_apply]
        dsimp only [T_op] at hx1 hx3 ⊢
        rw [hx1, PuncturedCentralBlockSpace.toAEEqFun_smul, hx3,
          hardyHilbertOp_apply, hardyHilbertOp_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_smul c v.toAEEqFun] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    (hardyHilbertConst p K r α) fun v ↦ by
      change ‖T_op v‖ ≤ _
      dsimp only [T_op]
      rw [PuncturedCentralBlockSpace.norm_ofFn]
      exact (puncturedCentralBlockNorm_hardyHilbertOp_le p hr hα hK hsum
        ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩).trans_eq (by
          rw [PuncturedCentralBlockSpace.norm_def, puncturedCentralBlockNorm_def])

/-- **Theorem 3.3 ($p$-adic Hilbert inequality on block spaces):** for $1 < r < \infty$,
$\alpha > 0$, and $0 < 1/r + \alpha < 1$, there exists $C > 0$ such that
$\|H^p f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
C \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}$
for all $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem padicHilbertOp_bounded {r α : ℝ} (hr : 1 < r) (hα : 0 < α)
    (h1 : 0 < 1 / r + α) (h2 : 1 / r + α < 1) :
    ∃ C > 0, ∀ {f : PuncturedPadic p → ℂ}, MemPuncturedCentralBlock p r α f →
      MemPuncturedCentralBlock p r α (padicHilbertOp p f) ∧
        puncturedCentralBlockNorm p r α (padicHilbertOp p f) ≤
          C * puncturedCentralBlockNorm p r α f := by
  have hsum := summableHardyHilbertKernel_hilbertKernel p h1 h2
  refine ⟨hardyHilbertConst p hilbertKernel r α, hardyHilbertConst_hilbertKernel_pos p h1 h2,
    fun {f} hf ↦ ?_⟩
  rw [padicHilbertOp_eq_hardyHilbertOp]
  exact ⟨memPuncturedCentralBlock_hardyHilbertOp p hr hα isHardyHilbertKernel_hilbertKernel hsum hf,
    puncturedCentralBlockNorm_hardyHilbertOp_le p hr hα isHardyHilbertKernel_hilbertKernel hsum hf⟩

/-- **Theorem 3.4 ($p$-adic Hardy inequality on block spaces):** for $1 < r < \infty$,
$\alpha > 0$, and $0 < 1/r + \alpha < 1$, there exists $C > 0$ such that
$\|\mathcal{H}^p f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
C \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}$
for all $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem padicHardyOp_bounded {r α : ℝ} (hr : 1 < r) (hα : 0 < α)
    (_h1 : 0 < 1 / r + α) (h2 : 1 / r + α < 1) :
    ∃ C > 0, ∀ {f : PuncturedPadic p → ℂ}, MemPuncturedCentralBlock p r α f →
      MemPuncturedCentralBlock p r α (padicHardyOp p f) ∧
        puncturedCentralBlockNorm p r α (padicHardyOp p f) ≤
          C * puncturedCentralBlockNorm p r α f := by
  have hsum := summableHardyHilbertKernel_hardyKernel p h2
  refine ⟨hardyHilbertConst p hardyKernel r α, hardyHilbertConst_hardyKernel_pos p h2,
    fun {f} hf ↦ ?_⟩
  rw [padicHardyOp_eq_hardyHilbertOp]
  exact ⟨memPuncturedCentralBlock_hardyHilbertOp p hr hα isHardyHilbertKernel_hardyKernel hsum hf,
    puncturedCentralBlockNorm_hardyHilbertOp_le p hr hα isHardyHilbertKernel_hardyKernel hsum hf⟩

/-- **Theorem 3.5 (generalized $p$-adic Hardy--Littlewood--Pólya inequality on block spaces):**
for $1 < r < \infty$, $\alpha > 0$, $\lambda \ge 0$, and
$-\lambda/2 < 1/r + \alpha < \lambda/2 + 1$, there exists $C > 0$ such that
$\|\mathscr{D}^p f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
C \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}$
for all $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem padicPolyaGenOp_bounded {r α lam : ℝ} (hr : 1 < r) (hα : 0 < α) (_hlam : 0 ≤ lam)
    (h1 : -(lam / 2) < 1 / r + α) (h2 : 1 / r + α < lam / 2 + 1) :
    ∃ C > 0, ∀ {f : PuncturedPadic p → ℂ}, MemPuncturedCentralBlock p r α f →
      MemPuncturedCentralBlock p r α (padicPolyaGenOp p lam f) ∧
        puncturedCentralBlockNorm p r α (padicPolyaGenOp p lam f) ≤
          C * puncturedCentralBlockNorm p r α f := by
  have h1' : -lam / 2 < 1 / r + α := by linarith
  have hsum := summableHardyHilbertKernel_polyaGenKernel p h1' h2
  refine ⟨hardyHilbertConst p (polyaGenKernel lam) r α,
    hardyHilbertConst_polyaGenKernel_pos p h1' h2, fun {f} hf ↦ ?_⟩
  rw [padicPolyaGenOp_eq_hardyHilbertOp]
  exact ⟨memPuncturedCentralBlock_hardyHilbertOp p hr hα
      (isHardyHilbertKernel_polyaGenKernel lam) hsum hf,
    puncturedCentralBlockNorm_hardyHilbertOp_le p hr hα
      (isHardyHilbertKernel_polyaGenKernel lam) hsum hf⟩

/-- **Remark 3.1 ($p$-adic Hardy--Littlewood--Pólya inequality on block spaces):** taking
$\lambda = 0$ in `\label{kernel}`, for $1 < r < \infty$, $\alpha > 0$, and $0 < 1/r + \alpha < 1$,
there exists $C > 0$ such that
$\|\mathscr{P}^p f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
C \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}$
for all $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
theorem padicHLPOp_bounded {r α : ℝ} (hr : 1 < r) (hα : 0 < α)
    (h1 : 0 < 1 / r + α) (h2 : 1 / r + α < 1) :
    ∃ C > 0, ∀ {f : PuncturedPadic p → ℂ}, MemPuncturedCentralBlock p r α f →
      MemPuncturedCentralBlock p r α (padicHLPOp p f) ∧
        puncturedCentralBlockNorm p r α (padicHLPOp p f) ≤
          C * puncturedCentralBlockNorm p r α f := by
  have hsum := summableHardyHilbertKernel_hlpKernel p h1 h2
  refine ⟨hardyHilbertConst p hlpKernel r α, hardyHilbertConst_hlpKernel_pos p h1 h2,
    fun {f} hf ↦ ?_⟩
  rw [padicHLPOp_eq_hardyHilbertOp]
  exact ⟨memPuncturedCentralBlock_hardyHilbertOp p hr hα isHardyHilbertKernel_hlpKernel hsum hf,
    puncturedCentralBlockNorm_hardyHilbertOp_le p hr hα isHardyHilbertKernel_hlpKernel hsum hf⟩

/-- **Joint intended-domain non-vacuity check:** on $p = 2$, $r = 3$, $\alpha = 1/3$,
$\lambda = 1$, and the nonzero central block indicator
$f_0 = \mathbf{1}_{S_0^*} \in \mathfrak{B}_{3, 1/3}(\mathbb{Q}_2^*)$, all hypotheses of
Theorems 3.1--3.5 and Remark 3.1 hold jointly with
$0 < \|f_0\|_{\mathfrak{B}_{3, 1/3}(\mathbb{Q}_2^*)}$. -/
theorem joint_intended_domain_nonvacuity :
    let p : ℕ := 2
    let r : ℝ := 3
    let α : ℝ := 1 / 3
    let lam : ℝ := 1
    let f₀ : PuncturedPadic p → ℂ := (puncturedSphere p 0).indicator (fun _ ↦ 1)
    1 < r ∧ 0 < α ∧ 0 ≤ lam ∧ 0 < 1 / r + α ∧ 1 / r + α < 1 ∧
      -(lam / 2) < 1 / r + α ∧ 1 / r + α < lam / 2 + 1 ∧
      MemPuncturedCentralBlock p r α f₀ ∧
      0 < puncturedCentralBlockNorm p r α f₀ := by
  intro p r α lam f₀
  have hp : Fact p.Prime := ⟨Nat.prime_two⟩
  refine ⟨by norm_num [r], by norm_num [α], by norm_num [lam],
    by norm_num [r, α], by norm_num [r, α], by norm_num [r, α, lam],
    by norm_num [r, α, lam], ?_, ?_⟩
  · have hmem : MemCentralBlock p r α (extendPuncturedZero p f₀) := by
      have heq : extendPuncturedZero p f₀ = (centralSphere p 0).indicator (fun _ ↦ (1 : ℂ)) := by
        ext x
        by_cases hx0 : x = 0
        · subst hx0
          have hnot : (0 : ℚ_[p]) ∉ centralSphere p 0 := by
            simp [mem_centralSphere_iff]
          simp [hnot]
        · rw [extendPuncturedZero_coe p _ ⟨x, hx0⟩]
          by_cases hxs : x ∈ centralSphere p 0
          · have hxs' : (⟨x, hx0⟩ : PuncturedPadic p) ∈ puncturedSphere p 0 := hxs
            simp [f₀, hxs, hxs']
          · have hxs' : (⟨x, hx0⟩ : PuncturedPadic p) ∉ puncturedSphere p 0 := hxs
            simp [f₀, hxs, hxs']
      rw [heq]
      exact memCentralBlock_of_localSchwartz p (by norm_num [r]) (by norm_num [α])
        (TauCeti.localSchwartz_indicator_isCompact_isOpen
          (isCompact_centralSphere p 0) (isOpen_centralSphere p 0) 1)
    exact ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mp hmem.1,
      by rw [← eCentralBlockNorm_extendPuncturedZero]; exact hmem.2⟩
  · have hr1 : Fact (1 ≤ r) := ⟨by norm_num [r]⟩
    have hα0 : Fact (0 ≤ α) := ⟨by norm_num [α]⟩
    rw [puncturedCentralBlockNorm_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, ?_⟩
    · rw [pos_iff_ne_zero]
      intro h0
      have hae0 := (ePuncturedCentralBlockNorm_eq_zero_iff p (by norm_num [r])
        (by norm_num [α])).mp h0
      have hmeas : puncturedHaar p (puncturedSphere p 0) = 0 := by
        have hsub : puncturedSphere p 0 ⊆ {x : PuncturedPadic p | f₀ x ≠ 0} := fun x hx ↦ by
          simp [f₀, hx]
        exact measure_mono_null hsub hae0
      rw [puncturedHaar_puncturedSphere] at hmeas
      simp [p] at hmeas
    · have hmem : MemCentralBlock p r α (extendPuncturedZero p f₀) := by
        have heq : extendPuncturedZero p f₀ = (centralSphere p 0).indicator (fun _ ↦ (1 : ℂ)) := by
          ext x
          by_cases hx0 : x = 0
          · subst hx0
            have hnot : (0 : ℚ_[p]) ∉ centralSphere p 0 := by simp [mem_centralSphere_iff]
            simp [hnot]
          · rw [extendPuncturedZero_coe p _ ⟨x, hx0⟩]
            by_cases hxs : x ∈ centralSphere p 0
            · have hxs' : (⟨x, hx0⟩ : PuncturedPadic p) ∈ puncturedSphere p 0 := hxs
              simp [f₀, hxs, hxs']
            · have hxs' : (⟨x, hx0⟩ : PuncturedPadic p) ∉ puncturedSphere p 0 := hxs
              simp [f₀, hxs, hxs']
        rw [heq]
        exact memCentralBlock_of_localSchwartz p (by norm_num [r]) (by norm_num [α])
          (TauCeti.localSchwartz_indicator_isCompact_isOpen
            (isCompact_centralSphere p 0) (isOpen_centralSphere p 0) 1)
      rw [← eCentralBlockNorm_extendPuncturedZero]
      exact hmem.2

end MainTheorems

end Papers.arxiv_2303_11652
