module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.EulerLagrange

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Weighted Caccioppoli Inequality with Negative Exponents

Caccioppoli-type inequality involving powers $\Gamma^\beta(|\partial_i u|)$ with negative
exponents $\beta > -1/2$ for local minimizers of strictly convex variational integrals, and its
specialization to splitting-type energy densities $f(Z) = \sum_{j=1}^n f_j(Z_j)$.

## Main declarations

* `Papers.arxiv_2301_01072.weighted_caccioppoli_neg_exp`: Caccioppoli-type inequality with
  negative power weights $\Gamma^\beta(|\partial_i u|)$ ($\beta > -1/2$).
* `Papers.arxiv_2301_01072.splitting_weighted_caccioppoli`: specialization to splitting
  integrands $f(Z) = \sum_{j=1}^n f_j(Z_j)$.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (`\label{proof}`, Lemma `\label{proof lem 1}`, `\ref{proof 15}`):
    `weighted_caccioppoli_neg_exp`, `splitting_weighted_caccioppoli`.

## Formalization Notes

* Lemma 4.1 (`\label{proof lem 1}`, line 516) states `l ∈ ℕ` without explicitly excluding `l = 0`,
  whereas $\eta^{2l-2}$ requires $1 \le l$; `weighted_caccioppoli_neg_exp` requires `1 ≤ l`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section WeightedCaccioppoli

private lemma continuous_piLp_apply {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

private lemma setIntegral_finset_sum_helper {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (u : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ u, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ u, f i x) s μ ∧
      (∫ x in s, ∑ i ∈ u, f i x ∂μ) = ∑ i ∈ u, ∫ x in s, f i x ∂μ := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    simp
  | @insert a s' ha ih =>
    obtain ⟨hint_s', hsum_s'⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s')
    refine ⟨?_, ?_⟩
    · have hadd : (fun x ↦ ∑ i ∈ insert a s', f i x) = f a + fun x ↦ ∑ i ∈ s', f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hadd]
      exact ha_int.add hint_s'
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s', hsum_s']

private lemma symmetric_bilinear_cauchy_schwarz {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x)
    (x y : W) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hsq : (B x y) ^ 2 ≤ B x x * B y y := by
    by_cases hy : B y y = 0
    · have h0 : ∀ t : ℝ, 0 ≤ 2 * t * B x y + B x x := fun t ↦ by
        have h := hpos (x + t • y)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hsymm y x, hy, mul_zero, add_zero] at h
        linarith
      by_contra hne
      push Not at hne
      have hne0 : B x y ≠ 0 := by intro h0'; rw [h0', hy] at hne; norm_num at hne
      have hbad := h0 (-(B x x + 1) / (2 * B x y))
      have hcancel : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by
        field_simp [hne0]
      linarith
    · have hy_pos : 0 < B y y := lt_of_le_of_ne (hpos y) (Ne.symm hy)
      have h := hpos (B y y • x - B x y • y)
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hsymm y x] at h
      have hmul : 0 ≤ B y y * (B x x * B y y - (B x y) ^ 2) := by nlinarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hy_pos)
  calc
    |B x y| = Real.sqrt ((B x y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (B x x * B y y) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (B x x) * Real.sqrt (B y y) := Real.sqrt_mul (hpos x) _

private lemma exists_contDiff_with_bounded_deriv_eq_on_Icc {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ G' : ℝ → ℝ, ∃ N : ℝ≥0, ContDiff ℝ 1 G' ∧ (∀ t, ‖deriv G' t‖₊ ≤ N) ∧
      (∀ t ∈ Icc (-M) M, G' t = G t) ∧ (∀ t ∈ Icc (-M) M, deriv G' t = deriv G t) := by
  obtain ⟨k, hk, hk_id, hk_supp, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := M + 1) (R := M + 2) (by linarith) (by linarith)
  let G' : ℝ → ℝ := G ∘ k
  have hG'_c2 : ContDiff ℝ 2 G' := hG.comp (hk.of_le (by simp))
  have hG'_c1 : ContDiff ℝ 1 G' := hG'_c2.of_le (by simp)
  have hderiv_cont : Continuous (deriv G') := hG'_c1.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(M + 2)) (b := M + 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let N : ℝ := max B 0
  have hN0 : 0 ≤ N := le_max_right _ _
  refine ⟨G', ⟨N, hN0⟩, hG'_c1, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change ‖deriv G' t‖ ≤ N
    by_cases htI : t ∈ Icc (-(M + 2)) (M + 2)
    · exact (hB t htI).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at htI
      have hlt : M + 2 < |t| := by
        rcases htI with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : G' =ᶠ[𝓝 t] fun _ ↦ G 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with s hs
        simp [G', hk_supp s hs.le]
      simp [hev.deriv_eq, hN0]
  · have habs : |t| ≤ M + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    simp [G', hk_id t habs]
  · have hev : G' =ᶠ[𝓝 t] G := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(M + 1) < t)
        (by linarith [ht.2] : t < M + 1)] with s hs
      have habs : |s| ≤ M + 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      simp [G', hk_id s habs]
    exact hev.deriv_eq

private def caccioppoliTestFun (β s : ℝ) : ℝ :=
  gammaWeight s ^ β * s

private lemma contDiff_caccioppoliTestFun (β : ℝ) {m : ℕ∞} :
    ContDiff ℝ m (caccioppoliTestFun β) := by
  change ContDiff ℝ m fun s : ℝ ↦ gammaWeight s ^ β * s
  exact ((contDiff_gammaWeight (m := m)).rpow_const_of_ne fun s ↦
    (gammaWeight_pos s).ne').mul contDiff_id

private lemma deriv_caccioppoliTestFun (β s : ℝ) :
    deriv (caccioppoliTestFun β) s =
      gammaWeight s ^ (β - 1) * (1 + (1 + 2 * β) * s ^ 2) := by
  have hd : HasDerivAt (caccioppoliTestFun β)
      (2 * β * s * gammaWeight s ^ (β - 1) * s + gammaWeight s ^ β * 1) s :=
    (hasDerivAt_gammaWeight_rpow β s).mul (hasDerivAt_id s)
  rw [hd.deriv]
  have hsplit : gammaWeight s ^ β = gammaWeight s ^ (β - 1) * gammaWeight s := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add (gammaWeight_pos s),
      Real.rpow_one]
  rw [hsplit, gammaWeight_def]
  ring

private lemma lower_bound_deriv_caccioppoliTestFun {β : ℝ} (_hβ : -(1 / 2 : ℝ) < β) (s : ℝ) :
    min 1 (1 + 2 * β) * gammaWeight s ^ β ≤ deriv (caccioppoliTestFun β) s := by
  rw [deriv_caccioppoliTestFun]
  have hsplit : gammaWeight s ^ β = gammaWeight s ^ (β - 1) * gammaWeight s := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add (gammaWeight_pos s),
      Real.rpow_one]
  rw [hsplit]
  have hgam : 0 ≤ gammaWeight s ^ (β - 1) := (gammaWeight_rpow_pos (β - 1) s).le
  have hlin : min 1 (1 + 2 * β) * (1 + s ^ 2) ≤ 1 + (1 + 2 * β) * s ^ 2 := by
    nlinarith [min_le_left (1 : ℝ) (1 + 2 * β), min_le_right (1 : ℝ) (1 + 2 * β), sq_nonneg s]
  calc
    min 1 (1 + 2 * β) * (gammaWeight s ^ (β - 1) * gammaWeight s)
      = gammaWeight s ^ (β - 1) * (min 1 (1 + 2 * β) * (1 + s ^ 2)) := by
          rw [gammaWeight_def]; ring
    _ ≤ gammaWeight s ^ (β - 1) * (1 + (1 + 2 * β) * s ^ 2) :=
          mul_le_mul_of_nonneg_left hlin hgam

/-- **Weighted Caccioppoli-type inequality with negative exponents.** For a strictly convex `C²`
integrand $g : \mathbb{R}^n \to \mathbb{R}$, a local minimizer
$u \in L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$, a cutoff
$\eta \in C_c^\infty(V)$ ($0 \le \eta \le 1$, $\overline{V} \subseteq D$), an integer $l \ge 1$,
and any real exponent $\beta > -1/2$,
$$\int_V D^2 g(\nabla u)(\nabla \partial_i u, \nabla \partial_i u)\,\eta^{2l}\,
\Gamma^\beta(|\partial_i u|)\,dx \le \frac{4l^2}{(\min\{1, 1 + 2\beta\})^2}
\int_V D^2 g(\nabla u)(\nabla \eta, \nabla \eta)\,\eta^{2l-2}\,
\Gamma^{1+\beta}(|\partial_i u|)\,dx.$$ -/
theorem weighted_caccioppoli_neg_exp {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_conv : ∀ Z Y : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ g) Z Y Y)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsGeneralLocalMinimizer g D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1))
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) {β : ℝ} (hβ : -(1 / 2 : ℝ) < β) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) ≤
      (4 * (l : ℝ) ^ 2 / (min 1 (1 + 2 * β)) ^ 2) *
        ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
            (gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x)
            (gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  obtain ⟨Mu, hMu0, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
  -- Identify `W1p.value di x = W1p.gradient u x i` a.e. on `V`.
  have hdi_val_eq : (W1p.value di : E → ℝ) =ᵐ[volume.restrict Vs] fun x ↦ W1p.gradient u x i := by
    have hweak_u : HasWeakLineDerivOn volume V (Wkp.value 2 u22)
        (fun x ↦ W1p.gradient u x i) (EuclideanSpace.single i 1) := by
      have hw1 := ((W1p.hasWeakFDerivOn (W1p.restrictL hV_sub_D u)).congr_ae
        ((W1p.value_restrictL_ae hV_sub_D u).trans hu22.symm)).hasWeakLineDerivOn
        (EuclideanSpace.single i 1)
      refine hw1.congr_ae_deriv ?_
      filter_upwards [W1p.gradient_restrictL_ae (mu := volume) (p := 1) hV_sub_D u] with x hx
      rw [innerSL_apply_apply, hx, EuclideanSpace.inner_single_right]
      simp
    exact hdi.ae_eq hweak_u
  have hdi_bound : ∀ᵐ x ∂volume.restrict Vs, W1p.value di x ∈ Icc (-Mu) Mu := by
    filter_upwards [hdi_val_eq, hgrad_u_bound] with x h1 h2
    rw [h1, mem_Icc, ← abs_le]
    exact (abs_le_norm_piLp (W1p.gradient u x) i).trans h2
  -- Truncate `caccioppoliTestFun β` outside `[-Mu, Mu]` so its derivative is bounded.
  obtain ⟨G', N, hG'_c1, hG'_lip, hG'_eq, hG'_deriv⟩ :=
    exists_contDiff_with_bounded_deriv_eq_on_Icc (contDiff_caccioppoliTestFun β (m := 2)) hMu0
  -- Construct `ψ = η^(2l) * G'(di) ∈ W^{1,2}_0(V)`.
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let ηpow : 𝓓(V, ℝ) :=
    ⟨fun x ↦ (η x) ^ (2 * l), (η.contDiff.pow (2 * l)),
      HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun x hx ↦ by
        rw [Function.mem_support] at hx
        exact subset_tsupport _ fun h0 ↦ hx (by simp [h0, show 2 * l ≠ 0 by omega]),
      (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ by
        simp [h0, show 2 * l ≠ 0 by omega] at hx)
        (isClosed_tsupport (η : E → ℝ))).trans η.tsupport_subset⟩
  have hηpow_eval : ∀ y, ηpow y = (η y) ^ (2 * l) := fun _ ↦ rfl
  let ψ : W1p volume V 2 := W1p.testFunctionSMulComp h2_ne_top ηpow hG'_c1 hG'_lip di
  have hψ_mem : ψ ∈ w1p0Submodule volume V 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact h2_ne_top η.hasCompactSupport η.tsupport_subset ?_
    filter_upwards [W1p.value_testFunctionSMulComp_ae h2_ne_top ηpow hG'_c1 hG'_lip di]
      with x hx hxK
    have hηx : (η : E → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxK).self_of_nhds
    rw [hx, hηpow_eval, hηx]
    simp [show 2 * l ≠ 0 by omega]
  have hEL2 := second_variation_eulerLagrange hg hreg hmin hVD hu22 i hdi hψ_mem
  have hgrad_ψ : ∀ᵐ x ∂volume.restrict Vs,
      W1p.gradient ψ x =
        ((η x) ^ (2 * l) * deriv (caccioppoliTestFun β) (W1p.gradient u x i)) •
          W1p.gradient di x +
        (caccioppoliTestFun β (W1p.gradient u x i) *
          (2 * (l : ℝ) * (η x) ^ (2 * l - 1))) • gradient (η : E → ℝ) x := by
    have hd_ηpow : ∀ x, gradient (ηpow : E → ℝ) x =
        (2 * (l : ℝ) * (η x) ^ (2 * l - 1)) • gradient (η : E → ℝ) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * l))
          (((2 * l : ℕ) : ℝ) * (η x) ^ (2 * l - 1)) (η x) :=
        hasDerivAt_pow (2 * l) (η x)
      have hd2 : fderiv ℝ (fun y ↦ (η y) ^ (2 * l)) x =
          (((2 * l : ℕ) : ℝ) * (η x) ^ (2 * l - 1)) • fderiv ℝ (η : E → ℝ) x :=
        (hd1.comp_hasFDerivAt x (η.contDiff.differentiable (by decide) x).hasFDerivAt).fderiv
      refine (InnerProductSpace.toDual ℝ E).injective ?_
      ext w
      have hcoe : (ηpow : E → ℝ) = fun y ↦ (η y) ^ (2 * l) := rfl
      simp only [toDual_gradient, hcoe, hd2, map_smul, smul_apply, smul_eq_mul]
      push_cast
      ring
    filter_upwards [W1p.gradient_testFunctionSMulComp_ae h2_ne_top ηpow hG'_c1 hG'_lip di,
      hdi_bound, hdi_val_eq] with x hgx hxb hxv
    rw [hgx, hd_ηpow x, hηpow_eval]
    rw [hG'_eq _ hxb, hG'_deriv _ hxb, hxv, smul_smul]
  -- Pointwise Caccioppoli estimate via symmetric positive-definite Cauchy–Schwarz and Young.
  let κ : ℝ := min 1 (1 + 2 * β)
  have hκ : 0 < κ := lt_min zero_lt_one (by linarith)
  have hD2_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg).2.2.continuous_fderiv one_ne_zero
  obtain ⟨LD2, hLD2⟩ := (isCompact_closedBall (0 : E) Mu).exists_bound_of_continuousOn
    hD2_cont.continuousOn
  let M2 : ℝ := max LD2 1
  have hD2_bound : ∀ᵐ x ∂volume.restrict Vs, ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ ≤ M2 := by
    filter_upwards [hgrad_u_bound] with x hx
    exact (hLD2 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_left _ _)
  obtain ⟨Mη, _, _, hgradη⟩ :=
    (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
  have hgradη_cont : Continuous (gradient (η : E → ℝ)) := by
    have hfderiv_cont : Continuous (fderiv ℝ (η : E → ℝ)) :=
      ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
        (η.contDiff.of_le (by decide))).2.2.continuous
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfderiv_cont
  have hpt_identity : ∀ᵐ x ∂volume.restrict Vs,
      fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x) =
        (η x) ^ (2 * l) * deriv (caccioppoliTestFun β) (W1p.gradient u x i) *
          fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) +
        2 * (l : ℝ) * (η x) ^ (2 * l - 1) * caccioppoliTestFun β (W1p.gradient u x i) *
          fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
            (gradient (η : E → ℝ) x) := by
    filter_upwards [hgrad_ψ] with x hx
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hpt_ineq : ∀ᵐ x ∂volume.restrict Vs,
      (κ / 2) * (fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) ≤
        fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x) +
        (2 * (l : ℝ) ^ 2 / κ) * (fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x) *
          (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) := by
    filter_upwards [hpt_identity] with x hid
    let s : ℝ := W1p.gradient u x i
    let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun v w ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) v w)
      (fun v₁ v₂ w ↦ by simp) (fun c v w ↦ by simp)
      (fun v w₁ w₂ ↦ by simp) (fun c v w ↦ by simp)
    have hB_symm : ∀ v w, B v w = B w v := fun v w ↦
      (hg.contDiffAt (x := W1p.gradient u x)).isSymmSndFDerivAt (by simp) v w
    have hB_pos : ∀ v, 0 ≤ B v v := fun v ↦ hg_conv (W1p.gradient u x) v
    have hcs := symmetric_bilinear_cauchy_schwarz B hB_symm hB_pos
      (W1p.gradient di x) (gradient (η : E → ℝ) x)
    have hη_pow_eq : ((η x) ^ l) ^ 2 = (η x) ^ (2 * l) := by ring
    have hη_pow_sub : ((η x) ^ (l - 1)) ^ 2 = (η x) ^ (2 * l - 2) := by
      rw [← pow_mul]
      congr 1; omega
    have hη_split : (η x) ^ (2 * l - 1) = (η x) ^ l * (η x) ^ (l - 1) := by
      rw [← pow_add]
      congr 1; omega
    have hgam_abs : gammaWeight |s| = gammaWeight s := gammaWeight_abs s
    have hG_sq : (caccioppoliTestFun β s) ^ 2 ≤ gammaWeight |s| ^ (1 + 2 * β) := by
      rw [caccioppoliTestFun, mul_pow, ← Real.rpow_natCast (gammaWeight s ^ β) 2,
        ← Real.rpow_mul (gammaWeight_pos s).le, hgam_abs]
      have h1 : gammaWeight s ^ (β * 2) * s ^ 2 ≤ gammaWeight s ^ (β * 2) * gammaWeight s :=
        mul_le_mul_of_nonneg_left (sq_le_gammaWeight s) (gammaWeight_rpow_pos _ _).le
      calc
        gammaWeight s ^ (β * 2) * s ^ 2 ≤ gammaWeight s ^ (β * 2) * gammaWeight s := h1
        _ = gammaWeight s ^ (1 + 2 * β) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (gammaWeight s)]
              rw [← Real.rpow_add (gammaWeight_pos s)]; congr 1; ring
    let A : ℝ := (η x) ^ l * gammaWeight |s| ^ (β / 2) *
      Real.sqrt (B (W1p.gradient di x) (W1p.gradient di x))
    let C : ℝ := (η x) ^ (l - 1) * gammaWeight |s| ^ ((1 + β) / 2) *
      Real.sqrt (B (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x))
    have hA_sq : A ^ 2 = B (W1p.gradient di x) (W1p.gradient di x) *
        (η x) ^ (2 * l) * gammaWeight |s| ^ β := by
      dsimp [A]
      rw [mul_pow, mul_pow, hη_pow_eq, Real.sq_sqrt (hB_pos _),
        ← Real.rpow_natCast (gammaWeight |s| ^ (β / 2)) 2,
        ← Real.rpow_mul (gammaWeight_pos |s|).le]
      have hexp : β / 2 * (2 : ℕ) = β := by push_cast; ring
      rw [hexp]; ring
    have hC_sq : C ^ 2 = B (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x) *
        (η x) ^ (2 * l - 2) * gammaWeight |s| ^ (1 + β) := by
      dsimp [C]
      rw [mul_pow, mul_pow, hη_pow_sub, Real.sq_sqrt (hB_pos _),
        ← Real.rpow_natCast (gammaWeight |s| ^ ((1 + β) / 2)) 2,
        ← Real.rpow_mul (gammaWeight_pos |s|).le]
      have hexp : (1 + β) / 2 * (2 : ℕ) = 1 + β := by push_cast; ring
      rw [hexp]; ring
    have hG_abs : |caccioppoliTestFun β s| ≤
        gammaWeight |s| ^ (β / 2) * gammaWeight |s| ^ ((1 + β) / 2) := by
      let R : ℝ := gammaWeight |s| ^ (β / 2) * gammaWeight |s| ^ ((1 + β) / 2)
      have hR : 0 ≤ R :=
        mul_nonneg (gammaWeight_rpow_pos _ _).le (gammaWeight_rpow_pos _ _).le
      have hsq2 : |caccioppoliTestFun β s| ^ 2 ≤ R ^ 2 := by
        dsimp [R]
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (gammaWeight |s| ^ (β / 2)) 2,
          ← Real.rpow_natCast (gammaWeight |s| ^ ((1 + β) / 2)) 2,
          ← Real.rpow_mul (gammaWeight_pos |s|).le, ← Real.rpow_mul (gammaWeight_pos |s|).le,
          ← Real.rpow_add (gammaWeight_pos |s|)]
        have hexp : β / 2 * (2 : ℕ) + (1 + β) / 2 * (2 : ℕ) = 1 + 2 * β := by push_cast; ring
        rw [hexp]
        exact hG_sq
      change |caccioppoliTestFun β s| ≤ R
      nlinarith [abs_nonneg (caccioppoliTestFun β s), hR]
    have hcross : |2 * (l : ℝ) * (η x) ^ (2 * l - 1) * caccioppoliTestFun β s *
        B (W1p.gradient di x) (gradient (η : E → ℝ) x)| ≤ 2 * (l : ℝ) * (A * C) := by
      have hη_nn : 0 ≤ (η x) ^ (2 * l - 1) := pow_nonneg (hη0 x) _
      have hl_nn : (0 : ℝ) ≤ 2 * (l : ℝ) := by positivity
      calc
        |2 * (l : ℝ) * (η x) ^ (2 * l - 1) * caccioppoliTestFun β s *
            B (W1p.gradient di x) (gradient (η : E → ℝ) x)|
          = 2 * (l : ℝ) * (η x) ^ (2 * l - 1) * |caccioppoliTestFun β s| *
              |B (W1p.gradient di x) (gradient (η : E → ℝ) x)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hl_nn hη_nn)]
        _ ≤ 2 * (l : ℝ) * ((η x) ^ l * (η x) ^ (l - 1)) *
              (gammaWeight |s| ^ (β / 2) * gammaWeight |s| ^ ((1 + β) / 2)) *
              (Real.sqrt (B (W1p.gradient di x) (W1p.gradient di x)) *
                Real.sqrt (B (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x))) := by
              rw [hη_split]
              have hη_l1 : 0 ≤ (η x) ^ l := pow_nonneg (hη0 x) _
              have hη_l2 : 0 ≤ (η x) ^ (l - 1) := pow_nonneg (hη0 x) _
              have hl_eta : 0 ≤ 2 * (l : ℝ) * ((η x) ^ l * (η x) ^ (l - 1)) :=
                mul_nonneg hl_nn (mul_nonneg hη_l1 hη_l2)
              have hg1 : 0 ≤ gammaWeight |s| ^ (β / 2) := (gammaWeight_rpow_pos _ _).le
              have hg2 : 0 ≤ gammaWeight |s| ^ ((1 + β) / 2) := (gammaWeight_rpow_pos _ _).le
              have hleft : 2 * (l : ℝ) * ((η x) ^ l * (η x) ^ (l - 1)) * |caccioppoliTestFun β s| ≤
                  2 * (l : ℝ) * ((η x) ^ l * (η x) ^ (l - 1)) *
                    (gammaWeight |s| ^ (β / 2) * gammaWeight |s| ^ ((1 + β) / 2)) :=
                mul_le_mul_of_nonneg_left hG_abs hl_eta
              have hleft_nn : 0 ≤ 2 * (l : ℝ) * ((η x) ^ l * (η x) ^ (l - 1)) *
                  (gammaWeight |s| ^ (β / 2) * gammaWeight |s| ^ ((1 + β) / 2)) :=
                mul_nonneg hl_eta (mul_nonneg hg1 hg2)
              exact mul_le_mul hleft hcs (abs_nonneg _) hleft_nn
        _ = 2 * (l : ℝ) * (A * C) := by dsimp [A, C]; ring
    have hyoung : 2 * (l : ℝ) * (A * C) ≤ (κ / 2) * A ^ 2 + (2 * (l : ℝ) ^ 2 / κ) * C ^ 2 := by
      have h1 : Real.sqrt (κ / 2) ^ 2 = κ / 2 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / κ) ^ 2 = 2 / κ := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (κ / 2) * Real.sqrt (2 / κ) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show κ / 2 * (2 / κ) = 1 by field_simp [hκ.ne'],
          Real.sqrt_one]
      have hsq_nn : 0 ≤ (Real.sqrt (κ / 2) * A - Real.sqrt (2 / κ) * (l : ℝ) * C) ^ 2 :=
        sq_nonneg _
      have hexp_sq : (Real.sqrt (κ / 2) * A - Real.sqrt (2 / κ) * (l : ℝ) * C) ^ 2 =
          (κ / 2) * A ^ 2 + (2 * (l : ℝ) ^ 2 / κ) * C ^ 2 - 2 * (l : ℝ) * (A * C) := by
        calc
          (Real.sqrt (κ / 2) * A - Real.sqrt (2 / κ) * (l : ℝ) * C) ^ 2
            = Real.sqrt (κ / 2) ^ 2 * A ^ 2 + Real.sqrt (2 / κ) ^ 2 * (l : ℝ) ^ 2 * C ^ 2 -
                2 * (Real.sqrt (κ / 2) * Real.sqrt (2 / κ)) * (l : ℝ) * (A * C) := by ring
          _ = (κ / 2) * A ^ 2 + (2 * (l : ℝ) ^ 2 / κ) * C ^ 2 - 2 * (l : ℝ) * (A * C) := by
                rw [h1, h2, h3]; ring
      linarith
    have hlow_deriv := lower_bound_deriv_caccioppoliTestFun hβ s
    rw [← hgam_abs] at hlow_deriv
    have hmain_pos : κ * (B (W1p.gradient di x) (W1p.gradient di x) *
          (η x) ^ (2 * l) * gammaWeight |s| ^ β) ≤
        (η x) ^ (2 * l) * deriv (caccioppoliTestFun β) s *
          B (W1p.gradient di x) (W1p.gradient di x) := by
      have hprod_nn : 0 ≤ (η x) ^ (2 * l) * B (W1p.gradient di x) (W1p.gradient di x) :=
        mul_nonneg (pow_nonneg (hη0 x) _) (hB_pos _)
      calc
        κ * (B (W1p.gradient di x) (W1p.gradient di x) * (η x) ^ (2 * l) * gammaWeight |s| ^ β)
          = (κ * gammaWeight |s| ^ β) *
              ((η x) ^ (2 * l) * B (W1p.gradient di x) (W1p.gradient di x)) := by ring
        _ ≤ deriv (caccioppoliTestFun β) s *
              ((η x) ^ (2 * l) * B (W1p.gradient di x) (W1p.gradient di x)) :=
              mul_le_mul_of_nonneg_right hlow_deriv hprod_nn
        _ = (η x) ^ (2 * l) * deriv (caccioppoliTestFun β) s *
              B (W1p.gradient di x) (W1p.gradient di x) := by ring
    have habs_cross := neg_abs_le (2 * (l : ℝ) * (η x) ^ (2 * l - 1) *
      caccioppoliTestFun β s * B (W1p.gradient di x) (gradient (η : E → ℝ) x))
    dsimp only [s, B, LinearMap.mk₂_apply] at hmain_pos hcross hA_sq hC_sq habs_cross ⊢
    rw [← hA_sq] at hmain_pos ⊢
    rw [← hC_sq]
    linarith [hid, hcross, hyoung, habs_cross, hmain_pos]
  -- Integrate `hpt_ineq` over `V` using `hEL2`.
  have hint_lhs : IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) (volume.restrict Vs) := by
      have h1 := hD2_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
      have h1a := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.prodMk (Lp.aestronglyMeasurable (W1p.gradient di)))
      have h1b := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1a.prodMk (Lp.aestronglyMeasurable (W1p.gradient di)))
      have h2 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * l)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * l)).continuous.aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ β)
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      exact (h1b.mul h2).mul h3
    refine (((Lp.memLp (W1p.gradient di)).norm.integrable_sq).const_mul
      (M2 * gammaWeight Mu ^ max β 0)).mono' hmeas ?_
    filter_upwards [hD2_bound, hgrad_u_bound] with x hD2x hux
    have hη_le1 : |(η x) ^ (2 * l)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hη0 x) _)]
      exact pow_le_one₀ (hη0 x) (hη1 x)
    have hgam_le : gammaWeight |W1p.gradient u x i| ^ β ≤ gammaWeight Mu ^ max β 0 := by
      have h1 : gammaWeight |W1p.gradient u x i| ^ β ≤ gammaWeight |W1p.gradient u x i| ^ max β 0 :=
        gammaWeight_rpow_le_gammaWeight_rpow (le_max_left β 0) _
      have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hi_le : |W1p.gradient u x i| ≤ Mu :=
          (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
        nlinarith [sq_abs (W1p.gradient u x i), abs_nonneg (W1p.gradient u x i)]
      exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right β 0))
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
    calc
      |fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x)| *
          |(η x) ^ (2 * l)| * gammaWeight |W1p.gradient u x i| ^ β
        ≤ (M2 * ‖W1p.gradient di x‖ ^ 2) * 1 * gammaWeight Mu ^ max β 0 := by
            refine mul_le_mul (mul_le_mul ?_ hη_le1 (abs_nonneg _) (by positivity))
              hgam_le (gammaWeight_rpow_pos _ _).le (by positivity)
            calc
              |fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x)|
                = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x)
                    (W1p.gradient di x)‖ := (Real.norm_eq_abs _).symm
              _ ≤ (‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ * ‖W1p.gradient di x‖) *
                    ‖W1p.gradient di x‖ :=
                    (ContinuousLinearMap.le_opNorm _ _).trans
                      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                        (norm_nonneg _))
              _ = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ * ‖W1p.gradient di x‖ ^ 2 := by ring
              _ ≤ M2 * ‖W1p.gradient di x‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right hD2x (sq_nonneg _)
      _ = M2 * gammaWeight Mu ^ max β 0 * ‖W1p.gradient di x‖ ^ 2 := by ring
  have hint_rhs : IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
        (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x) *
        (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)
          (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x) *
          (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β))
        (volume.restrict Vs) := by
      have h1 := hD2_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
      have h1a := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.prodMk hgradη_cont.aestronglyMeasurable)
      have h1b := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1a.prodMk hgradη_cont.aestronglyMeasurable)
      have h2 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * l - 2)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * l - 2)).continuous.aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + β))
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      exact (h1b.mul h2).mul h3
    refine ((integrableOn_const (C := M2 * Mη ^ 2 * gammaWeight Mu ^ max (1 + β) 0)
      (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_)
    filter_upwards [hD2_bound, hgrad_u_bound] with x hD2x hux
    have hη_le1 : |(η x) ^ (2 * l - 2)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hη0 x) _)]
      exact pow_le_one₀ (hη0 x) (hη1 x)
    have hgam_le : gammaWeight |W1p.gradient u x i| ^ (1 + β) ≤
        gammaWeight Mu ^ max (1 + β) 0 := by
      have h1 : gammaWeight |W1p.gradient u x i| ^ (1 + β) ≤
          gammaWeight |W1p.gradient u x i| ^ max (1 + β) 0 :=
        gammaWeight_rpow_le_gammaWeight_rpow (le_max_left (1 + β) 0) _
      have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
        rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
        have hi_le : |W1p.gradient u x i| ≤ Mu :=
          (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
        nlinarith [sq_abs (W1p.gradient u x i), abs_nonneg (W1p.gradient u x i)]
      exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right (1 + β) 0))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
    calc
      |fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (gradient (η : E → ℝ) x) (gradient (η : E → ℝ) x)| *
          |(η x) ^ (2 * l - 2)| * gammaWeight |W1p.gradient u x i| ^ (1 + β)
        ≤ (M2 * Mη ^ 2) * 1 * gammaWeight Mu ^ max (1 + β) 0 := by
            refine mul_le_mul (mul_le_mul ?_ hη_le1 (abs_nonneg _) (by positivity))
              hgam_le (gammaWeight_rpow_pos _ _).le (by positivity)
            calc
              |fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (gradient (η : E → ℝ) x)
                  (gradient (η : E → ℝ) x)|
                = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (gradient (η : E → ℝ) x)
                    (gradient (η : E → ℝ) x)‖ := (Real.norm_eq_abs _).symm
              _ ≤ (‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ * ‖gradient (η : E → ℝ) x‖) *
                    ‖gradient (η : E → ℝ) x‖ :=
                    (ContinuousLinearMap.le_opNorm _ _).trans
                      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                        (norm_nonneg _))
              _ ≤ (M2 * Mη) * Mη := by
                    gcongr
                    · exact hgradη x
                    · exact hgradη x
              _ = M2 * Mη ^ 2 := by ring
      _ = M2 * Mη ^ 2 * gammaWeight Mu ^ max (1 + β) 0 := by ring
  have hint_EL : IntegrableOn
      (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x))
      Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x))
        (volume.restrict Vs) := by
      have h1 := hD2_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
      have h1a := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.prodMk (Lp.aestronglyMeasurable (W1p.gradient di)))
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1a.prodMk (Lp.aestronglyMeasurable (W1p.gradient ψ)))
    have hdom_mul : IntegrableOn (fun x ↦ ‖W1p.gradient di x‖ * ‖W1p.gradient ψ x‖) Vs volume := by
      refine (((Lp.memLp (W1p.gradient di)).norm.integrable_sq).add
        ((Lp.memLp (W1p.gradient ψ)).norm.integrable_sq)).mono'
        ((Lp.aestronglyMeasurable (W1p.gradient di)).norm.mul
          (Lp.aestronglyMeasurable (W1p.gradient ψ)).norm) ?_
      filter_upwards with x
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖W1p.gradient di x‖ - ‖W1p.gradient ψ x‖)]
    refine (hdom_mul.const_mul M2).mono' hmeas ?_
    filter_upwards [hD2_bound] with x hx
    calc
      ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient ψ x)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ * ‖W1p.gradient di x‖) *
            ‖W1p.gradient ψ x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ g) (W1p.gradient u x)‖ *
            (‖W1p.gradient di x‖ * ‖W1p.gradient ψ x‖) := by ring
      _ ≤ M2 * (‖W1p.gradient di x‖ * ‖W1p.gradient ψ x‖) :=
            mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint_mono := integral_mono_ae (hint_lhs.const_mul (κ / 2))
    (hint_EL.add (hint_rhs.const_mul (2 * (l : ℝ) ^ 2 / κ))) hpt_ineq
  simp only [Pi.add_apply] at hint_mono
  rw [integral_const_mul, integral_add hint_EL (hint_rhs.const_mul _),
    integral_const_mul, hEL2, zero_add] at hint_mono
  have hfinal := (mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr (by positivity : 0 ≤ κ / 2)))
  have hcancel1 : (κ / 2)⁻¹ * ((κ / 2) *
      ∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) =
      ∫ x in Vs, fderiv ℝ (fderiv ℝ g) (W1p.gradient u x) (W1p.gradient di x) (W1p.gradient di x) *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β := by
    field_simp [hκ.ne']
  have hcancel2 : (κ / 2)⁻¹ * (2 * (l : ℝ) ^ 2 / κ) = 4 * (l : ℝ) ^ 2 / κ ^ 2 := by
    field_simp [hκ.ne']
    ring
  rw [hcancel1, ← mul_assoc, hcancel2] at hfinal
  exact hfinal

/-- **Splitting-integrand specialization of the weighted Caccioppoli inequality.** When
$f(Z) = \sum_{j=1}^n f_j(Z_j)$ with $f_j \in C^2(\mathbb{R})$ and $f_j''(t) \ge 0$, and
$\|\nabla \eta(x)\| \le c_\eta / r$ on $V$,
$$\int_V f_i''(\partial_i u) |\partial_i \partial_i u|^2 \eta^{2l} \Gamma^\beta(|\partial_i u|)\,dx
\le \frac{4 l^2 c_\eta^2}{r^2 (\min\{1, 1 + 2\beta\})^2}
\sum_{j=1}^n \int_V f_j''(\partial_j u) \eta^{2l-2} \Gamma^{1+\beta}(|\partial_i u|)\,dx.$$ -/
theorem splitting_weighted_caccioppoli {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf_c2 : ∀ j, ContDiff ℝ 2 (f j))
    (hf_pos : ∀ j t, 0 ≤ deriv (deriv (f j)) t)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsLocalMinimizer f D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u22 : Wkp volume V 2 2}
    (hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)
    (i : Fin n) {di : W1p volume V 2}
    (hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
      (EuclideanSpace.single i 1))
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (_hcη : 0 ≤ cη) (_hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {l : ℕ} (hl : 1 ≤ l) {β : ℝ} (hβ : -(1 / 2 : ℝ) < β) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) ≤
      (4 * (l : ℝ) ^ 2 * (cη / r) ^ 2 / (min 1 (1 + 2 * β)) ^ 2) *
        ∑ j : Fin n, ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          deriv (deriv (f j)) (W1p.gradient u x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hD2_split : ∀ Z A B : E,
      fderiv ℝ (fderiv ℝ (splittingIntegrand f)) Z A B =
        ∑ j : Fin n, deriv (deriv (f j)) (Z j) * A j * B j := by
    intro Z A B
    have hf1 : ∀ Y : E, fderiv ℝ (splittingIntegrand f) Y =
        ∑ j : Fin n, deriv (f j) (Y j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := by
      intro Y
      have hspl : splittingIntegrand f = fun W : E ↦ ∑ j ∈ Finset.univ, f j (W j) :=
        funext fun W ↦ splittingIntegrand_def f W
      have hsum : HasFDerivAt (fun W : E ↦ ∑ j ∈ Finset.univ, f j (W j))
          (∑ j ∈ Finset.univ,
            deriv (f j) (Y j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) Y := by
        refine HasFDerivAt.fun_sum fun j _ ↦ ?_
        have hd1 : HasDerivAt (f j) (deriv (f j) (Y j)) (Y j) :=
          ((hf_c2 j).differentiable (by decide) (Y j)).hasDerivAt
        exact hd1.comp_hasFDerivAt Y (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt
      rw [hspl, hsum.fderiv]
    have hfun : fderiv ℝ (splittingIntegrand f) =
        fun Y : E ↦ ∑ j ∈ Finset.univ, deriv (f j) (Y j) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := funext hf1
    have hsum2 : HasFDerivAt
        (fun Y : E ↦ ∑ j ∈ Finset.univ, deriv (f j) (Y j) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j))
        (∑ j ∈ Finset.univ,
          (deriv (deriv (f j)) (Z j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) Z := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hcj : ContDiff ℝ 1 (deriv (f j)) :=
        ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 j)).2.2
      have hd1 : HasDerivAt (deriv (f j)) (deriv (deriv (f j)) (Z j)) (Z j) :=
        (hcj.differentiable one_ne_zero (Z j)).hasDerivAt
      exact (hd1.comp_hasFDerivAt Z
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt).smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)
    rw [hfun, hsum2.fderiv]
    simp
  have hcacc := weighted_caccioppoli_neg_exp (contDiff_splittingIntegrand hf_c2)
    (fun Z Y ↦ by
      rw [hD2_split]
      exact Finset.sum_nonneg fun j _ ↦ by
        have hsq : 0 ≤ (Y j) ^ 2 := sq_nonneg _
        nlinarith [hf_pos j (Z j)])
    hreg hmin.toIsGeneralLocalMinimizer hVD hV_fin hu22 i hdi η hη0 hη1 hl hβ
  simp_rw [hD2_split] at hcacc
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  obtain ⟨Mu, _, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
  have hgradη_cont : Continuous (gradient (η : E → ℝ)) := by
    have hfderiv_cont : Continuous (fderiv ℝ (η : E → ℝ)) :=
      ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
        (η.contDiff.of_le (by decide))).2.2.continuous
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfderiv_cont
  have hlhs_le : (∫ x in Vs,
        deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) ≤
      ∫ x in Vs, (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
        W1p.gradient di x j * W1p.gradient di x j) *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β := by
    have hcomp_int : ∀ j : Fin n, IntegrableOn
        (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) * (W1p.gradient di x j) ^ 2 *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) Vs volume := fun j ↦ by
      have hc2_j : Continuous (deriv (deriv (f j))) :=
        (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 j)).2.2).continuous_deriv
          le_rfl
      obtain ⟨Mj, hMj⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
        hc2_j.continuousOn
      have hmeas : AEStronglyMeasurable
          (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) * (W1p.gradient di x j) ^ 2 *
            (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) (volume.restrict Vs) := by
        have h1 := hc2_j.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply j).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h2 := (((continuous_piLp_apply j).pow 2).measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * l)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * l)).continuous.aestronglyMeasurable
        have h4 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ β)
            (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        exact ((h1.mul h2).mul h3).mul h4
      refine (((Lp.memLp (W1p.gradient di)).norm.integrable_sq).const_mul
        (max Mj 0 * gammaWeight Mu ^ max β 0)).mono' hmeas ?_
      filter_upwards [hgrad_u_bound] with x hux
      have hj_mem : W1p.gradient u x j ∈ Icc (-Mu) Mu :=
        abs_le.mp ((abs_le_norm_piLp (W1p.gradient u x) j).trans hux)
      have hi_mem : |W1p.gradient u x i| ≤ Mu :=
        (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
      have hη_le1 : |(η x) ^ (2 * l)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (hη0 x) _)]
        exact pow_le_one₀ (hη0 x) (hη1 x)
      have hgam_le : gammaWeight |W1p.gradient u x i| ^ β ≤ gammaWeight Mu ^ max β 0 := by
        have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left β 0) |W1p.gradient u x i|
        have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
          rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
          nlinarith [sq_abs (W1p.gradient u x i), abs_nonneg (W1p.gradient u x i)]
        exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right β 0))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg (W1p.gradient di x j)),
        abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
      have hdi_sq : (W1p.gradient di x j) ^ 2 ≤ ‖W1p.gradient di x‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_norm_piLp (W1p.gradient di x) j) 2
      calc
        |deriv (deriv (f j)) (W1p.gradient u x j)| * (W1p.gradient di x j) ^ 2 *
            |(η x) ^ (2 * l)| * gammaWeight |W1p.gradient u x i| ^ β
          ≤ max Mj 0 * ‖W1p.gradient di x‖ ^ 2 * 1 * gammaWeight Mu ^ max β 0 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul
                ((hMj _ hj_mem).trans (le_max_left _ _)) hdi_sq (sq_nonneg _) (by positivity))
                hη_le1 (abs_nonneg _) (by positivity))
                hgam_le (gammaWeight_rpow_pos _ _).le (by positivity)
        _ = max Mj 0 * gammaWeight Mu ^ max β 0 * ‖W1p.gradient di x‖ ^ 2 := by ring
    have hsum_eq : (fun x ↦ (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
          W1p.gradient di x j * W1p.gradient di x j) *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β) =
        fun x ↦ ∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
          (W1p.gradient di x j) ^ 2 * (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β := by
      ext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, (setIntegral_finset_sum_helper Finset.univ
      (fun j (x : E) ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
        (W1p.gradient di x j) ^ 2 * (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β)
      (fun j _ ↦ hcomp_int j)).2]
    exact Finset.single_le_sum
      (f := fun j : Fin n ↦ ∫ x in Vs, deriv (deriv (f j)) (W1p.gradient u x j) *
        (W1p.gradient di x j) ^ 2 * (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β)
      (fun j _ ↦ integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (hf_pos j (W1p.gradient u x j)) (sq_nonneg _)) (pow_nonneg (hη0 x) _))
        (gammaWeight_rpow_pos _ _).le)
      (Finset.mem_univ i)
  have hrhs_le : (∫ x in Vs, (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
        gradient (η : E → ℝ) x j * gradient (η : E → ℝ) x j) *
        (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) ≤
      (cη / r) ^ 2 * ∑ j : Fin n, ∫ x in Vs,
        deriv (deriv (f j)) (W1p.gradient u x j) *
          (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
    have hcomp_rhs : ∀ j : Fin n, IntegrableOn
        (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
          (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) Vs volume := fun j ↦ by
      have hc2_j : Continuous (deriv (deriv (f j))) :=
        (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 j)).2.2).continuous_deriv
          le_rfl
      obtain ⟨Mj, hMj⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
        hc2_j.continuousOn
      have hmeas : AEStronglyMeasurable
          (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β))
          (volume.restrict Vs) := by
        have h1 := hc2_j.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply j).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h2 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * l - 2)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * l - 2)).continuous.aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + β))
            (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        exact (h1.mul h2).mul h3
      refine ((integrableOn_const (C := max Mj 0 * gammaWeight Mu ^ max (1 + β) 0)
        (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_)
      filter_upwards [hgrad_u_bound] with x hux
      have hj_mem : W1p.gradient u x j ∈ Icc (-Mu) Mu :=
        abs_le.mp ((abs_le_norm_piLp (W1p.gradient u x) j).trans hux)
      have hi_mem : |W1p.gradient u x i| ≤ Mu :=
        (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
      have hη_le1 : |(η x) ^ (2 * l - 2)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (hη0 x) _)]; exact pow_le_one₀ (hη0 x) (hη1 x)
      have hgam_le : gammaWeight |W1p.gradient u x i| ^ (1 + β) ≤
          gammaWeight Mu ^ max (1 + β) 0 := by
        have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left (1 + β) 0) |W1p.gradient u x i|
        have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
          rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
          nlinarith [sq_abs (W1p.gradient u x i), abs_nonneg (W1p.gradient u x i)]
        exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right (1 + β) 0))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
      calc
        |deriv (deriv (f j)) (W1p.gradient u x j)| *
            |(η x) ^ (2 * l - 2)| * gammaWeight |W1p.gradient u x i| ^ (1 + β)
          ≤ max Mj 0 * 1 * gammaWeight Mu ^ max (1 + β) 0 := by
              refine mul_le_mul (mul_le_mul
                ((hMj _ hj_mem).trans (le_max_left _ _)) hη_le1 (abs_nonneg _) (by positivity))
                hgam_le (gammaWeight_rpow_pos _ _).le (by positivity)
        _ = max Mj 0 * gammaWeight Mu ^ max (1 + β) 0 := by ring
    have hcomp_rhs_η : ∀ j : Fin n, IntegrableOn
        (fun x ↦ deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
          gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β))
        Vs volume := fun j ↦ by
      refine ((hcomp_rhs j).const_mul ((cη / r) ^ 2)).mono' ?_ ?_
      · have hc2_j : Continuous (deriv (deriv (f j))) :=
          (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 j)).2.2).continuous_deriv
            le_rfl
        have h1 := hc2_j.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply j).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h2 : AEStronglyMeasurable (fun x ↦ gradient (η : E → ℝ) x j) (volume.restrict Vs) :=
          ((continuous_piLp_apply j).comp hgradη_cont).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * l - 2)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * l - 2)).continuous.aestronglyMeasurable
        have h4 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + β))
            (volume.restrict Vs) :=
          (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
            fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        exact (((h1.mul h2).mul h2).mul h3).mul h4
      · filter_upwards with x
        have hsq_η : (gradient (η : E → ℝ) x j) ^ 2 ≤ (cη / r) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_le_norm_piLp (gradient (η : E → ℝ) x) j).trans (hgradη x)) 2
        have hpos_rest : 0 ≤ deriv (deriv (f j)) (W1p.gradient u x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
          have := hf_pos j (W1p.gradient u x j)
          have := pow_nonneg (hη0 x) (2 * l - 2)
          have := (gammaWeight_rpow_pos (1 + β) |W1p.gradient u x i|).le
          positivity
        rw [Real.norm_of_nonneg (by
          have : deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
              gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) *
              gammaWeight |W1p.gradient u x i| ^ (1 + β) =
              (gradient (η : E → ℝ) x j) ^ 2 * (deriv (deriv (f j)) (W1p.gradient u x j) *
              (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) := by ring
          rw [this]; exact mul_nonneg (sq_nonneg _) hpos_rest)]
        calc
          deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
              gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) *
              gammaWeight |W1p.gradient u x i| ^ (1 + β)
            = (gradient (η : E → ℝ) x j) ^ 2 * (deriv (deriv (f j)) (W1p.gradient u x j) *
                (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) := by ring
          _ ≤ (cη / r) ^ 2 * (deriv (deriv (f j)) (W1p.gradient u x j) *
                (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) :=
                mul_le_mul_of_nonneg_right hsq_η hpos_rest
    have hsum_eq : (fun x ↦ (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
          gradient (η : E → ℝ) x j * gradient (η : E → ℝ) x j) *
          (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) =
        fun x ↦ ∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
          gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
      ext x
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq, (setIntegral_finset_sum_helper Finset.univ
      (fun j (x : E) ↦ deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
        gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β))
      (fun j _ ↦ hcomp_rhs_η j)).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hcomp_rhs_η j) ((hcomp_rhs j).const_mul ((cη / r) ^ 2)) fun x ↦ ?_
    have hsq_η : (gradient (η : E → ℝ) x j) ^ 2 ≤ (cη / r) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_le_norm_piLp (gradient (η : E → ℝ) x) j).trans (hgradη x)) 2
    have hpos_rest : 0 ≤ deriv (deriv (f j)) (W1p.gradient u x j) *
        (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by
      have := hf_pos j (W1p.gradient u x j)
      have := pow_nonneg (hη0 x) (2 * l - 2)
      have := (gammaWeight_rpow_pos (1 + β) |W1p.gradient u x i|).le
      positivity
    calc
      deriv (deriv (f j)) (W1p.gradient u x j) * gradient (η : E → ℝ) x j *
          gradient (η : E → ℝ) x j * (η x) ^ (2 * l - 2) *
          gammaWeight |W1p.gradient u x i| ^ (1 + β)
        = (gradient (η : E → ℝ) x j) ^ 2 * (deriv (deriv (f j)) (W1p.gradient u x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) := by ring
      _ ≤ (cη / r) ^ 2 * (deriv (deriv (f j)) (W1p.gradient u x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) :=
            mul_le_mul_of_nonneg_right hsq_η hpos_rest
  calc
    (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β)
      ≤ ∫ x in Vs, (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
          W1p.gradient di x j * W1p.gradient di x j) *
          (η x) ^ (2 * l) * gammaWeight |W1p.gradient u x i| ^ β := hlhs_le
    _ ≤ (4 * (l : ℝ) ^ 2 / (min 1 (1 + 2 * β)) ^ 2) *
          ∫ x in Vs, (∑ j : Fin n, deriv (deriv (f j)) (W1p.gradient u x j) *
            gradient (η : E → ℝ) x j * gradient (η : E → ℝ) x j) *
            (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := hcacc
    _ ≤ (4 * (l : ℝ) ^ 2 / (min 1 (1 + 2 * β)) ^ 2) *
          ((cη / r) ^ 2 * ∑ j : Fin n, ∫ x in Vs,
            deriv (deriv (f j)) (W1p.gradient u x j) *
              (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β)) :=
          mul_le_mul_of_nonneg_left hrhs_le (by positivity)
    _ = (4 * (l : ℝ) ^ 2 * (cη / r) ^ 2 / (min 1 (1 + 2 * β)) ^ 2) *
          ∑ j : Fin n, ∫ x in Vs,
            deriv (deriv (f j)) (W1p.gradient u x j) *
              (η x) ^ (2 * l - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β) := by ring

end WeightedCaccioppoli

end Papers.arxiv_2301_01072
