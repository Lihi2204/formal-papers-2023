module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Davide Evangelista, Stefano
   Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li, "A Data-Dependent Regularization
   Method Based on the Graph Laplacian", arXiv:2312.16936v2 (arXiv:2312.16936),
   https://arxiv.org/abs/2312.16936, DOI: https://doi.org/10.1137/23m162750x, SIAM Journal on
   Scientific Computing. Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2312_16936.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularization Convergence, Uniform Coercivity, and Fixed-Parameter Stability for `graphLa+Ψ`

This module formalizes the induced graph-Laplacian perturbation estimates, uniform coercivity,
asymptotic regularization convergence ($\delta \to 0^+$), and fixed-parameter data-perturbation
stability of the `graphLa+Ψ` variational method from Davide Bianchi, Davide Evangelista, Stefano
Aleotti, Marco Donatelli, Elena Loli Piccolomini, and Wenbin Li, *A Data-Dependent Regularization
Method Based on the Graph Laplacian*, `arXiv:2312.16936v2` (`arXiv:2312.16936`), under standard Lean
axioms.

## Main declarations

- **Explicit two-point $\ell^1$ and $\ell^r$ perturbation bounds and operator convergence**:
  `ncard_support_eq_card_filter`, `norm_inducedLaplacianL1_sub_apply_le_explicit`,
  `tendsto_inducedLaplacianL1_of_tendsto`, `tendsto_inducedLaplacianLp_of_tendsto`,
  `lem_stability`, `lem_stability_seq`, `rem_constant_c_const_measure`.
- **Uniform coercivity on the orthogonal complement of the invariant null space**:
  `lem_uniform_coercivity_proj_bound`, `lem_uniform_coercivity`.
- **Regularization convergence as $\delta \to 0^+$ ($\ell^1$ and general $\ell^r$)**:
  `thm_convergence_of_subseq`, `thm_convergence`, `thm_convergence_of_unique`,
  `thm_convergence_lp`.
- **Functional comparison inequality, erratum counterexample, and fixed-parameter stability**:
  `lemma_Gamma_inequalities`, `lemma_Gamma_inequalities_of_le_one`,
  `counterexample_lemma_Gamma_inequalities_unscaled`, `lemma_Lapl_bound`,
  `thm_stability_of_subseq`, `thm_stability`, `thm_stability_of_unique`, `thm_stability_lp`.

## Source correspondence

From `arXiv:2312.16936` (`revised2_graphLa+.tex`, `arXiv:2312.16936v2`):
- `\label{lem:stability}`, `\label{eq:lem:stability6}`–`\label{eq:lem:stability5}`
  (`SECTION_appendix.tex:130-209`): `norm_inducedLaplacianL1_sub_apply_le_explicit`,
  `tendsto_inducedLaplacianL1_of_tendsto`, `lem_stability`, `lem_stability_seq`.
- `\label{rem:constant_c}` (`SECTION_appendix.tex:212-217`): `rem_constant_c_const_measure`.
- `\label{lem:uniform_coercivity}` (`SECTION_appendix.tex:235-259`):
  `lem_uniform_coercivity_proj_bound`, `lem_uniform_coercivity`.
- `\label{thm:convergence}`, `\label{eq:thm:convergence:b}`
  (`SECTION_regularization.tex:58, 158-178`, proof `SECTION_appendix.tex:269-301`):
  `thm_convergence_of_subseq`, `thm_convergence`, `thm_convergence_of_unique`,
  `thm_convergence_lp`.
- `\label{lemma:Gamma_inequalities}` (`SECTION_appendix.tex:327-338`):
  `lemma_Gamma_inequalities`, `lemma_Gamma_inequalities_of_le_one`,
  `counterexample_lemma_Gamma_inequalities_unscaled`.
- `\label{lemma:Lapl_bound}` (`SECTION_appendix.tex:341-350`): `lemma_Lapl_bound`.
- `\label{thm:stability}` (`SECTION_regularization.tex:58, 183-195`, proof
  `SECTION_appendix.tex:353-370`): `thm_stability_of_subseq`, `thm_stability`,
  `thm_stability_of_unique`, `thm_stability_lp`.

## Formalization Notes

In `SECTION_appendix.tex:327-338` (`\label{lemma:Gamma_inequalities}`, Lemma A.7 of
`arXiv:2312.16936v2`), the final step omits the regularization factor $\alpha > 0$ on the
Laplacian-difference term $\|(\Delta_{\Psi^{\delta_{k_1}}_{\Theta_{k_1}}} -
\Delta_{\Psi^{\delta_{k_2}}_{\Theta_{k_2}}}) x\|_1$. For $\alpha > 1$, the unscaled inequality can
fail under all standing hypotheses of the paper, as proved on `EuclideanSpace ℝ (Fin 2)` in
`counterexample_lemma_Gamma_inequalities_unscaled`. The sharp $\alpha$-scaled bound is proved in
`lemma_Gamma_inequalities`, which suffices without change for Theorem 3.16 (`thm_stability`). See
`README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2312_16936

open Filter Set Topology WeightedGraph
open scoped ENNReal NNReal

/-! ### 1. Explicit Two-Point $\ell^1$ Perturbation Bounds and Operator Convergence -/

section PerturbationAndStabilityLemma

variable {Θ_space P Y : Type*}

/-- Equivalence between `Set.ncard` of the non-zero edge-weight support attached to $q \in P$ and
the cardinality of the corresponding filtered `Finset.univ`. -/
theorem ncard_support_eq_card_filter [Fintype P] (wd : P → P → ℝ) (q : P)
    [DecidablePred fun p : P ↦ wd p q ≠ 0] :
    Set.ncard {p : P | wd p q ≠ 0} = (Finset.univ.filter fun p : P ↦ wd p q ≠ 0).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1; ext p; simp

private lemma norm_toLp_one_eq_sum_abs [Fintype P] (v : P → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ p : P, |v p| := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun p _ ↦ Real.norm_eq_abs (v p)

private lemma abs_coord_le_norm [Fintype P] (v : EuclideanSpace ℝ P) (p : P) :
    |v p| ≤ ‖v‖ := by
  have hsq : |v p| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Real.norm_eq_abs]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖v q‖) (Finset.mem_univ p)
  nlinarith [abs_nonneg (v p), norm_nonneg v]

private lemma sum_abs_le_sqrt_card_mul_norm [Fintype P] (x : EuclideanSpace ℝ P) :
    ∑ p : P, |x p| ≤ Real.sqrt (Fintype.card P) * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P)
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |x p|)
  have h3 : ∑ p : P, |x p| ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    h3] at hcs
  have hsq : (∑ p : P, |x p|) ^ 2 ≤ (Real.sqrt (Fintype.card P) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset P)) fun p _ ↦ abs_nonneg (x p),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card P)) (norm_nonneg x)]

private lemma abs_abs_diff_le_two_mul_norm [Fintype P] (z z₀ : EuclideanSpace ℝ P) (p q : P) :
    |(|z p - z q| - |z₀ p - z₀ q|)| ≤ 2 * ‖z - z₀‖ := by
  have h1 := abs_abs_sub_abs_le_abs_sub (z p - z q) (z₀ p - z₀ q)
  have h2 : (z p - z q) - (z₀ p - z₀ q) = (z - z₀) p - (z - z₀) q := by
    simp [PiLp.sub_apply]; ring
  rw [h2] at h1
  linarith [abs_sub ((z - z₀) p) ((z - z₀) q),
    abs_coord_le_norm (z - z₀) p, abs_coord_le_norm (z - z₀) q]

private lemma sum_erase_wd_le_mul [Fintype P] [DecidableEq P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {d_bar κ_bar : ℝ} (hd_nonneg : 0 ≤ d_bar)
    (hd : ∀ p q : P, wd p q ≤ d_bar)
    (hκ : ∀ q : P, (Set.ncard {p : P | wd p q ≠ 0} : ℝ) ≤ κ_bar) (q : P) :
    ∑ p ∈ Finset.univ.erase q, wd p q ≤ d_bar * κ_bar := by
  classical
  have herase : ∑ p ∈ Finset.univ.erase q, wd p q ≤ ∑ p : P, wd p q :=
    Finset.sum_le_univ_sum_of_nonneg fun p ↦ hwd.nonneg p q
  have hfilter : ∑ p : P, wd p q =
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ wd p q ≠ 0), wd p q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : wd p q ≠ 0
    · simp [hp]
    · push Not at hp; simp [hp]
  have hcard : ((Finset.univ.filter (fun p : P ↦ wd p q ≠ 0)).card : ℝ) ≤ κ_bar := by
    rw [← ncard_support_eq_card_filter wd q]; exact hκ q
  calc ∑ p ∈ Finset.univ.erase q, wd p q
      ≤ ∑ p ∈ Finset.univ.filter (fun p : P ↦ wd p q ≠ 0), wd p q := herase.trans_eq hfilter
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : P ↦ wd p q ≠ 0), d_bar :=
        Finset.sum_le_sum fun p _ ↦ hd p q
    _ = ((Finset.univ.filter (fun p : P ↦ wd p q ≠ 0)).card : ℝ) * d_bar := by simp
    _ ≤ κ_bar * d_bar := mul_le_mul_of_nonneg_right hcard hd_nonneg
    _ = d_bar * κ_bar := mul_comm _ _

/-- Explicit two-point $\ell^1$ perturbation bound for signal-induced graph Laplacians: under
upper bounds $\overline{d}, \overline{\kappa}$ on the base edge weight $w_{\mathrm{d}}$ and its
column support degree, Lipschitz bounds $L', \overline{L''}$ on $h_{\mathrm{i}}$ and $\mu$, and
node-measure bounds $\underline{\mu}_z, \underline{\mu}_0, \overline{\mu}_0$,
$$\|\Delta_z x - \Delta_{z_0} x\|_1 \le
  \frac{2 \overline{d} \overline{\kappa}
    (2 L' \overline{\mu}_0 + \overline{L''} \overline{h}_{\mathrm{i}})}
    {\underline{\mu}_z \underline{\mu}_0} \|x\|_1 \|z - z_0\|_2.$$ -/
theorem norm_inducedLaplacianL1_sub_apply_le_explicit [Fintype P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} {z z₀ : EuclideanSpace ℝ P}
    {d_bar κ_bar L' L''_bar hi_bar μ_min_z μ_min_0 μ_max_0 : ℝ}
    (hμ_min_z : 0 < μ_min_z) (hμ_min_0 : 0 < μ_min_0)
    (hd : ∀ p q : P, wd p q ≤ d_bar)
    (hκ : ∀ q : P, (Set.ncard {p : P | wd p q ≠ 0} : ℝ) ≤ κ_bar)
    (hL' : ∀ s t : ℝ, |hi s - hi t| ≤ L' * |s - t|)
    (hL'' : ∀ k : P, |μ z k - μ z₀ k| ≤ L''_bar * ‖z - z₀‖)
    (hhi_bar : ∀ p q : P, hi |z₀ p - z₀ q| ≤ hi_bar)
    (hμz_ge : ∀ k : P, μ_min_z ≤ μ z k)
    (hμ0_ge : ∀ k : P, μ_min_0 ≤ μ z₀ k)
    (hμ0_le : ∀ k : P, μ z₀ k ≤ μ_max_0)
    (x : EuclideanSpace ℝ P) :
    ‖inducedLaplacianL1 wd hi μ z x - inducedLaplacianL1 wd hi μ z₀ x‖ ≤
      (2 * d_bar * κ_bar * (2 * L' * μ_max_0 + L''_bar * hi_bar) / (μ_min_z * μ_min_0)) *
        ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z - z₀‖ := by
  classical
  by_cases hP : IsEmpty P
  · have hx0 : WithLp.toLp 1 (WithLp.ofLp x) = 0 := by ext p; exact (IsEmpty.false p).elim
    have hdiff0 : inducedLaplacianL1 wd hi μ z x - inducedLaplacianL1 wd hi μ z₀ x = 0 := by
      ext p; exact (IsEmpty.false p).elim
    rw [hdiff0, hx0, norm_zero, mul_zero, zero_mul]
  · by_cases hzz : z = z₀
    · subst hzz; simp
    · obtain ⟨q₀⟩ := not_isEmpty_iff.mp hP
      have hznorm_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
      have hd_nonneg : 0 ≤ d_bar := by linarith [hwd.diag q₀, hd q₀ q₀]
      have hκ_nonneg : 0 ≤ κ_bar := (Nat.cast_nonneg _).trans (hκ q₀)
      have hL'_nonneg : 0 ≤ L' := by
        have h10 := hL' 1 0; norm_num at h10; linarith [abs_nonneg (hi 1 - hi 0)]
      have hL''_nonneg : 0 ≤ L''_bar :=
        nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hL'' q₀)) hznorm_pos
      have hhi_bar_nonneg : 0 ≤ hi_bar := (hhi |z₀ q₀ - z₀ q₀|).trans (hhi_bar q₀ q₀)
      have hμ_max_pos : 0 < μ_max_0 := hμ_min_0.trans_le ((hμ0_ge q₀).trans (hμ0_le q₀))
      let K_num : ℝ := 2 * L' * μ_max_0 + L''_bar * hi_bar
      have hK_nonneg : 0 ≤ K_num := by positivity
      let C_edge : ℝ := K_num / (μ_min_z * μ_min_0) * ‖z - z₀‖
      have hterm : ∀ p q k : P,
          |inducedWeight wd hi z p q / μ z k - inducedWeight wd hi z₀ p q / μ z₀ k| ≤
            wd p q * C_edge := by
        intro p q k
        have hμzk : 0 < μ z k := hμ_min_z.trans_le (hμz_ge k)
        have hμ0k : 0 < μ z₀ k := hμ_min_0.trans_le (hμ0_ge k)
        have hprod_pos : 0 < μ z k * μ z₀ k := mul_pos hμzk hμ0k
        have hprod_ge : μ_min_z * μ_min_0 ≤ μ z k * μ z₀ k :=
          mul_le_mul (hμz_ge k) (hμ0_ge k) hμ_min_0.le hμzk.le
        have hident : inducedWeight wd hi z p q / μ z k - inducedWeight wd hi z₀ p q / μ z₀ k =
            wd p q * (μ z₀ k * hi |z p - z q| - μ z k * hi |z₀ p - z₀ q|) /
              (μ z k * μ z₀ k) := by
          rw [inducedWeight_apply, inducedWeight_apply]
          field_simp [hμzk.ne', hμ0k.ne']
        have hsplit : μ z₀ k * hi |z p - z q| - μ z k * hi |z₀ p - z₀ q| =
            μ z₀ k * (hi |z p - z q| - hi |z₀ p - z₀ q|) -
              (μ z k - μ z₀ k) * hi |z₀ p - z₀ q| := by ring
        have hhi_diff : |(hi |z p - z q| - hi |z₀ p - z₀ q|)| ≤ L' * (2 * ‖z - z₀‖) :=
          (hL' _ _).trans
            (mul_le_mul_of_nonneg_left (abs_abs_diff_le_two_mul_norm z z₀ p q) hL'_nonneg)
        have hnum_le : |(μ z₀ k * hi |z p - z q| - μ z k * hi |z₀ p - z₀ q|)| ≤
            K_num * ‖z - z₀‖ := by
          rw [hsplit]
          calc |(μ z₀ k * (hi |z p - z q| - hi |z₀ p - z₀ q|) -
                (μ z k - μ z₀ k) * hi |z₀ p - z₀ q|)|
              ≤ |(μ z₀ k * (hi |z p - z q| - hi |z₀ p - z₀ q|))| +
                  |((μ z k - μ z₀ k) * hi |z₀ p - z₀ q|)| := abs_sub _ _
            _ = μ z₀ k * |(hi |z p - z q| - hi |z₀ p - z₀ q|)| +
                  |μ z k - μ z₀ k| * hi |z₀ p - z₀ q| := by
                rw [abs_mul, abs_mul, abs_of_pos hμ0k, abs_of_nonneg (hhi _)]
            _ ≤ μ_max_0 * (L' * (2 * ‖z - z₀‖)) + (L''_bar * ‖z - z₀‖) * hi_bar :=
                add_le_add (mul_le_mul (hμ0_le k) hhi_diff (abs_nonneg _) hμ_max_pos.le)
                  (mul_le_mul (hL'' k) (hhi_bar p q) (hhi _) (by positivity))
            _ = K_num * ‖z - z₀‖ := by simp only [K_num]; ring
        rw [hident, abs_div, abs_mul, abs_of_nonneg (hwd.nonneg p q), abs_of_pos hprod_pos]
        have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum_le (hwd.nonneg p q)) hprod_pos.le
        have h2 := div_le_div_of_nonneg_left
          (mul_nonneg (hwd.nonneg p q) (mul_nonneg hK_nonneg hznorm_pos.le))
          (mul_pos hμ_min_z hμ_min_0) hprod_ge
        exact h1.trans (h2.trans_eq (by simp only [C_edge]; ring))
      let B : ℝ := (2 * d_bar * κ_bar * K_num / (μ_min_z * μ_min_0)) * ‖z - z₀‖
      have hB : ∀ q : P,
          (∑ p ∈ Finset.univ.erase q,
              |inducedWeight wd hi z p q / μ z q - inducedWeight wd hi z₀ p q / μ z₀ q|) +
            (∑ p ∈ Finset.univ.erase q,
              |inducedWeight wd hi z p q / μ z p - inducedWeight wd hi z₀ p q / μ z₀ p|) ≤ B := by
        intro q
        have hC_nonneg : 0 ≤ C_edge := by positivity
        have hsum_wd := sum_erase_wd_le_mul hwd hd_nonneg hd hκ q
        have hpart : ∀ f : P → ℝ, (∀ p, f p ≤ wd p q * C_edge) →
            ∑ p ∈ Finset.univ.erase q, f p ≤ (d_bar * κ_bar) * C_edge := fun f hf ↦
          (Finset.sum_le_sum fun p _ ↦ hf p).trans
            ((Finset.sum_mul _ _ _).symm.le.trans
              (mul_le_mul_of_nonneg_right hsum_wd hC_nonneg))
        have hrow := hpart _ fun p ↦ hterm p q q
        have hcol := hpart _ fun p ↦ hterm p q p
        have hBeq : 2 * ((d_bar * κ_bar) * C_edge) = B := by simp only [B, C_edge]; ring
        linarith
      have hmain := norm_measureLaplacianToL1_sub_apply_le
        (isGraphWeight_inducedWeight hwd hhi z)
        (isGraphWeight_inducedWeight hwd hhi z₀) (μ z) (μ z₀) hB x
      rw [inducedLaplacianL1_def, inducedLaplacianL1_def, graphLaplacianL1_def,
        graphLaplacianL1_def, ← sub_apply]
      refine hmain.trans_eq ?_
      rw [norm_toLp_one_eq_sum_abs]
      simp only [B, K_num]
      ring

private lemma exists_laplacianL1_perturb_data [Fintype P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ) (z₀ : EuclideanSpace ℝ P) :
    ∃ (r₀ μ_half : ℝ), 0 < r₀ ∧ 0 < μ_half ∧
      (∀ z : EuclideanSpace ℝ P, ‖z - z₀‖ ≤ r₀ → ∀ p : P, μ_half ≤ μ z p) ∧
      (∀ μ_inf : ℝ, 0 < μ_inf → ∃ c > 0, ∀ z : EuclideanSpace ℝ P,
        (∀ p : P, μ_inf ≤ μ z p) → ∀ x : EuclideanSpace ℝ P,
          ‖inducedLaplacianL1 wd hi μ z x - inducedLaplacianL1 wd hi μ z₀ x‖ ≤
            c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z - z₀‖) := by
  by_cases hP : IsEmpty P
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ p ↦ (IsEmpty.false p).elim,
      fun _ _ ↦ ⟨1, zero_lt_one, fun z _ x ↦ ?_⟩⟩
    have h0 : inducedLaplacianL1 wd hi μ z x - inducedLaplacianL1 wd hi μ z₀ x = 0 := by
      ext p; exact (IsEmpty.false p).elim
    rw [h0, norm_zero]; positivity
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hP
    obtain ⟨⟨L'_nn, hL'_lip⟩, hL''_all⟩ := (kernelMeasureLipschitz_def hi μ).mp hLip
    choose L''_fn hL''_fn using hL''_all
    let hneP : (Finset.univ : Finset P).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
    let hnePP : (Finset.univ : Finset (P × P)).Nonempty := ⟨(p₀, p₀), Finset.mem_univ _⟩
    let d_bar : ℝ := (Finset.univ : Finset (P × P)).sup' hnePP (fun pq ↦ wd pq.1 pq.2)
    let κ_bar : ℝ := (Fintype.card P : ℝ)
    let L' : ℝ := (L'_nn : ℝ)
    let L''_bar : ℝ := (((Finset.univ : Finset P).sup' hneP L''_fn : ℝ≥0) : ℝ)
    let hi_bar : ℝ := (Finset.univ : Finset (P × P)).sup' hnePP (fun pq ↦ hi |z₀ pq.1 - z₀ pq.2|)
    let μ_min_0 : ℝ := (Finset.univ : Finset P).inf' hneP (fun k ↦ μ z₀ k)
    let μ_max_0 : ℝ := (Finset.univ : Finset P).sup' hneP (fun k ↦ μ z₀ k)
    have hμ0_pos : 0 < μ_min_0 :=
      (Finset.lt_inf'_iff hneP).mpr fun k _ ↦ (isInducedNodeMeasure_def μ).mp hμ z₀ k
    have hd : ∀ p q : P, wd p q ≤ d_bar := fun p q ↦
      Finset.le_sup' (f := fun pq : P × P ↦ wd pq.1 pq.2) (Finset.mem_univ (p, q))
    have hκ : ∀ q : P, (Set.ncard {p : P | wd p q ≠ 0} : ℝ) ≤ κ_bar := fun q ↦ by
      classical
      rw [ncard_support_eq_card_filter]; exact Nat.cast_le.mpr (Finset.card_le_univ _)
    have hL'_bound : ∀ s t : ℝ, |hi s - hi t| ≤ L' * |s - t| := fun s t ↦ by
      simpa [Real.dist_eq, L'] using hL'_lip.dist_le_mul s t
    have hL''_nonneg : 0 ≤ L''_bar := NNReal.coe_nonneg _
    have hL''_bound : ∀ (z : EuclideanSpace ℝ P) (k : P),
        |μ z k - μ z₀ k| ≤ L''_bar * ‖z - z₀‖ := fun z k ↦ by
      have hk := (hL''_fn k).dist_le_mul z z₀
      rw [Real.dist_eq, dist_eq_norm] at hk
      have hle : ((L''_fn k : ℝ≥0) : ℝ) ≤ L''_bar := by
        exact_mod_cast Finset.le_sup' (f := L''_fn) (Finset.mem_univ k)
      exact hk.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have hhi_bar_bound : ∀ p q : P, hi |z₀ p - z₀ q| ≤ hi_bar := fun p q ↦
      Finset.le_sup' (f := fun pq : P × P ↦ hi |z₀ pq.1 - z₀ pq.2|) (Finset.mem_univ (p, q))
    have hμ0_ge : ∀ k : P, μ_min_0 ≤ μ z₀ k := fun k ↦
      Finset.inf'_le (f := fun j ↦ μ z₀ j) (Finset.mem_univ k)
    have hμ0_le : ∀ k : P, μ z₀ k ≤ μ_max_0 := fun k ↦
      Finset.le_sup' (f := fun j ↦ μ z₀ j) (Finset.mem_univ k)
    let r₀ : ℝ := (μ_min_0 / 2) / (L''_bar + 1)
    refine ⟨r₀, μ_min_0 / 2, by positivity, half_pos hμ0_pos, fun z hz p ↦ ?_,
      fun μ_inf hμ_inf ↦ ?_⟩
    · have hdiff : |μ z p - μ z₀ p| ≤ μ_min_0 / 2 :=
        (hL''_bound z p).trans <| (by nlinarith [norm_nonneg (z - z₀)] :
          L''_bar * ‖z - z₀‖ ≤ (L''_bar + 1) * r₀).trans_eq <| by
          simp only [r₀]; field_simp [(by positivity : (0 : ℝ) < L''_bar + 1).ne']
      linarith [hμ0_ge p, neg_abs_le (μ z p - μ z₀ p)]
    · let raw_c : ℝ :=
        2 * d_bar * κ_bar * (2 * L' * μ_max_0 + L''_bar * hi_bar) / (μ_inf * μ_min_0)
      refine ⟨max 1 raw_c, lt_of_lt_of_le zero_lt_one (le_max_left 1 raw_c), fun z hz x ↦ ?_⟩
      have hexp := norm_inducedLaplacianL1_sub_apply_le_explicit hwd hhi
        hμ_inf hμ0_pos hd hκ hL'_bound (hL''_bound z) hhi_bar_bound hz hμ0_ge hμ0_le x
      have hle := mul_le_mul_of_nonneg_right (le_max_right 1 raw_c)
        (by positivity : 0 ≤ ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z - z₀‖)
      exact hexp.trans (by simpa only [raw_c, mul_assoc] using hle)

/-- Sequential $\ell^1$ perturbation bound and continuous-linear-map operator-norm convergence for
signal-induced graph Laplacians along any converging signal sequence $z_k \to z_0$. -/
theorem tendsto_inducedLaplacianL1_of_tendsto [Fintype P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ) {z_seq : ℕ → EuclideanSpace ℝ P}
    {z₀ : EuclideanSpace ℝ P} (hz : Tendsto z_seq atTop (𝓝 z₀)) :
    (∃ c > 0, ∀ k : ℕ, ∀ x : EuclideanSpace ℝ P,
      ‖inducedLaplacianL1 wd hi μ (z_seq k) x - inducedLaplacianL1 wd hi μ z₀ x‖ ≤
        c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z_seq k - z₀‖) ∧
      Tendsto (fun k ↦ inducedLaplacianL1 wd hi μ (z_seq k)) atTop
        (𝓝 (inducedLaplacianL1 wd hi μ z₀)) := by
  have hpart1 : ∃ c > 0, ∀ k : ℕ, ∀ x : EuclideanSpace ℝ P,
      ‖inducedLaplacianL1 wd hi μ (z_seq k) x - inducedLaplacianL1 wd hi μ z₀ x‖ ≤
        c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z_seq k - z₀‖ := by
    by_cases hP : IsEmpty P
    · refine ⟨1, zero_lt_one, fun k x ↦ ?_⟩
      have h0 : inducedLaplacianL1 wd hi μ (z_seq k) x - inducedLaplacianL1 wd hi μ z₀ x = 0 := by
        ext p; exact (IsEmpty.false p).elim
      rw [h0, norm_zero]; positivity
    · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hP
      let hneP : (Finset.univ : Finset P).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
      obtain ⟨r₀, μ_half, hr₀_pos, hμ_half_pos, hball, hbuilder⟩ :=
        exists_laplacianL1_perturb_data hwd hhi hμ hLip z₀
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz r₀ hr₀_pos
      have hinit : ∃ μf > 0, ∀ k < N, ∀ p : P, μf ≤ μ (z_seq k) p := by
        clear hN
        induction N with
        | zero => exact ⟨1, zero_lt_one, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
        | succ m ih =>
          obtain ⟨μf, hμf_pos, hμf⟩ := ih
          let μm : ℝ := (Finset.univ : Finset P).inf' hneP (fun p ↦ μ (z_seq m) p)
          have hμm_pos : 0 < μm :=
            (Finset.lt_inf'_iff hneP).mpr fun p _ ↦
              (isInducedNodeMeasure_def μ).mp hμ (z_seq m) p
          refine ⟨min μf μm, lt_min hμf_pos hμm_pos, fun k hk p ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hk_eq
          · exact (min_le_left _ _).trans (hμf k hlt p)
          · subst hk_eq
            exact (min_le_right _ _).trans
              (Finset.inf'_le (f := fun q ↦ μ (z_seq k) q) (Finset.mem_univ p))
      obtain ⟨μf, hμf_pos, hμf⟩ := hinit
      obtain ⟨c, hc_pos, hc⟩ := hbuilder (min μ_half μf) (lt_min hμ_half_pos hμf_pos)
      refine ⟨c, hc_pos, fun k x ↦ hc (z_seq k) (fun p ↦ ?_) x⟩
      by_cases hk : k < N
      · exact (min_le_right _ _).trans (hμf k hk p)
      · have hdist : ‖z_seq k - z₀‖ ≤ r₀ := by
          simpa [dist_eq_norm] using (hN k (not_lt.mp hk)).le
        exact (min_le_left _ _).trans (hball (z_seq k) hdist p)
  obtain ⟨c, hc_pos, hc⟩ := hpart1
  refine ⟨⟨c, hc_pos, hc⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz_norm : Tendsto (fun k ↦ ‖z_seq k - z₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hz
  have hrhs : Tendsto (fun k ↦ c * Real.sqrt (Fintype.card P) * ‖z_seq k - z₀‖) atTop (𝓝 0) := by
    simpa using hz_norm.const_mul (c * Real.sqrt (Fintype.card P))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [sub_apply]
  calc ‖inducedLaplacianL1 wd hi μ (z_seq k) x - inducedLaplacianL1 wd hi μ z₀ x‖
      ≤ c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z_seq k - z₀‖ := hc k x
    _ = c * (∑ p : P, |x p|) * ‖z_seq k - z₀‖ := by rw [norm_toLp_one_eq_sum_abs]
    _ ≤ c * (Real.sqrt (Fintype.card P) * ‖x‖) * ‖z_seq k - z₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_norm x) hc_pos.le)
          (norm_nonneg _)
    _ = c * Real.sqrt (Fintype.card P) * ‖z_seq k - z₀‖ * ‖x‖ := by ring

private lemma norm_toLp_le_norm_toLp_one [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : P → ℝ) :
    ‖WithLp.toLp r v‖ ≤ ‖WithLp.toLp 1 v‖ := by
  classical
  have hbasis : WithLp.toLp r v = ∑ p : P, v p • PiLp.single r p (1 : ℝ) := by
    ext q; simp [Pi.single_apply]
  have hsingle_le : ∀ p : P, ‖(PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ))‖ ≤ 1 := by
    intro p
    rcases eq_or_ne r ∞ with rfl | hr_ne
    · rw [PiLp.norm_eq_ciSup]
      have : Nonempty P := ⟨p⟩
      refine ciSup_le fun q ↦ ?_
      rw [PiLp.single_apply]; split_ifs <;> simp
    · have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
      have hr0 : r ≠ 0 := fun h0 ↦ not_le_of_gt zero_lt_one (h0 ▸ hr1)
      have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_ne
      rw [PiLp.norm_eq_sum hpos]
      have hsum : ∑ q : P,
          ‖(PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ)) q‖ ^ r.toReal = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        have hp : ‖(PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ)) p‖ ^ r.toReal = 1 := by
          simp [PiLp.single_eq_same]
        have hrest : ∑ q ∈ Finset.univ.erase p,
            ‖(PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ)) q‖ ^ r.toReal = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            rw [PiLp.single_apply,
              ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hq).1 h).elim,
              norm_zero, Real.zero_rpow hpos.ne']
        rw [hp, hrest, add_zero]
      rw [hsum, Real.one_rpow]
  rw [hbasis, norm_toLp_one_eq_sum_abs]
  calc ‖∑ p : P, v p • (PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ))‖
      ≤ ∑ p : P, ‖v p • (PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ))‖ := norm_sum_le _ _
    _ = ∑ p : P, |v p| * ‖(PiLp.single r p (1 : ℝ) : PiLp r (fun _ : P ↦ ℝ))‖ :=
        Finset.sum_congr rfl fun p _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ p : P, |v p| * 1 :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hsingle_le p) (abs_nonneg _)
    _ = ∑ p : P, |v p| := by simp

/-- Operator-norm convergence of the generalized $\ell^2(P) \to \ell^r(P)$ signal-induced graph
Laplacian ($1 \le r \le \infty$) along any converging signal sequence $z_k \to z_0$. -/
theorem tendsto_inducedLaplacianLp_of_tendsto [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ) {z_seq : ℕ → EuclideanSpace ℝ P}
    {z₀ : EuclideanSpace ℝ P} (hz : Tendsto z_seq atTop (𝓝 z₀)) :
    Tendsto (fun k ↦ inducedLaplacianLp r wd hi μ (z_seq k)) atTop
      (𝓝 (inducedLaplacianLp r wd hi μ z₀)) := by
  have hL1 := (tendsto_inducedLaplacianL1_of_tendsto hwd hhi hμ hLip hz).2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL1 ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hL1
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let diff : P → ℝ := fun p ↦
    measureLaplacian (inducedWeight wd hi (z_seq k)) (μ (z_seq k)) (WithLp.ofLp x) p -
      measureLaplacian (inducedWeight wd hi z₀) (μ z₀) (WithLp.ofLp x) p
  have hr_eq : (inducedLaplacianLp r wd hi μ (z_seq k) - inducedLaplacianLp r wd hi μ z₀) x =
      WithLp.toLp r diff := by ext p; simp [diff]
  have h1_eq : (inducedLaplacianL1 wd hi μ (z_seq k) - inducedLaplacianL1 wd hi μ z₀) x =
      WithLp.toLp 1 diff := by ext p; simp [diff]
  have hle : ‖(inducedLaplacianLp r wd hi μ (z_seq k) - inducedLaplacianLp r wd hi μ z₀) x‖ ≤
      ‖(inducedLaplacianL1 wd hi μ (z_seq k) - inducedLaplacianL1 wd hi μ z₀) x‖ := by
    rw [hr_eq, h1_eq]; exact norm_toLp_le_norm_toLp_one r diff
  exact hle.trans
    ((inducedLaplacianL1 wd hi μ (z_seq k) - inducedLaplacianL1 wd hi μ z₀).le_opNorm x)

/-- Uniform $\delta \to 0^+$ stability bound for the data-induced graph Laplacian
$\Delta_{\Psi^\delta_\Theta}$: there exist $\delta_0 > 0$ and $c > 0$ independent of $x$ such that
$\|\Delta_{\Psi^\delta_\Theta} x - \Delta_{x_0} x\|_1 \le c \|x\|_1 \|\Psi^\delta_\Theta - x_0\|_2$
for $0 < \delta \le \delta_0$ and $\|y^\delta - y\| \le \delta$, with the right-hand side tending
uniformly to $0$ as $\delta \to 0^+$. -/
theorem lem_stability [Fintype P] [SeminormedAddCommGroup Y] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ) {Ψ : Θ_space → Y → EuclideanSpace ℝ P}
    {Θ_rule : ℝ → Y → Θ_space} {y : Y} {x₀ : EuclideanSpace ℝ P}
    (hconv : PsiConvergence Ψ Θ_rule y x₀) :
    ∃ δ₀ > 0, ∃ c > 0,
      (∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ → ∀ x : EuclideanSpace ℝ P,
        ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) x -
            inducedLaplacianL1 wd hi μ x₀ x‖ ≤
          c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ∧
      (∀ x : EuclideanSpace ℝ P, ∀ ε > 0, ∃ δ₁ > 0,
        ∀ δ, 0 < δ → δ ≤ δ₁ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ →
          c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ < ε) := by
  obtain ⟨r₀, μ_half, hr₀_pos, hμ_half_pos, hball, hbuilder⟩ :=
    exists_laplacianL1_perturb_data hwd hhi hμ hLip x₀
  obtain ⟨c, hc_pos, hc⟩ := hbuilder μ_half hμ_half_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (psiConvergence_def Ψ Θ_rule y x₀).mp hconv r₀ hr₀_pos
  refine ⟨δ₀, hδ₀_pos, c, hc_pos, fun δ hδ_pos hδ_le y_δ hy_δ x ↦ ?_, fun x ε hε ↦ ?_⟩
  · exact hc _ (hball _ (hδ₀ δ hδ_pos hδ_le y_δ hy_δ).le) x
  · let M : ℝ := c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      (psiConvergence_def Ψ Θ_rule y x₀).mp hconv (ε / M) (div_pos hε hM_pos)
    refine ⟨δ₁, hδ₁_pos, fun δ hδ_pos hδ_le y_δ hy_δ ↦ ?_⟩
    have hle1 : c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ ≤
        M * ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ :=
      mul_le_mul_of_nonneg_right (by simp only [M]; linarith) (norm_nonneg _)
    have hlt2 := mul_lt_mul_of_pos_left (hδ₁ δ hδ_pos hδ_le y_δ hy_δ) hM_pos
    linarith [mul_div_cancel₀ ε hM_pos.ne']

/-- Sequential form of the graph-Laplacian stability estimate along a zero-noise sequence
$\delta_k \to 0^+$ with $\|y^{\delta_k} - y\| \le \delta_k$, together with operator-norm
convergence $\Delta_{\Psi^{\delta_k}_{\Theta_k}} \to \Delta_{x_0}$. -/
theorem lem_stability_seq [Fintype P] [SeminormedAddCommGroup Y] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ) {Ψ : Θ_space → Y → EuclideanSpace ℝ P}
    {Θ_rule : ℝ → Y → Θ_space} {y : Y} {x₀ : EuclideanSpace ℝ P}
    (hconv : PsiConvergence Ψ Θ_rule y x₀) {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k) :
    (∃ c > 0,
      (∀ k : ℕ, ∀ x : EuclideanSpace ℝ P,
        ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) x -
            inducedLaplacianL1 wd hi μ x₀ x‖ ≤
          c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ *
            ‖reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k) - x₀‖) ∧
      (∀ x : EuclideanSpace ℝ P,
        Tendsto (fun k ↦ c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ *
          ‖reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k) - x₀‖) atTop (𝓝 0))) ∧
      Tendsto (fun k ↦ inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)))
        atTop (𝓝 (inducedLaplacianL1 wd hi μ x₀)) := by
  have hz_lim := hconv.tendsto_seq hδ_pos hδ_lim hnoise
  obtain ⟨⟨c, hc_pos, hc⟩, hclm⟩ := tendsto_inducedLaplacianL1_of_tendsto hwd hhi hμ hLip hz_lim
  refine ⟨⟨c, hc_pos, hc, fun x ↦ ?_⟩, hclm⟩
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz_lim).const_mul
    (c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖)

/-- Dimension-independent global $\ell^1$ Lipschitz stability constant for a constant node measure
$\mu_x \equiv \mu_0 > 0$: when $w_{\mathrm{d}} \le \overline{d}$ has column support cardinality at
most $\overline{\kappa}$ and $h_{\mathrm{i}}$ is $L'$-Lipschitz,
$$\|\Delta_z x - \Delta_{z_0} x\|_1 \le
  \frac{4 \overline{d} \overline{\kappa} L'}{\mu_0} \|x\|_1 \|z - z_0\|_2$$
for all $z, z_0, x \in \ell^2(P)$, with constant independent of $|P|$. -/
theorem rem_constant_c_const_measure [Fintype P] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ₀ d_bar κ_bar : ℝ} {L' : ℝ≥0}
    (hμ₀ : 0 < μ₀) (hd : ∀ p q : P, wd p q ≤ d_bar)
    (hκ : ∀ q : P, (Set.ncard {p : P | wd p q ≠ 0} : ℝ) ≤ κ_bar)
    (hLip : LipschitzWith L' hi) (z z₀ x : EuclideanSpace ℝ P) :
    ‖inducedLaplacianL1 wd hi (fun _ _ ↦ μ₀) z x -
        inducedLaplacianL1 wd hi (fun _ _ ↦ μ₀) z₀ x‖ ≤
      (4 * d_bar * κ_bar * (L' : ℝ) / μ₀) * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z - z₀‖ := by
  by_cases hP : IsEmpty P
  · have hx0 : WithLp.toLp 1 (WithLp.ofLp x) = 0 := by ext p; exact (IsEmpty.false p).elim
    have h0 : inducedLaplacianL1 wd hi (fun _ _ ↦ μ₀) z x -
        inducedLaplacianL1 wd hi (fun _ _ ↦ μ₀) z₀ x = 0 := by
      ext p; exact (IsEmpty.false p).elim
    rw [h0, hx0, norm_zero, mul_zero, zero_mul]
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hP
    let hnePP : (Finset.univ : Finset (P × P)).Nonempty := ⟨(p₀, p₀), Finset.mem_univ _⟩
    let hi_bar : ℝ := (Finset.univ : Finset (P × P)).sup' hnePP (fun pq ↦ hi |z₀ pq.1 - z₀ pq.2|)
    have hL'_bound : ∀ s t : ℝ, |hi s - hi t| ≤ (L' : ℝ) * |s - t| := fun s t ↦ by
      simpa [Real.dist_eq] using hLip.dist_le_mul s t
    have hhi_bar_bound : ∀ p q : P, hi |z₀ p - z₀ q| ≤ hi_bar := fun p q ↦
      Finset.le_sup' (f := fun pq : P × P ↦ hi |z₀ pq.1 - z₀ pq.2|) (Finset.mem_univ (p, q))
    have hexp := norm_inducedLaplacianL1_sub_apply_le_explicit
      (μ := fun _ _ ↦ μ₀) (z := z) (L''_bar := 0) hwd hhi hμ₀ hμ₀ hd hκ hL'_bound
      (fun _ ↦ by simp) hhi_bar_bound (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) x
    have hconst : 2 * d_bar * κ_bar * (2 * (L' : ℝ) * μ₀ + 0 * hi_bar) / (μ₀ * μ₀) =
        4 * d_bar * κ_bar * (L' : ℝ) / μ₀ := by field_simp [hμ₀.ne']; ring
    rwa [hconst] at hexp

end PerturbationAndStabilityLemma

/-! ### 2. Uniform Coercivity Along Converging Preliminary Reconstructions -/

section UniformCoercivity

variable {Θ_space P Y : Type*}

private lemma ker_seq_eq_invariantNullSpace [Fintype P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_seq k) (y_seq : ℕ → Y) (k : ℕ) :
    LinearMap.ker
      (inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))).toLinearMap =
      invariantNullSpace wd hi μ x₀ :=
  lem_null_stability hwd hhi hμ
    ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull (δ_seq k) (hδ_pos k) (y_seq k))

/-- Uniform $\ell^1$ lower bound on the orthogonal projection onto $V^\perp$ across all sequence
indices $k \in \mathbb{N}$: there exists $\hat{\gamma} > 0$ such that
$\hat{\gamma} \|\pi_{V^\perp} x\|_1 \le \|\Delta_{\Psi^{\delta_k}_{\Theta_k}} x\|_1$ for all $k$
and $x \in \ell^2(P)$. -/
theorem lem_uniform_coercivity_proj_bound [Fintype P] [SeminormedAddCommGroup Y]
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {y : Y} {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    (hconv : PsiConvergence Ψ Θ_rule y x₀)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k) :
    ∃ γ_hat > 0, ∀ k : ℕ, ∀ x : EuclideanSpace ℝ P,
      γ_hat * ‖WithLp.toLp 1 (WithLp.ofLp ((invariantNullSpace wd hi μ x₀)ᗮ.starProjection x))‖ ≤
        ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) x‖ := by
  by_cases hP : IsEmpty P
  · refine ⟨1, zero_lt_one, fun _ x ↦ ?_⟩
    have h0 : WithLp.toLp 1 (WithLp.ofLp ((invariantNullSpace wd hi μ x₀)ᗮ.starProjection x)) =
        0 := by ext p; exact (IsEmpty.false p).elim
    rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hcard_pos : 0 < (Fintype.card P : ℝ) := by
      have : Nonempty P := not_isEmpty_iff.mp hP
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card P) := Real.sqrt_pos.mpr hcard_pos
    have hD := (lem_stability_seq hwd hhi hμ hLip hconv hδ_pos hδ_lim hnoise).2
    obtain ⟨γ, hγ_pos, hγ⟩ := ContinuousLinearMap.exists_uniform_pos_mul_norm_proj_le
      (ker_seq_eq_invariantNullSpace hwd hhi hμ hnull hδ_pos y_seq)
      (invariantNullSpace_def wd hi μ x₀).symm hD
    refine ⟨γ / Real.sqrt (Fintype.card P), div_pos hγ_pos hsqrt_pos, fun k x ↦ ?_⟩
    let u := (invariantNullSpace wd hi μ x₀)ᗮ.starProjection x
    have hu_l1 : ‖WithLp.toLp 1 (WithLp.ofLp u)‖ ≤ Real.sqrt (Fintype.card P) * ‖u‖ := by
      rw [norm_toLp_one_eq_sum_abs]; exact sum_abs_le_sqrt_card_mul_norm u
    calc (γ / Real.sqrt (Fintype.card P)) * ‖WithLp.toLp 1 (WithLp.ofLp u)‖
        ≤ (γ / Real.sqrt (Fintype.card P)) * (Real.sqrt (Fintype.card P) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hu_l1 (div_nonneg hγ_pos.le hsqrt_pos.le)
      _ = γ * ‖u‖ := by field_simp [hsqrt_pos.ne']
      _ ≤ ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) x‖ :=
          hγ k x

/-- Uniform `limsup` coercivity of the data-dependent `graphLa+Ψ` functional along
$\delta_k \to 0^+$: if $\limsup_{k \to \infty} \|x_k\|_2 = \infty$, then
$\limsup_{k \to \infty} \bigl(\frac{1}{2}\|K x_k - y\|_2^2
+ \alpha \|\Delta_{\Psi^{\delta_k}_{\Theta_k}} x_k\|_1\bigr) = \infty$. -/
theorem lem_uniform_coercivity [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) {Ψ : Θ_space → Y → EuclideanSpace ℝ P}
    {Θ_rule : ℝ → Y → Θ_space} {y : Y} {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    (hconv : PsiConvergence Ψ Θ_rule y x₀)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k)
    {α : ℝ} (hα : 0 < α) {x : ℕ → EuclideanSpace ℝ P}
    (hx : Filter.limsup (fun k ↦ (‖x k‖ : EReal)) atTop = ⊤) :
    Filter.limsup
      (fun k ↦ (graphLaFunctional K wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) y α (x k) : EReal))
      atTop = ⊤ := by
  have hD := (lem_stability_seq hwd hhi hμ hLip hconv hδ_pos hδ_lim hnoise).2
  simp only [graphLaFunctional_def]
  exact K.limsup_variationalTikhonovObj_eq_top_of_limsup_norm_eq_top y
    ((nullIntersection_def K wd hi μ x₀).mp hinter)
    (ker_seq_eq_invariantNullSpace hwd hhi hμ hnull hδ_pos y_seq)
    (invariantNullSpace_def wd hi μ x₀).symm hD hα hx

end UniformCoercivity

/-! ### 3. Asymptotic Regularization Convergence as $\delta \to 0^+$ -/

section RegularizationConvergence

variable {Θ_space P Y : Type*}

private lemma tendsto_schedule_along_seq {α : ℝ → ℝ} {δ_seq : ℕ → ℝ}
    (hα_pos : ∀ δ > 0, 0 < α δ)
    (hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0))
    (hδα_lim : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0))
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0)) :
    (∀ k, 0 < α (δ_seq k)) ∧
      Tendsto (fun k ↦ α (δ_seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ δ_seq k ^ 2 / α (δ_seq k)) atTop (𝓝 0) := by
  have hnhds : Tendsto δ_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ_seq hδ_lim
      (Filter.Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (hδ_pos k))
  exact ⟨fun k ↦ hα_pos (δ_seq k) (hδ_pos k), hα_lim.comp hnhds, hδα_lim.comp hnhds⟩

private lemma isMinOn_tikhonov_of_graphLa [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} {hi : ℝ → ℝ}
    {μ : EuclideanSpace ℝ P → P → ℝ} {z : EuclideanSpace ℝ P} {y_δ : Y} {α : ℝ}
    {x : EuclideanSpace ℝ P}
    (h : IsMinOn (graphLaFunctional K wd hi μ z y_δ α) Set.univ x) :
    IsMinOn (K.variationalTikhonovObj (inducedLaplacianL1 wd hi μ z) y_δ α) Set.univ x := by
  rw [← graphLaFunctional_def]; exact h

/-- Subsequential limit characterization for `graphLa+Ψ`: under $\alpha(\delta) \to 0$ and
$\delta^2 / \alpha(\delta) \to 0$ as $\delta \to 0^+$, the limit $x_{\mathrm{sol}}$ of any
convergent subsequence of variational minimizers is a graph-minimizing solution with respect to
$x_0$, and
$\|\Delta_{\Psi^{\delta_{k'}}_{\Theta_{k'}}} x_{k'}\|_1 \to \|\Delta_{x_0} x_{\mathrm{sol}}\|_1$. -/
theorem thm_convergence_of_subseq [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y} (hex : ExistenceHypothesis K y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hconv : PsiConvergence Ψ Θ_rule y x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {α : ℝ → ℝ} (hα_pos : ∀ δ > 0, 0 < α δ)
    (hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0))
    (hδα_lim : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0))
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k)
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) (α (δ_seq k))) Set.univ (x_seq k))
    {φ : ℕ → ℕ} {x_sol : EuclideanSpace ℝ P}
    (hφ : StrictMono φ) (hx_conv : Tendsto (x_seq ∘ φ) atTop (𝓝 x_sol)) :
    IsGraphMinimizingSol K wd hi μ x₀ y x_sol ∧
      Tendsto (fun j ↦ ‖inducedLaplacianL1 wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq (φ j)) (y_seq (φ j))) (x_seq (φ j))‖)
        atTop (𝓝 ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖) := by
  obtain ⟨hαk_pos, hαk_lim, hδαk_lim⟩ :=
    tendsto_schedule_along_seq hα_pos hα_lim hδα_lim hδ_pos hδ_lim
  have hD := (lem_stability_seq hwd hhi hμ hLip hconv hδ_pos hδ_lim hnoise).2
  obtain ⟨hsol, hpen⟩ := K.variationalTikhonov_convergence_of_subseq hD
    ((existenceHypothesis_def K y).mp hex) hnoise hδ_lim hαk_pos hαk_lim hδαk_lim
    (fun k ↦ isMinOn_tikhonov_of_graphLa (hmin k)) hφ hx_conv
  exact ⟨(isGraphMinimizingSol_def K wd hi μ x₀ y x_sol).mpr hsol, hpen⟩

/-- Asymptotic regularization convergence of `graphLa+Ψ`: under the standing hypotheses and a
parameter choice $\alpha : (0, \infty) \to (0, \infty)$ satisfying $\alpha(\delta) \to 0$ and
$\delta^2 / \alpha(\delta) \to 0$ as $\delta \to 0^+$, every sequence of `graphLa+Ψ` minimizers
admits a subsequence converging to a graph-minimizing solution $x_{\mathrm{sol}}$ with respect to
$x_0$, with regularizer $\ell^1$ norms converging to $\|\Delta_{x_0} x_{\mathrm{sol}}\|_1$. -/
theorem thm_convergence [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y} (hex : ExistenceHypothesis K y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hconv : PsiConvergence Ψ Θ_rule y x₀)
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {α : ℝ → ℝ} (hα_pos : ∀ δ > 0, 0 < α δ)
    (hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0))
    (hδα_lim : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0))
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k)
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) (α (δ_seq k))) Set.univ (x_seq k)) :
    ∃ (φ : ℕ → ℕ) (x_sol : EuclideanSpace ℝ P),
      StrictMono φ ∧ Tendsto (x_seq ∘ φ) atTop (𝓝 x_sol) ∧
      IsGraphMinimizingSol K wd hi μ x₀ y x_sol ∧
      Tendsto (fun j ↦ ‖inducedLaplacianL1 wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq (φ j)) (y_seq (φ j))) (x_seq (φ j))‖)
        atTop (𝓝 ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖) := by
  obtain ⟨hαk_pos, hαk_lim, hδαk_lim⟩ :=
    tendsto_schedule_along_seq hα_pos hα_lim hδα_lim hδ_pos hδ_lim
  have hD := (lem_stability_seq hwd hhi hμ hLip hconv hδ_pos hδ_lim hnoise).2
  obtain ⟨φ, x_sol, hφ, hx_conv⟩ := K.variationalTikhonov_convergence_subseq
    ((nullIntersection_def K wd hi μ x₀).mp hinter)
    (ker_seq_eq_invariantNullSpace hwd hhi hμ hnull hδ_pos y_seq)
    (invariantNullSpace_def wd hi μ x₀).symm hD
    ((existenceHypothesis_def K y).mp hex) hnoise hδ_lim hαk_pos hαk_lim hδαk_lim
    (fun k ↦ isMinOn_tikhonov_of_graphLa (hmin k))
  obtain ⟨hsol, hpen⟩ := thm_convergence_of_subseq hex hwd hhi hμ hconv hLip hα_pos hα_lim
    hδα_lim hδ_pos hδ_lim hnoise hmin hφ hx_conv
  exact ⟨φ, x_sol, hφ, hx_conv, hsol, hpen⟩

/-- Full-sequence regularization convergence of `graphLa+Ψ` when the graph-minimizing solution
$x_{\mathrm{sol}}$ is unique: the entire sequence $x_k$ converges to $x_{\mathrm{sol}}$ and
$\|\Delta_{\Psi^{\delta_k}_{\Theta_k}} x_k\|_1 \to \|\Delta_{x_0} x_{\mathrm{sol}}\|_1$. -/
theorem thm_convergence_of_unique [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y}
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hconv : PsiConvergence Ψ Θ_rule y x₀)
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {α : ℝ → ℝ} (hα_pos : ∀ δ > 0, 0 < α δ)
    (hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0))
    (hδα_lim : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0))
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k)
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) (α (δ_seq k))) Set.univ (x_seq k))
    {x_sol : EuclideanSpace ℝ P}
    (hx_sol : IsGraphMinimizingSol K wd hi μ x₀ y x_sol)
    (huniq : ∀ u : EuclideanSpace ℝ P, IsGraphMinimizingSol K wd hi μ x₀ y u → u = x_sol) :
    Tendsto x_seq atTop (𝓝 x_sol) ∧
      Tendsto (fun k ↦ ‖inducedLaplacianL1 wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) (x_seq k)‖)
        atTop (𝓝 ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖) := by
  obtain ⟨hαk_pos, hαk_lim, hδαk_lim⟩ :=
    tendsto_schedule_along_seq hα_pos hα_lim hδα_lim hδ_pos hδ_lim
  have hD := (lem_stability_seq hwd hhi hμ hLip hconv hδ_pos hδ_lim hnoise).2
  exact K.variationalTikhonov_convergence_of_unique
    ((nullIntersection_def K wd hi μ x₀).mp hinter)
    (ker_seq_eq_invariantNullSpace hwd hhi hμ hnull hδ_pos y_seq)
    (invariantNullSpace_def wd hi μ x₀).symm hD
    hnoise hδ_lim hαk_pos hαk_lim hδαk_lim
    (fun k ↦ isMinOn_tikhonov_of_graphLa (hmin k))
    ((isGraphMinimizingSol_def K wd hi μ x₀ y x_sol).mp hx_sol)
    (fun u hu ↦ huniq u ((isGraphMinimizingSol_def K wd hi μ x₀ y u).mpr hu))

/-- Generalized $\ell^r$ regularization convergence ($1 \le r \le \infty$) for
`graphLaFunctionalLp`: every sequence of $\ell^r$-regularized `graphLa+Ψ` minimizers admits a
subsequence converging to an $\ell^r$-penalty-minimizing solution $x_{\mathrm{sol}}$ of $K x = y$,
with $\|\Delta_{\Psi^{\delta_{k'}}_{\Theta_{k'}}} x_{k'}\|_r \to
\|\Delta_{x_0} x_{\mathrm{sol}}\|_r$. -/
theorem thm_convergence_lp [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y} (hex : ExistenceHypothesis K y)
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hconv : PsiConvergence Ψ Θ_rule y x₀)
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {α : ℝ → ℝ} (hα_pos : ∀ δ > 0, 0 < α δ)
    (hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0))
    (hδα_lim : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] 0) (𝓝 0))
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k)
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctionalLp r K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) (α (δ_seq k))) Set.univ (x_seq k)) :
    ∃ (φ : ℕ → ℕ) (x_sol : EuclideanSpace ℝ P),
      StrictMono φ ∧ Tendsto (x_seq ∘ φ) atTop (𝓝 x_sol) ∧
      K.IsPenaltyMinSol (inducedLaplacianLp r wd hi μ x₀) y x_sol ∧
      Tendsto (fun j ↦ ‖inducedLaplacianLp r wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq (φ j)) (y_seq (φ j))) (x_seq (φ j))‖)
        atTop (𝓝 ‖inducedLaplacianLp r wd hi μ x₀ x_sol‖) := by
  obtain ⟨hαk_pos, hαk_lim, hδαk_lim⟩ :=
    tendsto_schedule_along_seq hα_pos hα_lim hδα_lim hδ_pos hδ_lim
  have hker : ∀ k : ℕ,
      LinearMap.ker
        (inducedLaplacianLp r wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))).toLinearMap =
        invariantNullSpace wd hi μ x₀ := fun k ↦
    ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ
      ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull (δ_seq k) (hδ_pos k) (y_seq k))
  have hker₀ := ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ
    ((nullStability_def wd hi x₀ x₀).mpr fun _ _ ↦ Iff.rfl)
  have hD := tendsto_inducedLaplacianLp_of_tendsto r hwd hhi hμ hLip
    (hconv.tendsto_seq hδ_pos hδ_lim hnoise)
  have hmin' : ∀ k, IsMinOn
      (K.variationalTikhonovObj
        (inducedLaplacianLp r wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)))
        (y_seq k) (α (δ_seq k))) Set.univ (x_seq k) := fun k ↦ by
    rw [← graphLaFunctionalLp_def]; exact hmin k
  obtain ⟨φ, x_sol, hφ, hx_conv⟩ := K.variationalTikhonov_convergence_subseq
    ((nullIntersection_def K wd hi μ x₀).mp hinter) hker hker₀ hD
    ((existenceHypothesis_def K y).mp hex) hnoise hδ_lim hαk_pos hαk_lim hδαk_lim hmin'
  obtain ⟨hsol, hpen⟩ := K.variationalTikhonov_convergence_of_subseq hD
    ((existenceHypothesis_def K y).mp hex) hnoise hδ_lim hαk_pos hαk_lim hδαk_lim hmin' hφ hx_conv
  exact ⟨φ, x_sol, hφ, hx_conv, hsol, hpen⟩

end RegularizationConvergence

/-! ### 4. Functional Comparison Inequality and Unscaled-Inequality Counterexample -/

section GammaInequalitiesAndErratum

variable {P Y : Type*}

/-- Sharp $\alpha$-scaled comparison inequality between two `graphLa+Ψ` functionals at parameter
$\alpha \ge 0$: for all reference signals $z_1, z_2 \in \ell^2(P)$, observations $y_1, y_2 \in Y$,
and $x \in \ell^2(P)$,
$$\Gamma_{z_1, y_1, \alpha}(x) \le 2\,\Gamma_{z_2, y_2, \alpha}(x) + \|y_1 - y_2\|_2^2
  + \alpha \|(\Delta_{z_1} - \Delta_{z_2}) x\|_1.$$ -/
theorem lemma_Gamma_inequalities [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z₁ z₂ : EuclideanSpace ℝ P) (y₁ y₂ : Y)
    {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ P) :
    graphLaFunctional K wd hi μ z₁ y₁ α x ≤
      2 * graphLaFunctional K wd hi μ z₂ y₂ α x + ‖y₁ - y₂‖ ^ 2 +
        α * ‖(inducedLaplacianL1 wd hi μ z₁ - inducedLaplacianL1 wd hi μ z₂) x‖ := by
  rw [graphLaFunctional_def, graphLaFunctional_def]
  exact K.variationalTikhonovObj_le_two_mul_add _ _ y₁ y₂ hα x

/-- Unscaled comparison corollary for $0 \le \alpha \le 1$: when $\alpha \le 1$, the factor $\alpha$
on the Laplacian-difference term may be dropped. -/
theorem lemma_Gamma_inequalities_of_le_one [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z₁ z₂ : EuclideanSpace ℝ P) (y₁ y₂ : Y)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : EuclideanSpace ℝ P) :
    graphLaFunctional K wd hi μ z₁ y₁ α x ≤
      2 * graphLaFunctional K wd hi μ z₂ y₂ α x + ‖y₁ - y₂‖ ^ 2 +
        ‖(inducedLaplacianL1 wd hi μ z₁ - inducedLaplacianL1 wd hi μ z₂) x‖ := by
  have h := lemma_Gamma_inequalities K wd hi μ z₁ z₂ y₁ y₂ hα0 x
  linarith [mul_le_mul_of_nonneg_right hα1
    (norm_nonneg ((inducedLaplacianL1 wd hi μ z₁ - inducedLaplacianL1 wd hi μ z₂) x))]

private lemma lipschitzWith_gaussianIntensity_one :
    LipschitzWith 1 (gaussianIntensity 1) := by
  have hfun : gaussianIntensity 1 = fun s : ℝ ↦ Real.exp (-(s * s)) := by
    ext s; simp [gaussianIntensity_apply, sq]
  refine lipschitzWith_of_nnNorm_deriv_le (f := gaussianIntensity 1)
    (fun t ↦ by
      rw [hfun]
      exact (((hasDerivAt_id t).mul (hasDerivAt_id t)).neg.exp).differentiableAt)
    fun t ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * s)))
      (Real.exp (-(t * t)) * -(1 * t + t * 1)) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).neg).exp
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, hfun, hd.deriv]
  have h2t : 2 * |t| ≤ t * t + 1 := by
    have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg (|t| - 1)
    have habs2 : |t| ^ 2 = t * t := by rw [sq_abs, sq]
    linarith
  have hexp_ge : t * t + 1 ≤ Real.exp (t * t) := Real.add_one_le_exp (t * t)
  have hexp_pos : 0 < Real.exp (-(t * t)) := Real.exp_pos _
  have hrw : Real.exp (-(t * t)) * -(1 * t + t * 1) = (-2 * t) * Real.exp (-(t * t)) := by ring
  rw [hrw]
  calc |(-2 * t) * Real.exp (-(t * t))|
      = (2 * |t|) * Real.exp (-(t * t)) := by
        rw [abs_mul, abs_mul, abs_of_pos hexp_pos]; norm_num
    _ ≤ Real.exp (t * t) * Real.exp (-(t * t)) :=
        mul_le_mul_of_nonneg_right (h2t.trans hexp_ge) hexp_pos.le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Genuine-carrier disproof of the unscaled comparison inequality on `EuclideanSpace ℝ (Fin 2)`:
with $K = \mathrm{id}$, unit off-diagonal weights on `Fin 2`, Gaussian intensity kernel
$h_{\mathrm{i}} = \exp(-t^2)$, constant node measure $\mu \equiv 1$, identity preliminary
reconstructor $\Psi_\Theta(y^\delta) = y^\delta$, $y = 0$, and $\alpha = 100 > 0$, all standing
hypotheses hold, yet for $y_1 = (0, 0)$, $y_2 = (3, 0)$, and $x = (1, 0)$ the unscaled inequality
$$2\,\Gamma_{y_2}(x) + \|y_1 - y_2\|_2^2 + \|(\Delta_{y_1} - \Delta_{y_2}) x\|_1 < \Gamma_{y_1}(x)$$
fails strictly. -/
theorem counterexample_lemma_Gamma_inequalities_unscaled :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let wd : Fin 2 → Fin 2 → ℝ := fun p q ↦ if p = q then 0 else 1
    let hi : ℝ → ℝ := gaussianIntensity 1
    let μ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 1
    let Ψ : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ z ↦ z
    let Θ_rule : ℝ → EuclideanSpace ℝ (Fin 2) → Unit := fun _ _ ↦ ()
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let α : ℝ := 100
    ExistenceHypothesis K y ∧
      IsGraphWeight wd ∧
      (∀ t, 0 ≤ hi t) ∧
      IsInducedNodeMeasure μ ∧
      PsiConvergence Ψ Θ_rule y x₀ ∧
      (∀ δ y_δ, PsiStability Ψ Θ_rule δ y_δ) ∧
      UniformNullStability wd hi Ψ Θ_rule x₀ ∧
      NullIntersection K wd hi μ x₀ ∧
      KernelMeasureLipschitz hi μ ∧
      0 < α ∧
      ∃ y₁ y₂ x : EuclideanSpace ℝ (Fin 2),
        2 * graphLaFunctional K wd hi μ (Ψ () y₂) y₂ α x + ‖y₁ - y₂‖ ^ 2 +
            ‖(inducedLaplacianL1 wd hi μ (Ψ () y₁) -
                inducedLaplacianL1 wd hi μ (Ψ () y₂)) x‖ <
          graphLaFunctional K wd hi μ (Ψ () y₁) y₁ α x := by
  intro K wd hi μ Ψ Θ_rule y x₀ α
  have hwd : IsGraphWeight wd := by
    rw [isGraphWeight_iff]
    refine ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun p ↦ by simp [wd], fun _ ↦ Summable.of_finite⟩
    · dsimp [wd]; split_ifs <;> norm_num
    · dsimp [wd]; simp [eq_comm]
  refine ⟨(existenceHypothesis_def K y).mpr ⟨0, by simp [K, y]⟩, hwd,
    gaussianIntensity_nonneg 1, (isInducedNodeMeasure_def μ).mpr fun _ _ ↦ zero_lt_one,
    ?_, ?_, ?_, ?_, ?_, by norm_num [α], ?_⟩
  · rw [psiConvergence_def]
    refine fun ε hε ↦ ⟨ε / 2, half_pos hε, fun δ _ hδ_le y_δ hy_δ ↦ ?_⟩
    simp only [reconstructorAt_apply, Ψ, x₀, y] at hy_δ ⊢; linarith
  · intro δ y_δ; rw [psiStability_def]; intro _ y_seq _ hy_lim
    refine ⟨tendsto_const_nhds, ?_⟩
    simpa only [reconstructorAt_apply, Ψ] using hy_lim
  · rw [uniformNullStability_def]; intro _ _ _
    rw [nullStability_def]; intro p q
    rw [inducedWeight_pos_iff_of_pos (gaussianIntensity_pos 1),
      inducedWeight_pos_iff_of_pos (gaussianIntensity_pos 1)]
  · rw [nullIntersection_def]
    have hkerK : LinearMap.ker (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ⊥ := LinearMap.ker_id
    rw [hkerK, bot_inf_eq]
  · rw [kernelMeasureLipschitz_def]
    exact ⟨⟨1, lipschitzWith_gaussianIntensity_one⟩, fun _ ↦ ⟨0, LipschitzWith.const 1⟩⟩
  · let y₁ : EuclideanSpace ℝ (Fin 2) := 0
    let y₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 0)
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    refine ⟨y₁, y₂, x, ?_⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hy1_norm : ‖K x - y₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [K, y₁, x, h10]
    have hy2_norm : ‖K x - y₂‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [K, y₂, x, h10]; norm_num
    have hy12_norm : ‖y₁ - y₂‖ ^ 2 = 9 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [y₁, y₂, h10]; norm_num
    have hL1_y1_0 : inducedLaplacianL1 wd hi μ (Ψ () y₁) x 0 = 1 := by
      rw [inducedLaplacianL1_apply_eq_sum, Fin.sum_univ_two]; simp [wd, hi, μ, Ψ, y₁, x, h10]
    have hL1_y1_1 : inducedLaplacianL1 wd hi μ (Ψ () y₁) x 1 = -1 := by
      rw [inducedLaplacianL1_apply_eq_sum, Fin.sum_univ_two]
      simp [wd, hi, μ, Ψ, y₁, x, h10]
    have hL1_y2_0 : inducedLaplacianL1 wd hi μ (Ψ () y₂) x 0 = Real.exp (-9) := by
      rw [inducedLaplacianL1_apply_eq_sum, Fin.sum_univ_two]
      simp [wd, hi, μ, Ψ, y₂, x, h10, gaussianIntensity_apply]; norm_num
    have hL1_y2_1 : inducedLaplacianL1 wd hi μ (Ψ () y₂) x 1 = -Real.exp (-9) := by
      rw [inducedLaplacianL1_apply_eq_sum, Fin.sum_univ_two]
      simp [wd, hi, μ, Ψ, y₂, x, h10, gaussianIntensity_apply]; norm_num
    have hexp_pos : 0 < Real.exp (-9) := Real.exp_pos (-9)
    have hexp_le_one : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hexp_le_tenth : Real.exp (-9) ≤ 1 / 10 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (9 : ℝ)])
    have hnorm_y1 : ‖inducedLaplacianL1 wd hi μ (Ψ () y₁) x‖ = 2 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, hL1_y1_0, hL1_y1_1]; norm_num
    have hnorm_y2 : ‖inducedLaplacianL1 wd hi μ (Ψ () y₂) x‖ = 2 * Real.exp (-9) := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, hL1_y2_0, hL1_y2_1,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hexp_pos]; ring
    have hnorm_diff : ‖(inducedLaplacianL1 wd hi μ (Ψ () y₁) -
          inducedLaplacianL1 wd hi μ (Ψ () y₂)) x‖ = 2 * (1 - Real.exp (-9)) := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp only [sub_apply, PiLp.sub_apply, hL1_y1_0, hL1_y1_1, hL1_y2_0, hL1_y2_1,
        Real.norm_eq_abs]
      have hsub1 : (-1 : ℝ) - -Real.exp (-9) = -(1 - Real.exp (-9)) := by ring
      rw [hsub1, abs_neg, abs_of_nonneg (by linarith)]; ring
    rw [graphLaFunctional_apply, graphLaFunctional_apply, hy1_norm, hy2_norm, hy12_norm,
      hnorm_y1, hnorm_y2, hnorm_diff]
    dsimp [α]; linarith

end GammaInequalitiesAndErratum

/-! ### 5. Sequential Laplacian Perturbation and Fixed-Parameter Stability -/

section FixedParameterStability

variable {Θ_space P Y : Type*}

/-- Sequential Laplacian perturbation bound at fixed noise level $\delta$ and datum $y^\delta$:
under `PsiStability` at $(\delta, y^\delta)$, for any $\delta_k \to \delta$ and
$y^{\delta_k} \to y^\delta$, there exists $c > 0$ independent of $x$ such that
$\|\Delta_{\Psi^{\delta_k}_{\Theta_k}} x - \Delta_{\Psi^\delta_\Theta} x\|_1 \le
c \|x\|_1 \|\Psi^{\delta_k}_{\Theta_k} - \Psi^\delta_\Theta\|_2 \to 0$ as $k \to \infty$, with
operator-norm convergence $\Delta_{\Psi^{\delta_k}_{\Theta_k}} \to \Delta_{\Psi^\delta_\Theta}$. -/
theorem lemma_Lapl_bound [Fintype P] [TopologicalSpace Θ_space] [TopologicalSpace Y]
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    (hLip : KernelMeasureLipschitz hi μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {δ : ℝ} {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ)) :
    (∃ c > 0,
      (∀ k : ℕ, ∀ x : EuclideanSpace ℝ P,
        ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) x -
            inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) x‖ ≤
          c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ *
            ‖reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k) -
              reconstructorAt Ψ Θ_rule δ y_δ‖) ∧
      (∀ x : EuclideanSpace ℝ P,
        Tendsto (fun k ↦ c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ *
          ‖reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k) -
            reconstructorAt Ψ Θ_rule δ y_δ‖) atTop (𝓝 0))) ∧
      Tendsto (fun k ↦ inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)))
        atTop (𝓝 (inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ))) := by
  have hz_lim := ((psiStability_def Ψ Θ_rule δ y_δ).mp hstab δ_seq y_seq hδ_lim hy_lim).2
  obtain ⟨⟨c, hc_pos, hc⟩, hclm⟩ := tendsto_inducedLaplacianL1_of_tendsto hwd hhi hμ hLip hz_lim
  refine ⟨⟨c, hc_pos, hc, fun x ↦ ?_⟩, hclm⟩
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz_lim).const_mul
    (c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖)

/-- Subsequential fixed-parameter stability characterization: for any $\delta_k \to \delta$ and
$y^{\delta_k} \to y^\delta$, the limit $x^*$ of any convergent subsequence of `graphLa+Ψ`
minimizers is a global minimizer of the unperturbed $(\delta, y^\delta)$ variational functional. -/
theorem thm_stability_of_subseq [Fintype P] [TopologicalSpace Θ_space]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) (hLip : KernelMeasureLipschitz hi μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {δ : ℝ} {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ))
    {α : ℝ} {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) α) Set.univ (x_seq k))
    {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ P}
    (hφ : StrictMono φ) (hx_conv : Tendsto (x_seq ∘ φ) atTop (𝓝 xStar)) :
    IsMinOn (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
      Set.univ xStar := by
  have hD := (lemma_Lapl_bound hwd hhi hμ hLip hstab hδ_lim hy_lim).2
  rw [graphLaFunctional_def]
  exact K.variationalTikhonov_stability_of_subseq hD hy_lim
    (fun k ↦ isMinOn_tikhonov_of_graphLa (hmin k)) hφ hx_conv

private lemma exists_shifted_stability_data [Fintype P] [TopologicalSpace Θ_space]
    [TopologicalSpace Y] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P} (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {δ : ℝ} (hδ : 0 < δ) {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ)) :
    ∃ k₀ : ℕ,
      (∀ j : ℕ, LinearMap.ker
        (inducedLaplacianL1 wd hi μ
          (reconstructorAt Ψ Θ_rule (δ_seq (j + k₀)) (y_seq (j + k₀)))).toLinearMap =
        invariantNullSpace wd hi μ x₀) ∧
      LinearMap.ker
        (inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ)).toLinearMap =
        invariantNullSpace wd hi μ x₀ ∧
      Tendsto (fun j ↦ inducedLaplacianL1 wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq (j + k₀)) (y_seq (j + k₀))))
        atTop (𝓝 (inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ))) ∧
      Tendsto (fun j ↦ y_seq (j + k₀)) atTop (𝓝 y_δ) := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hδ_lim.eventually (lt_mem_nhds hδ))
  have hD_full := (lemma_Lapl_bound hwd hhi hμ hLip hstab hδ_lim hy_lim).2
  refine ⟨k₀, fun j ↦ lem_null_stability hwd hhi hμ
      ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull (δ_seq (j + k₀))
        (hk₀ (j + k₀) (Nat.le_add_left k₀ j)) (y_seq (j + k₀))),
    lem_null_stability hwd hhi hμ
      ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ),
    hD_full.comp (tendsto_add_atTop_nat k₀), hy_lim.comp (tendsto_add_atTop_nat k₀)⟩

/-- Fixed-parameter data-perturbation stability of `graphLa+Ψ`: for fixed $\delta > 0$,
$\alpha > 0$, and $y^\delta \in Y$, and any sequences $\delta_k \to \delta$ and
$y^{\delta_k} \to y^\delta$ (without requiring $\delta_k > 0$ for all $k$), every sequence of
perturbed `graphLa+Ψ` minimizers admits a subsequence converging to a global minimizer of the
target $(\delta, y^\delta)$ functional. -/
theorem thm_stability [Fintype P] [TopologicalSpace Θ_space]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 < α)
    {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ))
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) α) Set.univ (x_seq k)) :
    ∃ (φ : ℕ → ℕ) (xStar : EuclideanSpace ℝ P),
      StrictMono φ ∧ Tendsto (x_seq ∘ φ) atTop (𝓝 xStar) ∧
      IsMinOn (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        Set.univ xStar := by
  obtain ⟨k₀, hker_s, hker_t, hD_s, hy_s⟩ :=
    exists_shifted_stability_data hwd hhi hμ hnull hLip hδ hstab hδ_lim hy_lim
  obtain ⟨ψ, xStar, hψ, hconv_s⟩ := K.variationalTikhonov_stability_subseq
    ((nullIntersection_def K wd hi μ x₀).mp hinter) hker_s hker_t hD_s hy_s hα
    (fun j ↦ isMinOn_tikhonov_of_graphLa (hmin (j + k₀)))
  let φ : ℕ → ℕ := fun j ↦ ψ j + k₀
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) k₀
  have hconv : Tendsto (x_seq ∘ φ) atTop (𝓝 xStar) := hconv_s
  exact ⟨φ, xStar, hφ, hconv,
    thm_stability_of_subseq hwd hhi hμ hLip hstab hδ_lim hy_lim hmin hφ hconv⟩

/-- Full-sequence fixed-parameter stability when the target $(\delta, y^\delta)$ functional admits
a unique global minimizer $x^*$: the entire sequence $x_k$ converges to $x^*$. -/
theorem thm_stability_of_unique [Fintype P] [TopologicalSpace Θ_space]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 < α)
    {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ))
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) α) Set.univ (x_seq k))
    {xStar : EuclideanSpace ℝ P}
    (huniq : ∀ u : EuclideanSpace ℝ P,
      IsMinOn (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        Set.univ u → u = xStar) :
    Tendsto x_seq atTop (𝓝 xStar) := by
  obtain ⟨k₀, hker_s, hker_t, hD_s, hy_s⟩ :=
    exists_shifted_stability_data hwd hhi hμ hnull hLip hδ hstab hδ_lim hy_lim
  exact (tendsto_add_atTop_iff_nat k₀).mp <|
    K.variationalTikhonov_stability_of_unique
      ((nullIntersection_def K wd hi μ x₀).mp hinter) hker_s hker_t hD_s hy_s hα
      (fun j ↦ isMinOn_tikhonov_of_graphLa (hmin (j + k₀)))
      fun u hu ↦ huniq u (by rw [graphLaFunctional_def]; exact hu)

/-- Generalized $\ell^r$ fixed-parameter data-perturbation stability ($1 \le r \le \infty$) for
`graphLaFunctionalLp`: for fixed $\delta > 0$, $\alpha > 0$, and $y^\delta \in Y$, and any
sequences $\delta_k \to \delta$ and $y^{\delta_k} \to y^\delta$, every sequence of perturbed
$\ell^r$-regularized `graphLa+Ψ` minimizers admits a subsequence converging to a global minimizer
of the target $(\delta, y^\delta)$ functional. -/
theorem thm_stability_lp [Fintype P] [TopologicalSpace Θ_space]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {K : EuclideanSpace ℝ P →L[ℝ] Y} {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ)
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀)
    (hinter : NullIntersection K wd hi μ x₀)
    (hLip : KernelMeasureLipschitz hi μ)
    {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 < α)
    {y_δ : Y} (hstab : PsiStability Ψ Θ_rule δ y_δ)
    {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_lim : Tendsto δ_seq atTop (𝓝 δ)) (hy_lim : Tendsto y_seq atTop (𝓝 y_δ))
    {x_seq : ℕ → EuclideanSpace ℝ P}
    (hmin : ∀ k, IsMinOn
      (graphLaFunctionalLp r K wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k))
        (y_seq k) α) Set.univ (x_seq k)) :
    ∃ (φ : ℕ → ℕ) (xStar : EuclideanSpace ℝ P),
      StrictMono φ ∧ Tendsto (x_seq ∘ φ) atTop (𝓝 xStar) ∧
      IsMinOn (graphLaFunctionalLp r K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
        Set.univ xStar := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hδ_lim.eventually (lt_mem_nhds hδ))
  have hz_lim := ((psiStability_def Ψ Θ_rule δ y_δ).mp hstab δ_seq y_seq hδ_lim hy_lim).2
  have hD_full := tendsto_inducedLaplacianLp_of_tendsto r hwd hhi hμ hLip hz_lim
  have hker_s : ∀ j : ℕ, LinearMap.ker
      (inducedLaplacianLp r wd hi μ
        (reconstructorAt Ψ Θ_rule (δ_seq (j + k₀)) (y_seq (j + k₀)))).toLinearMap =
      invariantNullSpace wd hi μ x₀ := fun j ↦
    ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ
      ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull (δ_seq (j + k₀))
        (hk₀ (j + k₀) (Nat.le_add_left k₀ j)) (y_seq (j + k₀)))
  have hker_t : LinearMap.ker
      (inducedLaplacianLp r wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ)).toLinearMap =
      invariantNullSpace wd hi μ x₀ :=
    ker_inducedLaplacianLp_eq_invariantNullSpace r hwd hhi hμ
      ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ)
  have hmin' : ∀ k, IsMinOn
      (K.variationalTikhonovObj
        (inducedLaplacianLp r wd hi μ (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)))
        (y_seq k) α) Set.univ (x_seq k) := fun k ↦ by
    rw [← graphLaFunctionalLp_def]; exact hmin k
  obtain ⟨ψ, xStar, hψ, hconv_s⟩ := K.variationalTikhonov_stability_subseq
    ((nullIntersection_def K wd hi μ x₀).mp hinter) hker_s hker_t
    (hD_full.comp (tendsto_add_atTop_nat k₀)) (hy_lim.comp (tendsto_add_atTop_nat k₀)) hα
    (fun j ↦ hmin' (j + k₀))
  let φ : ℕ → ℕ := fun j ↦ ψ j + k₀
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) k₀
  have hconv : Tendsto (x_seq ∘ φ) atTop (𝓝 xStar) := hconv_s
  refine ⟨φ, xStar, hφ, hconv, ?_⟩
  rw [graphLaFunctionalLp_def]
  exact K.variationalTikhonov_stability_of_subseq hD_full hy_lim hmin' hφ hconv

end FixedParameterStability

end Papers.arxiv_2312_16936
