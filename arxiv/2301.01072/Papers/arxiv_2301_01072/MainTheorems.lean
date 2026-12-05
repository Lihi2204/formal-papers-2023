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

public import Papers.arxiv_2301_01072.ModelBounds
public import Papers.arxiv_2301_01072.Regularization
public import Papers.arxiv_2301_01072.TwoComponentNoGap

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Unconditional Higher Integrability Theorems for Splitting Problems with Asymmetrical Growth

Unconditional Section 1 (`Theorem 1.1`), Section 2 (`Theorem 2.1`), and Section 5
(`Remarks 1.1, 5.1, 5.2`) higher integrability theorems of
Bildhauer & Fuchs (`arXiv:2301.01072v1`) for arbitrary bounded local minimizers
$u \in L^\infty(\Omega) \cap E_f(\Omega)$ — without any a priori
$W^{2,2}_{\mathrm{loc}} \cap W^{1,\infty}_{\mathrm{loc}}$ regularity assumption — obtained by
combining the uniform a priori estimates (`AprioriEstimates.lean`, `TwoComponentNoGap.lean`) with
the Section 3 Hilbert–Haar regularization lemma (`Regularization.lean`, `Lemma 3.1`) and Fatou
limit passage (`RegularizationMollify.lean`):

1. `higher_integrability_general` & `higher_integrability_general_ball` (`Theorem 2.1`):
   uniform higher integrability (`IntegrableOn` + integral bound $\le C$) with
   $\gamma > -1/2$ for all bounded local minimizers under general regular-growth hypotheses
   (`IsRegularGrowthComponent`) and the repaired admissible exponent gap conditions
   (`IsAdmissibleExponentGap`).
2. `higher_integrability_general_of_memLp`: direct qualitative corollary for any local minimizer
   with $u \in L^\infty(\Omega)$.
3. `higher_integrability_model` & `higher_integrability_model_ball` (`Theorem 1.1`):
   specialization to the asymmetrical power-growth model class (`IsAsymmetricModelComponent`) under
   `IsModelExponentGap`.
4. `higher_integrability_two_component_no_gap` & `higher_integrability_two_component_no_gap_ball`
   (`Remarks 1.1, 5.1, 5.2`): unconditional two-component symmetric higher integrability for any
   $1 < q_2 \le q_1$ with no exponent gap restriction.
5. `exists_nontrivial_higher_integrability_witness`: unconditional joint-hypothesis non-vacuity
   witness instantiating `higher_integrability_model_ball` on the concrete asymmetrical minimizer
   from `ModelBounds.exists_nontrivial_model_and_minimizer`.

## Main declarations

* `Papers.arxiv_2301_01072.higher_integrability_general`: Theorem 2.1 on
  $B_{2r}(x_0)$ with cutoff.
* `Papers.arxiv_2301_01072.higher_integrability_general_ball`: Theorem 2.1 on inner ball
  $B_r(x_0)$.
* `Papers.arxiv_2301_01072.higher_integrability_general_of_memLp`: Theorem 2.1 qualitative
  `MemLp` corollary.
* `Papers.arxiv_2301_01072.higher_integrability_model`: Theorem 1.1 on
  $B_{2r}(x_0)$ with cutoff.
* `Papers.arxiv_2301_01072.higher_integrability_model_ball`: Theorem 1.1 on inner ball
  $B_r(x_0)$.
* `Papers.arxiv_2301_01072.higher_integrability_two_component_no_gap`: unconditional
  two-component no-gap higher integrability (`Remarks 1.1, 5.1, 5.2`).
* `Papers.arxiv_2301_01072.higher_integrability_two_component_no_gap_ball`: two-component
  no-gap higher integrability on inner ball $B_r(x_0)$.
* `Papers.arxiv_2301_01072.exists_nontrivial_higher_integrability_witness`: concrete
  non-degenerate instantiation of `higher_integrability_model_ball`.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 1 (`Theorem \ref{main}`, `Remark \ref{in rem 2}`): `higher_integrability_model`,
    `higher_integrability_model_ball`, `higher_integrability_two_component_no_gap`.
  - Section 2 (`Theorem \ref{main 2}`): `higher_integrability_general`,
    `higher_integrability_general_ball`, `higher_integrability_general_of_memLp`.
  - Section 5 (`Remark \ref{proof rem 2}`, `Remark \ref{proof rem 3}`):
    `higher_integrability_two_component_no_gap`, `higher_integrability_two_component_no_gap_ball`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section AssemblyHelpers

/-- Enlarge a compactly contained open ball `closure (ball x₀ r) ⊆ Ω` to a strictly larger
closed ball `closedBall x₀ R ⊆ Ω` with `r < R`. -/
private lemma exists_enlarged_ball_subset_open {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r)
    (hsub : closure (Metric.ball x₀ r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ R : ℝ, r < R ∧ Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨r + 1, by linarith, fun x _ ↦ hsub (subset_closure ?_)⟩
    rw [Metric.mem_ball, Subsingleton.elim x x₀, dist_self]
    exact hr
  · have hNontriv : Nontrivial E := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨0, EuclideanSpace.single (0 : Fin (m + 1)) 1, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) h
        simp at this⟩
    have hcl : Metric.closedBall x₀ r ⊆ (Ω : Set E) := by
      rw [← closure_ball x₀ hr.ne']
      exact hsub
    obtain ⟨δ, hδ, hthick⟩ :=
      (isCompact_closedBall x₀ r).exists_thickening_subset_open Ω.isOpen hcl
    refine ⟨r + δ / 2, by linarith, fun x hx ↦ hthick ?_⟩
    rw [mem_thickening_iff]
    by_cases hle : dist x x₀ ≤ r
    · exact ⟨x, hle, by rw [dist_self]; exact hδ⟩
    · push Not at hle
      have hnorm_pos : 0 < ‖x - x₀‖ := by rw [← dist_eq_norm]; exact hr.trans hle
      let y : E := x₀ + (r / ‖x - x₀‖) • (x - x₀)
      refine ⟨y, ?_, ?_⟩
      · simp only [y, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le)]
        rw [div_mul_cancel₀ _ hnorm_pos.ne']
      · simp only [y, dist_eq_norm]
        have hsub_vec : x - (x₀ + (r / ‖x - x₀‖) • (x - x₀)) =
            (1 - r / ‖x - x₀‖) • (x - x₀) := by rw [sub_smul, one_smul]; abel
        have hle_norm : r < ‖x - x₀‖ := by rwa [← dist_eq_norm]
        rw [hsub_vec, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg, div_le_one hnorm_pos]; exact hle_norm.le),
          sub_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne']
        have hx' : ‖x - x₀‖ ≤ r + δ / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx
        linarith

/-- Smooth cutoff `η ∈ 𝓓(B_{2r}(x₀), ℝ)` satisfying `0 ≤ η ≤ 1`, `η ≡ 1` on `B_r(x₀)`, and
`‖∇η‖ ≤ cη / r` for some `cη ≥ 0`. -/
private lemma exists_ball_cutoff {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    ∃ (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ)) (cη : ℝ),
      0 ≤ cη ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
      (∀ x ∈ Metric.ball x₀ r, η x = 1) ∧
      (∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r) := by
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩
  have hK_sub : Metric.closedBall x₀ r ⊆ (B : Set (EuclideanSpace ℝ (Fin n))) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨ψ, M, hψ, hrange, hK_int, hcpt, htsupp, _, _, hgrad⟩ :=
    (isCompact_closedBall x₀ r).exists_contDiff_cutoff_with_bounds B.isOpen hK_sub
  let η : 𝓓(B, ℝ) := ⟨ψ, hψ, hcpt, htsupp⟩
  let cη : ℝ := max (M * r) 0
  refine ⟨η, cη, le_max_right _ _,
    fun x ↦ (hrange (mem_range_self x)).1,
    fun x ↦ (hrange (mem_range_self x)).2,
    fun x hx ↦ interior_subset (hK_int (ball_subset_closedBall hx)),
    fun x ↦ ?_⟩
  have h1 : ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ M := hgrad x
  have h2 : M ≤ cη / r := by
    rw [le_div_iff₀ hr]
    exact le_max_left _ _
  exact h1.trans h2

/-- Pass a uniform a priori weighted higher-integrability bound on regular local minimizers on
an enlarged interior ball `D = B_R(x₀) ⊆ Ω` to an arbitrary bounded local minimizer `u` on `Ω`
via Lemma 3.1 (`regularization_lemma`) and Fatou's lemma
(`integrableOn_and_integral_le_of_ae_tendsto_gradient`). -/
private lemma higher_integrability_limit_passage {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hr : 0 < r) (h2rR : 2 * r < R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {M0 E0 γ C : ℝ} (hM0 : 0 ≤ M0) (hC : 0 ≤ C) {k : ℕ}
    (hapriori : ∀ {v : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 1},
      IsRegularSobolevFun ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ v →
      IsLocalMinimizer f ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ v →
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), |W1p.value v x| ≤ M0) →
      splittingEnergy f ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ v ≤ E0 + 1 →
      ∀ i : Fin n,
        (∫ x in Metric.ball x₀ (2 * r),
          f i (W1p.gradient v x i) * gammaWeight |W1p.gradient v x i| ^ (1 + γ) *
            (η x) ^ (2 * k)) ≤ C)
    {u : W1p volume Ω 1}
    (hu_linf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M0)
    (hmin : IsLocalMinimizer f Ω u) (hE : splittingEnergy f Ω u ≤ E0) (i : Fin n) :
    IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
      gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
      (Metric.ball x₀ (2 * r)) volume ∧
    (∫ x in Metric.ball x₀ (2 * r),
      f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
        (η x) ^ (2 * k)) ≤ C := by
  let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩
  have hR : 0 < R := by linarith
  have hD_sub_Ω : D ≤ Ω := ball_subset_closedBall.trans hDΩ
  have hVD : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.ball_subset_ball h2rR.le
  have hclVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (D : Set (EuclideanSpace ℝ (Fin n))) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball h2rR)
  have hreg_seq := regularization_lemma hn hf hmin hM0 hu_linf hR hDΩ
  rcases hreg_seq with ⟨_, u_seq, _, _, _, _, _, _, hlinf_m, hreg_m, hE_m, σ, _, hgrad_ae⟩
  let u_D : W1p volume D 1 := W1p.restrictL hD_sub_Ω u
  have hgrad_uD : W1p.gradient u_D =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u :=
    W1p.gradient_restrictL_ae hD_sub_Ω u
  have hgrad_uD_V : W1p.gradient u_D =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u :=
    hgrad_uD.filter_mono (ae_mono (Measure.restrict_mono hVD le_rfl))
  have hae_V : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x) atTop (𝓝 (W1p.gradient u_D x)) := by
    filter_upwards [hgrad_ae.filter_mono (ae_mono (Measure.restrict_mono hVD le_rfl)),
      hgrad_uD_V] with x hx1 hx2
    rwa [hx2]
  have hbound_m : ∀ m,
      IntegrableOn (fun x ↦ f i (W1p.gradient (u_seq (σ m)) x i) *
        gammaWeight |W1p.gradient (u_seq (σ m)) x i| ^ (1 + γ) * (η x) ^ (2 * k))
        (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        f i (W1p.gradient (u_seq (σ m)) x i) *
          gammaWeight |W1p.gradient (u_seq (σ m)) x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤ C :=
    fun m ↦ ⟨integrableOn_weighted_grad_cutoff (hf i).nonneg (hf i).contDiff.continuous
        hclVD measure_ball_lt_top (hreg_m (σ m)).1 i (1 + γ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
        η.contDiff.continuous hη0 hη1 (2 * k),
      hapriori (hreg_m (σ m)).1 (hreg_m (σ m)).2.1 (hlinf_m (σ m))
        ((hE_m (σ m)).trans (by linarith)) i⟩
  have hfatou := integrableOn_and_integral_le_of_ae_tendsto_gradient
    (fun j t ↦ (hf j).nonneg t) (fun j ↦ (hf j).contDiff.continuous)
    hVD i η hη0 γ k hC hae_V hbound_m
  refine ⟨hfatou.1.congr_fun_ae (by filter_upwards [hgrad_uD_V] with x hx; rw [hx]), ?_⟩
  have heq : (∫ x in Metric.ball x₀ (2 * r),
      f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) =
      ∫ x in Metric.ball x₀ (2 * r),
      f i (W1p.gradient u_D x i) * gammaWeight |W1p.gradient u_D x i| ^ (1 + γ) *
        (η x) ^ (2 * k) :=
    integral_congr_ae (by filter_upwards [hgrad_uD_V] with x hx; rw [hx])
  rw [heq]
  exact hfatou.2

/-- Restrict an `IntegrableOn` + integral bound weighted by `η^{2k}` on `B_{2r}(x₀)` to the
unweighted inner ball `B_r(x₀)` where `η ≡ 1`. -/
private lemma integrableOn_and_integral_le_ball_of_cutoff {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf0 : ∀ i t, 0 ≤ f i t)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r γ C : ℝ} (hr : 0 < r) {k : ℕ}
    (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη_one : ∀ x ∈ Metric.ball x₀ r, η x = 1) (i : Fin n)
    (h : IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
        (Metric.ball x₀ (2 * r)) volume ∧
      (∫ x in Metric.ball x₀ (2 * r),
        f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
          (η x) ^ (2 * k)) ≤ C) :
    IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
      gammaWeight |W1p.gradient u x i| ^ (1 + γ)) (Metric.ball x₀ r) volume ∧
    (∫ x in Metric.ball x₀ r,
      f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ)) ≤ C := by
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x₀ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hEq : EqOn (fun x ↦ f i (W1p.gradient u x i) *
      gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
      (fun x ↦ f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ))
      (Metric.ball x₀ r) := fun x hx ↦ by
    dsimp only
    rw [hη_one x hx, one_pow, mul_one]
  refine ⟨(h.1.mono_set hsub).congr_fun hEq Metric.isOpen_ball.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun Metric.isOpen_ball.measurableSet hEq]
  exact (setIntegral_mono_set h.1
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg (hf0 i _)
      (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))
    (Filter.Eventually.of_forall hsub)).trans h.2

/-- Extract an explicit finite `L^∞` bound `M0 ≥ 0` from `MemLp (W1p.value u) ⊤`. -/
private lemma exists_linf_bound_of_memLp_top {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    (hu : MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let M0 : ℝ := (eLpNorm (W1p.value u) ⊤ μ).toReal
  refine ⟨M0, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNorm (W1p.value u) ⊤ μ ≠ ⊤ := hu.eLpNorm_lt_top.ne
  have heq : eLpNorm (W1p.value u) ⊤ μ = eLpNormEssSup (W1p.value u) μ :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable (W1p.value u))
  filter_upwards [ae_le_eLpNormEssSup (f := (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ))
    (μ := μ)] with x hx
  rw [← heq] at hx
  have h1 := ENNReal.toReal_mono hfin hx
  rwa [toReal_eNorm, Real.norm_eq_abs] at h1

end AssemblyHelpers

/-! ### Main Unconditional Higher Integrability Theorems (Theorems 2.1, 1.1, and Remarks) -/

section MainTheorems

/-- **Theorem 2.1: Unconditional higher integrability for general asymmetrical
growth.**
Under Assumption 2.1 (`IsRegularGrowthComponent`) and the repaired admissible exponent gap
conditions (`IsAdmissibleExponentGap`), on any ball $B_{2r}(x_0) \Subset \Omega$ with smooth
cutoff $\eta \in C_c^\infty(B_{2r}(x_0))$ ($0 \le \eta \le 1$, $\|\nabla\eta\| \le c_\eta / r$),
there exist $\gamma > -1/2$, an integer $k \ge 1$, and a uniform constant $C > 0$ depending only
on the structural parameters, $r$, $c_\eta$, $M_0$, and $E_0$ such that every bounded local
minimizer $u \in L^\infty(\Omega) \cap E_f(\Omega)$ with $|u| \le M_0$ a.e. and
$J[u, \Omega] \le E_0$ satisfies $f_i(\partial_i u)\Gamma^{1+\gamma}(|\partial_i u|)\eta^{2k}
\in L^1(B_{2r}(x_0))$ and
$$\int_{B_{2r}(x_0)} f_i(\partial_i u) \Gamma^{1+\gamma}(|\partial_i u|) \eta^{2k}\,dx \le C
\qquad \text{for all } i \in \{1, \dots, n\}.$$ -/
theorem higher_integrability_general {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r cη : ℝ} (hr : 0 < r) (hcη : 0 ≤ cη)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin n,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
            (Metric.ball x₀ (2 * r)) volume ∧
          (∫ x in Metric.ball x₀ (2 * r),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
              (η x) ^ (2 * k)) ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by norm_num, 1, le_rfl, 1, zero_lt_one, fun _ _ _ i ↦ i.elim0⟩
  · obtain ⟨R, h2rR, hDΩ⟩ := exists_enlarged_ball_subset_open (by linarith : 0 < 2 * r) hBΩ
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩
    have hVcpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
      (isCompact_closedBall x₀ (2 * r)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    have hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (D : Set (EuclideanSpace ℝ (Fin n))) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball h2rR)
    obtain ⟨γ, hγ, k, hk, C, hC, hapriori⟩ :=
      higher_integrability_general_apriori hf hgap hVcpt hVD η hη0 hη1 hcη hr hgradη
        hM0 (by linarith : 0 ≤ E0 + 1)
    exact ⟨γ, hγ, k, hk, C, hC, fun hu_linf hmin hE i ↦
      higher_integrability_limit_passage hn hf hr h2rR hDΩ η hη0 hη1 hM0 hC.le hapriori
        hu_linf hmin hE i⟩

/-- **Theorem 2.1 on the inner ball $B_r(x_0)$.** -/
theorem higher_integrability_general_ball {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin n,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ))
            (Metric.ball x₀ r) volume ∧
          (∫ x in Metric.ball x₀ r,
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ)) ≤ C := by
  obtain ⟨η, cη, hcη, hη0, hη1, hη_one, hgradη⟩ := exists_ball_cutoff (x₀ := x₀) hr
  obtain ⟨γ, hγ, k, _, C, hC, hbound⟩ :=
    higher_integrability_general hf hgap hr hcη hBΩ η hη0 hη1 hgradη hM0 hE0
  exact ⟨γ, hγ, C, hC, fun hu_linf hmin hE i ↦
    integrableOn_and_integral_le_ball_of_cutoff (fun j t ↦ (hf j).nonneg t) hr η hη0 hη_one i
      (hbound hu_linf hmin hE i)⟩

/-- **Theorem 2.1: qualitative higher integrability for any $L^\infty$ local
minimizer.** -/
theorem higher_integrability_general_of_memLp {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ k : Fin n, IsRegularGrowthComponent (f k) (delta k) (theta k) (qPos k) (qNeg k))
    (hgap : IsAdmissibleExponentGap qPos qNeg delta theta)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Ω 1}
    (hu_mem : MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧
      ∀ i : Fin n,
        IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + γ))
          (Metric.ball x₀ r) volume := by
  obtain ⟨M0, hM0, hu_linf⟩ := exists_linf_bound_of_memLp_top hu_mem
  obtain ⟨γ, hγ, _, _, hbound⟩ :=
    higher_integrability_general_ball hf hgap hr hBΩ hM0
      (le_max_right (splittingEnergy f Ω u) 0)
  exact ⟨γ, hγ, fun i ↦ (hbound hu_linf hmin (le_max_left _ _) i).1⟩

/-- **Theorem 1.1: Unconditional higher integrability for the asymmetrical model
class.**
Suppose each component $f_i$ satisfies the asymmetrical power-growth conditions
(`IsAsymmetricModelComponent`) with exponents $q_i^+, q_i^- > 1$ obeying `IsModelExponentGap`.
Then on any ball $B_{2r}(x_0) \Subset \Omega$ with smooth cutoff $\eta \in C_c^\infty(B_{2r}(x_0))$,
there exist $\gamma > -1/2$, $k \ge 1$, and a uniform $C > 0$ such that every bounded local
minimizer $u \in L^\infty(\Omega) \cap E_f(\Omega)$ with $|u| \le M_0$ a.e. and
$J[u, \Omega] \le E_0$ satisfies `IntegrableOn` and the uniform integral bound $\le C$. -/
theorem higher_integrability_model {n : ℕ}
    {f h H : Fin n → ℝ → ℝ} {qPos qNeg aLow aHigh : Fin n → ℝ}
    (hm : ∀ k : Fin n,
      IsAsymmetricModelComponent (f k) (h k) (H k) (qPos k) (qNeg k) (aLow k) (aHigh k))
    (hgap : IsModelExponentGap qPos qNeg)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r cη : ℝ} (hr : 0 < r) (hcη : 0 ≤ cη)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin n,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
            (Metric.ball x₀ (2 * r)) volume ∧
          (∫ x in Metric.ball x₀ (2 * r),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
              (η x) ^ (2 * k)) ≤ C := by
  have hqPos : ∀ k : Fin n, 1 < qPos k := fun k ↦
    ((isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp (hm k)).1
  have hqNeg : ∀ k : Fin n, 1 < qNeg k := fun k ↦
    ((isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp (hm k)).2.1
  exact higher_integrability_general
    (fun k ↦ (hm k).toIsRegularGrowthComponent)
    (IsAdmissibleExponentGap.of_isModelExponentGap hqPos hqNeg hgap)
    hr hcη hBΩ η hη0 hη1 hgradη hM0 hE0

/-- **Theorem 1.1 on the inner ball $B_r(x_0)$.** -/
theorem higher_integrability_model_ball {n : ℕ}
    {f h H : Fin n → ℝ → ℝ} {qPos qNeg aLow aHigh : Fin n → ℝ}
    (hm : ∀ k : Fin n,
      IsAsymmetricModelComponent (f k) (h k) (H k) (qPos k) (qNeg k) (aLow k) (aHigh k))
    (hgap : IsModelExponentGap qPos qNeg)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin n,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ))
            (Metric.ball x₀ r) volume ∧
          (∫ x in Metric.ball x₀ r,
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ)) ≤ C := by
  have hqPos : ∀ k : Fin n, 1 < qPos k := fun k ↦
    ((isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp (hm k)).1
  have hqNeg : ∀ k : Fin n, 1 < qNeg k := fun k ↦
    ((isAsymmetricModelComponent_def _ _ _ _ _ _ _).mp (hm k)).2.1
  exact higher_integrability_general_ball
    (fun k ↦ (hm k).toIsRegularGrowthComponent)
    (IsAdmissibleExponentGap.of_isModelExponentGap hqPos hqNeg hgap)
    hr hBΩ hM0 hE0

/-- **Remarks 1.1, 5.1, and 5.2: Unconditional two-component higher integrability without any
exponent gap condition.**
For $n = 2$ with symmetric growth components of arbitrary exponents $1 < q_2 \le q_1$ (no upper
bound on $q_1$ in terms of $q_2$), every bounded local minimizer $u \in L^\infty(\Omega) \cap
E_f(\Omega)$ satisfies the uniform higher-integrability estimate on $B_{2r}(x_0)$ with cutoff
$\eta$. -/
theorem higher_integrability_two_component_no_gap
    {f : Fin 2 → ℝ → ℝ} {q₁ q₂ : ℝ} (hq₂ : 1 < q₂) (hq_le : q₂ ≤ q₁)
    (hf0 : IsRegularGrowthComponent (f 0) 0 0 q₁ q₁)
    (hf1 : IsRegularGrowthComponent (f 1) 0 0 q₂ q₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r cη : ℝ} (hr : 0 < r) (hcη : 0 ≤ cη)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (η : 𝓓(⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩, ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ cη / r)
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin 2,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
            (Metric.ball x₀ (2 * r)) volume ∧
          (∫ x in Metric.ball x₀ (2 * r),
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
              (η x) ^ (2 * k)) ≤ C := by
  have hf : ∀ k : Fin 2, IsRegularGrowthComponent (f k) ((0 : Fin 2 → ℝ) k) ((0 : Fin 2 → ℝ) k)
      (![q₁, q₂] k) (![q₁, q₂] k) := fun k ↦ by
    fin_cases k
    · simpa using hf0
    · simpa using hf1
  obtain ⟨R, h2rR, hDΩ⟩ := exists_enlarged_ball_subset_open (by linarith : 0 < 2 * r) hBΩ
  let D : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball x₀ (2 * r), Metric.isOpen_ball⟩
  have hVcpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isCompact_closedBall x₀ (2 * r)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hVD : closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (D : Set (EuclideanSpace ℝ (Fin 2))) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball h2rR)
  obtain ⟨γ, hγ, k, hk, C, hC, hapriori⟩ :=
    higher_integrability_two_component_apriori hq₂ hq_le hf0 hf1 hVcpt hVD η hη0 hη1 hcη hr
      hgradη hM0 (by linarith : 0 ≤ E0 + 1)
  exact ⟨γ, hγ, k, hk, C, hC, fun hu_linf hmin hE i ↦
    higher_integrability_limit_passage (by decide : 0 < 2) hf hr h2rR hDΩ η hη0 hη1 hM0 hC.le
      hapriori hu_linf hmin hE i⟩

/-- **Remarks 1.1, 5.1, and 5.2: Two-component no-gap higher integrability on the inner ball
$B_r(x_0)$.** -/
theorem higher_integrability_two_component_no_gap_ball
    {f : Fin 2 → ℝ → ℝ} {q₁ q₂ : ℝ} (hq₂ : 1 < q₂) (hq_le : q₂ ≤ q₁)
    (hf0 : IsRegularGrowthComponent (f 0) 0 0 q₁ q₁)
    (hf1 : IsRegularGrowthComponent (f 1) 0 0 q₂ q₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hBΩ : closure (Metric.ball x₀ (2 * r)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {M0 E0 : ℝ} (hM0 : 0 ≤ M0) (hE0 : 0 ≤ E0) :
    ∃ γ : ℝ, -(1 / 2 : ℝ) < γ ∧ ∃ C > (0 : ℝ),
      ∀ {u : W1p volume Ω 1},
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |W1p.value u x| ≤ M0) →
        IsLocalMinimizer f Ω u →
        splittingEnergy f Ω u ≤ E0 →
        ∀ i : Fin 2,
          IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ))
            (Metric.ball x₀ r) volume ∧
          (∫ x in Metric.ball x₀ r,
            f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ)) ≤ C := by
  have hfn : ∀ i : Fin 2, ∀ t : ℝ, 0 ≤ f i t := fun i t ↦ by
    fin_cases i
    · exact hf0.nonneg t
    · exact hf1.nonneg t
  obtain ⟨η, cη, hcη, hη0, hη1, hη_one, hgradη⟩ := exists_ball_cutoff (x₀ := x₀) hr
  obtain ⟨γ, hγ, k, _, C, hC, hbound⟩ :=
    higher_integrability_two_component_no_gap hq₂ hq_le hf0 hf1 hr hcη hBΩ η hη0 hη1 hgradη
      hM0 hE0
  exact ⟨γ, hγ, C, hC, fun hu_linf hmin hE i ↦
    integrableOn_and_integral_le_ball_of_cutoff hfn hr η hη0 hη_one i
      (hbound hu_linf hmin hE i)⟩

/-- **Unconditional joint-hypothesis non-vacuity witness for Theorem 1.1 and Theorem 2.1.**
Instantiates `higher_integrability_model_ball` on the concrete asymmetrical non-constant minimizer
$u(x) = x_0 + 2 x_1$ on $\Omega = B_1(0) \subset \mathbb{R}^2$ with exponents
$q^+ = (4, 3)$ and $q^- = (3/2, 2)$ from `ModelBounds.exists_nontrivial_model_and_minimizer`,
establishing higher integrability on $B_{1/4}(0)$ with zero extra assumptions. -/
theorem exists_nontrivial_higher_integrability_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let qPos : Fin 2 → ℝ := ![4, 3]
    let qNeg : Fin 2 → ℝ := ![3 / 2, 2]
    let f : Fin 2 → ℝ → ℝ := fun i ↦ asymmetricSmoothIntegrand (qPos i) (qNeg i)
    ∃ (u : W1p volume Ω 1) (γ C : ℝ),
      W1p.value u ≠ 0 ∧
      IsLocalMinimizer f Ω u ∧
      -(1 / 2 : ℝ) < γ ∧ 0 < C ∧
      ∀ i : Fin 2,
        IntegrableOn (fun x ↦ f i (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ (1 + γ))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) volume ∧
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
          f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ)) ≤ C := by
  intro Ω qPos qNeg f
  have hw := exists_nontrivial_model_and_minimizer
  rcases hw.2.2.2.2.2.2 with ⟨u, hu_mem, hu_min, hu_ne⟩
  have hm := hw.2.2.1
  have hgap := hw.2.2.2.2.1
  obtain ⟨M0, hM0, hu_linf⟩ := exists_linf_bound_of_memLp_top hu_mem
  have hBΩ : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * (1 / 4))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨γ, hγ, C, hC, hbound⟩ :=
    higher_integrability_model_ball hm hgap (by norm_num : (0 : ℝ) < 1 / 4) hBΩ hM0
      (le_max_right (splittingEnergy f Ω u) 0)
  exact ⟨u, γ, C, hu_ne, hu_min, hγ, hC, hbound hu_linf hu_min (le_max_left _ _)⟩

end MainTheorems

end Papers.arxiv_2301_01072
