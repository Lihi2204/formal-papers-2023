module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.ExplicitPosterior
public import Papers.arxiv_2307_07466.FunctionSpaces

/-!
# Quadratic Variation Limits of Scale Estimators on Uniform Grids

This module formalizes the finite quadratic variation convergence results in Section 4.1,
Section 7.2.5 (`main.tex:1253-1301`), and
Appendix B (`\label{sec:discussion-thm-fqv-estimator}`, `main.tex:1615-1630`) of
`arXiv:2307.07466v3`:

1. **Maximum likelihood limit (`tendsto_sigmaSqML_equispaced_of_quadVar`)**: if $f(0) = 0$ and $f$
   has quadratic variation $v$ along the uniform grid sequence `equispacedPts T`, then
   $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{ML}}^2 = v / T$.
2. **Even/odd sub-partition LOO-CV limit (`tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar`)**:
   if $f(0) = 0$, $f$ is continuous at $0^+$ and $T^-$,
   `HasQuadraticVariation (equispacedPts T) f v`, and the even and odd interior two-step sums
   converge to $v_0$ and $v_1$, then
   $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = (2 v - (v_0 + v_1) / 2) / T$.
3. **Uniform-grid LOO-CV quadratic variation limit (`tendsto_sigmaSqCV_equispaced_of_quadVar`)**:
   if $f(0) = 0$, $f$ is continuous at $0^+$ and $T^-$, and $f$ has quadratic variation $v$ along
   every partition sequence of `[0, T]` with quasi-uniformity bound $C_{\mathrm{qu}} = 2$, then
   $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = v / T$.

## Main declarations

* `Papers.arxiv_2307_07466.tendsto_sigmaSqML_equispaced_of_quadVar`:
  `\label{eq:ml-quad-var}` (`main.tex:675`).
* `Papers.arxiv_2307_07466.evenSubQuadVarSum`, `Papers.arxiv_2307_07466.oddSubQuadVarSum`:
  even- and odd-node interior two-step quadratic variation sums (`main.tex:1627-1628`).
* `Papers.arxiv_2307_07466.tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar`:
  general even/odd sub-partition limit (`main.tex:1295-1301, 1615-1630`).
* `Papers.arxiv_2307_07466.tendsto_sigmaSqCV_equispaced_of_quadVar`:
  `\label{res:fqv-estimator}` (`main.tex:657-666`).

## Source correspondence

* `main.tex` (`arXiv:2307.07466v3`):
  * `\label{res:fqv-estimator}` (`main.tex:657-666`), `\label{eq:ml-quad-var}` (`main.tex:675`),
    Section 7.2.5 (`main.tex:1253-1301`), and Appendix B (`main.tex:1615-1630`).

## Formalization Notes

In the unnumbered Appendix B display (`main.tex:1620`), the prose writes
$(2 V^2(f) + (V_0^2(f) + V_1^2(f)) / 2) / T$ whereas the derivation in Section 7.2.5
(`main.tex:1272-1301`) subtracts the two-step sum, giving
$(2 V^2(f) - (V_0^2(f) + V_1^2(f)) / 2) / T$ (which equals $V^2(f) / T$ when
$V_0^2(f) = V_1^2(f) = V^2(f)$, leaving `\label{res:fqv-estimator}` unaffected). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology

namespace Papers.arxiv_2307_07466

section QuadraticVariationLimits

/-- If $f(0) = 0$ and $f$ has quadratic variation $v$ along the uniform grid sequence
`equispacedPts T` ($T > 0$), then $\hat{\sigma}_{\mathrm{ML}}^2 \to v / T$ as $N \to \infty$. -/
theorem tendsto_sigmaSqML_equispaced_of_quadVar {T v : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hqv : HasQuadraticVariation (equispacedPts T) f v) :
    Tendsto (fun N : ℕ ↦ sigmaSqML (obsPts (equispacedPts T N)) f) atTop (𝓝 (v / T)) := by
  refine (hqv.2.div_const T).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hPN := isIntervalPartition_equispacedPts hT hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [sigmaSqML_eq_explicit (obsPts_pos hPN) (strictMono_obsPts hPN) hf0]
  simp only [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1, stepSize_equispacedPts T hN,
    quadVarSum_def]
  rw [← Finset.sum_div]
  field_simp [hNR_pos.ne', hT.ne']

/-- Interior two-step even-node sum $\sum_{k=1}^{\lfloor (N - 2) / 2 \rfloor}
(f(x_{N, 2k + 2}) - f(x_{N, 2k}))^2$ along the uniform grid on `[0, T]`. -/
noncomputable def evenSubQuadVarSum (T : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ((N - 2) / 2),
    (f ((2 * k + 2 : ℝ) * T / (N : ℝ)) - f ((2 * k : ℝ) * T / (N : ℝ))) ^ 2

/-- Interior two-step odd-node sum $\sum_{k=1}^{\lfloor (N - 1) / 2 \rfloor}
(f(x_{N, 2k + 1}) - f(x_{N, 2k - 1}))^2$ along the uniform grid on `[0, T]`. -/
noncomputable def oddSubQuadVarSum (T : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ((N - 1) / 2),
    (f ((2 * k + 1 : ℝ) * T / (N : ℝ)) - f (((2 * k - 1 : ℕ) : ℝ) * T / (N : ℝ))) ^ 2

private lemma two_step_sum_eq_even_add_odd (T : ℝ) {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ) :
    (∑ m ∈ Finset.Ico 2 N,
      (f (((m + 1 : ℕ) : ℝ) * T / (N : ℝ)) - f (((m - 1 : ℕ) : ℝ) * T / (N : ℝ))) ^ 2) =
      evenSubQuadVarSum T N f + oddSubQuadVarSum T N f := by
  let term (m : ℕ) : ℝ :=
    (f (((m + 1 : ℕ) : ℝ) * T / (N : ℝ)) - f (((m - 1 : ℕ) : ℝ) * T / (N : ℝ))) ^ 2
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 N)
    (fun m : ℕ ↦ m % 2 = 1) term).symm
  change ∑ m ∈ Finset.Ico 2 N, term m = evenSubQuadVarSum T N f + oddSubQuadVarSum T N f
  rw [hpart]
  congr 1
  · rw [evenSubQuadVarSum]
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ 2 * k + 1) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro k₁ _ k₂ _ heq; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨(m - 1) / 2, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intro k _
      dsimp [term]
      have h1 : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [h1]; push_cast; rfl
  · rw [oddSubQuadVarSum]
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ 2 * k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro k₁ _ k₂ _ heq; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨m / 2, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intro k _
      dsimp [term]
      have h1 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [h1]

private lemma tendsto_f_mul_div_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont0 : ContinuousWithinAt f (Ici 0) 0) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ f (c * T / (N : ℝ))) atTop (𝓝 0) := by
  have ht0 : Tendsto (fun N : ℕ ↦ c * T / (N : ℝ)) atTop (𝓝[Ici 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ div_nonneg (mul_nonneg hc hT.le) (Nat.cast_nonneg N)⟩
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c * T)
  simpa [Function.comp_def, hf0] using hcont0.tendsto.comp ht0

private lemma tendsto_f_T_sub_mul_div {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hcontT : ContinuousWithinAt f (Iic T) T) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ ↦ f (T - c * T / (N : ℝ))) atTop (𝓝 (f T)) := by
  have htT : Tendsto (fun N : ℕ ↦ T - c * T / (N : ℝ)) atTop (𝓝[Iic T] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ ?_⟩
    · have h0 : Tendsto (fun N : ℕ ↦ c * T / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c * T)
      simpa using (tendsto_const_nhds (x := T)).sub h0
    · rw [Set.mem_Iic]
      have hnn : 0 ≤ c * T / (N : ℝ) := div_nonneg (mul_nonneg hc hT.le) (Nat.cast_nonneg N)
      linarith
  exact hcontT.tendsto.comp htT

/-- If $f(0) = 0$, $f$ is continuous at $0^+$ and $T^-$,
`HasQuadraticVariation (equispacedPts T) f v`, `evenSubQuadVarSum T N f → v₀`, and
`oddSubQuadVarSum T N f → v₁`, then
$\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = (2 v - (v_0 + v_1) / 2) / T$. -/
theorem tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar {T v v₀ v₁ : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont0 : ContinuousWithinAt f (Ici 0) 0)
    (hcontT : ContinuousWithinAt f (Iic T) T)
    (hqv : HasQuadraticVariation (equispacedPts T) f v)
    (heven : Tendsto (fun N ↦ evenSubQuadVarSum T N f) atTop (𝓝 v₀))
    (hodd : Tendsto (fun N ↦ oddSubQuadVarSum T N f) atTop (𝓝 v₁)) :
    Tendsto (fun N : ℕ ↦ sigmaSqCV (obsPts (equispacedPts T N)) f) atTop
      (𝓝 ((2 * v - (v₀ + v₁) / 2) / T)) := by
  have hf1_0 : Tendsto (fun N : ℕ ↦ f (1 * T / (N : ℝ))) atTop (𝓝 0) :=
    tendsto_f_mul_div_zero hT hf0 hcont0 1 zero_le_one
  have hf2_0 : Tendsto (fun N : ℕ ↦ f (2 * T / (N : ℝ))) atTop (𝓝 0) :=
    tendsto_f_mul_div_zero hT hf0 hcont0 2 zero_le_two
  have hf_last : Tendsto (fun N : ℕ ↦ f (T - 1 * T / (N : ℝ))) atTop (𝓝 (f T)) :=
    tendsto_f_T_sub_mul_div hT hcontT 1 zero_le_one
  have hbL : Tendsto (fun N : ℕ ↦ cvBoundaryLeft (obsPts (equispacedPts T N)) f) atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun N : ℕ ↦ (2 * f (1 * T / (N : ℝ)) - f (2 * T / (N : ℝ))) ^ 2 / (2 * T))
        atTop (𝓝 0) := by
      simpa using (((hf1_0.const_mul 2).sub hf2_0).pow 2).div_const (2 * T)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [cvBoundaryLeft_of_ge hN]
    simp only [obsPts_apply, equispacedPts_apply, Fin.val_succ, Nat.zero_add, Nat.cast_one]
    have h2cast : (((1 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = 2 * T / (N : ℝ) := by push_cast; ring
    rw [h2cast]
    field_simp [hNR_pos.ne', hT.ne']
    ring
  have hbR : Tendsto (fun N : ℕ ↦ cvBoundaryRight (obsPts (equispacedPts T N)) f) atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun N : ℕ ↦ (f T - f (T - 1 * T / (N : ℝ))) ^ 2 / T) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := f T)).sub hf_last).pow 2).div_const T
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [cvBoundaryRight_of_ge hN]
    simp only [obsPts_apply, equispacedPts_apply, Fin.val_succ]
    have hlast_eq : (((N - 1 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = T := by
      have hs : N - 1 + 1 = N := by omega
      rw [hs]; field_simp [hNR_pos.ne']
    have hprev_eq : (((N - 2 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = T - 1 * T / (N : ℝ) := by
      have hs : ((N - 2 + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have h1 : N - 2 + 1 = N - 1 := by omega
        rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hs]; field_simp [hNR_pos.ne']
    rw [hlast_eq, hprev_eq]
    field_simp [hNR_pos.ne', hT.ne']
    ring
  have hI : Tendsto (fun N : ℕ ↦ cvInteriorSum (obsPts (equispacedPts T N)) f) atTop
      (𝓝 ((2 * v - (v₀ + v₁) / 2) / T)) := by
    let expr (N : ℕ) : ℝ :=
      ((quadVarSum (equispacedPts T N) f - (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f (2 * T / (N : ℝ)) - f (1 * T / (N : ℝ))) ^ 2) +
        (quadVarSum (equispacedPts T N) f - (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f T - f (T - 1 * T / (N : ℝ))) ^ 2) -
        (evenSubQuadVarSum T N f + oddSubQuadVarSum T N f) / 2) / T
    have hexpr : Tendsto expr atTop (𝓝 ((2 * v - (v₀ + v₁) / 2) / T)) := by
      have hs1 : Tendsto (fun N : ℕ ↦ quadVarSum (equispacedPts T N) f -
          (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f (2 * T / (N : ℝ)) - f (1 * T / (N : ℝ))) ^ 2) atTop (𝓝 v) := by
        simpa using (hqv.2.sub ((hf1_0.sub (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)).sub
          ((hf2_0.sub hf1_0).pow 2)
      have hs2 : Tendsto (fun N : ℕ ↦ quadVarSum (equispacedPts T N) f -
          (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f T - f (T - 1 * T / (N : ℝ))) ^ 2) atTop (𝓝 v) := by
        simpa using (hqv.2.sub ((hf1_0.sub (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)).sub
          (((tendsto_const_nhds (x := f T)).sub hf_last).pow 2)
      have hcomb := ((hs1.add hs2).sub ((heven.add hodd).div_const 2)).div_const T
      have hval : (v + v - (v₀ + v₁) / 2) / T = (2 * v - (v₀ + v₁) / 2) / T := by ring
      rwa [hval] at hcomb
    refine hexpr.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [expr]
    rw [← two_step_sum_eq_even_add_odd T hN f, cvInteriorSum_def]
    let pt (k : ℕ) : ℝ := (k : ℝ) * T / (N : ℝ)
    have hsum_ico : (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
        cvInteriorTerm (obsPts (equispacedPts T N)) f n hn.1 hn.2 else 0) / (N : ℝ) =
        (∑ m ∈ Finset.Ico 2 N,
          ((f (pt (m + 1)) - f (pt m)) ^ 2 + (f (pt m) - f (pt (m - 1))) ^ 2 -
            (f (pt (m + 1)) - f (pt (m - 1))) ^ 2 / 2)) / T := by
      have hdite : (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts (equispacedPts T N)) f n hn.1 hn.2 else 0) =
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N),
            (if hn : 0 < n.1 ∧ n.1 + 1 < N then
              cvInteriorTerm (obsPts (equispacedPts T N)) f n hn.1 hn.2 else 0) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnot ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [hnot]).symm
      rw [hdite]
      have hbij : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N),
          (if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts (equispacedPts T N)) f n hn.1 hn.2 else 0) =
          ∑ m ∈ Finset.Ico 2 N,
            ((N : ℝ) / T) *
              ((f (pt (m + 1)) - f (pt m)) ^ 2 + (f (pt m) - f (pt (m - 1))) ^ 2 -
                (f (pt (m + 1)) - f (pt (m - 1))) ^ 2 / 2) := by
        refine Finset.sum_bij (fun (n : Fin N) _ ↦ n.1 + 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          rw [Finset.mem_Ico]; omega
        · intro n₁ _ n₂ _ heq; exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_Ico] at hm
          refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          simp only [hn.1, hn.2, and_self, ↓reduceDIte, cvInteriorTerm_def, obsPts_apply,
            equispacedPts_apply, Fin.val_succ]
          have hp_prev : (((n.1 - 1 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = pt (n.1 + 1 - 1) := by
            have hs : n.1 - 1 + 1 = n.1 + 1 - 1 := by omega
            rw [hs]
          have hp_cur : (((n.1 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = pt (n.1 + 1) := rfl
          have hp_next : (((n.1 + 1 + 1 : ℕ) : ℝ) * T / (N : ℝ)) = pt (n.1 + 1 + 1) := rfl
          rw [hp_prev, hp_cur, hp_next]
          have hd1 : pt (n.1 + 1) - pt (n.1 + 1 - 1) = T / (N : ℝ) := by
            dsimp [pt]; push_cast; field_simp [hNR_pos.ne']; ring
          have hd2 : pt (n.1 + 1 + 1) - pt (n.1 + 1) = T / (N : ℝ) := by
            dsimp [pt]; push_cast; field_simp [hNR_pos.ne']; ring
          rw [hd1, hd2]
          field_simp [hNR_pos.ne', hT.ne']
          ring
      rw [hbij, ← Finset.mul_sum]
      field_simp [hNR_pos.ne', hT.ne']
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_ico]
    congr 1
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    have hqv_range : quadVarSum (equispacedPts T N) f =
        ∑ k ∈ Finset.range N, (f (pt (k + 1)) - f (pt k)) ^ 2 := by
      rw [quadVarSum_def]
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
        (Fin.sum_univ_eq_sum_range (fun k ↦ (f (pt (k + 1)) - f (pt k)) ^ 2) N)
      simp [equispacedPts_apply, Fin.val_succ, Fin.val_castSucc, pt]
    have hpt0 : f (pt 0) = 0 := by simpa [pt] using hf0
    have hpt1 : pt 1 = 1 * T / (N : ℝ) := by simp [pt]
    have hpt2 : pt 2 = 2 * T / (N : ℝ) := by norm_num [pt]
    have hptN : pt N = T := by dsimp [pt]; field_simp [hNR_pos.ne']
    have hptN1 : pt (N - 1) = T - 1 * T / (N : ℝ) := by
      dsimp [pt]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hNR_pos.ne']
    have hs_first : ∑ m ∈ Finset.Ico 2 N, (f (pt (m + 1)) - f (pt m)) ^ 2 =
        quadVarSum (equispacedPts T N) f - (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f (2 * T / (N : ℝ)) - f (1 * T / (N : ℝ))) ^ 2 := by
      have hsplit : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hqv_range, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        hpt0, hpt1, hpt2]
      ring
    have hs_second : ∑ m ∈ Finset.Ico 2 N, (f (pt m) - f (pt (m - 1))) ^ 2 =
        quadVarSum (equispacedPts T N) f - (f (1 * T / (N : ℝ)) - 0) ^ 2 -
          (f T - f (T - 1 * T / (N : ℝ))) ^ 2 := by
      have hshift : ∑ m ∈ Finset.Ico 2 N, (f (pt m) - f (pt (m - 1))) ^ 2 =
          ∑ k ∈ Finset.Ico 1 (N - 1), (f (pt (k + 1)) - f (pt k)) ^ 2 := by
        refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; rw [Finset.mem_Ico] at hm
          have hs : m - 1 + 1 = m := by omega
          rw [hs]
      have hsplit : Finset.range N = insert 0 (insert (N - 1) (Finset.Ico 1 (N - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ insert (N - 1) (Finset.Ico 1 (N - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hN1_not : N - 1 ∉ Finset.Ico 1 (N - 1) := by simp
      have hN_succ : N - 1 + 1 = N := by omega
      rw [hshift, hqv_range, hsplit, Finset.sum_insert h0_not, Finset.sum_insert hN1_not,
        hN_succ, hpt0, hpt1, hptN, hptN1]
      ring
    rw [hs_first, hs_second]
  have hsum3 := (hbL.add hI).add hbR
  rw [zero_add, add_zero] at hsum3
  refine hsum3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hPN := isIntervalPartition_equispacedPts hT (by omega : 1 ≤ N)
  exact (sigmaSqCV_eq_explicit hN (obsPts_pos hPN) (strictMono_obsPts hPN) f).symm

private lemma tendsto_atTop_of_even_odd {a : ℕ → ℝ} {L : ℝ}
    (he : Tendsto (fun K : ℕ ↦ a (2 * K)) atTop (𝓝 L))
    (ho : Tendsto (fun K : ℕ ↦ a (2 * K + 1)) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := he ε hε
  obtain ⟨K₁, hK₁⟩ := ho ε hε
  refine ⟨max (2 * K₀) (2 * K₁ + 1), fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
  · exact hK₀ K (by have := (le_max_left (2 * K₀) (2 * K₁ + 1)).trans hN; omega)
  · exact hK₁ K (by have := (le_max_right (2 * K₀) (2 * K₁ + 1)).trans hN; omega)

private lemma quadVarSum_eq_sum_range {M : ℕ} (Q : Fin (M + 1) → ℝ) (f : ℝ → ℝ)
    (g : ℕ → ℝ) (hg : ∀ n : Fin M, (f (Q n.succ) - f (Q n.castSucc)) ^ 2 = g n.1) :
    quadVarSum Q f = ∑ k ∈ Finset.range M, g k := by
  rw [quadVarSum_def]
  exact (Finset.sum_congr rfl fun n _ ↦ hg n).trans (Fin.sum_univ_eq_sum_range g M)

private noncomputable def evenPtsOddGrid (T : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  if 2 ≤ M then
    fun j ↦ if j.1 < M then (2 * (j.1 : ℝ)) * T / ((2 * M - 1 : ℕ) : ℝ) else T
  else equispacedPts T M

private noncomputable def oddPtsOddGrid (T : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  if 2 ≤ M then
    fun j ↦ if j.1 = 0 then 0 else (((2 * j.1 - 1 : ℕ) : ℝ)) * T / ((2 * M - 1 : ℕ) : ℝ)
  else equispacedPts T M

private noncomputable def oddPtsEvenGrid (T : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  if 3 ≤ M then
    fun j ↦
      if j.1 = 0 then 0
      else if j.1 < M then (((2 * j.1 - 1 : ℕ) : ℝ)) * T / ((2 * M - 2 : ℕ) : ℝ)
      else T
  else equispacedPts T M

private lemma strictMono_of_stepSize_pos {M : ℕ} {P : Fin (M + 1) → ℝ}
    (h : ∀ n : Fin M, 0 < stepSize P n) : StrictMono P := by
  have hlt : ∀ d a, (ha : a + d + 1 ≤ M) →
      P ⟨a, by omega⟩ < P ⟨a + d + 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact sub_pos.mp (h ⟨a, ha⟩)
    | succ d ih =>
      intro a ha
      exact (ih a (by omega)).trans (sub_pos.mp (h ⟨a + d + 1, ha⟩))
  intro i j hij
  have hj : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
  have h1 := hlt (j.1 - i.1 - 1) i.1 (by omega)
  convert h1 using 2; exact Fin.ext hj.symm

private lemma stepRatio_le_two_of_two_steps {M : ℕ} (hM : 1 ≤ M) {P : Fin (M + 1) → ℝ}
    {d : ℝ} (hd : 0 < d)
    (hsteps : ∀ n : Fin M, stepSize P n = d ∨ stepSize P n = 2 * d) :
    stepRatio P ≤ 2 := by
  have hmin : d ≤ minStep P := (le_minStep_iff hM).mpr fun n ↦ by
    rcases hsteps n with h | h <;> linarith
  have hmax : meshSize P ≤ 2 * d := (meshSize_le_iff hM).mpr fun n ↦ by
    rcases hsteps n with h | h <;> linarith
  have hmin_pos : 0 < minStep P := hd.trans_le hmin
  rw [stepRatio_def, div_le_iff₀ hmin_pos]
  linarith

private lemma isQuasiUniformWith_two_evenPtsOddGrid {T : ℝ} (hT : 0 < T) :
    (∀ M ≥ 1, IsIntervalPartition T M (evenPtsOddGrid T M)) ∧
      IsQuasiUniformWith 2 (evenPtsOddGrid T) := by
  have hstep_ge2 {M : ℕ} (hM : 2 ≤ M) (n : Fin M) :
      let d : ℝ := T / ((2 * M - 1 : ℕ) : ℝ)
      stepSize (evenPtsOddGrid T M) n = if n.1 + 1 < M then 2 * d else d := by
    intro d
    have hden_pos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [stepSize_apply]
    dsimp [evenPtsOddGrid]
    simp only [hM, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, n.2]
    split_ifs with hn1
    · push_cast; dsimp [d]; field_simp [hden_pos.ne']; ring
    · have hn_eq : n.1 = M - 1 := by omega
      have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (n.1 : ℝ) + 1 := by
        have hs : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
        rw [hs, ← hn_eq]; push_cast; ring
      dsimp [d]; rw [hcast]; field_simp [hden_pos.ne']; ring
  have hpart (M : ℕ) (hM1 : 1 ≤ M) : IsIntervalPartition T M (evenPtsOddGrid T M) := by
    by_cases hM2 : 2 ≤ M
    · have hd : 0 < T / ((2 * M - 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
      have hpos (n : Fin M) : 0 < stepSize (evenPtsOddGrid T M) n := by
        rw [hstep_ge2 hM2 n]; split_ifs <;> linarith
      refine ⟨strictMono_of_stepSize_pos hpos, ?_, ?_⟩
      · simp [evenPtsOddGrid, hM2, show (0 : ℕ) < M by omega]
      · simp [evenPtsOddGrid, hM2, Fin.last]
    · dsimp [evenPtsOddGrid]; simp only [hM2, ↓reduceIte]
      exact isIntervalPartition_equispacedPts hT hM1
  refine ⟨hpart, one_le_two, fun M hM1 ↦ ?_⟩
  by_cases hM2 : 2 ≤ M
  · have hd : 0 < T / ((2 * M - 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
    refine stepRatio_le_two_of_two_steps hM1 hd fun n ↦ ?_
    rw [hstep_ge2 hM2 n]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · dsimp [evenPtsOddGrid]; simp only [hM2, ↓reduceIte, stepRatio_def,
      meshSize_equispacedPts hM1, minStep_equispacedPts hM1]
    have hpos : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM1)
    rw [div_self hpos.ne']; norm_num

private lemma isQuasiUniformWith_two_oddPtsOddGrid {T : ℝ} (hT : 0 < T) :
    (∀ M ≥ 1, IsIntervalPartition T M (oddPtsOddGrid T M)) ∧
      IsQuasiUniformWith 2 (oddPtsOddGrid T) := by
  have hstep_ge2 {M : ℕ} (hM : 2 ≤ M) (n : Fin M) :
      let d : ℝ := T / ((2 * M - 1 : ℕ) : ℝ)
      stepSize (oddPtsOddGrid T M) n = if n.1 = 0 then d else 2 * d := by
    intro d
    have hden_pos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [stepSize_apply]
    dsimp [oddPtsOddGrid]
    simp only [hM, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero]
    by_cases hn0 : n.1 = 0
    · simp [hn0, d]
    · simp only [hn0, ↓reduceIte]
      have hs1 : ((2 * (n.1 + 1) - 1 : ℕ) : ℝ) = ((2 * n.1 - 1 : ℕ) : ℝ) + 2 := by
        have h : 2 * (n.1 + 1) - 1 = (2 * n.1 - 1) + 2 := by omega
        rw [h]; push_cast; ring
      rw [hs1]; dsimp [d]; field_simp [hden_pos.ne']; ring
  have hpart (M : ℕ) (hM1 : 1 ≤ M) : IsIntervalPartition T M (oddPtsOddGrid T M) := by
    by_cases hM2 : 2 ≤ M
    · have hd : 0 < T / ((2 * M - 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
      have hpos (n : Fin M) : 0 < stepSize (oddPtsOddGrid T M) n := by
        rw [hstep_ge2 hM2 n]; split_ifs <;> linarith
      refine ⟨strictMono_of_stepSize_pos hpos, ?_, ?_⟩
      · simp [oddPtsOddGrid, hM2]
      · have hden_pos : (0 : ℝ) < ((2 * M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp [oddPtsOddGrid, Fin.last]
        have hne0 : M ≠ 0 := by omega
        simp only [hM2, hne0, ↓reduceIte]
        field_simp [hden_pos.ne']
    · dsimp [oddPtsOddGrid]; simp only [hM2, ↓reduceIte]
      exact isIntervalPartition_equispacedPts hT hM1
  refine ⟨hpart, one_le_two, fun M hM1 ↦ ?_⟩
  by_cases hM2 : 2 ≤ M
  · have hd : 0 < T / ((2 * M - 1 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
    refine stepRatio_le_two_of_two_steps hM1 hd fun n ↦ ?_
    rw [hstep_ge2 hM2 n]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · dsimp [oddPtsOddGrid]; simp only [hM2, ↓reduceIte, stepRatio_def,
      meshSize_equispacedPts hM1, minStep_equispacedPts hM1]
    have hpos : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM1)
    rw [div_self hpos.ne']; norm_num

private lemma isQuasiUniformWith_two_oddPtsEvenGrid {T : ℝ} (hT : 0 < T) :
    (∀ M ≥ 1, IsIntervalPartition T M (oddPtsEvenGrid T M)) ∧
      IsQuasiUniformWith 2 (oddPtsEvenGrid T) := by
  have hstep_ge3 {M : ℕ} (hM : 3 ≤ M) (n : Fin M) :
      let d : ℝ := T / ((2 * M - 2 : ℕ) : ℝ)
      stepSize (oddPtsEvenGrid T M) n =
        if n.1 = 0 then d else if n.1 + 1 < M then 2 * d else d := by
    intro d
    have hden_pos : (0 : ℝ) < ((2 * M - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [stepSize_apply]
    dsimp [oddPtsEvenGrid]
    simp only [hM, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, n.2]
    by_cases hn0 : n.1 = 0
    · have h1lt : n.1 + 1 < M := by omega
      simp [hn0, d, show 1 < M by omega]
    · simp only [hn0, ↓reduceIte]
      by_cases hn1 : n.1 + 1 < M
      · simp only [hn1, ↓reduceIte]
        have hs1 : ((2 * (n.1 + 1) - 1 : ℕ) : ℝ) = ((2 * n.1 - 1 : ℕ) : ℝ) + 2 := by
          have h : 2 * (n.1 + 1) - 1 = (2 * n.1 - 1) + 2 := by omega
          rw [h]; push_cast; ring
        rw [hs1]; dsimp [d]; field_simp [hden_pos.ne']; ring
      · simp only [hn1, ↓reduceIte]
        have hn_eq : n.1 = M - 1 := by omega
        have hcast : ((2 * M - 2 : ℕ) : ℝ) = ((2 * n.1 - 1 : ℕ) : ℝ) + 1 := by
          have hs : 2 * M - 2 = (2 * (M - 1) - 1) + 1 := by omega
          rw [hs, ← hn_eq]; push_cast; ring
        dsimp [d]; rw [hcast]; field_simp [hden_pos.ne']; ring
  have hpart (M : ℕ) (hM1 : 1 ≤ M) : IsIntervalPartition T M (oddPtsEvenGrid T M) := by
    by_cases hM3 : 3 ≤ M
    · have hd : 0 < T / ((2 * M - 2 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
      have hpos (n : Fin M) : 0 < stepSize (oddPtsEvenGrid T M) n := by
        rw [hstep_ge3 hM3 n]; split_ifs <;> linarith
      refine ⟨strictMono_of_stepSize_pos hpos, ?_, ?_⟩
      · simp [oddPtsEvenGrid, hM3]
      · have hne0 : M ≠ 0 := by omega
        simp [oddPtsEvenGrid, hM3, Fin.last, hne0]
    · dsimp [oddPtsEvenGrid]; simp only [hM3, ↓reduceIte]
      exact isIntervalPartition_equispacedPts hT hM1
  refine ⟨hpart, one_le_two, fun M hM1 ↦ ?_⟩
  by_cases hM3 : 3 ≤ M
  · have hd : 0 < T / ((2 * M - 2 : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (by omega))
    refine stepRatio_le_two_of_two_steps hM1 hd fun n ↦ ?_
    rw [hstep_ge3 hM3 n]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
  · dsimp [oddPtsEvenGrid]; simp only [hM3, ↓reduceIte, stepRatio_def,
      meshSize_equispacedPts hM1, minStep_equispacedPts hM1]
    have hpos : 0 < T / (M : ℝ) := div_pos hT (Nat.cast_pos.mpr hM1)
    rw [div_self hpos.ne']; norm_num

private lemma tendsto_evenSubQuadVarSum {T v : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont0 : ContinuousWithinAt f (Ici 0) 0) (hcontT : ContinuousWithinAt f (Iic T) T)
    (hqv_eq : HasQuadraticVariation (equispacedPts T) f v)
    (hqv1 : Tendsto (fun M ↦ quadVarSum (evenPtsOddGrid T M) f) atTop (𝓝 v)) :
    Tendsto (fun N ↦ evenSubQuadVarSum T N f) atTop (𝓝 v) := by
  have h2K_atTop : Tendsto (fun K : ℕ ↦ 2 * K + 1) atTop atTop :=
    tendsto_atTop_mono (fun K : ℕ ↦ by dsimp; omega) tendsto_id
  apply tendsto_atTop_of_even_odd
  · -- Subcase `N = 2 * K`:
    have hb0 : Tendsto (fun K : ℕ ↦ (f (1 * T / (K : ℝ)) - 0) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_f_mul_div_zero hT hf0 hcont0 1 zero_le_one).pow 2
    have hlim : Tendsto (fun K : ℕ ↦ quadVarSum (equispacedPts T K) f -
        (f (1 * T / (K : ℝ)) - 0) ^ 2) atTop (𝓝 v) := by
      simpa using hqv_eq.2.sub hb0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hKR_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g (k : ℕ) : ℝ := (f (((k + 1 : ℕ) : ℝ) * T / (K : ℝ)) - f ((k : ℝ) * T / (K : ℝ))) ^ 2
    rw [quadVarSum_eq_sum_range (equispacedPts T K) f g (fun n ↦ by
      simp [g, equispacedPts_apply, Fin.val_succ, Fin.val_castSucc])]
    have hsplit : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hg0 : g 0 = (f (1 * T / (K : ℝ)) - 0) ^ 2 := by simp [g, hf0]
    rw [hsplit, Finset.sum_insert (by simp), hg0, evenSubQuadVarSum]
    have hdiv_eq : (2 * K - 2) / 2 = K - 1 := by omega
    rw [hdiv_eq]
    have hrest : ∑ k ∈ Finset.Icc 1 (K - 1), g k =
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (f ((2 * (k : ℝ) + 2) * T / ((2 * K : ℕ) : ℝ)) -
            f ((2 * (k : ℝ)) * T / ((2 * K : ℕ) : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [g]
      have he1 : ((k + 1 : ℕ) : ℝ) * T / (K : ℝ) =
          (2 * (k : ℝ) + 2) * T / ((2 * K : ℕ) : ℝ) := by
        push_cast; field_simp [hKR_ne]
      have he2 : (k : ℝ) * T / (K : ℝ) =
          (2 * (k : ℝ)) * T / ((2 * K : ℕ) : ℝ) := by
        push_cast; field_simp [hKR_ne]
      rw [he1, he2]
    rw [hrest]; ring
  · -- Subcase `N = 2 * K + 1`:
    have hq_shift : Tendsto (fun K : ℕ ↦ quadVarSum (evenPtsOddGrid T (K + 1)) f)
        atTop (𝓝 v) := hqv1.comp (tendsto_add_atTop_nat 1)
    have hb0 : Tendsto (fun K : ℕ ↦ (f (2 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2)
        atTop (𝓝 0) := by
      simpa using ((tendsto_f_mul_div_zero hT hf0 hcont0 2 zero_le_two).comp h2K_atTop).pow 2
    have hbT : Tendsto (fun K : ℕ ↦ (f T - f (T - 1 * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2)
        atTop (𝓝 0) := by
      have hfT := (tendsto_f_T_sub_mul_div hT hcontT 1 zero_le_one).comp h2K_atTop
      simpa using ((tendsto_const_nhds (x := f T)).sub hfT).pow 2
    have hlim : Tendsto (fun K : ℕ ↦ quadVarSum (evenPtsOddGrid T (K + 1)) f -
        (f (2 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2 -
        (f T - f (T - 1 * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2) atTop (𝓝 v) := by
      simpa using (hq_shift.sub hb0).sub hbT
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hM2 : 2 ≤ K + 1 := by omega
    have hden_sub : 2 * (K + 1) - 1 = 2 * K + 1 := by omega
    have hden_ne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g (k : ℕ) : ℝ :=
      if k = 0 then (f (2 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2
      else if k < K then
        (f ((2 * (k : ℝ) + 2) * T / ((2 * K + 1 : ℕ) : ℝ)) -
          f ((2 * (k : ℝ)) * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2
      else (f T - f (T - 1 * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2
    rw [quadVarSum_eq_sum_range (evenPtsOddGrid T (K + 1)) f g (fun n ↦ by
      dsimp [evenPtsOddGrid, g]
      simp only [hM2, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, n.2, hden_sub]
      by_cases hn0 : n.1 = 0
      · simp [hn0, show 1 < K + 1 by omega, hf0]
      · simp only [hn0, ↓reduceIte]
        by_cases hnK : n.1 < K
        · have hs1 : n.1 + 1 < K + 1 := by omega
          simp only [hs1, hnK, ↓reduceIte]
          have hs : 2 * (((n.1 + 1 : ℕ) : ℝ)) = 2 * (n.1 : ℝ) + 2 := by push_cast; ring
          rw [hs]
        · have hn_eq : n.1 = K := by omega
          simp only [hn_eq, lt_irrefl, ↓reduceIte]
          have he : (2 * (K : ℝ)) * T / ((2 * K + 1 : ℕ) : ℝ) =
              T - 1 * T / ((2 * K + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hden_ne]; ring
          rw [he])]
    have hsplit : Finset.range (K + 1) = insert 0 (insert K (Finset.Icc 1 (K - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ insert K (Finset.Icc 1 (K - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hK_not : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hK_not]
    have hg0 : g 0 = (f (2 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2 := by simp [g]
    have hgK : g K = (f T - f (T - 1 * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2 := by
      dsimp [g]; simp [show K ≠ 0 by omega]
    have hdiv_eq : (2 * K + 1 - 2) / 2 = K - 1 := by omega
    rw [hg0, hgK, evenSubQuadVarSum, hdiv_eq]
    have hrest : ∑ k ∈ Finset.Icc 1 (K - 1), g k =
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (f ((2 * (k : ℝ) + 2) * T / ((2 * K + 1 : ℕ) : ℝ)) -
            f ((2 * (k : ℝ)) * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      dsimp [g]
      simp [show k ≠ 0 by omega, show k < K by omega]
    rw [hrest]; ring

private lemma tendsto_oddSubQuadVarSum {T v : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont0 : ContinuousWithinAt f (Ici 0) 0) (hcontT : ContinuousWithinAt f (Iic T) T)
    (hqv2' : Tendsto (fun M ↦ quadVarSum (oddPtsOddGrid T M) f) atTop (𝓝 v))
    (hqv3 : Tendsto (fun M ↦ quadVarSum (oddPtsEvenGrid T M) f) atTop (𝓝 v)) :
    Tendsto (fun N ↦ oddSubQuadVarSum T N f) atTop (𝓝 v) := by
  have h2K_even : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K : ℕ ↦ by dsimp; omega) tendsto_id
  have h2K_odd : Tendsto (fun K : ℕ ↦ 2 * K + 1) atTop atTop :=
    tendsto_atTop_mono (fun K : ℕ ↦ by dsimp; omega) tendsto_id
  apply tendsto_atTop_of_even_odd
  · -- Subcase `N = 2 * K` via `oddPtsEvenGrid T (K + 1)`:
    have hq_shift : Tendsto (fun K : ℕ ↦ quadVarSum (oddPtsEvenGrid T (K + 1)) f)
        atTop (𝓝 v) := hqv3.comp (tendsto_add_atTop_nat 1)
    have hb0 : Tendsto (fun K : ℕ ↦ (f (1 * T / ((2 * K : ℕ) : ℝ)) - 0) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_f_mul_div_zero hT hf0 hcont0 1 zero_le_one).comp h2K_even).pow 2
    have hbT : Tendsto (fun K : ℕ ↦ (f T - f (T - 1 * T / ((2 * K : ℕ) : ℝ))) ^ 2)
        atTop (𝓝 0) := by
      have hfT := (tendsto_f_T_sub_mul_div hT hcontT 1 zero_le_one).comp h2K_even
      simpa using ((tendsto_const_nhds (x := f T)).sub hfT).pow 2
    have hlim : Tendsto (fun K : ℕ ↦ quadVarSum (oddPtsEvenGrid T (K + 1)) f -
        (f (1 * T / ((2 * K : ℕ) : ℝ)) - 0) ^ 2 -
        (f T - f (T - 1 * T / ((2 * K : ℕ) : ℝ))) ^ 2) atTop (𝓝 v) := by
      simpa using (hq_shift.sub hb0).sub hbT
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hM3 : 3 ≤ K + 1 := by omega
    have hden_sub : 2 * (K + 1) - 2 = 2 * K := by omega
    have hden_ne : ((2 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let g (k : ℕ) : ℝ :=
      if k = 0 then (f (1 * T / ((2 * K : ℕ) : ℝ)) - 0) ^ 2
      else if k < K then
        (f ((2 * (k : ℝ) + 1) * T / ((2 * K : ℕ) : ℝ)) -
          f (((2 * k - 1 : ℕ) : ℝ) * T / ((2 * K : ℕ) : ℝ))) ^ 2
      else (f T - f (T - 1 * T / ((2 * K : ℕ) : ℝ))) ^ 2
    rw [quadVarSum_eq_sum_range (oddPtsEvenGrid T (K + 1)) f g (fun n ↦ by
      dsimp [oddPtsEvenGrid, g]
      simp only [hM3, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, n.2, hden_sub]
      by_cases hn0 : n.1 = 0
      · simp [hn0, show 1 < K + 1 by omega, hf0]
      · simp only [hn0, ↓reduceIte]
        by_cases hnK : n.1 < K
        · have hs1 : n.1 + 1 < K + 1 := by omega
          simp only [hs1, hnK, ↓reduceIte]
          have hs : ((2 * (n.1 + 1) - 1 : ℕ) : ℝ) = 2 * (n.1 : ℝ) + 1 := by
            have h : 2 * (n.1 + 1) - 1 = 2 * n.1 + 1 := by omega
            rw [h]; push_cast; ring
          rw [hs]
        · have hn_eq : n.1 = K := by omega
          simp only [hn_eq, lt_irrefl, ↓reduceIte]
          have he : (((2 * K - 1 : ℕ) : ℝ)) * T / ((2 * K : ℕ) : ℝ) =
              T - 1 * T / ((2 * K : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hden_ne]
          rw [he])]
    have hsplit : Finset.range (K + 1) = insert 0 (insert K (Finset.Icc 1 (K - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ insert K (Finset.Icc 1 (K - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hK_not : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hK_not]
    have hg0 : g 0 = (f (1 * T / ((2 * K : ℕ) : ℝ)) - 0) ^ 2 := by simp [g]
    have hgK : g K = (f T - f (T - 1 * T / ((2 * K : ℕ) : ℝ))) ^ 2 := by
      dsimp [g]; simp [show K ≠ 0 by omega]
    have hdiv_eq : (2 * K - 1) / 2 = K - 1 := by omega
    rw [hg0, hgK, oddSubQuadVarSum, hdiv_eq]
    have hrest : ∑ k ∈ Finset.Icc 1 (K - 1), g k =
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (f ((2 * (k : ℝ) + 1) * T / ((2 * K : ℕ) : ℝ)) -
            f (((2 * k - 1 : ℕ) : ℝ) * T / ((2 * K : ℕ) : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      dsimp [g]
      simp [show k ≠ 0 by omega, show k < K by omega]
    rw [hrest]; ring
  · -- Subcase `N = 2 * K + 1` via `oddPtsOddGrid T (K + 1)`:
    have hq_shift : Tendsto (fun K : ℕ ↦ quadVarSum (oddPtsOddGrid T (K + 1)) f)
        atTop (𝓝 v) := hqv2'.comp (tendsto_add_atTop_nat 1)
    have hb0 : Tendsto (fun K : ℕ ↦ (f (1 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2)
        atTop (𝓝 0) := by
      simpa using ((tendsto_f_mul_div_zero hT hf0 hcont0 1 zero_le_one).comp h2K_odd).pow 2
    have hlim : Tendsto (fun K : ℕ ↦ quadVarSum (oddPtsOddGrid T (K + 1)) f -
        (f (1 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2) atTop (𝓝 v) := by
      simpa using hq_shift.sub hb0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hM2 : 2 ≤ K + 1 := by omega
    have hden_sub : 2 * (K + 1) - 1 = 2 * K + 1 := by omega
    let g (k : ℕ) : ℝ :=
      if k = 0 then (f (1 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2
      else
        (f ((2 * (k : ℝ) + 1) * T / ((2 * K + 1 : ℕ) : ℝ)) -
          f (((2 * k - 1 : ℕ) : ℝ) * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2
    rw [quadVarSum_eq_sum_range (oddPtsOddGrid T (K + 1)) f g (fun n ↦ by
      dsimp [oddPtsOddGrid, g]
      simp only [hM2, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, hden_sub]
      by_cases hn0 : n.1 = 0
      · simp [hn0, hf0]
      · simp only [hn0, ↓reduceIte]
        have hs : ((2 * (n.1 + 1) - 1 : ℕ) : ℝ) = 2 * (n.1 : ℝ) + 1 := by
          have h : 2 * (n.1 + 1) - 1 = 2 * n.1 + 1 := by omega
          rw [h]; push_cast; ring
        rw [hs])]
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hg0 : g 0 = (f (1 * T / ((2 * K + 1 : ℕ) : ℝ)) - 0) ^ 2 := by simp [g]
    have hdiv_eq : (2 * K + 1 - 1) / 2 = K := by omega
    rw [hg0, oddSubQuadVarSum, hdiv_eq]
    have hrest : ∑ k ∈ Finset.Icc 1 K, g k =
        ∑ k ∈ Finset.Icc 1 K,
          (f ((2 * (k : ℝ) + 1) * T / ((2 * K + 1 : ℕ) : ℝ)) -
            f (((2 * k - 1 : ℕ) : ℝ) * T / ((2 * K + 1 : ℕ) : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      dsimp [g]; simp [show k ≠ 0 by omega]
    rw [hrest]; ring

/-- If $f(0) = 0$, $f$ is continuous at $0^+$ and $T^-$, and $f$ has quadratic variation $v$ along
every partition sequence of `[0, T]` with quasi-uniformity bound $C_{\mathrm{qu}} = 2$, then
$\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = v / T$. -/
theorem tendsto_sigmaSqCV_equispaced_of_quadVar {T v : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont0 : ContinuousWithinAt f (Ici 0) 0)
    (hcontT : ContinuousWithinAt f (Iic T) T)
    (hqv2 : ∀ Q : (M : ℕ) → Fin (M + 1) → ℝ,
      (∀ M ≥ 1, IsIntervalPartition T M (Q M)) → IsQuasiUniformWith 2 Q →
      HasQuadraticVariation Q f v) :
    Tendsto (fun N : ℕ ↦ sigmaSqCV (obsPts (equispacedPts T N)) f) atTop (𝓝 (v / T)) := by
  have heq_qu2 : IsQuasiUniformWith 2 (equispacedPts T) := by
    refine ⟨one_le_two, fun M hM1 ↦ ?_⟩
    rw [stepRatio_def, meshSize_equispacedPts hM1, minStep_equispacedPts hM1,
      div_self (div_pos hT (Nat.cast_pos.mpr hM1)).ne']
    norm_num
  have hqv_eq : HasQuadraticVariation (equispacedPts T) f v :=
    hqv2 (equispacedPts T) (fun M hM1 ↦ isIntervalPartition_equispacedPts hT hM1) heq_qu2
  rcases isQuasiUniformWith_two_evenPtsOddGrid hT with ⟨hp1, hqu1⟩
  rcases isQuasiUniformWith_two_oddPtsOddGrid hT with ⟨hp2, hqu2⟩
  rcases isQuasiUniformWith_two_oddPtsEvenGrid hT with ⟨hp3, hqu3⟩
  have heven := tendsto_evenSubQuadVarSum hT hf0 hcont0 hcontT hqv_eq (hqv2 _ hp1 hqu1).2
  have hodd := tendsto_oddSubQuadVarSum hT hf0 hcont0 hcontT (hqv2 _ hp2 hqu2).2 (hqv2 _ hp3 hqu3).2
  have hcomb := tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar hT hf0 hcont0 hcontT hqv_eq
    heven hodd
  have hval : (2 * v - (v + v) / 2) / T = v / T := by ring
  rwa [hval] at hcomb

end QuadraticVariationLimits

end Papers.arxiv_2307_07466
