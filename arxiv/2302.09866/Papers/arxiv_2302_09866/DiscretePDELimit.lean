module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.DiscreteConvergence
public import Papers.arxiv_2302_09866.LimitPDEExistence

/-!
# Convergence of the Discrete Reaction-Diffusion PDE to the Limiting Schelling PDE

Formalizes Section 7.1 (`\label{sec:conv_discrPDE}`, Lemma 7.2 `\label{Lemma_vtildev}`, and
Theorem 7.1 `\label{thm:discrconv}`) of `arXiv:2302.09866v4`: the continuum-semigroup intermediate
mild profile $\widetilde{v}^N$, uniform convergence $\|\widetilde{v}^N - v^N\|_{[t_1, \tau] \times
\mathbb{T}^d} \to 0$ via the discrete-torus heat-kernel local central limit theorem, subsequential
precompactness and subdifferential mild accumulation as $|V_N| \to \infty$, full-sequence
convergence and `discreteProfileMeasure` test-function convergence under mild-solution uniqueness on
$[0, \tau]$, and the finite-$K$ companion limit when $|V_N| = K$ eventually. All results are proved
under standard Lean axioms.

## Main declarations

- **Intermediate mild profile & Lemma 7.2 (`\label{Lemma_vtildev}`, `\label{eq:dist_b_v}`)**:
  `approxContMildDiscrete`, `approxContMildDiscreteInterp`,
  `tendstoUniformlyOn_approxContMildDiscreteInterp_sub`,
  `tendstoUniformlyOn_approxContMildDiscrete_sub_interp_centered`,
  `tendstoUniformlyOn_approxContMildDiscrete_sub_interp`,
  `tendstoUniformlyOn_approxContMildDiscreteInterp_sub_interp`.
- **Theorem 7.1 (`\label{thm:discrconv}`), finite-$K$ companion & `d = 1` witness**:
  `exists_subseq_tendstoUniformlyOn_schellingCenteredDiscreteSol`,
  `isGlobalSubdiffMildSolution_of_subseq_schellingCenteredDiscreteSol`,
  `isGlobalLimitDensityMildSolution_of_subseq_schellingDiscreteSol`,
  `exists_subseq_isGlobalSubdiffMildSolution_schellingCenteredDiscreteSol`,
  `exists_subseq_isGlobalLimitDensityMildSolution_schellingDiscreteSol`,
  `tendstoUniformlyOn_schellingCenteredDiscreteSol_of_unique`,
  `tendstoUniformlyOn_schellingDiscreteSol_of_unique`,
  `tendstoUniformly_schellingDiscreteSol_of_unique`,
  `tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_unique`,
  `tendstoUniformlyOn_schellingCenteredDiscreteSol_of_card_eq`,
  `tendstoUniformlyOn_schellingDiscreteSol_of_card_eq`,
  `tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_card_eq`,
  `discreteConvergence_witness_dim1`.

## Source correspondence

Corresponds to `schelling_arxiv_jan2024.tex` Section 7.1:
Lemma 7.2 (`\label{Lemma_vtildev}`, `\label{eq:dist_b_v}`) and Theorem 7.1
(`\label{thm:discrconv}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open PaperLib.Probability hiding discreteTorusHeatKernel discreteTorusHeatKernel_zero
  discreteTorusHeatKernel_nonneg discreteTorusHeatKernel_add_right
  sum_discreteTorusHeatKernel_eq_one continuousOn_discreteTorusHeatKernel_Ici
  sum_abs_discreteTorusHeatKernel_sub_step_le
open scoped BigOperators NNReal ENNReal

private lemma tendsto_pnat_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨⟨b + 1, Nat.succ_pos b⟩, fun _ hN ↦ Nat.le_of_succ_le hN⟩

private lemma strictMono_pnat_tendsto_atTop {φ : ℕ → ℕ+} (hφ : StrictMono φ) :
    Tendsto φ atTop atTop := by
  have hge (n : ℕ) : n ≤ (φ n : ℕ) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ (Nat.lt_succ_self k)))
  exact Filter.tendsto_atTop.mpr fun a ↦
    eventually_atTop.mpr ⟨(a : ℕ), fun n hn ↦ show (a : ℕ) ≤ (φ n : ℕ) from hn.trans (hge n)⟩

private lemma eventually_nonempty_of_tendsto_card {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop) :
    ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty :=
  (Filter.tendsto_atTop.mp hK 1).mono fun _ hN ↦
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)

private lemma integrable_of_cont_torus {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_mul_torusFloor {d N : ℕ} [NeZero N]
    {K : UnitAddTorus (Fin d) → ℝ} (hK : Continuous K)
    {w : (Fin d → ZMod N) → ℝ} (hw : ∀ j, |w j| ≤ 1) :
    Integrable (fun y : UnitAddTorus (Fin d) ↦ K y * w (torusFloor N y)) volume :=
  (integrable_of_cont_torus hK).norm.mono'
    ((integrable_of_cont_torus hK).aestronglyMeasurable.mul
      (integrable_torusFloor_comp w).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw _))

private lemma abs_intervalIntegral_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Ioc a b, |f s| ≤ C) : |∫ s in a..b, f s| ≤ (b - a) * C := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (Filter.Eventually.of_forall fun s hs ↦ by rw [Real.norm_eq_abs]; exact hf s hs)
    (intervalIntegrable_const (μ := volume) (c := C))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma abs_intervalIntegral_split {g : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ) (hδt : δ < t)
    (hg : IntervalIntegrable g volume 0 t) :
    |∫ s in (0 : ℝ)..t, g s| ≤
      |∫ s in (0 : ℝ)..(t - δ), g s| + |∫ s in (t - δ)..t, g s| := by
  have ht0 : 0 ≤ t := (hδ.trans hδt).le
  have h1 : IntervalIntegrable g volume 0 (t - δ) := hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le ht0]; exact fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
  have h2 : IntervalIntegrable g volume (t - δ) t := hg.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le ht0]; exact fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; exact abs_add_le _ _

private lemma tendsto_grad_err_zero {d : ℕ} {α β r : ℝ} {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ+ ↦ 2 * (d : ℝ) *
      (discreteGradSup (u₀ N) + 4 * (β + 1) * Real.sqrt r / ((N : ℝ) * Real.sqrt α)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ+ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_pnat_atTop)
  have h2 : Tendsto (fun N : ℕ+ ↦ 4 * (β + 1) * Real.sqrt r / ((N : ℝ) * Real.sqrt α))
      atTop (𝓝 0) :=
    (by simpa using h1.const_mul (4 * (β + 1) * Real.sqrt r / Real.sqrt α) :
      Tendsto (fun N : ℕ+ ↦
        (4 * (β + 1) * Real.sqrt r / Real.sqrt α) * (N : ℝ)⁻¹) atTop (𝓝 0)).congr fun _ ↦ by ring
  simpa using (hu₀_grad.add h2).const_mul (2 * (d : ℝ))

/-! ### 1. Continuum-Kernel Intermediate Profile and Lemma 7.2 (`\label{Lemma_vtildev}`) -/

section ApproxContMildAndLemma72

/-- Intermediate continuum-semigroup mild profile $\widetilde{v}^N(t, x)$ with piecewise-constant
quantized forcing $H^N(s, y) = H(\lfloor N y \rfloor, v^N(s))$. -/
def approxContMildDiscrete {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  torusDuhamel (2 * β + 1) (4 * α) v₀
    (fun s y ↦ schellingCenteredDrift (V N) T (torusFloor N y)
      (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)) t x

/-- Definitional expansion of `approxContMildDiscrete`. -/
theorem approxContMildDiscrete_def {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    approxContMildDiscrete V T α β v₀ u₀ N t x =
      torusDuhamel (2 * β + 1) (4 * α) v₀
        (fun s y ↦ schellingCenteredDrift (V N) T (torusFloor N y)
          (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)) t x := by rfl

@[simp]
theorem approxContMildDiscrete_zero {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (x : UnitAddTorus (Fin d)) :
    approxContMildDiscrete V T α β v₀ u₀ N 0 x = v₀ x := by simp [approxContMildDiscrete_def]

/-- Companion continuum-semigroup mild profile $\widetilde{v}^N_{\mathrm{interp}}(t, x)$ using the
multilinearly interpolated forcing `torusMultilinearInterp (fun j ↦ H(j, v^N(s))) y`. -/
def approxContMildDiscreteInterp {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  torusDuhamel (2 * β + 1) (4 * α) v₀
    (fun s y ↦ torusMultilinearInterp (fun j ↦ schellingCenteredDrift (V N) T j
      (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)) y) t x

/-- Definitional expansion of `approxContMildDiscreteInterp`. -/
theorem approxContMildDiscreteInterp_def {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
    (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    approxContMildDiscreteInterp V T α β v₀ u₀ N t x =
      torusDuhamel (2 * β + 1) (4 * α) v₀
        (fun s y ↦ torusMultilinearInterp (fun j ↦ schellingCenteredDrift (V N) T j
          (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)) y) t x := by rfl

@[simp]
theorem approxContMildDiscreteInterp_zero {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
    (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    (N : ℕ+) (x : UnitAddTorus (Fin d)) :
    approxContMildDiscreteInterp V T α β v₀ u₀ N 0 x = v₀ x := by
  simp [approxContMildDiscreteInterp_def]

private lemma abs_step_forcing_le_one {d N : ℕ} [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Icc 0 1) {s : ℝ} (hs : 0 ≤ s)
    (j : Fin d → ZMod N) :
    |schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ s)| ≤ 1 :=
  abs_schellingCenteredDrift_le_one hV T j
    (schellingCenteredDiscreteSol_mem_Icc hV T hα hβ hu₀ hs j)

/-- Uniform equivalence on `[0, τ] × 𝕋^d` between `approxContMildDiscreteInterp` (with
multilinearly interpolated forcing) and `approxContMildDiscrete` (with piecewise-constant forcing),
proved by shifting hat-basis cells onto the continuum heat kernel without Lipschitz assumptions on
`H`. -/
theorem tendstoUniformlyOn_approxContMildDiscreteInterp_sub {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (v₀ : UnitAddTorus (Fin d) → ℝ)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      approxContMildDiscreteInterp V T α β v₀ u₀ N p.1 p.2 -
        approxContMildDiscrete V T α β v₀ u₀ N p.1 p.2) 0 atTop (Icc 0 τ ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N_V, hN_V⟩ := eventually_atTop.mp hV
  set δ : ℝ := ε / 6; have hδ : 0 < δ := by positivity
  set τ_m : ℝ := max δ τ
  have hK_contOn : ContinuousOn
      (fun q : ℝ × UnitAddTorus (Fin d) ↦ UnitAddTorus.torusHeatKernel d (2 * α * q.1) q.2)
      (Icc δ τ_m ×ˢ univ) :=
    (continuousOn_torusHeatKernel d).comp
      (by fun_prop : ContinuousOn (fun q : ℝ × UnitAddTorus (Fin d) ↦ (2 * α * q.1, q.2))
        (Icc δ τ_m ×ˢ univ))
      fun q hq ↦ ⟨mul_pos (mul_pos two_pos hα) (hδ.trans_le hq.1.1), trivial⟩
  set η : ℝ := ε / (6 * (τ_m + 1)); have hη : 0 < η := by positivity
  obtain ⟨r₀, hr₀, hr₀_spec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hK_contOn) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / r₀)
  refine eventually_atTop.mpr ⟨max N_V ⟨max (N₀ + 1) 2, by omega⟩, ?_⟩
  rintro N hN ⟨t, x⟩ ⟨ht, -⟩; dsimp only at ht ⊢
  have hVN : (V N).Nonempty := hN_V N ((le_max_left _ _).trans hN)
  have hN_right : (max (N₀ + 1) 2 : ℕ) ≤ (N : ℕ) := (le_max_right N_V _).trans hN
  have hN1 : (N : ℕ) ≠ 1 := by have : 2 ≤ (N : ℕ) := (le_max_right (N₀ + 1) 2).trans hN_right; omega
  have hinv_lt : 1 / (N : ℝ) < r₀ := (one_div_lt (Nat.cast_pos.mpr N.pos) hr₀).mpr
    (hN₀.trans_le (by exact_mod_cast Nat.le_of_succ_le ((le_max_left (N₀ + 1) 2).trans hN_right)))
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hε]
  set fI : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ torusMultilinearInterp
    (fun j ↦ schellingCenteredDrift (V N) T j (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)) y
  set fS : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦
    schellingCenteredDrift (V N) T (torusFloor N y)
      (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)
  have hfI_b : ∀ s ∈ Icc 0 t, ∀ y, |fI s y| ≤ 1 := fun s hs y ↦
    abs_torusMultilinearInterp_le (abs_step_forcing_le_one hVN T hα.le hβ (hu₀ N) hs.1) y
  have hfS_b : ∀ s ∈ Icc 0 t, ∀ y, |fS s y| ≤ 1 := fun s hs y ↦
    abs_step_forcing_le_one hVN T hα.le hβ (hu₀ N) hs.1 (torusFloor N y)
  have hII := intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
    (by positivity) ht.1 (measurable_torusMultilinearInterp_schellingCenteredDrift hVN T α β (u₀ N))
    hfI_b x
  have hIS := intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
    (by positivity) ht.1 (measurable_schellingCenteredDrift_torusFloor hVN T α β (u₀ N)) hfS_b x
  rw [approxContMildDiscreteInterp_def, approxContMildDiscrete_def, torusDuhamel_def,
    torusDuhamel_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hII hIS]
  have hpt2 (s : ℝ) (hs : s ∈ Icc 0 t) :
      |torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fI s) x -
        torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x| ≤ 2 := by
    have hexp : Real.exp (-(2 * β + 1) * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    have hb1 := (abs_torusDampedSemigroup_le (lam := 2 * β + 1) (γ := 4 * α) (by positivity)
      (sub_nonneg.mpr hs.2) (hfI_b s hs) x).trans (by simpa only [mul_one, one_mul] using hexp)
    have hb2 := (abs_torusDampedSemigroup_le (lam := 2 * β + 1) (γ := 4 * α) (by positivity)
      (sub_nonneg.mpr hs.2) (hfS_b s hs) x).trans (by simpa only [mul_one, one_mul] using hexp)
    exact (abs_sub _ _).trans (by linarith)
  rcases le_or_gt t (2 * δ) with ht_small | ht_big
  · have hle := abs_intervalIntegral_le (C := 2) ht.1 fun s hs ↦ hpt2 s ⟨hs.1.le, hs.2⟩
    dsimp only [δ] at ht_small; linarith
  · have hsp := abs_intervalIntegral_split hδ (by linarith) (hII.sub hIS)
    have htail : |∫ s in (t - δ)..t, (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fI s) x -
        torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x)| ≤ ε / 3 :=
      (abs_intervalIntegral_le (C := 2) (by linarith)
        fun s hs ↦ hpt2 s ⟨by linarith [hs.1], hs.2⟩).trans_eq (by dsimp only [δ]; ring)
    have hmain : |∫ s in (0 : ℝ)..(t - δ),
        (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fI s) x -
          torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x)| < ε / 3 := by
      have hle : |∫ s in (0 : ℝ)..(t - δ),
          (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fI s) x -
            torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x)| ≤
          (t - δ - 0) * (2 * η) := by
        refine abs_intervalIntegral_le (by linarith) fun s hs ↦ ?_
        set u : ℝ := t - s
        have hu_pos : 0 < u := by dsimp [u]; linarith [hs.2]
        have hu_mem : u ∈ Icc δ τ_m := ⟨by dsimp [u]; linarith [hs.2],
          (by dsimp [u]; linarith [hs.1] : u ≤ t).trans (ht.2.trans (le_max_right _ _))⟩
        rw [torusDampedSemigroup_pos hu_pos, torusDampedSemigroup_pos hu_pos, ← mul_sub, abs_mul,
          abs_of_pos (Real.exp_pos _), show (4 * α) * u / 2 = 2 * α * u by ring]
        refine (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu_pos.le]))).trans ?_
        exact abs_integral_kernel_torusMultilinearInterp_sub_torusFloor_le hN1
          (UnitAddTorus.continuous_torusHeatKernel (by positivity)) hη.le
          (fun z₁ z₂ hdz ↦ by
            have hlt := hr₀_spec (u, z₁) ⟨hu_mem, trivial⟩ (u, z₂) ⟨hu_mem, trivial⟩
              (by simpa [Prod.dist_eq] using hdz.trans_lt hinv_lt)
            simpa [Real.dist_eq, abs_sub_comm] using hlt.le)
          (abs_step_forcing_le_one hVN T hα.le hβ (hu₀ N) hs.1.le) x
      have hτm_pos : 0 < τ_m + 1 := by linarith [hδ.trans_le (le_max_left δ τ)]
      have htτm : t - δ - 0 ≤ τ_m := (by linarith : t - δ - 0 ≤ t).trans
        (ht.2.trans (le_max_right _ _))
      calc _ ≤ (t - δ - 0) * (2 * η) := hle
        _ ≤ τ_m * (2 * η) := mul_le_mul_of_nonneg_right htτm (by positivity)
        _ < (τ_m + 1) * (2 * η) := mul_lt_mul_of_pos_right (lt_add_one τ_m) (by positivity)
        _ = ε / 3 := by dsimp only [η]; field_simp [hτm_pos.ne']; ring
    linarith

/-- **Intermediate continuum-vs-discrete uniform approximation (centered initial-datum form)**: for
any `0 < t₁ ≤ τ`, the intermediate continuum mild profile `approxContMildDiscrete` and the
multilinearly interpolated discrete PDE solution converge together uniformly on `[t₁, τ] × 𝕋^d`. -/
theorem tendstoUniformlyOn_approxContMildDiscrete_sub_interp_centered {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_cont : Continuous v₀)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hv₀_lim : TendstoUniformly
      (fun N : ℕ+ ↦ torusMultilinearInterp (fun i ↦ 2 * u₀ N i - 1)) v₀ atTop) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      approxContMildDiscrete V T α β v₀ u₀ N p.1 p.2 -
        torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      0 atTop (Icc t₁ τ ×ˢ univ) := by
  have hτ_pos : 0 < τ := ht₁.trans_le ht₁τ
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N_V, hN_V⟩ := eventually_atTop.mp hV
  obtain ⟨N₁, hN₁⟩ := ((tendsto_grad_err_zero (α := α) (β := β) (r := τ) hu₀_grad).eventually
    (gt_mem_nhds (by positivity : 0 < ε / 3))).exists_forall_of_atTop
  obtain ⟨N₂_nat, _, hN₂⟩ := exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt
    d hα ht₁ ht₁τ (by positivity : 0 < ε / 6)
  obtain ⟨δv, hδv, hδv_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hv₀_cont) (ε / 12) (by positivity)
  obtain ⟨N₃_nat, hN₃_nat⟩ := exists_nat_gt (1 / δv)
  obtain ⟨N₄, hN₄⟩ := (Metric.tendstoUniformly_iff.mp hv₀_lim
    (ε / 12) (by positivity)).exists_forall_of_atTop
  set δ : ℝ := min (t₁ / 2) (ε / 12)
  have hδ : 0 < δ := lt_min (half_pos ht₁) (by positivity)
  have hδ_lt_t₁ : δ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁)
  obtain ⟨N₅_nat, _, hN₅⟩ := exists_nat_integral_abs_discreteTorusHeatKernel_sub_torusHeatKernel_lt
    d hα hδ (hδ_lt_t₁.le.trans ht₁τ) (by positivity : 0 < ε / (6 * (τ + 1)))
  set N_core : ℕ+ := max (max N₁ N₄) ⟨max (max N₂_nat (N₃_nat + 1)) N₅_nat + 1, Nat.succ_pos _⟩
  refine eventually_atTop.mpr ⟨max N_V N_core, ?_⟩
  rintro N hN ⟨t, x⟩ ⟨ht, -⟩; dsimp only at ht ⊢
  have hVN : (V N).Nonempty := hN_V N ((le_max_left _ _).trans hN)
  have hN_c : N_core ≤ N := (le_max_right _ _).trans hN
  have hN_1 : N₁ ≤ N := (le_max_left N₁ N₄).trans ((le_max_left _ _).trans hN_c)
  have hN_4 : N₄ ≤ N := (le_max_right N₁ N₄).trans ((le_max_left _ _).trans hN_c)
  have hN_nat_big : max (max N₂_nat (N₃_nat + 1)) N₅_nat < (N : ℕ) :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans hN_c)
  have hN_2 : N₂_nat ≤ (N : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN_nat_big.le)
  have hN_3 : (1 / δv : ℝ) < (N : ℝ) := hN₃_nat.trans_le (by
    exact_mod_cast Nat.le_of_succ_le
      ((le_max_right _ _).trans ((le_max_left _ _).trans hN_nat_big.le)))
  have hN_5 : N₅_nat ≤ (N : ℕ) := (le_max_right _ _).trans hN_nat_big.le
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  have hpiece1 :
      |torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) t) x -
        schellingCenteredDiscreteSol (V N) T α β (u₀ N) t (torusFloor N x)| < ε / 3 :=
    (abs_torusMultilinearInterp_schellingCenteredDiscreteSol_sub_torusFloor_le hVN T hα hβ
      (hu₀ N) ⟨ht_pos.le, ht.2⟩ x).trans_lt (hN₁ N hN_1)
  set v₀N : (Fin d → ZMod N) → ℝ := fun j ↦ 2 * u₀ N j - 1
  have hv₀N_abs (j : Fin d → ZMod N) : |v₀N j| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hu₀ N j).1], by linarith [(hu₀ N j).2]⟩
  have hpiece2 : |torusDampedSemigroup (2 * β + 1) (4 * α) t v₀ x -
      discreteTorusDampedSemigroup d N (2 * β + 1) α t v₀N x| < ε / 3 := by
    rw [torusDampedSemigroup_pos ht_pos, discreteTorusDampedSemigroup_eq_integral, ← mul_sub,
      abs_mul, abs_of_pos (Real.exp_pos _), show (4 * α) * t / 2 = 2 * α * t by ring]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos.le]))).trans_lt ?_
    have hK_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦
        UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y)) :=
      (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
        (continuous_const.sub continuous_id)
    have hK_i := integrable_of_cont_torus hK_cont
    have hi_c : Integrable
        (fun y : UnitAddTorus (Fin d) ↦ UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * v₀ y)
        volume := integrable_of_cont_torus (hK_cont.mul hv₀_cont)
    have hi_m := integrable_mul_torusFloor hK_cont hv₀N_abs
    have hi_d := integrable_torusFloor_comp (N := N) (fun j ↦
      (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) j * v₀N j)
    have hsplit_int :
        (∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * v₀ y) -
          (∫ y, (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y) *
            v₀N (torusFloor N y)) =
        (∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * (v₀ y - v₀N (torusFloor N y))) +
        (∫ y, (UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) -
            (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y)) *
          v₀N (torusFloor N y)) := by
      have hr1 : (∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) *
          (v₀ y - v₀N (torusFloor N y))) =
          (∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * v₀ y) -
            ∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * v₀N (torusFloor N y) := by
        simp_rw [mul_sub]; exact integral_sub hi_c hi_m
      have hr2 : (∫ y, (UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) -
          (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y)) *
            v₀N (torusFloor N y)) =
          (∫ y, UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) * v₀N (torusFloor N y)) -
            ∫ y, (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y) *
              v₀N (torusFloor N y) := by
        simp_rw [sub_mul]; exact integral_sub hi_m hi_d
      rw [hr1, hr2]; ring
    rw [hsplit_int]
    have h2a : |∫ y : UnitAddTorus (Fin d),
        UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) *
          (v₀ y - v₀N (torusFloor N y))| ≤ ε / 6 := by
      have hv_diff (y : UnitAddTorus (Fin d)) : |v₀ y - v₀N (torusFloor N y)| ≤ ε / 6 := by
        set z : UnitAddTorus (Fin d) := torusEmbed (torusFloor N y)
        have hdz : dist y z < δv := by
          rw [dist_comm]; exact (dist_toAddCircle_torusFloor_le N y).trans_lt
            ((one_div_lt (Nat.cast_pos.mpr N.pos) hδv).mpr hN_3)
        have hd1 : |v₀ y - v₀ z| < ε / 12 := by simpa [Real.dist_eq] using hδv_spec hdz
        have hd2 : |v₀ z - v₀N (torusFloor N y)| < ε / 12 := by
          have h := hN₄ N hN_4 z; rw [torusMultilinearInterp_torusEmbed, Real.dist_eq] at h; exact h
        linarith [abs_sub_le (v₀ y) (v₀ z) (v₀N (torusFloor N y))]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (integrable_of_cont_torus (hK_cont.mul_const (ε / 6)))
        (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (UnitAddTorus.torusHeatKernel_pos (by positivity) _)]
        exact mul_le_mul_of_nonneg_left (hv_diff y)
          (UnitAddTorus.torusHeatKernel_pos (by positivity) _).le
      · have hsym (y : UnitAddTorus (Fin d)) :
            UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) =
              UnitAddTorus.torusHeatKernel d (2 * α * t) (y - x) := by
          rw [show x - y = -(y - x) by abel, UnitAddTorus.torusHeatKernel_neg]
        simp_rw [hsym]; rw [integral_mul_const,
          integral_sub_right_eq_self (UnitAddTorus.torusHeatKernel d (2 * α * t)) x,
          UnitAddTorus.integral_torusHeatKernel (by positivity), one_mul]
    have h2b : |∫ y : UnitAddTorus (Fin d),
        (UnitAddTorus.torusHeatKernel d (2 * α * t) (x - y) -
          (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) (torusFloor N y)) *
          v₀N (torusFloor N y)| < ε / 6 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (((integrable_torusFloor_comp fun j ↦
          (N : ℝ) ^ d * discreteTorusHeatKernel d N α t (torusFloor N x) j).sub hK_i).abs)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
          exact mul_le_of_le_one_right (abs_nonneg _) (hv₀N_abs _))).trans_lt (hN₂ N hN_2 t ht x)
    exact (abs_add_le _ _).trans_lt (by linarith)
  set hGrid : ℝ → (Fin d → ZMod N) → ℝ := fun s j ↦
    schellingCenteredDrift (V N) T j (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)
  set fS : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ hGrid s (torusFloor N y)
  have hhGrid_b : ∀ s ≥ 0, ∀ j, |hGrid s j| ≤ 1 := fun s hs j ↦
    abs_step_forcing_le_one hVN T hα.le hβ (hu₀ N) hs j
  have hfS_b : ∀ s ∈ Icc 0 t, ∀ y, |fS s y| ≤ 1 := fun s hs y ↦ hhGrid_b s hs.1 _
  have hIS := intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
    (by positivity) ht_pos.le (measurable_schellingCenteredDrift_torusFloor hVN T α β (u₀ N))
    hfS_b x
  have hID : IntervalIntegrable
      (fun s ↦ discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x)
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht_pos.le ?_
    simp_rw [discreteTorusDampedSemigroup_def]
    exact ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuousOn_discreteTorusHeatKernel_Ici hα (torusFloor N x) j).comp
        ((continuous_const.sub continuous_id).continuousOn (s := Icc 0 t))
        fun s hs ↦ sub_nonneg.mpr hs.2).mul
        (continuous_schellingCenteredDrift_sol hVN T α β (u₀ N) j).continuousOn)
  have hpiece3 : |(∫ s in (0 : ℝ)..t,
        torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x) -
      ∫ s in (0 : ℝ)..t,
        discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x| < ε / 3 := by
    rw [← intervalIntegral.integral_sub hIS hID]
    have hsp := abs_intervalIntegral_split hδ (hδ_lt_t₁.trans_le ht.1) (hIS.sub hID)
    have htail : |∫ s in (t - δ)..t,
        (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x -
          discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x)| ≤ ε / 6 := by
      refine (abs_intervalIntegral_le (C := 2) (by linarith [hδ_lt_t₁.trans_le ht.1])
        fun s hs ↦ ?_).trans (by linarith [min_le_right (t₁ / 2) (ε / 12)])
      have hs0 : 0 ≤ s := by linarith [hs.1, hδ_lt_t₁.trans_le ht.1]
      have hexp : Real.exp (-(2 * β + 1) * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      have hb1 := (abs_torusDampedSemigroup_le (lam := 2 * β + 1) (γ := 4 * α) (by positivity)
        (sub_nonneg.mpr hs.2) (hfS_b s ⟨hs0, hs.2⟩) x).trans
        (by simpa only [mul_one, one_mul] using hexp)
      have hb2 := (abs_discreteTorusDampedSemigroup_le (2 * β + 1) hα (sub_nonneg.mpr hs.2)
        (hhGrid_b s hs0) x).trans (by simpa only [mul_one, one_mul] using hexp)
      exact (abs_sub _ _).trans (by linarith)
    have hmain : |∫ s in (0 : ℝ)..(t - δ),
        (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x -
          discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x)| < ε / 6 := by
      have hle : |∫ s in (0 : ℝ)..(t - δ),
          (torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x -
            discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x)| ≤
          (t - δ - 0) * (ε / (6 * (τ + 1))) := by
        refine abs_intervalIntegral_le (by linarith [hδ_lt_t₁.trans_le ht.1]) fun s hs ↦ ?_
        set u : ℝ := t - s
        have hu_pos : 0 < u := by dsimp [u]; linarith [hs.2]
        have hu_mem : u ∈ Icc δ τ :=
          ⟨by dsimp [u]; linarith [hs.2], (by dsimp [u]; linarith [hs.1.le] : u ≤ t).trans ht.2⟩
        rw [torusDampedSemigroup_pos hu_pos, discreteTorusDampedSemigroup_eq_integral, ← mul_sub,
          abs_mul, abs_of_pos (Real.exp_pos _), show (4 * α) * u / 2 = 2 * α * u by ring]
        refine (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu_pos.le]))).trans ?_
        have hK_c : Continuous (fun y : UnitAddTorus (Fin d) ↦
            UnitAddTorus.torusHeatKernel d (2 * α * u) (x - y)) :=
          (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
            (continuous_const.sub continuous_id)
        have hK_i := integrable_of_cont_torus hK_c
        have hi_c := integrable_mul_torusFloor hK_c (hhGrid_b s hs.1.le)
        have hi_d2 := integrable_torusFloor_comp (N := N) (fun j ↦
          (N : ℝ) ^ d * discreteTorusHeatKernel d N α u (torusFloor N x) j * hGrid s j)
        rw [← integral_sub hi_c hi_d2, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le (((integrable_torusFloor_comp fun j ↦
            (N : ℝ) ^ d * discreteTorusHeatKernel d N α u (torusFloor N x) j).sub hK_i).abs)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm]
            exact mul_le_of_le_one_right (abs_nonneg _) (hhGrid_b s hs.1.le _))).trans
          (hN₅ N hN_5 u hu_mem x).le
      calc _ ≤ (t - δ - 0) * (ε / (6 * (τ + 1))) := hle
        _ ≤ τ * (ε / (6 * (τ + 1))) :=
            mul_le_mul_of_nonneg_right ((by linarith : t - δ - 0 ≤ t).trans ht.2) (by positivity)
        _ < (τ + 1) * (ε / (6 * (τ + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one τ) (by positivity)
        _ = ε / 6 := by field_simp [(by positivity : 0 < τ + 1).ne']
    linarith
  have hmild := schellingCenteredDiscreteSol_torusFloor_eq_mild hVN T hα β (u₀ N) ht_pos.le x
  rw [approxContMildDiscrete_def, torusDuhamel_def]
  set S_c := torusDampedSemigroup (2 * β + 1) (4 * α) t v₀ x
  set S_d := discreteTorusDampedSemigroup d N (2 * β + 1) α t v₀N x
  set I_c := ∫ s in (0 : ℝ)..t, torusDampedSemigroup (2 * β + 1) (4 * α) (t - s) (fS s) x
  set I_d := ∫ s in (0 : ℝ)..t, discreteTorusDampedSemigroup d N (2 * β + 1) α (t - s) (hGrid s) x
  set vI := torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) t) x
  set vF := schellingCenteredDiscreteSol (V N) T α β (u₀ N) t (torusFloor N x)
  have hdecomp : (S_c + I_c) - vI = (S_c - S_d) + (I_c - I_d) - (vI - vF) := by linarith [hmild]
  change |(S_c + I_c) - vI| < ε; rw [hdecomp]
  linarith [(abs_sub ((S_c - S_d) + (I_c - I_d)) (vI - vF)).trans
    (add_le_add (abs_add_le _ _) le_rfl)]

/-- **Intermediate continuum-vs-discrete uniform approximation**: under `TendstoDiscreteInit`,
eventual nonemptiness of `V N`, and vanishing discrete initial gradient
(`discreteGradSup (u₀ N) → 0`), `approxContMildDiscrete` and
`torusMultilinearInterp (schellingCenteredDiscreteSol ...)` converge together uniformly on
`[t₁, τ] × 𝕋^d` for every `0 < t₁ ≤ τ`. -/
theorem tendstoUniformlyOn_approxContMildDiscrete_sub_interp {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      approxContMildDiscrete V T α β (fun y ↦ 2 * u₀Lim y - 1) u₀ N p.1 p.2 -
        torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      0 atTop (Icc t₁ τ ×ˢ univ) :=
  tendstoUniformlyOn_approxContMildDiscrete_sub_interp_centered hV T hα hβ ht₁ ht₁τ
    hu₀_init.centered.1 hu₀ hu₀_grad hu₀_init.centered.2

/-- **Intermediate continuum-vs-discrete uniform approximation (interpolated forcing)**:
`approxContMildDiscreteInterp` and `torusMultilinearInterp (schellingCenteredDiscreteSol ...)`
also converge together uniformly on `[t₁, τ] × 𝕋^d` for every `0 < t₁ ≤ τ`. -/
theorem tendstoUniformlyOn_approxContMildDiscreteInterp_sub_interp {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      approxContMildDiscreteInterp V T α β (fun y ↦ 2 * u₀Lim y - 1) u₀ N p.1 p.2 -
        torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      0 atTop (Icc t₁ τ ×ˢ univ) := by
  have h1 := (tendstoUniformlyOn_approxContMildDiscreteInterp_sub hV T hα hβ
    (fun y ↦ 2 * u₀Lim y - 1) hu₀ (τ := τ)).mono
    (Set.prod_mono (fun s (hs : s ∈ Icc t₁ τ) ↦ ⟨ht₁.le.trans hs.1, hs.2⟩) Subset.rfl)
  have h2 := tendstoUniformlyOn_approxContMildDiscrete_sub_interp hV T hα hβ ht₁ ht₁τ
    hu₀ hu₀_grad hu₀_init
  exact ((h1.add h2).congr (Filter.Eventually.of_forall fun N p _ ↦ by
    dsimp only [Pi.add_apply]; ring)).congr_right fun _ _ ↦ by simp

end ApproxContMildAndLemma72

/-! ### 2. Theorem 7.1 (`\label{thm:discrconv}`) and Finite-`K` Companion -/

section DiscretePDELimitTheorem

private lemma tendsto_schellingH_const_of_ne {T a : ℝ} (ha : a ∈ Icc (-1) 1)
    (ha_pos : a ≠ 2 * thresholdShift T) (ha_neg : a ≠ -2 * thresholdShift T) :
    Tendsto (fun K : ℕ ↦ schellingH K T a) atTop (𝓝 (schellingHInf T a)) := by
  set p : ℝ := (a + 1) / 2
  have hp : p ∈ Icc 0 1 := ⟨by dsimp [p]; linarith [ha.1], by dsimp [p]; linarith [ha.2]⟩
  have hc1 : 0 < (thresholdMin T - p) ^ 2 := sq_pos_of_ne_zero fun h ↦
    ha_neg (by dsimp [p] at h; linarith [thresholdMin_add_thresholdShift T])
  have hc2 : 0 < (thresholdMin T - (1 - p)) ^ 2 := sq_pos_of_ne_zero fun h ↦
    ha_pos (by dsimp [p] at h; linarith [thresholdMin_add_thresholdShift T])
  have hexp (c : ℝ) (hc : 0 < c) :
      Tendsto (fun K : ℕ ↦ Real.exp (-2 * (K : ℝ) * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ -(2 * c) * (K : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact (Real.tendsto_exp_atBot.comp h1).congr fun _ ↦ by dsimp only [comp_apply]; congr 1; ring
  have hsum_zero : Tendsto (fun K : ℕ ↦ 2 * (Real.exp (-2 * (K : ℝ) * (thresholdMin T - p) ^ 2) +
      Real.exp (-2 * (K : ℝ) * (thresholdMin T - (1 - p)) ^ 2))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hexp _ hc1).add (hexp _ hc2)).const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_zero
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [Real.norm_eq_abs, schellingH_eq_two_mul_schellingG_add K T ha,
    schellingHInf_eq_two_mul_schellingGInf_add T a,
    show (2 * schellingG K T p + a) - (2 * schellingGInf T p + a) =
      2 * (schellingG K T p - schellingGInf T p) by ring, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (abs_schellingG_sub_schellingGInf_le hK T hp) zero_le_two

private lemma eventually_schellingHInf_sub_le_schellingH {T : ℝ} (hT : T ∈ Icc 0 1)
    {KSeq : ℕ → ℕ} (hK : Tendsto KSeq atTop atTop)
    {qSeq : ℕ → ℝ} {q : ℝ} (hq : Tendsto qSeq atTop (𝓝 q)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, schellingHInf T q - ε ≤ schellingH (KSeq n) T (qSeq n) := by
  set ρ := thresholdShift T; have hρ0 : 0 ≤ ρ := thresholdShift_nonneg T
  have h2ρ : 2 * ρ ≤ 1 := by linarith [thresholdShift_le_half hT]
  rcases le_or_gt q (-2 * ρ) with hq_le | hq_gt
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hinf : schellingHInf T q = -1 := by
      rw [schellingHInf_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq_le h
    linarith [(abs_le.mp (abs_schellingH_le_one (KSeq n) T (qSeq n))).1]
  · rcases le_or_gt q (2 * ρ) with hq_mid | hq_hi
    · set a : ℝ := max ((-2 * ρ + q) / 2) (q - ε / 2)
      have ha_lt_q : a < q := max_lt (by linarith) (by linarith)
      have ha_gt : -2 * ρ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_Icc : a ∈ Icc (-1) 1 := ⟨by linarith, by linarith⟩
      have hinf_q : schellingHInf T q = q := by rw [schellingHInf_def]; split_ifs <;> linarith
      have hinf_a : schellingHInf T a = a := by rw [schellingHInf_def]; split_ifs <;> linarith
      have hlim_a := (tendsto_schellingH_const_of_ne ha_Icc (by linarith) (by linarith)).comp hK
      filter_upwards [hq.eventually (Ioi_mem_nhds ha_lt_q),
        hlim_a.eventually (Ioi_mem_nhds (by linarith : a - ε / 2 < schellingHInf T a))] with
        n hqn han
      dsimp only [Function.comp_apply] at han
      linarith [schellingH_mono (KSeq n) T (le_of_lt hqn),
        le_max_right ((-2 * ρ + q) / 2) (q - ε / 2)]
    · have hinf_q : schellingHInf T q = 1 := by rw [schellingHInf_def]; split_ifs <;> linarith
      rcases eq_or_lt_of_le h2ρ with h2ρ_eq | h2ρ_lt
      · filter_upwards [hq.eventually (Ioi_mem_nhds (by linarith : (1 : ℝ) < q))] with n hqn
        have hqn' : 1 < qSeq n := hqn
        have hval : schellingH (KSeq n) T (qSeq n) = 1 := by
          rw [schellingH_def]; split_ifs <;> linarith
        linarith
      · set a : ℝ := (2 * ρ + min q 1) / 2
        have hmin_gt : 2 * ρ < min q 1 := lt_min hq_hi h2ρ_lt
        have ha_gt : 2 * ρ < a := by dsimp [a]; linarith
        have ha_lt_q : a < q := lt_of_lt_of_le (by dsimp [a]; linarith) (min_le_left q 1)
        have ha_Icc : a ∈ Icc (-1) 1 := ⟨by linarith, by dsimp [a]; linarith [min_le_right q 1]⟩
        have hinf_a : schellingHInf T a = 1 := by rw [schellingHInf_def]; split_ifs <;> linarith
        have hlim_a := (tendsto_schellingH_const_of_ne ha_Icc (by linarith) (by linarith)).comp hK
        filter_upwards [hq.eventually (Ioi_mem_nhds ha_lt_q),
          hlim_a.eventually (Ioi_mem_nhds (by linarith : 1 - ε < schellingHInf T a))] with
          n hqn han
        dsimp only [Function.comp_apply] at han
        linarith [schellingH_mono (KSeq n) T (le_of_lt hqn)]

private lemma eventually_schellingH_in_subdiff_envelope {T : ℝ} (hT : T ∈ Icc 0 1)
    {KSeq : ℕ → ℕ} (hK : Tendsto KSeq atTop atTop)
    {qLo qHi : ℕ → ℝ} {q : ℝ} (hqLo : Tendsto qLo atTop (𝓝 q)) (hqHi : Tendsto qHi atTop (𝓝 q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, schellingHInf T q - ε ≤ schellingH (KSeq n) T (qLo n) ∧
      schellingH (KSeq n) T (qHi n) ≤ schellingHInfRight T q + ε := by
  have hsym : -schellingHInf T (-q) = schellingHInfRight T q := by
    rw [schellingHInf_def, schellingHInfRight_def]; split_ifs <;> linarith [thresholdShift_nonneg T]
  filter_upwards [eventually_schellingHInf_sub_le_schellingH hT hK hqLo hε,
    eventually_schellingHInf_sub_le_schellingH hT hK hqHi.neg hε] with n hlo hhi
  rw [schellingH_neg] at hhi; exact ⟨hlo, by linarith⟩

private lemma discreteForcingSandwich {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (hrad : Tendsto (fun N : ℕ+ ↦ (torusBoxRadius (V N) : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (T : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    {φ : ℕ → ℕ+} (hφ : StrictMono φ) {s q : ℝ} (hs : 0 < s) (y : UnitAddTorus (Fin d))
    (hpt : Tendsto (fun n ↦ torusMultilinearInterp
      (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s) y) atTop (𝓝 q)) :
    ∃ qLo qHi : ℕ → ℝ, Tendsto qLo atTop (𝓝 q) ∧ Tendsto qHi atTop (𝓝 q) ∧ ∀ᶠ n in atTop,
      schellingH (V (φ n)).card T (qLo n) ≤
        schellingCenteredDrift (V (φ n)) T (torusFloor (φ n) y)
          (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s) ∧
      schellingCenteredDrift (V (φ n)) T (torusFloor (φ n) y)
          (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s) ≤
        schellingH (V (φ n)).card T (qHi n) := by
  have hφ_top : Tendsto φ atTop atTop := strictMono_pnat_tendsto_atTop hφ
  let vCenter : ℕ → ℝ := fun n ↦
    schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s (torusFloor (φ n) y)
  have hinterp_diff : Tendsto (fun n ↦ torusMultilinearInterp
      (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s) y - vCenter n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_grad_err_zero (α := α) (β := β) (r := s) hu₀_grad).comp hφ_top)
    filter_upwards [hφ_top.eventually hV] with n hVn
    simpa [Real.norm_eq_abs, vCenter] using
      abs_torusMultilinearInterp_schellingCenteredDiscreteSol_sub_torusFloor_le hVn T hα hβ
        (hu₀ (φ n)) ⟨hs.le, le_rfl⟩ y
  have hvCenter_lim : Tendsto vCenter atTop (𝓝 q) := by
    simpa [sub_sub_cancel] using hpt.sub hinterp_diff
  have hq_Icc : q ∈ Icc (-1) 1 :=
    isClosed_Icc.mem_of_tendsto hvCenter_lim ((hφ_top.eventually hV).mono fun n hVn ↦
      schellingCenteredDiscreteSol_mem_Icc hVn T hα.le hβ (hu₀ (φ n)) hs.le _)
  let C_s : ℝ := 2 * (d : ℝ) * (2 / Real.sqrt (α * s) + 4 * (β + 1) * Real.sqrt s / Real.sqrt α)
  let osc : ℕ → ℝ := fun n ↦ C_s * ((torusBoxRadius (V (φ n)) : ℝ) / (φ n : ℝ))
  have hosc_lim : Tendsto osc atTop (𝓝 0) := by
    simpa [osc, mul_zero] using (hrad.comp hφ_top).const_mul C_s
  let qLo : ℕ → ℝ := fun n ↦ max (-1) (vCenter n - osc n)
  let qHi : ℕ → ℝ := fun n ↦ min 1 (vCenter n + osc n)
  have hqLo_lim : Tendsto qLo atTop (𝓝 q) := by
    simpa [qLo, sub_zero, max_eq_right hq_Icc.1] using
      (tendsto_const_nhds (x := (-1 : ℝ))).max (hvCenter_lim.sub hosc_lim)
  have hqHi_lim : Tendsto qHi atTop (𝓝 q) := by
    simpa [qHi, add_zero, min_eq_right hq_Icc.2] using
      (tendsto_const_nhds (x := (1 : ℝ))).min (hvCenter_lim.add hosc_lim)
  refine ⟨qLo, qHi, hqLo_lim, hqHi_lim, (hφ_top.eventually hV).mono fun n hVn ↦ ?_⟩
  have hosc_nn : 0 ≤ osc n := by dsimp [osc, C_s]; positivity
  have hv_mem := fun k ↦ schellingCenteredDiscreteSol_mem_Icc hVn T hα.le hβ (hu₀ (φ n)) hs.le k
  have hqLo_Icc : qLo n ∈ Icc (-1) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(hv_mem (torusFloor (φ n) y)).2])⟩
  have hqHi_Icc : qHi n ∈ Icc (-1) 1 :=
    ⟨le_min (by norm_num) (by linarith [(hv_mem (torusFloor (φ n) y)).1]), min_le_left _ _⟩
  rw [← schellingCenteredDrift_const hVn T (torusFloor (φ n) y) hqLo_Icc,
    ← schellingCenteredDrift_const hVn T (torusFloor (φ n) y) hqHi_Icc]
  refine ⟨schellingCenteredDrift_mono hVn T _ hqLo_Icc (hv_mem _)
      (max_le (hv_mem _).1 (by linarith)) fun j hj ↦ ?_,
    schellingCenteredDrift_mono hVn T _ (hv_mem _) hqHi_Icc
      (le_min (hv_mem _).2 (by linarith)) fun j hj ↦ ?_⟩
  · have hb := (abs_le.mp (abs_schellingCenteredDiscreteSol_add_sub_le_of_pos hVn T hα hβ
      (hu₀ (φ n)) hs (torusFloor (φ n) y) hj)).1
    exact max_le (hv_mem _).1 (by dsimp [vCenter, osc, C_s]; linarith)
  · have hb := (abs_le.mp (abs_schellingCenteredDiscreteSol_add_sub_le_of_pos hVn T hα hβ
      (hu₀ (φ n)) hs (torusFloor (φ n) y) hj)).2
    exact le_min (hv_mem _).2 (by dsimp [vCenter, osc, C_s]; linarith)

private lemma tendstoUniformlyOn_interp_centered_iff {d : ℕ} {ι : Type*} {l : Filter ι}
    {NSeq : ι → ℕ+} {uSeq : ∀ i : ι, ℝ → (Fin d → ZMod (NSeq i)) → ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} {S : Set (ℝ × UnitAddTorus (Fin d))} :
    TendstoUniformlyOn (fun i (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (uSeq i p.1) p.2) (Function.uncurry u) l S ↔
    TendstoUniformlyOn (fun i (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (fun j ↦ 2 * uSeq i p.1 j - 1) p.2)
      (Function.uncurry fun t x ↦ 2 * u t x - 1) l S := by
  have haff (i : ι) (p : ℝ × UnitAddTorus (Fin d)) :
      torusMultilinearInterp (fun j ↦ 2 * uSeq i p.1 j - 1) p.2 =
        2 * torusMultilinearInterp (uSeq i p.1) p.2 - 1 := by
    simpa [sub_eq_add_neg] using torusMultilinearInterp_affine 2 (-1) (uSeq i p.1) p.2
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  refine ⟨fun h ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun i hi p hp ↦ ?_,
    fun h ε hε ↦ (h (2 * ε) (by positivity)).mono fun i hi p hp ↦ ?_⟩
  · have hp' := hi p hp; rw [Real.dist_eq, Function.uncurry] at hp' ⊢
    rw [haff i p, show (2 * u p.1 p.2 - 1) - (2 * torusMultilinearInterp (uSeq i p.1) p.2 - 1) =
      2 * (u p.1 p.2 - torusMultilinearInterp (uSeq i p.1) p.2) by ring,
      abs_mul, abs_of_pos two_pos]; linarith
  · have hp' := hi p hp; rw [Real.dist_eq, Function.uncurry] at hp' ⊢
    rw [haff i p, show (2 * u p.1 p.2 - 1) - (2 * torusMultilinearInterp (uSeq i p.1) p.2 - 1) =
      2 * (u p.1 p.2 - torusMultilinearInterp (uSeq i p.1) p.2) by ring,
      abs_mul, abs_of_pos two_pos] at hp'; linarith

private lemma tendstoUniformlyOn_schellingDiscreteSol_iff {d : ℕ} {ι : Type*} {l : Filter ι}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} {T α β : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {NSeq : ι → ℕ+}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} {S : Set (ℝ × UnitAddTorus (Fin d))} :
    TendstoUniformlyOn (fun i (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingDiscreteSol (V (NSeq i)) T α β (u₀ (NSeq i)) p.1) p.2)
      (Function.uncurry u) l S ↔
    TendstoUniformlyOn (fun i (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp
        (schellingCenteredDiscreteSol (V (NSeq i)) T α β (u₀ (NSeq i)) p.1) p.2)
      (Function.uncurry fun t x ↦ 2 * u t x - 1) l S := by
  rw [tendstoUniformlyOn_interp_centered_iff]; simp_rw [← schellingCenteredDiscreteSol_def]

private lemma tendstoUniformlyOn_of_subseq_natPos {X : Type*} {s : Set X}
    {F : ℕ+ → X → ℝ} {f : X → ℝ}
    (hsub : ∀ φ : ℕ → ℕ+, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      TendstoUniformlyOn (fun k ↦ F (φ (ψ k))) f atTop s) :
    TendstoUniformlyOn F f atTop s := by
  by_contra hnot
  have hex : ∃ ε > 0, ¬ ∀ᶠ N : ℕ+ in atTop, ∀ x ∈ s, dist (f x) (F N x) < ε := by
    by_contra hall; apply hnot; rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε; by_contra hε_not; exact hall ⟨ε, hε, hε_not⟩
  obtain ⟨ε, hε, hbad⟩ := hex
  have hbad' (a : ℕ+) : ∃ N : ℕ+, a ≤ N ∧ ∃ x ∈ s, ε ≤ dist (f x) (F N x) := by
    by_contra ha_not
    apply hbad; refine eventually_atTop.mpr ⟨a, fun N hN x hx ↦ lt_of_not_ge fun hge ↦ ?_⟩
    exact ha_not ⟨N, hN, x, hx, hge⟩
  let next : ℕ+ → ℕ+ := fun a ↦ Classical.choose (hbad' a)
  have hnext_le (a : ℕ+) : a ≤ next a := (Classical.choose_spec (hbad' a)).1
  have hnext_bad (a : ℕ+) : ∃ x ∈ s, ε ≤ dist (f x) (F (next a) x) :=
    (Classical.choose_spec (hbad' a)).2
  let φ : ℕ → ℕ+ := Nat.rec (next 1) fun _ prev ↦ next ⟨(prev : ℕ) + 1, Nat.succ_pos _⟩
  have hφ_sm : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    have hstep : (φ n : ℕ) + 1 ≤ (φ (n + 1) : ℕ) :=
      Subtype.coe_le_coe.mpr (hnext_le ⟨(φ n : ℕ) + 1, Nat.succ_pos _⟩)
    exact Subtype.coe_lt_coe.mp (Nat.lt_of_succ_le hstep)
  have hφ_bad (n : ℕ) : ∃ x ∈ s, ε ≤ dist (f x) (F (φ n) x) := by
    cases n with | zero => exact hnext_bad 1 | succ m => exact hnext_bad _
  obtain ⟨ψ, _, hunif⟩ := hsub φ hφ_sm
  obtain ⟨K₀, hK₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists_forall_of_atTop
  obtain ⟨x, hxs, hx_ge⟩ := hφ_bad (ψ K₀)
  exact not_lt_of_ge hx_ge (hK₀ K₀ le_rfl x hxs)

private def discreteForcingSeq {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) (N : ℕ+) (s : ℝ) (y : UnitAddTorus (Fin d)) : ℝ :=
  if (V N).Nonempty ∧ 0 ≤ s then
    schellingCenteredDrift (V N) T (torusFloor N y)
      (schellingCenteredDiscreteSol (V N) T α β (u₀ N) s)
  else 0

private lemma measurable_discreteForcingSeq {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
    (T α β : ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) (N : ℕ+) :
    Measurable (Function.uncurry (discreteForcingSeq V T α β u₀ N)) := by
  by_cases hVn : (V N).Nonempty
  · have heq : Function.uncurry (discreteForcingSeq V T α β u₀ N) =
        fun p : ℝ × UnitAddTorus (Fin d) ↦
          if 0 ≤ p.1 then schellingCenteredDrift (V N) T (torusFloor N p.2)
            (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) else 0 := by
      ext ⟨s, y⟩; simp [Function.uncurry, discreteForcingSeq, hVn]
    rw [heq]; exact Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      (measurable_schellingCenteredDrift_torusFloor hVn T α β (u₀ N)) measurable_const
  · have heq : Function.uncurry (discreteForcingSeq V T α β u₀ N) = fun _ ↦ 0 := by
      ext ⟨s, y⟩; simp [Function.uncurry, discreteForcingSeq, hVn]
    rw [heq]; exact measurable_const

private lemma abs_discreteForcingSeq_le_one {d : ℕ} (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
    (T : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (N : ℕ+) {s : ℝ} (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) :
    |discreteForcingSeq V T α β u₀ N s y| ≤ 1 := by
  dsimp only [discreteForcingSeq]; split_ifs with h
  · exact abs_step_forcing_le_one h.1 T hα hβ (hu₀ N) hs _
  · norm_num

private lemma torusDuhamel_discreteForcingSeq_eq_approxContMildDiscrete {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} {N : ℕ+} (hVN : (V N).Nonempty)
    (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    torusDuhamel (2 * β + 1) (4 * α) v₀ (discreteForcingSeq V T α β u₀ N) t x =
      approxContMildDiscrete V T α β v₀ u₀ N t x := by
  rw [approxContMildDiscrete_def]
  exact torusDuhamel_congr_pos ht (fun r hr _ _ ↦ by simp [discreteForcingSeq, hVN, hr.le]) x

private lemma tendstoUniformlyOn_torusDuhamel_discreteForcingSeq_sub {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ_top : Tendsto φ atTop atTop) :
    TendstoUniformlyOn (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusDuhamel (2 * β + 1) (4 * α) (fun y ↦ 2 * u₀Lim y - 1)
        (discreteForcingSeq V T α β u₀ (φ n)) p.1 p.2 -
      torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) p.1) p.2)
      0 atTop (Icc t₁ τ ×ˢ univ) := by
  have h1 := tendstoUniformlyOn_approxContMildDiscrete_sub_interp hV T hα hβ ht₁ ht₁τ
    hu₀ hu₀_grad hu₀_init
  have hsub : TendstoUniformlyOn (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
      approxContMildDiscrete V T α β (fun y ↦ 2 * u₀Lim y - 1) u₀ (φ n) p.1 p.2 -
        torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) p.1) p.2)
      0 atTop (Icc t₁ τ ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    exact hφ_top.eventually (Metric.tendstoUniformlyOn_iff.mp h1 ε hε)
  refine hsub.congr ?_
  filter_upwards [hφ_top.eventually hV] with n hVn p hp
  dsimp only; rw [torusDuhamel_discreteForcingSeq_eq_approxContMildDiscrete hVn T α β _ u₀
    (ht₁.le.trans hp.1.1) p.2]

/-- **Compact-uniform precompactness of centered discrete PDE solutions**: every subsequence
`φ : ℕ → ℕ+` (`StrictMono φ`) admits a further subsequence `ψ : ℕ → ℕ` (`StrictMono ψ`) along
which the multilinearly interpolated centered discrete PDE solutions converge uniformly on
`[t₁, τ] × 𝕋^d` for every `0 < t₁ ≤ τ` to a limit `v_∞` bounded by `1` and continuous on
`(0, ∞) × 𝕋^d`. -/
theorem exists_subseq_tendstoUniformlyOn_schellingCenteredDiscreteSol {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (T : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (v_inf : ℝ → UnitAddTorus (Fin d) → ℝ), StrictMono ψ ∧
      (∀ x, v_inf 0 x = 2 * u₀Lim x - 1) ∧ (∀ t ≥ 0, ∀ x, |v_inf t x| ≤ 1) ∧
      ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) ∧
      ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
        (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦
          torusMultilinearInterp
            (schellingCenteredDiscreteSol (V (φ (ψ k))) T α β (u₀ (φ (ψ k))) p.1) p.2)
        (Function.uncurry v_inf) atTop (Icc t₁ τ ×ˢ univ) := by
  have hφ_top : Tendsto φ atTop atTop := strictMono_pnat_tendsto_atTop hφ
  set v₀ : UnitAddTorus (Fin d) → ℝ := fun y ↦ 2 * u₀Lim y - 1
  have hv₀_m : AEStronglyMeasurable v₀ := hu₀_init.centered.1.aestronglyMeasurable
  have hv₀_b : ∀ x, |v₀ x| ≤ 1 := fun x ↦ by
    have hm := hu₀_init.mem_Icc hu₀ x
    exact abs_le.mpr ⟨by dsimp [v₀]; linarith [hm.1], by dsimp [v₀]; linarith [hm.2]⟩
  let wSeq (n : ℕ) := discreteForcingSeq V T α β u₀ (φ n)
  have hw_m (n : ℕ) : Measurable (Function.uncurry (wSeq n)) :=
    measurable_discreteForcingSeq V T α β u₀ (φ n)
  have hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ 1 := fun n _ hs y ↦
    abs_discreteForcingSeq_le_one V T hα.le hβ hu₀ (φ n) hs y
  have hdiff : ∀ τ > 1, TendstoUniformlyOn (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) p.1) p.2 -
        torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) p.1 p.2)
      (fun _ ↦ (0 : ℝ)) atTop (Icc (1 / τ) τ ×ˢ univ) := fun τ hτ ↦
    (((tendstoUniformlyOn_torusDuhamel_discreteForcingSeq_sub hV T hα hβ
      (t₁ := 1 / τ) (τ := τ) (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
      hu₀ hu₀_grad hu₀_init hφ_top).neg.congr
        (Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only [Pi.neg_apply, wSeq, v₀]; ring)
      ).congr_right fun _ _ ↦ by simp)
  obtain ⟨ψ, v_inf, hψ_sm, hv_zero, hv_cont, hv_unif_std⟩ :=
    exists_subseq_tendstoUniformlyOn_of_approx_torusDuhamel (lam := 2 * β + 1) (γ := 4 * α)
      (M_g := 1) (vSeq := fun n t x ↦
        torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) t) x)
      (by positivity) (by positivity) hv₀_m hv₀_b hw_m hw_b hdiff
  have hv_unif : ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
      (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦
        torusMultilinearInterp
          (schellingCenteredDiscreteSol (V (φ (ψ k))) T α β (u₀ (φ (ψ k))) p.1) p.2)
      (Function.uncurry v_inf) atTop (Icc t₁ τ ×ˢ univ) := by
    intro t₁ τ ht₁ ht₁τ
    set τ' : ℝ := max (τ + 1) (1 / t₁ + 1)
    have hτ'1 : 1 < τ' := lt_of_lt_of_le (by linarith [ht₁.trans_le ht₁τ]) (le_max_left _ _)
    have ht₁_ge : 1 / τ' ≤ t₁ := by
      have hle : 1 / t₁ ≤ τ' := (by linarith : 1 / t₁ ≤ 1 / t₁ + 1).trans (le_max_right _ _)
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_le_iff₀ ht₁).mp hle])
    exact (hv_unif_std τ' hτ'1).mono (Set.prod_mono (fun s (hs : s ∈ Icc t₁ τ) ↦
      ⟨ht₁_ge.trans hs.1,
       hs.2.trans ((by linarith : τ ≤ τ + 1).trans (le_max_left _ _))⟩) Subset.rfl)
  refine ⟨ψ, v_inf, hψ_sm, hv_zero, fun t ht x ↦ ?_, hv_cont, hv_unif⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hv_zero x]; exact hv₀_b x
  · have hpt := (hv_unif ht_pos le_rfl).tendsto_at (x := (t, x)) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
    refine le_of_tendsto hpt.abs ?_
    have hψ_top : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := hφ_top.comp hψ_sm.tendsto_atTop
    filter_upwards [hψ_top.eventually hV] with k hVk
    exact abs_torusMultilinearInterp_le (fun j ↦ by
      have hm := schellingCenteredDiscreteSol_mem_Icc hVk T hα.le hβ (hu₀ _) ht_pos.le j
      exact abs_le.mpr ⟨hm.1, hm.2⟩) x

/-- **Subdifferential mild accumulation (centered form)**: any limit `v_∞` of
`torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) ...)` along a strictly increasing
subsequence `φ` on all compact subsets of `(0, ∞) × 𝕋^d` with `v_∞ 0 = 2 u₀Lim - 1` is a global
mild solution of the limiting subdifferential PDE. -/
theorem isGlobalSubdiffMildSolution_of_subseq_schellingCenteredDiscreteSol {d : ℕ}
    {T α β δ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ : StrictMono φ)
    {v_inf : ℝ → UnitAddTorus (Fin d) → ℝ} (hv_zero : ∀ x, v_inf 0 x = 2 * u₀Lim x - 1)
    (hv_unif : ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
        torusMultilinearInterp
          (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) p.1) p.2)
      (Function.uncurry v_inf) atTop (Icc t₁ τ ×ˢ univ)) :
    IsGlobalSubdiffMildSolution T α β (fun y ↦ 2 * u₀Lim y - 1) v_inf := by
  have hV := eventually_nonempty_of_tendsto_card hK
  have hφ_top : Tendsto φ atTop atTop := strictMono_pnat_tendsto_atTop hφ
  set v₀ : UnitAddTorus (Fin d) → ℝ := fun y ↦ 2 * u₀Lim y - 1
  let wSeq (n : ℕ) := discreteForcingSeq V T α β u₀ (φ n)
  have hw_m (n : ℕ) : Measurable (Function.uncurry (wSeq n)) :=
    measurable_discreteForcingSeq V T α β u₀ (φ n)
  have hw_b : ∀ n, ∀ s ≥ 0, ∀ y, |wSeq n s y| ≤ 1 := fun n _ hs y ↦
    abs_discreteForcingSeq_le_one V T hα.le hβ hu₀ (φ n) hs y
  have hduh_unif : ∀ τ > 1, TendstoUniformlyOn (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq n) p.1 p.2)
      (Function.uncurry v_inf) atTop (Icc (1 / τ) τ ×ˢ univ) := fun τ hτ ↦ by
    have ht1 : 0 < 1 / τ := by positivity
    have ht1τ : 1 / τ ≤ τ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    exact (((tendstoUniformlyOn_torusDuhamel_discreteForcingSeq_sub hV T hα hβ ht1 ht1τ
      hu₀ hu₀_grad hu₀_init hφ_top).add (hv_unif ht1 ht1τ)).congr
        (Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only [Pi.add_apply, wSeq, v₀]; ring)
      ).congr_right fun _ _ ↦ by simp
  refine isGlobalSubdiffMildSolution_of_tendsto_approx_torusDuhamel (M_g := 1) hT hα
    hw_m hw_b hv_zero hduh_unif fun s hs y ε hε ↦ ?_
  have hpt : Tendsto (fun n ↦
      torusMultilinearInterp (schellingCenteredDiscreteSol (V (φ n)) T α β (u₀ (φ n)) s) y)
      atTop (𝓝 (v_inf s y)) :=
    (hv_unif hs le_rfl).tendsto_at (x := (s, y)) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
  obtain ⟨qLo, qHi, hqLo, hqHi, hsand⟩ := discreteForcingSandwich hV
    (tendsto_torusBoxRadius_div_of_isLogBoundedRadius hV_rad) T hα hβ hu₀ hu₀_grad hφ hs y hpt
  filter_upwards [hφ_top.eventually hV, hsand,
    eventually_schellingH_in_subdiff_envelope hT (hK.comp hφ_top) hqLo hqHi hε] with
    n hVn hsn henv
  simp only [wSeq, discreteForcingSeq, hVn, hs.le, and_self, ↓reduceIte]
  exact ⟨henv.1.trans hsn.1, hsn.2.trans henv.2⟩

/-- **Subdifferential mild accumulation (`[0, 1]`-density form)**: any compact-uniform accumulation
point `u_∞` of `torusMultilinearInterp (schellingDiscreteSol (V (φ n)) ...)` with
`u_∞ 0 = u₀Lim` satisfies `IsGlobalLimitDensityMildSolution T α β u₀Lim u_∞`. -/
theorem isGlobalLimitDensityMildSolution_of_subseq_schellingDiscreteSol {d : ℕ}
    {T α β δ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ : StrictMono φ)
    {u_inf : ℝ → UnitAddTorus (Fin d) → ℝ} (hu_zero : ∀ x, u_inf 0 x = u₀Lim x)
    (hu_unif : ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦
        torusMultilinearInterp (schellingDiscreteSol (V (φ n)) T α β (u₀ (φ n)) p.1) p.2)
      (Function.uncurry u_inf) atTop (Icc t₁ τ ×ˢ univ)) :
    IsGlobalLimitDensityMildSolution T α β u₀Lim u_inf := by
  intro τ hτ
  rw [isLimitDensityMildSolution_iff_isSubdiffMildSolution]
  exact isGlobalSubdiffMildSolution_of_subseq_schellingCenteredDiscreteSol hT hα hβ hV_rad hK
    hu₀ hu₀_grad hu₀_init hφ (fun x ↦ by rw [hu_zero x])
    (fun t₁ τ' ht₁ ht₁τ' ↦ tendstoUniformlyOn_schellingDiscreteSol_iff.mp (hu_unif ht₁ ht₁τ')) τ hτ

/-- **Centered subsequential discrete PDE convergence**: under `T ∈ [0, 1]`, `0 < α`, `0 ≤ β`,
`IsLogBoundedRadius δ V`, `(V N).card → ∞`, `u₀ N i ∈ [0, 1]`, `discreteGradSup (u₀ N) → 0`,
and `TendstoDiscreteInit u₀ u₀Lim`, every strictly increasing `φ : ℕ → ℕ+` has a further
subsequence `ψ : ℕ → ℕ` converging uniformly on `[t₁, τ] × 𝕋^d` (`0 < t₁ ≤ τ`) to a global mild
solution `v_∞` of the limiting subdifferential PDE. -/
theorem exists_subseq_isGlobalSubdiffMildSolution_schellingCenteredDiscreteSol {d : ℕ}
    {T α β δ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (v_inf : ℝ → UnitAddTorus (Fin d) → ℝ), StrictMono ψ ∧
      IsGlobalSubdiffMildSolution T α β (fun y ↦ 2 * u₀Lim y - 1) v_inf ∧
      (∀ x, v_inf 0 x = 2 * u₀Lim x - 1) ∧ (∀ t ≥ 0, ∀ x, |v_inf t x| ≤ 1) ∧
      ContinuousOn (Function.uncurry v_inf) (Ioi 0 ×ˢ univ) ∧
      ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
        (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦
          torusMultilinearInterp
            (schellingCenteredDiscreteSol (V (φ (ψ k))) T α β (u₀ (φ (ψ k))) p.1) p.2)
        (Function.uncurry v_inf) atTop (Icc t₁ τ ×ˢ univ) := by
  obtain ⟨ψ, v_inf, hψ, hv_zero, hv_bdd, hv_cont, hv_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_schellingCenteredDiscreteSol
      (eventually_nonempty_of_tendsto_card hK) T hα hβ hu₀ hu₀_grad hu₀_init hφ
  exact ⟨ψ, v_inf, hψ, isGlobalSubdiffMildSolution_of_subseq_schellingCenteredDiscreteSol
    hT hα hβ hV_rad hK hu₀ hu₀_grad hu₀_init (hφ.comp hψ) hv_zero hv_unif,
    hv_zero, hv_bdd, hv_cont, hv_unif⟩

/-- **`[0, 1]`-density subsequential discrete PDE convergence**: every strictly increasing
`φ : ℕ → ℕ+` admits a further subsequence `ψ : ℕ → ℕ` along which
`torusMultilinearInterp (schellingDiscreteSol (V (φ (ψ k))) ...)` converges uniformly on
`[t₁, τ] × 𝕋^d` for all `0 < t₁ ≤ τ` to a `[0, 1]`-valued global limiting mild density solution
`u_∞`. -/
theorem exists_subseq_isGlobalLimitDensityMildSolution_schellingDiscreteSol {d : ℕ}
    {T α β δ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {φ : ℕ → ℕ+} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (u_inf : ℝ → UnitAddTorus (Fin d) → ℝ), StrictMono ψ ∧
      IsGlobalLimitDensityMildSolution T α β u₀Lim u_inf ∧
      (∀ x, u_inf 0 x = u₀Lim x) ∧ (∀ t ≥ 0, ∀ x, u_inf t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry u_inf) (Ioi 0 ×ˢ univ) ∧
      ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
        (fun k (p : ℝ × UnitAddTorus (Fin d)) ↦
          torusMultilinearInterp
            (schellingDiscreteSol (V (φ (ψ k))) T α β (u₀ (φ (ψ k))) p.1) p.2)
        (Function.uncurry u_inf) atTop (Icc t₁ τ ×ˢ univ) := by
  obtain ⟨ψ, v_inf, hψ, hv_sol, hv_zero, hv_bdd, hv_cont, hv_unif⟩ :=
    exists_subseq_isGlobalSubdiffMildSolution_schellingCenteredDiscreteSol hT hα hβ hV_rad hK
      hu₀ hu₀_grad hu₀_init hφ
  set u_inf : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ (v_inf t x + 1) / 2
  have hv_eq : (fun t x ↦ 2 * u_inf t x - 1) = v_inf := by ext t x; dsimp [u_inf]; ring
  refine ⟨ψ, u_inf, hψ,
    (fun τ hτ ↦ by rw [isLimitDensityMildSolution_iff_isSubdiffMildSolution, hv_eq]
                   exact hv_sol τ hτ),
    (fun x ↦ by dsimp [u_inf]; rw [hv_zero x]; ring),
    (fun t ht x ↦ ⟨by dsimp [u_inf]; linarith [(abs_le.mp (hv_bdd t ht x)).1],
      by dsimp [u_inf]; linarith [(abs_le.mp (hv_bdd t ht x)).2]⟩),
    (((hv_cont.add (continuousOn_const (c := (1 : ℝ)))).div_const 2).congr fun _ _ ↦ rfl),
    (fun t₁ τ ht₁ ht₁τ ↦ tendstoUniformlyOn_schellingDiscreteSol_iff.mpr
      (by simpa [hv_eq] using hv_unif ht₁ ht₁τ))⟩

/-- **Full-sequence centered discrete PDE convergence under uniqueness**: whenever `v` is the
unique `IsSubdiffMildSolution T α β τ (2 u₀Lim - 1)` on `[0, τ]`, the full sequence
`torusMultilinearInterp (schellingCenteredDiscreteSol (V N) ...)` converges uniformly on
`[t₁, τ] × 𝕋^d` to `v` for every `0 < t₁ ≤ τ`. -/
theorem tendstoUniformlyOn_schellingCenteredDiscreteSol_of_unique {d : ℕ}
    {T α β δ t₁ τ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (huniq : ∀ {v' : ℝ → UnitAddTorus (Fin d) → ℝ},
      IsSubdiffMildSolution T α β τ (fun y ↦ 2 * u₀Lim y - 1) v' →
      ∀ t ∈ Icc 0 τ, ∀ x, v' t x = v t x) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      (Function.uncurry v) atTop (Icc t₁ τ ×ˢ univ) := by
  refine tendstoUniformlyOn_of_subseq_natPos fun φ hφ ↦ ?_
  obtain ⟨ψ, v_inf, hψ, hv_sol, -, -, -, hv_unif⟩ :=
    exists_subseq_isGlobalSubdiffMildSolution_schellingCenteredDiscreteSol hT hα hβ hV_rad hK
      hu₀ hu₀_grad hu₀_init hφ
  exact ⟨ψ, hψ, (hv_unif ht₁ ht₁τ).congr_right fun p hp ↦
    huniq (hv_sol τ (ht₁.trans_le ht₁τ)) p.1 ⟨ht₁.le.trans hp.1.1, hp.1.2⟩ p.2⟩

/-- **Full-sequence `[0, 1]`-density discrete PDE convergence under uniqueness**: whenever `u` is
the unique `IsLimitDensityMildSolution T α β τ u₀Lim` on `[0, τ]`, the full sequence
`torusMultilinearInterp (schellingDiscreteSol (V N) ...)` converges uniformly on
`[t₁, τ] × 𝕋^d` to `u` for every `0 < t₁ ≤ τ`. -/
theorem tendstoUniformlyOn_schellingDiscreteSol_of_unique {d : ℕ}
    {T α β δ t₁ τ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β) (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (huniq : ∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
      IsLimitDensityMildSolution T α β τ u₀Lim u' → ∀ t ∈ Icc 0 τ, ∀ x, u' t x = u t x) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      (Function.uncurry u) atTop (Icc t₁ τ ×ˢ univ) := by
  refine tendstoUniformlyOn_schellingDiscreteSol_iff (NSeq := id).mpr ?_
  refine tendstoUniformlyOn_schellingCenteredDiscreteSol_of_unique hT hα hβ ht₁ ht₁τ
    hV_rad hK hu₀ hu₀_grad hu₀_init fun {v'} hv' t ht x ↦ ?_
  have hu' : IsLimitDensityMildSolution T α β τ u₀Lim (fun s y ↦ (v' s y + 1) / 2) := by
    rw [isLimitDensityMildSolution_iff_isSubdiffMildSolution,
      show (fun s y ↦ 2 * ((v' s y + 1) / 2) - 1) = v' by ext s y; ring]
    exact hv'
  linarith [huniq hu' t ht x]

/-- Spatial uniform convergence at every fixed time `t ∈ [0, τ]` (including `t = 0` via
`TendstoDiscreteInit`) when `u` is the unique `IsLimitDensityMildSolution T α β τ u₀Lim` on
`[0, τ]`. -/
theorem tendstoUniformly_schellingDiscreteSol_of_unique {d : ℕ}
    {T α β δ τ t : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} (hu : IsLimitDensityMildSolution T α β τ u₀Lim u)
    (huniq : ∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
      IsLimitDensityMildSolution T α β τ u₀Lim u' → ∀ s ∈ Icc 0 τ, ∀ x, u' s x = u s x)
    (ht : t ∈ Icc 0 τ) :
    TendstoUniformly
      (fun N : ℕ+ ↦ torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) t))
      (u t) atTop := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [show (fun N : ℕ+ ↦ torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) 0)) =
        fun N : ℕ+ ↦ torusMultilinearInterp (u₀ N) from funext fun N ↦
          congrArg torusMultilinearInterp (funext (schellingDiscreteSol_zero (V N) T α β (u₀ N))),
      funext (hu.zero_eq ht.2)]
    exact (tendstoDiscreteInit_iff.mp hu₀_init).2
  · have hunif := tendstoUniformlyOn_schellingDiscreteSol_of_unique hT hα hβ ht_pos ht.2
      hV_rad hK hu₀ hu₀_grad hu₀_init huniq
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).mono fun N hN x ↦
      hN (t, x) ⟨⟨le_rfl, ht.2⟩, trivial⟩

/-- **`discreteProfileMeasure` test-function convergence under mild-solution uniqueness**:
for every `t ∈ [0, τ]` (including `t = 0`) and every `ϕ : C(UnitAddTorus (Fin d), ℝ)`,
`∫ x, ϕ x ∂discreteProfileMeasure (u^N(t))` converges to `∫ x, ϕ x * u t x`. -/
theorem tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_unique {d : ℕ}
    {T α β δ τ t : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ} (hu : IsLimitDensityMildSolution T α β τ u₀Lim u)
    (huniq : ∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
      IsLimitDensityMildSolution T α β τ u₀Lim u' → ∀ s ∈ Icc 0 τ, ∀ x, u' s x = u s x)
    (ht : t ∈ Icc 0 τ) (ϕ : C(UnitAddTorus (Fin d), ℝ)) :
    Tendsto (fun N : ℕ+ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure
      (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d), ϕ x * u t x)) := by
  have hV := eventually_nonempty_of_tendsto_card hK
  exact tendsto_integral_discreteProfileMeasure_eventually (M := 1)
    (hV.mono fun N hVn i ↦ (schellingDiscreteSol_mem_Icc_zero_one hVn T hα.le hβ (hu₀ N) ht.1 i).1)
    (hV.mono fun N hVn i ↦ (schellingDiscreteSol_mem_Icc_zero_one hVn T hα.le hβ (hu₀ N) ht.1 i).2)
    (tendstoUniformly_schellingDiscreteSol_of_unique hT hα hβ hV_rad hK hu₀ hu₀_grad hu₀_init
      hu huniq ht) ϕ.continuous

/-- **Finite-`K` companion (centered form)**: when `0 < K` and `(V N).card = K` eventually (rather
than `(V N).card → ∞`), `torusMultilinearInterp (v^N(t))` converges uniformly on `[t₁, τ] × 𝕋^d`
for every `0 < t₁ ≤ τ` to `schellingApproxSol K T α β (2 u₀Lim - 1)`. -/
theorem tendstoUniformlyOn_schellingCenteredDiscreteSol_of_card_eq {d : ℕ}
    {K : ℕ} (hK_pos : 0 < K) (T : ℝ) {α β δ t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ) {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hV_rad : IsLogBoundedRadius δ V) (hK_eq : ∀ᶠ N : ℕ+ in atTop, (V N).card = K)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingCenteredDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      (Function.uncurry (schellingApproxSol K T α β (fun y ↦ 2 * u₀Lim y - 1)))
      atTop (Icc t₁ τ ×ˢ univ) := by
  have hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty :=
    hK_eq.mono fun N hN ↦ Finset.card_pos.mp (hN ▸ hK_pos)
  set v₀ : UnitAddTorus (Fin d) → ℝ := fun y ↦ 2 * u₀Lim y - 1
  have hv₀_m : AEStronglyMeasurable v₀ := hu₀_init.centered.1.aestronglyMeasurable
  have hv₀_b : ∀ x, |v₀ x| ≤ 1 := fun x ↦ by
    have hm := hu₀_init.mem_Icc hu₀ x
    exact abs_le.mpr ⟨by dsimp [v₀]; linarith [hm.1], by dsimp [v₀]; linarith [hm.2]⟩
  refine tendstoUniformlyOn_of_subseq_natPos fun φ hφ ↦ ?_
  obtain ⟨ψ, v_inf, hψ, hv_zero, hv_bdd, hv_cont, hv_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_schellingCenteredDiscreteSol hV T hα hβ hu₀ hu₀_grad
      hu₀_init hφ
  set η : ℕ → ℕ+ := φ ∘ ψ
  have hη : StrictMono η := hφ.comp hψ
  have hη_top : Tendsto η atTop atTop := strictMono_pnat_tendsto_atTop hη
  have hsol : IsApproxMildSolution K T α β v₀ v_inf := by
    refine ⟨hv_cont, ⟨1, hv_bdd⟩, fun t ht x ↦ ?_⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · simpa using hv_zero x
    · let wSeq (m : ℕ) := discreteForcingSeq V T α β u₀ (η m)
      have hw_m (m : ℕ) : Measurable (Function.uncurry (wSeq m)) :=
        measurable_discreteForcingSeq V T α β u₀ (η m)
      have hw_b : ∀ m, ∀ s ∈ Icc 0 t, ∀ y, |wSeq m s y| ≤ 1 := fun m _ hs y ↦
        abs_discreteForcingSeq_le_one V T hα.le hβ hu₀ (η m) hs.1 y
      have hpt_lhs : Tendsto (fun m ↦ torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq m) t x)
          atTop (𝓝 (v_inf t x)) := by
        have h1 : Tendsto (fun m ↦
            torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq m) t x -
              torusMultilinearInterp
                (schellingCenteredDiscreteSol (V (η m)) T α β (u₀ (η m)) t) x) atTop (𝓝 0) :=
          (tendstoUniformlyOn_torusDuhamel_discreteForcingSeq_sub hV T hα hβ ht_pos le_rfl
            hu₀ hu₀_grad hu₀_init hη_top).tendsto_at (x := (t, x)) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
        have h2 : Tendsto (fun m ↦ torusMultilinearInterp
            (schellingCenteredDiscreteSol (V (η m)) T α β (u₀ (η m)) t) x)
            atTop (𝓝 (v_inf t x)) := by
          simpa only [η, Function.comp_apply, Function.uncurry] using
            (hv_unif ht_pos le_rfl).tendsto_at (x := (t, x)) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
        simpa only [sub_add_cancel, zero_add] using h1.add h2
      have hw_pt (s : ℝ) (hs : s ∈ Ioo 0 t) (y : UnitAddTorus (Fin d)) :
          Tendsto (fun m ↦ wSeq m s y) atTop (𝓝 (schellingH K T (v_inf s y))) := by
        have hpt_s : Tendsto (fun m ↦ torusMultilinearInterp
            (schellingCenteredDiscreteSol (V (η m)) T α β (u₀ (η m)) s) y)
            atTop (𝓝 (v_inf s y)) := by
          simpa only [η, Function.comp_apply, Function.uncurry] using
            (hv_unif hs.1 le_rfl).tendsto_at (x := (s, y)) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
        obtain ⟨qLo, qHi, hqLo, hqHi, hsand⟩ := discreteForcingSandwich hV
          (tendsto_torusBoxRadius_div_of_isLogBoundedRadius hV_rad) T hα hβ hu₀ hu₀_grad hη
          hs.1 y hpt_s
        have hcontH := continuous_schellingH hK_pos T
        have hlo_lim := ((hcontH.tendsto _).comp hqLo).congr'
          (f₂ := fun m ↦ schellingH (V (η m)).card T (qLo m))
          ((hη_top.eventually hK_eq).mono fun m hm ↦ by simp [hm])
        have hhi_lim := ((hcontH.tendsto _).comp hqHi).congr'
          (f₂ := fun m ↦ schellingH (V (η m)).card T (qHi m))
          ((hη_top.eventually hK_eq).mono fun m hm ↦ by simp [hm])
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
        · filter_upwards [hη_top.eventually hV, hsand] with m hVm hsm
          simp only [wSeq, discreteForcingSeq, hVm, hs.1.le, and_self, ↓reduceIte]; exact hsm.1
        · filter_upwards [hη_top.eventually hV, hsand] with m hVm hsm
          simp only [wSeq, discreteForcingSeq, hVm, hs.1.le, and_self, ↓reduceIte]; exact hsm.2
      set gLim : ℝ → UnitAddTorus (Fin d) → ℝ :=
        fun s y ↦ if 0 < s then schellingH K T (v_inf s y) else 0
      have hpt_rhs : Tendsto (fun m ↦ torusDuhamel (2 * β + 1) (4 * α) v₀ (wSeq m) t x)
          atTop (𝓝 (torusDuhamel (2 * β + 1) (4 * α) v₀ gLim t x)) := by
        simp_rw [torusDuhamel_def]; refine tendsto_const_nhds.add ?_
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
          (intervalIntegrable_const (μ := volume)) ?_
        · refine Filter.Eventually.of_forall fun m ↦ ?_; rw [uIoc_of_le ht_pos.le]
          exact (intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
            (by positivity) ht_pos.le (hw_m m) (hw_b m) x).1.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun m ↦ Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [uIoc_of_le ht_pos.le] at hs; rw [Real.norm_eq_abs]
          exact (abs_torusDampedSemigroup_le (lam := 2 * β + 1) (γ := 4 * α) (by positivity)
            (sub_nonneg.mpr hs.2) (hw_b m s ⟨hs.1.le, hs.2⟩) x).trans
            (by simpa only [mul_one, one_mul] using Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) t)] with s hst hs
          rw [uIoc_of_le ht_pos.le] at hs
          have hs_oo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
          have hts : 0 < t - s := sub_pos.mpr hs_oo.2
          simp_rw [torusDampedSemigroup_pos hts, gLim,
            ite_eq_left_iff.mpr fun h ↦ absurd hs_oo.1 h]
          refine Tendsto.const_mul _ ?_
          have hK_c : Continuous (fun y : UnitAddTorus (Fin d) ↦
              UnitAddTorus.torusHeatKernel d ((4 * α) * (t - s) / 2) (x - y)) :=
            (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
              (continuous_const.sub continuous_id)
          have hK_int := integrable_of_cont_torus hK_c
          exact tendsto_integral_of_dominated_convergence
            (fun y ↦ UnitAddTorus.torusHeatKernel d ((4 * α) * (t - s) / 2) (x - y))
            (fun m ↦ hK_int.aestronglyMeasurable.mul
              ((hw_m m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            hK_int
            (fun m ↦ ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (UnitAddTorus.torusHeatKernel_pos (by positivity) _)]
              exact mul_le_of_le_one_right (UnitAddTorus.torusHeatKernel_pos (by positivity) _).le
                (hw_b m s ⟨hs_oo.1.le, hs_oo.2.le⟩ y))
            (ae_of_all _ fun y ↦ (hw_pt s hs_oo y).const_mul _)
      exact (tendsto_nhds_unique hpt_lhs hpt_rhs).trans
        (torusDuhamel_congr_pos ht_pos.le (fun s hs _ _ ↦ by simp [gLim, hs]) x)
  exact ⟨ψ, hψ, (hv_unif ht₁ ht₁τ).congr_right fun p hp ↦
    eq_schellingApproxSol_of_isApproxMildSolution hK_pos T hα (by linarith) hv₀_m hv₀_b
      hsol (ht₁.le.trans hp.1.1) p.2⟩

/-- **Finite-`K` companion (`[0, 1]`-density form)**: when `0 < K` and `(V N).card = K` eventually,
`torusMultilinearInterp (schellingDiscreteSol (V N) ...)` converges uniformly on `[t₁, τ] × 𝕋^d`
for every `0 < t₁ ≤ τ` to `schellingApproxDensitySol K T α β u₀Lim`. -/
theorem tendstoUniformlyOn_schellingDiscreteSol_of_card_eq {d : ℕ}
    {K : ℕ} (hK_pos : 0 < K) (T : ℝ) {α β δ t₁ τ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ht₁ : 0 < t₁) (ht₁τ : t₁ ≤ τ) {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hV_rad : IsLogBoundedRadius δ V) (hK_eq : ∀ᶠ N : ℕ+ in atTop, (V N).card = K)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    TendstoUniformlyOn (fun (N : ℕ+) (p : ℝ × UnitAddTorus (Fin d)) ↦
      torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) p.1) p.2)
      (Function.uncurry (schellingApproxDensitySol K T α β u₀Lim)) atTop (Icc t₁ τ ×ˢ univ) := by
  refine tendstoUniformlyOn_schellingDiscreteSol_iff (NSeq := id).mpr ?_
  have heq : (Function.uncurry fun t x ↦ 2 * schellingApproxDensitySol K T α β u₀Lim t x - 1) =
      Function.uncurry (schellingApproxSol K T α β (fun y ↦ 2 * u₀Lim y - 1)) := by
    ext ⟨t, x⟩; exact two_mul_schellingApproxDensitySol_sub_one K T α β u₀Lim t x
  rw [heq]; exact tendstoUniformlyOn_schellingCenteredDiscreteSol_of_card_eq hK_pos T hα hβ
    ht₁ ht₁τ hV_rad hK_eq hu₀ hu₀_grad hu₀_init

/-- **Finite-`K` `discreteProfileMeasure` pairing convergence**: when `0 < K` and `(V N).card = K`
eventually, for every `t ≥ 0` and `ϕ : C(UnitAddTorus (Fin d), ℝ)`,
`∫ x, ϕ x ∂discreteProfileMeasure (u^N(t))` converges to
`∫ x, ϕ x * schellingApproxDensitySol K T α β u₀Lim t x`. -/
theorem tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_card_eq {d : ℕ}
    {K : ℕ} (hK_pos : 0 < K) (T : ℝ) {α β δ t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_rad : IsLogBoundedRadius δ V)
    (hK_eq : ∀ᶠ N : ℕ+ in atTop, (V N).card = K)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀ : ∀ (N : ℕ+) i, u₀ N i ∈ Icc 0 1)
    (hu₀_grad : Tendsto (fun N : ℕ+ ↦ discreteGradSup (u₀ N)) atTop (𝓝 0))
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) (ϕ : C(UnitAddTorus (Fin d), ℝ)) :
    Tendsto (fun N : ℕ+ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure
      (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d),
        ϕ x * schellingApproxDensitySol K T α β u₀Lim t x)) := by
  have hV : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty :=
    hK_eq.mono fun N hN ↦ Finset.card_pos.mp (hN ▸ hK_pos)
  have hunif : TendstoUniformly
      (fun N : ℕ+ ↦ torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) t))
      (schellingApproxDensitySol K T α β u₀Lim t) atTop := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [show (fun N : ℕ+ ↦ torusMultilinearInterp (schellingDiscreteSol (V N) T α β (u₀ N) 0)) =
          fun N : ℕ+ ↦ torusMultilinearInterp (u₀ N) from funext fun N ↦
            congrArg torusMultilinearInterp
              (funext (schellingDiscreteSol_zero (V N) T α β (u₀ N))),
        funext (schellingApproxDensitySol_zero K T α β u₀Lim)]
      exact (tendstoDiscreteInit_iff.mp hu₀_init).2
    · have h := tendstoUniformlyOn_schellingDiscreteSol_of_card_eq hK_pos T hα hβ ht_pos le_rfl
        hV_rad hK_eq hu₀ hu₀_grad hu₀_init
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      exact (Metric.tendstoUniformlyOn_iff.mp h ε hε).mono fun N hN x ↦
        hN (t, x) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
  exact tendsto_integral_discreteProfileMeasure_eventually (M := 1)
    (hV.mono fun N hVn i ↦ (schellingDiscreteSol_mem_Icc_zero_one hVn T hα.le hβ (hu₀ N) ht i).1)
    (hV.mono fun N hVn i ↦ (schellingDiscreteSol_mem_Icc_zero_one hVn T hα.le hβ (hu₀ N) ht i).2)
    hunif ϕ.continuous

/-- **Joint non-vacuity witness in `d = 1` for discrete PDE convergence**: constructs
`V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N)` and spatially inhomogeneous initial data `(u₀, u₀Lim)`
satisfying `V 1 = ∅`, `∀ N, IsNegHalfLine (V N)`, `∀ N, 0 ∉ V N`, `IsLogBoundedRadius 1 V`,
`(V N).card → ∞`, `HasUniformDensityMargin (1 / 4) u₀`, `HasUniformDiscreteGradBound 1 u₀`,
`TendstoDiscreteInit u₀ u₀Lim`, nonconstant `u₀Lim`, and subsequential convergence to
`IsGlobalLimitDensityMildSolution (1 / 2) 1 1 u₀Lim`. -/
theorem discreteConvergence_witness_dim1 :
    ∃ (V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N)) (u₀ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ)
      (u₀Lim : UnitAddTorus (Fin 1) → ℝ) (φ : ℕ → ℕ+) (u_inf : ℝ → UnitAddTorus (Fin 1) → ℝ),
      V 1 = ∅ ∧ (∀ N : ℕ+, IsNegHalfLine (V N)) ∧ (∀ N : ℕ+, (0 : Fin 1 → ZMod N) ∉ V N) ∧
      IsLogBoundedRadius 1 V ∧ Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop ∧
      HasUniformDensityMargin (1 / 4) u₀ ∧ HasUniformDiscreteGradBound 1 u₀ ∧
      TendstoDiscreteInit u₀ u₀Lim ∧ u₀Lim 0 ≠ u₀Lim (torusEmbed (N := 2) (fun _ ↦ 1)) ∧
      StrictMono φ ∧ IsGlobalLimitDensityMildSolution (1 / 2) 1 1 u₀Lim u_inf ∧
      ∀ ⦃t₁ τ : ℝ⦄, 0 < t₁ → t₁ ≤ τ → TendstoUniformlyOn
        (fun k (p : ℝ × UnitAddTorus (Fin 1)) ↦
          torusMultilinearInterp
            (schellingDiscreteSol (V (φ k)) (1 / 2) 1 1 (u₀ (φ k)) p.1) p.2)
        (Function.uncurry u_inf) atTop (Icc t₁ τ ×ˢ univ) := by
  let L : ℕ+ → ℕ := fun N ↦ min (((N : ℕ) - 1) / 2) ⌊Real.log (N : ℝ)⌋₊
  let V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N) := fun N ↦
    (Finset.Icc 1 (L N)).image fun r : ℕ ↦ fun _ : Fin 1 ↦ -(r : ZMod N)
  have hvalMin (N : ℕ+) {r : ℕ} (hr : r ∈ Finset.Icc 1 (L N)) :
      ((-(r : ZMod N)).valMinAbs : ℤ) = -(r : ℤ) := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrL : r ≤ ((N : ℕ) - 1) / 2 := (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)
    have h2r : 2 * r < (N : ℕ) := by have := N.pos; omega
    have hval : ((r : ZMod N)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.valMinAbs_neg_of_ne_half (by rw [hval]; omega), ZMod.valMinAbs_def_pos, hval,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r ≤ (N : ℕ) / 2) h]
  have hL1 : L 1 = 0 := Nat.eq_zero_of_le_zero ((min_le_left _ _).trans (by decide))
  have hV1 : V 1 = ∅ := Finset.eq_empty_of_forall_notMem fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, hr, -⟩; simp [hL1] at hr
  have hneg : ∀ N : ℕ+, IsNegHalfLine (V N) := fun N s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; dsimp only; rw [hvalMin N hr]
    exact neg_neg_of_pos (Int.natCast_pos.mpr (Finset.mem_Icc.mp hr).1)
  have h0not : ∀ N : ℕ+, (0 : Fin 1 → ZMod N) ∉ V N :=
    fun N ↦ zero_notMem_of_isNegHalfLine (hneg N)
  have hrad : IsLogBoundedRadius 1 V := by
    refine ⟨zero_lt_one, fun N ↦ ?_⟩
    have hbox : torusBoxRadius (V N) ≤ ⌊Real.log (N : ℝ)⌋₊ := Finset.sup_le fun s hs ↦
      Finset.sup_le fun k _ ↦ by
        fin_cases k; rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
        dsimp only; rw [hvalMin N hr, Int.natAbs_neg, Int.natAbs_natCast]
        exact (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
    exact (Nat.cast_le.mpr hbox).trans ((Nat.floor_le
      (Real.log_nonneg (Nat.one_le_cast.mpr N.pos))).trans_eq (by simp))
  have hcard_eq (N : ℕ+) : (V N).card = L N := by
    dsimp only [V]; rw [Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h0 : (-(r₁ : ZMod N)) = -(r₂ : ZMod N) := congrFun heq 0
      have hv : (-(r₁ : ℤ)) = -(r₂ : ℤ) := by rw [← hvalMin N hr₁, ← hvalMin N hr₂, h0]
      omega, Nat.card_Icc]; omega
  have hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop := by
    simp_rw [hcard_eq]; refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (b : ℝ))
    refine eventually_atTop.mpr ⟨⟨max (2 * b + 1) (M + 1), by positivity⟩, fun N hN ↦ ?_⟩
    have hN1 : 2 * b + 1 ≤ (N : ℕ) := (le_max_left _ _).trans hN
    have hNM : M + 1 ≤ (N : ℕ) := (le_max_right _ _).trans hN
    refine le_min (by omega) (Nat.le_floor ((Real.le_log_iff_exp_le
      (Nat.cast_pos.mpr N.pos)).mpr (hM.le.trans (by exact_mod_cast (Nat.lt_of_succ_le hNM).le))))
  have h21 : (2 : ℕ) ≠ 1 := by decide
  let u₀Lim : UnitAddTorus (Fin 1) → ℝ :=
    fun x ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * circleHatWeight 2 0 (x 0)
  have hu₀Lim_cont : Continuous u₀Lim := continuous_const.add
    (continuous_const.mul ((continuous_circleHatWeight 2 0).comp (continuous_apply 0)))
  let u₀ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ := fun N i ↦ u₀Lim (torusEmbed i)
  have hhat_le1 (z : UnitAddCircle) : circleHatWeight 2 0 z ≤ 1 := by
    rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (h21 h).elim]
    exact max_le zero_le_one (sub_le_self 1 (by positivity))
  have hmargin : HasUniformDensityMargin (1 / 4) u₀ := ⟨by norm_num, fun N i ↦
    ⟨by dsimp only [u₀, u₀Lim]; linarith [circleHatWeight_nonneg 2 0 (torusEmbed i 0)],
     by dsimp only [u₀, u₀Lim]; linarith [hhat_le1 (torusEmbed i 0)]⟩⟩
  have hgrad : HasUniformDiscreteGradBound 1 u₀ := by
    refine ⟨zero_lt_one, fun N ↦ (discreteGradSup_le_iff (by positivity)).mpr fun i k ↦ ?_⟩
    fin_cases k
    have hhat_lip (z₁ z₂ : UnitAddCircle) :
        |circleHatWeight 2 0 z₁ - circleHatWeight 2 0 z₂| ≤ 2 * dist z₁ z₂ := by
      have hm (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
        rcases le_total 0 a <;> rcases le_total 0 b <;>
          simp only [max_eq_left, max_eq_right, *, abs_le] <;>
          constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      rw [circleHatWeight_def, circleHatWeight_def,
        ite_eq_right_iff.mpr fun h ↦ (h21 h).elim, ite_eq_right_iff.mpr fun h ↦ (h21 h).elim,
        map_zero, Nat.cast_ofNat]
      refine (hm _ _).trans ?_
      rw [show (1 - 2 * dist z₁ 0) - (1 - 2 * dist z₂ 0) = 2 * (dist z₂ 0 - dist z₁ 0) by ring,
        abs_mul, abs_of_pos two_pos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le z₁ z₂ 0) zero_le_two
    have hu_diff : |u₀ N (i + Pi.single 0 1) - u₀ N i| ≤
        dist (torusEmbed (Pi.single 0 (1 : ZMod N) : Fin 1 → ZMod N)) 0 := by
      dsimp only [u₀, u₀Lim]
      rw [show (1 / 4 + 1 / 2 * circleHatWeight 2 0 (torusEmbed (i + Pi.single 0 1) 0)) -
          (1 / 4 + 1 / 2 * circleHatWeight 2 0 (torusEmbed i 0)) =
          (1 / 2) * (circleHatWeight 2 0 (torusEmbed (i + Pi.single 0 1) 0) -
            circleHatWeight 2 0 (torusEmbed i 0)) by ring, abs_mul, abs_of_pos (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (hhat_lip _ _) (by norm_num)).trans ?_
      have hd_eq : dist (torusEmbed (i + Pi.single 0 1) 0) (torusEmbed i 0) =
          dist (torusEmbed (Pi.single 0 (1 : ZMod N) : Fin 1 → ZMod N) 0) 0 := by
        rw [torusEmbed_add, Pi.add_apply, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, hd_eq]
      exact dist_le_pi_dist (torusEmbed (Pi.single 0 (1 : ZMod N) : Fin 1 → ZMod N)) 0 0
    refine hu_diff.trans ?_
    have hb := dist_torusEmbed_zero_le_torusBoxRadius
      (V := ({Pi.single 0 (1 : ZMod N)} : Finset (Fin 1 → ZMod N))) (Finset.mem_singleton_self _)
    refine hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hval1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
      have hNp : 0 < (N : ℕ) := N.pos
      by_cases hN2 : (N : ℕ) < 2
      · have hN1 : N = 1 := Subtype.ext (by omega : (N : ℕ) = 1)
        subst hN1; decide
      · have : Fact (1 < (N : ℕ)) := ⟨by omega⟩
        rw [ZMod.valMinAbs_def_pos, ZMod.val_one,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ (N : ℕ) / 2) h]
        norm_num
    exact_mod_cast (Finset.sup_le fun _ hs ↦ Finset.sup_le fun l _ ↦ by
      rw [Finset.mem_singleton.mp hs]; fin_cases l; simpa using hval1)
  have hinit : TendstoDiscreteInit u₀ u₀Lim :=
    tendstoDiscreteInit_torusEmbed_of_continuous hu₀Lim_cont
  have hnonconst : u₀Lim 0 ≠ u₀Lim (torusEmbed (N := 2) (fun _ ↦ 1)) := by
    have h0 : circleHatWeight 2 0 0 = 1 := by
      rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (h21 h).elim, map_zero]; simp
    have h1 : circleHatWeight 2 0 (ZMod.toAddCircle (1 : ZMod 2)) = 0 := by
      rw [circleHatWeight_def, ite_eq_right_iff.mpr fun h ↦ (h21 h).elim, map_zero, Nat.cast_ofNat,
        show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.toAddCircle_intCast 1,
        dist_zero_right, UnitAddCircle.norm_eq]
      have hr : round ((1 : ℝ) / 2) = 1 := by norm_num [round_eq]
      rw [show ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num, hr]; norm_num
    intro heq; dsimp only [u₀Lim, Pi.zero_apply, torusEmbed_apply] at heq
    rw [h0, h1] at heq; norm_num at heq
  let φ₀ : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hφ₀ : StrictMono φ₀ := fun a b hab ↦ Nat.succ_lt_succ hab
  obtain ⟨ψ, u_inf, hψ, hu_sol, -, -, -, hu_unif⟩ :=
    exists_subseq_isGlobalLimitDensityMildSolution_schellingDiscreteSol (T := 1 / 2)
      ⟨by norm_num, by norm_num⟩ zero_lt_one zero_le_one hrad hK
      (fun N i ↦ ⟨by linarith [(hmargin.2 N i).1], by linarith [(hmargin.2 N i).2]⟩)
      hgrad.tendsto_discreteGradSup hinit hφ₀
  exact ⟨V, u₀, u₀Lim, φ₀ ∘ ψ, u_inf, hV1, hneg, h0not, hrad, hK, hmargin, hgrad, hinit,
    hnonconst, hφ₀.comp hψ, hu_sol, hu_unif⟩

end DiscretePDELimitTheorem

end Papers.arxiv_2302_09866
