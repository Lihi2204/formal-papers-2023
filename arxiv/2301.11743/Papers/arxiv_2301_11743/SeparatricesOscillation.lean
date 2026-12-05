module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Pellhammer, "Oscillating Shock
   Profiles in Relativistic Fluid Dynamics", arXiv:2301.11743, https://arxiv.org/abs/2301.11743v1,
   DOI: https://doi.org/10.1007/978-3-031-55260-1_26. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarSpiral.Oscillation
public import Papers.arxiv_2301_11743.ShockEquilibria
public import Papers.arxiv_2301_11743.LinearizationDiscriminant

/-!
# Separatrices in Parameter Space and Universal Shock-Profile Oscillation (Theorems 1 & 2)

This module formalizes Theorem 2 (lines 387–422; Figure 1 , `\eqref{limits}`)
and Main Theorem 1 (, lines 138–140) of Valentin Pellhammer, *Oscillating Shock
Profiles in Relativistic Fluid Dynamics* (`arXiv:2301.11743v1`, `OscillatingShocks.tex`):

1. **Order-reversing bijection $V_+ : (3/4, 1) \simeq (1/8, 1/2)$ (`qTildeOfVPlusSq`)**:
   Constructs the explicit rational inverse $V_+^{-1}(z) = \frac{(4z + 1)^2}{16 z (z + 1)}$ of
   $\tilde{q} \mapsto v_+^2(\tilde{q})$ and proves strict anti-monotonicity and mutual
   inversion on $(3/4, 1)$ and $(1/8, 1/2)$.
2. **Separatrix curves $\tilde{q}_1, \tilde{q}_2$ and open decomposition $\Omega =
   \Omega_{\mathrm{node}} \sqcup \Omega_{\mathrm{focus}} \sqcup (Q_1 \cup Q_2)$ (Theorem 2,
   lines 387–422; Figure 1 , `\eqref{limits}`)**:
   Defines $\tilde{q}_1(\varepsilon) = V_+^{-1}(w_3(\varepsilon))$ on $(0, 1]$ and
   $\tilde{q}_2(\varepsilon) = V_+^{-1}(w_2(\varepsilon))$ on $(0, \hat{\varepsilon})$, proves
   $\tilde{q}_1(\varepsilon) < \tilde{q}_2(\varepsilon)$ on $(0, \hat{\varepsilon})$, establishes
   the boundary limits $\tilde{q}_1(1) = 49/64$, $\lim_{\varepsilon \to \hat{\varepsilon}^-}
   \tilde{q}_2(\varepsilon) = 1$, and $\lim_{\varepsilon \to 0^+} \tilde{q}_1(\varepsilon) =
   \lim_{\varepsilon \to 0^+} \tilde{q}_2(\varepsilon) = 3/4$ (`\eqref{limits}`), proves the
   discriminant and complex-eigenvalue characterizations of $\Omega_{\mathrm{focus}}$,
   $\Omega_{\mathrm{node}}$, and $Q_1 \cup Q_2$, and witnesses non-vacuity of all five parameter
   regions (`parameterRegions_nonempty`).
3. **Universal oscillation of sharply causal Lax-shock profiles (Main Theorem 1 /
   )**:
   Proves that for every sharply causal triple $(\eta, \mu, \nu)$ (`IsSharplyCausalBDN`), there
   exists a non-empty open interval $I \subseteq (3/4, 1)$ of standing Lax-shock parameters such
   that for every $\tilde{q} \in I$, either no dissipative shock profile connects
   $\psi_-(\tilde{q})$ to $\psi_+(\tilde{q})$, or any such profile fails to be componentwise
   monotone in every differentiable coordinate system around $\psi_+(\tilde{q})$, both in the
   planar ODE variable and in the unscaled 4D spatial coordinate $z$.

## Main declarations

* `qTildeOfVPlusSq`, `qTildeOfVPlusSq_mem_Ioo`, `qTildeOfVPlusSq_strictAntiOn`,
  `qTildeOfVPlusSq_vPlusSq`, `vPlusSq_qTildeOfVPlusSq`, `vPlusSq_strictAntiOn`.
* `paramDomain`, `sepCurve1`, `sepCurve2`, `sepCurve1_lt_sepCurve2`, `sepCurve1_one`,
  `tendsto_sepCurve2_epsHat`, `tendsto_sepCurve1_zero`, `tendsto_sepCurve2_zero`.
* `sepGraph1`, `sepGraph2`, `omegaFocus`, `omegaNode1`, `omegaNode2`, `omegaNode`,
  `disjoint_sepGraph1_sepGraph2`, `disjoint_omegaNode1_omegaNode2`,
  `classification_psiPlus_node_focus`, `parameterRegions_nonempty`.
* `IsPlanarShockProfile`, `isDissipativeShockProfile4_to_planar`,
  `planar_shock_profile_oscillates_of_omegaFocus`, `main_oscillating_shock_profiles`,
  `main_oscillating_shock_profiles_witnesses`.

## Source correspondence

* `OscillatingShocks.tex`:
  - Section 3, Theorem 2 (lines 387–422; Figure 1 , `\eqref{limits}`):
    `qTildeOfVPlusSq`, `sepCurve1`, `sepCurve2`, `omegaFocus`, `omegaNode`,
    `classification_psiPlus_node_focus`, `parameterRegions_nonempty`.
  - Section 1, Theorem 1 (, lines 138–140): `IsPlanarShockProfile`,
    `planar_shock_profile_oscillates_of_omegaFocus`, `main_oscillating_shock_profiles`,
    `main_oscillating_shock_profiles_witnesses`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2301_11743

/-! ### 1. Explicit Inverse and Strict Anti-Monotonicity of $V_+ : (3/4, 1) \to (1/8, 1/2)$ -/

section VelocityBijection

/-- Explicit inverse $V_+^{-1}(z) = \frac{(4z + 1)^2}{16 z (z + 1)}$ mapping $(1/8, 1/2)$ onto
$(3/4, 1)$ (line 407). -/
def qTildeOfVPlusSq (z : ℝ) : ℝ :=
  (4 * z + 1) ^ 2 / (16 * z * (z + 1))

/-- Definitional unfolding of `qTildeOfVPlusSq`. -/
theorem qTildeOfVPlusSq_def (z : ℝ) :
    qTildeOfVPlusSq z = (4 * z + 1) ^ 2 / (16 * z * (z + 1)) := rfl

/-- $V_+^{-1}$ maps $(1/8, 1/2)$ into $(3/4, 1)$. -/
theorem qTildeOfVPlusSq_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    qTildeOfVPlusSq z ∈ Ioo (3 / 4 : ℝ) 1 := by
  rcases hz with ⟨hz_lo, hz_hi⟩
  have hden_pos : 0 < 16 * z * (z + 1) := by positivity
  rw [qTildeOfVPlusSq_def, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    have hsq : 0 < (2 * z - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith
  · rw [div_lt_one hden_pos]
    linarith

/-- Strict anti-monotonicity of $V_+^{-1}$ on $(1/8, 1/2)$ (line 407). -/
theorem qTildeOfVPlusSq_strictAntiOn : StrictAntiOn qTildeOfVPlusSq (Ioo (1 / 8 : ℝ) (1 / 2)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hz1_pos : 0 < z₁ := by linarith [hz₁.1]
  have hz2_pos : 0 < z₂ := by linarith [hz₂.1]
  have hd1 : 0 < 16 * z₁ * (z₁ + 1) := by positivity
  have hd2 : 0 < 16 * z₂ * (z₂ + 1) := by positivity
  rw [qTildeOfVPlusSq_def, qTildeOfVPlusSq_def, div_lt_div_iff₀ hd2 hd1]
  have hpos_factor : 0 < 1 + z₁ + z₂ - 8 * z₁ * z₂ := by
    nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
  have hdiff :
      (4 * z₁ + 1) ^ 2 * (16 * z₂ * (z₂ + 1)) - (4 * z₂ + 1) ^ 2 * (16 * z₁ * (z₁ + 1)) =
        16 * (z₂ - z₁) * (1 + z₁ + z₂ - 8 * z₁ * z₂) := by ring
  have hsub : 0 < z₂ - z₁ := sub_pos.mpr hlt
  have hprod : 0 < 16 * (z₂ - z₁) * (1 + z₁ + z₂ - 8 * z₁ * z₂) := by positivity
  linarith

/-- Left inverse identity $V_+^{-1}(v_+^2(\tilde{q})) = \tilde{q}$ for
$\tilde{q} \in (3/4, 1)$. -/
theorem qTildeOfVPlusSq_vPlusSq {qtilde : ℝ} (hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1) :
    qTildeOfVPlusSq (vPlusSq qtilde) = qtilde := by
  have hz_pos : 0 < vPlusSq qtilde := vPlusSq_pos hq
  have hden : 16 * vPlusSq qtilde * (vPlusSq qtilde + 1) ≠ 0 := by positivity
  have hquad := vPlusSq_quad_eq hq
  rw [qTildeOfVPlusSq_def, div_eq_iff hden]
  linarith

/-- Right inverse identity $v_+^2(V_+^{-1}(z)) = z$ for $z \in (1/8, 1/2)$. -/
theorem vPlusSq_qTildeOfVPlusSq {z : ℝ} (hz : z ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    vPlusSq (qTildeOfVPlusSq z) = z := by
  have hq : qTildeOfVPlusSq z ∈ Ioo (3 / 4 : ℝ) 1 := qTildeOfVPlusSq_mem_Ioo hz
  have hw : vPlusSq (qTildeOfVPlusSq z) ∈ Ioo (1 / 8 : ℝ) (1 / 2) := vPlusSq_mem_Ioo hq
  exact qTildeOfVPlusSq_strictAntiOn.injOn hw hz (qTildeOfVPlusSq_vPlusSq hq)

/-- Strict anti-monotonicity of $V_+ : \tilde{q} \mapsto v_+^2(\tilde{q})$ on $(3/4, 1)$
(line 407). -/
theorem vPlusSq_strictAntiOn : StrictAntiOn vPlusSq (Ioo (3 / 4 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hz₁ := vPlusSq_mem_Ioo hq₁
  have hz₂ := vPlusSq_mem_Ioo hq₂
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hq_eq : q₁ = q₂ := by
      rw [← qTildeOfVPlusSq_vPlusSq hq₁, ← qTildeOfVPlusSq_vPlusSq hq₂, heq]
    linarith
  · have hq_gt : qTildeOfVPlusSq (vPlusSq q₂) < qTildeOfVPlusSq (vPlusSq q₁) :=
      qTildeOfVPlusSq_strictAntiOn hz₁ hz₂ hgt
    rw [qTildeOfVPlusSq_vPlusSq hq₁, qTildeOfVPlusSq_vPlusSq hq₂] at hq_gt
    linarith

/-- Order-reversing equivalence $v_+^2(\tilde{q}) < z \iff V_+^{-1}(z) < \tilde{q}$ for
$\tilde{q} \in (3/4, 1)$ and $z \in (1/8, 1/2)$. -/
theorem vPlusSq_lt_iff {qtilde z : ℝ} (hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1)
    (hz : z ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    vPlusSq qtilde < z ↔ qTildeOfVPlusSq z < qtilde := by
  constructor
  · intro hlt
    have h := qTildeOfVPlusSq_strictAntiOn (vPlusSq_mem_Ioo hq) hz hlt
    rwa [qTildeOfVPlusSq_vPlusSq hq] at h
  · intro hlt
    have h := vPlusSq_strictAntiOn (qTildeOfVPlusSq_mem_Ioo hz) hq hlt
    rwa [vPlusSq_qTildeOfVPlusSq hz] at h

/-- Order-reversing equivalence $z < v_+^2(\tilde{q}) \iff \tilde{q} < V_+^{-1}(z)$ for
$\tilde{q} \in (3/4, 1)$ and $z \in (1/8, 1/2)$. -/
theorem lt_vPlusSq_iff {qtilde z : ℝ} (hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1)
    (hz : z ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    z < vPlusSq qtilde ↔ qtilde < qTildeOfVPlusSq z := by
  constructor
  · intro hlt
    have h := qTildeOfVPlusSq_strictAntiOn hz (vPlusSq_mem_Ioo hq) hlt
    rwa [qTildeOfVPlusSq_vPlusSq hq] at h
  · intro hlt
    have h := vPlusSq_strictAntiOn hq (qTildeOfVPlusSq_mem_Ioo hz) hlt
    rwa [vPlusSq_qTildeOfVPlusSq hz] at h

/-- Continuity of $V_+^{-1}$ away from $z \in \{0, -1\}$. -/
theorem continuousAt_qTildeOfVPlusSq {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    ContinuousAt qTildeOfVPlusSq z := by
  unfold qTildeOfVPlusSq
  have hden : 16 * z * (z + 1) ≠ 0 := by
    have hz1' : z + 1 ≠ 0 := by intro h; exact hz1 (by linarith)
    positivity
  fun_prop (disch := assumption)

/-- Endpoint evaluation $V_+^{-1}(1/3) = 49/64$. -/
theorem qTildeOfVPlusSq_one_third : qTildeOfVPlusSq (1 / 3) = 49 / 64 := by
  norm_num [qTildeOfVPlusSq_def]

/-- Endpoint evaluation $V_+^{-1}(1/8) = 1$. -/
theorem qTildeOfVPlusSq_one_eighth : qTildeOfVPlusSq (1 / 8) = 1 := by
  norm_num [qTildeOfVPlusSq_def]

/-- Endpoint evaluation $V_+^{-1}(1/2) = 3/4$. -/
theorem qTildeOfVPlusSq_half : qTildeOfVPlusSq (1 / 2) = 3 / 4 := by
  norm_num [qTildeOfVPlusSq_def]

end VelocityBijection

/-! ### 2. Separatrix Curves $\tilde{q}_1, \tilde{q}_2$ and Parameter-Space Decomposition
(Theorem 2) -/

section ParameterDecomposition

/-- Sharply causal Lax-shock parameter space $\Omega = (0, 1] \times (3/4, 1)$ (line 279). -/
def paramDomain : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioo (3 / 4 : ℝ) 1}

/-- Lower separatrix curve $\tilde{q}_1(\varepsilon) = (V_+^{-1} \circ w_3)(\varepsilon)$ for
$\varepsilon \in (0, 1]$ (line 410). -/
def sepCurve1 (ε : ℝ) : ℝ :=
  qTildeOfVPlusSq (rootW3 ε)

/-- Upper separatrix curve $\tilde{q}_2(\varepsilon) = (V_+^{-1} \circ w_2)(\varepsilon)$ for
$\varepsilon \in (0, \hat{\varepsilon})$ (line 411). -/
def sepCurve2 (ε : ℝ) : ℝ :=
  qTildeOfVPlusSq (rootW2 ε)

/-- Definitional unfolding of `sepCurve1`. -/
theorem sepCurve1_def (ε : ℝ) : sepCurve1 ε = qTildeOfVPlusSq (rootW3 ε) := rfl

/-- Definitional unfolding of `sepCurve2`. -/
theorem sepCurve2_def (ε : ℝ) : sepCurve2 ε = qTildeOfVPlusSq (rootW2 ε) := rfl

private lemma rootW3_mem_Ioo_eighth_half {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    rootW3 ε ∈ Ioo (1 / 8 : ℝ) (1 / 2) := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
  · rw [rootW3_one]; constructor <;> norm_num
  · have hm := rootW3_mem_Ioo ⟨hε.1, hε_lt⟩
    exact ⟨by linarith [hm.1], hm.2⟩

/-- $\tilde{q}_1$ maps $(0, 1]$ into $(3/4, 1)$ (line 390). -/
theorem sepCurve1_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    sepCurve1 ε ∈ Ioo (3 / 4 : ℝ) 1 :=
  qTildeOfVPlusSq_mem_Ioo (rootW3_mem_Ioo_eighth_half hε)

/-- $\tilde{q}_2$ maps $(0, \hat{\varepsilon})$ into $(3/4, 1)$ (line 390). -/
theorem sepCurve2_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo 0 epsHat) :
    sepCurve2 ε ∈ Ioo (3 / 4 : ℝ) 1 :=
  qTildeOfVPlusSq_mem_Ioo (rootW2_mem_Ioo_left hε)

/-- Strict ordering $\tilde{q}_1(\varepsilon) < \tilde{q}_2(\varepsilon)$ on
$(0, \hat{\varepsilon})$ (line 413). -/
theorem sepCurve1_lt_sepCurve2 {ε : ℝ} (hε : ε ∈ Ioo 0 epsHat) :
    sepCurve1 ε < sepCurve2 ε := by
  have hε_ioc : ε ∈ Ioc 0 1 := ⟨hε.1, (hε.2.trans epsHat_lt_one).le⟩
  exact qTildeOfVPlusSq_strictAntiOn (rootW2_mem_Ioo_left hε)
    (rootW3_mem_Ioo_eighth_half hε_ioc) (rootW2_lt_rootW3 hε_ioc)

/-- Continuity of $\tilde{q}_1$ on $(0, 1]$. -/
theorem continuousOn_sepCurve1 : ContinuousOn sepCurve1 (Ioc 0 1) := by
  intro ε hε
  have hw := rootW3_mem_Ioo_eighth_half hε
  have hc1 : ContinuousAt qTildeOfVPlusSq (rootW3 ε) :=
    continuousAt_qTildeOfVPlusSq (by linarith [hw.1]) (by linarith [hw.1])
  have hc2 : ContinuousWithinAt rootW3 (Ioc 0 1) ε :=
    (continuousOn_rootW3.mono Ioc_subset_Icc_self) ε hε
  exact hc1.comp_continuousWithinAt hc2

/-- Continuity of $\tilde{q}_2$ on $(0, \hat{\varepsilon})$. -/
theorem continuousOn_sepCurve2 : ContinuousOn sepCurve2 (Ioo 0 epsHat) := by
  intro ε hε
  have hw := rootW2_mem_Ioo_left hε
  have hc1 : ContinuousAt qTildeOfVPlusSq (rootW2 ε) :=
    continuousAt_qTildeOfVPlusSq (by linarith [hw.1]) (by linarith [hw.1])
  have hsub : Ioo 0 epsHat ⊆ Icc 0 1 := fun x hx ↦ ⟨hx.1.le, (hx.2.trans epsHat_lt_one).le⟩
  have hc2 : ContinuousWithinAt rootW2 (Ioo 0 epsHat) ε :=
    (continuousOn_rootW2.mono hsub) ε hε
  exact hc1.comp_continuousWithinAt hc2

/-- Endpoint value $\tilde{q}_1(1) = 49/64$ (`\eqref{limits}`, line 395). -/
theorem sepCurve1_one : sepCurve1 1 = 49 / 64 := by
  rw [sepCurve1_def, rootW3_one, qTildeOfVPlusSq_one_third]

/-- Left-hand limit $\lim_{\varepsilon \to \hat{\varepsilon}^-} \tilde{q}_2(\varepsilon) = 1$
(`\eqref{limits}`, line 395). -/
theorem tendsto_sepCurve2_epsHat : Tendsto sepCurve2 (𝓝[<] epsHat) (𝓝 1) := by
  have hc_w2 : ContinuousWithinAt rootW2 (Iio epsHat) epsHat :=
    ((continuousOn_rootW2 epsHat ⟨epsHat_pos.le, epsHat_lt_one.le⟩).continuousAt
      (Icc_mem_nhds epsHat_pos epsHat_lt_one)).continuousWithinAt
  unfold ContinuousWithinAt at hc_w2
  rw [rootW2_epsHat] at hc_w2
  have hc_q : ContinuousAt qTildeOfVPlusSq (1 / 8) :=
    continuousAt_qTildeOfVPlusSq (by norm_num) (by norm_num)
  have hcomp : Tendsto (fun ε ↦ qTildeOfVPlusSq (rootW2 ε)) (𝓝[<] epsHat)
      (𝓝 (qTildeOfVPlusSq (1 / 8))) :=
    hc_q.tendsto.comp hc_w2
  rwa [qTildeOfVPlusSq_one_eighth] at hcomp

/-- Right-hand limit $\lim_{\varepsilon \to 0^+} \tilde{q}_1(\varepsilon) = 3/4$
(`\eqref{limits}`, line 395). -/
theorem tendsto_sepCurve1_zero : Tendsto sepCurve1 (𝓝[>] 0) (𝓝 (3 / 4 : ℝ)) := by
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
    Filter.mem_of_superset (Ico_mem_nhdsGT zero_lt_one) Ico_subset_Icc_self
  have hc_w3 : ContinuousWithinAt rootW3 (Ioi 0) 0 :=
    (continuousOn_rootW3 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_le_of_mem hmem)
  unfold ContinuousWithinAt at hc_w3
  rw [rootW3_zero] at hc_w3
  have hc_q : ContinuousAt qTildeOfVPlusSq (1 / 2) :=
    continuousAt_qTildeOfVPlusSq (by norm_num) (by norm_num)
  have hcomp : Tendsto (fun ε ↦ qTildeOfVPlusSq (rootW3 ε)) (𝓝[>] 0)
      (𝓝 (qTildeOfVPlusSq (1 / 2))) :=
    hc_q.tendsto.comp hc_w3
  rwa [qTildeOfVPlusSq_half] at hcomp

/-- Right-hand limit $\lim_{\varepsilon \to 0^+} \tilde{q}_2(\varepsilon) = 3/4$
(`\eqref{limits}`, line 395). -/
theorem tendsto_sepCurve2_zero : Tendsto sepCurve2 (𝓝[>] 0) (𝓝 (3 / 4 : ℝ)) := by
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
    Filter.mem_of_superset (Ico_mem_nhdsGT zero_lt_one) Ico_subset_Icc_self
  have hc_w2 : ContinuousWithinAt rootW2 (Ioi 0) 0 :=
    (continuousOn_rootW2 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_le_of_mem hmem)
  unfold ContinuousWithinAt at hc_w2
  rw [rootW2_zero] at hc_w2
  have hc_q : ContinuousAt qTildeOfVPlusSq (1 / 2) :=
    continuousAt_qTildeOfVPlusSq (by norm_num) (by norm_num)
  have hcomp : Tendsto (fun ε ↦ qTildeOfVPlusSq (rootW2 ε)) (𝓝[>] 0)
      (𝓝 (qTildeOfVPlusSq (1 / 2))) :=
    hc_q.tendsto.comp hc_w2
  rwa [qTildeOfVPlusSq_half] at hcomp

/-- Lower separatrix graph $Q_1 = \{(\varepsilon, \tilde{q}) \in \Omega :
\tilde{q} = \tilde{q}_1(\varepsilon)\}$ (line 388). -/
def sepGraph1 : Set (ℝ × ℝ) :=
  {p ∈ paramDomain | p.2 = sepCurve1 p.1}

/-- Upper separatrix graph $Q_2 = \{(\varepsilon, \tilde{q}) \in \Omega :
\varepsilon < \hat{\varepsilon} \text{ and } \tilde{q} = \tilde{q}_2(\varepsilon)\}$
(line 388). -/
def sepGraph2 : Set (ℝ × ℝ) :=
  {p ∈ paramDomain | p.1 < epsHat ∧ p.2 = sepCurve2 p.1}

/-- Open stable-focus region $\Omega_{\mathrm{focus}} \subset \Omega$ between $Q_1$ and $Q_2$
(line 392). -/
def omegaFocus : Set (ℝ × ℝ) :=
  {p ∈ paramDomain | sepCurve1 p.1 < p.2 ∧ (p.1 < epsHat → p.2 < sepCurve2 p.1)}

/-- Lower open stable-node region $\Omega_{\mathrm{node}}^1 \subset \Omega$ below $Q_1$
(line 392). -/
def omegaNode1 : Set (ℝ × ℝ) :=
  {p ∈ paramDomain | p.2 < sepCurve1 p.1}

/-- Upper open stable-node region $\Omega_{\mathrm{node}}^2 \subset \Omega$ above $Q_2$
(line 392). -/
def omegaNode2 : Set (ℝ × ℝ) :=
  {p ∈ paramDomain | p.1 < epsHat ∧ sepCurve2 p.1 < p.2}

/-- Total stable-node region $\Omega_{\mathrm{node}} = \Omega_{\mathrm{node}}^1 \cup
\Omega_{\mathrm{node}}^2$ (line 392). -/
def omegaNode : Set (ℝ × ℝ) :=
  omegaNode1 ∪ omegaNode2

/-- Disjointness of the two separatrix graphs $Q_1$ and $Q_2$. -/
theorem disjoint_sepGraph1_sepGraph2 : Disjoint sepGraph1 sepGraph2 := by
  rw [Set.disjoint_left]
  rintro ⟨ε, q⟩ ⟨hp, heq1⟩ ⟨_, hhat, heq2⟩
  have hlt := sepCurve1_lt_sepCurve2 ⟨hp.1.1, hhat⟩
  linarith

/-- Disjointness of the lower and upper stable-node components $\Omega_{\mathrm{node}}^1$ and
$\Omega_{\mathrm{node}}^2$. -/
theorem disjoint_omegaNode1_omegaNode2 : Disjoint omegaNode1 omegaNode2 := by
  rw [Set.disjoint_left]
  rintro ⟨ε, q⟩ ⟨hp, hlt1⟩ ⟨_, hhat, hgt2⟩
  have hlt := sepCurve1_lt_sepCurve2 ⟨hp.1.1, hhat⟩
  linarith

/-- Openness of $\Omega_{\mathrm{node}}^1$ in the subspace topology of $\Omega$. -/
theorem isOpen_omegaNode1_subtype : IsOpen {p : paramDomain | p.1 ∈ omegaNode1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨ε, q⟩, hp⟩ hmem
  obtain ⟨_, hlt⟩ : (ε, q) ∈ paramDomain ∧ q < sepCurve1 ε := hmem
  have hc1 : ContinuousAt (fun x : paramDomain ↦ sepCurve1 x.1.1) ⟨(ε, q), hp⟩ :=
    (continuousOn_sepCurve1.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun x : paramDomain ↦ x.2.1)).continuousAt
  have hc2 : ContinuousAt (fun x : paramDomain ↦ x.1.2) ⟨(ε, q), hp⟩ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hev : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩, x.1.2 < sepCurve1 x.1.1 :=
    ((hc2.sub hc1).eventually (Iio_mem_nhds (sub_neg.mpr hlt))).mono fun _ hx ↦ sub_neg.mp hx
  filter_upwards [hev] with x hx
  exact ⟨x.2, hx⟩

/-- Openness of $\Omega_{\mathrm{node}}^2$ in the subspace topology of $\Omega$. -/
theorem isOpen_omegaNode2_subtype : IsOpen {p : paramDomain | p.1 ∈ omegaNode2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨ε, q⟩, hp⟩ hmem
  obtain ⟨_, hε_hat, hgt⟩ : (ε, q) ∈ paramDomain ∧ ε < epsHat ∧ sepCurve2 ε < q := hmem
  have hopen_hat : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩, x.1.1 < epsHat :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt.eventually
      (Iio_mem_nhds hε_hat))
  have hc1 : ContinuousAt (fun x : paramDomain ↦ sepCurve2 x.1.1) ⟨(ε, q), hp⟩ := by
    have hnhds : Ioo 0 epsHat ∈ 𝓝 ε := Ioo_mem_nhds hp.1.1 hε_hat
    exact ContinuousAt.comp (g := sepCurve2) (f := fun x : paramDomain ↦ x.1.1)
      ((continuousOn_sepCurve2 ε ⟨hp.1.1, hε_hat⟩).continuousAt hnhds)
      (continuous_fst.comp continuous_subtype_val).continuousAt
  have hc2 : ContinuousAt (fun x : paramDomain ↦ x.1.2) ⟨(ε, q), hp⟩ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hev_gt : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩, sepCurve2 x.1.1 < x.1.2 :=
    ((hc1.sub hc2).eventually (Iio_mem_nhds (sub_neg.mpr hgt))).mono fun _ hx ↦ sub_neg.mp hx
  filter_upwards [hopen_hat, hev_gt] with x hx1 hx2
  exact ⟨x.2, hx1, hx2⟩

/-- Openness of $\Omega_{\mathrm{node}} = \Omega_{\mathrm{node}}^1 \cup \Omega_{\mathrm{node}}^2$
in $\Omega$. -/
theorem isOpen_omegaNode_subtype : IsOpen {p : paramDomain | p.1 ∈ omegaNode} := by
  have heq : {p : paramDomain | p.1 ∈ omegaNode} =
      {p : paramDomain | p.1 ∈ omegaNode1} ∪ {p : paramDomain | p.1 ∈ omegaNode2} := rfl
  rw [heq]
  exact isOpen_omegaNode1_subtype.union isOpen_omegaNode2_subtype

/-- Openness of $\Omega_{\mathrm{focus}}$ in the subspace topology of $\Omega$. -/
theorem isOpen_omegaFocus_subtype : IsOpen {p : paramDomain | p.1 ∈ omegaFocus} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨ε, q⟩, hp⟩ hmem
  obtain ⟨_, hgt1, hlt2⟩ :
      (ε, q) ∈ paramDomain ∧ sepCurve1 ε < q ∧ (ε < epsHat → q < sepCurve2 ε) := hmem
  have hc1 : ContinuousAt (fun x : paramDomain ↦ sepCurve1 x.1.1) ⟨(ε, q), hp⟩ :=
    (continuousOn_sepCurve1.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun x : paramDomain ↦ x.2.1)).continuousAt
  have hc_q : ContinuousAt (fun x : paramDomain ↦ x.1.2) ⟨(ε, q), hp⟩ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hev1 : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩, sepCurve1 x.1.1 < x.1.2 :=
    ((hc1.sub hc_q).eventually (Iio_mem_nhds (sub_neg.mpr hgt1))).mono fun _ hx ↦ sub_neg.mp hx
  have hev2 : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩,
      x.1.1 < epsHat → x.1.2 < sepCurve2 x.1.1 := by
    rcases lt_trichotomy ε epsHat with hlt | rfl | hgt
    · have hnhds : Ioo 0 epsHat ∈ 𝓝 ε := Ioo_mem_nhds hp.1.1 hlt
      have hc2 : ContinuousAt (fun x : paramDomain ↦ sepCurve2 x.1.1) ⟨(ε, q), hp⟩ :=
        ContinuousAt.comp (g := sepCurve2) (f := fun x : paramDomain ↦ x.1.1)
          ((continuousOn_sepCurve2 ε ⟨hp.1.1, hlt⟩).continuousAt hnhds)
          (continuous_fst.comp continuous_subtype_val).continuousAt
      have hev_lt := ((hc_q.sub hc2).eventually (Iio_mem_nhds (sub_neg.mpr (hlt2 hlt)))).mono
        fun _ hx ↦ sub_neg.mp hx
      filter_upwards [hev_lt] with x hx _
      exact hx
    · have hc_w2 : ContinuousAt (fun x : paramDomain ↦ rootW2 x.1.1) ⟨(epsHat, q), hp⟩ := by
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 epsHat :=
          Icc_mem_nhds epsHat_pos epsHat_lt_one
        exact ContinuousAt.comp (g := rootW2) (f := fun x : paramDomain ↦ x.1.1)
          ((continuousOn_rootW2 epsHat ⟨epsHat_pos.le, epsHat_lt_one.le⟩).continuousAt hnhds)
          (continuous_fst.comp continuous_subtype_val).continuousAt
      have hev_z : ∀ᶠ x : paramDomain in 𝓝 ⟨(epsHat, q), hp⟩,
          rootW2 x.1.1 < vPlusSq x.1.2 := by
        have hc_v : ContinuousAt (fun x : paramDomain ↦ vPlusSq x.1.2) ⟨(epsHat, q), hp⟩ := by
          simp_rw [vPlusSq_def]
          have h1q : 1 - q ≠ 0 := by linarith [hp.2.2]
          have hdisc : 0 < q * (4 * q - 3) := by nlinarith [hp.2.1, hp.2.2]
          have hcont_v : ContinuousAt (fun r : ℝ ↦
              ((2 * r - 1) - Real.sqrt (r * (4 * r - 3))) / (4 * (1 - r))) q := by
            fun_prop (disch := first | positivity | linarith)
          exact ContinuousAt.comp (g := fun r : ℝ ↦
              ((2 * r - 1) - Real.sqrt (r * (4 * r - 3))) / (4 * (1 - r)))
            (f := fun x : paramDomain ↦ x.1.2) hcont_v hc_q
        have hv_gt : rootW2 epsHat < vPlusSq q := by
          rw [rootW2_epsHat]
          exact (vPlusSq_mem_Ioo hp.2).1
        exact ((hc_w2.sub hc_v).eventually (Iio_mem_nhds (sub_neg.mpr hv_gt))).mono
          fun _ hx ↦ sub_neg.mp hx
      filter_upwards [hev_z] with x hx hx_lt
      have hx_mem : x.1.1 ∈ Ioo 0 epsHat := ⟨x.2.1.1, hx_lt⟩
      exact (lt_vPlusSq_iff x.2.2 (rootW2_mem_Ioo_left hx_mem)).mp hx
    · have hev_ge : ∀ᶠ x : paramDomain in 𝓝 ⟨(ε, q), hp⟩, epsHat < x.1.1 :=
        (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
          (Ioi_mem_nhds hgt)
      filter_upwards [hev_ge] with x hx hx_lt
      linarith
  filter_upwards [hev1, hev2] with x hx1 hx2
  exact ⟨x.2, hx1, hx2⟩

/-- **Theorem 2 (lines 387–422; Figure 1 , `\eqref{limits}`)**:
The sharply causal parameter domain $\Omega = (0, 1] \times (3/4, 1)$ decomposes into the
pairwise disjoint open sets $\Omega_{\mathrm{node}} = \Omega_{\mathrm{node}}^1 \sqcup
\Omega_{\mathrm{node}}^2$, $\Omega_{\mathrm{focus}}$, and the disjoint separatrices $Q_1, Q_2$
such that for every $(\varepsilon, \tilde{q}) \in \Omega$, the downstream attractor
$\psi_+(\tilde{q})$ is a stable focus ($\mathrm{tr}(M_+)^2 < 4\det(M_+)$, complex conjugate
eigenvalues $\alpha \pm i\omega$ with $\alpha < 0 < \omega$) if and only if
$(\varepsilon, \tilde{q}) \in \Omega_{\mathrm{focus}}$, a stable node ($4\det(M_+) <
\mathrm{tr}(M_+)^2$, distinct real eigenvalues $\lambda_1 < \lambda_2 < 0$) if and only if
$(\varepsilon, \tilde{q}) \in \Omega_{\mathrm{node}}$, and a degenerate stable node (repeated
real eigenvalue $\lambda < 0$) if and only if $(\varepsilon, \tilde{q}) \in Q_1 \cup Q_2$. -/
theorem classification_psiPlus_node_focus :
    (paramDomain = omegaNode ∪ omegaFocus ∪ (sepGraph1 ∪ sepGraph2)) ∧
    Disjoint omegaNode omegaFocus ∧
    Disjoint (omegaNode ∪ omegaFocus) (sepGraph1 ∪ sepGraph2) ∧
    Disjoint sepGraph1 sepGraph2 ∧
    Disjoint omegaNode1 omegaNode2 ∧
    IsOpen {p : paramDomain | p.1 ∈ omegaNode} ∧
    IsOpen {p : paramDomain | p.1 ∈ omegaNode1} ∧
    IsOpen {p : paramDomain | p.1 ∈ omegaNode2} ∧
    IsOpen {p : paramDomain | p.1 ∈ omegaFocus} ∧
    (∀ ε ∈ Ioo (0 : ℝ) epsHat, sepCurve1 ε < sepCurve2 ε) ∧
    (sepCurve1 1 = 49 / 64 ∧
      Tendsto sepCurve2 (𝓝[<] epsHat) (𝓝 1) ∧
      Tendsto sepCurve1 (𝓝[>] 0) (𝓝 (3 / 4 : ℝ)) ∧
      Tendsto sepCurve2 (𝓝[>] 0) (𝓝 (3 / 4 : ℝ))) ∧
    ∀ {ε qtilde : ℝ}, (ε, qtilde) ∈ paramDomain →
      let ψ := psiPlus qtilde
      let M := (bSharpMat ψ ε)⁻¹ * (((4 / 3 : ℝ) * temp2 ψ ^ 5) • linMatA ψ)
      (((ε, qtilde) ∈ omegaFocus ↔ M.trace ^ 2 < 4 * M.det) ∧
        ((ε, qtilde) ∈ omegaNode ↔ 4 * M.det < M.trace ^ 2) ∧
        ((ε, qtilde) ∈ omegaFocus ↔
          ∃ α ω : ℝ, α < 0 ∧ 0 < ω ∧
            ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
              μ = ⟨α, ω⟩ ∨ μ = ⟨α, -ω⟩) ∧
        ((ε, qtilde) ∈ omegaNode ↔
          ∃ lam1 lam2 : ℝ, lam1 < lam2 ∧ lam2 < 0 ∧
            ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
              μ = (lam1 : ℂ) ∨ μ = (lam2 : ℂ)) ∧
        ((ε, qtilde) ∈ sepGraph1 ∪ sepGraph2 ↔
          ∃ lam : ℝ, lam < 0 ∧
            ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (lam : ℂ))) := by
  have hpart : paramDomain = omegaNode ∪ omegaFocus ∪ (sepGraph1 ∪ sepGraph2) := by
    ext ⟨ε, q⟩
    simp only [paramDomain, omegaNode, omegaNode1, omegaNode2, omegaFocus, sepGraph1, sepGraph2,
      mem_union, mem_ofPred_eq]
    constructor
    · intro hp
      rcases lt_trichotomy q (sepCurve1 ε) with hlt1 | rfl | hgt1
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hlt1⟩))
      · exact Or.inr (Or.inl ⟨hp, rfl⟩)
      · by_cases hhat : ε < epsHat
        · rcases lt_trichotomy q (sepCurve2 ε) with hlt2 | rfl | hgt2
          · exact Or.inl (Or.inr ⟨hp, hgt1, fun _ ↦ hlt2⟩)
          · exact Or.inr (Or.inr ⟨hp, hhat, rfl⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hp, hhat, hgt2⟩))
        · exact Or.inl (Or.inr ⟨hp, hgt1, fun h ↦ absurd h hhat⟩)
    · rintro (((⟨hp, _⟩ | ⟨hp, _, _⟩) | ⟨hp, _, _⟩) | (⟨hp, _⟩ | ⟨hp, _, _⟩)) <;> exact hp
  have hdisj_nf : Disjoint omegaNode omegaFocus := by
    rw [Set.disjoint_left]
    rintro ⟨ε, q⟩ (⟨hp, hlt1⟩ | ⟨hp, hhat, hgt2⟩) ⟨_, hgt1, hlt2⟩
    · linarith
    · linarith [hlt2 hhat]
  have hdisj_sep : Disjoint (omegaNode ∪ omegaFocus) (sepGraph1 ∪ sepGraph2) := by
    rw [Set.disjoint_left]
    rintro ⟨ε, q⟩ ((⟨hp, hlt1⟩ | ⟨hp, hhat, hgt2⟩) | ⟨_, hgt1, hlt2⟩)
      (⟨_, heq1⟩ | ⟨_, hhat', heq2⟩)
    · linarith
    · have := sepCurve1_lt_sepCurve2 ⟨hp.1.1, hhat'⟩; linarith
    · have := sepCurve1_lt_sepCurve2 ⟨hp.1.1, hhat⟩; linarith
    · linarith
    · linarith
    · linarith [hlt2 hhat']
  refine ⟨hpart, hdisj_nf, hdisj_sep, disjoint_sepGraph1_sepGraph2, disjoint_omegaNode1_omegaNode2,
    isOpen_omegaNode_subtype, isOpen_omegaNode1_subtype, isOpen_omegaNode2_subtype,
    isOpen_omegaFocus_subtype, fun _ hε ↦ sepCurve1_lt_sepCurve2 hε,
    ⟨sepCurve1_one, tendsto_sepCurve2_epsHat, tendsto_sepCurve1_zero, tendsto_sepCurve2_zero⟩,
    ?_⟩
  intro ε qtilde hp ψ M
  rcases hp with ⟨hε, hq⟩
  have hψ : isTimelikeGodunov2 ψ := isTimelikeGodunov2_psiPlus hq
  have hε_ne4 : ε ≠ 4 := by linarith [hε.2]
  have hdet_ne : (bSharpMat ψ ε).det ≠ 0 := (det_bSharpMat_psiPlus_neg hε hq).ne
  have hv_mem : vPlusSq qtilde ∈ Ioo (1 / 8 : ℝ) (1 / 2) := vPlusSq_mem_Ioo hq
  have hv_sq : velV2 ψ ^ 2 = vPlusSq qtilde := velV2_psiPlus_sq hq
  have hw3_mem : rootW3 ε ∈ Ioo (1 / 8 : ℝ) (1 / 2) := rootW3_mem_Ioo_eighth_half hε
  obtain ⟨hdetM, htrM⟩ := psiPlus_attractor_det_and_trace hε hq
  have h1 := unscaled_linDiscriminant_lt_zero_iff hψ hε_ne4 hdet_ne
  have h2 := unscaled_linDiscriminant_gt_zero_iff hψ hε_ne4 hdet_ne
  dsimp only at h1 h2 hdetM htrM
  dsimp only [M] at h1 h2 hdetM htrM ⊢
  have hfocus_disc : (ε, qtilde) ∈ omegaFocus ↔ M.trace ^ 2 < 4 * M.det := by
    rw [h1, hv_sq, eval_discPoly_neg_iff_of_Ioc hε hv_mem]
    simp only [omegaFocus, paramDomain, mem_ofPred_eq, hε, hq, and_self, true_and,
      sepCurve1_def, sepCurve2_def]
    constructor
    · rintro ⟨hq1, hq2⟩
      refine ⟨?_, (vPlusSq_lt_iff hq hw3_mem).mpr hq1⟩
      by_cases hhat : ε < epsHat
      · exact (lt_vPlusSq_iff hq (rootW2_mem_Ioo_left ⟨hε.1, hhat⟩)).mpr (hq2 hhat)
      · have hw2_le : rootW2 ε ≤ 1 / 8 := by
          rcases eq_or_lt_of_le (not_lt.mp hhat) with rfl | hgt
          · rw [rootW2_epsHat]
          · rcases eq_or_lt_of_le hε.2 with rfl | hlt1
            · rw [rootW2_one]; norm_num
            · exact (rootW2_mem_Ioo_right ⟨hgt, hlt1⟩).2.le
        linarith [hv_mem.1]
    · rintro ⟨hv2, hv3⟩
      refine ⟨(vPlusSq_lt_iff hq hw3_mem).mp hv3, fun hhat ↦ ?_⟩
      exact (lt_vPlusSq_iff hq (rootW2_mem_Ioo_left ⟨hε.1, hhat⟩)).mp hv2
  have hnode_disc : (ε, qtilde) ∈ omegaNode ↔ 4 * M.det < M.trace ^ 2 := by
    rw [h2, hv_sq, eval_discPoly_pos_iff_of_Ioc hε hv_mem]
    simp only [omegaNode, omegaNode1, omegaNode2, paramDomain, mem_union, mem_ofPred_eq,
      hε, hq, and_self, true_and, sepCurve1_def, sepCurve2_def]
    constructor
    · rintro (hq1 | ⟨hhat, hq2⟩)
      · exact Or.inr ((lt_vPlusSq_iff hq hw3_mem).mpr hq1)
      · exact Or.inl ((vPlusSq_lt_iff hq (rootW2_mem_Ioo_left ⟨hε.1, hhat⟩)).mpr hq2)
    · rintro (hv2 | hv3)
      · right
        have hhat : ε < epsHat := by
          by_contra hge
          have hw2_le : rootW2 ε ≤ 1 / 8 := by
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
            · rw [rootW2_epsHat]
            · rcases eq_or_lt_of_le hε.2 with rfl | hlt1
              · rw [rootW2_one]; norm_num
              · exact (rootW2_mem_Ioo_right ⟨hgt, hlt1⟩).2.le
          linarith [hv_mem.1]
        exact ⟨hhat, (vPlusSq_lt_iff hq (rootW2_mem_Ioo_left ⟨hε.1, hhat⟩)).mp hv2⟩
      · exact Or.inl ((lt_vPlusSq_iff hq hw3_mem).mp hv3)
  have hsep_disc : (ε, qtilde) ∈ sepGraph1 ∪ sepGraph2 ↔ M.trace ^ 2 = 4 * M.det := by
    have hmem : (ε, qtilde) ∈ omegaNode ∪ omegaFocus ∪ (sepGraph1 ∪ sepGraph2) := by
      rw [← hpart]; exact ⟨hε, hq⟩
    constructor
    · intro hs
      have hnot_f : ¬ M.trace ^ 2 < 4 * M.det :=
        fun hlt ↦ Set.disjoint_left.mp hdisj_sep (Or.inr (hfocus_disc.mpr hlt)) hs
      have hnot_n : ¬ 4 * M.det < M.trace ^ 2 :=
        fun hgt ↦ Set.disjoint_left.mp hdisj_sep (Or.inl (hnode_disc.mpr hgt)) hs
      linarith
    · intro heq
      rcases hmem with (hn | hf) | hs
      · linarith [hnode_disc.mp hn]
      · linarith [hfocus_disc.mp hf]
      · exact hs
  have hfocus_eig : (ε, qtilde) ∈ omegaFocus ↔
      ∃ α ω : ℝ, α < 0 ∧ 0 < ω ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = ⟨α, ω⟩ ∨ μ = ⟨α, -ω⟩ := by
    rw [hfocus_disc]
    constructor
    · intro hlt
      obtain ⟨hω, _, _, _, _, _, hroots⟩ := ODE.charpoly_finTwo_stableFocus htrM hlt
      exact ⟨M.trace / 2, Real.sqrt (M.det - M.trace ^ 2 / 4), by linarith, hω, hroots⟩
    · rintro ⟨α, ω, _, hω, hroots⟩
      rcases lt_trichotomy (M.trace ^ 2) (4 * M.det) with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hdeg := (ODE.charpoly_finTwo_degenerateStableNode htrM heq).2
        have hmem := (hroots ⟨α, ω⟩).mpr (Or.inl rfl)
        have him := congrArg Complex.im ((hdeg ⟨α, ω⟩).mp hmem)
        simp only [Complex.ofReal_im] at him
        linarith
      · exfalso
        have hsn := (ODE.charpoly_finTwo_stableNode htrM hdetM hgt).2.2.2
        have hmem := (hroots ⟨α, ω⟩).mpr (Or.inl rfl)
        rcases (hsn ⟨α, ω⟩).mp hmem with heq1 | heq2
        · have him := congrArg Complex.im heq1; simp only [Complex.ofReal_im] at him; linarith
        · have him := congrArg Complex.im heq2; simp only [Complex.ofReal_im] at him; linarith
  have hnode_eig : (ε, qtilde) ∈ omegaNode ↔
      ∃ lam1 lam2 : ℝ, lam1 < lam2 ∧ lam2 < 0 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = (lam1 : ℂ) ∨ μ = (lam2 : ℂ) := by
    rw [hnode_disc]
    constructor
    · intro hgt
      obtain ⟨hl12, hl1, _, hroots⟩ := ODE.charpoly_finTwo_stableNode htrM hdetM hgt
      exact ⟨(M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2,
        (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2, hl12, hl1,
        fun μ ↦ (hroots μ).trans or_comm⟩
    · rintro ⟨lam1, lam2, hlt12, _, hroots⟩
      rcases lt_trichotomy (M.trace ^ 2) (4 * M.det) with hlt | heq | hgt
      · exfalso
        obtain ⟨hω, _, _, _, _, _, hsf⟩ := ODE.charpoly_finTwo_stableFocus htrM hlt
        set ω := Real.sqrt (M.det - M.trace ^ 2 / 4)
        have hmem := (hsf ⟨M.trace / 2, ω⟩).mpr (Or.inl rfl)
        rcases (hroots ⟨M.trace / 2, ω⟩).mp hmem with heq1 | heq2
        · have him := congrArg Complex.im heq1; simp only [Complex.ofReal_im] at him; linarith
        · have him := congrArg Complex.im heq2; simp only [Complex.ofReal_im] at him; linarith
      · exfalso
        have hdeg := (ODE.charpoly_finTwo_degenerateStableNode htrM heq).2
        have heq1 := (hdeg (lam1 : ℂ)).mp ((hroots (lam1 : ℂ)).mpr (Or.inl rfl))
        have heq2 := (hdeg (lam2 : ℂ)).mp ((hroots (lam2 : ℂ)).mpr (Or.inr rfl))
        have hre1 : lam1 = M.trace / 2 := by exact_mod_cast heq1
        have hre2 : lam2 = M.trace / 2 := by exact_mod_cast heq2
        linarith
      · exact hgt
  have hsep_eig : (ε, qtilde) ∈ sepGraph1 ∪ sepGraph2 ↔
      ∃ lam : ℝ, lam < 0 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (lam : ℂ) := by
    rw [hsep_disc]
    constructor
    · intro heq
      obtain ⟨hlam, hroots⟩ := ODE.charpoly_finTwo_degenerateStableNode htrM heq
      exact ⟨M.trace / 2, hlam, hroots⟩
    · rintro ⟨lam, _, hroots⟩
      rcases lt_trichotomy (M.trace ^ 2) (4 * M.det) with hlt | heq | hgt
      · exfalso
        obtain ⟨hω, _, _, _, _, _, hsf⟩ := ODE.charpoly_finTwo_stableFocus htrM hlt
        set ω := Real.sqrt (M.det - M.trace ^ 2 / 4)
        have hmem := (hsf ⟨M.trace / 2, ω⟩).mpr (Or.inl rfl)
        have him := congrArg Complex.im ((hroots ⟨M.trace / 2, ω⟩).mp hmem)
        simp only [Complex.ofReal_im] at him
        linarith
      · exact heq
      · exfalso
        obtain ⟨hl12, _, _, hsn⟩ := ODE.charpoly_finTwo_stableNode htrM hdetM hgt
        set s := Real.sqrt (M.trace ^ 2 - 4 * M.det)
        have heq1 := (hroots (((M.trace + s) / 2 : ℝ) : ℂ)).mp
          ((hsn (((M.trace + s) / 2 : ℝ) : ℂ)).mpr (Or.inl rfl))
        have heq2 := (hroots (((M.trace - s) / 2 : ℝ) : ℂ)).mp
          ((hsn (((M.trace - s) / 2 : ℝ) : ℂ)).mpr (Or.inr rfl))
        have hr1 : (M.trace + s) / 2 = lam := by exact_mod_cast heq1
        have hr2 : (M.trace - s) / 2 = lam := by exact_mod_cast heq2
        linarith
  exact ⟨hfocus_disc, hnode_disc, hfocus_eig, hnode_eig, hsep_eig⟩

/-- **Non-vacuity of all five parameter-space regions in Theorem 2**: at $\varepsilon = 1/2 <
\hat{\varepsilon}$, $3/4 < \tilde{q}_1(1/2) < \tilde{q}_2(1/2) < 1$, witnessing explicit points in
$\Omega_{\mathrm{node}}^1$, $\Omega_{\mathrm{node}}^2$, $\Omega_{\mathrm{focus}}$, $Q_1$, and
$Q_2$. -/
theorem parameterRegions_nonempty :
    omegaNode1.Nonempty ∧ omegaNode2.Nonempty ∧ omegaFocus.Nonempty ∧
      sepGraph1.Nonempty ∧ sepGraph2.Nonempty := by
  have hε : (1 / 2 : ℝ) ∈ Ioo 0 epsHat := ⟨by norm_num, by linarith [epsHat_approx.1]⟩
  have hε_ioc : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hq1 := sepCurve1_mem_Ioo hε_ioc
  have hq2 := sepCurve2_mem_Ioo hε
  have hq12 := sepCurve1_lt_sepCurve2 hε
  refine ⟨⟨((1 / 2 : ℝ), (3 / 4 + sepCurve1 (1 / 2)) / 2),
      ⟨hε_ioc, ⟨by linarith [hq1.1], by linarith [hq1.2]⟩⟩, by linarith [hq1.1]⟩,
    ⟨((1 / 2 : ℝ), (sepCurve2 (1 / 2) + 1) / 2),
      ⟨hε_ioc, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩, hε.2, by linarith [hq2.2]⟩,
    ⟨((1 / 2 : ℝ), (sepCurve1 (1 / 2) + sepCurve2 (1 / 2)) / 2),
      ⟨hε_ioc, ⟨by linarith [hq1.1, hq12], by linarith [hq2.2, hq12]⟩⟩,
      by linarith [hq12], fun _ ↦ by linarith [hq12]⟩,
    ⟨((1 / 2 : ℝ), sepCurve1 (1 / 2)), ⟨hε_ioc, hq1⟩, rfl⟩,
    ⟨((1 / 2 : ℝ), sepCurve2 (1 / 2)), ⟨hε_ioc, hq2⟩, hε.2, rfl⟩⟩

end ParameterDecomposition

/-! ### 3. Universal Oscillation of Sharply Causal Lax-Shock Profiles (Main Theorem 1) -/

section MainOscillationTheorem

/-- A global planar heteroclinic dissipative shock profile $\tilde{\psi} : \mathbb{R} \to \Psi$
connecting $\psi_-(\tilde{q})$ to $\psi_+(\tilde{q})$ for the normalized standing-shock system
$B^\#(\psi, \varepsilon) \psi' = F(\psi, (\tilde{q}^{-1/2}, 1))$ (`\eqref{odeSystem2}`). -/
def IsPlanarShockProfile (ε qtilde : ℝ) (ψ : ℝ → Fin 2 → ℝ) : Prop :=
  (∀ t : ℝ, isTimelikeGodunov2 (ψ t)) ∧
    Tendsto ψ atBot (𝓝 (psiMinus qtilde)) ∧
    Tendsto ψ atTop (𝓝 (psiPlus qtilde)) ∧
    ∀ t : ℝ,
      DifferentiableAt ℝ ψ t ∧
        bSharpMat (ψ t) ε *ᵥ deriv ψ t = fluxVec (ψ t) (Real.sqrt qtilde)⁻¹ 1

/-- Any planar-slice 4D standing dissipative shock profile `IsDissipativeShockProfile4` under
`IsSharplyCausalBDN` yields, after rescaling $t \mapsto \mu t$, a planar shock profile
`IsPlanarShockProfile (causalEps η μ) qtilde` (line 202). -/
theorem isDissipativeShockProfile4_to_planar {η μ ν qtilde : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) (hcausal : IsSharplyCausalBDN η μ ν)
    (hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1) {ψ4 : ℝ → Fin 4 → ℝ}
    (hplanar : ∀ z : ℝ, ψ4 z 2 = 0 ∧ ψ4 z 3 = 0)
    (hprof : IsDissipativeShockProfile4 η μ ν standingNormal4
      (embedPlanar4 (psiMinus qtilde)) (embedPlanar4 (psiPlus qtilde)) ψ4) :
    IsPlanarShockProfile (causalEps η μ) qtilde
      (fun t i ↦ ![ψ4 (μ * t) 0, ψ4 (μ * t) 1] i) := by
  let ψ2 : ℝ → Fin 2 → ℝ := fun z ↦ ![ψ4 z 0, ψ4 z 1]
  have hemp : ∀ z : ℝ, embedPlanar4 (ψ2 z) = ψ4 z := by
    intro z
    ext α
    fin_cases α <;>
      simp [embedPlanar4_zero, embedPlanar4_one, embedPlanar4_two, embedPlanar4_three,
        ψ2, (hplanar z).1, (hplanar z).2]
  rcases hprof with ⟨_, htimelike4, hbot4, htop4, _, hode4⟩
  have htimelike2 : ∀ z : ℝ, isTimelikeGodunov2 (ψ2 z) := fun z ↦ by
    rw [← isTimelikeGodunov4_embedPlanar4_iff, hemp z]
    exact htimelike4 z
  have hbot2 : Tendsto ψ2 atBot (𝓝 (psiMinus qtilde)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [ψ2, embedPlanar4_zero] using (tendsto_pi_nhds.mp hbot4 0)
    · simpa [ψ2, embedPlanar4_one] using (tendsto_pi_nhds.mp hbot4 1)
  have htop2 : Tendsto ψ2 atTop (𝓝 (psiPlus qtilde)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [ψ2, embedPlanar4_zero] using (tendsto_pi_nhds.mp htop4 0)
    · simpa [ψ2, embedPlanar4_one] using (tendsto_pi_nhds.mp htop4 1)
  have hminus_flux : ∀ α : Fin 4,
      normalFlux4 standingNormal4 (embedPlanar4 (psiMinus qtilde)) α =
        ![(Real.sqrt qtilde)⁻¹, 1, 0, 0] α := by
    have h0 := lowered_normalFlux4_embedPlanar4_eq (psiMinus qtilde) (Real.sqrt qtilde)⁻¹ 1
    have hf := fluxVec_psiMinus_eq_zero hq
    intro α
    fin_cases α
    · change normalFlux4 standingNormal4 (embedPlanar4 (psiMinus qtilde)) 0 =
        ![(Real.sqrt qtilde)⁻¹, 1, 0, 0] 0
      have h := h0.1; rw [hf] at h
      simp only [minkowskiMetric_zero_zero, Matrix.cons_val_zero, Pi.zero_apply] at h ⊢
      linarith
    · change normalFlux4 standingNormal4 (embedPlanar4 (psiMinus qtilde)) 1 =
        ![(Real.sqrt qtilde)⁻¹, 1, 0, 0] 1
      have h := h0.2.1; rw [hf] at h
      simp only [minkowskiMetric_one_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.zero_apply] at h ⊢
      linarith
    · change normalFlux4 standingNormal4 (embedPlanar4 (psiMinus qtilde)) 2 =
        ![(Real.sqrt qtilde)⁻¹, 1, 0, 0] 2
      have h := h0.2.2.1
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val] at h ⊢
      linarith
    · change normalFlux4 standingNormal4 (embedPlanar4 (psiMinus qtilde)) 3 =
        ![(Real.sqrt qtilde)⁻¹, 1, 0, 0] 3
      have h := h0.2.2.2
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val] at h ⊢
      linarith
  have himplicit2 : ∀ z : ℝ,
      DifferentiableAt ℝ ψ2 z ∧
        (μ • bSharpMat (ψ2 z) (causalEps η μ)) *ᵥ deriv ψ2 z =
          fluxVec (ψ2 z) (Real.sqrt qtilde)⁻¹ 1 := by
    intro z
    obtain ⟨hdiff4, heq4⟩ := hode4 z
    have hdiff2 : DifferentiableAt ℝ ψ2 z := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact (differentiableAt_pi.mp hdiff4) 0
      · exact (differentiableAt_pi.mp hdiff4) 1
    refine ⟨hdiff2, ?_⟩
    have hderiv_comp : ∀ γ : Fin 4,
        deriv (fun s ↦ ψ4 s γ) z = embedPlanar4 (deriv ψ2 z) γ := by
      intro γ
      fin_cases γ
      · change deriv (fun s ↦ ψ4 s 0) z = embedPlanar4 (deriv ψ2 z) 0
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
          0).hasFDerivAt.comp_hasDerivAt z hdiff2.hasDerivAt).deriv
      · change deriv (fun s ↦ ψ4 s 1) z = embedPlanar4 (deriv ψ2 z) 1
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
          1).hasFDerivAt.comp_hasDerivAt z hdiff2.hasDerivAt).deriv
      · change deriv (fun s ↦ ψ4 s 2) z = embedPlanar4 (deriv ψ2 z) 2
        simp [(funext fun s ↦ (hplanar s).1 : (fun s ↦ ψ4 s 2) = fun _ ↦ 0), embedPlanar4_two]
      · change deriv (fun s ↦ ψ4 s 3) z = embedPlanar4 (deriv ψ2 z) 3
        simp [(funext fun s ↦ (hplanar s).2 : (fun s ↦ ψ4 s 3) = fun _ ↦ 0), embedPlanar4_three]
    have hdiss := dissipationTensor4_embedPlanar4_eq hη hμ hν hcausal (htimelike2 z) (deriv ψ2 z)
    have hflux := lowered_normalFlux4_embedPlanar4_eq (ψ2 z) (Real.sqrt qtilde)⁻¹ 1
    ext i
    fin_cases i
    · change ((μ • bSharpMat (ψ2 z) (causalEps η μ)) *ᵥ deriv ψ2 z) 0 =
        fluxVec (ψ2 z) (Real.sqrt qtilde)⁻¹ 1 0
      have h0 := heq4 0
      simp_rw [hderiv_comp] at h0
      rw [← hemp z, hminus_flux 0] at h0
      simp only [Matrix.cons_val_zero] at h0
      have hd0 := hdiss.1
      simp only [minkowskiMetric_zero_zero, neg_one_mul] at hd0
      have hf0 := hflux.1
      simp only [minkowskiMetric_zero_zero, Matrix.cons_val_zero, neg_one_mul] at hf0
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linarith
    · change ((μ • bSharpMat (ψ2 z) (causalEps η μ)) *ᵥ deriv ψ2 z) 1 =
        fluxVec (ψ2 z) (Real.sqrt qtilde)⁻¹ 1 1
      have h1 := heq4 1
      simp_rw [hderiv_comp] at h1
      rw [← hemp z, hminus_flux 1] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hd1 := hdiss.2.1
      simp only [minkowskiMetric_one_one, one_mul] at hd1
      have hf1 := hflux.2.1
      simp only [minkowskiMetric_one_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
        at hf1
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linarith
  refine ⟨fun t ↦ htimelike2 (μ * t),
    hbot2.comp (tendsto_id.const_mul_atBot hμ),
    htop2.comp (tendsto_id.const_mul_atTop hμ),
    fun t ↦ ?_⟩
  obtain ⟨hdiff_z, heq_z⟩ := himplicit2 (μ * t)
  have hscale_diff : DifferentiableAt ℝ (fun s : ℝ ↦ μ * s) t :=
    (differentiableAt_id.const_mul μ)
  have hcomp_diff : DifferentiableAt ℝ (fun s : ℝ ↦ ψ2 (μ * s)) t :=
    hdiff_z.comp t hscale_diff
  refine ⟨hcomp_diff, ?_⟩
  have hderiv_comp : deriv (fun s : ℝ ↦ ψ2 (μ * s)) t = μ • deriv ψ2 (μ * t) := by
    have hmul_deriv : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa using (hasDerivAt_id' t).const_mul μ
    have hd : HasDerivAt (ψ2 ∘ fun s : ℝ ↦ μ * s) (μ • deriv ψ2 (μ * t)) t :=
      HasDerivAt.scomp t hdiff_z.hasDerivAt hmul_deriv
    exact hd.deriv
  change bSharpMat (ψ2 (μ * t)) (causalEps η μ) *ᵥ deriv (fun s : ℝ ↦ ψ2 (μ * s)) t =
    fluxVec (ψ2 (μ * t)) (Real.sqrt qtilde)⁻¹ 1
  rw [hderiv_comp, Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  exact heq_z

private lemma continuousAt_bSharpMat_det {ε : ℝ} {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x) :
    ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε).det) x := by
  have hsub_pos : 0 < x 0 ^ 2 - x 1 ^ 2 := sub_sq_pos_of_isTimelikeGodunov2 hx
  have hsqrt : ContinuousAt (fun y : Fin 2 → ℝ ↦ Real.sqrt (y 0 ^ 2 - y 1 ^ 2)) x :=
    Real.continuous_sqrt.continuousAt.comp
      (((continuous_apply 0).pow 2).sub ((continuous_apply 1).pow 2)).continuousAt
  have hθ : ContinuousAt temp2 x :=
    hsqrt.inv₀ (Real.sqrt_ne_zero'.mpr hsub_pos)
  have hu : ContinuousAt velU2 x := hθ.mul (continuous_apply 0).continuousAt
  have hv : ContinuousAt velV2 x := hθ.mul (continuous_apply 1).continuousAt
  have h00 : ContinuousAt (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 0 0) x := by
    simp_rw [bSharpMat_zero_zero]
    fun_prop
  have h01 : ContinuousAt (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 0 1) x := by
    simp_rw [bSharpMat_zero_one]
    fun_prop
  have h10 : ContinuousAt (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 1 0) x := by
    simp_rw [bSharpMat_one_zero]
    exact h01
  have h11 : ContinuousAt (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 1 1) x := by
    simp_rw [bSharpMat_one_one]
    fun_prop
  simp_rw [Matrix.det_fin_two]
  exact (h00.mul h11).sub (h01.mul h10)

private lemma planar_shock_profile_eventual_ode_and_ne {ε qtilde : ℝ}
    (hε : ε ∈ Ioc 0 1) (hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1) {ψ : ℝ → Fin 2 → ℝ}
    (hprof : IsPlanarShockProfile ε qtilde ψ) :
    ∃ T₀ : ℝ,
      (∀ t ≥ T₀, HasDerivAt ψ (planarVectorField ε qtilde (ψ t)) t) ∧
      (∀ t ≥ T₀, ψ t ≠ psiPlus qtilde) := by
  rcases hprof with ⟨_, hbot, htop, hode⟩
  let x₀ := psiPlus qtilde
  let f := planarVectorField ε qtilde
  have hx₀ : isTimelikeGodunov2 x₀ := isTimelikeGodunov2_psiPlus hq
  have hdet0 : (bSharpMat x₀ ε).det ≠ 0 := (det_bSharpMat_psiPlus_neg hε hq).ne
  have hf0 : f x₀ = 0 := planarVectorField_psiPlus hq
  have hfc1 : ContDiffAt ℝ 1 f x₀ := contDiffAt_planarVectorField hx₀ hdet0
  let U : Set (Fin 2 → ℝ) := {x | isTimelikeGodunov2 x ∧ (bSharpMat x ε).det ≠ 0}
  have hU_nhds : U ∈ 𝓝 x₀ := by
    have h1 : {x : Fin 2 → ℝ | isTimelikeGodunov2 x} ∈ 𝓝 x₀ :=
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) (continuous_apply 0)).mem_nhds hx₀
    have h2 : {x : Fin 2 → ℝ | (bSharpMat x ε).det ≠ 0} ∈ 𝓝 x₀ :=
      (continuousAt_bSharpMat_det (ε := ε) hx₀).eventually_ne hdet0
    exact Filter.inter_mem h1 h2
  have hU_ode : ∀ t : ℝ, ψ t ∈ U → HasDerivAt ψ (f (ψ t)) t := by
    intro t htU
    obtain ⟨hdiff, heq⟩ := hode t
    have hderiv_eq : deriv ψ t = f (ψ t) := by
      have hunit : IsUnit (bSharpMat (ψ t) ε).det := isUnit_iff_ne_zero.mpr htU.2
      calc deriv ψ t
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ deriv ψ t := (Matrix.one_mulVec _).symm
        _ = ((bSharpMat (ψ t) ε)⁻¹ * bSharpMat (ψ t) ε) *ᵥ deriv ψ t := by
            rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (bSharpMat (ψ t) ε)⁻¹ *ᵥ (bSharpMat (ψ t) ε *ᵥ deriv ψ t) := by
            rw [Matrix.mulVec_mulVec]
        _ = f (ψ t) := by rw [heq]; rfl
    rw [← hderiv_eq]
    exact hdiff.hasDerivAt
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htop.eventually hU_nhds)
  have hne_all : ∀ t : ℝ, ψ t ≠ x₀ := by
    let S : Set ℝ := {t : ℝ | ψ t = x₀}
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hode t).1.continuousAt
    have hS_closed : IsClosed S := isClosed_singleton.preimage hψ_cont
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₁ ht₁
      change ψ t₁ = x₀ at ht₁
      obtain ⟨K, V, hV, hK⟩ := hfc1.exists_lipschitzOnWith
      have hV_nhds : ψ ⁻¹' (U ∩ V) ∈ 𝓝 t₁ :=
        hψ_cont.continuousAt.preimage_mem_nhds (ht₁.symm ▸ Filter.inter_mem hU_nhds hV)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
      filter_upwards [Metric.ball_mem_nhds t₁ hδ_pos] with s hs
      exact ODE.eq_equilibrium_on_of_isOpen_isPreconnected_of_locallyLipschitz
        Metric.isOpen_ball (convex_ball t₁ δ).isPreconnected hf0 ⟨V, hV, K, hK⟩
        (fun r hr ↦ hU_ode r (hball hr).1) (Metric.mem_ball_self hδ_pos) ht₁ s hs
    have hS_empty : S = ∅ := by
      rcases isConnected_univ.2.subset_or_subset hS_open hS_closed.isOpen_compl
        disjoint_compl_right (fun t _ ↦ by
          by_cases h : t ∈ S
          · exact Or.inl h
          · exact Or.inr h) with hsub1 | hsub2
      · exfalso
        have hall : ψ = fun _ ↦ x₀ := funext fun t ↦ hsub1 (mem_univ t)
        exact (psiMinus_ne_psiPlus hq) (tendsto_nhds_unique hbot (hall ▸ tendsto_const_nhds))
      · rw [Set.eq_empty_iff_forall_notMem]
        intro t ht
        exact hsub2 (mem_univ t) ht
    intro t ht
    have : t ∈ S := ht
    rw [hS_empty] at this
    exact this
  exact ⟨T₀, fun t ht ↦ hU_ode t (hT₀ t ht), fun t _ ↦ hne_all t⟩

/-- **Universal coordinate-chart oscillation in the focus regime $\Omega_{\mathrm{focus}}$**:
whenever $(\varepsilon, \tilde{q}) \in \Omega_{\mathrm{focus}}$ and $\psi : \mathbb{R} \to \Psi$
is a planar dissipative shock profile connecting $\psi_-(\tilde{q})$ to $\psi_+(\tilde{q})$, for
every regular local coordinate chart
$\Phi : (\mathrm{Fin}\, 2 \to \mathbb{R}) \to (\mathrm{Fin}\, 2 \to \mathbb{R})$
differentiable at $\psi_+(\tilde{q})$ with bijective Jacobian, every coordinate $i \in \{0, 1\}$,
and every $T \in \mathbb{R}$, $t \mapsto \Phi(\psi(t))_i$ is neither monotone nor antitone on
$[T, \infty)$ (nor globally on $\mathbb{R}$). -/
theorem planar_shock_profile_oscillates_of_omegaFocus {ε qtilde : ℝ}
    (hp : (ε, qtilde) ∈ omegaFocus) {ψ : ℝ → Fin 2 → ℝ}
    (hprof : IsPlanarShockProfile ε qtilde ψ)
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ_diff : DifferentiableAt ℝ Φ (psiPlus qtilde))
    (hΦ_bij : Function.Bijective (fderiv ℝ Φ (psiPlus qtilde))) (i : Fin 2) :
    (∀ T : ℝ, ¬ MonotoneOn (fun t ↦ Φ (ψ t) i) (Ici T) ∧
      ¬ AntitoneOn (fun t ↦ Φ (ψ t) i) (Ici T)) ∧
    ¬ Monotone (fun t ↦ Φ (ψ t) i) ∧ ¬ Antitone (fun t ↦ Φ (ψ t) i) := by
  rcases hp.1 with ⟨hε, hq⟩
  obtain ⟨T₀, hderiv, hne⟩ := planar_shock_profile_eventual_ode_and_ne hε hq hprof
  have hdisc : (((bSharpMat (psiPlus qtilde) ε)⁻¹ *
      (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) • linMatA (psiPlus qtilde))).trace) ^ 2 <
      4 * (((bSharpMat (psiPlus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) • linMatA (psiPlus qtilde))).det) :=
    ((classification_psiPlus_node_focus.2.2.2.2.2.2.2.2.2.2.2 ⟨hε, hq⟩).1).mp hp
  have hf0 := planarVectorField_psiPlus (ε := ε) hq
  have hf' := hasFDerivAt_planarVectorField_psiPlus hε hq
  have hlim := hprof.2.2.1
  exact ⟨fun T ↦ ODE.not_coord_monotoneOn_of_planar_focus_finTwo
      hf0 hf' hdisc hderiv hne hlim hΦ_diff hΦ_bij i T,
    ODE.not_coord_monotone_of_planar_focus_finTwo
      hf0 hf' hdisc hderiv hne hlim hΦ_diff hΦ_bij i⟩

/-- Continuous linear embedding `(Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)` of planar states $(\psi^0, \psi^1)$
into 4D Godunov states $(\psi^0, \psi^1, 0, 0)$. -/
def embedPlanar4CLM : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) where
  toFun y := embedPlanar4 y
  map_add' y₁ y₂ := by
    ext α
    fin_cases α <;>
      simp [embedPlanar4_zero, embedPlanar4_one, embedPlanar4_two, embedPlanar4_three]
  map_smul' c y := by
    ext α
    fin_cases α <;>
      simp [embedPlanar4_zero, embedPlanar4_one, embedPlanar4_two, embedPlanar4_three]
  cont := by
    rw [continuous_pi_iff]
    intro α
    fin_cases α
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
    · exact continuous_const

/-- **Main Theorem 1 (, lines 138–140)**: For any sharply causal BDN dissipation
parameters $\eta, \mu, \nu > 0$ satisfying `\eqref{sharpCausal}` ($\mu \ge \frac{4}{3}\eta$ and
$\nu = (\frac{1}{3\eta} - \frac{1}{9\mu})^{-1}$), letting
$\varepsilon = \frac{4\eta}{3\mu} \in (0, 1]$,
there exists a non-empty open interval $(q_{\mathrm{lo}}, q_{\mathrm{hi}}) \subseteq (3/4, 1)$ of
normalized shock strengths $\tilde{q}$ (namely
$(\tilde{q}_1(\varepsilon), \tilde{q}_2(\varepsilon))$ for $\varepsilon < \hat{\varepsilon}$ and
$(\tilde{q}_1(\varepsilon), 1)$ for $\varepsilon \ge \hat{\varepsilon}$)
such that for every $\tilde{q} \in (q_{\mathrm{lo}}, q_{\mathrm{hi}})$:
1. $\psi_-(\tilde{q})$ and $\psi_+(\tilde{q})$ form a standing 1-Lax shock of the relativistic
   Euler equations (`fluxVec_eq_zero_iff_normalized`, `psiMinus_saddle_det`,
   `psiPlus_attractor_det_and_trace`);
2. $\psi_+(\tilde{q})$ is a stable focus of the linearization (`(ε, qtilde) ∈ omegaFocus`);
3. **Every** planar dissipative shock profile $\psi$ connecting $\psi_-(\tilde{q})$ to
   $\psi_+(\tilde{q})$ is oscillatory in every regular coordinate chart $\Phi$ at
   $\psi_+(\tilde{q})$ (neither monotone nor antitone on $[T, \infty)$ for any $T \in \mathbb{R}$,
   nor globally on $\mathbb{R}$), and **every** planar-slice 4D dissipative shock profile
   $\psi_4$ oscillates in the unscaled spatial coordinate $z$ in at least two distinct
   coordinates of any regular 4D coordinate chart $\Phi_4$ at
   $\mathrm{embedPlanar4}(\psi_+(\tilde{q}))$. -/
theorem main_oscillating_shock_profiles {η μ ν : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) (hcausal : IsSharplyCausalBDN η μ ν) :
    let ε := causalEps η μ
    ∃ q_lo q_hi : ℝ,
      3 / 4 ≤ q_lo ∧ q_lo < q_hi ∧ q_hi ≤ 1 ∧
      ∀ qtilde ∈ Ioo q_lo q_hi,
        qtilde ∈ Ioo (3 / 4 : ℝ) 1 ∧
        (ε, qtilde) ∈ omegaFocus ∧
        (eulerCharSpeedMinus (psiPlus qtilde) < 0 ∧
          0 < eulerCharSpeedMinus (psiMinus qtilde) ∧
          0 < eulerCharSpeedPlus (psiPlus qtilde) ∧
          0 < eulerCharSpeedPlus (psiMinus qtilde)) ∧
        (∀ ψ : ℝ → Fin 2 → ℝ, IsPlanarShockProfile ε qtilde ψ →
          ∀ (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
            DifferentiableAt ℝ Φ (psiPlus qtilde) →
            Function.Bijective (fderiv ℝ Φ (psiPlus qtilde)) →
            ∀ (i : Fin 2) (T : ℝ),
              ¬ MonotoneOn (fun t ↦ Φ (ψ t) i) (Ici T) ∧
              ¬ AntitoneOn (fun t ↦ Φ (ψ t) i) (Ici T)) ∧
        (∀ ψ4 : ℝ → Fin 4 → ℝ,
          (∀ z : ℝ, ψ4 z 2 = 0 ∧ ψ4 z 3 = 0) →
          IsDissipativeShockProfile4 η μ ν standingNormal4
            (embedPlanar4 (psiMinus qtilde)) (embedPlanar4 (psiPlus qtilde)) ψ4 →
          ∀ (Φ4 : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
            DifferentiableAt ℝ Φ4 (embedPlanar4 (psiPlus qtilde)) →
            Function.Bijective (fderiv ℝ Φ4 (embedPlanar4 (psiPlus qtilde))) →
            ∃ i j : Fin 4, i ≠ j ∧
              (∀ Z : ℝ,
                (¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) i) (Ici Z) ∧
                  ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) i) (Ici Z)) ∧
                (¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) j) (Ici Z) ∧
                  ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) j) (Ici Z))) ∧
              (¬ Monotone (fun z ↦ Φ4 (ψ4 z) i) ∧
                ¬ Antitone (fun z ↦ Φ4 (ψ4 z) i)) ∧
              (¬ Monotone (fun z ↦ Φ4 (ψ4 z) j) ∧
                ¬ Antitone (fun z ↦ Φ4 (ψ4 z) j))) := by
  intro ε
  have hε : ε ∈ Ioc 0 1 := ((isSharplyCausalBDN_iff hη hμ hν).mp hcausal).1
  have hq1_mem := sepCurve1_mem_Ioo hε
  have hbuild_for_qtilde : ∀ qtilde : ℝ,
      qtilde ∈ Ioo (3 / 4 : ℝ) 1 → (ε, qtilde) ∈ omegaFocus →
      qtilde ∈ Ioo (3 / 4 : ℝ) 1 ∧
      (ε, qtilde) ∈ omegaFocus ∧
      (eulerCharSpeedMinus (psiPlus qtilde) < 0 ∧
        0 < eulerCharSpeedMinus (psiMinus qtilde) ∧
        0 < eulerCharSpeedPlus (psiPlus qtilde) ∧
        0 < eulerCharSpeedPlus (psiMinus qtilde)) ∧
      (∀ ψ : ℝ → Fin 2 → ℝ, IsPlanarShockProfile ε qtilde ψ →
        ∀ (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
          DifferentiableAt ℝ Φ (psiPlus qtilde) →
          Function.Bijective (fderiv ℝ Φ (psiPlus qtilde)) →
          ∀ (i : Fin 2) (T : ℝ),
            ¬ MonotoneOn (fun t ↦ Φ (ψ t) i) (Ici T) ∧
            ¬ AntitoneOn (fun t ↦ Φ (ψ t) i) (Ici T)) ∧
      (∀ ψ4 : ℝ → Fin 4 → ℝ,
        (∀ z : ℝ, ψ4 z 2 = 0 ∧ ψ4 z 3 = 0) →
        IsDissipativeShockProfile4 η μ ν standingNormal4
          (embedPlanar4 (psiMinus qtilde)) (embedPlanar4 (psiPlus qtilde)) ψ4 →
        ∀ (Φ4 : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
          DifferentiableAt ℝ Φ4 (embedPlanar4 (psiPlus qtilde)) →
          Function.Bijective (fderiv ℝ Φ4 (embedPlanar4 (psiPlus qtilde))) →
          ∃ i j : Fin 4, i ≠ j ∧
            (∀ Z : ℝ,
              (¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) i) (Ici Z) ∧
                ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) i) (Ici Z)) ∧
              (¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) j) (Ici Z) ∧
                ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) j) (Ici Z))) ∧
            (¬ Monotone (fun z ↦ Φ4 (ψ4 z) i) ∧
              ¬ Antitone (fun z ↦ Φ4 (ψ4 z) i)) ∧
            (¬ Monotone (fun z ↦ Φ4 (ψ4 z) j) ∧
              ¬ Antitone (fun z ↦ Φ4 (ψ4 z) j))) := by
    intro qtilde hq hp
    have hlax : eulerCharSpeedMinus (psiPlus qtilde) < 0 ∧
        0 < eulerCharSpeedMinus (psiMinus qtilde) ∧
        0 < eulerCharSpeedPlus (psiPlus qtilde) ∧
        0 < eulerCharSpeedPlus (psiMinus qtilde) := by
      have hq_pos : 0 < qtilde := lt_trans (by norm_num) hq.1
      set q0 : ℝ := (Real.sqrt qtilde)⁻¹
      have hq0_pos : 0 < q0 := inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)
      have hq0_sq : q0 ^ 2 = qtilde⁻¹ := by
        dsimp [q0]
        rw [inv_pow, Real.sq_sqrt hq_pos.le]
      have hlo : (1 : ℝ) ^ 2 < q0 ^ 2 := by
        rw [one_pow, hq0_sq]
        exact one_lt_inv₀ hq_pos |>.mpr hq.2
      have hhi : q0 ^ 2 < (4 / 3 : ℝ) * (1 : ℝ) ^ 2 := by
        rw [one_pow, mul_one, hq0_sq, inv_lt_comm₀ hq_pos (by norm_num)]
        linarith [hq.1]
      obtain ⟨ψ_sup, ψ_sub, hne, hset, hright, _⟩ := lemmaRestPoints_full one_pos hlo hhi
      have hmem_m : psiMinus qtilde ∈ restPointSet q0 1 :=
        ⟨isTimelikeGodunov2_psiMinus hq, fluxVec_psiMinus_eq_zero hq⟩
      have hmem_p : psiPlus qtilde ∈ restPointSet q0 1 :=
        ⟨isTimelikeGodunov2_psiPlus hq, fluxVec_psiPlus_eq_zero hq⟩
      rw [hset] at hmem_m hmem_p
      obtain ⟨_, _, hlm_sub, hlm_sup, hlp_sub, hlp_sup⟩ := hright hq0_pos
      have hsub_eq : psiPlus qtilde = ψ_sub := by
        rcases hmem_p with h1 | h2
        · exfalso
          have hv1 : velV2 (psiPlus qtilde) ^ 2 < 1 / 2 := by
            rw [velV2_psiPlus_sq hq]; exact (vPlusSq_mem_Ioo hq).2
          have hv2 : 1 / 2 < velV2 ψ_sup ^ 2 := by
            by_contra hle
            push Not at hle
            have hneg : eulerCharSpeedMinus ψ_sup ≤ 0 := by
              rw [eulerCharSpeedMinus_def]
              have hden : 0 < 2 * velV2 ψ_sup ^ 2 + 3 := by positivity
              have hmem_sup : ψ_sup ∈ restPointSet q0 1 := by rw [hset]; simp
              have hu_sup : 0 < velU2 ψ_sup := velU2_pos hmem_sup.1
              have huv : velU2 ψ_sup ^ 2 = 1 + velV2 ψ_sup ^ 2 :=
                velU2_sq_eq_one_add_velV2_sq hmem_sup.1
              have hsq : (2 * velU2 ψ_sup * velV2 ψ_sup) ^ 2 ≤ Real.sqrt 3 ^ 2 := by
                rw [Real.sq_sqrt (by norm_num)]
                calc (2 * velU2 ψ_sup * velV2 ψ_sup) ^ 2
                  _ = 4 * velU2 ψ_sup ^ 2 * velV2 ψ_sup ^ 2 := by ring
                  _ = 4 * (1 + velV2 ψ_sup ^ 2) * velV2 ψ_sup ^ 2 := by rw [huv]
                  _ ≤ 3 := by nlinarith [sq_nonneg (velV2 ψ_sup ^ 2)]
              have hlt : 2 * velU2 ψ_sup * velV2 ψ_sup ≤ Real.sqrt 3 :=
                (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg 3)).mp hsq
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
            linarith
          rw [h1] at hv1
          linarith
        · exact h2
      have hsup_eq : psiMinus qtilde = ψ_sup := by
        rcases hmem_m with h1 | h2
        · exact h1
        · exfalso
          have hv1 : 1 / 2 < velV2 (psiMinus qtilde) ^ 2 := by
            rw [velV2_psiMinus_sq hq]; exact half_lt_vMinusSq hq
          have hv2 : velV2 ψ_sub ^ 2 < 1 / 2 := by
            by_contra hge
            push Not at hge
            have hpos : 0 ≤ eulerCharSpeedMinus ψ_sub := by
              rw [eulerCharSpeedMinus_def]
              have hden : 0 < 2 * velV2 ψ_sub ^ 2 + 3 := by positivity
              have hmem_sub : ψ_sub ∈ restPointSet q0 1 := by rw [hset]; simp
              have hu_sub : 0 < velU2 ψ_sub := velU2_pos hmem_sub.1
              have huv : velU2 ψ_sub ^ 2 = 1 + velV2 ψ_sub ^ 2 :=
                velU2_sq_eq_one_add_velV2_sq hmem_sub.1
              have hsq : Real.sqrt 3 ^ 2 ≤ (2 * velU2 ψ_sub * velV2 ψ_sub) ^ 2 := by
                rw [Real.sq_sqrt (by norm_num)]
                calc (3 : ℝ)
                  _ ≤ 4 * (1 + velV2 ψ_sub ^ 2) * velV2 ψ_sub ^ 2 := by
                      nlinarith [sq_nonneg (velV2 ψ_sub ^ 2 - 1 / 2)]
                  _ = 4 * velU2 ψ_sub ^ 2 * velV2 ψ_sub ^ 2 := by rw [huv]
                  _ = (2 * velU2 ψ_sub * velV2 ψ_sub) ^ 2 := by ring
              have hgt : Real.sqrt 3 ≤ 2 * velU2 ψ_sub * velV2 ψ_sub :=
                (sq_le_sq₀ (Real.sqrt_nonneg 3) (by positivity)).mp hsq
              exact div_nonneg (by linarith) hden.le
            linarith
          rw [h2] at hv1
          linarith
      rw [hsub_eq, hsup_eq]
      exact ⟨hlm_sub, hlm_sup, hlp_sub, hlp_sup⟩
    refine ⟨hq, hp, hlax, fun ψ hprof Φ hΦ_diff hΦ_bij i T ↦
        (planar_shock_profile_oscillates_of_omegaFocus hp hprof hΦ_diff hΦ_bij i).1 T,
      fun ψ4 hplanar hprof4 Φ4 hΦ4_diff hΦ4_bij ↦ ?_⟩
    let ψ := fun t i ↦ ![ψ4 (μ * t) 0, ψ4 (μ * t) 1] i
    have hprof2 : IsPlanarShockProfile ε qtilde ψ :=
      isDissipativeShockProfile4_to_planar hη hμ hν hcausal hq hplanar hprof4
    obtain ⟨T₀, hderiv, hne⟩ := planar_shock_profile_eventual_ode_and_ne hε hq hprof2
    have hdisc : (((bSharpMat (psiPlus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) • linMatA (psiPlus qtilde))).trace) ^ 2 <
        4 * (((bSharpMat (psiPlus qtilde) ε)⁻¹ *
          (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) • linMatA (psiPlus qtilde))).det) :=
      ((classification_psiPlus_node_focus.2.2.2.2.2.2.2.2.2.2.2 ⟨hε, hq⟩).1).mp hp
    have hι_inj : Function.Injective embedPlanar4CLM := by
      intro y₁ y₂ h
      ext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    have hcomp_eq : ∀ t : ℝ, embedPlanar4CLM (ψ t) = ψ4 (μ * t) := by
      intro t
      ext α
      fin_cases α <;>
        simp [embedPlanar4CLM, embedPlanar4_zero, embedPlanar4_one, embedPlanar4_two,
          embedPlanar4_three, ψ, (hplanar (μ * t)).1, (hplanar (μ * t)).2]
    obtain ⟨i, j, hij, hosc_t⟩ :=
      ODE.exists_two_coords_oscillate_of_planar_focus_embed_of_bijective
        (planarVectorField_psiPlus (ε := ε) hq)
        (hasFDerivAt_planarVectorField_psiPlus hε hq)
        hdisc hderiv hne hprof2.2.2.1 hι_inj hΦ4_diff hΦ4_bij
    have hosc_i : ∀ T : ℝ, ¬ MonotoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) i) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) i) (Ici T) := by
      intro T
      simpa only [hcomp_eq] using (hosc_t T).1
    have hosc_j : ∀ T : ℝ, ¬ MonotoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) j) (Ici T) ∧
        ¬ AntitoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) j) (Ici T) := by
      intro T
      simpa only [hcomp_eq] using (hosc_t T).2
    have hcoord_z : ∀ k : Fin 4,
        (∀ T : ℝ, ¬ MonotoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) k) (Ici T) ∧
          ¬ AntitoneOn (fun t ↦ Φ4 (ψ4 (μ * t)) k) (Ici T)) →
        (∀ Z : ℝ, ¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) k) (Ici Z) ∧
          ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) k) (Ici Z)) ∧
        ¬ Monotone (fun z ↦ Φ4 (ψ4 z) k) ∧ ¬ Antitone (fun z ↦ Φ4 (ψ4 z) k) := by
      intro k hosc_k
      have hmon_ici : ∀ Z : ℝ, ¬ MonotoneOn (fun z ↦ Φ4 (ψ4 z) k) (Ici Z) := by
        intro Z hmon
        refine (hosc_k (Z / μ)).1 fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
        have h1 : Z ≤ μ * t₁ := (div_le_iff₀' hμ).mp ht₁
        have h2 : Z ≤ μ * t₂ := (div_le_iff₀' hμ).mp ht₂
        exact hmon h1 h2 (mul_le_mul_of_nonneg_left hle hμ.le)
      have hant_ici : ∀ Z : ℝ, ¬ AntitoneOn (fun z ↦ Φ4 (ψ4 z) k) (Ici Z) := by
        intro Z hant
        refine (hosc_k (Z / μ)).2 fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
        have h1 : Z ≤ μ * t₁ := (div_le_iff₀' hμ).mp ht₁
        have h2 : Z ≤ μ * t₂ := (div_le_iff₀' hμ).mp ht₂
        exact hant h1 h2 (mul_le_mul_of_nonneg_left hle hμ.le)
      exact ⟨fun Z ↦ ⟨hmon_ici Z, hant_ici Z⟩,
        fun hmon ↦ hmon_ici 0 (hmon.monotoneOn (Ici 0)),
        fun hant ↦ hant_ici 0 (hant.antitoneOn (Ici 0))⟩
    exact ⟨i, j, hij, fun Z ↦ ⟨(hcoord_z i hosc_i).1 Z, (hcoord_z j hosc_j).1 Z⟩,
      (hcoord_z i hosc_i).2, (hcoord_z j hosc_j).2⟩
  by_cases hhat : ε < epsHat
  · have hq2_mem := sepCurve2_mem_Ioo ⟨hε.1, hhat⟩
    refine ⟨sepCurve1 ε, sepCurve2 ε, hq1_mem.1.le,
      sepCurve1_lt_sepCurve2 ⟨hε.1, hhat⟩, hq2_mem.2.le, fun qtilde hq_sub ↦ ?_⟩
    have hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1 :=
      ⟨hq1_mem.1.trans hq_sub.1, hq_sub.2.trans hq2_mem.2⟩
    have hp : (ε, qtilde) ∈ omegaFocus := ⟨⟨hε, hq⟩, hq_sub.1, fun _ ↦ hq_sub.2⟩
    exact hbuild_for_qtilde qtilde hq hp
  · refine ⟨sepCurve1 ε, 1, hq1_mem.1.le, hq1_mem.2, le_rfl, fun qtilde hq_sub ↦ ?_⟩
    have hq : qtilde ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hq1_mem.1.trans hq_sub.1, hq_sub.2⟩
    have hp : (ε, qtilde) ∈ omegaFocus := ⟨⟨hε, hq⟩, hq_sub.1, fun h ↦ absurd h hhat⟩
    exact hbuild_for_qtilde qtilde hq hp

/-- **Non-vacuity witnesses for Main Theorem 1**:
Instantiates `IsSharplyCausalBDN`, `omegaFocus`, and `main_oscillating_shock_profiles` on concrete
sharply causal parameters in both regimes of Theorem 2:
1. Sonic boundary $\varepsilon = 1$: $(\eta, \mu, \nu) = (1, 4/3, 4)$ with shock strength
   $\tilde{q} = 7/8 \in (49/64, 1)$;
2. Interior regime $\varepsilon = 1/2 < \hat{\varepsilon}$: $(\eta, \mu, \nu) = (3/8, 1, 9/7)$
   with shock strength $\tilde{q} = \frac{1}{2}(\tilde{q}_1(1/2) + \tilde{q}_2(1/2)) \in
   (\tilde{q}_1(1/2), \tilde{q}_2(1/2))$. -/
theorem main_oscillating_shock_profiles_witnesses :
    (IsSharplyCausalBDN 1 (4 / 3) 4 ∧ causalEps 1 (4 / 3) = 1 ∧
      ((1 : ℝ), (7 / 8 : ℝ)) ∈ omegaFocus) ∧
    (IsSharplyCausalBDN (3 / 8) 1 (9 / 7) ∧ causalEps (3 / 8) 1 = 1 / 2 ∧
      (1 / 2 : ℝ) < epsHat ∧
      ((1 / 2 : ℝ), (sepCurve1 (1 / 2) + sepCurve2 (1 / 2)) / 2) ∈ omegaFocus) := by
  have hc1 : IsSharplyCausalBDN 1 (4 / 3) 4 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have heps1 : causalEps 1 (4 / 3) = 1 := by
    rw [causalEps_def]; norm_num
  have hmem1 : ((1 : ℝ), (7 / 8 : ℝ)) ∈ omegaFocus := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
    · rw [sepCurve1_one]; norm_num
    · intro hlt
      linarith [epsHat_lt_one]
  have hc2 : IsSharplyCausalBDN (3 / 8) 1 (9 / 7) :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have heps2 : causalEps (3 / 8) 1 = 1 / 2 := by
    rw [causalEps_def]; norm_num
  have hlt_hat : (1 / 2 : ℝ) < epsHat := by
    linarith [epsHat_approx.1]
  have hε_ioc : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hq1 := sepCurve1_mem_Ioo hε_ioc
  have hq2 := sepCurve2_mem_Ioo ⟨by norm_num, hlt_hat⟩
  have hq12 := sepCurve1_lt_sepCurve2 ⟨by norm_num, hlt_hat⟩
  have hmem2 : ((1 / 2 : ℝ), (sepCurve1 (1 / 2) + sepCurve2 (1 / 2)) / 2) ∈ omegaFocus :=
    ⟨⟨hε_ioc, ⟨by linarith [hq1.1, hq12], by linarith [hq2.2, hq12]⟩⟩,
      by linarith [hq12], fun _ ↦ by linarith [hq12]⟩
  exact ⟨⟨hc1, heps1, hmem1⟩, ⟨hc2, heps2, hlt_hat, hmem2⟩⟩

end MainOscillationTheorem

end Papers.arxiv_2301_11743

end
