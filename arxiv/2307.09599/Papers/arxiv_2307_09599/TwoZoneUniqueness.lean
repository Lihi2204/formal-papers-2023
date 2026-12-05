module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.TwoZoneFlow

/-!
# Gronwall Lipschitz Dependence and Local Uniqueness for Two-Zone Periodic Solutions

Proves continuous dependence on initial values (`twoZone_init_lip`) and local uniqueness near a
simple zero of $F_0$ (`unique_twoZone_periodic_sol`) for two-zone piecewise-smooth systems
$$\dot{\rho} = G_j(\varepsilon, \theta, \rho) =
  \varepsilon F_j(\theta, \rho) + \varepsilon^2 R_j(\varepsilon, \theta, \rho)$$
on $[0, \tau] \cup [\tau, T]$ ($0 < \tau < T$), supporting Theorem 3 (`\label{aver-theo-2}`,
`main.tex:170-178`) of Abreu and Martins (`arXiv:2307.09599`).

## Main declarations

* `Papers.«arxiv-2307.09599».twoZone_init_lip`:
  Gronwall Lipschitz dependence of two-zone trajectories on initial states at $\theta = 0$.
* `Papers.«arxiv-2307.09599».unique_twoZone_periodic_sol`:
  local uniqueness of $T$-periodic two-zone crossing solutions near a simple zero $a$ of $F_0$.

## Source correspondence

* `main.tex`:
  - Section 2 (`\eqref{ns-aver-syst}`, `\eqref{ns-averaged-func}`, `\label{aver-theo-2}`,
    `main.tex:140-178`): local uniqueness of $T$-periodic crossing solutions.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-- Gronwall Lipschitz dependence of two-zone trajectories on initial values. -/
lemma twoZone_init_lip
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {τ T a δmax εdom KG : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hKG : 0 ≤ KG)
    (hG₁_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₂_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₁_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₁ ε θ) (Set.Icc (a - δmax) (a + δmax)))
    (hG₂_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₂ ε θ) (Set.Icc (a - δmax) (a + δmax)))
    {ε z₁ z₂ : ℝ} (hε : |ε| < εdom)
    {ρ₁ ρ₁' ρ₂ ρ₂' : ℝ → ℝ}
    (hρ₁_0 : ρ₁ 0 = z₁) (hρ₁'_0 : ρ₁' 0 = z₂)
    (hρ₁_c : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hρ₁'_c : ContinuousOn ρ₁' (Set.Icc 0 τ))
    (hρ₁_d : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G₁ ε θ (ρ₁ θ)) θ)
    (hρ₁'_d : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁' (G₁ ε θ (ρ₁' θ)) θ)
    (hρ₁_mem : ∀ θ ∈ Set.Icc 0 τ, ρ₁ θ ∈ Set.Icc (a - δmax) (a + δmax))
    (hρ₁'_mem : ∀ θ ∈ Set.Icc 0 τ, ρ₁' θ ∈ Set.Icc (a - δmax) (a + δmax))
    (hρ₂_τ : ρ₂ τ = ρ₁ τ) (hρ₂'_τ : ρ₂' τ = ρ₁' τ)
    (hρ₂_c : ContinuousOn ρ₂ (Set.Icc τ T)) (hρ₂'_c : ContinuousOn ρ₂' (Set.Icc τ T))
    (hρ₂_d : ∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G₂ ε θ (ρ₂ θ)) θ)
    (hρ₂'_d : ∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂' (G₂ ε θ (ρ₂' θ)) θ)
    (hρ₂_mem : ∀ θ ∈ Set.Icc τ T, ρ₂ θ ∈ Set.Icc (a - δmax) (a + δmax))
    (hρ₂'_mem : ∀ θ ∈ Set.Icc τ T, ρ₂' θ ∈ Set.Icc (a - δmax) (a + δmax)) :
    (∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - ρ₁' θ| ≤ Real.exp (|ε| * KG * T) * |z₁ - z₂|) ∧
    (∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₂' θ| ≤ Real.exp (2 * (|ε| * KG * T)) * |z₁ - z₂|) := by
  have hT : 0 < T := hτ.trans hτT
  have hK_nn : 0 ≤ |ε| * KG := mul_nonneg (abs_nonneg _) hKG
  have hT_nn : 0 ≤ T := hT.le
  have hG₁_sub : ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2)
      (Set.Icc 0 τ ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    (hG₁_cont ε hε).mono fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hτT.le⟩, hp.2⟩
  have hG₂_sub : ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2)
      (Set.Icc τ T ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    (hG₂_cont ε hε).mono fun p hp ↦ ⟨⟨hτ.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have h1 : ∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - ρ₁' θ| ≤ Real.exp (|ε| * KG * T) * |z₁ - z₂| := by
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun θ r ↦ G₁ ε θ r) (s := fun _ ↦ Set.Icc (a - δmax) (a + δmax))
      (K := Real.toNNReal (|ε| * KG)) (a := 0) (b := τ)
      (fun θ hθ ↦ hG₁_lip hε ⟨hθ.1, hθ.2.le.trans hτT.le⟩)
      hρ₁_c (hasDerivWithinAt_Ici_of_Ioo hτ hρ₁_c hρ₁_mem hG₁_sub hρ₁_d)
      (fun θ hθ ↦ hρ₁_mem θ ⟨hθ.1, hθ.2.le⟩)
      hρ₁'_c (hasDerivWithinAt_Ici_of_Ioo hτ hρ₁'_c hρ₁'_mem hG₁_sub hρ₁'_d)
      (fun θ hθ ↦ hρ₁'_mem θ ⟨hθ.1, hθ.2.le⟩) (le_rfl : dist (ρ₁ 0) (ρ₁' 0) ≤ dist (ρ₁ 0) (ρ₁' 0))
    intro θ hθ
    have h := hgron θ hθ
    rw [Real.dist_eq, Real.dist_eq, hρ₁_0, hρ₁'_0, sub_zero,
      Real.coe_toNNReal _ hK_nn, mul_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hθ.2.trans hτT.le) hK_nn)
  have h2 : ∀ θ ∈ Set.Icc τ T,
      |ρ₂ θ - ρ₂' θ| ≤ Real.exp (2 * (|ε| * KG * T)) * |z₁ - z₂| := by
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun θ r ↦ G₂ ε θ r) (s := fun _ ↦ Set.Icc (a - δmax) (a + δmax))
      (K := Real.toNNReal (|ε| * KG)) (a := τ) (b := T)
      (fun θ hθ ↦ hG₂_lip hε ⟨hτ.le.trans hθ.1, hθ.2.le⟩)
      hρ₂_c (hasDerivWithinAt_Ici_of_Ioo hτT hρ₂_c hρ₂_mem hG₂_sub hρ₂_d)
      (fun θ hθ ↦ hρ₂_mem θ ⟨hθ.1, hθ.2.le⟩)
      hρ₂'_c (hasDerivWithinAt_Ici_of_Ioo hτT hρ₂'_c hρ₂'_mem hG₂_sub hρ₂'_d)
      (fun θ hθ ↦ hρ₂'_mem θ ⟨hθ.1, hθ.2.le⟩)
      (le_rfl : dist (ρ₂ τ) (ρ₂' τ) ≤ dist (ρ₂ τ) (ρ₂' τ))
    intro θ hθ
    have h := hgron θ hθ
    rw [Real.dist_eq, Real.dist_eq, hρ₂_τ, hρ₂'_τ, Real.coe_toNNReal _ hK_nn] at h
    have hτ_bd := h1 τ ⟨hτ.le, le_rfl⟩
    calc
      |ρ₂ θ - ρ₂' θ| ≤ |ρ₁ τ - ρ₁' τ| * Real.exp (|ε| * KG * (θ - τ)) := h
      _ ≤ (Real.exp (|ε| * KG * T) * |z₁ - z₂|) * Real.exp (|ε| * KG * T) := by
          gcongr
          linarith [hθ.2, hτ]
      _ = Real.exp (2 * (|ε| * KG * T)) * |z₁ - z₂| := by
          rw [mul_right_comm, ← Real.exp_add]
          congr 2; ring
  exact ⟨h1, h2⟩

/-- Local uniqueness of $T$-periodic two-zone solutions near a simple root $a$ of $F_0$. -/
lemma unique_twoZone_periodic_sol
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {F₁ F₂ dF₁ dF₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ → ℝ → ℝ}
    {τ T a δmax εdom KF KR MdF : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hδmax : 0 < δmax) (hεdom : 0 < εdom)
    (hKF : 0 ≤ KF) (hKR : 0 ≤ KR) (hMdF : 0 ≤ MdF)
    (hG₁_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₁ ε θ r = ε * F₁ θ r + ε ^ 2 * R₁ ε θ r)
    (hG₂_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₂ ε θ r = ε * F₂ θ r + ε ^ 2 * R₂ ε θ r)
    (hG₁_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₂_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₁_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₁ θ) (dF₁ θ r) r)
    (hF₂_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₂ θ) (dF₂ θ r) r)
    (hF₁_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₁ θ r₁ - F₁ θ r₂| ≤ KF * |r₁ - r₂|)
    (hF₂_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₂ θ r₁ - F₂ θ r₂| ≤ KF * |r₁ - r₂|)
    (hR₁_lip : ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |R₁ ε θ r₁ - R₁ ε θ r₂| ≤ KR * |r₁ - r₂|)
    (hR₂_lip : ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |R₂ ε θ r₁ - R₂ ε θ r₂| ≤ KR * |r₁ - r₂|)
    (hdF₁_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₁ θ r| ≤ MdF)
    (hdF₂_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₂ θ r| ≤ MdF)
    (hf'_ne : (1 / T) * ((∫ θ in (0 : ℝ)..τ, dF₁ θ a) + (∫ θ in τ..T, dF₂ θ a)) ≠ 0) :
    ∃ δu ∈ Set.Ioo 0 (δmax / 2), ∃ εu > 0,
      ∀ ε : ℝ, 0 < |ε| → |ε| < εu →
        ∀ ρ₁ ρ₂ : ℝ → ℝ, IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ₁ →
          IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ₂ →
          (∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δu) (a + δu)) →
          (∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δu) (a + δu)) → ρ₁ = ρ₂ := by
  have hT : 0 < T := hτ.trans hτT
  let KG := KF + εdom * KR
  have hKG_nn : 0 ≤ KG := by positivity
  have hG₁_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₁ ε θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip hεdom hKF hKR hG₁_eq hF₁_lip hR₁_lip hε hθ
  have hG₂_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₂ ε θ) (Set.Icc (a - δmax) (a + δmax)) :=
    fun hε hθ ↦ twoZone_G_lip hεdom hKF hKR hG₂_eq hF₂_lip hR₂_lip hε hθ
  let f' := (1 / T) * ((∫ θ in (0 : ℝ)..τ, dF₁ θ a) + (∫ θ in τ..T, dF₂ θ a))
  have hf'_pos : 0 < |f'| := abs_pos.mpr hf'_ne
  let C₀ := Real.exp (2 * (εdom * KG * T))
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  let η := |f'| / (4 * C₀)
  have hη_pos : 0 < η := by positivity
  have hcomp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc1 := hcomp.uniformContinuousOn_of_continuous hdF₁_cont
  have huc2 := hcomp.uniformContinuousOn_of_continuous hdF₂_cont
  rw [Metric.uniformContinuousOn_iff] at huc1 huc2
  obtain ⟨δ₁, hδ₁_pos, huc1'⟩ := huc1 η hη_pos
  obtain ⟨δ₂, hδ₂_pos, huc2'⟩ := huc2 η hη_pos
  let δu := min (min (δ₁ / 2) (δ₂ / 2)) (δmax / 4)
  have hδu_pos : 0 < δu :=
    lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (by linarith [hδmax])
  have hδu_half : δu < δmax / 2 := by
    have : δu ≤ δmax / 4 := min_le_right _ _
    linarith [hδmax]
  let C₁ := C₀ * (KF + εdom * KR)
  let C₂ := MdF * C₁ * T + KR * C₀
  let εu := min εdom (|f'| / (4 * (C₂ + 1)))
  have hεu_pos : 0 < εu := lt_min hεdom (by
    have : 0 ≤ C₂ := by unfold C₂ C₁; positivity
    positivity)
  refine ⟨δu, ⟨hδu_pos, hδu_half⟩, εu, hεu_pos,
    fun ε hε_ne hε_lt ρ₁ ρ₂ hsol₁ hsol₂ hmem₁ hmem₂ ↦ ?_⟩
  have hε_dom : |ε| < εdom := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_c2 : |ε| < |f'| / (4 * (C₂ + 1)) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hmem₁_max : ∀ θ : ℝ, ρ₁ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith [(hmem₁ θ).1, hδu_half, hδmax], by linarith [(hmem₁ θ).2, hδu_half, hδmax]⟩
  have hmem₂_max : ∀ θ : ℝ, ρ₂ θ ∈ Set.Icc (a - δmax) (a + δmax) := fun θ ↦
    ⟨by linarith [(hmem₂ θ).1, hδu_half, hδmax], by linarith [(hmem₂ θ).2, hδu_half, hδmax]⟩
  obtain ⟨hlip1, hlip2⟩ := twoZone_init_lip hτ hτT hKG_nn hG₁_cont hG₂_cont
    hG₁_lip hG₂_lip hε_dom rfl rfl
    hsol₁.1.continuousOn hsol₂.1.continuousOn hsol₁.2.1 hsol₂.2.1
    (fun θ _ ↦ hmem₁_max θ) (fun θ _ ↦ hmem₂_max θ) rfl rfl
    hsol₁.1.continuousOn hsol₂.1.continuousOn hsol₁.2.2.1 hsol₂.2.2.1
    (fun θ _ ↦ hmem₁_max θ) (fun θ _ ↦ hmem₂_max θ)
  have hC₀_1 : Real.exp (|ε| * KG * T) ≤ C₀ := Real.exp_le_exp.mpr (by
    have h1 : |ε| * KG * T ≤ εdom * KG * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_dom.le hKG_nn) hT.le
    have h2 : 0 ≤ εdom * KG * T := by positivity
    linarith)
  have hC₀_2 : Real.exp (2 * (|ε| * KG * T)) ≤ C₀ := Real.exp_le_exp.mpr (by
    have h1 : |ε| * KG * T ≤ εdom * KG * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_dom.le hKG_nn) hT.le
    linarith)
  let z₁ := ρ₁ 0
  let z₂ := ρ₂ 0
  have hz_eq : z₁ = z₂ := by
    by_contra hzne
    have hz_pos : 0 < |z₁ - z₂| := abs_pos.mpr (sub_ne_zero.mpr hzne)
    have hshift1_θ : ∀ θ ∈ Set.Icc 0 τ,
        |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| ≤ |ε| * C₁ * θ * |z₁ - z₂| := by
      intro θ hθ
      have hint1 : IntervalIntegrable (fun s ↦ G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s))
          volume 0 θ := by
        have hcont1 : ContinuousOn (fun s ↦ G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s)) (Set.Icc 0 θ) :=
          ((hG₁_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₁.1.continuousOn)
            fun (s : ℝ) (hs : s ∈ Set.Icc 0 θ) ↦
              ⟨⟨hs.1, hs.2.trans (hθ.2.trans hτT.le)⟩, hmem₁_max s⟩).sub
          ((hG₁_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₂.1.continuousOn)
            fun (s : ℝ) (hs : s ∈ Set.Icc 0 θ) ↦
              ⟨⟨hs.1, hs.2.trans (hθ.2.trans hτT.le)⟩, hmem₂_max s⟩)
        exact hcont1.intervalIntegrable_of_Icc hθ.1
      have hftc : (ρ₁ θ - ρ₂ θ) - (z₁ - z₂) =
          ∫ s in (0 : ℝ)..θ, (G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s)) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
          (hsol₁.1.sub hsol₂.1).continuousOn
          (fun s hs ↦ (hsol₁.2.1 s ⟨hs.1, hs.2.trans_le hθ.2⟩).sub
            (hsol₂.2.1 s ⟨hs.1, hs.2.trans_le hθ.2⟩)) hint1).symm
      rw [hftc, ← Real.norm_eq_abs]
      calc
        ‖∫ s in (0 : ℝ)..θ, (G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s))‖
          ≤ (|ε| * C₁ * |z₁ - z₂|) * |θ - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Set.uIoc_of_le hθ.1] at hs
            rw [Real.norm_eq_abs]
            have hlip := (hG₁_lip hε_dom ⟨hs.1.le, hs.2.trans (hθ.2.trans hτT.le)⟩).dist_le_mul
              (ρ₁ s) (hmem₁_max s) (ρ₂ s) (hmem₂_max s)
            rw [Real.dist_eq, Real.dist_eq,
              Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hKG_nn)] at hlip
            have hs_bd := (hlip1 s ⟨hs.1.le, hs.2.trans hθ.2⟩).trans
              (mul_le_mul_of_nonneg_right hC₀_1 (abs_nonneg _))
            calc
              |G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s)| ≤ |ε| * KG * |ρ₁ s - ρ₂ s| := hlip
              _ ≤ |ε| * KG * (C₀ * |z₁ - z₂|) :=
                  mul_le_mul_of_nonneg_left hs_bd (mul_nonneg (abs_nonneg ε) hKG_nn)
              _ = |ε| * C₁ * |z₁ - z₂| := by dsimp only [C₁, KG]; ring
        _ = |ε| * C₁ * θ * |z₁ - z₂| := by rw [sub_zero, abs_of_nonneg hθ.1]; ring
    have hshift1 : ∀ θ ∈ Set.Icc 0 τ,
        |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| ≤ |ε| * C₁ * T * |z₁ - z₂| := by
      intro θ hθ
      have h0 : 0 ≤ |ε| * C₁ := by dsimp only [C₁]; positivity
      exact (hshift1_θ θ hθ).trans (by gcongr; exact hθ.2.trans hτT.le)
    have hshift2 : ∀ θ ∈ Set.Icc τ T,
        |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| ≤ |ε| * C₁ * T * |z₁ - z₂| := by
      intro θ hθ
      have hint2 : IntervalIntegrable (fun s ↦ G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s))
          volume τ θ := by
        have hcont2 : ContinuousOn (fun s ↦ G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s)) (Set.Icc τ θ) :=
          ((hG₂_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₁.1.continuousOn)
            fun (s : ℝ) (hs : s ∈ Set.Icc τ θ) ↦
              ⟨⟨hτ.le.trans hs.1, hs.2.trans hθ.2⟩, hmem₁_max s⟩).sub
          ((hG₂_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₂.1.continuousOn)
            fun (s : ℝ) (hs : s ∈ Set.Icc τ θ) ↦
              ⟨⟨hτ.le.trans hs.1, hs.2.trans hθ.2⟩, hmem₂_max s⟩)
        exact hcont2.intervalIntegrable_of_Icc hθ.1
      have hftc : (ρ₁ θ - ρ₂ θ) - (ρ₁ τ - ρ₂ τ) =
          ∫ s in τ..θ, (G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s)) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
          (hsol₁.1.sub hsol₂.1).continuousOn
          (fun s hs ↦ (hsol₁.2.2.1 s ⟨hs.1, hs.2.trans_le hθ.2⟩).sub
            (hsol₂.2.2.1 s ⟨hs.1, hs.2.trans_le hθ.2⟩)) hint2).symm
      have hseg : |(ρ₁ θ - ρ₂ θ) - (ρ₁ τ - ρ₂ τ)| ≤ |ε| * C₁ * (θ - τ) * |z₁ - z₂| := by
        rw [hftc, ← Real.norm_eq_abs]
        calc
          ‖∫ s in τ..θ, (G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s))‖
            ≤ (|ε| * C₁ * |z₁ - z₂|) * |θ - τ| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
              rw [Set.uIoc_of_le hθ.1] at hs
              rw [Real.norm_eq_abs]
              have hlip := (hG₂_lip hε_dom ⟨hτ.le.trans hs.1.le, hs.2.trans hθ.2⟩).dist_le_mul
                (ρ₁ s) (hmem₁_max s) (ρ₂ s) (hmem₂_max s)
              rw [Real.dist_eq, Real.dist_eq,
                Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hKG_nn)] at hlip
              have hs_bd := (hlip2 s ⟨hs.1.le, hs.2.trans hθ.2⟩).trans
                (mul_le_mul_of_nonneg_right hC₀_2 (abs_nonneg _))
              calc
                |G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s)| ≤ |ε| * KG * |ρ₁ s - ρ₂ s| := hlip
                _ ≤ |ε| * KG * (C₀ * |z₁ - z₂|) :=
                    mul_le_mul_of_nonneg_left hs_bd (mul_nonneg (abs_nonneg ε) hKG_nn)
                _ = |ε| * C₁ * |z₁ - z₂| := by dsimp only [C₁, KG]; ring
          _ = |ε| * C₁ * (θ - τ) * |z₁ - z₂| := by
              rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]; ring
      have hτ_pt := hshift1_θ τ ⟨hτ.le, le_rfl⟩
      calc
        |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| =
            |((ρ₁ θ - ρ₂ θ) - (ρ₁ τ - ρ₂ τ)) + ((ρ₁ τ - ρ₂ τ) - (z₁ - z₂))| := by ring_nf
        _ ≤ |(ρ₁ θ - ρ₂ θ) - (ρ₁ τ - ρ₂ τ)| + |(ρ₁ τ - ρ₂ τ) - (z₁ - z₂)| := abs_add_le _ _
        _ ≤ |ε| * C₁ * (θ - τ) * |z₁ - z₂| + |ε| * C₁ * τ * |z₁ - z₂| := add_le_add hseg hτ_pt
        _ = |ε| * C₁ * θ * |z₁ - z₂| := by ring
        _ ≤ |ε| * C₁ * T * |z₁ - z₂| := by
            have : 0 ≤ |ε| * C₁ := by dsimp only [C₁]; positivity
            gcongr; exact hθ.2
    have hF₁_var : ∀ θ ∈ Set.Icc 0 τ,
        |F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (z₁ - z₂)| ≤
          (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by
      intro θ hθ
      have hθT : θ ∈ Set.Icc 0 T := ⟨hθ.1, hθ.2.trans hτT.le⟩
      have hdF_bd : ∀ r ∈ Set.Icc (a - δu) (a + δu), |dF₁ θ r - dF₁ θ a| ≤ η := by
        intro r hr
        have hdist : dist (θ, r) (θ, a) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
          have h1 : δu ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by linarith [hr.1, h1, hδ₁_pos], by linarith [hr.2, h1, hδ₁_pos]⟩
        have h := huc1' (θ, r) ⟨hθT, ⟨by linarith [hr.1, hδu_half, hδmax],
          by linarith [hr.2, hδu_half, hδmax]⟩⟩ (θ, a) ⟨hθT, ⟨by linarith [hδmax],
          by linarith [hδmax]⟩⟩ hdist
        rw [Real.dist_eq] at h; exact h.le
      have hmvt : |F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (ρ₁ θ - ρ₂ θ)| ≤
          η * |ρ₁ θ - ρ₂ θ| := by
        have hconv : Convex ℝ (Set.Icc (a - δu) (a + δu)) := convex_Icc _ _
        have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r ↦ F₁ θ r - dF₁ θ a * r) (f' := fun r ↦ dF₁ θ r - dF₁ θ a)
          (fun r hr ↦ ((hF₁_deriv θ hθT r ⟨by linarith [hr.1, hδu_half, hδmax],
            by linarith [hr.2, hδu_half, hδmax]⟩).sub
            ((hasDerivAt_id r).const_mul (dF₁ θ a)) |>.congr_deriv (by ring)).hasDerivWithinAt)
          (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hdF_bd r hr) (hmem₂ θ) (hmem₁ θ)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
        have hrew : (F₁ θ (ρ₁ θ) - dF₁ θ a * ρ₁ θ) - (F₁ θ (ρ₂ θ) - dF₁ θ a * ρ₂ θ) =
            F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (ρ₁ θ - ρ₂ θ) := by ring
        rwa [hrew] at h
      have hρ_bd := (hlip1 θ hθ).trans (mul_le_mul_of_nonneg_right hC₀_1 (abs_nonneg _))
      calc
        |F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (z₁ - z₂)|
          = |(F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (ρ₁ θ - ρ₂ θ)) +
              dF₁ θ a * ((ρ₁ θ - ρ₂ θ) - (z₁ - z₂))| := by ring_nf
        _ ≤ |F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (ρ₁ θ - ρ₂ θ)| +
              |dF₁ θ a| * |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| := by
              calc
                _ ≤ |F₁ θ (ρ₁ θ) - F₁ θ (ρ₂ θ) - dF₁ θ a * (ρ₁ θ - ρ₂ θ)| +
                      |dF₁ θ a * ((ρ₁ θ - ρ₂ θ) - (z₁ - z₂))| := abs_add_le _ _
                _ = _ := by rw [abs_mul]
        _ ≤ η * (C₀ * |z₁ - z₂|) + MdF * (|ε| * C₁ * T * |z₁ - z₂|) := by
              have h1 := hmvt.trans (mul_le_mul_of_nonneg_left hρ_bd hη_pos.le)
              have h2 := mul_le_mul (hdF₁_bd θ hθT a ⟨by linarith [hδmax],
                by linarith [hδmax]⟩) (hshift1 θ hθ) (abs_nonneg _) hMdF
              exact add_le_add h1 h2
        _ = (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by ring
    have hF₂_var : ∀ θ ∈ Set.Icc τ T,
        |F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (z₁ - z₂)| ≤
          (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by
      intro θ hθ
      have hθT : θ ∈ Set.Icc 0 T := ⟨hτ.le.trans hθ.1, hθ.2⟩
      have hdF_bd : ∀ r ∈ Set.Icc (a - δu) (a + δu), |dF₂ θ r - dF₂ θ a| ≤ η := by
        intro r hr
        have hdist : dist (θ, r) (θ, a) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
          have h2 : δu ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          exact ⟨by linarith [hr.1, h2, hδ₂_pos], by linarith [hr.2, h2, hδ₂_pos]⟩
        have h := huc2' (θ, r) ⟨hθT, ⟨by linarith [hr.1, hδu_half, hδmax],
          by linarith [hr.2, hδu_half, hδmax]⟩⟩ (θ, a) ⟨hθT, ⟨by linarith [hδmax],
          by linarith [hδmax]⟩⟩ hdist
        rw [Real.dist_eq] at h; exact h.le
      have hmvt : |F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (ρ₁ θ - ρ₂ θ)| ≤
          η * |ρ₁ θ - ρ₂ θ| := by
        have hconv : Convex ℝ (Set.Icc (a - δu) (a + δu)) := convex_Icc _ _
        have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r ↦ F₂ θ r - dF₂ θ a * r) (f' := fun r ↦ dF₂ θ r - dF₂ θ a)
          (fun r hr ↦ ((hF₂_deriv θ hθT r ⟨by linarith [hr.1, hδu_half, hδmax],
            by linarith [hr.2, hδu_half, hδmax]⟩).sub
            ((hasDerivAt_id r).const_mul (dF₂ θ a)) |>.congr_deriv (by ring)).hasDerivWithinAt)
          (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hdF_bd r hr) (hmem₂ θ) (hmem₁ θ)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
        have hrew : (F₂ θ (ρ₁ θ) - dF₂ θ a * ρ₁ θ) - (F₂ θ (ρ₂ θ) - dF₂ θ a * ρ₂ θ) =
            F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (ρ₁ θ - ρ₂ θ) := by ring
        rwa [hrew] at h
      have hρ_bd := (hlip2 θ hθ).trans (mul_le_mul_of_nonneg_right hC₀_2 (abs_nonneg _))
      calc
        |F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (z₁ - z₂)|
          = |(F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (ρ₁ θ - ρ₂ θ)) +
              dF₂ θ a * ((ρ₁ θ - ρ₂ θ) - (z₁ - z₂))| := by ring_nf
        _ ≤ |F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (ρ₁ θ - ρ₂ θ)| +
              |dF₂ θ a| * |(ρ₁ θ - ρ₂ θ) - (z₁ - z₂)| := by
              calc
                _ ≤ |F₂ θ (ρ₁ θ) - F₂ θ (ρ₂ θ) - dF₂ θ a * (ρ₁ θ - ρ₂ θ)| +
                      |dF₂ θ a * ((ρ₁ θ - ρ₂ θ) - (z₁ - z₂))| := abs_add_le _ _
                _ = _ := by rw [abs_mul]
        _ ≤ η * (C₀ * |z₁ - z₂|) + MdF * (|ε| * C₁ * T * |z₁ - z₂|) := by
              have h1 := hmvt.trans (mul_le_mul_of_nonneg_left hρ_bd hη_pos.le)
              have h2 := mul_le_mul (hdF₂_bd θ hθT a ⟨by linarith [hδmax],
                by linarith [hδmax]⟩) (hshift2 θ hθ) (abs_nonneg _) hMdF
              exact add_le_add h1 h2
        _ = (η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂| := by ring
    have hper1 : ρ₁ T = z₁ := by
      have := hsol₁.2.2.2 0; simpa [zero_add] using this
    have hper2 : ρ₂ T = z₂ := by
      have := hsol₂.2.2.2 0; simpa [zero_add] using this
    have hint_G1 : IntervalIntegrable (fun s ↦ G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s))
        volume 0 τ := by
      refine (((hG₁_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₁.1.continuousOn)
        fun (s : ℝ) (hs : s ∈ Set.Icc 0 τ) ↦ ⟨⟨hs.1, hs.2.trans hτT.le⟩, hmem₁_max s⟩).sub
        ((hG₁_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₂.1.continuousOn)
        fun (s : ℝ) (hs : s ∈ Set.Icc 0 τ) ↦
          ⟨⟨hs.1, hs.2.trans hτT.le⟩, hmem₂_max s⟩)).intervalIntegrable_of_Icc hτ.le
    have hint_G2 : IntervalIntegrable (fun s ↦ G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s))
        volume τ T := by
      refine (((hG₂_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₁.1.continuousOn)
        fun (s : ℝ) (hs : s ∈ Set.Icc τ T) ↦ ⟨⟨hτ.le.trans hs.1, hs.2⟩, hmem₁_max s⟩).sub
        ((hG₂_cont ε hε_dom).comp (continuousOn_id.prodMk hsol₂.1.continuousOn)
        fun (s : ℝ) (hs : s ∈ Set.Icc τ T) ↦
          ⟨⟨hτ.le.trans hs.1, hs.2⟩, hmem₂_max s⟩)).intervalIntegrable_of_Icc hτT.le
    have hint_dF1 : IntervalIntegrable (fun s ↦ ε * (dF₁ s a * (z₁ - z₂))) volume 0 τ :=
      (((hdF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun (s : ℝ) (hs : s ∈ Set.Icc 0 τ) ↦
            ⟨⟨hs.1, hs.2.trans hτT.le⟩, ⟨by linarith [hδmax], by linarith [hδmax]⟩⟩).mul_const
        (z₁ - z₂)).const_mul ε).intervalIntegrable_of_Icc hτ.le
    have hint_dF2 : IntervalIntegrable (fun s ↦ ε * (dF₂ s a * (z₁ - z₂))) volume τ T :=
      (((hdF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun (s : ℝ) (hs : s ∈ Set.Icc τ T) ↦
            ⟨⟨hτ.le.trans hs.1, hs.2⟩, ⟨by linarith [hδmax], by linarith [hδmax]⟩⟩).mul_const
        (z₁ - z₂)).const_mul ε).intervalIntegrable_of_Icc hτT.le
    have hftc_z1 : (ρ₁ τ - ρ₂ τ) - (z₁ - z₂) =
        ∫ s in (0 : ℝ)..τ, (G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
        (hsol₁.1.sub hsol₂.1).continuousOn
        (fun s hs ↦ (hsol₁.2.1 s hs).sub (hsol₂.2.1 s hs)) hint_G1).symm
    have hftc_z2 : (z₁ - z₂) - (ρ₁ τ - ρ₂ τ) =
        ∫ s in τ..T, (G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s)) := by
      rw [← hper1, ← hper2]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτT.le
        (hsol₁.1.sub hsol₂.1).continuousOn
        (fun s hs ↦ (hsol₁.2.2.1 s hs).sub (hsol₂.2.2.1 s hs)) hint_G2).symm
    have htot1 :
        |(ρ₁ τ - ρ₂ τ) - (z₁ - z₂) -
          ∫ s in (0 : ℝ)..τ, ε * (dF₁ s a * (z₁ - z₂))| ≤
        τ * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
      rw [hftc_z1, ← intervalIntegral.integral_sub hint_G1 hint_dF1, ← Real.norm_eq_abs]
      calc
        ‖∫ s in (0 : ℝ)..τ, ((G₁ ε s (ρ₁ s) - G₁ ε s (ρ₂ s)) - ε * (dF₁ s a * (z₁ - z₂)))‖
          ≤ ((|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂|) * |τ - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Set.uIoc_of_le hτ.le] at hs
            have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hτT.le⟩
            have hs1 : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs, hG₁_eq ε s (ρ₁ s) hε_dom hsT (hmem₁_max s),
              hG₁_eq ε s (ρ₂ s) hε_dom hsT (hmem₂_max s)]
            have hrew : ((ε * F₁ s (ρ₁ s) + ε ^ 2 * R₁ ε s (ρ₁ s)) -
                (ε * F₁ s (ρ₂ s) + ε ^ 2 * R₁ ε s (ρ₂ s))) - ε * (dF₁ s a * (z₁ - z₂)) =
                ε * (F₁ s (ρ₁ s) - F₁ s (ρ₂ s) - dF₁ s a * (z₁ - z₂)) +
                ε ^ 2 * (R₁ ε s (ρ₁ s) - R₁ ε s (ρ₂ s)) := by ring
            rw [hrew]
            calc
              |ε * (F₁ s (ρ₁ s) - F₁ s (ρ₂ s) - dF₁ s a * (z₁ - z₂)) +
                  ε ^ 2 * (R₁ ε s (ρ₁ s) - R₁ ε s (ρ₂ s))|
                ≤ |ε| * |F₁ s (ρ₁ s) - F₁ s (ρ₂ s) - dF₁ s a * (z₁ - z₂)| +
                    |ε| ^ 2 * |R₁ ε s (ρ₁ s) - R₁ ε s (ρ₂ s)| := by
                    calc
                      _ ≤ |ε * (F₁ s (ρ₁ s) - F₁ s (ρ₂ s) - dF₁ s a * (z₁ - z₂))| +
                            |ε ^ 2 * (R₁ ε s (ρ₁ s) - R₁ ε s (ρ₂ s))| := abs_add_le _ _
                      _ = _ := by rw [abs_mul, abs_mul, abs_pow]
              _ ≤ |ε| * ((η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂|) +
                    |ε| ^ 2 * (KR * (C₀ * |z₁ - z₂|)) := by
                    have h1 := mul_le_mul_of_nonneg_left (hF₁_var s hs1) (abs_nonneg ε)
                    have hs_bd := (hlip1 s hs1).trans
                      (mul_le_mul_of_nonneg_right hC₀_1 (abs_nonneg _))
                    have h2 := mul_le_mul_of_nonneg_left
                      ((hR₁_lip ε s hε_dom hsT (ρ₁ s) (hmem₁_max s) (ρ₂ s) (hmem₂_max s)).trans
                        (mul_le_mul_of_nonneg_left hs_bd hKR)) (sq_nonneg |ε|)
                    exact add_le_add h1 h2
              _ = (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
                    have h1 : |ε| ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) =
                        ε ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) := by rw [sq_abs]
                    have h2 : |ε| ^ 2 * (KR * C₀ * |z₁ - z₂|) =
                        ε ^ 2 * (KR * C₀ * |z₁ - z₂|) := by rw [sq_abs]
                    dsimp only [C₂]
                    linarith [show |ε| * ((η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂|) +
                        |ε| ^ 2 * (KR * (C₀ * |z₁ - z₂|)) =
                        |ε| * η * C₀ * |z₁ - z₂| + |ε| ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) +
                        |ε| ^ 2 * (KR * C₀ * |z₁ - z₂|) by ring,
                      show (|ε| * (η * C₀) + ε ^ 2 * (MdF * C₁ * T + KR * C₀)) * |z₁ - z₂| =
                        |ε| * η * C₀ * |z₁ - z₂| + ε ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) +
                        ε ^ 2 * (KR * C₀ * |z₁ - z₂|) by ring]
        _ = τ * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
            rw [sub_zero, abs_of_nonneg hτ.le]; ring
    have htot2 : |(z₁ - z₂) - (ρ₁ τ - ρ₂ τ) - ∫ s in τ..T, ε * (dF₂ s a * (z₁ - z₂))| ≤
        (T - τ) * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
      rw [hftc_z2, ← intervalIntegral.integral_sub hint_G2 hint_dF2, ← Real.norm_eq_abs]
      calc
        ‖∫ s in τ..T, ((G₂ ε s (ρ₁ s) - G₂ ε s (ρ₂ s)) - ε * (dF₂ s a * (z₁ - z₂)))‖
          ≤ ((|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂|) * |T - τ| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Set.uIoc_of_le hτT.le] at hs
            have hsT : s ∈ Set.Icc 0 T := ⟨hτ.le.trans hs.1.le, hs.2⟩
            have hs2 : s ∈ Set.Icc τ T := ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs, hG₂_eq ε s (ρ₁ s) hε_dom hsT (hmem₁_max s),
              hG₂_eq ε s (ρ₂ s) hε_dom hsT (hmem₂_max s)]
            have hrew : ((ε * F₂ s (ρ₁ s) + ε ^ 2 * R₂ ε s (ρ₁ s)) -
                (ε * F₂ s (ρ₂ s) + ε ^ 2 * R₂ ε s (ρ₂ s))) - ε * (dF₂ s a * (z₁ - z₂)) =
                ε * (F₂ s (ρ₁ s) - F₂ s (ρ₂ s) - dF₂ s a * (z₁ - z₂)) +
                ε ^ 2 * (R₂ ε s (ρ₁ s) - R₂ ε s (ρ₂ s)) := by ring
            rw [hrew]
            calc
              |ε * (F₂ s (ρ₁ s) - F₂ s (ρ₂ s) - dF₂ s a * (z₁ - z₂)) +
                  ε ^ 2 * (R₂ ε s (ρ₁ s) - R₂ ε s (ρ₂ s))|
                ≤ |ε| * |F₂ s (ρ₁ s) - F₂ s (ρ₂ s) - dF₂ s a * (z₁ - z₂)| +
                    |ε| ^ 2 * |R₂ ε s (ρ₁ s) - R₂ ε s (ρ₂ s)| := by
                    calc
                      _ ≤ |ε * (F₂ s (ρ₁ s) - F₂ s (ρ₂ s) - dF₂ s a * (z₁ - z₂))| +
                            |ε ^ 2 * (R₂ ε s (ρ₁ s) - R₂ ε s (ρ₂ s))| := abs_add_le _ _
                      _ = _ := by rw [abs_mul, abs_mul, abs_pow]
              _ ≤ |ε| * ((η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂|) +
                    |ε| ^ 2 * (KR * (C₀ * |z₁ - z₂|)) := by
                    have h1 := mul_le_mul_of_nonneg_left (hF₂_var s hs2) (abs_nonneg ε)
                    have hs_bd := (hlip2 s hs2).trans
                      (mul_le_mul_of_nonneg_right hC₀_2 (abs_nonneg _))
                    have h2 := mul_le_mul_of_nonneg_left
                      ((hR₂_lip ε s hε_dom hsT (ρ₁ s) (hmem₁_max s) (ρ₂ s) (hmem₂_max s)).trans
                        (mul_le_mul_of_nonneg_left hs_bd hKR)) (sq_nonneg |ε|)
                    exact add_le_add h1 h2
              _ = (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
                    have h1 : |ε| ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) =
                        ε ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) := by rw [sq_abs]
                    have h2 : |ε| ^ 2 * (KR * C₀ * |z₁ - z₂|) =
                        ε ^ 2 * (KR * C₀ * |z₁ - z₂|) := by rw [sq_abs]
                    dsimp only [C₂]
                    linarith [show |ε| * ((η * C₀ + MdF * (|ε| * C₁ * T)) * |z₁ - z₂|) +
                        |ε| ^ 2 * (KR * (C₀ * |z₁ - z₂|)) =
                        |ε| * η * C₀ * |z₁ - z₂| + |ε| ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) +
                        |ε| ^ 2 * (KR * C₀ * |z₁ - z₂|) by ring,
                      show (|ε| * (η * C₀) + ε ^ 2 * (MdF * C₁ * T + KR * C₀)) * |z₁ - z₂| =
                        |ε| * η * C₀ * |z₁ - z₂| + ε ^ 2 * (MdF * C₁ * T * |z₁ - z₂|) +
                        ε ^ 2 * (KR * C₀ * |z₁ - z₂|) by ring]
        _ = (T - τ) * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hτT.le)]; ring
    have hsum_int : (∫ s in (0 : ℝ)..τ, ε * (dF₁ s a * (z₁ - z₂))) +
        (∫ s in τ..T, ε * (dF₂ s a * (z₁ - z₂))) = ε * T * f' * (z₁ - z₂) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      dsimp only [f']
      have hTne : T ≠ 0 := hT.ne'
      field_simp [hTne]
    have hcontr : |ε * T * f' * (z₁ - z₂)| ≤
        T * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| := by
      have hid : -(ε * T * f' * (z₁ - z₂)) =
          ((ρ₁ τ - ρ₂ τ) - (z₁ - z₂) - ∫ s in (0 : ℝ)..τ, ε * (dF₁ s a * (z₁ - z₂))) +
          ((z₁ - z₂) - (ρ₁ τ - ρ₂ τ) - ∫ s in τ..T, ε * (dF₂ s a * (z₁ - z₂))) := by
        linarith [hsum_int]
      have habs := abs_add_le
        ((ρ₁ τ - ρ₂ τ) - (z₁ - z₂) - ∫ s in (0 : ℝ)..τ, ε * (dF₁ s a * (z₁ - z₂)))
        ((z₁ - z₂) - (ρ₁ τ - ρ₂ τ) - ∫ s in τ..T, ε * (dF₂ s a * (z₁ - z₂)))
      rw [← hid, abs_neg] at habs
      linarith [habs, htot1, htot2,
        show τ * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| +
            (T - τ) * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| =
          T * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| by ring]
    have hlhs : |ε * T * f' * (z₁ - z₂)| = |ε| * T * |f'| * |z₁ - z₂| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hT.le]
    have hrhs_lt : |ε| * (η * C₀) + ε ^ 2 * C₂ < |ε| * |f'| / 2 := by
      have hηC : η * C₀ = |f'| / 4 := by
        dsimp only [η]; field_simp [hC₀_pos.ne']
      have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂, C₁]; positivity
      have hεC2 : |ε| * C₂ < |f'| / 4 := by
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₂ + 1))).mp hε_c2
        nlinarith [abs_nonneg ε]
      have hsq : ε ^ 2 * C₂ = |ε| * (|ε| * C₂) := by rw [← sq_abs, sq]; ring
      have hlt2 : |ε| * (|ε| * C₂) < |ε| * (|f'| / 4) := mul_lt_mul_of_pos_left hεC2 hε_ne
      rw [hηC, hsq]
      linarith [show |ε| * (|f'| / 4) + |ε| * (|f'| / 4) = |ε| * |f'| / 2 by ring]
    rw [hlhs] at hcontr
    have hT_pos : 0 < T := hT
    have h1 : T * (|ε| * (η * C₀) + ε ^ 2 * C₂) * |z₁ - z₂| <
        T * (|ε| * |f'| / 2) * |z₁ - z₂| :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrhs_lt hT_pos) hz_pos
    have hpos : 0 < |ε| * T * |f'| * |z₁ - z₂| :=
      mul_pos (mul_pos (mul_pos hε_ne hT_pos) hf'_pos) hz_pos
    have h2 : T * (|ε| * |f'| / 2) * |z₁ - z₂| < |ε| * T * |f'| * |z₁ - z₂| := by
      linarith [show T * (|ε| * |f'| / 2) * |z₁ - z₂| =
        (|ε| * T * |f'| * |z₁ - z₂|) / 2 by ring]
    linarith
  funext θ
  have heq_Icc1 : ∀ s ∈ Set.Icc 0 τ, ρ₁ s = ρ₂ s := fun s hs ↦ by
    have h := hlip1 s hs
    change |ρ₁ s - ρ₂ s| ≤ Real.exp (|ε| * KG * T) * |z₁ - z₂| at h
    rw [hz_eq, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have heq_Icc2 : ∀ s ∈ Set.Icc τ T, ρ₁ s = ρ₂ s := fun s hs ↦ by
    have h := hlip2 s hs
    change |ρ₁ s - ρ₂ s| ≤ Real.exp (2 * (|ε| * KG * T)) * |z₁ - z₂| at h
    rw [hz_eq, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have hT_pos : 0 < T := hT
  have hper_shift : ∀ (ρ : ℝ → ℝ) (n : ℤ) (x : ℝ),
      (∀ t, ρ (t + T) = ρ t) → ρ (x + (n : ℝ) * T) = ρ x := by
    intro ρ n x hp
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
        push_cast at ih ⊢
        have hrew : x + ((i : ℝ) + 1) * T = (x + (i : ℝ) * T) + T := by ring
        rw [hrew, hp, ih]
    | pred i ih =>
        push_cast at ih ⊢
        have hrew : x + (-(i : ℝ) - 1) * T + T = x + (-(i : ℝ)) * T := by ring
        rw [← hp, hrew, ih]
  let k : ℤ := ⌊θ / T⌋
  let s := θ - (k : ℝ) * T
  have hs_mem : s ∈ Set.Icc 0 T := by
    have hfl1 := (le_div_iff₀ hT_pos).mp (Int.floor_le (θ / T))
    have hfl2 := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (θ / T))
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hθ_eq : θ = s + (k : ℝ) * T := by dsimp only [s]; ring
  rw [hθ_eq, hper_shift ρ₁ k s hsol₁.2.2.2, hper_shift ρ₂ k s hsol₂.2.2.2]
  rcases le_total s τ with hle | hge
  · exact heq_Icc1 s ⟨hs_mem.1, hle⟩
  · exact heq_Icc2 s ⟨hge, hs_mem.2⟩

end Papers.arxiv_2307_09599
