
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_03809.ConicModels
public import Mathlib.Analysis.Convex.Gauge

/-!
# Comparisons for Sector Areas and Inscribed Triangles

This module formalizes Section 4 (`\label{sec:Area_comp}`, lines 965–1106) and Introduction
Theorem A (`\label{introthmA}`, lines 204–239) of Ralph Howard, *"Shur type comparison theorems
for affine curves with application to lattice point estimates"*, `arXiv:2302.03809v1`
(`affine_lattice.tex`).

## Main Results

- `IsPositivelyOrientedConvexBoundaryArc`, `chord_tangent_det_pos_of_convexBoundary`:
  Hahn–Banach supporting-line argument establishing $(c(s) - c(a)) \wedge c'(s) > 0$ for every
  injective affine unit-speed arc $c : [a, b] \to \partial D$ positively oriented around a convex
  open set $D \subseteq \mathbb{R}^2$ (Figure 2, `\label{fig:pos}`, lines 997–1008).
- `sectorAreaOn_ge_of_le_curvature_Icc`, `sectorAreaOn_le_of_ge_curvature_Icc`:
  **Theorem 4.1** (`\label{thm:sec-comp}`, lines 970–990), comparison and rigidity for the
  affine sector area $A_{c, 0, c(0)}(L)$.
- `sectorAreaModel`, `sectorAreaModel_ivp`, `strictMono_sectorAreaModel`, `invSectorAreaModel`:
  the constant-curvature model area function $\overline{A}_k(s)$ (`\eqref{eq:A_bar-def}`,
  lines 1013–1025) and its global strictly increasing inverse $\overline{F}_k$
  (**Definition 6.3**, `\label{def:F_bar}`, lines 1517–1520).
- `sectorAreaOn_between_sectorAreaModel`: **Corollary 4.2** (`\label{cor:k0-k1-area-bds}`,
  lines 1027–1038), repaired to evaluate $\overline{A}_{k_1}(s) \le A_{c, 0, c(0)}(s) \le
  \overline{A}_{k_0}(s)$ at $s \in [0, L]$ with equality rigidity at $s = L$.
- `triangleArea`, `triangleArea_inscribed_lt_sectorAreaModel`, `remark_sharpness_inside_tri`:
  **Proposition 4.3** (`\label{prop:inside_tri}`, lines 1041–1070) and **Remark 4.4**
  (lines 1072–1106).
- `introThmA_repaired`: **Theorem A** (`\label{introthmA}`, lines 204–221) with the standing
  convex-boundary hypothesis from Theorem 4.1 and special affine motion congruence under equality.
-/

open Set Filter Topology

namespace Papers.arxiv_2302_03809

public section

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

private lemma planarDetForm_self (u : EuclideanSpace ℝ (Fin 2)) :
    Affine.planarDetForm ![u, u] = 0 := by
  simp only [Affine.planarDetForm_apply]
  ring

private lemma hasDerivWithinAt_planarDetForm {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hg : HasDerivWithinAt g g' I s) :
    HasDerivWithinAt (fun t ↦ Affine.planarDetForm ![f t, g t])
      (Affine.planarDetForm ![f s, g'] + Affine.planarDetForm ![f', g s]) I s := by
  simpa only [Affine.alternatingTwoFormToCLM_apply] using
    (Affine.alternatingTwoFormToCLM Affine.planarDetForm).hasDerivWithinAt_of_bilinear hf hg

private lemma contDiffOn_planarDetForm {n : WithTop ℕ∞} {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ n (fun t ↦ Affine.planarDetForm ![f t, g t]) I := by
  have hclm : ContDiffOn ℝ n
      (fun t ↦ Affine.alternatingTwoFormToCLM Affine.planarDetForm (f t) (g t)) I :=
    ((Affine.alternatingTwoFormToCLM Affine.planarDetForm).contDiff.comp_contDiffOn hf).clm_apply hg
  simpa only [Affine.alternatingTwoFormToCLM_apply] using hclm

section ConvexBoundaryPositivity

/-- A $C^4$ curve $c : [a, b] \to \mathbb{R}^2$ is a *positively oriented convex boundary arc* of
a convex open set $D \subseteq \mathbb{R}^2$ if $c([a, b]) \subseteq \partial D$ and at each
point $c(s)$, the inward affine normal $c''(s)$ points into $D$ (Figure 2, `\label{fig:pos}`). -/
@[expose] def IsPositivelyOrientedConvexBoundaryArc
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  Convex ℝ D ∧ IsOpen D ∧ c '' Icc a b ⊆ frontier D ∧
    ∀ s ∈ Icc a b, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      c s + t • iteratedDerivWithin 2 c (Icc a b) s ∈ D

theorem IsPositivelyOrientedConvexBoundaryArc.mono
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b a' b' : ℝ} (hab' : a' < b') (hsub : Icc a' b' ⊆ Icc a b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hc : ContDiffOn ℝ 2 c (Icc a b)) :
    IsPositivelyOrientedConvexBoundaryArc D c a' b' := by
  obtain ⟨hconv, hopen, hfront, hinward⟩ := hD
  have hsub_ends := (Icc_subset_Icc_iff hab'.le).1 hsub
  have hab : a < b := lt_of_le_of_lt hsub_ends.1 (lt_of_lt_of_le hab' hsub_ends.2)
  refine ⟨hconv, hopen, (image_mono hsub).trans hfront, fun s hs ↦ ?_⟩
  obtain ⟨ε, hε, hmem⟩ := hinward s (hsub hs)
  have h2 : iteratedDerivWithin 2 c (Icc a' b') s = iteratedDerivWithin 2 c (Icc a b) s := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab') (uniqueDiffOn_Icc hab) hc hs]
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [h2]; exact hmem t ht

/-- **Figure 2 (`\label{fig:pos}`, lines 997–1008):** on a positively oriented affine unit-speed
convex boundary arc $c : [a, b] \to \partial D$, we have $(c(s) - c(a)) \wedge c'(s) \ge 0$ for
all $s \in [a, b]$, and $(c(s) - c(a)) \wedge c'(s) > 0$ whenever $s \in (a, b)$ and
$c(s) \neq c(a)$. -/
theorem chord_tangent_det_nonneg_of_convexBoundary
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b)) :
    ∀ s ∈ Icc a b, 0 ≤ Affine.planarDetForm ![c s - c a, derivWithin c (Icc a b) s] := by
  obtain ⟨hD_conv, hD_open, hfront, hinward⟩ := hD
  have hud := uniqueDiffOn_Icc hab
  have h_open : ∀ s ∈ Ioo a b,
      0 ≤ Affine.planarDetForm ![c s - c a, derivWithin c (Icc a b) s] := by
    intro s hs
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hcs_front : c s ∈ frontier D := hfront (mem_image_of_mem c hs_cc)
    have hcs_notD : c s ∉ D := fun hmem ↦ hcs_front.2 (by rwa [hD_open.interior_eq])
    obtain ⟨f, hf_lt_cs⟩ := geometric_hahn_banach_point_open hD_conv hD_open hcs_notD
    have hf_le_closure : ∀ y ∈ closure D, f (c s) ≤ f y := by
      have hsub : closure D ⊆ {y | f (c s) ≤ f y} :=
        closure_minimal (fun y hy ↦ (hf_lt_cs y hy).le) (isClosed_le continuous_const f.continuous)
      exact fun y hy ↦ hsub hy
    have hfc_min : ∀ τ ∈ Icc a b, f (c s) ≤ f (c τ) := fun τ hτ ↦
      hf_le_closure (c τ) (frontier_subset_closure (hfront (mem_image_of_mem c hτ)))
    have hc_cd1 : ContDiffOn ℝ 1 c (Icc a b) := hunit.contDiffOn.of_le (by norm_num)
    have hc_d1 : HasDerivAt c (derivWithin c (Icc a b) s) s :=
      (hc_cd1.differentiableOn one_ne_zero s hs_cc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have hfc'_zero : f (derivWithin c (Icc a b) s) = 0 := by
      have h_isMin : IsLocalMin (fun τ ↦ f (c τ)) s := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
        exact hfc_min τ hτ
      exact h_isMin.hasDerivAt_eq_zero (f.hasFDerivAt.comp_hasDerivAt s hc_d1)
    obtain ⟨ε, hε_pos, hε⟩ := hinward s hs_cc
    have hf_inward : f (c s + (ε / 2) • iteratedDerivWithin 2 c (Icc a b) s) > f (c s) :=
      hf_lt_cs _ (hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩)
    have hfc''_pos : 0 < f (iteratedDerivWithin 2 c (Icc a b) s) := by
      rw [map_add, map_smul, smul_eq_mul] at hf_inward
      have hmul : 0 < (ε / 2) * f (iteratedDerivWithin 2 c (Icc a b) s) := by linarith
      exact (pos_iff_pos_of_mul_pos hmul).1 (half_pos hε_pos)
    have hW : Affine.planarDetForm ![derivWithin c (Icc a b) s,
        iteratedDerivWithin 2 c (Icc a b) s] = 1 := by
      simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs_cc
    have hcramer := Affine.cramer_frame_expansion finrank_plane hW (c a - c s)
    have hfa : 0 ≤ f (c a - c s) := by
      rw [map_sub]
      linarith [hfc_min a (left_mem_Icc.2 hab.le)]
    rw [hcramer, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hfc'_zero, mul_zero, zero_add] at hfa
    have hdet_nonneg : 0 ≤ Affine.planarDetForm
        ![derivWithin c (Icc a b) s, c a - c s] :=
      nonneg_of_mul_nonneg_left hfa hfc''_pos
    have hswap : Affine.planarDetForm ![c s - c a, derivWithin c (Icc a b) s] =
        Affine.planarDetForm ![derivWithin c (Icc a b) s, c a - c s] := by
      rw [Affine.planarDetForm_apply, Affine.planarDetForm_apply]
      simp only [PiLp.sub_apply]
      ring
    rwa [hswap]
  have hcont_h : ContinuousOn
      (fun s ↦ Affine.planarDetForm ![c s - c a, derivWithin c (Icc a b) s]) (Icc a b) := by
    have h1 : ContDiffOn ℝ 0 (fun s ↦ c s - c a) (Icc a b) :=
      contDiffOn_zero.mpr (hunit.contDiffOn.continuousOn.sub continuousOn_const)
    have h2 : ContDiffOn ℝ 0 (derivWithin c (Icc a b)) (Icc a b) :=
      contDiffOn_zero.mpr (hunit.contDiffOn.continuousOn_derivWithin hud (by decide))
    exact (contDiffOn_planarDetForm h1 h2).continuousOn
  intro s hs
  by_cases hs_oo : s ∈ Ioo a b
  · exact h_open s hs_oo
  · have hcl : Icc a b ⊆ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
    have hsub_cl : Ioo a b ⊆ Icc a b ∩
        (fun t ↦ Affine.planarDetForm ![c t - c a, derivWithin c (Icc a b) t]) ⁻¹' Ici 0 :=
      fun t ht ↦ ⟨Ioo_subset_Icc_self ht, h_open t ht⟩
    have hclosed : IsClosed (Icc a b ∩
        (fun t ↦ Affine.planarDetForm ![c t - c a, derivWithin c (Icc a b) t]) ⁻¹' Ici 0) :=
      hcont_h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (closure_minimal hsub_cl hclosed (hcl hs)).2

theorem chord_tangent_det_pos_of_convexBoundary
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    {s : ℝ} (hs : s ∈ Ioo a b) (hne : c s ≠ c a) :
    0 < Affine.planarDetForm ![c s - c a, derivWithin c (Icc a b) s] := by
  have hud := uniqueDiffOn_Icc hab
  have hnonneg := chord_tangent_det_nonneg_of_convexBoundary hab hD hunit
  refine lt_of_le_of_ne (hnonneg s (Ioo_subset_Icc_self hs)) (Ne.symm fun hzero ↦ hne ?_)
  let h : ℝ → ℝ := fun τ ↦ Affine.planarDetForm ![c τ - c a, derivWithin c (Icc a b) τ]
  have hh_d1 : HasDerivAt h
      (Affine.planarDetForm ![c s - c a, iteratedDerivWithin 2 c (Icc a b) s]) s := by
    have hc1 : HasDerivWithinAt (fun τ ↦ c τ - c a) (derivWithin c (Icc a b) s) (Icc a b) s :=
      (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero s
        (Ioo_subset_Icc_self hs)).hasDerivWithinAt).sub_const (c a)
    have hc2 : HasDerivWithinAt (derivWithin c (Icc a b))
        (iteratedDerivWithin 2 c (Icc a b) s) (Icc a b) s := by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
      exact ((hunit.contDiffOn.derivWithin hud (by decide)).differentiableOn
        one_ne_zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    have hdet_w := hasDerivWithinAt_planarDetForm hc1 hc2
    rw [planarDetForm_self, add_zero] at hdet_w
    exact hdet_w.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h_isMin : IsLocalMin h s := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
    dsimp only [h]
    rw [hzero]
    exact hnonneg τ hτ
  have hsecond : Affine.planarDetForm ![c s - c a, iteratedDerivWithin 2 c (Icc a b) s] = 0 :=
    h_isMin.hasDerivAt_eq_zero hh_d1
  have hW : Affine.planarDetForm ![derivWithin c (Icc a b) s,
      iteratedDerivWithin 2 c (Icc a b) s] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one (Ioo_subset_Icc_self hs)
  have hzero' : Affine.planarDetForm ![derivWithin c (Icc a b) s, c s - c a] = 0 := by
    rw [Affine.planarDetForm_apply] at hzero ⊢; linarith
  have hcramer := Affine.cramer_frame_expansion finrank_plane hW (c s - c a)
  rw [hsecond, hzero', zero_smul, zero_smul, add_zero] at hcramer
  exact sub_eq_zero.1 hcramer

end ConvexBoundaryPositivity

section AreaComparisonTheorem

private lemma ae_derivWithin_sectorAreaOn_pos {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hinj : ∀ s ∈ Ioo a b, c s ≠ c a) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin 1 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) s := by
  have hne : (Icc a b).Nontrivial :=
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have hdiff : (Icc a b \ Ioo a b) ⊆ ({a, b} : Set ℝ) := by
    rintro s ⟨hs_cc, hs_oo⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hs_oo
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hs_oo with h1 | h2
    · exact Or.inl (le_antisymm h1 hs_cc.1)
    · exact Or.inr (le_antisymm hs_cc.2 h2)
  have hnull : MeasureTheory.volume (Icc a b \ Ioo a b) = 0 :=
    MeasureTheory.measure_mono_null hdiff ((Set.toFinite ({a, b} : Set ℝ)).measure_zero _)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∉ Icc a b \ Ioo a b :=
    MeasureTheory.ae_iff.2 (by
      have heq : {s | ¬s ∉ Icc a b \ Ioo a b} = Icc a b \ Ioo a b := by ext s; exact not_not
      rw [heq]; exact hnull)
  filter_upwards [hae] with s hs_not hs_cc
  by_cases hs_oo : s ∈ Ioo a b
  · rw [iteratedDerivWithin_one,
      derivWithin_sectorAreaOn ordConnected_Icc hne (hunit.contDiffOn.of_le (by norm_num))
        (left_mem_Icc.2 hab.le) hs_cc (c a)]
    exact mul_pos (by norm_num)
      (chord_tangent_det_pos_of_convexBoundary hab hD hunit hs_oo (hinj s hs_oo))
  · exact absurd ⟨hs_cc, hs_oo⟩ hs_not

theorem sectorAreaOn_ge_of_le_curvature_Icc {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : ∀ s ∈ Ioo a b, c s ≠ c a)
    {κBar ABar : ℝ → ℝ}
    (hκBar_cont : ContinuousOn κBar (Icc a b))
    (hpos : IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κBar)) (Icc a b))
    (hABar_cd : ContDiffOn ℝ 3 ABar (Icc a b))
    (hABar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 ABar (Icc a b) s +
        κBar s * iteratedDerivWithin 1 ABar (Icc a b) s = 1 / 2)
    (hABar_init : ABar a = 0 ∧ iteratedDerivWithin 1 ABar (Icc a b) a = 0 ∧
      iteratedDerivWithin 2 ABar (Icc a b) a = 0)
    (hκ_le : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ κBar s) :
    ABar b ≤ sectorAreaOn c (Icc a b) a (c a) b ∧
      (sectorAreaOn c (Icc a b) a (c a) b = ABar b →
        ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s = κBar s) := by
  have hne : (Icc a b).Nontrivial :=
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have hκ_cont : ContinuousOn (affineCurvatureOn c (Icc a b)) (Icc a b) :=
    continuousOn_affineCurvatureOn ordConnected_Icc hne (hc4.of_le (by norm_num))
  have hA_cd : ContDiffOn ℝ 3 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) :=
    contDiffOn_sectorAreaOn ordConnected_Icc hne (hc4.of_le (by norm_num))
      (left_mem_Icc.2 hab.le) (c a)
  have hA_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) s +
        affineCurvatureOn c (Icc a b) s *
          iteratedDerivWithin 1 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) s =
        1 / 2 := fun s hs ↦ by
    have h := (sectorAreaOn_ode ordConnected_Icc hne (hc4.of_le (by norm_num)) hunit
      (left_mem_Icc.2 hab.le) (c a)).2.2.2.2 s hs
    rwa [iteratedDerivWithin_one]
  obtain ⟨hA0, hA1, hA2⟩ := sectorAreaOn_basepoint_init ordConnected_Icc hne
    (hc4.of_le (by norm_num)) (left_mem_Icc.2 hab.le)
  have hinit : ∀ j < 3, iteratedDerivWithin j (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) a =
      iteratedDerivWithin j ABar (Icc a b) a := by
    intro j hj
    interval_cases j <;> simp [iteratedDerivWithin_zero, hA1, hA2, hABar_init]
  have hae := ae_derivWithin_sectorAreaOn_pos hab hD hunit hinj
  refine ⟨?_, fun heq s hs ↦ ?_⟩
  · exact comparison_ge_of_le_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont hκBar_cont continuousOn_const hA_cd hABar_cd hA_ode hABar_ode hinit hpos hae hκ_le
      b (right_mem_Icc.2 hab.le)
  · exact (comparison_eq_of_le_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont hκBar_cont continuousOn_const hA_cd hABar_cd hA_ode hABar_ode hinit hpos hae hκ_le
      heq s hs).1

/-- **Theorem 4.1 (`\label{thm:sec-comp}`, lines 970–990), lower-curvature comparison:** under
the hypotheses of Theorem 4.1, $\varkappa \ge \overline{\varkappa}$ on $[a, b]$ implies
$A_{c, a, c(a)}(b) \le \overline{A}(b)$, with equality iff $\varkappa = \overline{\varkappa}$
everywhere on $[a, b]$. -/
theorem sectorAreaOn_le_of_ge_curvature_Icc {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : ∀ s ∈ Ioo a b, c s ≠ c a)
    {κBar ABar : ℝ → ℝ}
    (hκBar_cont : ContinuousOn κBar (Icc a b))
    (hpos : IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κBar)) (Icc a b))
    (hABar_cd : ContDiffOn ℝ 3 ABar (Icc a b))
    (hABar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 ABar (Icc a b) s +
        κBar s * iteratedDerivWithin 1 ABar (Icc a b) s = 1 / 2)
    (hABar_init : ABar a = 0 ∧ iteratedDerivWithin 1 ABar (Icc a b) a = 0 ∧
      iteratedDerivWithin 2 ABar (Icc a b) a = 0)
    (hκ_ge : ∀ s ∈ Icc a b, κBar s ≤ affineCurvatureOn c (Icc a b) s) :
    sectorAreaOn c (Icc a b) a (c a) b ≤ ABar b ∧
      (sectorAreaOn c (Icc a b) a (c a) b = ABar b →
        ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s = κBar s) := by
  have hne : (Icc a b).Nontrivial :=
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have hκ_cont : ContinuousOn (affineCurvatureOn c (Icc a b)) (Icc a b) :=
    continuousOn_affineCurvatureOn ordConnected_Icc hne (hc4.of_le (by norm_num))
  have hA_cd : ContDiffOn ℝ 3 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) :=
    contDiffOn_sectorAreaOn ordConnected_Icc hne (hc4.of_le (by norm_num))
      (left_mem_Icc.2 hab.le) (c a)
  have hA_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) s +
        affineCurvatureOn c (Icc a b) s *
          iteratedDerivWithin 1 (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) s =
        1 / 2 := fun s hs ↦ by
    have h := (sectorAreaOn_ode ordConnected_Icc hne (hc4.of_le (by norm_num)) hunit
      (left_mem_Icc.2 hab.le) (c a)).2.2.2.2 s hs
    rwa [iteratedDerivWithin_one]
  obtain ⟨hA0, hA1, hA2⟩ := sectorAreaOn_basepoint_init ordConnected_Icc hne
    (hc4.of_le (by norm_num)) (left_mem_Icc.2 hab.le)
  have hinit : ∀ j < 3, iteratedDerivWithin j (sectorAreaOn c (Icc a b) a (c a)) (Icc a b) a =
      iteratedDerivWithin j ABar (Icc a b) a := by
    intro j hj
    interval_cases j <;> simp [iteratedDerivWithin_zero, hA1, hA2, hABar_init]
  have hae := ae_derivWithin_sectorAreaOn_pos hab hD hunit hinj
  refine ⟨?_, fun heq s hs ↦ ?_⟩
  · exact comparison_le_of_ge_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont hκBar_cont continuousOn_const hA_cd hABar_cd hA_ode hABar_ode hinit hpos hae hκ_ge
      b (right_mem_Icc.2 hab.le)
  · exact (comparison_eq_of_ge_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont hκBar_cont continuousOn_const hA_cd hABar_cd hA_ode hABar_ode hinit hpos hae hκ_ge
      heq s hs).1

end AreaComparisonTheorem

section ModelSectorAreaAndCorollary

/-- The constant-curvature model sector area $\overline{A}_k(s)$ (`\eqref{eq:A_bar-def}`,
lines 1014–1018): $(s - \si_k(s)) / (2k)$ for $k \neq 0$, and $s^3 / 12$ for $k = 0$. -/
@[expose] noncomputable def sectorAreaModel (k s : ℝ) : ℝ :=
  if k = 0 then s ^ 3 / 12 else (s - genSin k s) / (2 * k)

theorem sectorAreaModel_def (k s : ℝ) :
    sectorAreaModel k s = if k = 0 then s ^ 3 / 12 else (s - genSin k s) / (2 * k) := rfl

@[simp] theorem sectorAreaModel_zero_arg (k : ℝ) : sectorAreaModel k 0 = 0 := by
  unfold sectorAreaModel; split_ifs <;> simp

@[simp] theorem sectorAreaModel_zero_coeff (s : ℝ) : sectorAreaModel 0 s = s ^ 3 / 12 := by
  simp [sectorAreaModel]

theorem sectorAreaModel_of_ne_zero {k : ℝ} (hk : k ≠ 0) (s : ℝ) :
    sectorAreaModel k s = (s - genSin k s) / (2 * k) := by
  simp [sectorAreaModel, hk]

theorem sectorAreaModel_neg (k s : ℝ) : sectorAreaModel k (-s) = -sectorAreaModel k s := by
  unfold sectorAreaModel
  split_ifs
  · ring
  · rw [genSin_neg]; ring

theorem contDiff_sectorAreaModel (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (sectorAreaModel k) := by
  unfold sectorAreaModel
  split_ifs
  · exact (contDiff_id.pow 3).div_const 12
  · exact (contDiff_id.sub (contDiff_genSin k n)).div_const (2 * k)

/-- First derivative of $\overline{A}_k(s)$ is $\frac{1}{2} \overline{y}_k(s)$ for all
$k, s \in \mathbb{R}$. -/
theorem hasDerivAt_sectorAreaModel (k s : ℝ) :
    HasDerivAt (sectorAreaModel k) (modelY k s / 2) s := by
  by_cases hk : k = 0
  · subst hk
    have hfun : sectorAreaModel 0 = fun u ↦ u ^ 3 / 12 := funext sectorAreaModel_zero_coeff
    rw [hfun, modelY_zero_coeff]
    exact (((hasDerivAt_id' s).pow 3).div_const 12).congr_deriv (by ring)
  · have hfun : sectorAreaModel k = fun u ↦ (u - genSin k u) / (2 * k) :=
      funext (sectorAreaModel_of_ne_zero hk)
    rw [hfun]
    have hy : modelY k s = (1 - genCos k s) / k := by
      simp [modelY, constThirdKernel, hk]
    rw [hy]
    refine (((hasDerivAt_id' s).sub (hasDerivAt_genSin k s)).div_const (2 * k)).congr_deriv ?_
    field_simp [hk]

theorem deriv_sectorAreaModel (k : ℝ) : deriv (sectorAreaModel k) = fun s ↦ modelY k s / 2 :=
  funext fun s ↦ (hasDerivAt_sectorAreaModel k s).deriv

theorem iteratedDeriv_two_sectorAreaModel (k s : ℝ) :
    iteratedDeriv 2 (sectorAreaModel k) s = modelX k s / 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_sectorAreaModel]
  exact ((hasDerivAt_modelY k s).div_const 2).deriv

theorem iteratedDeriv_three_sectorAreaModel (k s : ℝ) :
    iteratedDeriv 3 (sectorAreaModel k) s = genCos k s / 2 := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (sectorAreaModel k) = fun τ ↦ modelX k τ / 2 from
      funext (iteratedDeriv_two_sectorAreaModel k)]
  exact ((hasDerivAt_modelX k s).div_const 2).deriv

/-- **Initial value problem for $\overline{A}_k$ (line 1022):**
$\overline{A}_k'''(s) + k \overline{A}_k'(s) = 1/2$ with
$\overline{A}_k(0) = \overline{A}_k'(0) = \overline{A}_k''(0) = 0$. -/
theorem sectorAreaModel_ivp (k : ℝ) :
    (∀ s : ℝ, iteratedDeriv 3 (sectorAreaModel k) s + k * deriv (sectorAreaModel k) s = 1 / 2) ∧
      sectorAreaModel k 0 = 0 ∧ deriv (sectorAreaModel k) 0 = 0 ∧
      iteratedDeriv 2 (sectorAreaModel k) 0 = 0 := by
  refine ⟨fun s ↦ ?_, sectorAreaModel_zero_arg k, ?_, ?_⟩
  · rw [iteratedDeriv_three_sectorAreaModel, deriv_sectorAreaModel]
    unfold modelY constThirdKernel
    split_ifs with hk0
    · subst hk0; simp [genCos_zero_coeff]
    · simp only [sub_zero]; field_simp [hk0]; ring
  · simp [deriv_sectorAreaModel]
  · rw [iteratedDeriv_two_sectorAreaModel, modelX_zero, zero_div]

theorem monotone_sectorAreaModel (k : ℝ) : Monotone (sectorAreaModel k) :=
  monotone_of_deriv_nonneg ((contDiff_sectorAreaModel k 1).differentiable one_ne_zero)
    fun s ↦ by rw [deriv_sectorAreaModel]; exact div_nonneg (modelY_nonneg k s) zero_le_two

/-- $\overline{A}_k$ is strictly increasing on all of $\mathbb{R}$ for every $k \in \mathbb{R}$
(**Definition 6.3**, `\label{def:F_bar}`, lines 1518–1519). -/
theorem strictMono_sectorAreaModel (k : ℝ) : StrictMono (sectorAreaModel k) := by
  intro s₁ s₂ hs
  refine lt_of_le_of_ne (monotone_sectorAreaModel k hs.le) fun heq ↦ ?_
  have hconst : ∀ t ∈ Icc s₁ s₂, sectorAreaModel k t = sectorAreaModel k s₁ := fun t ht ↦
    le_antisymm ((monotone_sectorAreaModel k ht.2).trans heq.symm.le)
      (monotone_sectorAreaModel k ht.1)
  have hmid : (s₁ + s₂) / 2 ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hnhds : Icc s₁ s₂ ∈ 𝓝 ((s₁ + s₂) / 2) := Icc_mem_nhds hmid.1 hmid.2
  have hd1_eq : ∀ᶠ t in 𝓝 ((s₁ + s₂) / 2), modelY k t / 2 = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hnhds] with t ht
    have hloc : sectorAreaModel k =ᶠ[𝓝 t] fun _ ↦ sectorAreaModel k s₁ := by
      filter_upwards [ht] with τ hτ; exact hconst τ hτ
    rw [← (hasDerivAt_sectorAreaModel k t).deriv, hloc.deriv_eq, deriv_const]
  have hd2_eq : ∀ᶠ t in 𝓝 ((s₁ + s₂) / 2), modelX k t / 2 = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hd1_eq] with t ht
    have hloc : (fun τ ↦ modelY k τ / 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := ht
    rw [← ((hasDerivAt_modelY k t).div_const 2).deriv, hloc.deriv_eq, deriv_const]
  have hd3_eq : genCos k ((s₁ + s₂) / 2) / 2 = 0 := by
    have hloc : (fun τ ↦ modelX k τ / 2) =ᶠ[𝓝 ((s₁ + s₂) / 2)] fun _ ↦ (0 : ℝ) := hd2_eq
    rw [← ((hasDerivAt_modelX k ((s₁ + s₂) / 2)).div_const 2).deriv, hloc.deriv_eq, deriv_const]
  have hsin0 : genSin k ((s₁ + s₂) / 2) = 0 := by
    have h0 := hd2_eq.self_of_nhds
    dsimp only [modelX] at h0; linarith
  have hcos0 : genCos k ((s₁ + s₂) / 2) = 0 := by linarith [hd3_eq]
  have hpy := genCos_sq_add_mul_genSin_sq k ((s₁ + s₂) / 2)
  rw [hcos0, hsin0] at hpy
  norm_num at hpy

theorem tendsto_sectorAreaModel_atTop (k : ℝ) : Tendsto (sectorAreaModel k) atTop atTop := by
  by_cases hk0 : k = 0
  · subst hk0
    have hfun : sectorAreaModel 0 = fun s ↦ s ^ 3 / 12 := funext sectorAreaModel_zero_coeff
    rw [hfun]
    exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 12)
  · by_cases hk_pos : 0 < k
    · have hfun : sectorAreaModel k = fun s ↦ (s - genSin k s) / (2 * k) :=
        funext (sectorAreaModel_of_ne_zero hk0)
      rw [hfun]
      have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
      refine tendsto_atTop_mono' atTop (f₁ := fun s ↦ (s - 1 / Real.sqrt k) / (2 * k)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s _
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simp only [genSin, hk_pos, ↓reduceIte]
        have hsin1 : Real.sin (Real.sqrt k * s) / Real.sqrt k ≤ 1 / Real.sqrt k :=
          div_le_div_of_nonneg_right (Real.sin_le_one _) hsqrt_pos.le
        linarith
      · exact (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hk_pos) hk0
      have hsqrt_pos : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
      have hy_ge : ∀ τ : ℝ, 0 ≤ τ → τ ^ 2 / 8 ≤ modelY k τ := by
        intro τ hτ
        simp only [modelY, constThirdKernel, hk_neg.ne, ↓reduceIte, genCos, not_lt.2 hk_neg.le,
          sub_zero]
        rw [le_div_iff_of_neg hk_neg]
        have hhalf_cosh : Real.cosh (Real.sqrt (-k) * τ) =
            2 * Real.sinh (Real.sqrt (-k) * τ / 2) ^ 2 + 1 := by
          have h2 := Real.cosh_two_mul (Real.sqrt (-k) * τ / 2)
          have hsq := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-k) * τ / 2)
          have harg : 2 * (Real.sqrt (-k) * τ / 2) = Real.sqrt (-k) * τ := by ring
          rw [harg] at h2; linarith
        have hsinh_ge : Real.sqrt (-k) * τ / 4 ≤ Real.sinh (Real.sqrt (-k) * τ / 2) := by
          rw [Real.sinh_eq]
          have h1 : Real.sqrt (-k) * τ / 2 + 1 ≤ Real.exp (Real.sqrt (-k) * τ / 2) :=
            Real.add_one_le_exp _
          have h2 : Real.exp (-(Real.sqrt (-k) * τ / 2)) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          linarith
        have hsq_k : Real.sqrt (-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.2 hk_neg).le
        have hsq_sinh : (Real.sqrt (-k) * τ / 4) ^ 2 ≤ Real.sinh (Real.sqrt (-k) * τ / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsinh_ge 2
        have hmul_k : (-k) * τ ^ 2 = (Real.sqrt (-k) * τ) ^ 2 := by rw [mul_pow, hsq_k]
        nlinarith [sq_nonneg τ]
      refine tendsto_atTop_mono' atTop (f₁ := fun s ↦ s ^ 3 / 48) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        have hftc : ∫ τ in (0 : ℝ)..s, modelY k τ / 2 =
            sectorAreaModel k s - sectorAreaModel k 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ ↦ hasDerivAt_sectorAreaModel k τ)
            (((contDiff_modelY k 1).continuous.div_const 2).intervalIntegrable 0 s)
        have hpow_int : ∫ τ in (0 : ℝ)..s, τ ^ 2 / 16 = s ^ 3 / 48 := by
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ ↦ (((hasDerivAt_pow 3 τ).div_const 48).congr_deriv (by ring)))
            (((continuous_pow 2).div_const 16).intervalIntegrable (μ := MeasureTheory.volume) 0 s)
          rw [h1]; ring
        have hmono_int := intervalIntegral.integral_mono_on hs
          (((continuous_pow 2).div_const 16).intervalIntegrable (μ := MeasureTheory.volume) 0 s)
          (((contDiff_modelY k 1).continuous.div_const 2).intervalIntegrable 0 s)
          fun τ hτ ↦ by linarith [hy_ge τ hτ.1]
        rw [hpow_int, hftc, sectorAreaModel_zero_arg, sub_zero] at hmono_int
        exact hmono_int
      · exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 48)

theorem tendsto_sectorAreaModel_atBot (k : ℝ) : Tendsto (sectorAreaModel k) atBot atBot := by
  have hfun : sectorAreaModel k = fun s ↦ -sectorAreaModel k (-s) := by
    ext s; rw [sectorAreaModel_neg, neg_neg]
  rw [hfun]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_sectorAreaModel_atTop k).comp tendsto_neg_atBot_atTop)

/-- Global homeomorphism $\overline{A}_k : \mathbb{R} \simeqₜ \mathbb{R}$. -/
@[expose] noncomputable def homeomorph_sectorAreaModel (k : ℝ) : ℝ ≃ₜ ℝ :=
  ((strictMono_sectorAreaModel k).orderIsoOfSurjective (sectorAreaModel k)
    ((contDiff_sectorAreaModel k 1).continuous.surjective
      (tendsto_sectorAreaModel_atTop k) (tendsto_sectorAreaModel_atBot k))).toHomeomorph

/-- **Definition 6.3 (`\label{def:F_bar}`, lines 1517–1520):** $\overline{F}_k : \mathbb{R}
\simeqₜ \mathbb{R}$ is the strictly increasing inverse of $\overline{A}_k$. -/
@[expose] noncomputable def invSectorAreaModel (k : ℝ) : ℝ ≃ₜ ℝ :=
  (homeomorph_sectorAreaModel k).symm

theorem homeomorph_sectorAreaModel_apply (k s : ℝ) :
    homeomorph_sectorAreaModel k s = sectorAreaModel k s := rfl

theorem invSectorAreaModel_sectorAreaModel (k s : ℝ) :
    invSectorAreaModel k (sectorAreaModel k s) = s :=
  (homeomorph_sectorAreaModel k).symm_apply_apply s

theorem sectorAreaModel_invSectorAreaModel (k w : ℝ) :
    sectorAreaModel k (invSectorAreaModel k w) = w :=
  (homeomorph_sectorAreaModel k).apply_symm_apply w

theorem strictMono_invSectorAreaModel (k : ℝ) : StrictMono (invSectorAreaModel k) := by
  intro w₁ w₂ hw
  by_contra hle; push Not at hle
  have h1 := (strictMono_sectorAreaModel k).monotone hle
  rw [sectorAreaModel_invSectorAreaModel, sectorAreaModel_invSectorAreaModel] at h1
  linarith

theorem invSectorAreaModel_zero_arg (k : ℝ) : invSectorAreaModel k 0 = 0 := by
  conv_lhs => rw [← sectorAreaModel_zero_arg k]
  exact invSectorAreaModel_sectorAreaModel k 0

private lemma affineCurvatureOn_subset {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
    (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hc : ContDiffOn ℝ 3 c I) {s : ℝ} (hs : s ∈ J) :
    affineCurvatureOn c J s = affineCurvatureOn c I s := by
  simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hJI hJ hI hc hs,
    iteratedFDerivWithin_subset hJI hJ hI (hc.of_le (by norm_num)) hs]

/-- **Corollary 4.2 (`\label{cor:k0-k1-area-bds}`, lines 1027–1038, repaired):** on a convex
boundary arc $c : [0, L] \to \partial D$ with $k_0 \le \varkappa \le k_1$ on $[0, L]$,
$\overline{A}_{k_1}(s) \le A_{c, 0, c(0)}(s) \le \overline{A}_{k_0}(s)$ holds for every
$s \in [0, L]$, with equality at $s = L$ iff $\varkappa$ equals $k_1$ (resp. $k_0$) everywhere
on $[0, L]$. -/
theorem sectorAreaOn_between_sectorAreaModel {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {L k₀ k₁ : ℝ} (hL : 0 < L)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c 0 L)
    (hunit : IsAffineUnitSpeedOn c (Icc 0 L))
    (hc4 : ContDiffOn ℝ 4 c (Icc 0 L))
    (hinj : ∀ s ∈ Ioo 0 L, c s ≠ c 0)
    (hk₀ : ∀ s ∈ Icc 0 L, k₀ ≤ affineCurvatureOn c (Icc 0 L) s)
    (hk₁ : ∀ s ∈ Icc 0 L, affineCurvatureOn c (Icc 0 L) s ≤ k₁) :
    (∀ s ∈ Icc 0 L,
      sectorAreaModel k₁ s ≤ sectorAreaOn c (Icc 0 L) 0 (c 0) s ∧
        sectorAreaOn c (Icc 0 L) 0 (c 0) s ≤ sectorAreaModel k₀ s) ∧
    (sectorAreaOn c (Icc 0 L) 0 (c 0) L = sectorAreaModel k₀ L →
      ∀ s ∈ Icc 0 L, affineCurvatureOn c (Icc 0 L) s = k₀) ∧
    (sectorAreaOn c (Icc 0 L) 0 (c 0) L = sectorAreaModel k₁ L →
      ∀ s ∈ Icc 0 L, affineCurvatureOn c (Icc 0 L) s = k₁) := by
  have hudL := uniqueDiffOn_Icc hL
  have h_upper_L := sectorAreaOn_le_of_ge_curvature_Icc hL hD hunit hc4 hinj
    (κBar := fun _ ↦ k₀) (ABar := sectorAreaModel k₀)
    continuousOn_const
    (isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc fun _ _ ↦ rfl)
    (contDiff_sectorAreaModel k₀ 3).contDiffOn
    (fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hudL
            (contDiff_sectorAreaModel k₀ 3).contDiffAt hs,
        iteratedDerivWithin_one,
        (hasDerivAt_sectorAreaModel k₀ s).hasDerivWithinAt.derivWithin (hudL s hs)]
      have hivp := (sectorAreaModel_ivp k₀).1 s
      rw [deriv_sectorAreaModel] at hivp
      exact hivp)
    ⟨(sectorAreaModel_ivp k₀).2.1,
      by rw [iteratedDerivWithin_one,
            (hasDerivAt_sectorAreaModel k₀ 0).hasDerivWithinAt.derivWithin
              (hudL 0 (left_mem_Icc.2 hL.le))]
         simp,
      by rw [iteratedDerivWithin_eq_iteratedDeriv hudL
            (contDiff_sectorAreaModel k₀ 2).contDiffAt (left_mem_Icc.2 hL.le)]
         exact (sectorAreaModel_ivp k₀).2.2.2⟩
    hk₀
  have h_lower_L := sectorAreaOn_ge_of_le_curvature_Icc hL hD hunit hc4 hinj
    (κBar := fun _ ↦ k₁) (ABar := sectorAreaModel k₁)
    continuousOn_const
    (isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc fun _ _ ↦ rfl)
    (contDiff_sectorAreaModel k₁ 3).contDiffOn
    (fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hudL
            (contDiff_sectorAreaModel k₁ 3).contDiffAt hs,
        iteratedDerivWithin_one,
        (hasDerivAt_sectorAreaModel k₁ s).hasDerivWithinAt.derivWithin (hudL s hs)]
      have hivp := (sectorAreaModel_ivp k₁).1 s
      rw [deriv_sectorAreaModel] at hivp
      exact hivp)
    ⟨(sectorAreaModel_ivp k₁).2.1,
      by rw [iteratedDerivWithin_one,
            (hasDerivAt_sectorAreaModel k₁ 0).hasDerivWithinAt.derivWithin
              (hudL 0 (left_mem_Icc.2 hL.le))]
         simp,
      by rw [iteratedDerivWithin_eq_iteratedDeriv hudL
            (contDiff_sectorAreaModel k₁ 2).contDiffAt (left_mem_Icc.2 hL.le)]
         exact (sectorAreaModel_ivp k₁).2.2.2⟩
    hk₁
  refine ⟨fun s hs ↦ ?_, h_upper_L.2, h_lower_L.2⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp
  · have hsub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc le_rfl hs.2
    have huds := uniqueDiffOn_Icc hs_pos
    have hDs := hD.mono hs_pos hsub hunit.contDiffOn
    have hunits := hunit.mono hsub huds hudL
    have hinjs : ∀ t ∈ Ioo 0 s, c t ≠ c 0 := fun t ht ↦ hinj t ⟨ht.1, ht.2.trans_le hs.2⟩
    have hκ_eq : ∀ t ∈ Icc 0 s,
        affineCurvatureOn c (Icc 0 s) t = affineCurvatureOn c (Icc 0 L) t := fun t ht ↦
      affineCurvatureOn_subset hsub huds hudL (hc4.of_le (by norm_num)) ht
    have hA_eq : sectorAreaOn c (Icc 0 L) 0 (c 0) s = sectorAreaOn c (Icc 0 s) 0 (c 0) s := by
      simp only [sectorAreaOn_apply]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hs_pos.le] at ht
      have hd_eq : derivWithin c (Icc 0 s) t = derivWithin c (Icc 0 L) t :=
        ((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero t
          (hsub ht)).hasDerivWithinAt.mono hsub |>.derivWithin (huds t ht)
      rw [hd_eq]
    rw [hA_eq]
    have h_upper_s := (sectorAreaOn_le_of_ge_curvature_Icc hs_pos hDs hunits (hc4.mono hsub) hinjs
      (κBar := fun _ ↦ k₀) (ABar := sectorAreaModel k₀)
      continuousOn_const
      (isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc fun _ _ ↦ rfl)
      (contDiff_sectorAreaModel k₀ 3).contDiffOn
      (fun t ht ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv huds
              (contDiff_sectorAreaModel k₀ 3).contDiffAt ht,
          iteratedDerivWithin_one,
          (hasDerivAt_sectorAreaModel k₀ t).hasDerivWithinAt.derivWithin (huds t ht)]
        have hivp := (sectorAreaModel_ivp k₀).1 t
        rw [deriv_sectorAreaModel] at hivp
        exact hivp)
      ⟨(sectorAreaModel_ivp k₀).2.1,
        by rw [iteratedDerivWithin_one,
              (hasDerivAt_sectorAreaModel k₀ 0).hasDerivWithinAt.derivWithin
                (huds 0 (left_mem_Icc.2 hs_pos.le))]
           simp,
        by rw [iteratedDerivWithin_eq_iteratedDeriv huds
              (contDiff_sectorAreaModel k₀ 2).contDiffAt (left_mem_Icc.2 hs_pos.le)]
           exact (sectorAreaModel_ivp k₀).2.2.2⟩
      fun t ht ↦ (hκ_eq t ht).symm ▸ hk₀ t (hsub ht)).1
    have h_lower_s := (sectorAreaOn_ge_of_le_curvature_Icc hs_pos hDs hunits (hc4.mono hsub) hinjs
      (κBar := fun _ ↦ k₁) (ABar := sectorAreaModel k₁)
      continuousOn_const
      (isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc fun _ _ ↦ rfl)
      (contDiff_sectorAreaModel k₁ 3).contDiffOn
      (fun t ht ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv huds
              (contDiff_sectorAreaModel k₁ 3).contDiffAt ht,
          iteratedDerivWithin_one,
          (hasDerivAt_sectorAreaModel k₁ t).hasDerivWithinAt.derivWithin (huds t ht)]
        have hivp := (sectorAreaModel_ivp k₁).1 t
        rw [deriv_sectorAreaModel] at hivp
        exact hivp)
      ⟨(sectorAreaModel_ivp k₁).2.1,
        by rw [iteratedDerivWithin_one,
              (hasDerivAt_sectorAreaModel k₁ 0).hasDerivWithinAt.derivWithin
                (huds 0 (left_mem_Icc.2 hs_pos.le))]
           simp,
        by rw [iteratedDerivWithin_eq_iteratedDeriv huds
              (contDiff_sectorAreaModel k₁ 2).contDiffAt (left_mem_Icc.2 hs_pos.le)]
           exact (sectorAreaModel_ivp k₁).2.2.2⟩
      fun t ht ↦ (hκ_eq t ht).symm ▸ hk₁ t (hsub ht)).1
    exact ⟨h_lower_s, h_upper_s⟩

end ModelSectorAreaAndCorollary

section InscribedTriangleBound

/-- Area $\mathrm{area}(\triangle p_1 p_2 p_3) = \frac{1}{2} |(p_2 - p_1) \wedge (p_3 - p_1)|$
of a planar triangle (lines 1045, 1472). -/
@[expose] noncomputable def triangleArea
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |Affine.planarDetForm ![p₂ - p₁, p₃ - p₁]| / 2

theorem triangleArea_def (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleArea p₁ p₂ p₃ = |Affine.planarDetForm ![p₂ - p₁, p₃ - p₁]| / 2 := rfl

theorem triangleArea_nonneg (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ triangleArea p₁ p₂ p₃ :=
  div_nonneg (abs_nonneg _) zero_le_two

theorem triangleArea_swap_first_second (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleArea p₂ p₁ p₃ = triangleArea p₁ p₂ p₃ := by
  simp only [triangleArea, Affine.planarDetForm_apply, PiLp.sub_apply]
  have h1 : (p₁ 0 - p₂ 0) * (p₃ 1 - p₂ 1) - (p₁ 1 - p₂ 1) * (p₃ 0 - p₂ 0) =
      -((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) := by ring
  rw [h1, abs_neg]

theorem triangleArea_swap_second_third (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleArea p₁ p₃ p₂ = triangleArea p₁ p₂ p₃ := by
  simp only [triangleArea, Affine.planarDetForm_apply, PiLp.sub_apply]
  have h1 : (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1) - (p₃ 1 - p₁ 1) * (p₂ 0 - p₁ 0) =
      -((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0)) := by ring
  rw [h1, abs_neg]

theorem triangleArea_specialAffineMotion
    {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleArea (φ p₁) (φ p₂) (φ p₃) = triangleArea p₁ p₂ p₃ := by
  simp only [triangleArea]
  rw [← vsub_eq_sub, ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, ← AffineMap.linear_apply_vsub,
    vsub_eq_sub, vsub_eq_sub, hφ.planarDetForm_linear]

/-- Sector area decomposition across an intermediate parameter $s_1 \le s_2 \le s_3$:
$A_{c, s_1, c(s_1)}(s_3) = A_{c, s_1, c(s_1)}(s_2) + A_{c, s_2, c(s_2)}(s_3) +
\frac{1}{2}(c(s_2) - c(s_1)) \wedge (c(s_3) - c(s_2))$. -/
theorem sectorAreaOn_split_det {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₁ s₂ s₃ : ℝ}
    (hab : a < b) (hc : ContDiffOn ℝ 2 c (Icc a b))
    (hs₁ : s₁ ∈ Icc a b) (hs₃ : s₃ ∈ Icc a b) (hs₁₂ : s₁ ≤ s₂) (hs₂₃ : s₂ ≤ s₃) :
    sectorAreaOn c (Icc a b) s₁ (c s₁) s₃ =
      sectorAreaOn c (Icc a b) s₁ (c s₁) s₂ + sectorAreaOn c (Icc a b) s₂ (c s₂) s₃ +
        Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] / 2 := by
  have hud := uniqueDiffOn_Icc hab
  have hs₂ : s₂ ∈ Icc a b := ⟨hs₁.1.trans hs₁₂, hs₂₃.trans hs₃.2⟩
  have h12_sub : uIcc s₁ s₂ ⊆ Icc a b := by rw [uIcc_of_le hs₁₂]; exact Icc_subset_Icc hs₁.1 hs₂.2
  have h23_sub : uIcc s₂ s₃ ⊆ Icc a b := by rw [uIcc_of_le hs₂₃]; exact Icc_subset_Icc hs₂.1 hs₃.2
  have hcd1 : ContDiffOn ℝ 1 c (Icc a b) := hc.of_le (by norm_num)
  have hc_cont : ContinuousOn c (Icc a b) := hc.continuousOn
  have hc'_cont : ContinuousOn (derivWithin c (Icc a b)) (Icc a b) :=
    hc.continuousOn_derivWithin hud (by decide)
  have hint_g (p : EuclideanSpace ℝ (Fin 2)) {u v : ℝ} (hsub : uIcc u v ⊆ Icc a b) :
      IntervalIntegrable (fun t ↦ Affine.planarDetForm ![c t - p, derivWithin c (Icc a b) t])
        MeasureTheory.volume u v := by
    have h1 : ContDiffOn ℝ 0 (fun t ↦ c t - p) (Icc a b) :=
      contDiffOn_zero.mpr (hc_cont.sub continuousOn_const)
    have h2 : ContDiffOn ℝ 0 (derivWithin c (Icc a b)) (Icc a b) :=
      contDiffOn_zero.mpr hc'_cont
    exact ((contDiffOn_planarDetForm h1 h2).continuousOn.mono hsub).intervalIntegrable
  simp only [sectorAreaOn_apply]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_g (c s₁) h12_sub) (hint_g (c s₁) h23_sub)
  rw [← hadj]
  have hdiff_23 :
      (∫ t in s₂..s₃, Affine.planarDetForm ![c t - c s₁, derivWithin c (Icc a b) t]) -
      (∫ t in s₂..s₃, Affine.planarDetForm ![c t - c s₂, derivWithin c (Icc a b) t]) =
      Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] := by
    rw [← intervalIntegral.integral_sub (hint_g (c s₁) h23_sub) (hint_g (c s₂) h23_sub)]
    have hlin : (fun t ↦ Affine.planarDetForm ![c t - c s₁, derivWithin c (Icc a b) t] -
        Affine.planarDetForm ![c t - c s₂, derivWithin c (Icc a b) t]) =
        fun t ↦ (c s₂ 0 - c s₁ 0) * derivWithin c (Icc a b) t 1 -
          (c s₂ 1 - c s₁ 1) * derivWithin c (Icc a b) t 0 := by
      ext t
      simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
      ring
    rw [hlin]
    have hd_coord (i : Fin 2) :
        ∫ t in s₂..s₃, derivWithin c (Icc a b) t i = c s₃ i - c s₂ i := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₂₃
        (fun t ht ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hc_cont.mono (Icc_subset_Icc hs₂.1 hs₃.2))).continuousWithinAt ht)
        (fun t ht ↦ ?_)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hc'_cont).mono
          h23_sub).intervalIntegrable
      have ht_oo : t ∈ Ioo a b := ⟨hs₁.1.trans_lt (hs₁₂.trans_lt ht.1), ht.2.trans_le hs₃.2⟩
      have hc_at : HasDerivAt c (derivWithin c (Icc a b) t) t :=
        ((hcd1.differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht_oo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht_oo.1 ht_oo.2)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc_at
    have hi0 : IntervalIntegrable (fun t ↦ (c s₂ 0 - c s₁ 0) * derivWithin c (Icc a b) t 1)
        MeasureTheory.volume s₂ s₃ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        hc'_cont).mono h23_sub).intervalIntegrable.const_mul _
    have hi1 : IntervalIntegrable (fun t ↦ (c s₂ 1 - c s₁ 1) * derivWithin c (Icc a b) t 0)
        MeasureTheory.volume s₂ s₃ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        hc'_cont).mono h23_sub).intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hd_coord 1, hd_coord 0]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
  linarith

private lemma sectorAreaOn_pos_of_convexBoundary {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hinj : ∀ s ∈ Ioo a b, c s ≠ c a) :
    0 < sectorAreaOn c (Icc a b) a (c a) b := by
  have hud := uniqueDiffOn_Icc hab
  rw [sectorAreaOn_apply]
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos hab ?_ ?_
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩)
  · have h1 : ContDiffOn ℝ 0 (fun t ↦ c t - c a) (Icc a b) :=
      contDiffOn_zero.mpr (hunit.contDiffOn.continuousOn.sub continuousOn_const)
    have h2 : ContDiffOn ℝ 0 (derivWithin c (Icc a b)) (Icc a b) :=
      contDiffOn_zero.mpr (hunit.contDiffOn.continuousOn_derivWithin hud (by decide))
    exact (contDiffOn_planarDetForm h1 h2).continuousOn
  · intro t ht
    exact chord_tangent_det_nonneg_of_convexBoundary hab hD hunit t (Ioc_subset_Icc_self ht)
  · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact chord_tangent_det_pos_of_convexBoundary hab hD hunit hmid (hinj _ hmid)

theorem planarDetForm_ordered_chord_nonneg_of_convexBoundary
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b)) (hinj : InjOn c (Icc a b))
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hs₃ : s₃ ∈ Icc a b)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) :
    0 ≤ Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] := by
  have hud := uniqueDiffOn_Icc hab
  have hsub13 : Icc s₁ s₃ ⊆ Icc a b := Icc_subset_Icc hs₁.1 hs₃.2
  have hs₁₃ : s₁ < s₃ := hs₁₂.trans hs₂₃
  have hD13 := hD.mono hs₁₃ hsub13 hunit.contDiffOn
  have hu13 := hunit.mono hsub13 (uniqueDiffOn_Icc hs₁₃) hud
  let u : ℝ → ℝ := fun t ↦ Affine.planarDetForm ![c s₂ - c s₁, c t - c s₂]
  have hu_cont : ContinuousOn u (Icc s₂ s₃) := by
    have h1 : ContDiffOn ℝ 0 (fun _ : ℝ ↦ c s₂ - c s₁) (Icc s₂ s₃) := contDiffOn_const
    have h2 : ContDiffOn ℝ 0 (fun t ↦ c t - c s₂) (Icc s₂ s₃) :=
      contDiffOn_zero.mpr
        ((hunit.contDiffOn.continuousOn.mono (Icc_subset_Icc hs₂.1 hs₃.2)).sub continuousOn_const)
    exact (contDiffOn_planarDetForm h1 h2).continuousOn
  have hu_d1 (t : ℝ) (ht : t ∈ Ioo s₁ s₃) :
      HasDerivAt u (Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) t]) t := by
    have ht_cc : t ∈ Icc s₁ s₃ := Ioo_subset_Icc_self ht
    have hc1 : HasDerivWithinAt (fun _ : ℝ ↦ c s₂ - c s₁) 0 (Icc s₁ s₃) t :=
      hasDerivWithinAt_const t (Icc s₁ s₃) (c s₂ - c s₁)
    have hc2 : HasDerivWithinAt (fun τ ↦ c τ - c s₂) (derivWithin c (Icc s₁ s₃) t) (Icc s₁ s₃) t :=
      (((hu13.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero t
        ht_cc).hasDerivWithinAt).sub_const (c s₂)
    have hdet_w := hasDerivWithinAt_planarDetForm hc1 hc2
    have hzero_det : Affine.planarDetForm ![0, c t - c s₂] = 0 := by
      simp [Affine.planarDetForm_apply]
    rw [hzero_det, add_zero] at hdet_w
    exact hdet_w.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hu'_s2_pos : 0 < Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] :=
    chord_tangent_det_pos_of_convexBoundary hs₁₃ hD13 hu13 ⟨hs₁₂, hs₂₃⟩
      (fun heq ↦ hs₁₂.ne' (hinj hs₂ hs₁ heq))
  by_contra hneg
  push Not at hneg
  have hu_s2 : u s₂ = 0 := by simp [u]
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ t ∈ Ioo s₂ (min s₃ (s₂ + δ)), 0 < u t := by
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1
      ((hu_d1 s₂ ⟨hs₁₂, hs₂₃⟩).hasDerivWithinAt (s := univ))
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hlim
      (Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] / 2)
      (half_pos hu'_s2_pos)
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have ht2 := lt_min_iff.1 ht.2
    have hb := hδ_ball ⟨mem_univ t, ne_of_gt ht.1⟩ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      linarith [ht2.2])
    rw [Real.dist_eq, abs_lt, slope_def_field, hu_s2, sub_zero] at hb
    have hquot : 0 < u t / (t - s₂) := by linarith [hb.1]
    exact (div_pos_iff_of_pos_right (sub_pos.2 ht.1)).1 hquot
  let a₁ := min ((s₂ + s₃) / 2) (s₂ + δ / 2)
  have ha₁_gt : s₂ < a₁ := lt_min (by linarith) (by linarith)
  have ha₁_lt : a₁ < s₃ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha₁_pos : 0 < u a₁ :=
    hδ a₁ ⟨ha₁_gt, lt_min ha₁_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
  let Z := {t ∈ Icc a₁ s₃ | u t = 0}
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' ha₁_lt.le
    (hu_cont.mono (Icc_subset_Icc ha₁_gt.le le_rfl)) ⟨(show u s₃ ≤ 0 from hneg.le), ha₁_pos.le⟩
  have hZ_ne : Z.Nonempty := ⟨t₀, ht₀_mem, ht₀_zero⟩
  have hZ_closed : IsClosed Z := by
    have heq : Z = Icc a₁ s₃ ∩ (Icc s₂ s₃ ∩ u ⁻¹' {0}) := by
      ext x
      simp only [Z, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨⟨ha₁_gt.le.trans h1, h2⟩, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]
    exact isClosed_Icc.inter (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hZ_bdd : BddBelow Z := ⟨a₁, fun _ h ↦ h.1.1⟩
  have htStar_mem := hZ_closed.csInf_mem hZ_ne hZ_bdd
  let tStar := sInf Z
  have htStar_gt_s2 : s₂ < tStar := ha₁_gt.trans_le htStar_mem.1.1
  have htStar_lt_s3 : tStar < s₃ := lt_of_le_of_ne htStar_mem.1.2 fun h ↦ by
    have hu_t : u tStar = 0 := htStar_mem.2
    rw [h] at hu_t
    linarith [show u s₃ < 0 from hneg]
  have htStar_cc : tStar ∈ Icc a b :=
    ⟨hs₁.1.trans (hs₁₂.trans htStar_gt_s2).le, htStar_lt_s3.le.trans hs₃.2⟩
  have hcol : Affine.planarDetForm ![c s₂ - c s₁, c tStar - c s₂] = 0 := htStar_mem.2
  have hlin_dep : ∃ lam : ℝ, c tStar - c s₂ = lam • (c s₂ - c s₁) := by
    refine ⟨Affine.planarDetForm ![c tStar - c s₂, derivWithin c (Icc s₁ s₃) s₂] /
        Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂], ?_⟩
    have hdet1 : Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] ≠ 0 :=
      hu'_s2_pos.ne'
    have hrel : Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] •
        (c tStar - c s₂) =
        Affine.planarDetForm ![c tStar - c s₂, derivWithin c (Icc s₁ s₃) s₂] • (c s₂ - c s₁) +
          Affine.planarDetForm ![c s₂ - c s₁, c tStar - c s₂] • derivWithin c (Icc s₁ s₃) s₂ := by
      ext i; fin_cases i <;> simp [Affine.planarDetForm_apply] <;> ring
    rw [hcol, zero_smul, add_zero] at hrel
    calc c tStar - c s₂
        = (Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂])⁻¹ •
            (Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] •
              (c tStar - c s₂)) := by rw [smul_smul, inv_mul_cancel₀ hdet1, one_smul]
      _ = _ := by rw [hrel, smul_smul, div_eq_inv_mul, mul_comm]
  obtain ⟨lam, hlam⟩ := hlin_dep
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hlam
    exact htStar_gt_s2.ne' (hinj htStar_cc hs₂ hlam)
  have hsplit_tStar : c tStar - c s₁ = (1 + lam) • (c s₂ - c s₁) := by
    calc c tStar - c s₁ = (c tStar - c s₂) + (c s₂ - c s₁) := by abel
      _ = (1 : ℝ) • (c s₂ - c s₁) + lam • (c s₂ - c s₁) := by rw [hlam, one_smul, add_comm]
      _ = (1 + lam) • (c s₂ - c s₁) := by rw [add_smul]
  have h1lam_ne : 1 + lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at hsplit_tStar
    exact (hs₁₂.trans htStar_gt_s2).ne' (hinj htStar_cc hs₁ hsplit_tStar)
  have h_s2_cont_eq : derivWithin c (Icc a b) s₂ = derivWithin c (Icc s₁ s₃) s₂ :=
    (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero s₂
      (hsub13 (Ioo_subset_Icc_self ⟨hs₁₂, hs₂₃⟩))).hasDerivWithinAt.mono hsub13).derivWithin
      (uniqueDiffOn_Icc hs₁₃ s₂ (Ioo_subset_Icc_self ⟨hs₁₂, hs₂₃⟩)) |>.symm
  have hdet_s2_ne : Affine.planarDetForm ![c s₁ - c s₂, derivWithin c (Icc a b) s₂] ≠ 0 := by
    rw [h_s2_cont_eq]
    have hneg_det : Affine.planarDetForm ![c s₁ - c s₂, derivWithin c (Icc s₁ s₃) s₂] =
        -Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc s₁ s₃) s₂] := by
      rw [Affine.planarDetForm_apply, Affine.planarDetForm_apply]
      simp only [PiLp.sub_apply]; ring
    rw [hneg_det]; linarith
  have hcontradict : ∀ {sMid sOther : ℝ} (hsMid : sMid ∈ Ioo a b)
      (hdet_ne : Affine.planarDetForm ![c sOther - c sMid, derivWithin c (Icc a b) sMid] ≠ 0)
      (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      (∀ y ∈ closure D, f (c sMid) ≤ f y) →
      (∃ y ∈ D, f (c sMid) < f y) →
      f (c sOther) = f (c sMid) → False := by
    intro sMid sOther hsMid hdet_ne f hf_cl ⟨y₀, hy₀D, hy₀_lt⟩ hf_eq
    have hsMid_cc : sMid ∈ Icc a b := Ioo_subset_Icc_self hsMid
    obtain ⟨ε, hε_pos, hε⟩ := hD.2.2.2 sMid hsMid_cc
    have hf_inward : f (c sMid) < f (c sMid + (ε / 2) • iteratedDerivWithin 2 c (Icc a b) sMid) :=
      (hf_cl _ (subset_closure (hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩))).lt_of_ne'
        (by
          have hsub_open : D ⊆ {y | f (c sMid) < f y} := by
            intro y hy
            by_contra hle; simp only [mem_ofPred_eq, not_lt] at hle
            obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.1 hD.2.1 y hy
            have hstep_mem : y + ((δ₀ / (2 * (‖y₀ - y‖ + 1))) • (y - y₀)) ∈ D := by
              apply hball
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by positivity)]
              have hlt1 : ‖y - y₀‖ / (‖y₀ - y‖ + 1) < 1 := by
                rw [norm_sub_rev, div_lt_one (by positivity)]; linarith
              calc δ₀ / (2 * (‖y₀ - y‖ + 1)) * ‖y - y₀‖
                  = (δ₀ / 2) * (‖y - y₀‖ / (‖y₀ - y‖ + 1)) := by field_simp
                _ < (δ₀ / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (half_pos hδ₀_pos)
                _ < δ₀ := by linarith
            have hle_step := hf_cl _ (subset_closure hstep_mem)
            rw [map_add, map_smul, map_sub, smul_eq_mul] at hle_step
            have hc_pos : 0 < δ₀ / (2 * (‖y₀ - y‖ + 1)) := by positivity
            nlinarith
          exact (hsub_open (hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩)).ne')
    have hfc''_pos : 0 < f (iteratedDerivWithin 2 c (Icc a b) sMid) := by
      rw [map_add, map_smul, smul_eq_mul] at hf_inward
      have hmul : 0 < (ε / 2) * f (iteratedDerivWithin 2 c (Icc a b) sMid) := by linarith
      exact (pos_iff_pos_of_mul_pos hmul).1 (half_pos hε_pos)
    have hfc'_zero : f (derivWithin c (Icc a b) sMid) = 0 := by
      have h_isMin : IsLocalMin (fun τ ↦ f (c τ)) sMid := by
        filter_upwards [Icc_mem_nhds hsMid.1 hsMid.2] with τ hτ
        exact hf_cl (c τ) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c hτ)))
      have hc_d1 : HasDerivAt c (derivWithin c (Icc a b) sMid) sMid :=
        ((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero sMid
          hsMid_cc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hsMid.1 hsMid.2)
      exact h_isMin.hasDerivAt_eq_zero (f.hasFDerivAt.comp_hasDerivAt sMid hc_d1)
    have hW : Affine.planarDetForm ![derivWithin c (Icc a b) sMid,
        iteratedDerivWithin 2 c (Icc a b) sMid] = 1 := by
      simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hsMid_cc
    have hcramer2 := Affine.cramer_frame_expansion finrank_plane hW (c sOther - c sMid)
    have hfs12 : f (c sOther - c sMid) = 0 := by rw [map_sub, hf_eq, sub_self]
    rw [hcramer2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hfc'_zero, mul_zero, zero_add] at hfs12
    have hdet_zero : Affine.planarDetForm ![derivWithin c (Icc a b) sMid, c sOther - c sMid] = 0 :=
      (mul_eq_zero.1 hfs12).resolve_right hfc''_pos.ne'
    have hswap : Affine.planarDetForm ![c sOther - c sMid, derivWithin c (Icc a b) sMid] =
        -Affine.planarDetForm ![derivWithin c (Icc a b) sMid, c sOther - c sMid] := by
      rw [Affine.planarDetForm_apply, Affine.planarDetForm_apply]
      simp only [PiLp.sub_apply]; ring
    exact hdet_ne (by rw [hswap, hdet_zero, neg_zero])
  have hsupport : ∀ {sPt : ℝ} (hsPt : sPt ∈ Icc a b),
      ∃ f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        (∀ y ∈ closure D, f (c sPt) ≤ f y) ∧ (∃ y ∈ D, f (c sPt) < f y) := by
    intro sPt hsPt
    have hsPt_notD : c sPt ∉ D := fun hmem ↦
      (hD.2.2.1 (mem_image_of_mem c hsPt)).2 (by rwa [hD.2.1.interior_eq])
    obtain ⟨f, hf_D⟩ := geometric_hahn_banach_point_open hD.1 hD.2.1 hsPt_notD
    have hf_cl : ∀ y ∈ closure D, f (c sPt) ≤ f y := by
      have hsub : closure D ⊆ {y | f (c sPt) ≤ f y} :=
        closure_minimal (fun y hy ↦ (hf_D y hy).le) (isClosed_le continuous_const f.continuous)
      exact fun y hy ↦ hsub hy
    obtain ⟨ε, hε_pos, hε⟩ := hD.2.2.2 sPt hsPt
    let y₀ := c sPt + (ε / 2) • iteratedDerivWithin 2 c (Icc a b) sPt
    have hy₀D : y₀ ∈ D := hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩
    exact ⟨f, hf_cl, ⟨y₀, hy₀D, hf_D y₀ hy₀D⟩⟩
  rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
  · rcases lt_or_gt_of_ne h1lam_ne with h1lam_neg | h1lam_pos
    · obtain ⟨f, hf_cl, hy₀⟩ := hsupport hs₁
      have hftStar : f (c s₁) ≤ f (c tStar) :=
        hf_cl (c tStar) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c htStar_cc)))
      have hfs2 : f (c s₁) ≤ f (c s₂) :=
        hf_cl (c s₂) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c hs₂)))
      have hlin_rel : (-lam) • c s₁ = (1 : ℝ) • c tStar + (-(1 + lam)) • c s₂ := by
        have h1 : (-lam) • (c s₁ - c tStar) = (1 + lam) • (c tStar - c s₂) := by
          have h2 : c s₁ - c tStar = -(1 + lam) • (c s₂ - c s₁) := by
            rw [neg_smul, ← hsplit_tStar]; abel
          rw [h2, hlam, smul_smul, smul_smul]; congr 1; ring
        have h2 : (-lam) • c s₁ - (-lam) • c tStar = (1 + lam) • c tStar - (1 + lam) • c s₂ := by
          simpa only [smul_sub] using h1
        have h3 : (-lam) • c s₁ = (1 : ℝ) • c tStar + (-(1 + lam)) • c s₂ := by
          have h4 : (-lam) • c s₁ = ((-lam) • c s₁ - (-lam) • c tStar) + (-lam) • c tStar := by abel
          rw [h4, h2]
          module
        exact h3
      have hf_rel := congrArg f hlin_rel
      rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        one_mul] at hf_rel
      have hneg_lam_pos : 0 < -lam := by linarith
      have hneg_1lam_pos : 0 < -(1 + lam) := by linarith
      have h_eq_s2 : f (c s₂) = f (c s₁) := by nlinarith
      refine hcontradict ⟨hs₁.1.trans_lt hs₁₂, hs₂₃.trans_le hs₃.2⟩ hdet_s2_ne f
        (fun y hy ↦ h_eq_s2.symm ▸ hf_cl y hy) ?_ h_eq_s2.symm
      obtain ⟨y₀, hy₀D, hy₀_lt⟩ := hy₀
      exact ⟨y₀, hy₀D, h_eq_s2.symm ▸ hy₀_lt⟩
    · obtain ⟨f, hf_cl, hy₀⟩ := hsupport htStar_cc
      have hfs1 : f (c tStar) ≤ f (c s₁) :=
        hf_cl (c s₁) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c hs₁)))
      have hfs2 : f (c tStar) ≤ f (c s₂) :=
        hf_cl (c s₂) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c hs₂)))
      have hlin_rel : c tStar = (1 + lam) • c s₂ + (-lam) • c s₁ := by
        have h1 : c tStar - c s₂ = lam • c s₂ - lam • c s₁ := by simpa only [smul_sub] using hlam
        rw [add_smul, one_smul, neg_smul]
        calc c tStar = (c tStar - c s₂) + c s₂ := by abel
          _ = (lam • c s₂ - lam • c s₁) + c s₂ := by rw [h1]
          _ = c s₂ + lam • c s₂ + -(lam • c s₁) := by abel
      have hf_rel := congrArg f hlin_rel
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf_rel
      have hneg_lam_pos : 0 < -lam := by linarith
      have h_eq_s2 : f (c s₂) = f (c tStar) := by nlinarith
      have hsub23 : Icc s₂ s₃ ⊆ Icc a b := Icc_subset_Icc hs₂.1 hs₃.2
      have hdet_tStar :
          Affine.planarDetForm ![c s₂ - c tStar, derivWithin c (Icc a b) tStar] ≠ 0 := by
        have hd_eq : derivWithin c (Icc a b) tStar = derivWithin c (Icc s₂ s₃) tStar :=
          (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero tStar
            (hsub23 (Ioo_subset_Icc_self ⟨htStar_gt_s2, htStar_lt_s3⟩))).hasDerivWithinAt.mono
            hsub23).derivWithin
            (uniqueDiffOn_Icc hs₂₃ tStar (Ioo_subset_Icc_self ⟨htStar_gt_s2, htStar_lt_s3⟩)) |>.symm
        rw [hd_eq]
        have hpos_t := chord_tangent_det_pos_of_convexBoundary hs₂₃
          (hD.mono hs₂₃ hsub23 hunit.contDiffOn) (hunit.mono hsub23 (uniqueDiffOn_Icc hs₂₃) hud)
          ⟨htStar_gt_s2, htStar_lt_s3⟩ (fun heq ↦ htStar_gt_s2.ne' (hinj htStar_cc hs₂ heq))
        have hneg_det : Affine.planarDetForm ![c s₂ - c tStar, derivWithin c (Icc s₂ s₃) tStar] =
            -Affine.planarDetForm ![c tStar - c s₂, derivWithin c (Icc s₂ s₃) tStar] := by
          rw [Affine.planarDetForm_apply, Affine.planarDetForm_apply]
          simp only [PiLp.sub_apply]; ring
        rw [hneg_det]; linarith
      exact hcontradict ⟨hs₁.1.trans_lt (hs₁₂.trans htStar_gt_s2), htStar_lt_s3.trans_le hs₃.2⟩
        hdet_tStar f hf_cl hy₀ h_eq_s2
  · obtain ⟨f, hf_cl, hy₀⟩ := hsupport hs₂
    have hfs1 : f (c s₂) ≤ f (c s₁) :=
      hf_cl (c s₁) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c hs₁)))
    have hftStar : f (c s₂) ≤ f (c tStar) :=
      hf_cl (c tStar) (frontier_subset_closure (hD.2.2.1 (mem_image_of_mem c htStar_cc)))
    have hlin_rel : (1 + lam) • c s₂ = (1 : ℝ) • c tStar + lam • c s₁ := by
      have h1 : c tStar - c s₂ = lam • c s₂ - lam • c s₁ := by simpa only [smul_sub] using hlam
      rw [add_smul, one_smul]
      calc c s₂ + lam • c s₂ = c tStar - (c tStar - c s₂) + lam • c s₂ := by abel
        _ = c tStar - (lam • c s₂ - lam • c s₁) + lam • c s₂ := by rw [h1]
        _ = (1 : ℝ) • c tStar + lam • c s₁ := by rw [one_smul]; abel
    have hf_rel := congrArg f hlin_rel
    rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      one_mul] at hf_rel
    have h_eq_s1 : f (c s₁) = f (c s₂) := by nlinarith
    exact hcontradict ⟨hs₁.1.trans_lt hs₁₂, hs₂₃.trans_le hs₃.2⟩ hdet_s2_ne f hf_cl hy₀ h_eq_s1

/-- **Proposition 4.3 (`\label{prop:inside_tri}`, lines 1041–1070):** on an injective $C^4$
positively oriented convex boundary arc $c : [a, b] \to \partial D$ ($a < b$) with affine unit
speed and affine curvature $\varkappa \ge k_0$, every triangle $\triangle p_1 p_2 p_3$ with
three distinct vertices on $c([a, b])$ satisfies
$\mathrm{area}(\triangle p_1 p_2 p_3) < \overline{A}_{k_0}(b - a)$. -/
theorem triangleArea_inscribed_lt_sectorAreaModel
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ : ℝ}
    (hab : a < b) (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b)) (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : InjOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hs₃ : s₃ ∈ Icc a b)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) :
    triangleArea (c s₁) (c s₂) (c s₃) < sectorAreaModel k₀ (b - a) := by
  have hud := uniqueDiffOn_Icc hab
  have hs₁₃ : s₁ < s₃ := hs₁₂.trans hs₂₃
  have hsub12 : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc hs₁.1 hs₂.2
  have hsub23 : Icc s₂ s₃ ⊆ Icc a b := Icc_subset_Icc hs₂.1 hs₃.2
  have hsub13 : Icc s₁ s₃ ⊆ Icc a b := Icc_subset_Icc hs₁.1 hs₃.2
  have hD12 := hD.mono hs₁₂ hsub12 hunit.contDiffOn
  have hD23 := hD.mono hs₂₃ hsub23 hunit.contDiffOn
  have hD13 := hD.mono hs₁₃ hsub13 hunit.contDiffOn
  have hu12 := hunit.mono hsub12 (uniqueDiffOn_Icc hs₁₂) hud
  have hu23 := hunit.mono hsub23 (uniqueDiffOn_Icc hs₂₃) hud
  have hu13 := hunit.mono hsub13 (uniqueDiffOn_Icc hs₁₃) hud
  have hinj12 : ∀ t ∈ Ioo s₁ s₂, c t ≠ c s₁ := fun t ht heq ↦
    ht.1.ne' (hinj (hsub12 (Ioo_subset_Icc_self ht)) hs₁ heq)
  have hinj23 : ∀ t ∈ Ioo s₂ s₃, c t ≠ c s₂ := fun t ht heq ↦
    ht.1.ne' (hinj (hsub23 (Ioo_subset_Icc_self ht)) hs₂ heq)
  have hinj13 : ∀ t ∈ Ioo s₁ s₃, c t ≠ c s₁ := fun t ht heq ↦
    ht.1.ne' (hinj (hsub13 (Ioo_subset_Icc_self ht)) hs₁ heq)
  have hA12_pos : 0 < sectorAreaOn c (Icc s₁ s₂) s₁ (c s₁) s₂ :=
    sectorAreaOn_pos_of_convexBoundary hs₁₂ hD12 hu12 hinj12
  have hA23_pos : 0 < sectorAreaOn c (Icc s₂ s₃) s₂ (c s₂) s₃ :=
    sectorAreaOn_pos_of_convexBoundary hs₂₃ hD23 hu23 hinj23
  have hA12_eq :
      sectorAreaOn c (Icc a b) s₁ (c s₁) s₂ = sectorAreaOn c (Icc s₁ s₂) s₁ (c s₁) s₂ := by
    simp only [sectorAreaOn_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs₁₂.le] at ht
    have hd := ((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero t
      (hsub12 ht)).hasDerivWithinAt.mono hsub12 |>.derivWithin (uniqueDiffOn_Icc hs₁₂ t ht)
    rw [hd]
  have hA23_eq :
      sectorAreaOn c (Icc a b) s₂ (c s₂) s₃ = sectorAreaOn c (Icc s₂ s₃) s₂ (c s₂) s₃ := by
    simp only [sectorAreaOn_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs₂₃.le] at ht
    have hd := ((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero t
      (hsub23 ht)).hasDerivWithinAt.mono hsub23 |>.derivWithin (uniqueDiffOn_Icc hs₂₃ t ht)
    rw [hd]
  have hA13_eq :
      sectorAreaOn c (Icc a b) s₁ (c s₁) s₃ = sectorAreaOn c (Icc s₁ s₃) s₁ (c s₁) s₃ := by
    simp only [sectorAreaOn_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs₁₃.le] at ht
    have hd := ((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero t
      (hsub13 ht)).hasDerivWithinAt.mono hsub13 |>.derivWithin (uniqueDiffOn_Icc hs₁₃ t ht)
    rw [hd]
  have hsplit := sectorAreaOn_split_det hab hunit.contDiffOn hs₁ hs₃ hs₁₂.le hs₂₃.le
  rw [hA12_eq, hA23_eq, hA13_eq] at hsplit
  have hdet_nonneg := planarDetForm_ordered_chord_nonneg_of_convexBoundary
    hab hD hunit hinj hs₁ hs₂ hs₃ hs₁₂ hs₂₃
  have htri_eq : triangleArea (c s₁) (c s₂) (c s₃) =
      Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] / 2 := by
    have hdet_same : Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₁] =
        Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] := by
      rw [Affine.planarDetForm_apply, Affine.planarDetForm_apply]
      simp only [PiLp.sub_apply]
      ring
    rw [triangleArea, hdet_same, abs_of_nonneg hdet_nonneg]
  have hA13_le : sectorAreaOn c (Icc s₁ s₃) s₁ (c s₁) s₃ ≤ sectorAreaModel k₀ (s₃ - s₁) := by
    have hud13 := uniqueDiffOn_Icc hs₁₃
    have hne13 : (Icc s₁ s₃).Nontrivial :=
      ⟨s₁, left_mem_Icc.2 hs₁₃.le, s₃, right_mem_Icc.2 hs₁₃.le, hs₁₃.ne⟩
    let ABar : ℝ → ℝ := fun τ ↦ sectorAreaModel k₀ (τ - s₁)
    have hABar_cd3 : ContDiff ℝ 3 ABar :=
      (contDiff_sectorAreaModel k₀ 3).comp (contDiff_id.sub contDiff_const)
    have hd1 : ∀ τ, HasDerivAt ABar (modelY k₀ (τ - s₁) / 2) τ := fun τ ↦ by
      have h := (hasDerivAt_sectorAreaModel k₀ (τ - s₁)).comp τ ((hasDerivAt_id τ).sub_const s₁)
      exact h.congr_deriv (by ring)
    have hd2 : ∀ τ, HasDerivAt (fun x ↦ modelY k₀ (x - s₁) / 2) (modelX k₀ (τ - s₁) / 2) τ :=
      fun τ ↦ by
        have h := ((hasDerivAt_modelY k₀ (τ - s₁)).div_const 2).comp τ
          ((hasDerivAt_id τ).sub_const s₁)
        exact h.congr_deriv (by ring)
    have hd3 : ∀ τ, HasDerivAt (fun x ↦ modelX k₀ (x - s₁) / 2) (genCos k₀ (τ - s₁) / 2) τ :=
      fun τ ↦ by
        have h := ((hasDerivAt_modelX k₀ (τ - s₁)).div_const 2).comp τ
          ((hasDerivAt_id τ).sub_const s₁)
        exact h.congr_deriv (by ring)
    have hupper := sectorAreaOn_le_of_ge_curvature_Icc hs₁₃ hD13 hu13 (hc4.mono hsub13) hinj13
      (κBar := fun _ ↦ k₀) (ABar := ABar)
      continuousOn_const
      (isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc fun _ _ ↦ rfl)
      hABar_cd3.contDiffOn
      (fun t ht ↦ by
        have h1 : iteratedDerivWithin 1 ABar (Icc s₁ s₃) t = modelY k₀ (t - s₁) / 2 := by
          rw [iteratedDerivWithin_one]
          exact (hd1 t).hasDerivWithinAt.derivWithin (hud13 t ht)
        have h3 : iteratedDerivWithin 3 ABar (Icc s₁ s₃) t = genCos k₀ (t - s₁) / 2 := by
          rw [iteratedDerivWithin_eq_iteratedDeriv hud13 hABar_cd3.contDiffAt ht,
              iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
              show deriv ABar = fun τ ↦ modelY k₀ (τ - s₁) / 2 from
                funext fun τ ↦ (hd1 τ).deriv,
              show deriv (fun τ ↦ modelY k₀ (τ - s₁) / 2) = fun τ ↦ modelX k₀ (τ - s₁) / 2 from
                funext fun τ ↦ (hd2 τ).deriv,
              (hd3 t).deriv]
        rw [h1, h3]
        have hivp := (sectorAreaModel_ivp k₀).1 (t - s₁)
        rw [deriv_sectorAreaModel, iteratedDeriv_three_sectorAreaModel] at hivp
        exact hivp)
      ⟨by simp [ABar],
        by rw [iteratedDerivWithin_one,
              (hd1 s₁).hasDerivWithinAt.derivWithin (hud13 s₁ (left_mem_Icc.2 hs₁₃.le))]
           simp,
        by rw [iteratedDerivWithin_eq_iteratedDeriv hud13
                (hABar_cd3.of_le (by norm_num)).contDiffAt (left_mem_Icc.2 hs₁₃.le),
              iteratedDeriv_succ, iteratedDeriv_one,
              show deriv ABar = fun τ ↦ modelY k₀ (τ - s₁) / 2 from
                funext fun τ ↦ (hd1 τ).deriv,
              (hd2 s₁).deriv]
           simp⟩
      (fun t ht ↦ by
        have hκ_eq : affineCurvatureOn c (Icc s₁ s₃) t = affineCurvatureOn c (Icc a b) t := by
          simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin]
          rw [iteratedFDerivWithin_subset hsub13 hud13 hud (hc4.of_le (by norm_num)) ht,
            iteratedFDerivWithin_subset hsub13 hud13 hud (hc4.of_le (by norm_num)) ht]
        rw [hκ_eq]
        exact hk₀ t (hsub13 ht))
    exact hupper.1
  have hlen_le : s₃ - s₁ ≤ b - a := by linarith [hs₁.1, hs₃.2]
  have hmodel_mono := (strictMono_sectorAreaModel k₀).monotone hlen_le
  linarith

/-- **Remark 4.4 (`\label{fig:low_example}`, lines 1072–1106):** for the symmetric arc
$\overline{c}_{k_0} : [-L, L] \to \mathbb{R}^2$ ($L > 0$, with $k_0 \le 0$ or
$k_0 \le (\pi/L)^2$ so that $\overline{x}_{k_0}(L) \ge 0$) with vertices
$p_1 = \overline{c}_{k_0}(-L)$, $p_2 = (0, 0)$, and $p_3 = \overline{c}_{k_0}(L)$, we have
$\mathrm{area}(\triangle p_1 p_2 p_3) = \overline{x}_{k_0}(L)\overline{y}_{k_0}(L)$
and, for $k_0 < 0$,
$\frac{\mathrm{area}(\triangle p_1 p_2 p_3)}{\overline{A}_{k_0}(2L)} - 1 =
-\frac{\si_{k_0}(L) - L}{\si_{k_0}(L)\co_{k_0}(L) - L}$. -/
theorem remark_sharpness_inside_tri (k₀ L : ℝ) (hL : 0 < L)
    (hk₀ : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / L) ^ 2) :
    triangleArea (modelConicCurve k₀ (-L)) (modelConicCurve k₀ 0) (modelConicCurve k₀ L) =
      modelX k₀ L * modelY k₀ L ∧
    (k₀ < 0 →
      triangleArea (modelConicCurve k₀ (-L)) (modelConicCurve k₀ 0) (modelConicCurve k₀ L) /
        sectorAreaModel k₀ (2 * L) - 1 =
      -(genSin k₀ L - L) / (genSin k₀ L * genCos k₀ L - L)) := by
  have htri : triangleArea (modelConicCurve k₀ (-L)) (modelConicCurve k₀ 0)
      (modelConicCurve k₀ L) = modelX k₀ L * modelY k₀ L := by
    simp only [triangleArea, modelConicCurve, modelX_neg, modelY_neg, modelX_zero, modelY_zero,
      Affine.planarDetForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.sub_apply]
    have hdet : (0 - -modelX k₀ L) * (modelY k₀ L - modelY k₀ L) -
        (0 - modelY k₀ L) * (modelX k₀ L - -modelX k₀ L) =
        2 * (modelX k₀ L * modelY k₀ L) := by ring
    have hx_nonneg : 0 ≤ modelX k₀ L := genSin_nonneg_of_nonneg hL.le hk₀
    rw [hdet, abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hx_nonneg (modelY_nonneg k₀ L)))]
    ring
  refine ⟨htri, fun hk_neg ↦ ?_⟩
  rw [htri]
  have hA_pos : 0 < sectorAreaModel k₀ (2 * L) := by
    rw [← sectorAreaModel_zero_arg k₀]
    exact strictMono_sectorAreaModel k₀ (by linarith)
  have hA_eq : sectorAreaModel k₀ (2 * L) = (L - genSin k₀ L * genCos k₀ L) / k₀ := by
    rw [sectorAreaModel_of_ne_zero hk_neg.ne, genSin_two_mul]
    field_simp [hk_neg.ne]
  have hden1 : L - genSin k₀ L * genCos k₀ L ≠ 0 := by
    intro h0
    have hA0 : sectorAreaModel k₀ (2 * L) = 0 := by rw [hA_eq, h0, zero_div]
    linarith
  have hy_eq : modelY k₀ L = (1 - genCos k₀ L) / k₀ := by
    simp [modelY, constThirdKernel, hk_neg.ne]
  have hx_eq : modelX k₀ L = genSin k₀ L := rfl
  rw [hx_eq, hy_eq, hA_eq]
  calc (genSin k₀ L * ((1 - genCos k₀ L) / k₀)) / ((L - genSin k₀ L * genCos k₀ L) / k₀) - 1
      = (genSin k₀ L * (1 - genCos k₀ L)) / (L - genSin k₀ L * genCos k₀ L) - 1 := by
          rw [mul_div_assoc', div_div_div_cancel_right₀ hk_neg.ne]
    _ = (genSin k₀ L - L) / (L - genSin k₀ L * genCos k₀ L) := by
          field_simp [hden1]; ring
    _ = -(genSin k₀ L - L) / -(L - genSin k₀ L * genCos k₀ L) := (neg_div_neg_eq _ _).symm
    _ = -(genSin k₀ L - L) / (genSin k₀ L * genCos k₀ L - L) := by congr 1; ring

end InscribedTriangleBound

section IntroTheoremA

/-- **Introduction Theorem A (`\label{introthmA}`, lines 204–221, repaired with the standing
convex-boundary hypothesis from Theorem 4.1):**
Let $c, \overline{c} : [a, b] \to \mathbb{R}^2$ ($a < b$) be $C^4$ affine unit-speed curves
with $c$ positively oriented along the boundary of a convex open set $D \subseteq \mathbb{R}^2$
and $c(s) \neq c(a)$ for $s \in (a, b)$. Assume $\overline{\varkappa}$ satisfies any of:
- **(a)** $\overline{\varkappa}$ is constant on $[a, b]$,
- **(b)** $\overline{\varkappa} \le 0$ on $[a, b]$, or
- **(c)** $\overline{\varkappa} \le k_1$ on $[a, b]$ for a constant $k_1 > 0$ with
  $k_1 \le (\pi/(b-a))^2$.

Then $\varkappa \le \overline{\varkappa}$ on $[a, b]$ implies
$A_{c, a, c(a)}(b) \ge A_{\overline{c}, a, \overline{c}(a)}(b)$,
$\varkappa \ge \overline{\varkappa}$ on $[a, b]$ implies
$A_{c, a, c(a)}(b) \le A_{\overline{c}, a, \overline{c}(a)}(b)$,
and in either case equality of sector areas implies $c$ is the image of $\overline{c}$ under a
unique special affine motion. -/
theorem introThmA_repaired
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c cBar : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit_c : IsAffineUnitSpeedOn c (Icc a b)) (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : ∀ s ∈ Ioo a b, c s ≠ c a)
    (hunit_cBar : IsAffineUnitSpeedOn cBar (Icc a b)) (hcBar4 : ContDiffOn ℝ 4 cBar (Icc a b))
    (hκBar_cond :
      (∃ k₀ : ℝ, ∀ s ∈ Icc a b, affineCurvatureOn cBar (Icc a b) s = k₀) ∨
      (∀ s ∈ Icc a b, affineCurvatureOn cBar (Icc a b) s ≤ 0) ∨
      (∃ k₁ : ℝ, 0 < k₁ ∧ k₁ ≤ (Real.pi / (b - a)) ^ 2 ∧
        ∀ s ∈ Icc a b, affineCurvatureOn cBar (Icc a b) s ≤ k₁)) :
    ((∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ affineCurvatureOn cBar (Icc a b) s) →
      sectorAreaOn cBar (Icc a b) a (cBar a) b ≤ sectorAreaOn c (Icc a b) a (c a) b) ∧
    ((∀ s ∈ Icc a b, affineCurvatureOn cBar (Icc a b) s ≤ affineCurvatureOn c (Icc a b) s) →
      sectorAreaOn c (Icc a b) a (c a) b ≤ sectorAreaOn cBar (Icc a b) a (cBar a) b) ∧
    (sectorAreaOn c (Icc a b) a (c a) b = sectorAreaOn cBar (Icc a b) a (cBar a) b →
      ((∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ affineCurvatureOn cBar (Icc a b) s) ∨
       (∀ s ∈ Icc a b, affineCurvatureOn cBar (Icc a b) s ≤ affineCurvatureOn c (Icc a b) s)) →
      ∃! φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        IsSpecialAffineMotion φ ∧ ∀ s ∈ Icc a b, c s = φ (cBar s)) := by
  have hne : (Icc a b).Nontrivial :=
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  have hκBar_cont : ContinuousOn (affineCurvatureOn cBar (Icc a b)) (Icc a b) :=
    continuousOn_affineCurvatureOn ordConnected_Icc hne (hcBar4.of_le (by norm_num))
  have hpos : IsForwardPositiveOn
      (lagrangeKernel 3 (twoTermCoeff 3 1 (affineCurvatureOn cBar (Icc a b)))) (Icc a b) := by
    rcases hκBar_cond with ⟨k₀, hk₀⟩ | hnonpos | ⟨k₁, hk₁_pos, hk₁_len, hk₁_le⟩
    · exact isForwardPositiveOn_lagrangeKernel_three_one_of_const ordConnected_Icc hk₀
    · exact isForwardPositiveOn_lagrangeKernel_three_one_of_nonpos ordConnected_Icc
        hκBar_cont hnonpos
    · exact isForwardPositiveOn_lagrangeKernel_three_one_of_length_bound ordConnected_Icc
        (L := b - a) (sub_pos.2 hab) (fun r hr s hs ↦ by linarith [hr.1, hs.2])
        hκBar_cont hk₁_le hk₁_len
  have hABar_cd : ContDiffOn ℝ 3 (sectorAreaOn cBar (Icc a b) a (cBar a)) (Icc a b) :=
    contDiffOn_sectorAreaOn ordConnected_Icc hne (hcBar4.of_le (by norm_num))
      (left_mem_Icc.2 hab.le) (cBar a)
  have hABar_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 (sectorAreaOn cBar (Icc a b) a (cBar a)) (Icc a b) s +
        affineCurvatureOn cBar (Icc a b) s *
          iteratedDerivWithin 1 (sectorAreaOn cBar (Icc a b) a (cBar a)) (Icc a b) s =
        1 / 2 := fun s hs ↦ by
    have h := (sectorAreaOn_ode ordConnected_Icc hne (hcBar4.of_le (by norm_num)) hunit_cBar
      (left_mem_Icc.2 hab.le) (cBar a)).2.2.2.2 s hs
    rwa [iteratedDerivWithin_one]
  have hABar_init : sectorAreaOn cBar (Icc a b) a (cBar a) a = 0 ∧
      iteratedDerivWithin 1 (sectorAreaOn cBar (Icc a b) a (cBar a)) (Icc a b) a = 0 ∧
      iteratedDerivWithin 2 (sectorAreaOn cBar (Icc a b) a (cBar a)) (Icc a b) a = 0 := by
    obtain ⟨hA0, hA1, hA2⟩ := sectorAreaOn_basepoint_init ordConnected_Icc hne
      (hcBar4.of_le (by norm_num)) (left_mem_Icc.2 hab.le)
    exact ⟨hA0, by rwa [iteratedDerivWithin_one], hA2⟩
  have h_le_case := sectorAreaOn_ge_of_le_curvature_Icc hab hD hunit_c hc4 hinj
    hκBar_cont hpos hABar_cd hABar_ode hABar_init
  have h_ge_case := sectorAreaOn_le_of_ge_curvature_Icc hab hD hunit_c hc4 hinj
    hκBar_cont hpos hABar_cd hABar_ode hABar_init
  refine ⟨fun hκ_le ↦ (h_le_case hκ_le).1, fun hκ_ge ↦ (h_ge_case hκ_ge).1,
    fun heq hcomp ↦ ?_⟩
  have hκ_eq : ∀ s ∈ Icc a b,
      affineCurvatureOn c (Icc a b) s = affineCurvatureOn cBar (Icc a b) s := by
    rcases hcomp with hκ_le | hκ_ge
    · exact (h_le_case hκ_le).2 heq
    · exact (h_ge_case hκ_ge).2 heq
  exact existsUnique_specialAffineMotion_of_affineCurvatureOn_eq ordConnected_Icc hne
    (hcBar4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))
    (hc4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hunit_cBar hunit_c
    (fun s hs ↦ (hκ_eq s hs).symm)

end IntroTheoremA

end

end Papers.arxiv_2302_03809
