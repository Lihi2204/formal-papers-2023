module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.PolarDeformation
public import Papers.arxiv_2306_02905.PartialNonDegeneracy
public import Papers.arxiv_2306_02905.SemiholoEquivalence
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalence of Isolated Singularity and Strong Partial Non-Degeneracy

This module formalizes Proposition 4.3 (`\label{prop:strongboundary2}`) and Corollary 4.4
(`\label{non-isolated}`) in Section 4 of Bode and Sánchez Quiceno (`arXiv:2306.02905v1`), proved
under standard Lean axioms. The companion counterexamples (`condMiiiWitnessPoly`,
`errataProp43Poly`, and `errataCor44Poly`) live in
`Papers.«arxiv-2306.02905».IsolatedCounterexamples`.

## Main declarations

- `Papers.«arxiv-2306.02905».IsPolarRootParam`, `Papers.«arxiv-2306.02905».IsPolarRootParamU`,
  `Papers.«arxiv-2306.02905».SatisfiesCondMi`,
  `Papers.«arxiv-2306.02905».SatisfiesCondMiiRepaired`,
  `Papers.«arxiv-2306.02905».SatisfiesCondMiiPrinted`,
  `Papers.«arxiv-2306.02905».SatisfiesCondMiii`,
  `Papers.«arxiv-2306.02905».SatisfiesCondMiiiPrinted`,
  `Papers.«arxiv-2306.02905».satisfiesCondMiii_imp_satisfiesCondMiiiPrinted`,
  `Papers.«arxiv-2306.02905».puncturedIsolatedSingularity_iff_isSPND_of_condM`,
  `Papers.«arxiv-2306.02905».isolatedSingularity_iff_isSPND_of_condM`: Conditions `(M-i)`,
  repaired `(M-ii)` ($j \in \{2, 3\}$) and printed `(M-ii)` ($j \in \{1, 2\}$), proof-consistent
  and printed `(M-iii)`, and Proposition 4.3.
- `Papers.«arxiv-2306.02905».not_isPuncturedIsolatedSingularity_of_local_condM`,
  `Papers.«arxiv-2306.02905».not_isPuncturedIsolatedSingularity_of_condM_common_root`,
  `Papers.«arxiv-2306.02905».not_hasIsolatedSingularity_of_condM_common_root`: repaired local and
  global forms of Corollary 4.4.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`): Section 4 (`\label{section5}`), Proposition 4.3
(`\label{prop:strongboundary2}`, lines 1248–1378), and Corollary 4.4 (`\label{non-isolated}`,
lines 1415–1417).

## Formalization notes

1. **Proposition 4.3 (`\label{prop:strongboundary2}`, line 1251)**: Condition `(M-ii)` prints
   $j = 1, 2$ instead of $j = 2, 3$ (while lines 1278–1286 apply `(M-ii)` to $s_{2,f}$ and
   $s_{3,f}$). We formalize `SatisfiesCondMiiRepaired` ($j \in \{2, 3\}$) for
   `isolatedSingularity_iff_isSPND_of_condM` and record the printed $j \in \{1, 2\}$ formulation in
   `SatisfiesCondMiiPrinted` (refuted in `IsolatedCounterexamples`).
2. **Proposition 4.3 (`\label{prop:strongboundary2}`, lines 1252 and 1310–1326, formalization
   note)**: Condition `(M-iii)` prints $(f_x(u, 0))_{P_i} = 0$ and $(f_x(0, v))_{P_i} = 0$
   (`SatisfiesCondMiiiPrinted`), whereas the proof (lines 1310–1326) uses
   $((f_x)_{P_i})(u, 0) = 0$ and $((f_x)_{P_i})(0, v) = 0$ (`SatisfiesCondMiii`). We prove
   `satisfiesCondMiii_imp_satisfiesCondMiiiPrinted`, while `IsolatedCounterexamples` proves that the
   converse fails in general.
3. **Corollary 4.4 (`\label{non-isolated}`, lines 1415–1417)**: The printed statement inverts the
   negation (*"does not satisfy (M-ii) nor (M-iii)"*);
   `not_hasIsolatedSingularity_of_condM_common_root` gives the repaired sufficient condition (and
   `IsolatedCounterexamples` refutes the printed statement).
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2306_02905

private theorem sign_or_exists_zero_on_Ioo_prod {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ioo 0 δ ×ˢ Set.Ioo a b)) :
    (∀ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, 0 < φ p) ∨
      (∀ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p < 0) ∨
      (∃ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p = 0) := by
  by_cases hz : ∃ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p = 0
  · exact Or.inr (Or.inr hz)
  · push Not at hz
    have hp₀ : (δ / 2, (a + b) / 2) ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hprec : IsPreconnected (Set.Ioo 0 δ ×ˢ Set.Ioo a b) :=
      isPreconnected_Ioo.prod isPreconnected_Ioo
    rcases lt_or_gt_of_ne (hz _ hp₀) with hneg | hpos
    · right; left; intro p hp
      rcases lt_or_gt_of_ne (hz p hp) with h | h
      · exact h
      · obtain ⟨q, hq, hq0⟩ := hprec.intermediate_value hp₀ hp hφ ⟨hneg.le, h.le⟩
        exact absurd hq0 (hz q hq)
    · left; intro p hp
      rcases lt_or_gt_of_ne (hz p hp) with h | h
      · obtain ⟨q, hq, hq0⟩ := hprec.intermediate_value hp hp₀ hφ ⟨h.le, hpos.le⟩
        exact absurd hq0 (hz q hq)
      · exact h

private theorem isLocalExtr_of_strict_sign_on_rect {δ δ' a b a' b' τ₀ : ℝ}
    (hδ' : 0 < δ') (hδ_le : δ' ≤ δ) (ha_le : a ≤ a') (hb_le : b' ≤ b) (hτ₀ : τ₀ ∈ Set.Ioo a' b')
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContinuousOn Φ (Set.Ioo (-δ) δ ×ˢ Set.Ioo a b)) (h0 : Φ (0, τ₀) = 0)
    (hsign : (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo a' b', 0 < Φ p) ∨
      (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo a' b', Φ p < 0)) : IsLocalExtr (fun τ ↦ Φ (0, τ)) τ₀ := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ' hδ_le
  have hlim : ∀ τ ∈ Set.Ioo a' b',
      Tendsto (fun s : ℝ ↦ Φ (s, τ)) (𝓝[>] 0) (𝓝 (Φ (0, τ))) := fun τ hτ ↦
    ((hΦ.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by simp [hδ_pos], by simp [hδ_pos]⟩,
        ⟨by simp; linarith [hτ.1], by simp; linarith [hτ.2]⟩⟩)).comp
      (continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ ↦ τ)).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hIoo : Set.Ioo a' b' ∈ 𝓝 τ₀ := isOpen_Ioo.mem_nhds hτ₀
  rcases hsign with hpos | hneg
  · exact Or.inl (IsMinOn.isLocalMin (fun τ hτ ↦ by
      change Φ (0, τ₀) ≤ Φ (0, τ); rw [h0]
      exact ge_of_tendsto (hlim τ hτ)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ') fun s hs ↦ (hpos (s, τ) ⟨hs, hτ⟩).le)) hIoo)
  · exact Or.inr (IsMaxOn.isLocalMax (fun τ hτ ↦ by
      change Φ (0, τ) ≤ Φ (0, τ₀); rw [h0]
      exact le_of_tendsto (hlim τ hτ)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ') fun s hs ↦ (hneg (s, τ) ⟨hs, hτ⟩).le)) hIoo)


/-! ### Conditions `(M-i)`, `(M-ii)`, `(M-iii)` and Proposition 4.3 -/

/-- Local $C^1$ immersed root parametrization $\tau \mapsto (u(\tau), t(\tau))$ of
$(h)_P(u, e^{it}) = 0$ on $(\tau_0 - \varepsilon, \tau_0 + \varepsilon)$. -/
def IsPolarRootParam (P : WeightVec) (h : MixedPolynomial) (τ₀ ε : ℝ)
    (u : ℝ → ℂ) (t : ℝ → ℝ) : Prop :=
  0 < ε ∧ ContDiffOn ℝ 1 u (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
    ContDiffOn ℝ 1 t (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
    (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), deriv u τ ≠ 0 ∨ deriv t τ ≠ 0) ∧
    ∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), polarFaceMap P h (u τ) (t τ) = 0

theorem isPolarRootParam_def (P : WeightVec) (h : MixedPolynomial) (τ₀ ε : ℝ)
    (u : ℝ → ℂ) (t : ℝ → ℝ) :
    IsPolarRootParam P h τ₀ ε u t ↔
      0 < ε ∧ ContDiffOn ℝ 1 u (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
        ContDiffOn ℝ 1 t (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
        (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), deriv u τ ≠ 0 ∨ deriv t τ ≠ 0) ∧
        ∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), polarFaceMap P h (u τ) (t τ) = 0 := by rfl

/-- Symmetric $u$-polar local $C^1$ immersed root parametrization
$\tau \mapsto (t(\tau), v(\tau))$ of $(h)_P(e^{it}, v) = 0$ on
$(\tau_0 - \varepsilon, \tau_0 + \varepsilon)$. -/
def IsPolarRootParamU (P : WeightVec) (h : MixedPolynomial) (τ₀ ε : ℝ)
    (t : ℝ → ℝ) (v : ℝ → ℂ) : Prop :=
  0 < ε ∧ ContDiffOn ℝ 1 t (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
    ContDiffOn ℝ 1 v (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
    (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), deriv t τ ≠ 0 ∨ deriv v τ ≠ 0) ∧
    ∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), polarFaceMapU P h (t τ) (v τ) = 0

theorem isPolarRootParamU_def (P : WeightVec) (h : MixedPolynomial) (τ₀ ε : ℝ)
    (t : ℝ → ℝ) (v : ℝ → ℂ) :
    IsPolarRootParamU P h τ₀ ε t v ↔
      0 < ε ∧ ContDiffOn ℝ 1 t (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
        ContDiffOn ℝ 1 v (Set.Ioo (τ₀ - ε) (τ₀ + ε)) ∧
        (∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), deriv t τ ≠ 0 ∨ deriv v τ ≠ 0) ∧
        ∀ τ ∈ Set.Ioo (τ₀ - ε) (τ₀ + ε), polarFaceMapU P h (t τ) (v τ) = 0 := by rfl

private theorem isPolarRootParam_swap_neg_iff {P : WeightVec} {h : MixedPolynomial}
    {τ₀ ε : ℝ} {v : ℝ → ℂ} {t : ℝ → ℝ} :
    IsPolarRootParam (swapWeight P) (-swapPoly h) τ₀ ε v t ↔ IsPolarRootParamU P h τ₀ ε t v := by
  simp only [IsPolarRootParam, IsPolarRootParamU, polarFaceMap_neg, polarFaceMap_swapPoly,
    neg_eq_zero]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h3, h2, fun τ hτ ↦ (h4 τ hτ).symm, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h3, h2, fun τ hτ ↦ (h4 τ hτ).symm, h5⟩⟩

private theorem isPolarRootParamU_swap_neg_iff {P : WeightVec} {h : MixedPolynomial}
    {τ₀ ε : ℝ} {t : ℝ → ℝ} {u : ℝ → ℂ} :
    IsPolarRootParamU (swapWeight P) (-swapPoly h) τ₀ ε t u ↔ IsPolarRootParam P h τ₀ ε u t := by
  simp only [IsPolarRootParam, IsPolarRootParamU, polarFaceMapU_neg, polarFaceMapU_swapPoly,
    neg_eq_zero]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h3, h2, fun τ hτ ↦ (h4 τ hτ).symm, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h3, h2, fun τ hτ ↦ (h4 τ hτ).symm, h5⟩⟩

/-- Condition `(M-i)` for a mixed polynomial $f$: $s_{1,f}$ is nice and inner Newton
non-degenerate (`IND`). -/
def SatisfiesCondMi (f : MixedPolynomial) : Prop := IsNice (s1 f) ∧ IsIND (s1 f)

theorem satisfiesCondMi_def (f : MixedPolynomial) :
    SatisfiesCondMi f ↔ IsNice (s1 f) ∧ IsIND (s1 f) := by rfl

/-- Repaired Condition `(M-ii)` ($j \in \{2, 3\}$) for a mixed polynomial $f$: along every local
$C^1$ immersed root parametrization of $(s_{1,f})_P = 0$ in either polar chart $(u, e^{it})$ or
$(e^{it}, v)$ for an effective $1$-face weight $P$ of $s_{1,f}$, neither $(s_{2,f})_P$ nor
$(s_{3,f})_P$ attains a zero local extremum. (On $(\mathbb{C}^*)^2$, both polar charts agree up to
positive radial rescaling, while the two charts symmetrically cover $\{u = 0\}$ and $\{v = 0\}$.) -/
def SatisfiesCondMiiRepaired (f : MixedPolynomial) : Prop :=
  ∀ P ∈ effectiveOneFaceWeights (s1 f), ∀ (τ₀ ε : ℝ),
    (∀ (u : ℝ → ℂ) (t : ℝ → ℝ), IsPolarRootParam P (s1 f) τ₀ ε u t →
      (polarFaceMap P (s2 f) (u τ₀) (t τ₀) = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) τ₀) ∧
      (polarFaceMap P (s3 f) (u τ₀) (t τ₀) = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (t τ)).re) τ₀)) ∧
    (∀ (t : ℝ → ℝ) (v : ℝ → ℂ), IsPolarRootParamU P (s1 f) τ₀ ε t v →
      (polarFaceMapU P (s2 f) (t τ₀) (v τ₀) = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMapU P (s2 f) (t τ) (v τ)).re) τ₀) ∧
      (polarFaceMapU P (s3 f) (t τ₀) (v τ₀) = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMapU P (s3 f) (t τ) (v τ)).re) τ₀))

theorem satisfiesCondMiiRepaired_def (f : MixedPolynomial) :
    SatisfiesCondMiiRepaired f ↔
      ∀ P ∈ effectiveOneFaceWeights (s1 f), ∀ (τ₀ ε : ℝ),
        (∀ (u : ℝ → ℂ) (t : ℝ → ℝ), IsPolarRootParam P (s1 f) τ₀ ε u t →
          (polarFaceMap P (s2 f) (u τ₀) (t τ₀) = 0 →
            ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) τ₀) ∧
          (polarFaceMap P (s3 f) (u τ₀) (t τ₀) = 0 →
            ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (t τ)).re) τ₀)) ∧
        (∀ (t : ℝ → ℝ) (v : ℝ → ℂ), IsPolarRootParamU P (s1 f) τ₀ ε t v →
          (polarFaceMapU P (s2 f) (t τ₀) (v τ₀) = 0 →
            ¬ IsLocalExtr (fun τ ↦ (polarFaceMapU P (s2 f) (t τ) (v τ)).re) τ₀) ∧
          (polarFaceMapU P (s3 f) (t τ₀) (v τ₀) = 0 →
            ¬ IsLocalExtr (fun τ ↦ (polarFaceMapU P (s3 f) (t τ) (v τ)).re) τ₀)) := by rfl

/-- Proof-consistent Condition `(M-iii)` for a mixed polynomial $f$ (matching lines 1310–1326 of
`arXiv:2306.02905v1`): for every effective $1$-face weight $P$ of $s_{1,f}$, the $P$-face
functions $(f_v)_P, (f_{\bar v})_P, (f_u)_P, (f_{\bar u})_P$ have no common zero on
$\{v = 0\} \cap (\mathbb{C}^*)^2$, $\{u = 0\} \cap (\mathbb{C}^*)^2$, or $(\mathbb{C}^*)^2$
(equivalently, no common zero in $\mathbb{C}^2 \setminus \{0\}$). Compare
`SatisfiesCondMiiiPrinted`, which formalizes the literal line-1252 axis-restriction order
$(f_x(u, 0))_{P_i}$ and $(f_x(0, v))_{P_i}$. -/
def SatisfiesCondMiii (f : MixedPolynomial) : Prop :=
  ∀ P ∈ effectiveOneFaceWeights (s1 f),
    {z ∈ torusC2 | evalMixed (restrictVZero (faceFunction P (pderivV f))) z = 0 ∧
      evalMixed (restrictVZero (faceFunction P (pderivVbar f))) z = 0 ∧
      evalMixed (restrictVZero (faceFunction P (pderivU f))) z = 0 ∧
      evalMixed (restrictVZero (faceFunction P (pderivUbar f))) z = 0} = ∅ ∧
    {z ∈ torusC2 | evalMixed (restrictUZero (faceFunction P (pderivV f))) z = 0 ∧
      evalMixed (restrictUZero (faceFunction P (pderivVbar f))) z = 0 ∧
      evalMixed (restrictUZero (faceFunction P (pderivU f))) z = 0 ∧
      evalMixed (restrictUZero (faceFunction P (pderivUbar f))) z = 0} = ∅ ∧
    {z ∈ torusC2 | evalMixed (faceFunction P (pderivV f)) z = 0 ∧
      evalMixed (faceFunction P (pderivVbar f)) z = 0 ∧
      evalMixed (faceFunction P (pderivU f)) z = 0 ∧
      evalMixed (faceFunction P (pderivUbar f)) z = 0} = ∅

/-- Literal printed Condition `(M-iii)` on line 1252 of `arXiv:2306.02905v1`, taking
$(f_x(u, 0))_{P_i}$ and $(f_x(0, v))_{P_i}$ (restricting an axis to zero before taking the
$P_i$-face function). -/
def SatisfiesCondMiiiPrinted (f : MixedPolynomial) : Prop :=
  ∀ P ∈ effectiveOneFaceWeights (s1 f),
    {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (pderivV f))) z = 0 ∧
      evalMixed (faceFunction P (restrictVZero (pderivVbar f))) z = 0 ∧
      evalMixed (faceFunction P (restrictVZero (pderivU f))) z = 0 ∧
      evalMixed (faceFunction P (restrictVZero (pderivUbar f))) z = 0} = ∅ ∧
    {z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (pderivV f))) z = 0 ∧
      evalMixed (faceFunction P (restrictUZero (pderivVbar f))) z = 0 ∧
      evalMixed (faceFunction P (restrictUZero (pderivU f))) z = 0 ∧
      evalMixed (faceFunction P (restrictUZero (pderivUbar f))) z = 0} = ∅ ∧
    {z ∈ torusC2 | evalMixed (faceFunction P (pderivV f)) z = 0 ∧
      evalMixed (faceFunction P (pderivVbar f)) z = 0 ∧
      evalMixed (faceFunction P (pderivU f)) z = 0 ∧
      evalMixed (faceFunction P (pderivUbar f)) z = 0} = ∅

theorem satisfiesCondMiiiPrinted_def (f : MixedPolynomial) :
    SatisfiesCondMiiiPrinted f ↔
      ∀ P ∈ effectiveOneFaceWeights (s1 f),
        {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (pderivV f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (pderivVbar f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (pderivU f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (pderivUbar f))) z = 0} = ∅ ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (pderivV f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (pderivVbar f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (pderivU f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (pderivUbar f))) z = 0} = ∅ ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (pderivV f)) z = 0 ∧
          evalMixed (faceFunction P (pderivVbar f)) z = 0 ∧
          evalMixed (faceFunction P (pderivU f)) z = 0 ∧
          evalMixed (faceFunction P (pderivUbar f)) z = 0} = ∅ := by rfl

theorem satisfiesCondMiii_iff_ne_zero {f : MixedPolynomial} :
    SatisfiesCondMiii f ↔
      ∀ P ∈ effectiveOneFaceWeights (s1 f), ∀ z : C2, z ≠ 0 →
        ¬ (evalMixed (faceFunction P (pderivU f)) z = 0 ∧
          evalMixed (faceFunction P (pderivUbar f)) z = 0 ∧
          evalMixed (faceFunction P (pderivV f)) z = 0 ∧
          evalMixed (faceFunction P (pderivVbar f)) z = 0) := by
  refine ⟨fun h P hP z hzne ⟨hu, hub, hv, hvb⟩ ↦ ?_, fun h P hP ↦ ⟨?_, ?_, ?_⟩⟩
  · by_cases hz0 : z 0 = 0
    · have hz1 : z 1 ≠ 0 := fun h1 ↦ hzne (ext_C2 (by simp [hz0]) (by simp [h1]))
      have hmk : mkC2 0 (z 1) = z := by rw [← hz0, mkC2_eta]
      exact Set.eq_empty_iff_forall_notMem.mp (h P hP).2.1 (mkC2 1 (z 1))
        ⟨mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, hz1⟩,
          by simpa [evalMixed_restrictUZero, hmk] using hv,
          by simpa [evalMixed_restrictUZero, hmk] using hvb,
          by simpa [evalMixed_restrictUZero, hmk] using hu,
          by simpa [evalMixed_restrictUZero, hmk] using hub⟩
    · by_cases hz1 : z 1 = 0
      · have hmk : mkC2 (z 0) 0 = z := by rw [← hz1, mkC2_eta]
        exact Set.eq_empty_iff_forall_notMem.mp (h P hP).1 (mkC2 (z 0) 1)
          ⟨mkC2_mem_torusC2_iff.mpr ⟨hz0, one_ne_zero⟩,
            by simpa [evalMixed_restrictVZero, hmk] using hv,
            by simpa [evalMixed_restrictVZero, hmk] using hvb,
            by simpa [evalMixed_restrictVZero, hmk] using hu,
            by simpa [evalMixed_restrictVZero, hmk] using hub⟩
      · exact Set.eq_empty_iff_forall_notMem.mp (h P hP).2.2 z
          ⟨mem_torusC2_iff.mpr ⟨hz0, hz1⟩, hv, hvb, hu, hub⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hv, hvb, hu, hub⟩
    exact h P hP (mkC2 (z 0) 0) (fun h0 ↦ (mem_torusC2_iff.mp hzT).1
      (by simpa using congrArg (fun w : C2 ↦ w 0) h0))
      ⟨by simpa [evalMixed_restrictVZero] using hu, by simpa [evalMixed_restrictVZero] using hub,
        by simpa [evalMixed_restrictVZero] using hv, by simpa [evalMixed_restrictVZero] using hvb⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hv, hvb, hu, hub⟩
    exact h P hP (mkC2 0 (z 1)) (fun h0 ↦ (mem_torusC2_iff.mp hzT).2
      (by simpa using congrArg (fun w : C2 ↦ w 1) h0))
      ⟨by simpa [evalMixed_restrictUZero] using hu, by simpa [evalMixed_restrictUZero] using hub,
        by simpa [evalMixed_restrictUZero] using hv, by simpa [evalMixed_restrictUZero] using hvb⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hv, hvb, hu, hub⟩
    exact h P hP z (fun h0 ↦ (mem_torusC2_iff.mp hzT).1 (by simp [h0])) ⟨hu, hub, hv, hvb⟩

/-- Proof-consistent `(M-iii)` implies the literal line-1252 printed Condition `(M-iii)`. -/
theorem satisfiesCondMiii_imp_satisfiesCondMiiiPrinted {f : MixedPolynomial}
    (h : SatisfiesCondMiii f) : SatisfiesCondMiiiPrinted f := by
  intro P hP
  obtain ⟨h1, h2, h3⟩ := h P hP
  refine ⟨?_, ?_, h3⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, hv, hvb, hu, hub⟩
    have hchk (g : MixedPolynomial) (hg : evalMixed (faceFunction P (restrictVZero g)) z = 0) :
        evalMixed (restrictVZero (faceFunction P g)) z = 0 := by
      by_cases h0 : restrictVZero (faceFunction P g) = 0
      · simp [h0]
      · rwa [restrictVZero_faceFunction_eq_of_ne_zero h0]
    exact Set.eq_empty_iff_forall_notMem.mp h1 z ⟨hzT, hchk _ hv, hchk _ hvb, hchk _ hu, hchk _ hub⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, hv, hvb, hu, hub⟩
    have hchk (g : MixedPolynomial) (hg : evalMixed (faceFunction P (restrictUZero g)) z = 0) :
        evalMixed (restrictUZero (faceFunction P g)) z = 0 := by
      by_cases h0 : restrictUZero (faceFunction P g) = 0
      · simp [h0]
      · rwa [restrictUZero_faceFunction_eq_of_ne_zero h0]
    exact Set.eq_empty_iff_forall_notMem.mp h2 z ⟨hzT, hchk _ hv, hchk _ hvb, hchk _ hu, hchk _ hub⟩

private theorem satisfiesCondMi_swapPoly {f : MixedPolynomial} (h : SatisfiesCondMi f) :
    SatisfiesCondMi (swapPoly f) := by
  rw [satisfiesCondMi_def, s1_swapPoly, isNice_neg_iff, isIND_neg_iff, isNice_swapPoly_iff,
    isIND_swapPoly_iff]; exact h

private theorem satisfiesCondMiiRepaired_swapPoly {f : MixedPolynomial}
    (h : SatisfiesCondMiiRepaired f) : SatisfiesCondMiiRepaired (swapPoly f) := by
  intro P' hP' τ₀ ε
  rw [s1_swapPoly, effectiveOneFaceWeights_neg] at hP'
  have hP_mem : swapWeight P' ∈ effectiveOneFaceWeights (s1 f) := by
    rwa [← swapWeight_swapWeight P', mem_effectiveOneFaceWeights_swapPoly_iff] at hP'
  obtain ⟨h1, h2⟩ := h (swapWeight P') hP_mem τ₀ ε
  have hpf (g : MixedPolynomial) (w : ℂ) (r : ℝ) :
      polarFaceMap P' (swapPoly g) w r = polarFaceMapU (swapWeight P') g r w := by
    conv_lhs => rw [← swapWeight_swapWeight P']
    exact polarFaceMap_swapPoly (swapWeight P') g w r
  have hpfU (g : MixedPolynomial) (r : ℝ) (w : ℂ) :
      polarFaceMapU P' (swapPoly g) r w = polarFaceMap (swapWeight P') g w r := by
    conv_lhs => rw [← swapWeight_swapWeight P']
    exact polarFaceMapU_swapPoly (swapWeight P') g r w
  refine ⟨fun v t hp ↦ ?_, fun t u hp ↦ ?_⟩
  · rw [← swapWeight_swapWeight P', s1_swapPoly, isPolarRootParam_swap_neg_iff] at hp
    obtain ⟨ha, hb⟩ := h2 t v hp
    simp only [s2_swapPoly, s3_swapPoly, hpf]; exact ⟨hb, ha⟩
  · rw [← swapWeight_swapWeight P', s1_swapPoly, isPolarRootParamU_swap_neg_iff] at hp
    obtain ⟨ha, hb⟩ := h1 u t hp
    simp only [s2_swapPoly, s3_swapPoly, hpfU]; exact ⟨hb, ha⟩

private theorem satisfiesCondMiii_swapPoly {f : MixedPolynomial} (h : SatisfiesCondMiii f) :
    SatisfiesCondMiii (swapPoly f) := by
  rw [satisfiesCondMiii_iff_ne_zero] at h ⊢
  intro P' hP' z hzne ⟨hu, hub, hv, hvb⟩
  rw [s1_swapPoly, effectiveOneFaceWeights_neg] at hP'
  have hP_mem : swapWeight P' ∈ effectiveOneFaceWeights (s1 f) := by
    rwa [← swapWeight_swapWeight P', mem_effectiveOneFaceWeights_swapPoly_iff] at hP'
  have hsw_ne : mkC2 (z 1) (z 0) ≠ 0 := fun h0 ↦ hzne <| ext_C2
    (by simpa using congrArg (fun w : C2 ↦ w 1) h0) (by simpa using congrArg (fun w : C2 ↦ w 0) h0)
  have hff_sw (g : MixedPolynomial) :
      evalMixed (faceFunction P' (swapPoly g)) z =
        evalMixed (faceFunction (swapWeight P') g) (mkC2 (z 1) (z 0)) := by
    conv_lhs => rw [← swapWeight_swapWeight P', ← mkC2_eta z]
    rw [faceFunction_swapPoly, evalMixed_swapPoly]
  rw [pderivU_swapPoly, hff_sw] at hu; rw [pderivUbar_swapPoly, hff_sw] at hub
  rw [pderivV_swapPoly, hff_sw] at hv; rw [pderivVbar_swapPoly, hff_sw] at hvb
  exact h (swapWeight P') hP_mem (mkC2 (z 1) (z 0)) hsw_ne ⟨hv, hvb, hu, hub⟩

private theorem isPuncturedIsolatedSingularity_swapPoly {f : MixedPolynomial}
    (hiso : IsPuncturedIsolatedSingularity f) : IsPuncturedIsolatedSingularity (swapPoly f) := by
  obtain ⟨W₀, hW₀, hW₀_sub⟩ := (isPuncturedIsolatedSingularity_def f).mp hiso
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW₀
  refine (isPuncturedIsolatedSingularity_def _).mpr ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr,
    fun z ⟨hzB, hzS⟩ ↦ ?_⟩
  rw [← mkC2_eta z] at hzS
  have hsw_B : mkC2 (z 1) (z 0) ∈ Metric.ball (0 : C2) r := by
    rw [Metric.mem_ball, dist_zero_right] at hzB ⊢
    have hnsq : ‖mkC2 (z 1) (z 0)‖ ^ 2 = ‖z‖ ^ 2 := by
      conv_rhs => rw [← mkC2_eta z]
      rw [norm_mkC2_sq, norm_mkC2_sq, add_comm]
    rwa [show ‖mkC2 (z 1) (z 0)‖ = ‖z‖ by nlinarith [norm_nonneg (mkC2 (z 1) (z 0)), norm_nonneg z]]
  have h0 : mkC2 (z 1) (z 0) = 0 := hW₀_sub ⟨hball hsw_B, mem_singularSet_swapPoly_iff.mp hzS⟩
  exact ext_C2 (by simpa using congrArg (fun w : C2 ↦ w 1) h0)
    (by simpa using congrArg (fun w : C2 ↦ w 0) h0)

private theorem mem_singularSet_or_pderiv_zero_of_s1_s2 {f : MixedPolynomial} {z : C2}
    (hs1 : evalMixed (s1 f) z = 0) (hs2 : evalMixed (s2 f) z = 0) :
    z ∈ singularSet f ∨ (evalMixed (pderivU f) z = 0 ∧ evalMixed (pderivUbar f) z = 0) := by
  set a := evalMixed (pderivU f) z; set b := evalMixed (pderivUbar f) z
  set c := evalMixed (pderivV f) z; set d := evalMixed (pderivVbar f) z
  have hnorm_sq : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp (by simpa [a, b] using hs2)
  have hnorm : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
  by_cases ha : a = 0
  · exact Or.inr ⟨ha, norm_eq_zero.mp (by simpa [ha] using hnorm.symm)⟩
  · left
    have hn : ‖a‖ * ‖d‖ = ‖b‖ * ‖c‖ := by
      have h1 := congrArg norm (sub_eq_zero.mp (by simpa [a, b, c, d] using hs1))
      simpa only [norm_mul, RCLike.norm_conj] using h1
    rw [hnorm] at hn
    have hnb : ‖b‖ ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.mpr ha
    have hcd : ‖d‖ = ‖c‖ := mul_left_cancel₀ hnb hn
    have hs3 : evalMixed (s3 f) z = 0 := by
      rw [evalMixed_s3]; change (((‖c‖ ^ 2 - ‖d‖ ^ 2 : ℝ) : ℂ)) = 0; simp [hcd]
    exact mem_singularSet_iff.mpr ⟨hs1, hs2, hs3⟩

private theorem mem_singularSet_or_pderivV_zero_of_s1_s3 {f : MixedPolynomial} {z : C2}
    (hs1 : evalMixed (s1 f) z = 0) (hs3 : evalMixed (s3 f) z = 0) :
    z ∈ singularSet f ∨ (evalMixed (pderivV f) z = 0 ∧ evalMixed (pderivVbar f) z = 0) := by
  have h1 : evalMixed (s1 (swapPoly f)) (mkC2 (z 1) (z 0)) = 0 := by
    rw [s1_swapPoly, evalMixed_neg, evalMixed_swapPoly]; simp [hs1]
  have h2 : evalMixed (s2 (swapPoly f)) (mkC2 (z 1) (z 0)) = 0 := by
    rw [s2_swapPoly, evalMixed_swapPoly]; simpa using hs3
  rcases mem_singularSet_or_pderiv_zero_of_s1_s2 h1 h2 with hS | ⟨hu, hub⟩
  · exact Or.inl (by simpa using mem_singularSet_swapPoly_iff.mp hS)
  · rw [pderivU_swapPoly, evalMixed_swapPoly] at hu
    rw [pderivUbar_swapPoly, evalMixed_swapPoly] at hub
    exact Or.inr ⟨by simpa using hu, by simpa using hub⟩

/-- Core shrinking-rectangle non-coincidence lemma for Proposition 4.3 and Corollary 4.4. -/
private theorem no_common_s1_s2_s3_of_nonSingular_s1_face {f : MixedPolynomial}
    (hiso : IsPuncturedIsolatedSingularity f) {P : WeightVec} {u₀ : ℂ} {t₀ : ℝ}
    (hs1_0 : polarFaceMap P (s1 f) u₀ t₀ = 0)
    (hreg : mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I)) ∉ singularSet (faceFunction P (s1 f)))
    (hMii_loc : ∀ (ε : ℝ) (u : ℝ → ℂ) (t : ℝ → ℝ),
      IsPolarRootParam P (s1 f) 0 ε u t → u 0 = u₀ → t 0 = t₀ →
      (polarFaceMap P (s2 f) u₀ t₀ = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) 0) ∧
      (polarFaceMap P (s3 f) u₀ t₀ = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (t τ)).re) 0))
    (hMiii_pt : ¬ (evalMixed (faceFunction P (pderivU f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivUbar f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivV f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivVbar f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0)) :
    ¬ (polarFaceMap P (s2 f) u₀ t₀ = 0 ∧ polarFaceMap P (s3 f) u₀ t₀ = 0) := by
  rintro ⟨hs2_0, hs3_0⟩
  obtain ⟨δ, hδ, ε, hε, U, T, hU00, hT00, hU_cont, hT_cont, hU0_cd, hT0_cd, hderiv_ne, hsol⟩ :=
    exists_polarPolyLift_root_surface hs1_0 hreg
  obtain ⟨W₀, hW₀, hW₀_sub⟩ := (isPuncturedIsolatedSingularity_def f).mp hiso
  let dom := Set.Ioo (-δ) δ ×ˢ Set.Ioo (-ε) ε
  let γ : ℝ × ℝ → C2 := fun p ↦
    mkC2 ((p.1 : ℂ) ^ P.p1 * U p.1 p.2)
      ((p.1 : ℂ) ^ P.p2 * Complex.exp ((T p.1 p.2 : ℂ) * Complex.I))
  have hγ_cont : ContinuousOn γ dom :=
    (mkC2CLM.continuous.comp_continuousOn
      ((((Complex.continuous_ofReal.comp continuous_fst).pow P.p1).continuousOn.mul hU_cont).prodMk
        (((Complex.continuous_ofReal.comp continuous_fst).pow P.p2).continuousOn.mul
          (Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn hT_cont).mul
              (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ Complex.I) dom)))))).congr
      fun p _ ↦ by simp [γ]
  have hγ_base : γ (0, 0) = 0 := by
    apply ext_C2 <;> simp [γ, zero_pow P.p1_ne_zero, zero_pow P.p2_ne_zero]
  have hdom_nhds : dom ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, hδ⟩, ⟨by linarith, hε⟩⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((hγ_cont.continuousAt hdom_nhds).preimage_mem_nhds (hγ_base ▸ hW₀))
  have hparam : ∀ r : ℝ, 0 < r → r ≤ ε → IsPolarRootParam P (s1 f) 0 r (U 0) (T 0) :=
    fun r hr hle ↦ by
      have hsub : Set.Ioo (0 - r) (0 + r) ⊆ Set.Ioo (-ε) ε :=
        fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
      exact ⟨hr, hU0_cd.mono hsub, hT0_cd.mono hsub, fun τ hτ ↦ hderiv_ne τ (hsub hτ),
        fun τ hτ ↦ by simpa using hsol 0 ⟨by linarith, hδ⟩ τ (hsub hτ)⟩
  have hlift_cont (g : MixedPolynomial) :
      ContinuousOn (fun p : ℝ × ℝ ↦ polarPolyLift P g (U p.1 p.2) p.1 (T p.1 p.2)) dom :=
    (contDiff_polarPolyLift (n := 0) P g).continuous.comp_continuousOn
      (hU_cont.prodMk (continuousOn_fst.prodMk hT_cont))
  have hcontradict_branch (sj pd1 pd2 : MixedPolynomial)
      (hsj_0 : polarFaceMap P sj u₀ t₀ = 0) (hsj_im : ∀ z : C2, (evalMixed sj z).im = 0)
      (hno_extr : ∀ r : ℝ, 0 < r → r ≤ ε →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P sj (U 0 τ) (T 0 τ)).re) 0)
      (hor_pd : ∀ z : C2, evalMixed (s1 f) z = 0 → evalMixed sj z = 0 →
        z ∈ singularSet f ∨ (evalMixed pd1 z = 0 ∧ evalMixed pd2 z = 0))
      (hpd_ne : evalMixed (faceFunction P pd1) (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0 ∨
        evalMixed (faceFunction P pd2) (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0) :
      False := by
    have hex_g : ∃ g : MixedPolynomial, (g = pd1 ∨ g = pd2) ∧ polarFaceMap P g u₀ t₀ ≠ 0 := by
      rcases hpd_ne with h1 | h2
      · exact ⟨pd1, Or.inl rfl, by simpa [polarFaceMap_def] using h1⟩
      · exact ⟨pd2, Or.inr rfl, by simpa [polarFaceMap_def] using h2⟩
    obtain ⟨g, hg_choice, hg0_ne⟩ := hex_g
    have hψ0 : polarPolyLift P g (U 0 0) 0 (T 0 0) ≠ 0 := by simpa [hU00, hT00] using hg0_ne
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
      (((hlift_cont g).continuousAt hdom_nhds).preimage_mem_nhds (isOpen_ne.mem_nhds hψ0))
    set r := min (min δ ε) (min (r₁ / 2) (r₂ / 2))
    have hr_pos : 0 < r := lt_min (lt_min hδ hε) (lt_min (by positivity) (by positivity))
    have hr_δ : r ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_ε : r ≤ ε := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_r₁ : r < r₁ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have hr_r₂ : r < r₂ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    let Φ : ℝ × ℝ → ℝ := fun p ↦ (polarPolyLift P sj (U p.1 p.2) p.1 (T p.1 p.2)).re
    have hΦ_cont : ContinuousOn Φ dom := Complex.continuous_re.comp_continuousOn (hlift_cont sj)
    have hrect_sub : Set.Ioo 0 r ×ˢ Set.Ioo (-r) r ⊆ dom :=
      fun p ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hΦ_ne : ∀ p ∈ Set.Ioo 0 r ×ˢ Set.Ioo (-r) r, Φ p ≠ 0 := by
      rintro ⟨s, τ⟩ ⟨⟨hs0, hs1⟩, ⟨hτ0, hτ1⟩⟩ hΦ0; dsimp only at hs0 hs1 hτ0 hτ1
      have hp_b₁ : (s, τ) ∈ Metric.ball (0, 0) r₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hp_b₂ : (s, τ) ∈ Metric.ball (0, 0) r₂ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hs1_γ : evalMixed (s1 f) (γ (s, τ)) = 0 := by
        rw [evalMixed_scale_eq_polarPolyLift,
          hsol s ⟨by linarith, by linarith⟩ τ ⟨by linarith, by linarith⟩, mul_zero]
      have hsj_γ : evalMixed sj (γ (s, τ)) = 0 := by
        refine Complex.ext ?_ (hsj_im (γ (s, τ)))
        rw [evalMixed_scale_eq_polarPolyLift, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        change s ^ minRadialDegNat P sj * Φ (s, τ) = 0; rw [hΦ0, mul_zero]
      rcases hor_pd (γ (s, τ)) hs1_γ hsj_γ with hS | ⟨hpd1_0, hpd2_0⟩
      · have hγ0 : γ (s, τ) = 0 := hW₀_sub ⟨hball₁ hp_b₁, hS⟩
        have hv0 : (s : ℂ) ^ P.p2 * Complex.exp ((T s τ : ℂ) * Complex.I) = 0 := by
          simpa [γ] using congrArg (fun w : C2 ↦ w 1) hγ0
        exact mul_ne_zero (pow_ne_zero P.p2 (Complex.ofReal_ne_zero.mpr hs0.ne'))
          (Complex.exp_ne_zero _) hv0
      · have hg_γ : evalMixed g (γ (s, τ)) = 0 := by rcases hg_choice with rfl | rfl <;> assumption
        rw [evalMixed_scale_eq_polarPolyLift] at hg_γ
        exact hball₂ hp_b₂ ((mul_eq_zero.mp hg_γ).resolve_left
          (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs0.ne')))
    have hsign : (∀ p ∈ Set.Ioo 0 r ×ˢ Set.Ioo (-r) r, 0 < Φ p) ∨
        (∀ p ∈ Set.Ioo 0 r ×ˢ Set.Ioo (-r) r, Φ p < 0) := by
      rcases sign_or_exists_zero_on_Ioo_prod hr_pos (by linarith : -r < r)
        (hΦ_cont.mono hrect_sub) with h1 | h2 | ⟨p, hp, hp0⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd hp0 (hΦ_ne p hp)
    have hextr : IsLocalExtr (fun τ ↦ (polarFaceMap P sj (U 0 τ) (T 0 τ)).re) 0 := by
      rw [show (fun τ ↦ (polarFaceMap P sj (U 0 τ) (T 0 τ)).re) = fun τ ↦ Φ (0, τ) by
        funext τ; simp [Φ]]
      exact isLocalExtr_of_strict_sign_on_rect hr_pos hr_δ (by linarith) hr_ε
        ⟨by linarith, hr_pos⟩ hΦ_cont (by simp [Φ, hU00, hT00, hsj_0]) hsign
    exact hno_extr r hr_pos hr_ε hextr
  by_cases hu_or : evalMixed (faceFunction P (pderivU f))
      (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0 ∨
    evalMixed (faceFunction P (pderivUbar f))
      (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0
  · exact hcontradict_branch (s2 f) (pderivU f) (pderivUbar f) hs2_0
      (fun z ↦ by rw [evalMixed_s2, Complex.ofReal_im])
      (fun r hr hle ↦ (hMii_loc r (U 0) (T 0) (hparam r hr hle) hU00 hT00).1 hs2_0)
      (fun _ ↦ mem_singularSet_or_pderiv_zero_of_s1_s2) hu_or
  · push Not at hu_or
    have hv_or : evalMixed (faceFunction P (pderivV f))
        (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0 ∨
      evalMixed (faceFunction P (pderivVbar f))
        (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0 := by
      by_contra hv_not; push Not at hv_not
      exact hMiii_pt ⟨hu_or.1, hu_or.2, hv_not.1, hv_not.2⟩
    exact hcontradict_branch (s3 f) (pderivV f) (pderivVbar f) hs3_0
      (fun z ↦ by rw [evalMixed_s3, Complex.ofReal_im])
      (fun r hr hle ↦ (hMii_loc r (U 0) (T 0) (hparam r hr hle) hU00 hT00).2 hs3_0)
      (fun _ ↦ mem_singularSet_or_pderivV_zero_of_s1_s3) hv_or

private theorem spnd_uZero_and_ge_lastWeight_of_condM {f : MixedPolynomial}
    (hiso : IsPuncturedIsolatedSingularity f) (hMi : SatisfiesCondMi f)
    (hMii : SatisfiesCondMiiRepaired f) (hMiii : SatisfiesCondMiii f) :
    (∀ P : WeightVec,
      {z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0} = ∅) ∧
    (∀ P : WeightVec, (lastWeight (s1 f)).slope ≤ P.slope →
      {z ∈ torusC2 | evalMixed (faceFunction P (s1 f)) z = 0 ∧
        evalMixed (faceFunction P (s2 f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0} = ∅) := by
  set h := s1 f; obtain ⟨h_nice, h_ind⟩ := (satisfiesCondMi_def f).mp hMi
  obtain ⟨hind1, _, hind_mid⟩ := isIND_iff_effectiveWeights.mp h_ind
  set P₁ := firstWeight h; set Pₙ := lastWeight h
  have hP₁_mem : P₁ ∈ effectiveOneFaceWeights h := firstWeight_mem_effectiveOneFaceWeights h
  have hMiii' := satisfiesCondMiii_iff_ne_zero.mp hMiii
  have hMii_loc_of_mem {Q : WeightVec} (hQ : Q ∈ effectiveOneFaceWeights h) (u₀ : ℂ) (t₀ : ℝ) :
      ∀ (ε : ℝ) (u : ℝ → ℂ) (t : ℝ → ℝ),
        IsPolarRootParam Q h 0 ε u t → u 0 = u₀ → t 0 = t₀ →
        (polarFaceMap Q (s2 f) u₀ t₀ = 0 →
          ¬ IsLocalExtr (fun τ ↦ (polarFaceMap Q (s2 f) (u τ) (t τ)).re) 0) ∧
        (polarFaceMap Q (s3 f) u₀ t₀ = 0 →
          ¬ IsLocalExtr (fun τ ↦ (polarFaceMap Q (s3 f) (u τ) (t τ)).re) 0) :=
    fun ε u t hp hu0 ht0 ↦ by
      obtain ⟨h1, h2⟩ := (hMii Q hQ 0 ε).1 u t hp
      exact ⟨fun hs2 ↦ h1 (by simpa [hu0, ht0] using hs2),
        fun hs3 ↦ h2 (by simpa [hu0, ht0] using hs3)⟩
  have hno_P₁_u0 : ∀ t₀ : ℝ, ¬ (polarFaceMap P₁ (s1 f) 0 t₀ = 0 ∧
      polarFaceMap P₁ (s2 f) 0 t₀ = 0 ∧ polarFaceMap P₁ (s3 f) 0 t₀ = 0) := by
    rintro t₀ ⟨hs1_0, hs2_0, hs3_0⟩
    set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I); have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
    have hreg : mkC2 0 e₀ ∉ singularSet (faceFunction P₁ h) := fun hS ↦
      Set.eq_empty_iff_forall_notMem.mp hind1 (mkC2 0 e₀)
        ⟨⟨mem_zeroSet_iff.mpr (by simpa [polarFaceMap_def, e₀] using hs1_0), hS⟩,
          by simpa using he₀_ne⟩
    have hne0 : mkC2 (0 : ℂ) e₀ ≠ 0 :=
      fun h0 ↦ he₀_ne (by simpa using congrArg (fun w : C2 ↦ w 1) h0)
    exact no_common_s1_s2_s3_of_nonSingular_s1_face hiso hs1_0 hreg
      (hMii_loc_of_mem hP₁_mem 0 t₀) (hMiii' P₁ hP₁_mem (mkC2 0 e₀) hne0) ⟨hs2_0, hs3_0⟩
  refine ⟨fun P ↦ ?_, fun P hlo ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hs1_z, hs2_z, hs3_z⟩
    obtain ⟨_, _, t₀, _, _, _, hiff_z⟩ := torusC2_polar_decomp P hzT
    exact hno_P₁_u0 t₀
      ⟨polarFaceMap_uZero_of_restrictUZero (by simpa [polarFaceMap_def] using (hiff_z _).mp hs1_z),
        polarFaceMap_uZero_of_restrictUZero (by simpa [polarFaceMap_def] using (hiff_z _).mp hs2_z),
        polarFaceMap_uZero_of_restrictUZero (by simpa [polarFaceMap_def] using (hiff_z _).mp hs3_z)⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hs1_z, hs2_z, hs3_z⟩
    obtain ⟨_, u₀, t₀, _, hu₀_ne, _, hiff⟩ := torusC2_polar_decomp P hzT
    have hs1_r : polarFaceMap P (s1 f) u₀ t₀ = 0 := (hiff (s1 f)).mp hs1_z
    have hs2_r : polarFaceMap P (s2 f) u₀ t₀ = 0 := (hiff (s2 f)).mp hs2_z
    have hs3_r : polarFaceMap P (s3 f) u₀ t₀ = 0 := (hiff (s3 f)).mp hs3_z
    set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I); have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
    have hT_pt : mkC2 u₀ e₀ ∈ torusC2 := mkC2_mem_torusC2_iff.mpr ⟨hu₀_ne, he₀_ne⟩
    have hpt_ne0 : mkC2 u₀ e₀ ≠ 0 := fun h0 ↦ hu₀_ne (by simpa using congrArg (fun w : C2 ↦ w 0) h0)
    by_cases hgt : P₁.slope < P.slope
    · exact hno_P₁_u0 t₀ ⟨polarFaceMap_uZero_of_slope_gt hgt hs1_r,
        polarFaceMap_uZero_of_slope_gt hgt hs2_r, polarFaceMap_uZero_of_slope_gt hgt hs3_r⟩
    · have hhi : P.slope ≤ P₁.slope := le_of_not_gt hgt
      have hrun_eff (Q : WeightVec) (hQ : Q ∈ effectiveOneFaceWeights h)
          (hslope : P.slope = Q.slope) : False := by
        have hs1_Q : polarFaceMap Q (s1 f) u₀ t₀ = 0 :=
          by rwa [← polarFaceMap_eq_of_slope_eq hslope]
        have hs2_Q : polarFaceMap Q (s2 f) u₀ t₀ = 0 :=
          by rwa [← polarFaceMap_eq_of_slope_eq hslope]
        have hs3_Q : polarFaceMap Q (s3 f) u₀ t₀ = 0 :=
          by rwa [← polarFaceMap_eq_of_slope_eq hslope]
        obtain ⟨hq_lo, hq_hi⟩ := slope_between_of_mem_effectiveOneFaceWeights hQ
        have hreg : mkC2 u₀ e₀ ∉ singularSet (faceFunction Q h) := fun hS ↦
          Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp (hind_mid Q hq_lo hq_hi))
            (mkC2 u₀ e₀)
            ⟨⟨mem_zeroSet_iff.mpr (by simpa [polarFaceMap_def, e₀] using hs1_Q), hS⟩, hT_pt⟩
        exact no_common_s1_s2_s3_of_nonSingular_s1_face hiso hs1_Q hreg
          (hMii_loc_of_mem hQ u₀ t₀) (hMiii' Q hQ (mkC2 u₀ e₀) hpt_ne0) ⟨hs2_Q, hs3_Q⟩
      by_cases hnil : oneFaceWeights h = []
      · have hP_sl : P.slope = (mkWeightVec 1 1).slope :=
          le_antisymm (by simpa [P₁, firstWeight_of_nil hnil] using hhi)
            (by simpa [Pₙ, lastWeight_of_nil hnil] using hlo)
        exact hrun_eff (mkWeightVec 1 1) (by simp [effectiveOneFaceWeights_of_eq_nil hnil]) hP_sl
      · rcases faceFunction_of_slope_between hnil hlo hhi with ⟨hmem, _⟩ | ⟨w, hw, _, hff_w⟩
        · exact hrun_eff P.toPrim
            (by rwa [effectiveOneFaceWeights_of_ne_nil hnil]) P.slope_toPrim.symm
        · exact Set.eq_empty_iff_forall_notMem.mp ((isNice_def h).mp h_nice w hw) (mkC2 u₀ e₀)
            ⟨mem_zeroSet_iff.mpr (by rw [← hff_w]; simpa [polarFaceMap_def, e₀] using hs1_r), hT_pt⟩

/-- Punctured-neighborhood form of Proposition 4.3 (`\label{prop:strongboundary2}`): for a mixed
polynomial $f$ satisfying Conditions `(M-i)`, repaired `(M-ii)`, and `(M-iii)`, punctured
isolatedness of $\Sigma_f$ at the origin is equivalent to strong partial Newton non-degeneracy
(`SPND`). -/
theorem puncturedIsolatedSingularity_iff_isSPND_of_condM {f : MixedPolynomial}
    (hMi : SatisfiesCondMi f) (hMii : SatisfiesCondMiiRepaired f) (hMiii : SatisfiesCondMiii f) :
    IsPuncturedIsolatedSingularity f ↔ IsSPND f := by
  refine ⟨fun hiso ↦ ?_, isPuncturedIsolatedSingularity_of_isSPND⟩
  obtain ⟨hU0, hge⟩ := spnd_uZero_and_ge_lastWeight_of_condM hiso hMi hMii hMiii
  obtain ⟨hU0_sw, hge_sw⟩ := spnd_uZero_and_ge_lastWeight_of_condM
    (isPuncturedIsolatedSingularity_swapPoly hiso) (satisfiesCondMi_swapPoly hMi)
    (satisfiesCondMiiRepaired_swapPoly hMii) (satisfiesCondMiii_swapPoly hMiii)
  rw [isSPND_def]; intro P; refine ⟨⟨hU0 P, ?_⟩, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hs1_z, hs2_z, hs3_z⟩
    obtain ⟨hu, hv⟩ := mem_torusC2_iff.mp hzT
    refine Set.eq_empty_iff_forall_notMem.mp (hU0_sw (swapWeight P)) (mkC2 (z 1) (z 0))
      ⟨mkC2_mem_torusC2_iff.mpr ⟨hv, hu⟩, ?_, ?_, ?_⟩
    · rw [s1_swapPoly, restrictUZero_neg, faceFunction_neg, evalMixed_neg, neg_eq_zero,
        restrictUZero_swapPoly, faceFunction_swapPoly, evalMixed_swapPoly]; simpa using hs1_z
    · rw [s2_swapPoly, restrictUZero_swapPoly, faceFunction_swapPoly, evalMixed_swapPoly]
      simpa using hs3_z
    · rw [s3_swapPoly, restrictUZero_swapPoly, faceFunction_swapPoly, evalMixed_swapPoly]
      simpa using hs2_z
  · by_cases hlo : (lastWeight (s1 f)).slope ≤ P.slope
    · exact hge P hlo
    · have hle_sw : (lastWeight (s1 (swapPoly f))).slope ≤ (swapWeight P).slope := by
        rw [s1_swapPoly, lastWeight_neg, lastWeight_swapPoly, slope_swapWeight_le_iff]
        exact le_trans (le_of_lt (not_le.mp hlo)) (lastWeight_slope_le_firstWeight_slope (s1 f))
      rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hs1_z, hs2_z, hs3_z⟩
      obtain ⟨hu, hv⟩ := mem_torusC2_iff.mp hzT
      refine Set.eq_empty_iff_forall_notMem.mp (hge_sw (swapWeight P) hle_sw) (mkC2 (z 1) (z 0))
        ⟨mkC2_mem_torusC2_iff.mpr ⟨hv, hu⟩, ?_, ?_, ?_⟩
      · rw [s1_swapPoly, faceFunction_neg, evalMixed_neg, neg_eq_zero, faceFunction_swapPoly,
          evalMixed_swapPoly]; simpa using hs1_z
      · rw [s2_swapPoly, faceFunction_swapPoly, evalMixed_swapPoly]; simpa using hs3_z
      · rw [s3_swapPoly, faceFunction_swapPoly, evalMixed_swapPoly]; simpa using hs2_z

/-- Proposition 4.3 (`\label{prop:strongboundary2}`, Bode–Sánchez Quiceno, repaired $j \in \{2, 3\}$
formulation): for a mixed polynomial $f$ that is singular at the origin and satisfies Conditions
`(M-i)`, repaired `(M-ii)`, and `(M-iii)`, $f$ has an isolated singularity at the origin if and only
if $f$ is strongly partially Newton non-degenerate (`SPND`). -/
theorem isolatedSingularity_iff_isSPND_of_condM {f : MixedPolynomial}
    (hs0 : (0 : C2) ∈ singularSet f) (hMi : SatisfiesCondMi f)
    (hMii : SatisfiesCondMiiRepaired f) (hMiii : SatisfiesCondMiii f) :
    HasIsolatedSingularity f ↔ IsSPND f :=
  (hasIsolatedSingularity_iff_of_mem_singularSet hs0).trans
    (puncturedIsolatedSingularity_iff_isSPND_of_condM hMi hMii hMiii)

/-- Literal printed Condition `(M-ii)` on line 1251 of `arXiv:2306.02905v1`, which indexes
$j \in \{1, 2\}$ instead of $j \in \{2, 3\}$. -/
def SatisfiesCondMiiPrinted (f : MixedPolynomial) : Prop :=
  ∀ P ∈ effectiveOneFaceWeights (s1 f), ∀ (τ₀ ε : ℝ) (u : ℝ → ℂ) (t : ℝ → ℝ),
    IsPolarRootParam P (s1 f) τ₀ ε u t →
    (polarFaceMap P (s1 f) (u τ₀) (t τ₀) = 0 →
      ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s1 f) (u τ) (t τ)).re) τ₀) ∧
    (polarFaceMap P (s2 f) (u τ₀) (t τ₀) = 0 →
      ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) τ₀)

theorem satisfiesCondMiiPrinted_def (f : MixedPolynomial) :
    SatisfiesCondMiiPrinted f ↔
      ∀ P ∈ effectiveOneFaceWeights (s1 f), ∀ (τ₀ ε : ℝ) (u : ℝ → ℂ) (t : ℝ → ℝ),
        IsPolarRootParam P (s1 f) τ₀ ε u t →
        (polarFaceMap P (s1 f) (u τ₀) (t τ₀) = 0 →
          ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s1 f) (u τ) (t τ)).re) τ₀) ∧
        (polarFaceMap P (s2 f) (u τ₀) (t τ₀) = 0 →
          ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) τ₀) := by rfl

/-! ### Corollary 4.4 (`\label{non-isolated}`) -/

/-- Local sufficient condition for non-isolatedness around a single polar point $(u_0, t_0)$
(repaired local form of Corollary 4.4, `\label{non-isolated}`). -/
theorem not_isPuncturedIsolatedSingularity_of_local_condM {f : MixedPolynomial}
    {P : WeightVec} {u₀ : ℂ} {t₀ : ℝ}
    (hs1_0 : polarFaceMap P (s1 f) u₀ t₀ = 0) (hs2_0 : polarFaceMap P (s2 f) u₀ t₀ = 0)
    (hs3_0 : polarFaceMap P (s3 f) u₀ t₀ = 0)
    (hreg : mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I)) ∉ singularSet (faceFunction P (s1 f)))
    (hMii_loc : ∀ (ε : ℝ) (u : ℝ → ℂ) (t : ℝ → ℝ),
      IsPolarRootParam P (s1 f) 0 ε u t → u 0 = u₀ → t 0 = t₀ →
      (polarFaceMap P (s2 f) u₀ t₀ = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (t τ)).re) 0) ∧
      (polarFaceMap P (s3 f) u₀ t₀ = 0 →
        ¬ IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (t τ)).re) 0))
    (hMiii_pt : ¬ (evalMixed (faceFunction P (pderivU f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivUbar f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivV f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0 ∧
        evalMixed (faceFunction P (pderivVbar f))
          (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0)) :
    ¬ IsPuncturedIsolatedSingularity f := fun hiso ↦
  no_common_s1_s2_s3_of_nonSingular_s1_face hiso hs1_0 hreg hMii_loc hMiii_pt ⟨hs2_0, hs3_0⟩

/-- Repaired punctured-isolatedness form of Corollary 4.4 (`\label{non-isolated}`): if $f$
satisfies `(M-i)`, repaired `(M-ii)`, and `(M-iii)`, and
$(s_{1,f})_P = (s_{2,f})_P = (s_{3,f})_P = 0$ admits a common solution $p \in (\mathbb{C}^*)^2$
for some weight vector $P$, then $f$ does not have a punctured-isolated singularity at the
origin. -/
theorem not_isPuncturedIsolatedSingularity_of_condM_common_root {f : MixedPolynomial}
    (hMi : SatisfiesCondMi f) (hMii : SatisfiesCondMiiRepaired f) (hMiii : SatisfiesCondMiii f)
    {P : WeightVec} {p : C2} (hp : p ∈ torusC2)
    (hs1 : evalMixed (faceFunction P (s1 f)) p = 0)
    (hs2 : evalMixed (faceFunction P (s2 f)) p = 0)
    (hs3 : evalMixed (faceFunction P (s3 f)) p = 0) :
    ¬ IsPuncturedIsolatedSingularity f := fun hiso ↦
  Set.eq_empty_iff_forall_notMem.mp
    ((isSPND_def f).mp ((puncturedIsolatedSingularity_iff_isSPND_of_condM hMi hMii hMiii).mp hiso)
      P).2 p ⟨hp, hs1, hs2, hs3⟩

/-- Repaired Corollary 4.4 (`\label{non-isolated}`, Bode–Sánchez Quiceno): if $f$ satisfies
`(M-i)`, repaired `(M-ii)`, and `(M-iii)`, and $(s_{1,f})_P = (s_{2,f})_P = (s_{3,f})_P = 0$ has a
solution $p \in (\mathbb{C}^*)^2$ for some weight vector $P$, then $f$ does not have an isolated
singularity at the origin. -/
theorem not_hasIsolatedSingularity_of_condM_common_root {f : MixedPolynomial}
    (hMi : SatisfiesCondMi f) (hMii : SatisfiesCondMiiRepaired f) (hMiii : SatisfiesCondMiii f)
    {P : WeightVec} {p : C2} (hp : p ∈ torusC2)
    (hs1 : evalMixed (faceFunction P (s1 f)) p = 0)
    (hs2 : evalMixed (faceFunction P (s2 f)) p = 0)
    (hs3 : evalMixed (faceFunction P (s3 f)) p = 0) :
    ¬ HasIsolatedSingularity f := fun hiso ↦
  not_isPuncturedIsolatedSingularity_of_condM_common_root hMi hMii hMiii hp hs1 hs2 hs3
    hiso.isPuncturedIsolatedSingularity

end Papers.arxiv_2306_02905
