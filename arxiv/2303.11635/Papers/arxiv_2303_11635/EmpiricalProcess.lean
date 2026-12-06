module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.Lp.Norm

import PaperLib.Probability.Distributions.HermiteCovariance
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Empirical Processes of Centered Gaussian Sequences: Metric Geometry and Increment Bounds

Definitions and foundational increment estimates for empirical processes of stationary centered
Gaussian sequences under general covariance dependence, proved in Lean with standard axioms.

## Main declarations

- **Empirical sample mean & $L^2(\gamma)$ geometry**: `empiricalExpectation_fin_eq_sum_range`,
  `l2Dist`, `l2Dist_eq_norm_toLp_sub`, `l2Dist_triangle`, `entropyNumber_eq_sInf_card_eq`,
  `entropyNumber_le_of_finset_cover`.
- **Empirical process supremum, size & pointwise measurability**: `empiricalProcessSup`,
  `empiricalProcessSize`, `empiricalProcessSup_eq_empiricalSupDiscrepancy`,
  `empiricalProcessSize_eq_integral_sSup_abs_of_integral_zero`, `IsPointwiseMeasurable`,
  `empiricalProcessSup_eq_of_pointwise_dense`, `measurable_empiricalProcessSup`,
  `aemeasurable_empiricalProcessSup`.
- **Correlation sums & $L^2(P)$ increment inequality**: `corrEntry`, `signedCorrSum`,
  `absCorrSum`, `lpNorm_centered_empiricalExpectation_sub_le`,
  `lpNorm_empiricalExpectation_sub_le`, `lpNorm_empiricalExpectation_sub_le_of_nonneg_corr`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.11635v1`):
- Section 2, Definition 2.1 (Empirical Process): `ProbabilityTheory.empiricalExpectation` and
  `empiricalExpectation_fin_eq_sum_range`.
- Section 2, Definition 2.3 (Entropy Numbers): `ProbabilityTheory.entropyNumber` and
  `entropyNumber_eq_sInf_card_eq`.
- Section 2, Definition 2.4 (Size): `empiricalProcessSup` and `empiricalProcessSize`.
- Section 4, Lemma 4.1: `lpNorm_centered_empiricalExpectation_sub_le`,
  `lpNorm_empiricalExpectation_sub_le`, and `lpNorm_empiricalExpectation_sub_le_of_nonneg_corr`.

## Formalization Notes

In Section 4 (`arXiv:2303.11635v1`, lines 127–140), $\gamma = \mathcal{N}(0, \sigma)$ has
variance $\sigma > 0$ (`corrEntry P X σ i j = cov[X i, X j; P] / σ` is the correlation),
whereas the proof of Lemma 4.1 writes $H_k(X_i / \sigma)$ instead of $H_k(X_i / \sqrt{\sigma})$
and bounds $\sum_{k \ge 1} c_k^2 d_{ij}^k \le d_{ij} \sum_{k \ge 1} c_k^2$ without absolute
values on $d_{ij}$. When correlations are negative, odd-$k$ terms can make the signed sum
strictly negative or exceed $\Delta_n$; replacing $\Delta_n$ by `absCorrSum` ($\sum |d_{ij}|$)
holds unconditionally and coincides with `signedCorrSum` when all $d_{ij} \ge 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_11635

/-! ### 1. Sample Averages, $L^2(\gamma)$ Distance, and Entropy Numbers -/

/-- Sample-average expansion of `ProbabilityTheory.empiricalExpectation` over `Fin n` as a
normalized sum over `Finset.range n`. -/
theorem empiricalExpectation_fin_eq_sum_range {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (f : ℝ → ℝ)
    (ω : Ω) :
    empiricalExpectation (fun k : Fin n ↦ X k ω) f =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) := by
  rw [empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ f (X k ω))]

/-- The $L^2(\gamma)$ pseudometric distance `lpNorm (f - g) 2 γ` on functions `ℝ → ℝ`. -/
def l2Dist (γ : Measure ℝ) (f g : ℝ → ℝ) : ℝ := MeasureTheory.lpNorm (f - g) 2 γ

lemma l2Dist_def (γ : Measure ℝ) (f g : ℝ → ℝ) :
    l2Dist γ f g = MeasureTheory.lpNorm (f - g) 2 γ := by unfold l2Dist; rfl

@[simp, grind =] theorem l2Dist_self (γ : Measure ℝ) (f : ℝ → ℝ) : l2Dist γ f f = 0 := by
  simp [l2Dist_def]

theorem l2Dist_nonneg (γ : Measure ℝ) (f g : ℝ → ℝ) : 0 ≤ l2Dist γ f g := lpNorm_nonneg

theorem l2Dist_comm (γ : Measure ℝ) (f g : ℝ → ℝ) : l2Dist γ f g = l2Dist γ g f := by
  rw [l2Dist_def, l2Dist_def, show f - g = -(g - f) by abel, lpNorm_neg]

/-- Representation of `l2Dist γ f g` as the `Lp ℝ 2 γ` norm of `toLp f - toLp g`. -/
theorem l2Dist_eq_norm_toLp_sub {γ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    l2Dist γ f g = ‖hf.toLp f - hg.toLp g‖ := by
  rw [l2Dist_def, ← toReal_eLpNorm, ← Lp.norm_toLp (f - g) (hf.sub hg), MemLp.toLp_sub]

/-- Triangle inequality for `l2Dist γ` on square-integrable functions. -/
theorem l2Dist_triangle {γ : Measure ℝ} {f g h : ℝ → ℝ}
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) (hh : MemLp h 2 γ) :
    l2Dist γ f h ≤ l2Dist γ f g + l2Dist γ g h := by
  rw [l2Dist_eq_norm_toLp_sub hf hh, l2Dist_eq_norm_toLp_sub hf hg, l2Dist_eq_norm_toLp_sub hg hh]
  simpa only [sub_add_sub_cancel] using norm_add_le (hf.toLp f - hg.toLp g) (hg.toLp g - hh.toLp h)

theorem l2Dist_eq_zero_of_ae_eq {γ : Measure ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[γ] g) :
    l2Dist γ f g = 0 := by
  have hsub : f - g =ᵐ[γ] (0 : ℝ → ℝ) := hfg.mono fun _ hx ↦ by simp [hx]
  rw [l2Dist_def, lpNorm_congr_ae hsub, lpNorm_zero]

theorem ae_eq_of_l2Dist_eq_zero {γ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) (h0 : l2Dist γ f g = 0) : f =ᵐ[γ] g := by
  rwa [l2Dist_eq_norm_toLp_sub hf hg, norm_eq_zero, sub_eq_zero, MemLp.toLp_eq_toLp_iff] at h0

/-- On any subset `F` of `L²(γ)`, `l2Dist γ` restricts to a pseudo-`1`-quasimetric. -/
theorem isPseudoQuasiMetric_l2Dist_subtype {γ : Measure ℝ} {F : Set (ℝ → ℝ)}
    (hF : ∀ f ∈ F, MemLp f 2 γ) :
    IsPseudoQuasiMetric (fun u v : F ↦ l2Dist γ u.1 v.1) 1 :=
  ⟨le_rfl, fun u v ↦ l2Dist_nonneg γ u.1 v.1, fun u ↦ l2Dist_self γ u.1,
    fun u v ↦ l2Dist_comm γ u.1 v.1, fun u v w ↦ by
      rw [one_mul]; exact l2Dist_triangle (hF u.1 u.2) (hF v.1 v.2) (hF w.1 w.2)⟩

private lemma exists_finset_superset_card_eq_of_le_encard {α : Type*} {F : Set α}
    {S : Finset α} (hSF : (S : Set α) ⊆ F) {m : ℕ} (hSm : S.card ≤ m) (hmF : (m : ℕ∞) ≤ F.encard) :
    ∃ T : Finset α, S ⊆ T ∧ (T : Set α) ⊆ F ∧ T.card = m := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hSm
  induction d with
  | zero => exact ⟨S, Subset.rfl, hSF, by omega⟩
  | succ k ih =>
    obtain ⟨T', hST', hT'F, hcard'⟩ :=
      ih (Nat.le_add_right _ _) ((Nat.cast_le.mpr (Nat.le_succ _)).trans hmF)
    have hdiff : (F \ (T' : Set α)).Nonempty := by
      by_contra hne
      have hsub : F ⊆ (T' : Set α) := fun x hxF ↦ by_contra fun hxT' ↦ hne ⟨x, hxF, hxT'⟩
      have hle : F.encard ≤ ((S.card + k : ℕ) : ℕ∞) := by
        simpa [Set.encard_coe_eq_coe_finsetCard, hcard'] using Set.encard_mono hsub
      have hlt : ((S.card + k : ℕ) : ℕ∞) < ((S.card + (k + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self (S.card + k)
      exact (hlt.trans_le (hmF.trans hle)).false
    obtain ⟨x, hxF, hxT'⟩ := hdiff
    exact ⟨insert x T', hST'.trans (Finset.subset_insert x T'),
      by rw [Finset.coe_insert]; exact Set.insert_subset hxF hT'F,
      by rw [Finset.card_insert_of_notMem (by simpa using hxT'), hcard']; omega⟩

/-- Exact-cardinality characterization of `ProbabilityTheory.entropyNumber F (l2Dist γ) m`:
for `1 ≤ m ≤ F.encard` and bounded `l2Dist γ` diameter on `F`, the internal entropy number agrees
with the infimum over subsets `T ⊆ F` of exact cardinality `T.card = m` of
`sSup ((fun f ↦ T.inf' hT (l2Dist γ f)) '' F)`. -/
theorem entropyNumber_eq_sInf_card_eq {γ : Measure ℝ} {F : Set (ℝ → ℝ)} {m : ℕ}
    (hm1 : 1 ≤ m) (hmF : (m : ℕ∞) ≤ F.encard)
    (hdiam : ∃ R ≥ 0, ∀ f ∈ F, ∀ g ∈ F, l2Dist γ f g ≤ R) :
    entropyNumber F (l2Dist γ) m =
      sInf {r : ℝ | ∃ T : Finset (ℝ → ℝ), (T : Set (ℝ → ℝ)) ⊆ F ∧ T.card = m ∧
        ∃ hT : T.Nonempty, r = sSup ((fun f ↦ T.inf' hT (fun g ↦ l2Dist γ f g)) '' F)} := by
  let S_eq : Set ℝ := {r : ℝ | ∃ T : Finset (ℝ → ℝ), (T : Set (ℝ → ℝ)) ⊆ F ∧ T.card = m ∧
    ∃ hT : T.Nonempty, r = sSup ((fun f ↦ T.inf' hT (fun g ↦ l2Dist γ f g)) '' F)}
  obtain ⟨R, _, hR⟩ := hdiam
  obtain ⟨T₀, -, hT₀F, hT₀card⟩ := exists_finset_superset_card_eq_of_le_encard
    (S := ∅) (by simp) (Nat.zero_le m) hmF
  have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  have hFne : F.Nonempty := let ⟨x, hx⟩ := hT₀ne; ⟨x, hT₀F hx⟩
  let r₀ : ℝ := sSup ((fun f ↦ T₀.inf' hT₀ne (fun g ↦ l2Dist γ f g)) '' F)
  have hr₀ : r₀ ∈ S_eq := ⟨T₀, hT₀F, hT₀card, hT₀ne, rfl⟩
  have hS_nonneg : ∀ r ∈ S_eq, 0 ≤ r := by
    rintro r ⟨T, -, -, hT, rfl⟩
    exact Real.sSup_nonneg fun _ ⟨f, _, hEq⟩ ↦
      hEq ▸ Finset.le_inf' hT _ fun g _ ↦ l2Dist_nonneg γ f g
  have hcov_of_mem : ∀ r ∈ S_eq, HasQuasiCover F (l2Dist γ) m r := by
    rintro r ⟨T, hTF, hTcard, hT, rfl⟩
    have hbdd_im : BddAbove ((fun f ↦ T.inf' hT (fun g ↦ l2Dist γ f g)) '' F) := by
      obtain ⟨g₀, hg₀⟩ := hT
      exact ⟨R, by rintro _ ⟨f, hf, rfl⟩; exact (Finset.inf'_le _ hg₀).trans (hR f hf g₀ (hTF hg₀))⟩
    refine ⟨T, hTcard.le, hTF, fun f hf ↦ ?_⟩
    obtain ⟨g, hg, hmin⟩ := T.exists_mem_eq_inf' hT (fun g ↦ l2Dist γ f g)
    exact ⟨g, hg, hmin ▸ le_csSup hbdd_im ⟨f, hf, rfl⟩⟩
  have hne_top : ennrealEntropyNumber F (l2Dist γ) m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ennrealEntropyNumber_le_of_hasQuasiCover (hS_nonneg r₀ hr₀) (hcov_of_mem r₀ hr₀))
  refine le_antisymm (le_csInf ⟨r₀, hr₀⟩ fun r hr ↦ ENNReal.toReal_le_of_le_ofReal
    (hS_nonneg r hr) (ennrealEntropyNumber_le_of_hasQuasiCover (hS_nonneg r hr)
      (hcov_of_mem r hr))) ?_
  rw [entropyNumber_def]
  refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mp ?_
  rw [ennrealEntropyNumber_def]
  refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun ⟨S, hScard, hSF, hScov⟩ ↦ ?_
  obtain ⟨T, hST, hTF, hTcard⟩ := exists_finset_superset_card_eq_of_le_encard hSF hScard hmF
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hrT_le : sSup ((fun f ↦ T.inf' hTne (fun g ↦ l2Dist γ f g)) '' F) ≤ r :=
    csSup_le (hFne.image _) <| by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hgS, hfg⟩ := hScov f hf
      exact (Finset.inf'_le _ (hST hgS)).trans hfg
  exact ENNReal.ofReal_le_ofReal
    ((csInf_le ⟨0, hS_nonneg⟩ ⟨T, hTF, hTcard, hTne, rfl⟩).trans hrT_le)

/-- A finite set `S` covers itself with radius `0`, so its `S.card`-th entropy number vanishes. -/
@[simp] theorem entropyNumber_coe_finset_self_eq_zero (γ : Measure ℝ) (S : Finset (ℝ → ℝ)) :
    entropyNumber (S : Set (ℝ → ℝ)) (l2Dist γ) S.card = 0 :=
  le_antisymm (ENNReal.toReal_le_of_le_ofReal le_rfl <| ennrealEntropyNumber_le_of_hasQuasiCover
    le_rfl ⟨S, le_rfl, Subset.rfl, fun f hf ↦ ⟨f, hf, (l2Dist_self γ f).le⟩⟩)
    (entropyNumber_nonneg _ _ _)

/-- Upper bound on `entropyNumber` from an explicit finite internal cover `T ⊆ F` of radius `r`. -/
theorem entropyNumber_le_of_finset_cover {γ : Measure ℝ} {F : Set (ℝ → ℝ)} {T : Finset (ℝ → ℝ)}
    {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (hcard : T.card ≤ m) (hTF : (T : Set (ℝ → ℝ)) ⊆ F)
    (hcov : ∀ f ∈ F, ∃ g ∈ T, l2Dist γ f g ≤ r) : entropyNumber F (l2Dist γ) m ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr
    (ennrealEntropyNumber_le_of_hasQuasiCover hr ⟨T, hcard, hTF, hcov⟩)

/-! ### 2. Empirical Process Supremum, Size, and Pointwise Measurability -/

section EmpiricalSize

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Samplewise centered empirical process supremum
`sup_{f ∈ F} |empiricalExpectation (X_0, ..., X_{n-1}) f - E[empiricalExpectation ... f]|`. -/
def empiricalProcessSup (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ)) (ω : Ω) : ℝ :=
  sSup ((fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
    ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P|) '' F)

lemma empiricalProcessSup_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ)) (ω : Ω) :
    empiricalProcessSup P X n F ω =
      sSup ((fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P|) '' F) := by
  unfold empiricalProcessSup; rfl

/-- Expected empirical process supremum (the empirical process *size*). -/
def empiricalProcessSize (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ)) : ℝ :=
  ∫ ω, empiricalProcessSup P X n F ω ∂P

lemma empiricalProcessSize_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ)) :
    empiricalProcessSize P X n F = ∫ ω, empiricalProcessSup P X n F ω ∂P := by
  unfold empiricalProcessSize; rfl

@[simp, grind =] theorem empiricalProcessSup_empty (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : empiricalProcessSup P X n ∅ ω = 0 := by simp [empiricalProcessSup_def]

@[simp, grind =] theorem empiricalProcessSize_empty (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    empiricalProcessSize P X n ∅ = 0 := by simp [empiricalProcessSize_def]

@[simp, grind =] theorem empiricalProcessSup_singleton (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    (f : ℝ → ℝ) (ω : Ω) :
    empiricalProcessSup P X n {f} ω =
      |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P| := by
  simp [empiricalProcessSup_def]

theorem empiricalProcessSup_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ))
    (ω : Ω) : 0 ≤ empiricalProcessSup P X n F ω :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

theorem empiricalProcessSize_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (F : Set (ℝ → ℝ)) :
    0 ≤ empiricalProcessSize P X n F :=
  integral_nonneg fun ω ↦ empiricalProcessSup_nonneg P X n F ω

/-- On a nonempty finite set of functions, `empiricalProcessSup` agrees with `Finset.sup'`. -/
theorem empiricalProcessSup_coe_finset_eq_sup' (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    {S : Finset (ℝ → ℝ)} (hS : S.Nonempty) (ω : Ω) :
    empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω =
      S.sup' hS (fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P|) :=
  (Finset.sup'_eq_csSup_image S hS _).symm

/-- Unbiasedness of `empiricalExpectation` over `Fin n` (`0 < n`) when each coordinate `X k`
(`k < n`) has law `γ` under `P`. -/
theorem integral_empiricalExpectation_of_hasLaw {P : Measure Ω} {X : ℕ → Ω → ℝ} {γ : Measure ℝ}
    {n : ℕ} (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P) {f : ℝ → ℝ} (hf : Integrable f γ) :
    ∫ ω, empiricalExpectation (fun k : Fin n ↦ X k ω) f ∂P = ∫ t, f t ∂γ := by
  simp_rw [empiricalExpectation_def, Fintype.card_fin]
  rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin n))
    (fun (k : Fin n) _ ↦ (hLaw k.1 k.isLt).integrable_fun_comp hf)]
  have hcoord : ∀ k : Fin n, ∫ ω, f (X k ω) ∂P = ∫ t, f t ∂γ := fun k ↦
    (hLaw k.1 k.isLt).integral_comp hf.aestronglyMeasurable
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _

/-- When `0 < n`, every `X k` (`k < n`) has law `γ`, and every `f ∈ F` is `γ`-integrable,
`empiricalProcessSup` coincides with `ProbabilityTheory.empiricalSupDiscrepancy`. -/
theorem empiricalProcessSup_eq_empiricalSupDiscrepancy {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {γ : Measure ℝ} {n : ℕ} (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P) {F : Set (ℝ → ℝ)}
    (hF : ∀ f ∈ F, Integrable f γ) (ω : Ω) :
    empiricalProcessSup P X n F ω = empiricalSupDiscrepancy γ F (fun k : Fin n ↦ X k ω) := by
  rw [empiricalProcessSup_def, empiricalSupDiscrepancy_def]
  exact congrArg sSup (Set.image_congr fun f hf ↦ by
    rw [integral_empiricalExpectation_of_hasLaw hn hLaw (hF f hf)])

/-- For centered test functions (`∫ t, f t ∂γ = 0`), `empiricalProcessSize` simplifies to the
expectation of `sSup ((fun f ↦ |empiricalExpectation ... f|) '' F)`. -/
theorem empiricalProcessSize_eq_integral_sSup_abs_of_integral_zero {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {γ : Measure ℝ} {n : ℕ} (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P) {F : Set (ℝ → ℝ)}
    (hF : ∀ f ∈ F, Integrable f γ) (hF0 : ∀ f ∈ F, ∫ t, f t ∂γ = 0) :
    empiricalProcessSize P X n F =
      ∫ ω, sSup ((fun f ↦ |empiricalExpectation (fun k : Fin n ↦ X k ω) f|) '' F) ∂P := by
  rw [empiricalProcessSize_def]
  refine congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂P) (funext fun ω ↦ ?_)
  rw [empiricalProcessSup_def]
  exact congrArg sSup (Set.image_congr fun f hf ↦ by
    rw [integral_empiricalExpectation_of_hasLaw hn hLaw (hF f hf), hF0 f hf, sub_zero])

end EmpiricalSize

/-- Pointwise sequential separability of a function class `F ⊆ (ℝ → ℝ)` (van der Vaart–Wellner):
there exists a countable subset `D ⊆ F` such that every `f ∈ F` is the pointwise limit everywhere
on `ℝ` of a sequence in `D`. -/
class IsPointwiseMeasurable (F : Set (ℝ → ℝ)) : Prop where
  exists_countable_dense : ∃ D ⊆ F, D.Countable ∧
    ∀ f ∈ F, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ D) ∧ ∀ t, Tendsto (fun m ↦ g m t) atTop (𝓝 (f t))

theorem isPointwiseMeasurable_iff {F : Set (ℝ → ℝ)} :
    IsPointwiseMeasurable F ↔ ∃ D ⊆ F, D.Countable ∧
      ∀ f ∈ F, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ D) ∧ ∀ t, Tendsto (fun m ↦ g m t) atTop (𝓝 (f t)) :=
  ⟨fun h ↦ h.exists_countable_dense, fun h ↦ ⟨h⟩⟩

/-- Every countable class of functions is pointwise measurable. -/
theorem isPointwiseMeasurable_of_countable {F : Set (ℝ → ℝ)} (hF : F.Countable) :
    IsPointwiseMeasurable F :=
  ⟨⟨F, Subset.rfl, hF, fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩⟩⟩

instance instIsPointwiseMeasurableEmpty : IsPointwiseMeasurable (∅ : Set (ℝ → ℝ)) :=
  isPointwiseMeasurable_of_countable Set.countable_empty

instance instIsPointwiseMeasurableSingleton (f : ℝ → ℝ) :
    IsPointwiseMeasurable ({f} : Set (ℝ → ℝ)) :=
  isPointwiseMeasurable_of_countable (Set.countable_singleton f)

instance instIsPointwiseMeasurableCoeFinset (S : Finset (ℝ → ℝ)) :
    IsPointwiseMeasurable (S : Set (ℝ → ℝ)) :=
  isPointwiseMeasurable_of_countable S.countable_toSet

private lemma csSup_eq_of_subset_of_seq_tendsto {A B : Set ℝ} (hAB : A ⊆ B)
    (hdense : ∀ b ∈ B, ∃ u : ℕ → ℝ, (∀ k, u k ∈ A) ∧ Tendsto u atTop (𝓝 b)) :
    sSup B = sSup A := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · rw [Set.subset_empty_iff.mp hAB]
  · obtain ⟨u₀, hu₀, -⟩ := hdense b₀ hb₀
    by_cases hbddA : BddAbove A
    · have hle : ∀ b ∈ B, b ≤ sSup A := fun b hb ↦ by
        obtain ⟨u, huA, hulim⟩ := hdense b hb
        exact le_of_tendsto' hulim fun k ↦ le_csSup hbddA (huA k)
      exact le_antisymm (csSup_le ⟨b₀, hb₀⟩ hle) (csSup_le_csSup ⟨sSup A, hle⟩ ⟨u₀ 0, hu₀ 0⟩ hAB)
    · rw [Real.sSup_of_not_bddAbove (fun h ↦ hbddA (h.mono hAB)), Real.sSup_of_not_bddAbove hbddA]

private lemma exists_subseq_tendsto_integral_of_compact_lp {γ : Measure ℝ} [IsFiniteMeasure γ]
    {F D : Set (ℝ → ℝ)} (hDF : D ⊆ F) (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ))
    {f : ℝ → ℝ} (hf : f ∈ F) {g : ℕ → ℝ → ℝ} (hgD : ∀ m, g m ∈ D)
    (hglim : ∀ t, Tendsto (fun m ↦ g m t) atTop (𝓝 (f t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ ∫ t, g (φ k) t ∂γ) atTop (𝓝 (∫ t, f t ∂γ)) := by
  let u : ℕ → Lp ℝ 2 γ := fun m ↦ (hF_memLp (g m) (hDF (hgD m))).toLp (g m)
  obtain ⟨v, -, φ₁, hφ₁, hv_lim⟩ :=
    hF_compact.tendsto_subseq fun m ↦ ⟨⟨g m, hDF (hgD m)⟩, Set.mem_univ _, rfl⟩
  obtain ⟨φ₂, hφ₂, hv_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hcoe_all : ∀ᵐ t ∂γ, ∀ k : ℕ, (u (φ k) : ℝ → ℝ) t = g (φ k) t :=
    ae_all_iff.mpr fun k ↦ (hF_memLp (g (φ k)) (hDF (hgD (φ k)))).coeFn_toLp
  have hv_eq_f : (v : ℝ → ℝ) =ᵐ[γ] f := by
    filter_upwards [hv_ae, hcoe_all] with t ht hcoe
    exact tendsto_nhds_unique ht
      (((hglim t).comp hφ.tendsto_atTop).congr fun k ↦ (hcoe k).symm)
  have hv_toLp : v = (hF_memLp f hf).toLp f :=
    Lp.ext (hv_eq_f.trans (hF_memLp f hf).coeFn_toLp.symm)
  have hLp_sub : Tendsto (fun k ↦ u (φ k) - (hF_memLp f hf).toLp f) atTop (𝓝 0) := by
    have h1 := (hv_lim.comp hφ₂.tendsto_atTop).sub_const v
    rw [sub_self] at h1; exact hv_toLp ▸ h1
  refine ⟨φ, hφ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let C : ℝ := (γ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  have hnorm_lim : Tendsto (fun k ↦ C * ‖u (φ k) - (hF_memLp f hf).toLp f‖) atTop (𝓝 0) := by
    simpa using hLp_sub.norm.const_mul C
  filter_upwards [(Metric.tendsto_nhds.mp hnorm_lim) ε hε] with k hk
  rw [Real.dist_eq] at hk ⊢
  rw [sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))] at hk
  rw [← integral_sub ((hF_memLp (g (φ k)) (hDF (hgD (φ k)))).integrable one_le_two)
    ((hF_memLp f hf).integrable one_le_two)]
  have hle1 : |∫ t, (g (φ k) t - f t) ∂γ| ≤ ∫ t, |g (φ k) t - f t| ∂γ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ g (φ k) t - f t)
  have hae_sub : (fun t ↦ |g (φ k) t - f t|) =ᵐ[γ]
      fun t ↦ ‖(u (φ k) - (hF_memLp f hf).toLp f) t‖ := by
    filter_upwards [(hF_memLp (g (φ k)) (hDF (hgD (φ k)))).coeFn_toLp,
      (hF_memLp f hf).coeFn_toLp, Lp.coeFn_sub (u (φ k)) ((hF_memLp f hf).toLp f)] with t h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
  exact (hle1.trans ((integral_congr_ae hae_sub).trans_le
    (Lp.integral_norm_le_mul_norm (u (φ k) - (hF_memLp f hf).toLp f)))).trans_lt hk

section PointwiseMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {γ : Measure ℝ}
  [IsFiniteMeasure γ] {n : ℕ}

/-- When `D ⊆ F` witnesses pointwise sequential density and the image of `F` in `Lp ℝ 2 γ` is
compact, `empiricalProcessSup P X n F ω` equals `empiricalProcessSup P X n D ω` at every `ω`. -/
theorem empiricalProcessSup_eq_of_pointwise_dense (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P)
    {F D : Set (ℝ → ℝ)} (hDF : D ⊆ F)
    (hdense : ∀ f ∈ F, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ D) ∧
      ∀ t, Tendsto (fun m ↦ g m t) atTop (𝓝 (f t)))
    (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ)) (ω : Ω) :
    empiricalProcessSup P X n F ω = empiricalProcessSup P X n D ω := by
  have hF_int : ∀ h ∈ F, Integrable h γ := fun h hh ↦ (hF_memLp h hh).integrable one_le_two
  rw [empiricalProcessSup_eq_empiricalSupDiscrepancy hn hLaw hF_int,
    empiricalProcessSup_eq_empiricalSupDiscrepancy hn hLaw (fun h hh ↦ hF_int h (hDF hh)),
    empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  refine csSup_eq_of_subset_of_seq_tendsto (Set.image_mono hDF) ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hgD, hglim⟩ := hdense f hf
  obtain ⟨φ, hφ, hint_lim⟩ :=
    exists_subseq_tendsto_integral_of_compact_lp hDF hF_memLp hF_compact hf hgD hglim
  have hemp_lim : Tendsto
      (fun k ↦ empiricalExpectation (fun i : Fin n ↦ X i ω) (g (φ k))) atTop
      (𝓝 (empiricalExpectation (fun i : Fin n ↦ X i ω) f)) := by
    simp_rw [empiricalExpectation_def]
    exact (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ ↦
      (hglim (X i.1 ω)).comp hφ.tendsto_atTop).const_mul _
  exact ⟨fun k ↦ |empiricalExpectation (fun i : Fin n ↦ X i ω) (g (φ k)) - ∫ a, g (φ k) a ∂γ|,
    fun k ↦ ⟨g (φ k), hgD (φ k), rfl⟩, (hemp_lim.sub hint_lim).abs⟩

/-- Extracting a countable subset `D ⊆ F` on which `empiricalProcessSup` agrees pointwise
everywhere on `Ω`. -/
theorem exists_countable_subset_empiricalProcessSup_eq (hn : 0 < n)
    (hLaw : ∀ k < n, HasLaw (X k) γ P) {F : Set (ℝ → ℝ)} [IsPointwiseMeasurable F]
    (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ)) :
    ∃ D ⊆ F, D.Countable ∧ ∀ ω, empiricalProcessSup P X n F ω = empiricalProcessSup P X n D ω := by
  obtain ⟨D, hDF, hDcount, hdense⟩ := IsPointwiseMeasurable.exists_countable_dense (F := F)
  exact ⟨D, hDF, hDcount,
    empiricalProcessSup_eq_of_pointwise_dense hn hLaw hDF hdense hF_memLp hF_compact⟩

/-- Borel measurability of `empiricalProcessSup P X n F` when each `X k` (`k < n`) is measurable
and `F` is pointwise measurable with compact image in `Lp ℝ 2 γ`. -/
theorem measurable_empiricalProcessSup (hn : 0 < n) (hX_meas : ∀ k < n, Measurable (X k))
    (hLaw : ∀ k < n, HasLaw (X k) γ P)
    {F : Set (ℝ → ℝ)} [IsPointwiseMeasurable F] (hF_meas : ∀ f ∈ F, Measurable f)
    (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ)) :
    Measurable (empiricalProcessSup P X n F) := by
  obtain ⟨D, hDF, hDcount, hEq⟩ :=
    exists_countable_subset_empiricalProcessSup_eq hn hLaw hF_memLp hF_compact
  rw [funext fun ω ↦ (hEq ω).trans (empiricalProcessSup_eq_empiricalSupDiscrepancy hn hLaw
    (fun g hg ↦ (hF_memLp g (hDF hg)).integrable one_le_two) ω)]
  exact (measurable_empiricalSupDiscrepancy γ hDcount (fun g hg ↦ hF_meas g (hDF hg))).comp
    (Measurable.of_eval fun (k : Fin n) ↦ hX_meas k.1 k.isLt)

/-- Almost-everywhere measurability of `empiricalProcessSup P X n F` under `HasLaw` (requiring
only `AEMeasurable (X k) P` rather than `Measurable (X k)`). -/
theorem aemeasurable_empiricalProcessSup (hn : 0 < n) (hLaw : ∀ k < n, HasLaw (X k) γ P)
    {F : Set (ℝ → ℝ)} [IsPointwiseMeasurable F] (hF_meas : ∀ f ∈ F, Measurable f)
    (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ)) :
    AEMeasurable (empiricalProcessSup P X n F) P := by
  obtain ⟨D, hDF, hDcount, hEq⟩ :=
    exists_countable_subset_empiricalProcessSup_eq hn hLaw hF_memLp hF_compact
  rw [funext fun ω ↦ (hEq ω).trans (empiricalProcessSup_eq_empiricalSupDiscrepancy hn hLaw
    (fun g hg ↦ (hF_memLp g (hDF hg)).integrable one_le_two) ω)]
  exact (measurable_empiricalSupDiscrepancy γ hDcount
    (fun g hg ↦ hF_meas g (hDF hg))).comp_aemeasurable
    (AEMeasurable.of_eval fun (k : Fin n) ↦ (hLaw k.1 k.isLt).aemeasurable)

end PointwiseMeasurable

/-! ### 3. Correlation Sums and Gaussian $L^2(P)$ Increment Bound -/

section IncrementBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pairwise correlation entry `cov[X i, X j; P] / σ` normalized by the marginal variance `σ`. -/
def corrEntry (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (i j : ℕ) : ℝ :=
  ProbabilityTheory.covariance (X i) (X j) P / σ

lemma corrEntry_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (i j : ℕ) :
    corrEntry P X σ i j = ProbabilityTheory.covariance (X i) (X j) P / σ := by
  unfold corrEntry; rfl

/-- Signed correlation sum `∑_{i < n} ∑_{j < n} corrEntry P X σ i j`. -/
def signedCorrSum (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, corrEntry P X σ i j

lemma signedCorrSum_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) :
    signedCorrSum P X σ n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, corrEntry P X σ i j := by
  unfold signedCorrSum; rfl

/-- Absolute correlation sum `∑_{i < n} ∑_{j < n} |corrEntry P X σ i j|`. -/
def absCorrSum (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |corrEntry P X σ i j|

lemma absCorrSum_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) :
    absCorrSum P X σ n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |corrEntry P X σ i j| := by
  unfold absCorrSum; rfl

theorem absCorrSum_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) :
    0 ≤ absCorrSum P X σ n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Under nonnegative pairwise correlations, `absCorrSum` equals `signedCorrSum`. -/
theorem absCorrSum_eq_signedCorrSum_of_nonneg {P : Measure Ω} {X : ℕ → Ω → ℝ} {σ : ℝ} {n : ℕ}
    (hnonneg : ∀ i < n, ∀ j < n, 0 ≤ corrEntry P X σ i j) :
    absCorrSum P X σ n = signedCorrSum P X σ n := by
  rw [absCorrSum_def, signedCorrSum_def]
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    abs_of_nonneg (hnonneg i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))

theorem corrEntry_self_of_hasLaw {P : Measure Ω} {X : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) {i : ℕ}
    (hLaw : HasLaw (X i) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) : corrEntry P X σ i i = 1 := by
  rw [corrEntry_def, covariance_self hLaw.aemeasurable, hLaw.variance_eq, variance_id_gaussianReal]
  exact div_self hσ.ne'

theorem le_absCorrSum_of_hasLaw {P : Measure Ω} {X : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) :
    (n : ℝ) ≤ absCorrSum P X σ n := by
  rw [absCorrSum_def]
  calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |corrEntry P X σ i j| := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1 : |corrEntry P X σ i i| = 1 := by
          rw [corrEntry_self_of_hasLaw hσ (hLaw i), abs_one]
        rw [← h1]
        exact Finset.single_le_sum (f := fun j ↦ |corrEntry P X σ i j|)
          (fun _ _ ↦ abs_nonneg _) hi

private lemma strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) (a b : ℝ) :
    L (a, b) = L (1, 0) * a + L (0, 1) * b := by
  have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]

private lemma corrEntry_mem_Icc_and_hasLaw_bivariateStdGaussian {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) (i j : ℕ) :
    corrEntry P X σ i j ∈ Set.Icc (-1 : ℝ) 1 ∧
      HasLaw (fun ω ↦ ((Real.sqrt σ)⁻¹ * X i ω, (Real.sqrt σ)⁻¹ * X j ω))
        (bivariateStdGaussian (corrEntry P X σ i j)) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let s : ℝ := Real.sqrt σ
  have hs_sq : s ^ 2 = σ := Real.sq_sqrt hσ.le
  let Z : ℕ → Ω → ℝ := fun k ω ↦ s⁻¹ * X k ω
  have hZ_memLp : ∀ k, MemLp (Z k) 2 P := fun k ↦
    ((hX.hasGaussianLaw_eval k).memLp_two).const_mul s⁻¹
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    dsimp only [Z]
    rw [integral_const_mul, (hLaw k).integral_eq, integral_id_gaussianReal, mul_zero]
  have hZ_var : ∀ k, Var[Z k; P] = 1 := fun k ↦ by
    dsimp only [Z]
    rw [variance_const_mul, (hLaw k).variance_eq, variance_id_gaussianReal, NNReal.coe_mk,
      inv_pow, hs_sq, inv_mul_cancel₀ hσ.ne']
  have hZ_cov : cov[Z i, Z j; P] = corrEntry P X σ i j := by
    dsimp only [Z]
    rw [covariance_const_mul_left, covariance_const_mul_right, corrEntry_def, ← mul_assoc,
      ← sq, inv_pow, hs_sq, div_eq_inv_mul]
  have hρ : corrEntry P X σ i j ∈ Set.Icc (-1 : ℝ) 1 := by
    have hadd := variance_nonneg (Z i + Z j) P
    rw [variance_add (hZ_memLp i) (hZ_memLp j), hZ_var i, hZ_var j, hZ_cov] at hadd
    have hsub := variance_nonneg (Z i - Z j) P
    rw [variance_sub (hZ_memLp i) (hZ_memLp j), hZ_var i, hZ_var j, hZ_cov] at hsub
    exact ⟨by linarith, by linarith⟩
  refine ⟨hρ, ?_⟩
  have hZij : HasGaussianLaw (fun ω ↦ (Z i ω, Z j ω)) P := by
    simpa [Z, Prod.smul_mk, smul_eq_mul] using
      (hX.hasGaussianLaw_prodMk (s := i) (t := j)).fun_smul s⁻¹
  refine ⟨hZij.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  set t₁ : ℝ := L (1, 0)
  set t₂ : ℝ := L (0, 1)
  have hL_eq : (fun ω ↦ L (Z i ω, Z j ω)) = (t₁ • Z i) + (t₂ • Z j) := by
    ext ω
    simp [t₁, t₂, strongDual_prod_apply L (Z i ω) (Z j ω), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hL_mean : ∫ ω, L (Z i ω, Z j ω) ∂P = 0 := by
    have hadd := integral_add (((hZ_memLp i).const_smul t₁).integrable one_le_two)
      (((hZ_memLp j).const_smul t₂).integrable one_le_two)
    rw [hL_eq]
    refine hadd.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hZ_mean i, hZ_mean j,
      mul_zero, add_zero]
  have hL_var : Var[fun ω ↦ L (Z i ω, Z j ω); P] =
      t₁ ^ 2 + 2 * corrEntry P X σ i j * t₁ * t₂ + t₂ ^ 2 := by
    rw [hL_eq, variance_add ((hZ_memLp i).const_smul t₁) ((hZ_memLp j).const_smul t₂)]
    have hs1 : Var[t₁ • Z i; P] = t₁ ^ 2 * Var[Z i; P] := variance_const_mul t₁ (Z i) P
    have hs2 : Var[t₂ • Z j; P] = t₂ ^ 2 * Var[Z j; P] := variance_const_mul t₂ (Z j) P
    have hsc : cov[t₁ • Z i, t₂ • Z j; P] = t₁ * (t₂ * cov[Z i, Z j; P]) := by
      change cov[fun ω ↦ t₁ * Z i ω, fun ω ↦ t₂ * Z j ω; P] = _
      rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [hs1, hs2, hsc, hZ_var i, hZ_var j, hZ_cov]; ring
  rw [hZij.charFunDual_map_eq_fun L, hL_mean, hL_var, charFunDual_bivariateStdGaussian hρ L]
  congr 1; push_cast; ring

/-- Centered $L^2(P)$ increment bound for empirical expectations of a stationary centered Gaussian
process (valid without assuming zero marginal expectations on `f` and `g`). -/
theorem lpNorm_centered_empiricalExpectation_sub_le {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hg : MemLp g 2 (gaussianReal 0 (NNReal.mk σ hσ.le))) :
    lpNorm (fun ω ↦
        (empiricalExpectation (fun k : Fin n ↦ X k ω) f -
          ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P) -
        (empiricalExpectation (fun k : Fin n ↦ X k ω) g -
          ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') g ∂P)) 2 P ≤
      Real.sqrt (absCorrSum P X σ n) / (n : ℝ) *
        l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f g := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let h : ℝ → ℝ := f - g
  have hh : MemLp h 2 γ := hf.sub hg
  let s : ℝ := Real.sqrt σ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ
  have hmap_s : (gaussianReal 0 1).map (fun u : ℝ ↦ s * u) = γ := by
    rw [gaussianReal_map_const_mul]; congr 1
    · ring
    · apply NNReal.coe_injective; simp [s, Real.sq_sqrt hσ.le]
  have mp_s : MeasurePreserving (fun u : ℝ ↦ s * u) (gaussianReal 0 1) γ := ⟨by fun_prop, hmap_s⟩
  let h_std : ℝ → ℝ := fun u ↦ h (s * u)
  have hh_std : MemLp h_std 2 (gaussianReal 0 1) := hh.comp_measurePreserving mp_s
  have hvar_std_le : Var[h_std; gaussianReal 0 1] ≤ l2Dist γ f g ^ 2 := by
    have hvar_eq : Var[h_std; gaussianReal 0 1] = Var[h; γ] := by
      rw [← covariance_self hh_std.aemeasurable, ← covariance_self hh.aemeasurable]
      exact mp_s.hasLaw.covariance_fun_comp hh.aestronglyMeasurable.aemeasurable
        hh.aestronglyMeasurable.aemeasurable
    rw [hvar_eq, variance_eq_sub hh, l2Dist_def]
    have hnorm_sq : lpNorm h 2 γ ^ 2 = ∫ t, h t ^ 2 ∂γ := by
      rw [← toReal_eLpNorm, ← Lp.norm_toLp h hh, hh.norm_toLp_sq]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [hnorm_sq]
    change (∫ t, h t ^ 2 ∂γ) - (∫ t, h t ∂γ) ^ 2 ≤ ∫ t, h t ^ 2 ∂γ
    linarith [sq_nonneg (∫ t, h t ∂γ)]
  have hcov_le : ∀ i j : ℕ, |cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P]| ≤
      |corrEntry P X σ i j| * l2Dist γ f g ^ 2 := fun i j ↦ by
    obtain ⟨hρ, hZij⟩ := corrEntry_mem_Icc_and_hasLaw_bivariateStdGaussian hX hσ hLaw i j
    have heq_coord : ∀ k ω, h (X k ω) = h_std (s⁻¹ * X k ω) := fun k ω ↦ by
      dsimp only [h_std]; rw [mul_inv_cancel_left₀ hs_pos.ne']
    simp_rw [heq_coord]
    have hsqrt_le : Real.sqrt (Var[h_std; gaussianReal 0 1] * Var[h_std; gaussianReal 0 1]) ≤
        l2Dist γ f g ^ 2 :=
      (Real.sqrt_le_sqrt (mul_self_le_mul_self (variance_nonneg _ _) hvar_std_le)).trans_eq
        (Real.sqrt_mul_self (sq_nonneg _))
    exact (hZij.abs_covariance_le_abs_mul_sqrt_var hρ hh_std hh_std).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _))
  let Y : Ω → ℝ := fun ω ↦ empiricalExpectation (fun k : Fin n ↦ X k ω) h
  have hY_memLp : MemLp Y 2 P :=
    (memLp_finsetSum (Finset.univ : Finset (Fin n))
      fun (k : Fin n) _ ↦ (hLaw k.1).memLp_fun_comp hh).const_mul _
  have hint_ef : Integrable (fun ω ↦ empiricalExpectation (fun k : Fin n ↦ X k ω) f) P :=
    ((memLp_finsetSum (Finset.univ : Finset (Fin n))
      fun (k : Fin n) _ ↦ (hLaw k.1).memLp_fun_comp hf).const_mul _).integrable one_le_two
  have hint_eg : Integrable (fun ω ↦ empiricalExpectation (fun k : Fin n ↦ X k ω) g) P :=
    ((memLp_finsetSum (Finset.univ : Finset (Fin n))
      fun (k : Fin n) _ ↦ (hLaw k.1).memLp_fun_comp hg).const_mul _).integrable one_le_two
  have hW_eq : (fun ω ↦
      (empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P) -
      (empiricalExpectation (fun k : Fin n ↦ X k ω) g -
        ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') g ∂P)) =
      fun ω ↦ Y ω - ∫ ω', Y ω' ∂P := by
    ext ω; dsimp only [Y, h]
    have hsub : ∀ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') (f - g) =
        empiricalExpectation (fun k : Fin n ↦ X k ω') f -
          empiricalExpectation (fun k : Fin n ↦ X k ω') g := fun ω' ↦ by
      simp only [empiricalExpectation_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
    simp_rw [hsub]
    rw [integral_sub hint_ef hint_eg]; ring
  rw [hW_eq]
  let W : Ω → ℝ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂P
  have hW_memLp : MemLp W 2 P := hY_memLp.sub (memLp_const _)
  have hW_sq : lpNorm W 2 P ^ 2 = Var[Y; P] := by
    rw [← toReal_eLpNorm, ← Lp.norm_toLp W hW_memLp, hW_memLp.norm_toLp_sq,
      variance_eq_integral hY_memLp.aemeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [W, Real.norm_eq_abs, sq_abs])
  have hvar_Y : Var[Y; P] ≤ (Real.sqrt (absCorrSum P X σ n) / (n : ℝ) * l2Dist γ f g) ^ 2 := by
    rw [← covariance_self hY_memLp.aemeasurable]
    simp_rw [Y, empiricalExpectation_def, Fintype.card_fin]
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum (fun i : Fin n ↦ (hLaw i.1).memLp_fun_comp hh)
        (fun j : Fin n ↦ (hLaw j.1).memLp_fun_comp hh)]
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P]) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P] := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i ↦ ∑ j : Fin n, cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P])]
      exact Finset.sum_congr rfl fun i _ ↦
        Fin.sum_univ_eq_sum_range (fun j ↦ cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P]) n
    rw [hsum_eq]
    have hsum_le : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        cov[fun ω ↦ h (X i ω), fun ω ↦ h (X j ω); P]) ≤ absCorrSum P X σ n * l2Dist γ f g ^ 2 := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (le_abs_self _).trans (hcov_le i j)).trans_eq ?_
      rw [absCorrSum_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hrhs_sq : (Real.sqrt (absCorrSum P X σ n) / (n : ℝ) * l2Dist γ f g) ^ 2 =
        (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (absCorrSum P X σ n * l2Dist γ f g ^ 2)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (absCorrSum_nonneg P X σ n)]; field_simp [hn_ne]
    rw [hrhs_sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hrhs_nonneg : 0 ≤ Real.sqrt (absCorrSum P X σ n) / (n : ℝ) * l2Dist γ f g :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)) (l2Dist_nonneg γ f g)
  nlinarith [lpNorm_nonneg (f := W) (p := 2) (μ := P), hW_sq, hvar_Y,
    sq_nonneg (lpNorm W 2 P - Real.sqrt (absCorrSum P X σ n) / (n : ℝ) * l2Dist γ f g)]

/-- Zero-mean $L^2(P)$ increment bound for empirical expectations of a stationary centered Gaussian
process (`∫ t, f t ∂γ = 0`, `∫ t, g t ∂γ = 0`), with `absCorrSum`. -/
theorem lpNorm_empiricalExpectation_sub_le {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hg : MemLp g 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hf0 : ∫ t, f t ∂(gaussianReal 0 (NNReal.mk σ hσ.le)) = 0)
    (hg0 : ∫ t, g t ∂(gaussianReal 0 (NNReal.mk σ hσ.le)) = 0) :
    lpNorm (fun ω ↦ empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        empiricalExpectation (fun k : Fin n ↦ X k ω) g) 2 P ≤
      Real.sqrt (absCorrSum P X σ n) / (n : ℝ) *
        lpNorm (f - g) 2 (gaussianReal 0 (NNReal.mk σ hσ.le)) := by
  have hef : ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P = 0 := by
    rw [integral_empiricalExpectation_of_hasLaw hn (fun k _ ↦ hLaw k)
      (hf.integrable one_le_two), hf0]
  have heg : ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') g ∂P = 0 := by
    rw [integral_empiricalExpectation_of_hasLaw hn (fun k _ ↦ hLaw k)
      (hg.integrable one_le_two), hg0]
  simpa only [hef, heg, sub_zero, l2Dist_def] using
    lpNorm_centered_empiricalExpectation_sub_le hX hσ hLaw hn hf hg

/-- Specialization of `lpNorm_empiricalExpectation_sub_le` to `signedCorrSum` when all pairwise
correlations in `Finset.range n` are nonnegative. -/
theorem lpNorm_empiricalExpectation_sub_le_of_nonneg_corr {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
    {n : ℕ} (hn : 0 < n) (hcorr : ∀ i < n, ∀ j < n, 0 ≤ corrEntry P X σ i j)
    {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hg : MemLp g 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hf0 : ∫ t, f t ∂(gaussianReal 0 (NNReal.mk σ hσ.le)) = 0)
    (hg0 : ∫ t, g t ∂(gaussianReal 0 (NNReal.mk σ hσ.le)) = 0) :
    lpNorm (fun ω ↦ empiricalExpectation (fun k : Fin n ↦ X k ω) f -
        empiricalExpectation (fun k : Fin n ↦ X k ω) g) 2 P ≤
      Real.sqrt (signedCorrSum P X σ n) / (n : ℝ) *
        lpNorm (f - g) 2 (gaussianReal 0 (NNReal.mk σ hσ.le)) := by
  rw [← absCorrSum_eq_signedCorrSum_of_nonneg hcorr]
  exact lpNorm_empiricalExpectation_sub_le hX hσ hLaw hn hf hg hf0 hg0

end IncrementBound

end Papers.arxiv_2303_11635
