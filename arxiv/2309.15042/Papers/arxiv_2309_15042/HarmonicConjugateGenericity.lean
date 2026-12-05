module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Pandis, "Some results of topological
   genericity", arXiv:2309.15042v1, https://arxiv.org/abs/2309.15042v1, DOI:
   https://doi.org/10.1007/s00025-024-02200-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicIntersection
public import Papers.arxiv_2309_15042.DurenWitness

import PaperLib.Topology.Baire.SiskakiUnbounded
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Topological Genericity of Unbounded Harmonic Conjugates in $\bigcap_{p < 1} h^p(\mathbb{D})$

This module formalizes the harmonic-conjugate topological genericity theorems in C. Pandis,
*Some results of topological genericity* (`main.tex`,
lines 639–763, `arXiv:2309.15042v1`):

1. **Duren's witness in $\bigcap_{p < 1} h^p(\mathbb{D})$**:
   `durenWitnessBelow : HarmonicHardySpaceBelow 1` bundles `durenWitnessRe` in the intersection
   F-space $\bigcap_{p < 1} h^p(\mathbb{D})$, with evaluation lemmas and
   `not_satisfiesBound_conj_durenWitnessBelow` proving $\widetilde{u} \notin h^q$ for every $q > 0$.
2. **Non-membership loci $\Lambda_q$ and $\mathcal{L}$**:
   `conjNotInHarmonicHardy q` ($\Lambda_q = \{u \in \bigcap_{p < 1} h^p : \widetilde{u} \notin
   h^q\}$) and `conjNotInAnyHarmonicHardy` ($\mathcal{L} = \{u \in \bigcap_{p < 1} h^p :
   \forall q > 0,\, \widetilde{u} \notin h^q\}$), inhabited by `durenWitnessBelow` and separated
   from `Set.univ` by `HarmonicHardySpaceBelow.constFun`.
3. **Locally uniform continuity of harmonic conjugation and radial means (Routes 1 & 2)**:
   `tendstoLocallyUniformlyOn_harmonicConjugate_claim` (via Borel--Carathéodory) and
   `tendstoLocallyUniformlyOn_harmonicConjugate_claim_via_h2` (via the concentric $h^2$ Parseval
   isometry), yielding continuity of $u \mapsto M_q(\widetilde{u}, r)^q$ on
   $\bigcap_{p < 1} h^p(\mathbb{D})$ along both routes (`continuous_harmonicRadialMean_conj` and
   `continuous_harmonicRadialMean_conj_via_h2`).
4. **Genericity of $\Lambda_q$**:
   equivalence of radial boundedness on $(0, 1)$ and $[0, 1)$ for normalized harmonic conjugates
   (`satisfiesBound_conj_iff_bddAbove_Ioo`, `conjNotInHarmonicHardy_eq_setOf_not_bddAbove_Ioo`),
   quasi-subadditivity with $M = 2^q$ and $M = 1$ (`q ≤ 1`), and $G_\delta$-density of $\Lambda_q$
   via both Siskaki's dichotomy (`isGδ_and_dense_conjNotInHarmonicHardy`,
   `isGδ_and_dense_conjNotInHarmonicHardy_of_pos`) and the $M = 1$ subadditive specialization
   (`isGδ_and_dense_conjNotInHarmonicHardy_of_subadd`).
5. **Simultaneous genericity of $\mathcal{L}$**:
   monotonicity of `HarmonicHardySpace.SatisfiesBound` (`satisfiesBound_of_le`), countable
   intersection representation `conjNotInAnyHarmonicHardy_eq_iInter_nat`
   ($\mathcal{L} = \bigcap_{n \ge 2} \Lambda_{1/n}$), and Baire-category $G_\delta$-density
   `isGδ_and_dense_conjNotInAnyHarmonicHardy`.
6. **Individual sub-convex harmonic Hardy spaces $h^p(\mathbb{D})$ ($0 < p < 1$)**:
   `conjNotInHarmonicHardyAt` and `conjNotInAnyHarmonicHardyAt` on `HarmonicHardySpace p`, together
   with `isGδ_and_dense_conjNotInHarmonicHardyAt`, `conjNotInAnyHarmonicHardyAt_eq_iInter_nat`, and
   `isGδ_and_dense_conjNotInAnyHarmonicHardyAt`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2309_15042`:
- `durenWitnessBelow`, `durenWitnessBelow_apply_of_mem`, `durenWitnessBelow_apply_of_notMem`,
  `durenWitnessBelow_apply`, `durenWitnessBelow_conj_eq`,
  `not_satisfiesBound_conj_durenWitnessBelow`
- `conjNotInHarmonicHardy`, `conjNotInHarmonicHardy_def`, `mem_conjNotInHarmonicHardy_iff`,
  `conjNotInAnyHarmonicHardy`, `conjNotInAnyHarmonicHardy_def`,
  `mem_conjNotInAnyHarmonicHardy_iff`, `durenWitnessBelow_mem_conjNotInHarmonicHardy`,
  `durenWitnessBelow_mem_conjNotInAnyHarmonicHardy`, `constFun_notMem_conjNotInHarmonicHardy`,
  `constFun_notMem_conjNotInAnyHarmonicHardy`
- `tendstoLocallyUniformlyOn_harmonicConjugate_claim`,
  `tendstoLocallyUniformlyOn_harmonicConjugate_claim_via_h2`,
  `continuous_harmonicRadialMean_conj`, `continuous_harmonicRadialMean_conj_via_h2`
- `harmonicRadialMean_zero_radius`, `satisfiesBound_conj_iff_bddAbove_Ioo`,
  `satisfiesBound_conj_iff_bddAbove_Ico`, `conjNotInHarmonicHardy_eq_setOf_not_bddAbove_Ioo`,
  `harmonicRadialMean_conj_sub_le_two_rpow`, `harmonicRadialMean_conj_sub_le_add`,
  `harmonicRadialMean_conj_smul`, `isGδ_and_dense_conjNotInHarmonicHardy`,
  `isGδ_and_dense_conjNotInHarmonicHardy_of_subadd`,
  `isGδ_and_dense_conjNotInHarmonicHardy_of_pos`, `isGδ_conjNotInHarmonicHardy`,
  `dense_conjNotInHarmonicHardy`
- `satisfiesBound_of_le`, `conjNotInHarmonicHardy_subset_of_le`,
  `conjNotInAnyHarmonicHardy_eq_iInter_nat`, `isGδ_conjNotInAnyHarmonicHardy`,
  `dense_conjNotInAnyHarmonicHardy`, `isGδ_and_dense_conjNotInAnyHarmonicHardy`,
  `nonempty_conjNotInAnyHarmonicHardy`
- `conjNotInHarmonicHardyAt`, `conjNotInAnyHarmonicHardyAt`,
  `durenWitness_mem_conjNotInHarmonicHardyAt`, `durenWitness_mem_conjNotInAnyHarmonicHardyAt`,
  `continuous_harmonicRadialMean_conj_at`, `isGδ_conjNotInHarmonicHardyAt`,
  `dense_conjNotInHarmonicHardyAt`, `isGδ_and_dense_conjNotInHarmonicHardyAt`,
  `isGδ_and_dense_conjNotInHarmonicHardyAt_of_subadd`,
  `isGδ_and_dense_conjNotInHarmonicHardyAt_of_pos`, `conjNotInAnyHarmonicHardyAt_eq_iInter_nat`,
  `isGδ_conjNotInAnyHarmonicHardyAt`, `dense_conjNotInAnyHarmonicHardyAt`,
  `isGδ_and_dense_conjNotInAnyHarmonicHardyAt`, `nonempty_conjNotInAnyHarmonicHardyAt`

## Source correspondence

In `main.tex` (`arXiv:2309.15042v1`), Section 3:
- Definition 3.1 (lines 642–645): `conjNotInHarmonicHardy`.
- Proposition 3.1 and proof (lines 651–727): `durenWitnessBelow`,
  `durenWitnessBelow_mem_conjNotInHarmonicHardy`, `satisfiesBound_conj_iff_bddAbove_Ioo`,
  `conjNotInHarmonicHardy_eq_setOf_not_bddAbove_Ioo`, `harmonicRadialMean_conj_sub_le_two_rpow`,
  `harmonicRadialMean_conj_smul`, `tendstoLocallyUniformlyOn_harmonicConjugate_claim`,
  `continuous_harmonicRadialMean_conj`, `isGδ_and_dense_conjNotInHarmonicHardy`,
  `isGδ_and_dense_conjNotInHarmonicHardy_of_pos`.
- Theorem 3.7 and proof (lines 730–739): `conjNotInAnyHarmonicHardy`, `satisfiesBound_of_le`,
  `conjNotInAnyHarmonicHardy_eq_iInter_nat`, `isGδ_and_dense_conjNotInAnyHarmonicHardy`.
- Remark on $h^p$ for $0 < p < 1$ (lines 746–748): `conjNotInHarmonicHardyAt`,
  `conjNotInAnyHarmonicHardyAt`, `isGδ_and_dense_conjNotInHarmonicHardyAt`,
  `conjNotInAnyHarmonicHardyAt_eq_iInter_nat`, `isGδ_and_dense_conjNotInAnyHarmonicHardyAt`.
- Remark on $(a + b)^q \le a^q + b^q$ (lines 750–753): `harmonicRadialMean_conj_sub_le_add`,
  `isGδ_and_dense_conjNotInHarmonicHardy_of_subadd`,
  `isGδ_and_dense_conjNotInHarmonicHardyAt_of_subadd`.
- Remark on concentric $h^2$ continuity (lines 755–762):
  `tendstoLocallyUniformlyOn_harmonicConjugate_claim_via_h2`,
  `continuous_harmonicRadialMean_conj_via_h2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_15042

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Real

/-- Local `Fact (0 < (1 : ℝ≥0∞))` instance for the intersection space
`HarmonicHardySpaceBelow 1` ($\bigcap_{p < 1} h^p(\mathbb{D})$). -/
local instance instFactZeroLtOneENNReal : Fact (0 < (1 : ℝ≥0∞)) := ⟨zero_lt_one⟩

/-! ### Section 1: Duren's Witness in $\bigcap_{p < 1} h^p(\mathbb{D})$ -/

section DurenWitnessBelow

/-- Duren's explicit harmonic function `durenWitnessRe` bundled in the intersection F-space
`HarmonicHardySpaceBelow 1` ($\bigcap_{p < 1} h^p(\mathbb{D})$). -/
noncomputable def durenWitnessBelow : HarmonicHardySpaceBelow 1 :=
  HarmonicHardySpaceBelow.mkOfHarmonicOnNhd durenWitnessRe
    (by
      rw [durenWitnessRe_def]
      exact harmonicOnNhd_durenReFun durenWitnessSeq abs_durenWitnessSeq_le_one)
    fun _ hp hp1 ↦
      durenWitnessRe_satisfiesBound hp
        ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
          (by simpa only [ENNReal.ofReal_one] using hp1))

@[simp]
theorem durenWitnessBelow_apply_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    durenWitnessBelow z = (durenSeriesFun durenWitnessSeq z).re := by
  dsimp only [durenWitnessBelow]
  rw [HarmonicHardySpaceBelow.mkOfHarmonicOnNhd_apply_of_mem _ _ hz, durenWitnessRe_def,
    durenReFun_apply_of_mem durenWitnessSeq hz]

@[simp]
theorem durenWitnessBelow_apply_of_notMem {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    durenWitnessBelow z = 0 :=
  durenWitnessBelow.eq_zero_of_notMem hz

/-- Pointwise evaluation of `durenWitnessBelow` coincides everywhere on `ℂ` with
`durenWitnessRe`. -/
theorem durenWitnessBelow_apply (z : ℂ) : durenWitnessBelow z = durenWitnessRe z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [durenWitnessBelow_apply_of_mem hz, durenWitnessRe_def,
      durenReFun_apply_of_mem durenWitnessSeq hz]
  · rw [durenWitnessBelow_apply_of_notMem hz, durenWitnessRe_def,
      durenReFun_apply_of_notMem durenWitnessSeq hz]

/-- The normalized harmonic conjugate `durenWitnessBelow.conj` coincides everywhere with
`harmonicConjugate durenWitnessRe`. -/
theorem durenWitnessBelow_conj_eq :
    durenWitnessBelow.conj = harmonicConjugate durenWitnessRe := by
  ext z
  rw [HarmonicHardySpaceBelow.conj_def]
  exact harmonicConjugate_eq_of_eqOn (fun w _ ↦ durenWitnessBelow_apply w) z

/-- For every `q > 0`, the normalized harmonic conjugate `durenWitnessBelow.conj` fails
`HarmonicHardySpace.SatisfiesBound q`. -/
theorem not_satisfiesBound_conj_durenWitnessBelow {q : ℝ} (hq : 0 < q) :
    ¬ HarmonicHardySpace.SatisfiesBound q durenWitnessBelow.conj := by
  rw [durenWitnessBelow_conj_eq]
  exact not_satisfiesBound_harmonicConjugate_durenWitnessRe hq

end DurenWitnessBelow

/-! ### Section 2: Unbounded-Conjugate Loci $\Lambda_q$ and $\mathcal{L}$ -/

section LociDefs

/-- The set $\Lambda_q \subseteq \bigcap_{p < 1} h^p(\mathbb{D})$ of functions `u` whose normalized
harmonic conjugate `u.conj` fails `HarmonicHardySpace.SatisfiesBound q`. -/
def conjNotInHarmonicHardy (q : ℝ) : Set (HarmonicHardySpaceBelow 1) :=
  { u | ¬ HarmonicHardySpace.SatisfiesBound q u.conj }

/-- Definitional expansion of `conjNotInHarmonicHardy`. -/
theorem conjNotInHarmonicHardy_def (q : ℝ) :
    conjNotInHarmonicHardy q = { u | ¬ HarmonicHardySpace.SatisfiesBound q u.conj } := by
  rfl

@[simp, grind =]
theorem mem_conjNotInHarmonicHardy_iff {q : ℝ} {u : HarmonicHardySpaceBelow 1} :
    u ∈ conjNotInHarmonicHardy q ↔ ¬ HarmonicHardySpace.SatisfiesBound q u.conj := by
  rfl

/-- The set $\mathcal{L} \subseteq \bigcap_{p < 1} h^p(\mathbb{D})$ of functions `u` whose
normalized harmonic conjugate `u.conj` fails `HarmonicHardySpace.SatisfiesBound q` for all
`q > 0`. -/
def conjNotInAnyHarmonicHardy : Set (HarmonicHardySpaceBelow 1) :=
  { u | ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj }

/-- Definitional expansion of `conjNotInAnyHarmonicHardy`. -/
theorem conjNotInAnyHarmonicHardy_def :
    conjNotInAnyHarmonicHardy =
      { u | ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj } := by
  rfl

@[simp, grind =]
theorem mem_conjNotInAnyHarmonicHardy_iff {u : HarmonicHardySpaceBelow 1} :
    u ∈ conjNotInAnyHarmonicHardy ↔
      ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj := by
  rfl

/-- `durenWitnessBelow` belongs to `conjNotInHarmonicHardy q` for every `q > 0`. -/
theorem durenWitnessBelow_mem_conjNotInHarmonicHardy {q : ℝ} (hq : 0 < q) :
    durenWitnessBelow ∈ conjNotInHarmonicHardy q :=
  not_satisfiesBound_conj_durenWitnessBelow hq

/-- `durenWitnessBelow` belongs to `conjNotInAnyHarmonicHardy`. -/
theorem durenWitnessBelow_mem_conjNotInAnyHarmonicHardy :
    durenWitnessBelow ∈ conjNotInAnyHarmonicHardy :=
  fun _ hq ↦ not_satisfiesBound_conj_durenWitnessBelow hq

private lemma conj_constFun_eq_zero (c : ℝ) (z : ℂ) :
    (HarmonicHardySpaceBelow.constFun c : HarmonicHardySpaceBelow 1).conj z = 0 := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [HarmonicHardySpaceBelow.conj_def,
      harmonicConjugate_eq_of_eqOn
        (v := fun _ : ℂ ↦ ((c : ℂ)).re)
        (fun w hw ↦ by simp [HarmonicHardySpaceBelow.constFun_apply_of_mem c hw]) z,
      harmonicConjugate_eq_im_of_differentiableOn (differentiableOn_const (c : ℂ))
        (Complex.ofReal_im c) z hz,
      Complex.ofReal_im]
  · exact HarmonicHardySpaceBelow.conj_eq_zero_of_notMem _ hz

/-- Every constant harmonic function `HarmonicHardySpaceBelow.constFun c` lies outside
`conjNotInHarmonicHardy q` whenever `q > 0` (since its normalized harmonic conjugate vanishes). -/
theorem constFun_notMem_conjNotInHarmonicHardy (c : ℝ) {q : ℝ} (hq : 0 < q) :
    (HarmonicHardySpaceBelow.constFun c : HarmonicHardySpaceBelow 1) ∉
      conjNotInHarmonicHardy q := by
  rw [mem_conjNotInHarmonicHardy_iff, not_not, HarmonicHardySpace.satisfiesBound_iff]
  refine ⟨0, fun r _ ↦ ?_⟩
  have hzero : (HarmonicHardySpaceBelow.constFun c : HarmonicHardySpaceBelow 1).conj = 0 :=
    funext (conj_constFun_eq_zero c)
  rw [hzero, harmonicRadialMean_zero hq r]

/-- Every constant harmonic function `HarmonicHardySpaceBelow.constFun c` lies outside
`conjNotInAnyHarmonicHardy`. -/
theorem constFun_notMem_conjNotInAnyHarmonicHardy (c : ℝ) :
    (HarmonicHardySpaceBelow.constFun c : HarmonicHardySpaceBelow 1) ∉
      conjNotInAnyHarmonicHardy := by
  intro hmem
  exact constFun_notMem_conjNotInHarmonicHardy c zero_lt_one (hmem 1 zero_lt_one)

end LociDefs

/-! ### Section 3: Locally Uniform Continuity of Harmonic Conjugation and Radial Means -/

section ContinuityRoutes

private lemma radial_mem_closedBall {r : ℝ} (hr0 : 0 ≤ r) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.closedBall (0 : ℂ) r := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]

private lemma radial_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 :=
  Metric.closedBall_subset_ball hr.2 (radial_mem_closedBall hr.1 θ)

private lemma continuous_abs_rpow_radial {q : ℝ} (hq : 0 < q) {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦
      |w ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ q :=
  ((hw.comp_continuous
    ((continuous_const (y := (r : ℂ))).mul PolydiscHardyCore.continuous_circleChar)
    (radial_mem_ball hr)).abs).rpow_const fun _ ↦ Or.inr hq.le

private lemma integrable_abs_rpow_radial {q : ℝ} (hq : 0 < q) {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦
      |w ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ q)
      PolydiscHardyCore.unitCircleMeasure :=
  (continuous_abs_rpow_radial hq hw hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma tendsto_harmonicRadialMean_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℂ → ℝ} {w₀ : ℂ → ℝ}
    (hw : ∀ i, ContinuousOn (w i) (Metric.ball (0 : ℂ) 1))
    (hw₀ : ContinuousOn w₀ (Metric.ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn w w₀ l (Metric.ball (0 : ℂ) 1))
    {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun i ↦ harmonicRadialMean q (w i) r) l (𝓝 (harmonicRadialMean q w₀ r)) := by
  have hunif : TendstoUniformlyOn w w₀ l (Metric.closedBall (0 : ℂ) r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hloc
      (Metric.closedBall (0 : ℂ) r) (Metric.closedBall_subset_ball hr.2)
      (isCompact_closedBall (0 : ℂ) r)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hw₀.mono (Metric.closedBall_subset_ball hr.2))
  set B : ℝ := |M| + 1
  simp_rw [harmonicRadialMean_def]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : AddCircle (1 : ℝ) ↦ B ^ q)
    (Eventually.of_forall fun i ↦ (continuous_abs_rpow_radial hq (hw i) hr).aestronglyMeasurable)
    ?_ (integrable_const (B ^ q)) ?_
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one] with i hi
    refine Eventually.of_forall fun θ ↦ ?_
    set z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
    have hz : z ∈ Metric.closedBall (0 : ℂ) r := radial_mem_closedBall hr.1 θ
    have hdist : |w i z - w₀ z| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hi z hz
    have hw₀_le : |w₀ z| ≤ |M| := by
      have hm := hM z hz
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_abs_self M)
    have hwi_le : |w i z| ≤ B := by
      have htri : |w i z| ≤ |w₀ z| + |w i z - w₀ z| := by
        simpa only [add_sub_cancel] using abs_add_le (w₀ z) (w i z - w₀ z)
      dsimp only [B]
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) hwi_le hq.le
  · refine Eventually.of_forall fun θ ↦ ?_
    have hpt : Tendsto (fun i ↦ w i ((r : ℂ) * PolydiscHardyCore.circleChar θ)) l
        (𝓝 (w₀ ((r : ℂ) * PolydiscHardyCore.circleChar θ))) :=
      hunif.tendsto_at (radial_mem_closedBall hr.1 θ)
    exact (hpt.abs).rpow_const (Or.inr hq.le)

/-- **Sequential locally uniform continuity of `harmonicConjugate` via Borel--Carathéodory**: if
harmonic functions `u m` on `Metric.ball (0 : ℂ) 1` converge locally uniformly to a harmonic
function `v` on `Metric.ball (0 : ℂ) 1`, then `harmonicConjugate (u m)` converges locally uniformly
to `harmonicConjugate v` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_harmonicConjugate_claim {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ m, InnerProductSpace.HarmonicOnNhd (u m) (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (huv : TendstoLocallyUniformlyOn u v atTop (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun m ↦ harmonicConjugate (u m)) (harmonicConjugate v) atTop
      (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_harmonicConjugate (Eventually.of_forall hu) hv huv

/-- **Sequential locally uniform continuity of `harmonicConjugate` via the concentric $h^2$ Parseval
isometry**: proved via the concentric $h^2$ identity and $H^2$ reproducing-kernel estimate on
subdiscs without Borel--Carathéodory. -/
theorem tendstoLocallyUniformlyOn_harmonicConjugate_claim_via_h2 {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ m, InnerProductSpace.HarmonicOnNhd (u m) (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (huv : TendstoLocallyUniformlyOn u v atTop (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun m ↦ harmonicConjugate (u m)) (harmonicConjugate v) atTop
      (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_harmonicConjugate_via_h2 (Eventually.of_forall hu) hv huv

/-- **Continuity of the conjugate radial mean on $\bigcap_{p < 1} h^p(\mathbb{D})$ via
Borel--Carathéodory**: for every `q > 0` and `r ∈ Set.Ico (0 : ℝ) 1`, the functional
`u ↦ harmonicRadialMean q u.conj r` is continuous on `HarmonicHardySpaceBelow 1`. -/
theorem continuous_harmonicRadialMean_conj (q : ℝ) (hq : 0 < q) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun u : HarmonicHardySpaceBelow 1 ↦ harmonicRadialMean q u.conj r :=
  continuous_iff_continuousAt.mpr fun u₀ ↦
    tendsto_harmonicRadialMean_of_tendstoLocallyUniformlyOn
      (fun u ↦ u.harmonicOnNhd_conj.continuousOn) u₀.harmonicOnNhd_conj.continuousOn
      (HarmonicHardySpaceBelow.tendstoLocallyUniformlyOn_conj (tendsto_id (x := 𝓝 u₀))) hq hr

/-- **Continuity of the conjugate radial mean on $\bigcap_{p < 1} h^p(\mathbb{D})$ via the
concentric $h^2$ Parseval isometry**: for every `q > 0` and `r ∈ Set.Ico (0 : ℝ) 1`, the
functional `u ↦ harmonicRadialMean q u.conj r` is continuous on `HarmonicHardySpaceBelow 1`. -/
theorem continuous_harmonicRadialMean_conj_via_h2 (q : ℝ) (hq : 0 < q) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun u : HarmonicHardySpaceBelow 1 ↦ harmonicRadialMean q u.conj r :=
  continuous_iff_continuousAt.mpr fun u₀ ↦
    tendsto_harmonicRadialMean_of_tendstoLocallyUniformlyOn
      (fun u ↦ u.harmonicOnNhd_conj.continuousOn) u₀.harmonicOnNhd_conj.continuousOn
      (HarmonicHardySpaceBelow.tendstoLocallyUniformlyOn_conj_via_h2 (tendsto_id (x := 𝓝 u₀)))
      hq hr

end ContinuityRoutes

/-! ### Section 4: Radial Supremum Equivalence and Genericity of $\Lambda_q$ -/

section LambdaQGenericity

/-- At radius `r = 0`, `harmonicRadialMean q v 0 = 0` whenever `q > 0` and `v 0 = 0`. -/
theorem harmonicRadialMean_zero_radius {q : ℝ} (hq : 0 < q) {v : ℂ → ℝ} (hv0 : v 0 = 0) :
    harmonicRadialMean q v 0 = 0 := by
  simp [harmonicRadialMean_def, hv0, Real.zero_rpow hq.ne']

private lemma satisfiesBound_iff_bddAbove_Ioo_of_zero_at_zero {q : ℝ} (hq : 0 < q) {v : ℂ → ℝ}
    (hv0 : v 0 = 0) :
    HarmonicHardySpace.SatisfiesBound q v ↔
      BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
        ‖harmonicRadialMean q v r.1‖) := by
  rw [HarmonicHardySpace.satisfiesBound_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q v r.1)]
    exact hM r.1 ⟨r.2.1.le, r.2.2⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M 0, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [harmonicRadialMean_zero_radius hq hv0]
      exact le_max_right M 0
    · have hmem := hM (mem_range_self (⟨r, hr_pos, hr.2⟩ : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1}))
      dsimp only at hmem
      rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q v r)] at hmem
      exact hmem.trans (le_max_left M 0)

/-- For every `q > 0` and `u : HarmonicHardySpaceBelow 1`, `u.conj` satisfies
`HarmonicHardySpace.SatisfiesBound q` on `[0, 1)` if and only if its radial $L^q$ means are bounded
above on `(0, 1)` (since `u.conj 0 = 0` forces `harmonicRadialMean q u.conj 0 = 0`). -/
theorem satisfiesBound_conj_iff_bddAbove_Ioo {q : ℝ} (hq : 0 < q)
    (u : HarmonicHardySpaceBelow 1) :
    HarmonicHardySpace.SatisfiesBound q u.conj ↔
      BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
        ‖harmonicRadialMean q u.conj r.1‖) :=
  satisfiesBound_iff_bddAbove_Ioo_of_zero_at_zero hq (HarmonicHardySpaceBelow.conj_zero_at_zero u)

/-- For every `q : ℝ` and `u : HarmonicHardySpaceBelow 1`, `u.conj` satisfies
`HarmonicHardySpace.SatisfiesBound q` if and only if its radial $L^q$ means are bounded above on
`[0, 1)`. -/
theorem satisfiesBound_conj_iff_bddAbove_Ico (q : ℝ)
    (u : HarmonicHardySpaceBelow 1) :
    HarmonicHardySpace.SatisfiesBound q u.conj ↔
      BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
        ‖harmonicRadialMean q u.conj r.1‖) := by
  rw [HarmonicHardySpace.satisfiesBound_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q u.conj r.1)]
    exact hM r.1 r.2
  · rintro ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hmem := hM (mem_range_self (⟨r, hr⟩ : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}))
    dsimp only at hmem
    rwa [Real.norm_of_nonneg (harmonicRadialMean_nonneg q u.conj r)] at hmem

/-- Representation of `conjNotInHarmonicHardy q` ($q > 0$) as the unboundedness locus on `(0, 1)`
of the operator `(u, r) ↦ harmonicRadialMean q u.conj r`. -/
theorem conjNotInHarmonicHardy_eq_setOf_not_bddAbove_Ioo {q : ℝ} (hq : 0 < q) :
    conjNotInHarmonicHardy q =
      { u : HarmonicHardySpaceBelow 1 |
        ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
          ‖harmonicRadialMean q u.conj r.1‖) } := by
  ext u
  rw [mem_conjNotInHarmonicHardy_iff, mem_ofPred_eq, satisfiesBound_conj_iff_bddAbove_Ioo hq u]

private lemma abs_sub_rpow_le_two_rpow_mul_add {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    |a - b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  set m : ℝ := max |a| |b|
  have hm0 : 0 ≤ m := (abs_nonneg a).trans (le_max_left _ _)
  have hab : |a - b| ≤ 2 * m := by
    calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le a (-b)
      _ = |a| + |b| := by rw [abs_neg]
      _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * m := (two_mul m).symm
  have hpow : |a - b| ^ q ≤ (2 : ℝ) ^ q * m ^ q :=
    (Real.rpow_le_rpow (abs_nonneg _) hab hq.le).trans_eq (Real.mul_rpow zero_le_two hm0)
  have hm_le : m ^ q ≤ |a| ^ q + |b| ^ q := by
    dsimp only [m]
    rcases max_choice |a| |b| with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) q)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) q)
  exact hpow.trans (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg zero_le_two q))

private lemma harmonicRadialMean_sub_le_two_rpow {q : ℝ} (hq : 0 < q) {v₁ v₂ : ℂ → ℝ}
    (hv₁ : ContinuousOn v₁ (Metric.ball (0 : ℂ) 1))
    (hv₂ : ContinuousOn v₂ (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean q (fun z ↦ v₁ z - v₂ z) r ≤
      (2 : ℝ) ^ q * (harmonicRadialMean q v₁ r + harmonicRadialMean q v₂ r) := by
  have hi₁ := integrable_abs_rpow_radial hq hv₁ hr
  have hi₂ := integrable_abs_rpow_radial hq hv₂ hr
  simp_rw [harmonicRadialMean_def]
  rw [← MeasureTheory.integral_add hi₁ hi₂, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (integrable_abs_rpow_radial hq (hv₁.sub hv₂) hr)
    ((hi₁.add hi₂).const_mul ((2 : ℝ) ^ q)) fun _ ↦ abs_sub_rpow_le_two_rpow_mul_add hq _ _

private lemma harmonicRadialMean_sub_le_add_of_le_one {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {v₁ v₂ : ℂ → ℝ} (hv₁ : ContinuousOn v₁ (Metric.ball (0 : ℂ) 1))
    (hv₂ : ContinuousOn v₂ (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean q (fun z ↦ v₁ z - v₂ z) r ≤
      harmonicRadialMean q v₁ r + harmonicRadialMean q v₂ r := by
  have hi₁ := integrable_abs_rpow_radial hq hv₁ hr
  have hi₂ := integrable_abs_rpow_radial hq hv₂ hr
  simp_rw [harmonicRadialMean_def]
  rw [← MeasureTheory.integral_add hi₁ hi₂]
  refine MeasureTheory.integral_mono (integrable_abs_rpow_radial hq (hv₁.sub hv₂) hr)
    (hi₁.add hi₂) fun θ ↦ ?_
  have hsub : |v₁ ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
      v₂ ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ≤
      |v₁ ((r : ℂ) * PolydiscHardyCore.circleChar θ)| +
        |v₂ ((r : ℂ) * PolydiscHardyCore.circleChar θ)| := by
    rw [sub_eq_add_neg, ← abs_neg (v₂ _)]
    exact abs_add_le _ _
  exact (Real.rpow_le_rpow (abs_nonneg _) hsub hq.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq.le hq1)

/-- Quasi-subadditivity of the conjugate radial mean with constant `2 ^ q` for every `q > 0` and
`r ∈ Set.Ico (0 : ℝ) 1`. -/
theorem harmonicRadialMean_conj_sub_le_two_rpow {q : ℝ} (hq : 0 < q)
    (u v : HarmonicHardySpaceBelow 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean q (u - v).conj r ≤
      (2 : ℝ) ^ q * (harmonicRadialMean q u.conj r + harmonicRadialMean q v.conj r) := by
  have hsub : (u - v).conj = fun z ↦ u.conj z - v.conj z :=
    funext (HarmonicHardySpaceBelow.conj_sub u v)
  rw [hsub]
  exact harmonicRadialMean_sub_le_two_rpow hq u.harmonicOnNhd_conj.continuousOn
    v.harmonicOnNhd_conj.continuousOn hr

/-- Subadditivity of the conjugate radial mean (`M = 1`) for `0 < q ≤ 1` and
`r ∈ Set.Ico (0 : ℝ) 1`, via `(a + b) ^ q ≤ a ^ q + b ^ q`. -/
theorem harmonicRadialMean_conj_sub_le_add {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (u v : HarmonicHardySpaceBelow 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean q (u - v).conj r ≤
      harmonicRadialMean q u.conj r + harmonicRadialMean q v.conj r := by
  have hsub : (u - v).conj = fun z ↦ u.conj z - v.conj z :=
    funext (HarmonicHardySpaceBelow.conj_sub u v)
  rw [hsub]
  exact harmonicRadialMean_sub_le_add_of_le_one hq hq1 u.harmonicOnNhd_conj.continuousOn
    v.harmonicOnNhd_conj.continuousOn hr

/-- Real scalar homogeneity of the conjugate radial mean:
`harmonicRadialMean q (c • u).conj r = |c| ^ q * harmonicRadialMean q u.conj r`. -/
theorem harmonicRadialMean_conj_smul (q c : ℝ) (u : HarmonicHardySpaceBelow 1) (r : ℝ) :
    harmonicRadialMean q (c • u).conj r = |c| ^ q * harmonicRadialMean q u.conj r := by
  have hsmul : (c • u).conj = fun z ↦ c * u.conj z :=
    funext (HarmonicHardySpaceBelow.conj_smul c u)
  rw [hsmul, harmonicRadialMean_smul]

private lemma scale_unbounded_radialMean {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V → ℂ → ℝ) (hsmul : ∀ (c : ℝ) (u : V) (z : ℂ), C (c • u) z = c * C u z)
    (q : ℝ) (u : V)
    (hunb : ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
      ‖harmonicRadialMean q (C u) r.1‖)) :
    ∃ lam : ℕ → ℝ, Tendsto lam atTop (𝓝 0) ∧
      ∀ n : ℕ, ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
        ‖harmonicRadialMean q (C (lam n • u)) r.1‖) := by
  refine ⟨fun n ↦ (1 / 2 : ℝ) ^ n,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun n ⟨B, hB⟩ ↦ hunb ?_⟩
  set c : ℝ := (1 / 2 : ℝ) ^ n
  have hc_pos : 0 < c := by positivity
  have hcq_pos : 0 < |c| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hc_pos.ne') q
  refine ⟨B / |c| ^ q, ?_⟩
  rintro _ ⟨r, rfl⟩
  dsimp only
  have hmem := hB (mem_range_self r)
  dsimp only at hmem
  have hfun : C (c • u) = fun z ↦ c * C u z := funext (hsmul c u)
  rw [hfun, harmonicRadialMean_smul, Real.norm_of_nonneg
    (mul_nonneg hcq_pos.le (harmonicRadialMean_nonneg q (C u) r.1))] at hmem
  rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q (C u) r.1)]
  exact (le_div_iff₀' hcq_pos).mpr hmem

private lemma empty_or_isGδ_and_dense_conj_locus {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (C : V → ℂ → ℝ)
    (h0 : ∀ u : V, C u 0 = 0)
    (hcontC : ∀ u : V, ContinuousOn (C u) (Metric.ball (0 : ℂ) 1))
    (hsubC : ∀ (u v : V) (z : ℂ), C (u - v) z = C u z - C v z)
    (hsmulC : ∀ (c : ℝ) (u : V) (z : ℂ), C (c • u) z = c * C u z)
    {q M : ℝ} (hq : 0 < q) (hM : (2 : ℝ) ^ q ≤ M)
    (hcont : ∀ r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1},
      Continuous fun u : V ↦ harmonicRadialMean q (C u) r.1) :
    { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } = ∅ ∨
      IsGδ { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } ∧
        Dense { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } := by
  let T : V → {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} → ℝ := fun u r ↦ harmonicRadialMean q (C u) r.1
  have hset : { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } =
      { u : V | ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦ ‖T u r‖) } := by
    ext u
    rw [mem_ofPred_eq, mem_ofPred_eq, satisfiesBound_iff_bddAbove_Ioo_of_zero_at_zero hq (h0 u)]
  rw [hset]
  have hM0 : 0 ≤ M := (Real.rpow_nonneg zero_le_two q).trans hM
  refine empty_or_isGδ_and_dense_setOf_not_bddAbove (𝕜 := ℝ) T M hM0 hcont (fun u v r ↦ ?_)
    (fun u hu ↦ scale_unbounded_radialMean C hsmulC q u hu)
  rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _),
    Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _),
    Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _)]
  have hdiff : C (u - v) = fun z ↦ C u z - C v z := funext (hsubC u v)
  rw [hdiff]
  exact (harmonicRadialMean_sub_le_two_rpow hq (hcontC u) (hcontC v) ⟨r.2.1.le, r.2.2⟩).trans
    (mul_le_mul_of_nonneg_right hM
      (add_nonneg (harmonicRadialMean_nonneg q _ _) (harmonicRadialMean_nonneg q _ _)))

private lemma empty_or_isGδ_and_dense_conj_locus_of_subadd {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (C : V → ℂ → ℝ)
    (h0 : ∀ u : V, C u 0 = 0)
    (hcontC : ∀ u : V, ContinuousOn (C u) (Metric.ball (0 : ℂ) 1))
    (hsubC : ∀ (u v : V) (z : ℂ), C (u - v) z = C u z - C v z)
    (hsmulC : ∀ (c : ℝ) (u : V) (z : ℂ), C (c • u) z = c * C u z)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hcont : ∀ r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1},
      Continuous fun u : V ↦ harmonicRadialMean q (C u) r.1) :
    { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } = ∅ ∨
      IsGδ { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } ∧
        Dense { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } := by
  let T : V → {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} → ℝ := fun u r ↦ harmonicRadialMean q (C u) r.1
  have hset : { u : V | ¬ HarmonicHardySpace.SatisfiesBound q (C u) } =
      { u : V | ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦ ‖T u r‖) } := by
    ext u
    rw [mem_ofPred_eq, mem_ofPred_eq, satisfiesBound_iff_bddAbove_Ioo_of_zero_at_zero hq (h0 u)]
  rw [hset]
  refine nestoridisThirios_empty_or_isGδ_and_dense (𝕜 := ℝ) T hcont (fun u v r ↦ ?_)
    (fun u hu ↦ scale_unbounded_radialMean C hsmulC q u hu)
  rw [Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _),
    Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _),
    Real.norm_of_nonneg (harmonicRadialMean_nonneg q _ _)]
  have hdiff : C (u - v) = fun z ↦ C u z - C v z := funext (hsubC u v)
  rw [hdiff]
  exact harmonicRadialMean_sub_le_add_of_le_one hq hq1 (hcontC u) (hcontC v) ⟨r.2.1.le, r.2.2⟩

private lemma isGδ_and_dense_conjNotInHarmonicHardy_of_le {q M : ℝ} (hq : 0 < q)
    (hM : (2 : ℝ) ^ q ≤ M) :
    IsGδ (conjNotInHarmonicHardy q) ∧ Dense (conjNotInHarmonicHardy q) :=
  (empty_or_isGδ_and_dense_conj_locus (V := HarmonicHardySpaceBelow 1)
    HarmonicHardySpaceBelow.conj HarmonicHardySpaceBelow.conj_zero_at_zero
    (fun u ↦ u.harmonicOnNhd_conj.continuousOn)
    HarmonicHardySpaceBelow.conj_sub HarmonicHardySpaceBelow.conj_smul hq hM
    fun r ↦ continuous_harmonicRadialMean_conj q hq ⟨r.2.1.le, r.2.2⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨durenWitnessBelow, durenWitnessBelow_mem_conjNotInHarmonicHardy hq⟩)

/-- **Topological genericity of $\Lambda_q$ for every $q > 0$**: `conjNotInHarmonicHardy q` is a
dense $G_\delta$ subset of `HarmonicHardySpaceBelow 1`, proved via Siskaki's dichotomy with
quasi-subadditivity constant `M = 2 ^ q` and Duren's witness `durenWitnessBelow`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardy_of_pos {q : ℝ} (hq : 0 < q) :
    IsGδ (conjNotInHarmonicHardy q) ∧ Dense (conjNotInHarmonicHardy q) :=
  isGδ_and_dense_conjNotInHarmonicHardy_of_le hq le_rfl

/-- **Topological genericity of $\Lambda_q$ for $0 < q < 1$**: `conjNotInHarmonicHardy q` is a
dense $G_\delta$ subset of `HarmonicHardySpaceBelow 1` ($\bigcap_{p < 1} h^p(\mathbb{D})$), proved
via Siskaki's dichotomy (`2 ^ q < 2` for `q < 1`) and `durenWitnessBelow`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardy {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    IsGδ (conjNotInHarmonicHardy q) ∧ Dense (conjNotInHarmonicHardy q) :=
  isGδ_and_dense_conjNotInHarmonicHardy_of_le hq
    (by simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq1).le)

/-- **Topological genericity of $\Lambda_q$ for $0 < q \le 1$ via subadditivity ($M = 1$)**:
`conjNotInHarmonicHardy q` is a dense $G_\delta$ subset of `HarmonicHardySpaceBelow 1`, proved
directly from `(a + b) ^ q ≤ a ^ q + b ^ q` and `nestoridisThirios_empty_or_isGδ_and_dense`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardy_of_subadd {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    IsGδ (conjNotInHarmonicHardy q) ∧ Dense (conjNotInHarmonicHardy q) :=
  (empty_or_isGδ_and_dense_conj_locus_of_subadd (V := HarmonicHardySpaceBelow 1)
    HarmonicHardySpaceBelow.conj HarmonicHardySpaceBelow.conj_zero_at_zero
    (fun u ↦ u.harmonicOnNhd_conj.continuousOn)
    HarmonicHardySpaceBelow.conj_sub HarmonicHardySpaceBelow.conj_smul hq hq1
    fun r ↦ continuous_harmonicRadialMean_conj q hq ⟨r.2.1.le, r.2.2⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨durenWitnessBelow, durenWitnessBelow_mem_conjNotInHarmonicHardy hq⟩)

/-- `conjNotInHarmonicHardy q` is a $G_\delta$ subset of `HarmonicHardySpaceBelow 1` for every
`q > 0`. -/
theorem isGδ_conjNotInHarmonicHardy {q : ℝ} (hq : 0 < q) : IsGδ (conjNotInHarmonicHardy q) :=
  (isGδ_and_dense_conjNotInHarmonicHardy_of_pos hq).1

/-- `conjNotInHarmonicHardy q` is dense in `HarmonicHardySpaceBelow 1` for every `q > 0`. -/
theorem dense_conjNotInHarmonicHardy {q : ℝ} (hq : 0 < q) : Dense (conjNotInHarmonicHardy q) :=
  (isGδ_and_dense_conjNotInHarmonicHardy_of_pos hq).2

end LambdaQGenericity

/-! ### Section 5: Monotonicity and Simultaneous Genericity of $\mathcal{L}$ -/

section SimultaneousGenericity

/-- **Monotonicity of `HarmonicHardySpace.SatisfiesBound`**: for `0 < p ≤ q` and any `v : ℂ → ℝ`
continuous on `Metric.ball (0 : ℂ) 1`, boundedness of radial $L^q$ means implies boundedness of
radial $L^p$ means. -/
theorem satisfiesBound_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {v : ℂ → ℝ}
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1))
    (hqb : HarmonicHardySpace.SatisfiesBound q v) :
    HarmonicHardySpace.SatisfiesBound p v := by
  have hq : 0 < q := hp.trans_le hpq
  rw [HarmonicHardySpace.satisfiesBound_iff] at hqb ⊢
  rcases hqb with ⟨M, hM⟩
  refine ⟨(M ^ (1 / q)) ^ p, fun r hr ↦ ?_⟩
  have hj := HarmonicHardySpace.harmonicRadialMean_rpow_le_of_le hp hpq hv hr
  have hrhs : (harmonicRadialMean q v r) ^ (1 / q) ≤ M ^ (1 / q) :=
    Real.rpow_le_rpow (harmonicRadialMean_nonneg q v r) (hM r hr) (by positivity)
  have hlhs : harmonicRadialMean p v r = ((harmonicRadialMean p v r) ^ (1 / p)) ^ p := by
    rw [← Real.rpow_mul (harmonicRadialMean_nonneg p v r), one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hlhs]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (harmonicRadialMean_nonneg p v r) _)
    (hj.trans hrhs) hp.le

/-- Monotonicity of $\Lambda_q$: for `0 < p ≤ q`,
`conjNotInHarmonicHardy p ⊆ conjNotInHarmonicHardy q`. -/
theorem conjNotInHarmonicHardy_subset_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    conjNotInHarmonicHardy p ⊆ conjNotInHarmonicHardy q :=
  fun u hup huq ↦ hup (satisfiesBound_of_le hp hpq u.harmonicOnNhd_conj.continuousOn huq)

private lemma exists_inv_nat_add_two_le {q : ℝ} (hq : 0 < q) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 2) ≤ q := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / q)
  refine ⟨n, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hn2 : 1 / q ≤ (n : ℝ) + 2 := hn.trans (by linarith)
  linarith [(div_le_iff₀ hq).mp hn2]

/-- Countable intersection formula $\mathcal{L} = \bigcap_{n \in \mathbb{N}} \Lambda_{1/(n+2)}$
(i.e. $\bigcap_{m \ge 2} \Lambda_{1/m}$). -/
theorem conjNotInAnyHarmonicHardy_eq_iInter_nat :
    conjNotInAnyHarmonicHardy = ⋂ n : ℕ, conjNotInHarmonicHardy (1 / ((n : ℝ) + 2)) := by
  ext u
  rw [mem_conjNotInAnyHarmonicHardy_iff, mem_iInter]
  constructor
  · intro hu n
    exact hu (1 / ((n : ℝ) + 2)) (by positivity)
  · intro hu q hq hqb
    obtain ⟨n, hle⟩ := exists_inv_nat_add_two_le hq
    exact hu n (satisfiesBound_of_le (by positivity) hle u.harmonicOnNhd_conj.continuousOn hqb)

private lemma inv_nat_add_two_lt_one (n : ℕ) : 1 / ((n : ℝ) + 2) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- `conjNotInAnyHarmonicHardy` ($\mathcal{L}$) is a $G_\delta$ subset of
`HarmonicHardySpaceBelow 1`. -/
theorem isGδ_conjNotInAnyHarmonicHardy : IsGδ conjNotInAnyHarmonicHardy := by
  rw [conjNotInAnyHarmonicHardy_eq_iInter_nat]
  exact IsGδ.iInter fun n ↦
    (isGδ_and_dense_conjNotInHarmonicHardy (by positivity) (inv_nat_add_two_lt_one n)).1

/-- `conjNotInAnyHarmonicHardy` ($\mathcal{L}$) is dense in `HarmonicHardySpaceBelow 1` by Baire's
category theorem on the complete metrizable F-space $\bigcap_{p < 1} h^p(\mathbb{D})$. -/
theorem dense_conjNotInAnyHarmonicHardy : Dense conjNotInAnyHarmonicHardy := by
  rw [conjNotInAnyHarmonicHardy_eq_iInter_nat]
  exact dense_iInter_of_Gδ
    (fun n ↦ (isGδ_and_dense_conjNotInHarmonicHardy (by positivity) (inv_nat_add_two_lt_one n)).1)
    (fun n ↦ (isGδ_and_dense_conjNotInHarmonicHardy (by positivity) (inv_nat_add_two_lt_one n)).2)

/-- **Simultaneous genericity of unbounded harmonic conjugates in
$\bigcap_{p < 1} h^p(\mathbb{D})$**:
the set $\mathcal{L} = \{u \in \bigcap_{p < 1} h^p(\mathbb{D}) : \forall q > 0,\, \widetilde{u}
\notin h^q(\mathbb{D})\}$ is both $G_\delta$ and dense in `HarmonicHardySpaceBelow 1`. -/
theorem isGδ_and_dense_conjNotInAnyHarmonicHardy :
    IsGδ conjNotInAnyHarmonicHardy ∧ Dense conjNotInAnyHarmonicHardy :=
  ⟨isGδ_conjNotInAnyHarmonicHardy, dense_conjNotInAnyHarmonicHardy⟩

/-- `conjNotInAnyHarmonicHardy` ($\mathcal{L}$) is nonempty. -/
theorem nonempty_conjNotInAnyHarmonicHardy : conjNotInAnyHarmonicHardy.Nonempty :=
  dense_conjNotInAnyHarmonicHardy.nonempty

end SimultaneousGenericity

/-! ### Section 6: Individual Harmonic Hardy Spaces $h^p(\mathbb{D})$ ($0 < p < 1$) -/

section IndividualHarmonicHardy

/-- The subset of `HarmonicHardySpace p` consisting of functions `u` whose normalized harmonic
conjugate `u.conj` fails `HarmonicHardySpace.SatisfiesBound q`. -/
def conjNotInHarmonicHardyAt (p q : ℝ) : Set (HarmonicHardySpace p) :=
  { u | ¬ HarmonicHardySpace.SatisfiesBound q u.conj }

/-- Definitional expansion of `conjNotInHarmonicHardyAt`. -/
theorem conjNotInHarmonicHardyAt_def (p q : ℝ) :
    conjNotInHarmonicHardyAt p q = { u | ¬ HarmonicHardySpace.SatisfiesBound q u.conj } := by
  rfl

@[simp, grind =]
theorem mem_conjNotInHarmonicHardyAt_iff {p q : ℝ} {u : HarmonicHardySpace p} :
    u ∈ conjNotInHarmonicHardyAt p q ↔ ¬ HarmonicHardySpace.SatisfiesBound q u.conj := by
  rfl

/-- The subset of `HarmonicHardySpace p` consisting of functions `u` whose normalized harmonic
conjugate `u.conj` fails `HarmonicHardySpace.SatisfiesBound q` for every `q > 0`. -/
def conjNotInAnyHarmonicHardyAt (p : ℝ) : Set (HarmonicHardySpace p) :=
  { u | ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj }

/-- Definitional expansion of `conjNotInAnyHarmonicHardyAt`. -/
theorem conjNotInAnyHarmonicHardyAt_def (p : ℝ) :
    conjNotInAnyHarmonicHardyAt p =
      { u | ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj } := by
  rfl

@[simp, grind =]
theorem mem_conjNotInAnyHarmonicHardyAt_iff {p : ℝ} {u : HarmonicHardySpace p} :
    u ∈ conjNotInAnyHarmonicHardyAt p ↔
      ∀ q : ℝ, 0 < q → ¬ HarmonicHardySpace.SatisfiesBound q u.conj := by
  rfl

/-- For `0 < p < 1` and `q > 0`, `durenWitness p hp1` belongs to
`conjNotInHarmonicHardyAt p q`. -/
theorem durenWitness_mem_conjNotInHarmonicHardyAt {p q : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (hq : 0 < q) : durenWitness p hp1 ∈ conjNotInHarmonicHardyAt p q :=
  not_satisfiesBound_conj_durenWitness p hp1 hq

/-- For `0 < p < 1`, `durenWitness p hp1` belongs to `conjNotInAnyHarmonicHardyAt p`. -/
theorem durenWitness_mem_conjNotInAnyHarmonicHardyAt {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    durenWitness p hp1 ∈ conjNotInAnyHarmonicHardyAt p :=
  fun _ hq ↦ not_satisfiesBound_conj_durenWitness p hp1 hq

/-- Continuity of `u ↦ harmonicRadialMean q u.conj r` on `HarmonicHardySpace p` for every `p > 0`,
`q > 0`, and `r ∈ Set.Ico (0 : ℝ) 1`. -/
theorem continuous_harmonicRadialMean_conj_at {p : ℝ} [Fact (0 < p)] (q : ℝ) (hq : 0 < q)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun u : HarmonicHardySpace p ↦ harmonicRadialMean q u.conj r :=
  continuous_iff_continuousAt.mpr fun u₀ ↦
    tendsto_harmonicRadialMean_of_tendstoLocallyUniformlyOn
      (fun u ↦ u.harmonicOnNhd_conj.continuousOn) u₀.harmonicOnNhd_conj.continuousOn
      (HarmonicHardySpace.tendstoLocallyUniformlyOn_conj (tendsto_id (x := 𝓝 u₀))) hq hr

/-- For every `p > 0` and `q > 0`, `conjNotInHarmonicHardyAt p q` is a $G_\delta$ subset of
`HarmonicHardySpace p` (without requiring `p < 1`). -/
theorem isGδ_conjNotInHarmonicHardyAt {p q : ℝ} [Fact (0 < p)] (hq : 0 < q) :
    IsGδ (conjNotInHarmonicHardyAt p q) := by
  let T : HarmonicHardySpace p → {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} → ℝ :=
    fun u r ↦ harmonicRadialMean q u.conj r.1
  have hset : conjNotInHarmonicHardyAt p q =
      { u : HarmonicHardySpace p |
        ¬ BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦ ‖T u r‖) } := by
    ext u
    rw [mem_conjNotInHarmonicHardyAt_iff, mem_ofPred_eq,
      satisfiesBound_iff_bddAbove_Ioo_of_zero_at_zero hq (HarmonicHardySpace.conj_zero_at_zero u)]
  rw [hset]
  exact isGδ_setOf_not_bddAbove_norm T fun r ↦
    continuous_harmonicRadialMean_conj_at q hq ⟨r.2.1.le, r.2.2⟩

private lemma isGδ_and_dense_conjNotInHarmonicHardyAt_of_le {p q M : ℝ} [Fact (0 < p)]
    (hp1 : p < 1) (hq : 0 < q) (hM : (2 : ℝ) ^ q ≤ M) :
    IsGδ (conjNotInHarmonicHardyAt p q) ∧ Dense (conjNotInHarmonicHardyAt p q) :=
  (empty_or_isGδ_and_dense_conj_locus (V := HarmonicHardySpace p)
    HarmonicHardySpace.conj HarmonicHardySpace.conj_zero_at_zero
    (fun u ↦ u.harmonicOnNhd_conj.continuousOn)
    HarmonicHardySpace.conj_sub HarmonicHardySpace.conj_smul hq hM
    fun r ↦ continuous_harmonicRadialMean_conj_at q hq ⟨r.2.1.le, r.2.2⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨durenWitness p hp1, durenWitness_mem_conjNotInHarmonicHardyAt hp1 hq⟩)

/-- **Topological genericity in $h^p(\mathbb{D})$ ($0 < p < 1$) for all $q > 0$**:
`conjNotInHarmonicHardyAt p q` is both $G_\delta$ and dense in `HarmonicHardySpace p`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardyAt_of_pos {p q : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (hq : 0 < q) :
    IsGδ (conjNotInHarmonicHardyAt p q) ∧ Dense (conjNotInHarmonicHardyAt p q) :=
  isGδ_and_dense_conjNotInHarmonicHardyAt_of_le hp1 hq le_rfl

/-- **Topological genericity in $h^p(\mathbb{D})$ ($0 < p < 1$) for $0 < q < 1$**:
`conjNotInHarmonicHardyAt p q` is both $G_\delta$ and dense in `HarmonicHardySpace p`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardyAt {p q : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    IsGδ (conjNotInHarmonicHardyAt p q) ∧ Dense (conjNotInHarmonicHardyAt p q) :=
  isGδ_and_dense_conjNotInHarmonicHardyAt_of_le hp1 hq
    (by simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq1).le)

/-- **Topological genericity in $h^p(\mathbb{D})$ ($0 < p < 1$) for $0 < q \le 1$ via
subadditivity ($M = 1$)**: `conjNotInHarmonicHardyAt p q` is both $G_\delta$ and dense in
`HarmonicHardySpace p`. -/
theorem isGδ_and_dense_conjNotInHarmonicHardyAt_of_subadd {p q : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    IsGδ (conjNotInHarmonicHardyAt p q) ∧ Dense (conjNotInHarmonicHardyAt p q) :=
  (empty_or_isGδ_and_dense_conj_locus_of_subadd (V := HarmonicHardySpace p)
    HarmonicHardySpace.conj HarmonicHardySpace.conj_zero_at_zero
    (fun u ↦ u.harmonicOnNhd_conj.continuousOn)
    HarmonicHardySpace.conj_sub HarmonicHardySpace.conj_smul hq hq1
    fun r ↦ continuous_harmonicRadialMean_conj_at q hq ⟨r.2.1.le, r.2.2⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨durenWitness p hp1, durenWitness_mem_conjNotInHarmonicHardyAt hp1 hq⟩)

/-- For `0 < p < 1` and `q > 0`, `conjNotInHarmonicHardyAt p q` is dense in
`HarmonicHardySpace p`. -/
theorem dense_conjNotInHarmonicHardyAt {p q : ℝ} [Fact (0 < p)] (hp1 : p < 1) (hq : 0 < q) :
    Dense (conjNotInHarmonicHardyAt p q) :=
  (isGδ_and_dense_conjNotInHarmonicHardyAt_of_pos hp1 hq).2

/-- Countable intersection formula on `HarmonicHardySpace p`:
`conjNotInAnyHarmonicHardyAt p = ⋂ n : ℕ, conjNotInHarmonicHardyAt p (1 / ((n : ℝ) + 2))`. -/
theorem conjNotInAnyHarmonicHardyAt_eq_iInter_nat (p : ℝ) :
    conjNotInAnyHarmonicHardyAt p =
      ⋂ n : ℕ, conjNotInHarmonicHardyAt p (1 / ((n : ℝ) + 2)) := by
  ext u
  rw [mem_conjNotInAnyHarmonicHardyAt_iff, mem_iInter]
  constructor
  · intro hu n
    exact hu (1 / ((n : ℝ) + 2)) (by positivity)
  · intro hu q hq hqb
    obtain ⟨n, hle⟩ := exists_inv_nat_add_two_le hq
    exact hu n (satisfiesBound_of_le (by positivity) hle u.harmonicOnNhd_conj.continuousOn hqb)

/-- For every `p > 0`, `conjNotInAnyHarmonicHardyAt p` is a $G_\delta$ subset of
`HarmonicHardySpace p`. -/
theorem isGδ_conjNotInAnyHarmonicHardyAt (p : ℝ) [Fact (0 < p)] :
    IsGδ (conjNotInAnyHarmonicHardyAt p) := by
  rw [conjNotInAnyHarmonicHardyAt_eq_iInter_nat]
  exact IsGδ.iInter fun _ ↦ isGδ_conjNotInHarmonicHardyAt (by positivity)

/-- For every `0 < p < 1`, `conjNotInAnyHarmonicHardyAt p` is dense in `HarmonicHardySpace p`. -/
theorem dense_conjNotInAnyHarmonicHardyAt {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    Dense (conjNotInAnyHarmonicHardyAt p) := by
  rw [conjNotInAnyHarmonicHardyAt_eq_iInter_nat]
  exact dense_iInter_of_Gδ
    (fun n ↦ (isGδ_and_dense_conjNotInHarmonicHardyAt hp1 (by positivity)
      (inv_nat_add_two_lt_one n)).1)
    (fun n ↦ (isGδ_and_dense_conjNotInHarmonicHardyAt hp1 (by positivity)
      (inv_nat_add_two_lt_one n)).2)

/-- **Simultaneous genericity of unbounded harmonic conjugates in $h^p(\mathbb{D})$
($0 < p < 1$)**: `conjNotInAnyHarmonicHardyAt p` is both $G_\delta$ and dense in
`HarmonicHardySpace p`. -/
theorem isGδ_and_dense_conjNotInAnyHarmonicHardyAt {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    IsGδ (conjNotInAnyHarmonicHardyAt p) ∧ Dense (conjNotInAnyHarmonicHardyAt p) :=
  ⟨isGδ_conjNotInAnyHarmonicHardyAt p, dense_conjNotInAnyHarmonicHardyAt hp1⟩

/-- For every `0 < p < 1`, `conjNotInAnyHarmonicHardyAt p` is nonempty. -/
theorem nonempty_conjNotInAnyHarmonicHardyAt {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    (conjNotInAnyHarmonicHardyAt p).Nonempty :=
  (dense_conjNotInAnyHarmonicHardyAt hp1).nonempty

end IndividualHarmonicHardy

end Papers.arxiv_2309_15042
