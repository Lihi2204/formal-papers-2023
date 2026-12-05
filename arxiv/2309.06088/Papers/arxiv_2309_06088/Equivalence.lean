module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v1), https://arxiv.org/abs/2309.06088v1. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2309_06088.ClassicalDensity
public import Papers.arxiv_2309_06088.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Equivalence of Generalized and Classical Upper Densities and Totik's Separation

This module formalizes the remaining foundational results from Sections 4, 5, and 6 of
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups" (`arXiv:2309.06088v1`):

- **Totik's separation theorem** (`Proposition \ref{prop:DeltalargerthanD}`, Section 6): for every
  non-discrete locally compact Abelian Hausdorff group $G$, the Dirac probability measure $\delta_0$
  satisfies $\overline{\Delta}(\delta_0) = \infty$ while $\overline{D}(\delta_0) < \infty$, hence
  there exists a probability measure $\nu$ on $G$ with $\overline{\Delta}(\nu) > \overline{D}(\nu)$.
- **Translate lower-bound lemma** (`Lemma \ref{l:translationlemma}`, Section 5): if $W \subseteq G$
  is Borel measurable with compact closure and $\nu$ is a nonnegative uniformly locally bounded
  Borel measure on $G$, then for every $\gamma < \overline{D}(\nu)$ there exists $x \in G$ such
  that $\nu(x +ᵥ W) \ge \gamma \mu(W)$.
- **Equivalence with classical Kahane upper density** (`Theorem \ref{th:Requivalence}` and
  `Remark \ref{c:easy}`, Sections 4–5): on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), for any
  bounded Borel set $K$ with $|K| = |\overline{K}| = 1$ and any uniformly locally bounded Borel
  measure $\nu$ (or any Borel measure $\nu$ when $K$ is bounded open), $\overline{D}(\nu) =
  \overline{D}_K(\nu)$; the analogous equivalence $\overline{D}(\nu) = \overline{D}_K(\nu)$ also
  holds on the discrete lattice $\mathbb{Z}^d$ (`Fin d → ℤ`).

## Main declarations

- `Papers.arxiv_2309_06088.finAuud_dirac_zero_eq_top`,
  `Papers.arxiv_2309_06088.auud_dirac_zero_lt_top`,
  `Papers.arxiv_2309_06088.exists_isProbabilityMeasure_auud_lt_finAuud`: Totik's separation of
  $\overline{\Delta}$ and $\overline{D}$ on non-discrete LCA groups.
- `Papers.arxiv_2309_06088.IsUniformlyLocallyBounded`,
  `Papers.arxiv_2309_06088.exists_vadd_measure_ge_of_lt_auud`: translate lower-bound lemma for
  uniformly locally bounded Borel measures.
- `Papers.arxiv_2309_06088.auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded`,
  `Papers.arxiv_2309_06088.auud_eq_kahaneUpperDensity_of_isOpen`: equivalence of $\overline{D}$
  and classical Kahane upper density $\overline{D}_K$ on $\mathbb{R}^d$.
- `Papers.arxiv_2309_06088.auud_count_eq_kahaneUpperDensityInt_of_isOpen`: equivalence of
  $\overline{D}$ and classical Kahane upper density $\overline{D}_K$ on $\mathbb{Z}^d$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06088v1`):
- `\label{th:Requivalence}`, `\label{c:easy}` (Sections 4–5):
  `auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded`,
  `auud_eq_kahaneUpperDensity_of_isOpen`, `auud_count_eq_kahaneUpperDensityInt_of_isOpen`.
- `\label{l:translationlemma}`, `\label{VN+z}` (Section 5): `IsUniformlyLocallyBounded`,
  `exists_vadd_measure_ge_of_lt_auud`.
- `\label{prop:DeltalargerthanD}` (Section 6): `finAuud_dirac_zero_eq_top`,
  `auud_dirac_zero_lt_top`, `exists_isProbabilityMeasure_auud_lt_finAuud`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06088

open Filter Set MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Totik's Separation of $\overline{\Delta}$ and $\overline{D}$ on Non-Discrete Groups -/

section TotikSeparation

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- One step of Totik's neighborhood-halving construction in a non-discrete Hausdorff topological
additive abelian group: every open neighborhood `U` of `0` contains a smaller open neighborhood `U'`
of `0` together with a nonzero element `x` such that `U'` and `x +ᵥ U'` are disjoint subsets of
`U`. -/
private lemma exists_nhds_zero_disjoint_vadd (hnd : ¬ DiscreteTopology G) {U : Set G}
    (hU : IsOpen U) (h0U : (0 : G) ∈ U) :
    ∃ (U' : Set G) (x : G), IsOpen U' ∧ (0 : G) ∈ U' ∧ U' ⊆ U ∧ x +ᵥ U' ⊆ U ∧
      Disjoint U' (x +ᵥ U') := by
  have hnot_open : ¬ IsOpen ({0} : Set G) := by
    intro h0_open
    apply hnd
    rw [discreteTopology_iff_isOpen_singleton]
    intro g
    have heq : ({g} : Set G) = g +ᵥ ({0} : Set G) := by simp
    rw [heq]
    exact h0_open.vadd g
  have hnot_sub : ¬ U ⊆ ({0} : Set G) := fun hsub ↦ by
    have heq : U = ({0} : Set G) :=
      Subset.antisymm hsub (singleton_subset_iff.mpr h0U)
    exact hnot_open (heq ▸ hU)
  obtain ⟨x, hxU, hx0⟩ := not_subset.mp hnot_sub
  rw [mem_singleton_iff] at hx0
  have hcont : ContinuousAt (fun p : G × G ↦ p.1 + p.2) (0, x) := continuous_add.continuousAt
  have hmem_nhds : {p : G × G | p.1 + p.2 ∈ U} ∈ 𝓝 ((0 : G), x) :=
    hcont (hU.mem_nhds (by simpa using hxU))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB_sub⟩ := hmem_nhds
  obtain ⟨V₁, hV₁_sub, hV₁_open, h0V₁⟩ := mem_nhds_iff.mp hA_nhds
  obtain ⟨V₂, hV₂_sub, hV₂_open, hxV₂⟩ := mem_nhds_iff.mp hB_nhds
  obtain ⟨W₀, Wx, hW₀_open, hWx_open, h0W₀, hxWx, hdisjW⟩ := t2_separation (Ne.symm hx0)
  let U' : Set G := U ∩ V₁ ∩ W₀ ∩ ((-x) +ᵥ Wx)
  refine ⟨U', x, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hU.inter hV₁_open).inter hW₀_open).inter (hWx_open.vadd (-x))
  · refine ⟨⟨⟨h0U, h0V₁⟩, h0W₀⟩, ?_⟩
    simp [mem_vadd_set_iff_neg_vadd_mem, hxWx]
  · intro y hy
    exact hy.1.1.1
  · rintro _ ⟨y, hy, rfl⟩
    have hyV₁ : y ∈ V₁ := hy.1.1.2
    have hyxU : y + x ∈ U := hAB_sub (mk_mem_prod (hV₁_sub hyV₁) (hV₂_sub hxV₂))
    simpa [vadd_eq_add, add_comm] using hyxU
  · refine Disjoint.mono (fun y hy ↦ hy.1.2) ?_ hdisjW
    rintro _ ⟨y, hy, rfl⟩
    have := hy.2
    simpa [mem_vadd_set_iff_neg_vadd_mem] using this

/-- Sequence of precompact open neighborhoods of `0` with exponentially decaying Haar measure
$\mu(U_k) \le \mu(U_0) / 2^k$ in a non-discrete LCA group. -/
private lemma exists_shrinking_nhds_zero (hnd : ¬ DiscreteTopology G) (μ : Measure G)
    [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set G, (∀ k, IsPrecompactOpen (U k)) ∧ (∀ k, (0 : G) ∈ U k) ∧
      (∀ k, μ (U k) ≤ μ (U 0) / 2 ^ k) := by
  obtain ⟨U₀, hU₀, h0U₀⟩ := exists_isPrecompactOpen_mem_nhds (0 : G)
  have hstep : ∀ (W : Set G), IsOpen W ∧ (0 : G) ∈ W →
      ∃ W' : Set G, (IsOpen W' ∧ (0 : G) ∈ W') ∧ W' ⊆ W ∧ 2 * μ W' ≤ μ W := by
    rintro W ⟨hW_open, h0W⟩
    obtain ⟨W', x, hW'_open, h0W', hW'_sub, hxW'_sub, hdisj⟩ :=
      exists_nhds_zero_disjoint_vadd hnd hW_open h0W
    refine ⟨W', ⟨hW'_open, h0W'⟩, hW'_sub, ?_⟩
    have hunion_sub : W' ∪ (x +ᵥ W') ⊆ W := union_subset hW'_sub hxW'_sub
    have hmeas_union : μ (W' ∪ (x +ᵥ W')) = μ W' + μ (x +ᵥ W') :=
      measure_union hdisj (hW'_open.vadd x).measurableSet
    calc
      2 * μ W' = μ W' + μ W' := two_mul _
      _ = μ W' + μ (x +ᵥ W') := by rw [measure_vadd]
      _ = μ (W' ∪ (x +ᵥ W')) := hmeas_union.symm
      _ ≤ μ W := measure_mono hunion_sub
  choose next hnext_prop hnext_sub hnext_meas using hstep
  let seq : ℕ → {W : Set G // IsOpen W ∧ (0 : G) ∈ W} :=
    Nat.rec ⟨U₀, hU₀.isOpen, h0U₀⟩ fun _ s ↦ ⟨next s.1 s.2, hnext_prop s.1 s.2⟩
  have hsub_zero : ∀ k, (seq k).1 ⊆ U₀ := by
    intro k
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hnext_sub (seq k).1 (seq k).2).trans ih
  refine ⟨fun k ↦ (seq k).1, fun k ↦ ?_, fun k ↦ (seq k).2.2, fun k ↦ ?_⟩
  · refine ⟨(seq k).2.1, ⟨0, (seq k).2.2⟩, ?_⟩
    exact hU₀.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono (hsub_zero k))
  · induction k with
    | zero => simp [seq]
    | succ k ih =>
      have h1 : 2 * μ (seq (k + 1)).1 ≤ μ (seq k).1 := hnext_meas (seq k).1 (seq k).2
      have h2 : μ (seq (k + 1)).1 ≤ μ (seq k).1 / 2 := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        simpa [mul_comm] using h1
      calc
        μ (seq (k + 1)).1 ≤ μ (seq k).1 / 2 := h2
        _ ≤ (μ (seq 0).1 / 2 ^ k) / 2 := ENNReal.div_le_div_right ih 2
        _ = μ (seq 0).1 / 2 ^ (k + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
            ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by norm_num)), ← pow_succ]

/-- In a non-discrete locally compact Hausdorff additive abelian group, the Dirac measure at `0`
has infinite finite-set asymptotic uniform upper density:
$\overline{\Delta}(\delta_0) = \infty$. -/
theorem finAuud_dirac_zero_eq_top (hnd : ¬ DiscreteTopology G) (μ : Measure G)
    [μ.IsAddHaarMeasure] :
    finAuud μ (Measure.dirac (0 : G)) = ⊤ := by
  obtain ⟨U, hU_pre, h0U, hU_meas⟩ := exists_shrinking_nhds_zero hnd μ
  have hU₀_lt_top : μ (U 0) < ⊤ := (hU_pre 0).measure_lt_top
  rw [finAuud_def]
  refine top_unique (le_iInf fun F ↦ le_iInf fun hFne ↦ ?_)
  rw [ENNReal.eq_top_of_forall_nnreal_le
    (x := ⨆ (V : Set G) (_ : IsPrecompactOpen V),
      (Measure.dirac (0 : G)) V / μ ((F : Set G) + V)) fun r ↦ ?_]
  let r₀ : ℝ := (r : ℝ) + 1
  have hr₀_pos : 0 < r₀ := by positivity
  let B : ℝ := r₀ * (F.card : ℝ) * (μ (U 0)).toReal
  have htend : Tendsto (fun k : ℕ ↦ B * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul B
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one)).exists
  have hFUk_le : μ ((F : Set G) + U k) ≤ (F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k) := by
    have hcov : (F : Set G) + U k ⊆ ⋃ x ∈ F, x +ᵥ U k := by
      rintro _ ⟨x, hx, u, hu, rfl⟩
      exact mem_iUnion₂.mpr ⟨x, hx, u, hu, rfl⟩
    calc
      μ ((F : Set G) + U k) ≤ μ (⋃ x ∈ F, x +ᵥ U k) := measure_mono hcov
      _ ≤ ∑ x ∈ F, μ (x +ᵥ U k) := measure_biUnion_finset_le F (fun x ↦ x +ᵥ U k)
      _ = (F.card : ℝ≥0∞) * μ (U k) := by simp [measure_vadd]
      _ ≤ (F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k) := mul_le_mul_of_nonneg_left (hU_meas k) zero_le
  have hdirac_Uk : (Measure.dirac (0 : G)) (U k) = 1 :=
    Measure.dirac_apply_of_mem (h0U k)
  have hprod_le_one : ENNReal.ofReal r₀ * μ ((F : Set G) + U k) ≤ 1 := by
    have h1 : ENNReal.ofReal r₀ * μ ((F : Set G) + U k) ≤
        ENNReal.ofReal r₀ * ((F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k)) := by gcongr
    have hrhs_ne : ENNReal.ofReal r₀ * ((F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k)) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.div_lt_top hU₀_lt_top.ne (by positivity)).ne
    have hreal : (ENNReal.ofReal r₀ * ((F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k))).toReal ≤ 1 := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal
        hr₀_pos.le, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      have heq : r₀ * ((F.card : ℝ) * ((μ (U 0)).toReal / (2 : ℝ) ^ k)) =
          B * ((1 / 2 : ℝ) ^ k) := by
        dsimp [B]
        rw [one_div, inv_pow]
        ring
      rw [heq]
      exact hk.le
    refine h1.trans ?_
    calc
      ENNReal.ofReal r₀ * ((F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k)) =
          ENNReal.ofReal (ENNReal.ofReal r₀ * ((F.card : ℝ≥0∞) * (μ (U 0) / 2 ^ k))).toReal :=
        (ENNReal.ofReal_toReal hrhs_ne).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hreal
      _ = 1 := ENNReal.ofReal_one
  have hquot : (r : ℝ≥0∞) ≤ (Measure.dirac (0 : G)) (U k) / μ ((F : Set G) + U k) := by
    rw [hdirac_Uk]
    by_cases h0 : μ ((F : Set G) + U k) = 0
    · rw [h0, ENNReal.div_zero (by simp)]
      exact le_top
    · have hnetop : μ ((F : Set G) + U k) ≠ ⊤ :=
        ((hU_pre k).measure_add_lt_top F.finite_toSet.isCompact (Finset.coe_nonempty.mpr hFne)).ne
      rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hnetop)]
      have hr_le : (r : ℝ≥0∞) ≤ ENNReal.ofReal r₀ := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by dsimp [r₀]; linarith)
      exact (mul_le_mul_of_nonneg_right hr_le zero_le).trans hprod_le_one
  exact hquot.trans
    (le_iSup_of_le (U k)
      (le_iSup (fun _ : IsPrecompactOpen (U k) ↦
        (Measure.dirac (0 : G)) (U k) / μ ((F : Set G) + U k)) (hU_pre k)))

omit [IsTopologicalAddGroup G] in
/-- In any locally compact Hausdorff additive abelian group, the Dirac measure at `0` has finite
compact-set asymptotic uniform upper density: $\overline{D}(\delta_0) < \infty$. -/
theorem auud_dirac_zero_lt_top (μ : Measure G) [μ.IsAddHaarMeasure] :
    auud μ (Measure.dirac (0 : G)) < ⊤ := by
  obtain ⟨U₀, hU₀, _⟩ := exists_isPrecompactOpen_mem_nhds (0 : G)
  let C : Set G := closure U₀
  have hC : IsCompact C := hU₀.isCompact_closure
  have hCne : C.Nonempty := hU₀.nonempty.closure
  have hμC_pos : 0 < μ C := lt_of_lt_of_le hU₀.measure_pos (measure_mono subset_closure)
  have hbound : auud μ (Measure.dirac (0 : G)) ≤ 1 / μ C := by
    refine auud_le_of_isCompact_nonempty hC hCne fun V _ ↦ ?_
    by_cases h0V : (0 : G) ∈ V
    · rw [Measure.dirac_apply_of_mem h0V]
      have hsub : C ⊆ C + V := fun c hc ↦ ⟨c, hc, 0, h0V, add_zero c⟩
      exact ENNReal.div_le_div_left (measure_mono hsub) 1
    · simp [Measure.dirac_apply, h0V]
  exact hbound.trans_lt (ENNReal.div_lt_top ENNReal.one_ne_top hμC_pos.ne')

/-- **Totik's separation proposition** (`Proposition \ref{prop:DeltalargerthanD}`): if $G$ is a
non-discrete locally compact Abelian Hausdorff group, then there exists a probability measure $\nu$
on $G$ such that $\overline{\Delta}(\nu) > \overline{D}(\nu)$. -/
theorem exists_isProbabilityMeasure_auud_lt_finAuud (hnd : ¬ DiscreteTopology G) (μ : Measure G)
    [μ.IsAddHaarMeasure] :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ auud μ ν < finAuud μ ν := by
  refine ⟨Measure.dirac (0 : G), inferInstance, ?_⟩
  rw [finAuud_dirac_zero_eq_top hnd]
  exact auud_dirac_zero_lt_top μ

/-- Concrete instantiation of Totik's separation on $(\mathbb{R}, \lambda)$: the Dirac probability
measure $\delta_0$ satisfies $\overline{D}(\delta_0) < \overline{\Delta}(\delta_0)$. -/
theorem auud_dirac_zero_lt_finAuud_real :
    auud volume (Measure.dirac (0 : ℝ)) < finAuud volume (Measure.dirac (0 : ℝ)) := by
  have hnd : ¬ DiscreteTopology ℝ := by
    intro hdisc
    have h0 : IsOpen ({0} : Set ℝ) := isOpen_discrete {0}
    rw [Metric.isOpen_iff] at h0
    obtain ⟨ε, hε, hsub⟩ := h0 0 (mem_singleton 0)
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
      linarith
    have heq : ε / 2 = 0 := mem_singleton_iff.mp (hsub hmem)
    linarith
  rw [finAuud_dirac_zero_eq_top hnd]
  exact auud_dirac_zero_lt_top volume

end TotikSeparation

/-! ### 2. Translate Lower-Bound Lemma (`Lemma \ref{l:translationlemma}`) -/

section TranslationLemma

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- A Borel measure $\nu$ on a topological additive group $G$ is uniformly locally bounded if for
every compact set $K \subseteq G$ there exists a finite constant $C \in \mathbb{R}_{\ge 0}$ such
that $\nu(x +ᵥ K) \le C$ for all $x \in G$. -/
def IsUniformlyLocallyBounded (ν : Measure G) : Prop :=
  ∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C

/-- Definitional unfolding of `IsUniformlyLocallyBounded`. -/
lemma isUniformlyLocallyBounded_def (ν : Measure G) :
    IsUniformlyLocallyBounded ν =
      (∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C) :=
  rfl

/-- Characterization of `IsUniformlyLocallyBounded`. -/
@[simp, grind =]
lemma isUniformlyLocallyBounded_iff {ν : Measure G} :
    IsUniformlyLocallyBounded ν ↔
      ∀ K : Set G, IsCompact K → ∃ C : ℝ≥0, ∀ x : G, ν (x +ᵥ K) ≤ C :=
  Iff.rfl

/-- **Translate lower-bound lemma** (`Lemma \ref{l:translationlemma}`): let $W \subseteq G$ be a
Borel measurable subset of a second-countable LCA group $G$ with compact closure $\overline{W}$,
and let $\nu$ be a nonnegative uniformly locally bounded Borel measure on $G$. If
$\gamma < \overline{D}(\nu)$, then there exists $x \in G$ such that
$\nu(x +ᵥ W) \ge \gamma \mu(W)$. -/
theorem exists_vadd_measure_ge_of_lt_auud [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [BorelSpace G] {μ ν : Measure G} [μ.IsAddHaarMeasure]
    (hν : IsUniformlyLocallyBounded ν) {W : Set G} (hWm : MeasurableSet W)
    (hWc : IsCompact (closure W)) {γ : ℝ≥0∞} (hγ : γ < auud μ ν) :
    ∃ x : G, γ * μ W ≤ ν (x +ᵥ W) := by
  by_cases hμW0 : μ W = 0
  · exact ⟨0, by simp [hμW0]⟩
  have hWne : W.Nonempty := by
    by_contra hWempty
    rw [not_nonempty_iff_eq_empty] at hWempty
    exact hμW0 (hWempty ▸ measure_empty)
  have hμW_lt_top : μ W < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  by_contra hall
  push Not at hall
  have hle_auud : auud μ ν ≤ γ := by
    refine auud_le_of_isCompact_nonempty hWc.neg hWne.closure.neg fun V hV ↦ ?_
    let U : Set G := V - closure W
    have hU_open : IsOpen U := by
      change IsOpen (V - closure W)
      rw [sub_eq_add_neg]
      exact hV.isOpen.add_right
    have hU_comp : IsCompact (closure U) := by
      have hkc : IsCompact (closure V - closure W) := by
        rw [sub_eq_add_neg]
        exact hV.isCompact_closure.add hWc.neg
      have hsub_cl : V - closure W ⊆ closure V - closure W := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact Set.add_subset_add subset_closure Subset.rfl
      exact hkc.of_isClosed_subset isClosed_closure (closure_minimal hsub_cl hkc.isClosed)
    have hU_pre : IsPrecompactOpen U := ⟨hU_open, hV.nonempty.sub hWne.closure, hU_comp⟩
    have hU_eq : (-closure W) + V = U := by
      change (-closure W) + V = V - closure W
      rw [add_comm, sub_eq_add_neg]
    have hU_pos : 0 < μ U := hU_pre.measure_pos
    have hU_lt_top : μ U < ⊤ := hU_pre.measure_lt_top
    obtain ⟨C_V, hCV⟩ := hν (closure V) hV.isCompact_closure
    have hνV_lt_top : ν V < ⊤ := by
      have h0 : ν ((0 : G) +ᵥ closure V) ≤ C_V := hCV 0
      rw [zero_vadd] at h0
      exact (measure_mono subset_closure).trans_lt (h0.trans_lt ENNReal.coe_lt_top)
    have : IsFiniteMeasure (μ.restrict U) := ⟨by simp [hU_lt_top]⟩
    have : IsFiniteMeasure (ν.restrict V) := ⟨by simp [hνV_lt_top]⟩
    let S_pair : Set (G × G) := {p : G × G | p.2 - p.1 ∈ W}
    have hS_meas : MeasurableSet S_pair :=
      (measurable_snd.sub measurable_fst) hWm
    have hTonelli :
        ∫⁻ x : G, ∫⁻ y : G, S_pair.indicator 1 (x, y) ∂(ν.restrict V) ∂(μ.restrict U) =
          ∫⁻ y : G, ∫⁻ x : G, S_pair.indicator 1 (x, y) ∂(μ.restrict U) ∂(ν.restrict V) :=
      lintegral_lintegral_swap (μ := μ.restrict U) (ν := ν.restrict V)
        (f := fun x y ↦ S_pair.indicator 1 (x, y))
        (measurable_one.indicator hS_meas).aemeasurable
    have hlhs_le :
        (∫⁻ x : G, ∫⁻ y : G, S_pair.indicator 1 (x, y) ∂(ν.restrict V) ∂(μ.restrict U)) ≤
          γ * μ W * μ U := by
      have hinner : ∀ x : G,
          (∫⁻ y : G, S_pair.indicator 1 (x, y) ∂(ν.restrict V)) ≤ γ * μ W := by
        intro x
        have hsec : {y : G | (x, y) ∈ S_pair} = x +ᵥ W := by
          ext y
          simp [S_pair, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add]
        have hmeas_sec : MeasurableSet (x +ᵥ W) := by
          have : x +ᵥ W = (fun y ↦ (-x) + y) ⁻¹' W := by
            ext y
            simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
          rw [this]
          exact hWm.preimage (measurable_const_add (-x))
        have hfn : (fun y : G ↦ S_pair.indicator (1 : G × G → ℝ≥0∞) (x, y)) =
            ({y : G | (x, y) ∈ S_pair}).indicator 1 := by
          ext y
          simp [Set.indicator]
        calc
          (∫⁻ y : G, S_pair.indicator 1 (x, y) ∂(ν.restrict V))
            = (ν.restrict V) {y : G | (x, y) ∈ S_pair} := by
              rw [hfn, lintegral_indicator_one (hsec ▸ hmeas_sec)]
          _ = ν ((x +ᵥ W) ∩ V) := by
              rw [hsec, Measure.restrict_apply hmeas_sec]
          _ ≤ ν (x +ᵥ W) := measure_mono inter_subset_left
          _ ≤ γ * μ W := (hall x).le
      calc
        (∫⁻ x : G, ∫⁻ y : G, S_pair.indicator 1 (x, y) ∂(ν.restrict V) ∂(μ.restrict U))
          ≤ ∫⁻ _ : G, γ * μ W ∂(μ.restrict U) := lintegral_mono hinner
        _ = γ * μ W * (μ.restrict U) univ := lintegral_const _
        _ = γ * μ W * μ U := by simp
    have hrhs_eq :
        (∫⁻ y : G, ∫⁻ x : G, S_pair.indicator 1 (x, y) ∂(μ.restrict U) ∂(ν.restrict V)) =
          ν V * μ W := by
      have hinner : ∀ y ∈ V,
          (∫⁻ x : G, S_pair.indicator 1 (x, y) ∂(μ.restrict U)) = μ W := by
        intro y hyV
        have hsec : {x : G | (x, y) ∈ S_pair} = y +ᵥ (-W) := by
          ext x
          simp only [S_pair, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg,
            vadd_eq_add]
          constructor <;> intro h <;> convert h using 1 <;> abel
        have hmeas_sec : MeasurableSet (y +ᵥ (-W)) := by
          have : y +ᵥ (-W) = (fun x ↦ y - x) ⁻¹' W := by
            ext x
            simp only [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
            constructor <;> intro h <;> convert h using 1 <;> abel
          rw [this]
          exact hWm.preimage (measurable_const.sub measurable_id)
        have hsubU : y +ᵥ (-W) ⊆ U := by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨y, hyV, -w, subset_closure (Set.mem_neg.mp hw), ?_⟩
          simp [sub_eq_add_neg, vadd_eq_add]
        have hfn : (fun x : G ↦ S_pair.indicator (1 : G × G → ℝ≥0∞) (x, y)) =
            ({x : G | (x, y) ∈ S_pair}).indicator 1 := by
          ext x
          simp [Set.indicator]
        calc
          (∫⁻ x : G, S_pair.indicator 1 (x, y) ∂(μ.restrict U))
            = (μ.restrict U) {x : G | (x, y) ∈ S_pair} := by
              rw [hfn, lintegral_indicator_one (hsec ▸ hmeas_sec)]
          _ = μ ((y +ᵥ (-W)) ∩ U) := by
              rw [hsec, Measure.restrict_apply hmeas_sec]
          _ = μ (y +ᵥ (-W)) := by rw [inter_eq_left.mpr hsubU]
          _ = μ (-W) := measure_vadd μ y (-W)
          _ = μ W := by
            have : Measure.Regular μ := inferInstance
            have : μ.IsNegInvariant := inferInstance
            exact μ.measure_neg W
      calc
        (∫⁻ y : G, ∫⁻ x : G, S_pair.indicator 1 (x, y) ∂(μ.restrict U) ∂(ν.restrict V))
          = ∫⁻ y : G, μ W ∂(ν.restrict V) :=
            setLIntegral_congr_fun hV.measurableSet fun y hyV ↦ hinner y hyV
        _ = μ W * (ν.restrict V) univ := lintegral_const _
        _ = ν V * μ W := by
            rw [Measure.restrict_apply_univ, mul_comm]
    have hprod : ν V * μ W ≤ γ * μ W * μ U := by
      rw [← hrhs_eq, ← hTonelli]
      exact hlhs_le
    have hνV_le : ν V ≤ γ * μ U := by
      have hprod' : ν V * μ W ≤ (γ * μ U) * μ W := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
      exact (ENNReal.mul_le_mul_iff_left hμW0 hμW_lt_top.ne).mp hprod'
    rw [hU_eq, ENNReal.div_le_iff_le_mul (Or.inl hU_pos.ne') (Or.inl hU_lt_top.ne)]
    exact hνV_le
  exact (hγ.trans_le hle_auud).false

end TranslationLemma

/-! ### 3. Equivalence of $\overline{D}(\nu)$ and $\overline{D}_K(\nu)$ on $\mathbb{R}^d$ -/

section EuclideanAndLatticeEquivalence

/-- Minkowski sum `K + closedBall 0 δ` is contained in the closed thickening
`Metric.cthickening δ K`. -/
private lemma add_closedBall_zero_subset_cthickening {E : Type*} [SeminormedAddCommGroup E]
    (K : Set E) (δ : ℝ) :
    K + Metric.closedBall (0 : E) δ ⊆ Metric.cthickening δ K := by
  rintro _ ⟨k, hk, b, hb, rfl⟩
  refine Metric.mem_cthickening_of_dist_le (k + b) k δ K hk ?_
  simpa [dist_eq_norm] using hb

/-- Scaling distributes over Minkowski sum in a real vector space. -/
private lemma smul_add_distrib_real {E : Type*} [AddCommGroup E] [Module ℝ E] (r : ℝ)
    (A B : Set E) :
    r • (A + B) = r • A + r • B := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨r • a, ⟨a, ha, rfl⟩, r • b, ⟨b, hb, rfl⟩, (smul_add r a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add r a b⟩

/-- Volume of `r • S` in `EuclideanSpace ℝ (Fin d)` for `0 ≤ r`. -/
private lemma volume_smul_euclidean {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (r • S) = ENNReal.ofReal (r ^ d) * volume S := by
  have h := Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d))) hr S
  simpa [finrank_euclideanSpace_fin] using h

/-- Compactness of closure of a bounded subset in a proper metric space. -/
private lemma isCompact_closure_of_bdd {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {S : Set E} (hS : Bornology.IsBounded S) : IsCompact (closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨R, hR⟩ := hS.subset_closedBall x₀
    exact (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure
      (closure_minimal hR Metric.isClosed_closedBall)

/-- For any bounded set $K \subseteq \mathbb{R}^d$ and any $\eta > 0$, there exists $\delta > 0$
such that `volume (Metric.cthickening δ K) ≤ volume (closure K) + ENNReal.ofReal η`. -/
private lemma exists_cthickening_volume_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_bdd : Bornology.IsBounded K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ volume (Metric.cthickening δ K) ≤ volume (closure K) + ENNReal.ofReal η := by
  have hKc : IsCompact (closure K) := isCompact_closure_of_bdd hK_bdd
  have hKc_lt_top : volume (closure K) < ⊤ := hKc.measure_lt_top
  have hlt : volume (closure K) < volume (closure K) + ENNReal.ofReal η :=
    ENNReal.lt_add_right hKc_lt_top.ne (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨U, hKc_sub_U, hU_open, hU_lt⟩ := (closure K).exists_isOpen_lt_of_lt _ hlt
  obtain ⟨δ, hδ_pos, hcth_sub⟩ := hKc.exists_cthickening_subset_open hU_open hKc_sub_U
  refine ⟨δ, hδ_pos, ?_⟩
  have hmono_set : Metric.cthickening δ K ⊆ U :=
    (Metric.cthickening_subset_of_subset δ subset_closure).trans hcth_sub
  exact (measure_mono hmono_set).trans hU_lt.le

/-- **General equivalence on $\mathbb{R}^d$** (`Remark \ref{c:easy}`): for any bounded measurable
subset $K \subseteq \mathbb{R}^d$ with $|K| = |\overline{K}| = 1$ and any uniformly locally
bounded Borel measure $\nu$, the generalized asymptotic uniform upper density $\overline{D}(\nu)$
coincides with the classical Kahane upper density $\overline{D}_K(\nu)$. -/
theorem auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsUniformlyLocallyBounded ν) :
    auud volume ν = kahaneUpperDensity K ν := by
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [not_nonempty_iff_eq_empty] at hK_empty
    simp [hK_empty] at hK_vol
  apply le_antisymm
  · rw [kahaneUpperDensity_def]
    refine le_of_forall_lt fun γ hγ ↦ ?_
    obtain ⟨γ', hγ_lt_γ', hγ'_lt⟩ := exists_between hγ
    refine hγ_lt_γ'.trans_le (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
      (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
    let r : ℝ := max R 1
    have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_right R 1)
    have hr_ge : R ≤ r := le_max_left R 1
    let W : Set (EuclideanSpace ℝ (Fin d)) := r • K
    have hWm : MeasurableSet W := hK_meas.const_smul₀ r
    have hW_bdd : Bornology.IsBounded W := by
      obtain ⟨M₀, hM₀⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨r * max M₀ 0, fun y hy ↦ ?_⟩
      rcases hy with ⟨k, hk, hyk⟩
      subst hyk
      have hk_norm : ‖k‖ ≤ max M₀ 0 := by
        have h1 : dist k 0 ≤ M₀ := Metric.mem_closedBall.mp (hM₀ hk)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left M₀ 0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left hk_norm hr_pos.le
    have hWc : IsCompact (closure W) := isCompact_closure_of_bdd hW_bdd
    obtain ⟨x, hx⟩ := exists_vadd_measure_ge_of_lt_auud hν hWm hWc hγ'_lt
    have hvolW : volume W = ENNReal.ofReal (r ^ d) := by
      rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
    have hvolW_pos : 0 < volume W := by
      rw [hvolW]
      exact ENNReal.ofReal_pos.mpr (pow_pos hr_pos d)
    have hvolW_ne_top : volume W ≠ ⊤ := by
      rw [hvolW]
      exact ENNReal.ofReal_ne_top
    refine ⟨r, hr_ge, ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvolW_pos.ne') (Or.inl hvolW_ne_top)]
    exact hx.trans (le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (y +ᵥ (r • K))) x)
  · refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ ?_
    refine le_of_forall_lt fun τ hτ ↦ ?_
    obtain ⟨τ', hτ_lt_τ', hτ'_lt⟩ := exists_between hτ
    have hτ'_ne_top : τ' ≠ ⊤ := (hτ'_lt.trans_le le_top).ne
    obtain ⟨R_C, hC_sub⟩ := hC.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let a : ℝ := max R_C 1
    have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_right R_C 1)
    have hC_sub_ball : C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a :=
      hC_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_C 1))
    let η : ℝ := if τ' = 0 then 1 else ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1))
    have hτ_ne_top : τ ≠ ⊤ := (hτ_lt_τ'.trans_le le_top).ne
    have hτ_lt_real : τ.toReal < τ'.toReal :=
      (ENNReal.toReal_lt_toReal hτ_ne_top hτ'_ne_top).mpr hτ_lt_τ'
    have hη_pos : 0 < η := by
      dsimp [η]
      split_ifs
      · exact zero_lt_one
      · have hnum : 0 < τ'.toReal - τ.toReal := by linarith
        have hden : 0 < 2 * τ.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := τ)]
        exact div_pos hnum hden
    obtain ⟨δ, hδ_pos, hcth_vol⟩ := exists_cthickening_volume_le hK_bdd (η := η / 2) (by linarith)
    have hδ_half_pos : 0 < δ / 2 := by linarith
    have hev_r : ∀ᶠ r : ℝ in atTop, max 1 (2 * a / δ) ≤ r :=
      eventually_ge_atTop (max 1 (2 * a / δ))
    have hfreq : ∃ᶠ r : ℝ in atTop,
        τ' < (⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K))) / volume (r • K) := by
      rw [kahaneUpperDensity_def] at hτ'_lt
      exact frequently_lt_of_lt_limsup (by isBoundedDefault) hτ'_lt
    obtain ⟨r, hsup_gt, hr_ge⟩ := (hfreq.and_eventually hev_r).exists
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 (2 * a / δ)).trans hr_ge)
    have h2a_le : 2 * a ≤ r * δ := by
      have h1 : 2 * a / δ ≤ r := (le_max_right 1 (2 * a / δ)).trans hr_ge
      exact (div_le_iff₀ hδ_pos).mp h1
    have har_le : a / r ≤ δ / 2 := by
      rw [div_le_div_iff₀ hr_pos zero_lt_two]
      linarith
    have hvol_rK : volume (r • K) = ENNReal.ofReal (r ^ d) := by
      rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
    have hsup_mul : τ' * volume (r • K) <
        ⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K)) := by
      rw [← ENNReal.lt_div_iff_mul_lt
        (Or.inl (by rw [hvol_rK]; exact (ENNReal.ofReal_pos.mpr (pow_pos hr_pos d)).ne'))
        (Or.inl (by rw [hvol_rK]; exact ENNReal.ofReal_ne_top))]
      exact hsup_gt
    obtain ⟨x, hx_gt⟩ := lt_iSup_iff.mp hsup_mul
    let V₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      K + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)
    let V : Set (EuclideanSpace ℝ (Fin d)) := x +ᵥ (r • V₀)
    have hV₀_open : IsOpen V₀ := Metric.isOpen_ball.add_left
    have hV₀_ne : V₀.Nonempty := hK_ne.add ⟨0, Metric.mem_ball_self hδ_half_pos⟩
    have hV₀_bdd : Bornology.IsBounded V₀ := hK_bdd.add Metric.isBounded_ball
    have hV_bdd : Bornology.IsBounded V := by
      obtain ⟨M₀, hM₀⟩ := hV₀_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨‖x‖ + r * max M₀ 0, fun y hy ↦ ?_⟩
      rcases hy with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv_norm : ‖v‖ ≤ max M₀ 0 := by
        have h1 : dist v 0 ≤ M₀ := Metric.mem_closedBall.mp (hM₀ hv)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left M₀ 0)
      calc
        ‖x +ᵥ (r • v)‖ ≤ ‖x‖ + ‖r • v‖ := norm_add_le x (r • v)
        _ = ‖x‖ + r * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ ‖x‖ + r * max M₀ 0 := by gcongr
    have hV_pre : IsPrecompactOpen V :=
      ⟨(hV₀_open.smul₀ hr_pos.ne').vadd x, (hV₀_ne.smul_set).vadd_set,
        isCompact_closure_of_bdd hV_bdd⟩
    have hsub_V : x +ᵥ (r • K) ⊆ V := by
      refine vadd_set_mono (smul_set_mono ?_)
      intro k hk
      exact ⟨k, hk, 0, Metric.mem_ball_self hδ_half_pos, add_zero k⟩
    have hCV_sub : C + V ⊆ x +ᵥ (r • Metric.cthickening δ K) := by
      have hC_smul : C ⊆ r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r) := by
        intro c hc
        refine ⟨r⁻¹ • c, ?_, smul_inv_smul₀ hr_pos.ne' c⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        have hc_norm : ‖c‖ ≤ a := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub_ball hc
        calc
          r⁻¹ * ‖c‖ ≤ r⁻¹ * a := mul_le_mul_of_nonneg_left hc_norm (inv_pos.mpr hr_pos).le
          _ = a / r := by ring
      have h1 : V₀ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r) ⊆
          Metric.cthickening δ K := by
        rintro _ ⟨_, ⟨k, hk, b₁, hb₁, rfl⟩, b₂, hb₂, rfl⟩
        have hb₁' : ‖b₁‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hb₁
        have hb₂' : ‖b₂‖ ≤ a / r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hb₂
        have hb_sum : b₁ + b₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖b₁ + b₂‖ ≤ ‖b₁‖ + ‖b₂‖ := norm_add_le b₁ b₂
            _ ≤ δ / 2 + a / r := by linarith
            _ ≤ δ := by linarith
        change (k + b₁) + b₂ ∈ Metric.cthickening δ K
        rw [add_assoc]
        exact add_closedBall_zero_subset_cthickening K δ ⟨k, hk, b₁ + b₂, hb_sum, rfl⟩
      calc
        C + V = C + (x +ᵥ (r • V₀)) := rfl
        _ = x +ᵥ (r • V₀ + C) := by rw [add_comm C (x +ᵥ (r • V₀)), vadd_add_assoc]
        _ ⊆ x +ᵥ (r • V₀ + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r)) :=
          vadd_set_mono (Set.add_subset_add_left hC_smul)
        _ = x +ᵥ (r • (V₀ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r))) := by
          rw [← smul_add_distrib_real r]
        _ ⊆ x +ᵥ (r • Metric.cthickening δ K) := vadd_set_mono (smul_set_mono h1)
    have hvol_CV : volume (C + V) ≤ ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2)) := by
      calc
        volume (C + V) ≤ volume (x +ᵥ (r • Metric.cthickening δ K)) := measure_mono hCV_sub
        _ = volume (r • Metric.cthickening δ K) := measure_vadd volume x _
        _ = ENNReal.ofReal (r ^ d) * volume (Metric.cthickening δ K) :=
          volume_smul_euclidean hr_pos.le _
        _ ≤ ENNReal.ofReal (r ^ d) * (volume (closure K) + ENNReal.ofReal (η / 2)) := by gcongr
        _ = ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2)) := by rw [hKc_vol]
    have hprod_gt : τ * volume (C + V) < ν V := by
      have h1 : τ * (1 + ENNReal.ofReal (η / 2)) ≤ τ' := by
        rw [← ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top hτ_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
          hτ'_ne_top]
        rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)]
        dsimp [η]
        split_ifs with hτ'0
        · exfalso
          rw [hτ'0] at hτ_lt_τ'
          exact not_lt_zero hτ_lt_τ'
        · have hnonneg : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
          have hpos_den : 0 < 2 * τ.toReal + 1 := by linarith
          have hle_half : τ.toReal * ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1) / 2) ≤
              (τ'.toReal - τ.toReal) / 2 := by
            rw [div_div, mul_div_assoc', div_le_div_iff₀ (by linarith) zero_lt_two]
            nlinarith
          linarith
      calc
        τ * volume (C + V) ≤ τ * (ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2))) := by
          gcongr
        _ = (τ * (1 + ENNReal.ofReal (η / 2))) * volume (r • K) := by
          rw [hvol_rK]
          ring
        _ ≤ τ' * volume (r • K) := by gcongr
        _ < ν (x +ᵥ (r • K)) := hx_gt
        _ ≤ ν V := measure_mono hsub_V
    have hquot : τ < ν V / volume (C + V) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hV_pre.measure_add_ne_zero hC hCne))
        (Or.inl (hV_pre.measure_add_ne_top hC hCne))]
      exact hprod_gt
    exact hquot.trans_le
      (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / volume (C + V)) hV_pre))

/-- **Equivalence on $\mathbb{R}^d$ for bounded open base sets** (`Theorem \ref{th:Requivalence}`):
for any bounded open subset $K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
$|K| = |\overline{K}| = 1$ and any Borel measure $\nu$,
$\overline{D}(\nu) = \overline{D}_K(\nu)$. -/
theorem auud_eq_kahaneUpperDensity_of_isOpen {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K) (hK_open : IsOpen K)
    (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    auud volume ν = kahaneUpperDensity K ν := by
  by_cases hν : IsUniformlyLocallyBounded ν
  · exact auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded hK_bdd hK_open.measurableSet
      hK_vol hKc_vol hν
  · have hK_ne : K.Nonempty := by
      by_contra hK_empty
      rw [not_nonempty_iff_eq_empty] at hK_empty
      simp [hK_empty] at hK_vol
    obtain ⟨k₀, hk₀⟩ := hK_ne
    obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hK_open k₀ hk₀
    dsimp [IsUniformlyLocallyBounded] at hν
    push Not at hν
    obtain ⟨M, hM_comp, hM_unb⟩ := hν
    obtain ⟨R_M, hM_sub⟩ := hM_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R₀ : ℝ := max R_M 1
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right R_M 1)
    have hM_sub_ball : M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
      hM_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_M 1))
    have hkahane_top : kahaneUpperDensity K ν = ⊤ := by
      rw [kahaneUpperDensity_def]
      refine top_unique (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
        (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
      let r : ℝ := max R ((R₀ + 1) / ε₀)
      have hr_ge : R ≤ r := le_max_left R _
      have hr_pos : 0 < r :=
        lt_of_lt_of_le (div_pos (by linarith) hε₀_pos) (le_max_right R _)
      have hM_cov : ∀ x : EuclideanSpace ℝ (Fin d), x +ᵥ M ⊆ (x - r • k₀) +ᵥ (r • K) := by
        intro x y hy
        rcases hy with ⟨m, hm, hmy⟩
        subst hmy
        have hm_norm : ‖m‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM_sub_ball hm
        have hmem_ball : k₀ + r⁻¹ • m ∈ Metric.ball k₀ ε₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr_pos)]
          have hr_bound : (R₀ + 1) / ε₀ ≤ r := le_max_right R _
          have : R₀ + 1 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
          rw [inv_mul_lt_iff₀ hr_pos]
          linarith
        refine ⟨r • (k₀ + r⁻¹ • m), ⟨k₀ + r⁻¹ • m, hball_sub hmem_ball, rfl⟩, ?_⟩
        rw [smul_add, smul_inv_smul₀ hr_pos.ne']
        simp only [vadd_eq_add]
        abel
      have hsup_top : (⨆ y : EuclideanSpace ℝ (Fin d), ν (y +ᵥ (r • K))) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
        obtain ⟨x, hx⟩ := hM_unb (⌈(c : ℝ)⌉₊)
        have hc_le : (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := by
          exact_mod_cast Nat.le_ceil (c : ℝ)
        calc
          (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := hc_le
          _ ≤ ν (x +ᵥ M) := hx.le
          _ ≤ ν ((x - r • k₀) +ᵥ (r • K)) := measure_mono (hM_cov x)
          _ ≤ ⨆ y : EuclideanSpace ℝ (Fin d), ν (y +ᵥ (r • K)) :=
            le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (y +ᵥ (r • K))) (x - r • k₀)
      have hvol_lt_top : volume (r • K) ≠ ⊤ := by
        rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
        exact ENNReal.ofReal_ne_top
      refine ⟨r, hr_ge, ?_⟩
      rw [hsup_top, ENNReal.top_div_of_ne_top hvol_lt_top]
    have hauud_top : auud volume ν = ⊤ := by
      let U₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R₀ + 1)
      have hU₀_pre : IsPrecompactOpen U₀ :=
        ⟨Metric.isOpen_ball, ⟨0, Metric.mem_ball_self (by positivity)⟩,
          isCompact_closure_of_bdd Metric.isBounded_ball⟩
      have hM_sub_U₀ : M ⊆ U₀ :=
        hM_sub_ball.trans (Metric.closedBall_subset_ball (by linarith))
      rw [auud_def]
      refine top_unique (le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hCne ↦ ?_)
      have hCU₀ : IsPrecompactOpen (C + U₀) := hU₀_pre.add_isCompact_left hC hCne
      have hCU₀_pos : 0 < volume (C + U₀) := hCU₀.measure_pos
      have hCU₀_lt_top : volume (C + U₀) < ⊤ := hCU₀.measure_lt_top
      rw [ENNReal.eq_top_of_forall_nnreal_le
        (x := ⨆ (V : Set (EuclideanSpace ℝ (Fin d))) (_ : IsPrecompactOpen V),
          ν V / volume (C + V)) fun r ↦ ?_]
      obtain ⟨n, hn⟩ := exists_nat_gt (((r : ℝ≥0∞) * volume (C + U₀)).toReal)
      obtain ⟨x, hx⟩ := hM_unb n
      let V : Set (EuclideanSpace ℝ (Fin d)) := x +ᵥ U₀
      have hV_pre : IsPrecompactOpen V := hU₀_pre.vadd x
      have hvol_CV : volume (C + V) = volume (C + U₀) := by
        have hshift : C + V = x +ᵥ (C + U₀) := by
          rw [add_comm C V, vadd_add_assoc, add_comm U₀ C]
        rw [hshift, measure_vadd]
      have hprod_le : (r : ℝ≥0∞) * volume (C + V) ≤ ν V := by
        have hr_mul_ne : (r : ℝ≥0∞) * volume (C + U₀) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.coe_ne_top hCU₀_lt_top.ne
        have hr_le_n : (r : ℝ≥0∞) * volume (C + U₀) ≤ n := by
          calc
            (r : ℝ≥0∞) * volume (C + U₀) =
                ENNReal.ofReal ((r : ℝ≥0∞) * volume (C + U₀)).toReal :=
              (ENNReal.ofReal_toReal hr_mul_ne).symm
            _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn.le
            _ = n := ENNReal.ofReal_natCast n
        calc
          (r : ℝ≥0∞) * volume (C + V) = (r : ℝ≥0∞) * volume (C + U₀) := by rw [hvol_CV]
          _ ≤ n := hr_le_n
          _ ≤ ν (x +ᵥ M) := hx.le
          _ ≤ ν V := measure_mono (vadd_set_mono hM_sub_U₀)
      have hquot : (r : ℝ≥0∞) ≤ ν V / volume (C + V) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (hvol_CV ▸ hCU₀_pos.ne'))
          (Or.inl (hvol_CV ▸ hCU₀_lt_top.ne))]
        exact hprod_le
      exact hquot.trans
        (le_iSup_of_le V
          (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / volume (C + V)) hV_pre))
    rw [hauud_top, hkahane_top]

/-- Volume of the unit half-open cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)` equals `1`. -/
private lemma volume_unitHalfOpenCube_eq_one (d : ℕ) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1} = 1 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e ⁻¹' (univ.pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1)) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1} := by
    ext y
    simp [e]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)).nullMeasurableSet,
    volume_pi_pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1)]
  simp [Real.volume_Ico]

/-- **Equivalence on $\mathbb{Z}^d$** (`Theorem \ref{th:Requivalence}`, discrete lattice case): for
any bounded open subset $K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
$|K| = |\overline{K}| = 1$ and any measure $\nu$ on `Fin d → ℤ`, the generalized upper density
$\overline{D}(\nu)$ with respect to counting Haar measure coincides with the classical Kahane upper
density $\overline{D}_K(\nu)$ on $\mathbb{Z}^d$. -/
theorem auud_count_eq_kahaneUpperDensityInt_of_isOpen {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K) (hK_open : IsOpen K)
    (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1) (ν : Measure (Fin d → ℤ)) :
    auud Measure.count ν = kahaneUpperDensityInt K ν := by
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [not_nonempty_iff_eq_empty] at hK_empty
    simp [hK_empty] at hK_vol
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1}
  have hQ₀_meas : MeasurableSet Q₀ := by
    have heq : Q₀ = ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i ∈ Ico (0 : ℝ) 1} := by
      ext y; simp [Q₀]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hQ₀_vol : volume Q₀ = 1 := volume_unitHalfOpenCube_eq_one d
  let ρ_box : ℝ := Real.sqrt d + 1
  have hρ_box_pos : 0 < ρ_box := by positivity
  have hQ₀_norm : ∀ u ∈ Q₀, ‖u‖ ≤ ρ_box := by
    intro u hu
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin d, ‖u i‖ ^ 2 ≤ (d : ℝ) := by
      calc
        ∑ i : Fin d, ‖u i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 : 0 ≤ u i := (hu i).1
          have h1 : u i ≤ 1 := (hu i).2.le
          rw [Real.norm_of_nonneg h0]
          nlinarith
        _ = (d : ℝ) := by simp
    have hsqrt : Real.sqrt (∑ i : Fin d, ‖u i‖ ^ 2) ≤ Real.sqrt d := Real.sqrt_le_sqrt hsum_le
    linarith
  have hbox_disj : Pairwise (fun z₁ z₂ : Fin d → ℤ ↦
      Disjoint (intLatticeEmb d z₁ +ᵥ Q₀) (intLatticeEmb d z₂ +ᵥ Q₀)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    apply hne
    funext i
    have hi : (intLatticeEmb d z₂ +ᵥ u₂) i = (intLatticeEmb d z₁ +ᵥ u₁) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
    simp only [vadd_eq_add, PiLp.add_apply, intLatticeEmb_apply] at hi
    have h0₁ : 0 ≤ u₁ i := (hu₁ i).1
    have h1₁ : u₁ i < 1 := (hu₁ i).2
    have h0₂ : 0 ≤ u₂ i := (hu₂ i).1
    have h1₂ : u₂ i < 1 := (hu₂ i).2
    have hlt₁ : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := by linarith
    have hlt₂ : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := by linarith
    have hz₁ : z₁ i ≤ z₂ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt₁)
    have hz₂ : z₂ i ≤ z₁ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt₂)
    omega
  have hcount_le_cth : ∀ (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))), 0 < r →
      Bornology.IsBounded S → (intLatticeEmb d ⁻¹' (r • S)).Finite →
      ((intLatticeEmb d ⁻¹' (r • S)).ncard : ℝ) ≤
        r ^ d * (volume (Metric.cthickening (ρ_box / r) S)).toReal := by
    intro r S hr hS hfin
    let F : Finset (Fin d → ℤ) := hfin.toFinset
    have hF_card : F.card = (intLatticeEmb d ⁻¹' (r • S)).ncard :=
      (ncard_eq_toFinset_card _ hfin).symm
    have hunion_sub : (⋃ z ∈ F, intLatticeEmb d z +ᵥ Q₀) ⊆
        r • Metric.cthickening (ρ_box / r) S := by
      rintro y hy
      rcases mem_iUnion₂.mp hy with ⟨z, hz, u, hu, rfl⟩
      have hzS : intLatticeEmb d z ∈ r • S := hfin.mem_toFinset.mp hz
      rcases hzS with ⟨s, hs, hzs⟩
      refine ⟨r⁻¹ • (intLatticeEmb d z + u), ?_, smul_inv_smul₀ hr.ne' _⟩
      refine Metric.mem_cthickening_of_dist_le _ s (ρ_box / r) S hs ?_
      have hdiff : r⁻¹ • (intLatticeEmb d z + u) - s = r⁻¹ • u := by
        rw [← hzs, smul_add, inv_smul_smul₀ hr.ne']
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖u‖ ≤ r⁻¹ * ρ_box := mul_le_mul_of_nonneg_left (hQ₀_norm u hu) (inv_pos.mpr hr).le
        _ = ρ_box / r := by ring
    have hvol_le : (F.card : ℝ≥0∞) ≤
        ENNReal.ofReal (r ^ d) * volume (Metric.cthickening (ρ_box / r) S) := by
      calc
        (F.card : ℝ≥0∞) = ∑ _z ∈ F, volume Q₀ := by simp [hQ₀_vol]
        _ = ∑ z ∈ F, volume (intLatticeEmb d z +ᵥ Q₀) := by simp [measure_vadd]
        _ = volume (⋃ z ∈ F, intLatticeEmb d z +ᵥ Q₀) :=
          (measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ hbox_disj hne)
            (fun z _ ↦ hQ₀_meas.const_vadd _)).symm
        _ ≤ volume (r • Metric.cthickening (ρ_box / r) S) := measure_mono hunion_sub
        _ = ENNReal.ofReal (r ^ d) * volume (Metric.cthickening (ρ_box / r) S) :=
          volume_smul_euclidean hr.le _
    have hcth_ne_top : volume (Metric.cthickening (ρ_box / r) S) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt
        (isCompact_closure_of_bdd hS.cthickening).measure_lt_top).ne
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcth_ne_top) hvol_le
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d), hF_card] at hreal
    exact hreal
  have hinner_vol_tendsto : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        volume {y ∈ K | Metric.closedBall y (δ / ((n : ℝ) + 1)) ⊆ K}) atTop (𝓝 (volume K)) := by
    intro δ hδ
    let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ {y ∈ K | Metric.closedBall y (δ / ((n : ℝ) + 1)) ⊆ K}
    have hmono : Monotone E := by
      intro m n hmn y hy
      refine ⟨hy.1, Subset.trans ?_ hy.2⟩
      refine Metric.closedBall_subset_closedBall ?_
      exact div_le_div_of_nonneg_left hδ.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hunion : (⋃ n : ℕ, E n) = K := by
      ext y
      simp only [mem_iUnion, E, mem_ofPred_eq]
      refine ⟨fun ⟨_, hyK, _⟩ ↦ hyK, fun hyK ↦ ?_⟩
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hK_open y hyK
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / ε)
      refine ⟨n, hyK, Subset.trans ?_ hball⟩
      refine Metric.closedBall_subset_ball ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : δ < (n : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hn
      nlinarith
    have htend' := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion] at htend'
    exact htend'
  have hfin_preimage : ∀ (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      Bornology.IsBounded S → (intLatticeEmb d ⁻¹' (r • S)).Finite := by
    intro r S hS
    obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R : ℝ := |r| * max R₀ 0
    let B : ℤ := ⌈R⌉ + 1
    have hsub : intLatticeEmb d ⁻¹' (r • S) ⊆
        {z : Fin d → ℤ | ∀ i : Fin d, z i ∈ Set.Icc (-B) B} := by
      intro z hz i
      rcases hz with ⟨s, hs, hzs⟩
      have hs_norm : ‖s‖ ≤ max R₀ 0 := by
        have h1 : dist s 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hs)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left R₀ 0)
      have hz_norm : ‖intLatticeEmb d z‖ ≤ R := by
        rw [← hzs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hs_norm (abs_nonneg r)
      have hi_abs : |(z i : ℝ)| ≤ R := by
        have := PiLp.norm_apply_le (intLatticeEmb d z) i
        simpa [intLatticeEmb_apply, Real.norm_eq_abs] using this.trans hz_norm
      have hi_le : z i ≤ B := by
        have h1 : z i ≤ ⌈R⌉ := Int.le_ceil_iff.mpr (by
          have h2 : (z i : ℝ) ≤ (⌈R⌉ : ℝ) := (le_abs_self _).trans (hi_abs.trans (Int.le_ceil _))
          have h3 : (⌈R⌉ : ℝ) < R + 1 := Int.ceil_lt_add_one R
          linarith)
        omega
      have hneg_le : -B ≤ z i := by
        have h1 : -(z i) ≤ ⌈R⌉ := Int.le_ceil_iff.mpr (by
          have h2 : (-(z i) : ℝ) ≤ (⌈R⌉ : ℝ) :=
            (neg_le_abs _).trans (hi_abs.trans (Int.le_ceil _))
          have h3 : (⌈R⌉ : ℝ) < R + 1 := Int.ceil_lt_add_one R
          rw [Int.cast_neg]
          linarith)
        omega
      exact ⟨hneg_le, hi_le⟩
    exact (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-B) B).subset hsub
  have hcount_ge_inner : ∀ r : ℝ, 0 < r →
      volume {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K} ≤
        ENNReal.ofReal (r⁻¹ ^ d) * Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
    intro r hr
    let K_in : Set (EuclideanSpace ℝ (Fin d)) :=
      {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K}
    have hK_in_sub : r • K_in ⊆
        ⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀ := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := hw
      let z : Fin d → ℤ := fun i ↦ ⌊(r • y) i⌋
      have hfloor : r • y ∈ intLatticeEmb d z +ᵥ Q₀ := by
        refine ⟨WithLp.toLp 2 (fun i ↦ (r • y) i - (z i : ℝ)), ?_, ?_⟩
        · intro i
          simp only [mem_Ico, z]
          exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
        · ext i
          simp [intLatticeEmb_apply, vadd_eq_add]
      have hz_mem : z ∈ intLatticeEmb d ⁻¹' (r • K) := by
        have hdist : dist (r⁻¹ • intLatticeEmb d z) y ≤ ρ_box / r := by
          rcases hfloor with ⟨u, hu, hzu⟩
          have hdiff : r⁻¹ • intLatticeEmb d z - y = -(r⁻¹ • u) := by
            have h1 : intLatticeEmb d z = r • y - u := eq_sub_of_add_eq hzu
            rw [h1, smul_sub, inv_smul_smul₀ hr.ne']
            abel
          rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)]
          calc
            r⁻¹ * ‖u‖ ≤ r⁻¹ * ρ_box := mul_le_mul_of_nonneg_left (hQ₀_norm u hu) (inv_pos.mpr hr).le
            _ = ρ_box / r := by ring
        have hmem_K : r⁻¹ • intLatticeEmb d z ∈ K := hy.2 hdist
        refine ⟨r⁻¹ • intLatticeEmb d z, hmem_K, smul_inv_smul₀ hr.ne' _⟩
      exact mem_iUnion₂.mpr ⟨z, hz_mem, hfloor⟩
    have hW_fin : (intLatticeEmb d ⁻¹' (r • K)).Finite := hfin_preimage r K hK_bdd
    have hvol_rKin : volume (r • K_in) ≤ Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
      have hunion_eq : (⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀) =
          ⋃ z ∈ hW_fin.toFinset, intLatticeEmb d z +ᵥ Q₀ := by
        ext y
        simp [hW_fin.mem_toFinset]
      calc
        volume (r • K_in) ≤
            volume (⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀) :=
          measure_mono hK_in_sub
        _ = volume (⋃ z ∈ hW_fin.toFinset, intLatticeEmb d z +ᵥ Q₀) := by rw [hunion_eq]
        _ ≤ ∑ z ∈ hW_fin.toFinset, volume (intLatticeEmb d z +ᵥ Q₀) :=
          measure_biUnion_finset_le _ _
        _ = (hW_fin.toFinset.card : ℝ≥0∞) := by simp [measure_vadd, hQ₀_vol]
        _ = Measure.count (intLatticeEmb d ⁻¹' (r • K)) :=
          (Measure.count_apply_finite _ hW_fin).symm
    have hscale : volume K_in = ENNReal.ofReal (r⁻¹ ^ d) * volume (r • K_in) := by
      have heq : K_in = r⁻¹ • (r • K_in) := (inv_smul_smul₀ hr.ne' K_in).symm
      conv_lhs => rw [heq]
      exact volume_smul_euclidean (inv_pos.mpr hr).le _
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hvol_rKin zero_le
  have hcth_trans : ∀ (δ₁ δ₂ : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ δ₁ → 0 ≤ δ₂ →
      Metric.cthickening δ₁ (Metric.cthickening δ₂ S) ⊆ Metric.cthickening (δ₁ + δ₂) S := by
    intro δ₁ δ₂ S hδ₁ hδ₂ y hy
    rw [Metric.mem_cthickening_iff] at hy ⊢
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt1 : Metric.infEDist y (Metric.cthickening δ₂ S) <
        ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2 :=
      hy.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top
        (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)).ne')
    obtain ⟨z, hz_cth, hyz⟩ := Metric.infEDist_lt_iff.mp hlt1
    rw [Metric.mem_cthickening_iff] at hz_cth
    have hlt2 : Metric.infEDist z S < ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2 :=
      hz_cth.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top
        (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)).ne')
    obtain ⟨s, hs, hzs⟩ := Metric.infEDist_lt_iff.mp hlt2
    calc
      Metric.infEDist y S ≤ edist y s := Metric.infEDist_le_edist_of_mem hs
      _ ≤ edist y z + edist z s := edist_triangle y z s
      _ ≤ (ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2) + (ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2) :=
        add_le_add hyz.le hzs.le
      _ = ENNReal.ofReal (δ₁ + δ₂) + ε := by
        rw [ENNReal.ofReal_add hδ₁ hδ₂]
        calc
          (ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2) + (ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2)
            = (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
              ac_rfl
          _ = ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ + ε := by rw [ENNReal.add_halves]
  obtain ⟨k₀, hk₀⟩ := hK_ne
  obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hK_open k₀ hk₀
  have hW_ne_large : ∀ {r : ℝ}, (ρ_box + 1) / ε₀ ≤ r →
      (intLatticeEmb d ⁻¹' (r • K)).Nonempty := by
    intro r hr_bound
    have hr_pos : 0 < r := lt_of_lt_of_le (div_pos (by linarith) hε₀_pos) hr_bound
    let z : Fin d → ℤ := fun i ↦ ⌊(r • k₀) i⌋
    refine ⟨z, r⁻¹ • intLatticeEmb d z, ?_, smul_inv_smul₀ hr_pos.ne' _⟩
    refine hball_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hvec : ‖intLatticeEmb d z - r • k₀‖ ≤ ρ_box := by
      rw [EuclideanSpace.norm_eq]
      have hsum_le : ∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2 ≤ (d : ℝ) := by
        calc
          ∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [PiLp.sub_apply, intLatticeEmb_apply, z, Real.norm_eq_abs]
            have hfl : (⌊(r • k₀) i⌋ : ℝ) ≤ (r • k₀) i := Int.floor_le _
            have hlt : (r • k₀) i < (⌊(r • k₀) i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have habs : |(⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            nlinarith [abs_nonneg ((⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i)]
          _ = (d : ℝ) := by simp
      have hsqrt : Real.sqrt (∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2) ≤ Real.sqrt d :=
        Real.sqrt_le_sqrt hsum_le
      linarith
    have hrew : r⁻¹ • intLatticeEmb d z - k₀ = r⁻¹ • (intLatticeEmb d z - r • k₀) := by
      rw [smul_sub, inv_smul_smul₀ hr_pos.ne']
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have : ρ_box + 1 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
    rw [inv_mul_lt_iff₀ hr_pos]
    linarith
  apply le_antisymm
  · by_cases hν : IsUniformlyLocallyBounded ν
    · rw [kahaneUpperDensityInt_def]
      refine le_of_forall_lt fun γ hγ ↦ ?_
      obtain ⟨γ', hγ_lt_γ', hγ'_lt⟩ := exists_between hγ
      refine hγ_lt_γ'.trans_le (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
        (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
      let r : ℝ := max R (max 1 ((ρ_box + 1) / ε₀))
      have hr_ge : R ≤ r := le_max_left R _
      have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans (le_max_right R _))
      let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
      have hW_fin : W.Finite := hfin_preimage r K hK_bdd
      have hW_ne : W.Nonempty := hW_ne_large ((le_max_right 1 _).trans (le_max_right R _))
      have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Fin d → ℤ)) :=
        ⟨fun C hC ↦ by
          rw [Measure.count_apply_finite C hC.finite_of_discrete]
          exact ENNReal.natCast_lt_top _⟩
      have : (Measure.count : Measure (Fin d → ℤ)).IsAddHaarMeasure := ⟨⟩
      obtain ⟨x, hx⟩ :=
        exists_vadd_measure_ge_of_lt_auud hν hW_fin.measurableSet hW_fin.isCompact.closure hγ'_lt
      have hcountW_pos : 0 < Measure.count W := by
        rw [Measure.count_apply_finite W hW_fin]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hW_fin.toFinset_nonempty.mpr hW_ne))
      have hcountW_ne_top : Measure.count W ≠ ⊤ := by
        rw [Measure.count_apply_finite W hW_fin]
        exact ENNReal.natCast_ne_top _
      refine ⟨r, hr_ge, ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl hcountW_pos.ne') (Or.inl hcountW_ne_top)]
      exact hx.trans (le_iSup (fun y : Fin d → ℤ ↦ ν (y +ᵥ W)) x)
    · dsimp [IsUniformlyLocallyBounded] at hν
      push Not at hν
      obtain ⟨M, hM_comp, hM_unb⟩ := hν
      have hM_fin : M.Finite := hM_comp.finite_of_discrete
      have hM_emb_bdd : Bornology.IsBounded (intLatticeEmb d '' M) :=
        (hM_fin.image (intLatticeEmb d)).isBounded
      obtain ⟨R_M, hM_sub⟩ := hM_emb_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let R₀ : ℝ := max R_M 1
      have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right R_M 1)
      have hM_sub_ball :
          intLatticeEmb d '' M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
        hM_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_M 1))
      have hkahane_top : kahaneUpperDensityInt K ν = ⊤ := by
        rw [kahaneUpperDensityInt_def]
        refine top_unique (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
          (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
        let r : ℝ := max R (max 1 ((R₀ + ρ_box + 2) / ε₀))
        have hr_ge : R ≤ r := le_max_left R _
        have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans (le_max_right R _))
        let z₀ : Fin d → ℤ := fun i ↦ ⌊(r • k₀) i⌋
        let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
        have hW_fin : W.Finite := hfin_preimage r K hK_bdd
        have hM_cov : ∀ x : Fin d → ℤ, x +ᵥ M ⊆ (x - z₀) +ᵥ W := by
          intro x y hy
          rcases hy with ⟨m, hm, hmy⟩
          subst hmy
          have hm_norm : ‖intLatticeEmb d m‖ ≤ R₀ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hM_sub_ball (mem_image_of_mem _ hm)
          have hvec : ‖intLatticeEmb d z₀ - r • k₀‖ ≤ ρ_box := by
            rw [EuclideanSpace.norm_eq]
            have hsum_le : ∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2 ≤ (d : ℝ) := by
              calc
                ∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [PiLp.sub_apply, intLatticeEmb_apply, z₀, Real.norm_eq_abs]
                  have hfl : (⌊(r • k₀) i⌋ : ℝ) ≤ (r • k₀) i := Int.floor_le _
                  have hlt : (r • k₀) i < (⌊(r • k₀) i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
                  have habs : |(⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith
                  nlinarith [abs_nonneg ((⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i)]
                _ = (d : ℝ) := by simp
            have hsqrt : Real.sqrt (∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2) ≤
                Real.sqrt d := Real.sqrt_le_sqrt hsum_le
            linarith
          have hz_m_mem : z₀ + m ∈ W := by
            refine ⟨r⁻¹ • intLatticeEmb d (z₀ + m), hball_sub ?_, smul_inv_smul₀ hr_pos.ne' _⟩
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : r⁻¹ • intLatticeEmb d (z₀ + m) - k₀ =
                r⁻¹ • ((intLatticeEmb d z₀ - r • k₀) + intLatticeEmb d m) := by
              ext i
              simp [intLatticeEmb_apply]
              field_simp [hr_pos.ne']
              ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
            have hnorm_sum : ‖(intLatticeEmb d z₀ - r • k₀) + intLatticeEmb d m‖ ≤ ρ_box + R₀ :=
              (norm_add_le _ _).trans (add_le_add hvec hm_norm)
            have hr_bound : (R₀ + ρ_box + 2) / ε₀ ≤ r :=
              (le_max_right 1 _).trans (le_max_right R _)
            have : R₀ + ρ_box + 2 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
            rw [inv_mul_lt_iff₀ hr_pos]
            nlinarith [inv_pos.mpr hr_pos]
          refine ⟨z₀ + m, hz_m_mem, ?_⟩
          simp only [vadd_eq_add]
          abel
        have hsup_top : (⨆ y : Fin d → ℤ, ν (y +ᵥ W)) = ⊤ := by
          refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
          obtain ⟨x, hx⟩ := hM_unb (⌈(c : ℝ)⌉₊)
          have hc_le : (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := by
            exact_mod_cast Nat.le_ceil (c : ℝ)
          calc
            (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := hc_le
            _ ≤ ν (x +ᵥ M) := hx.le
            _ ≤ ν ((x - z₀) +ᵥ W) := measure_mono (hM_cov x)
            _ ≤ ⨆ y : Fin d → ℤ, ν (y +ᵥ W) :=
              le_iSup (fun y : Fin d → ℤ ↦ ν (y +ᵥ W)) (x - z₀)
        have hcount_ne_top : Measure.count W ≠ ⊤ := by
          rw [Measure.count_apply_finite W hW_fin]
          exact ENNReal.natCast_ne_top _
        refine ⟨r, hr_ge, ?_⟩
        rw [hsup_top, ENNReal.top_div_of_ne_top hcount_ne_top]
      rw [hkahane_top]
      exact le_top
  · refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ ?_
    refine le_of_forall_lt fun τ hτ ↦ ?_
    obtain ⟨τ', hτ_lt_τ', hτ'_lt⟩ := exists_between hτ
    have hτ_ne_top : τ ≠ ⊤ := (hτ_lt_τ'.trans_le le_top).ne
    have hτ'_ne_top : τ' ≠ ⊤ := (hτ'_lt.trans_le le_top).ne
    have hτ_lt_real : τ.toReal < τ'.toReal :=
      (ENNReal.toReal_lt_toReal hτ_ne_top hτ'_ne_top).mpr hτ_lt_τ'
    have hC_fin : C.Finite := hC.finite_of_discrete
    obtain ⟨R_C, hC_sub⟩ := (hC_fin.image (intLatticeEmb d)).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin d))
    let a : ℝ := max R_C 1
    have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_right R_C 1)
    have hC_sub_ball : intLatticeEmb d '' C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a :=
      hC_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_C 1))
    let η : ℝ := if τ' = 0 then 1 else ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1))
    have hη_pos : 0 < η := by
      dsimp [η]
      split_ifs
      · exact zero_lt_one
      · exact div_pos (by linarith) (by linarith [ENNReal.toReal_nonneg (a := τ)])
    obtain ⟨δ, hδ_pos, hcth_vol⟩ := exists_cthickening_volume_le hK_bdd (η := η / 4) (by linarith)
    let η_in : ℝ := η / (4 * (1 + η))
    have hη_in_pos : 0 < η_in := by positivity
    have hη_in_lt_one : η_in < 1 := by
      dsimp [η_in]
      rw [div_lt_one (by positivity)]
      linarith
    have hlim_in := hinner_vol_tendsto ρ_box hρ_box_pos
    rw [hK_vol] at hlim_in
    have hnhds_in : Ioi (ENNReal.ofReal (1 - η_in)) ∈ 𝓝 (1 : ℝ≥0∞) :=
      Ioi_mem_nhds (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith))
    obtain ⟨n₀, hn₀⟩ := (hlim_in.eventually hnhds_in).exists
    let R_min : ℝ := max 1 (max ((n₀ : ℝ) + 1) (max ((ρ_box + 1) / ε₀) ((ρ_box + a) / δ)))
    have hev_r : ∀ᶠ r : ℝ in atTop, R_min ≤ r := eventually_ge_atTop R_min
    have hfreq : ∃ᶠ r : ℝ in atTop,
        τ' < (⨆ x : Fin d → ℤ, ν (x +ᵥ (intLatticeEmb d ⁻¹' (r • K)))) /
          Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
      rw [kahaneUpperDensityInt_def] at hτ'_lt
      exact frequently_lt_of_lt_limsup (by isBoundedDefault) hτ'_lt
    obtain ⟨r, hsup_gt, hr_ge⟩ := (hfreq.and_eventually hev_r).exists
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans hr_ge)
    let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
    have hW_fin : W.Finite := hfin_preimage r K hK_bdd
    have hW_ne : W.Nonempty := hW_ne_large (by
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hr_ge))))
    have hcountW_pos : 0 < Measure.count W := by
      rw [Measure.count_apply_finite W hW_fin]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hW_fin.toFinset_nonempty.mpr hW_ne))
    have hcountW_ne_top : Measure.count W ≠ ⊤ := by
      rw [Measure.count_apply_finite W hW_fin]
      exact ENNReal.natCast_ne_top _
    obtain ⟨x, hx_gt⟩ := lt_iSup_iff.mp (by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hcountW_pos.ne') (Or.inl hcountW_ne_top)] at hsup_gt
      exact hsup_gt)
    let V : Set (Fin d → ℤ) := x +ᵥ W
    have hV_fin : V.Finite := hW_fin.vadd_set
    have hV_ne : V.Nonempty := hW_ne.vadd_set
    have hV_pre : IsPrecompactOpen V :=
      ⟨isOpen_discrete V, hV_ne, by rw [hV_fin.isClosed.closure_eq]; exact hV_fin.isCompact⟩
    have hCW_sub : C + W ⊆ intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K) := by
      rintro _ ⟨c, hc, w, hw, rfl⟩
      rcases hw with ⟨k, hk, hwk⟩
      have hc_norm : ‖intLatticeEmb d c‖ ≤ a := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub_ball (mem_image_of_mem _ hc)
      refine ⟨k + r⁻¹ • intLatticeEmb d c, ?_, ?_⟩
      · refine Metric.mem_cthickening_of_dist_le _ k (a / r) K hk ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        calc
          r⁻¹ * ‖intLatticeEmb d c‖ ≤ r⁻¹ * a :=
            mul_le_mul_of_nonneg_left hc_norm (inv_pos.mpr hr_pos).le
          _ = a / r := by ring
      · change r • (k + r⁻¹ • intLatticeEmb d c) = intLatticeEmb d (c + w)
        dsimp only at hwk
        rw [smul_add, smul_inv_smul₀ hr_pos.ne', hwk, map_add, add_comm]
    have hCW_fin : (C + W).Finite := hC_fin.add hW_fin
    have hcth_fin : (intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K)).Finite :=
      hfin_preimage r _ hK_bdd.cthickening
    have hCW_card_le : ((C + W).ncard : ℝ) ≤ r ^ d * (1 + η / 4) := by
      have hncard_mono : (C + W).ncard ≤
          (intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K)).ncard :=
        ncard_le_ncard hCW_sub hcth_fin
      have h1 :=
        (Nat.cast_le.mpr hncard_mono).trans (hcount_le_cth r _ hr_pos hK_bdd.cthickening hcth_fin)
      have hcth_sub : Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K) ⊆
          Metric.cthickening δ K := by
        refine (hcth_trans (ρ_box / r) (a / r) K (div_nonneg hρ_box_pos.le hr_pos.le)
          (div_nonneg ha_pos.le hr_pos.le)).trans (Metric.cthickening_mono ?_ K)
        have hr_bound : (ρ_box + a) / δ ≤ r :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hr_ge))
        have hmul : ρ_box + a ≤ r * δ := (div_le_iff₀ hδ_pos).mp hr_bound
        rw [← add_div, div_le_iff₀ hr_pos]
        linarith
      have hrhs_lt_top : volume (closure K) + ENNReal.ofReal (η / 4) ≠ ⊤ :=
        (ENNReal.add_lt_top.mpr ⟨by simp [hKc_vol], ENNReal.ofReal_lt_top⟩).ne
      have hvol_real :
          (volume (Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K))).toReal ≤
            1 + η / 4 := by
        have h1_vol : volume (Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K)) ≤
            volume (Metric.cthickening δ K) := measure_mono (μ := volume) hcth_sub
        have hm := ENNReal.toReal_mono hrhs_lt_top (h1_vol.trans hcth_vol)
        rwa [hKc_vol, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)] at hm
      exact h1.trans (mul_le_mul_of_nonneg_left hvol_real (pow_nonneg hr_pos.le d))
    have hW_card_ge : r ^ d * (1 - η_in) ≤ (W.ncard : ℝ) := by
      have hr_n0 : (n₀ : ℝ) + 1 ≤ r :=
        (le_max_left _ _).trans ((le_max_right 1 _).trans hr_ge)
      have hsub_in : {y ∈ K | Metric.closedBall y (ρ_box / ((n₀ : ℝ) + 1)) ⊆ K} ⊆
          {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K} := by
        intro y hy
        refine ⟨hy.1, Subset.trans ?_ hy.2⟩
        exact Metric.closedBall_subset_closedBall
          (div_le_div_of_nonneg_left hρ_box_pos.le (by positivity) hr_n0)
      have hvol_ge := (hn₀.le.trans (measure_mono hsub_in)).trans (hcount_ge_inner r hr_pos)
      have hcount_eq : Measure.count W = (W.ncard : ℝ≥0∞) := by
        rw [Measure.count_apply_finite W hW_fin, ncard_eq_toFinset_card W hW_fin]
      rw [hcount_eq] at hvol_ge
      have hrhs_ne_top : ENNReal.ofReal (r⁻¹ ^ d) * (W.ncard : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
      have hreal := ENNReal.toReal_mono hrhs_ne_top hvol_ge
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (inv_pos.mpr hr_pos).le d),
        ENNReal.toReal_natCast, inv_pow] at hreal
      have hrpow_pos : 0 < r ^ d := pow_pos hr_pos d
      rw [inv_mul_eq_div, le_div_iff₀ hrpow_pos] at hreal
      linarith
    have hratio_le : ((C + W).ncard : ℝ) ≤ (1 + η) * (W.ncard : ℝ) := by
      have h3 : 1 + η / 4 ≤ (1 - η_in) * (1 + η) := by
        have : η_in * (1 + η) = η / 4 := by
          dsimp [η_in]
          field_simp
        linarith
      calc
        ((C + W).ncard : ℝ) ≤ r ^ d * (1 + η / 4) := hCW_card_le
        _ ≤ r ^ d * ((1 - η_in) * (1 + η)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hr_pos.le d)
        _ = (r ^ d * (1 - η_in)) * (1 + η) := by ring
        _ ≤ (W.ncard : ℝ) * (1 + η) := mul_le_mul_of_nonneg_right hW_card_ge (by linarith)
        _ = (1 + η) * (W.ncard : ℝ) := mul_comm _ _
    have hCV_count_le :
        Measure.count (C + V) ≤ (1 + ENNReal.ofReal η) * Measure.count W := by
      have hshift : C + V = x +ᵥ (C + W) := by
        rw [add_comm C V, vadd_add_assoc, add_comm W C]
      have hcount_CV : Measure.count (C + V) = ((C + W).ncard : ℝ≥0∞) := by
        rw [hshift, measure_vadd, Measure.count_apply_finite _ hCW_fin,
          ncard_eq_toFinset_card _ hCW_fin]
      have hcount_W : Measure.count W = (W.ncard : ℝ≥0∞) := by
        rw [Measure.count_apply_finite W hW_fin, ncard_eq_toFinset_card W hW_fin]
      rw [hcount_CV, hcount_W]
      have h1 : (1 + ENNReal.ofReal η) * (W.ncard : ℝ≥0∞) =
          ENNReal.ofReal ((1 + η) * (W.ncard : ℝ)) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hη_pos.le,
          ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      rw [h1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hratio_le
    have hprod_gt : τ * Measure.count (C + V) < ν V := by
      have h1 : τ * (1 + ENNReal.ofReal η) ≤ τ' := by
        rw [← ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top hτ_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
          hτ'_ne_top]
        rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal hη_pos.le]
        dsimp [η]
        split_ifs with hτ'0
        · exfalso
          rw [hτ'0] at hτ_lt_τ'
          exact not_lt_zero hτ_lt_τ'
        · have hnonneg : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
          have hpos_den : 0 < 2 * τ.toReal + 1 := by linarith
          have hle_half : τ.toReal * ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1)) ≤
              (τ'.toReal - τ.toReal) / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos_den zero_lt_two]
            nlinarith
          linarith
      calc
        τ * Measure.count (C + V) ≤ τ * ((1 + ENNReal.ofReal η) * Measure.count W) :=
          mul_le_mul_of_nonneg_left hCV_count_le zero_le
        _ = (τ * (1 + ENNReal.ofReal η)) * Measure.count W := by ring
        _ ≤ τ' * Measure.count W := mul_le_mul_of_nonneg_right h1 zero_le
        _ < ν (x +ᵥ W) := hx_gt
        _ = ν V := rfl
    have hquot : τ < ν V / Measure.count (C + V) := by
      have hCV_ne_zero : Measure.count (C + V) ≠ 0 := by
        have hCV_ne : (C + V).Nonempty := hCne.add hV_ne
        rw [Measure.count_apply_finite _ (hC_fin.add hV_fin)]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
          ((hC_fin.add hV_fin).toFinset_nonempty.mpr hCV_ne)).ne'
      have hCV_ne_top : Measure.count (C + V) ≠ ⊤ := by
        rw [Measure.count_apply_finite _ (hC_fin.add hV_fin)]
        exact ENNReal.natCast_ne_top _
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hCV_ne_zero) (Or.inl hCV_ne_top)]
      exact hprod_gt
    exact hquot.trans_le
      (le_iSup_of_le V
        (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / Measure.count (C + V)) hV_pre))

end EuclideanAndLatticeEquivalence

end Papers.arxiv_2309_06088
