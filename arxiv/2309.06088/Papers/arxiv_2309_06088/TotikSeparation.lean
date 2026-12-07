module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Group.Measure
public import Papers.arxiv_2309_06088.Defs

/-!
# Totik's Separation of $\overline{\Delta}$ and $\overline{D}$ on Non-Discrete LCA Groups

This module formalizes **Totik's separation theorem** (Proposition 3, `prop:DeltalargerthanD`,
Section 6 of Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
`arXiv:2309.06088v2`): for every non-discrete locally compact Abelian Hausdorff group $G$, the Dirac
probability measure $\delta_0$ satisfies $\overline{\Delta}(\delta_0) = \infty$ while
$\overline{D}(\delta_0) < \infty$, hence there exists a probability measure $\nu$ on $G$ with
$\overline{\Delta}(\nu) > \overline{D}(\nu)$.

## Main declarations

- `Papers.arxiv_2309_06088.finAuud_dirac_zero_eq_top`
- `Papers.arxiv_2309_06088.auud_dirac_zero_lt_top`
- `Papers.arxiv_2309_06088.exists_isProbabilityMeasure_auud_lt_finAuud`
- `Papers.arxiv_2309_06088.auud_dirac_zero_lt_finAuud_real`
-/

public section

namespace Papers.arxiv_2309_06088

open Filter Set MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

/-! ### Totik's Separation of $\overline{\Delta}$ and $\overline{D}$ on Non-Discrete Groups -/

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

/-- **Totik's separation proposition** (`Proposition 3`, `prop:DeltalargerthanD`): if $G$ is a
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

end Papers.arxiv_2309_06088
