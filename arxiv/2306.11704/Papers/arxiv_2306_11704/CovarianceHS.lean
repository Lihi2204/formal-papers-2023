module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.WeightedKRR
public import Papers.arxiv_2306_11704.Embeddings
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Bases

/-!
# Hilbert--Schmidt Covariance Operators, Bochner Norm Bounds, and Centered Decompositions

Formalization of Section 5.1 of *Causal survival embeddings: non-parametric counterfactual
inference under censoring* (`arXiv:2306.11704v1`, `Chapter1.tex` lines 598--639 and 957--967)
under standard Lean axioms:

- Rank-one Hilbert--Schmidt operators `rankOneOp G H u v`, Hilbert--Schmidt norm `‖u‖ * ‖v‖`, and
  `ℓ²(ι, H)` column representation `rankOneColumn`.
- Bochner integral Hilbert--Schmidt triangle inequality (`hilbertSchmidtNorm_integral_le`) and
  specialization to population cross-covariance operators `covOp`.
- Centered covariance operators (`centeredCovOp`, `empCenteredCovOpTX`), exact centering splits,
  centered `lem:ineq`, repaired uncentered `lem:ineq` (Erratum 6a), empirical centering identity
  (`emp_centering_split`), and operator-norm domination.

## Main declarations

- `Papers.arxiv_2306_11704.rankOneOp`, `hilbertSchmidtEnergy_rankOneOp`,
  `hilbertSchmidtNorm_rankOneOp`, `rankOneColumn`, `columnOperator_rankOneColumn`
- `Papers.arxiv_2306_11704.hilbertSchmidtEnergy_integral_ne_top`,
  `Papers.arxiv_2306_11704.hilbertSchmidtNorm_integral_le`,
  `Papers.arxiv_2306_11704.hilbertSchmidtNorm_covOp_le`
- `Papers.arxiv_2306_11704.centeredCovOp`, `empCenteredCovOpTX`,
  `covOp_eq_centeredCovOp_add_rankOneOp`, `empCenteredCovOpTX_eq`,
  `hilbertSchmidtNorm_empCenteredCovOpTX_sub_centeredCovOp_le`,
  `hilbertSchmidtNorm_empCovOpTX_sub_covOp_le`, `emp_centering_split`,
  `norm_empCovOpTX_sub_covOp_le_hilbertSchmidtNorm`, `norm_empCovOpXX_sub_covOpSelf_le`

## Source correspondence

- `Chapter1.tex` L598: `norm_empCovOpTX_sub_covOp_le_hilbertSchmidtNorm`
- `Chapter1.tex` L600--606: `centeredCovOp`, `empCenteredCovOpTX`,
  `covOp_eq_centeredCovOp_add_rankOneOp`, `empCenteredCovOpTX_eq`
- `Chapter1.tex` L617--624, L957--967:
  `hilbertSchmidtNorm_empCenteredCovOpTX_sub_centeredCovOp_le`,
  `hilbertSchmidtNorm_empCovOpTX_sub_covOp_le`
- `Chapter1.tex` L629--632: `emp_centering_split`

## Formalization Notes

- `Chapter1.tex` L604, L619 (`Lemma 4` / `Lemma 5`, `AsymptoticsErrata.lean`): uncentered
  `𝒞̂*_{TX} - 𝒞_{TX}` requires mean-shift terms unless `μ_{X⁰} = 0` and `μ_{T⁰} = 0`.
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Rank-One Operators, Hilbert--Schmidt Norm, and `ℓ²` Columns -/

section RankOneOps

variable (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one continuous linear operator `f ↦ ⟪u, f⟫ • v` from `G` to `H`. -/
noncomputable def rankOneOp (u : G) (v : H) : G →L[ℝ] H := (innerSL ℝ u).smulRight v

/-- Definitional equality for `rankOneOp`. -/
theorem rankOneOp_def (u : G) (v : H) :
    rankOneOp G H u v = (innerSL ℝ u).smulRight v := by rfl

@[simp, grind =]
theorem rankOneOp_apply (u : G) (v : H) (f : G) :
    rankOneOp G H u v f = ⟪u, f⟫_ℝ • v := by rfl

variable {G H}

@[simp] theorem rankOneOp_zero_left (v : H) : rankOneOp G H 0 v = 0 := by ext f; simp
@[simp] theorem rankOneOp_zero_right (u : G) : rankOneOp G H u 0 = 0 := by ext f; simp

theorem rankOneOp_add_left (u₁ u₂ : G) (v : H) :
    rankOneOp G H (u₁ + u₂) v = rankOneOp G H u₁ v + rankOneOp G H u₂ v := by
  ext f; simp [inner_add_left, add_smul]

theorem rankOneOp_sub_left (u₁ u₂ : G) (v : H) :
    rankOneOp G H (u₁ - u₂) v = rankOneOp G H u₁ v - rankOneOp G H u₂ v := by
  ext f; simp [inner_sub_left, sub_smul]

theorem rankOneOp_smul_left (c : ℝ) (u : G) (v : H) :
    rankOneOp G H (c • u) v = c • rankOneOp G H u v := by
  ext f; simp [real_inner_smul_left, smul_smul]

theorem rankOneOp_add_right (u : G) (v₁ v₂ : H) :
    rankOneOp G H u (v₁ + v₂) = rankOneOp G H u v₁ + rankOneOp G H u v₂ := by
  ext f; simp [smul_add]

theorem rankOneOp_sub_right (u : G) (v₁ v₂ : H) :
    rankOneOp G H u (v₁ - v₂) = rankOneOp G H u v₁ - rankOneOp G H u v₂ := by
  ext f; simp [smul_sub]

theorem rankOneOp_smul_right (u : G) (c : ℝ) (v : H) :
    rankOneOp G H u (c • v) = c • rankOneOp G H u v := by
  ext f; rw [rankOneOp_apply, smul_apply, rankOneOp_apply, smul_comm]

theorem norm_rankOneOp (u : G) (v : H) : ‖rankOneOp G H u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [rankOneOp_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪u, f⟫_ℝ| * ‖v‖ ≤ (‖u‖ * ‖f‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u f) (norm_nonneg _)
      _ = (‖u‖ * ‖v‖) * ‖f‖ := by ring
  · by_cases hu : u = 0
    · simp [hu]
    · have hbound := ContinuousLinearMap.le_opNorm (rankOneOp G H u v) u
      rw [rankOneOp_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖u‖), sq, mul_assoc, mul_comm ‖u‖ ‖v‖, ← mul_assoc] at hbound
      exact le_of_mul_le_mul_right hbound (norm_pos_iff.mpr hu)

/-- Reproducing rank-one identity `l(·, t) ∘ ev_x = rankOneOp G H (k(·, x)) (l(·, t))`. -/
theorem kerFun_comp_eval_eq_rankOneOp {𝒳 𝒯 : Type*} [CompleteSpace G] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ] (x : 𝒳) (t : 𝒯) :
    (RKHS.kerFun H t).comp (RKHS.eval G x) =
      rankOneOp G H (RKHS.kerFun G x 1) (RKHS.kerFun H t 1) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, RKHS.eval_apply, rankOneOp_apply]
  have h1 : ⟪RKHS.kerFun G x 1, f⟫_ℝ = f x := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [h1]; simpa using (RKHS.kerFun H t).map_smul (f x) (1 : ℝ)

/-- Exact Hilbert--Schmidt energy of a rank-one operator `rankOneOp G H u v`. -/
theorem hilbertSchmidtEnergy_rankOneOp {ι : Type*} (b : HilbertBasis ι ℝ G) (u : G) (v : H) :
    (rankOneOp G H u v).hilbertSchmidtEnergy b = ‖u‖ₑ ^ 2 * ‖v‖ₑ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm : ∀ i : ι, ‖rankOneOp G H u v (b i)‖ₑ ^ 2 = ‖⟪b i, u⟫_ℝ‖ₑ ^ 2 * ‖v‖ₑ ^ 2 :=
    fun i ↦ by rw [rankOneOp_apply, real_inner_comm, eNorm_smul, mul_pow]
  simp_rw [hterm, ENNReal.tsum_mul_right, b.tsum_enorm_sq_inner]

theorem hilbertSchmidtEnergy_rankOneOp_ne_top {ι : Type*} (b : HilbertBasis ι ℝ G)
    (u : G) (v : H) : (rankOneOp G H u v).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [hilbertSchmidtEnergy_rankOneOp]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)

/-- Exact Hilbert--Schmidt norm `(rankOneOp G H u v).hilbertSchmidtNorm = ‖u‖ * ‖v‖`. -/
theorem hilbertSchmidtNorm_rankOneOp [CompleteSpace G] (u : G) (v : H) :
    (rankOneOp G H u v).hilbertSchmidtNorm = ‖u‖ * ‖v‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ G
  rw [(rankOneOp G H u v).hilbertSchmidtNorm_eq_sqrt b, hilbertSchmidtEnergy_rankOneOp,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm, toReal_eNorm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]

/-- `ℓ²(ι, H)` column family representing `rankOneOp G H u v` with respect to `b`. -/
noncomputable def rankOneColumn {ι : Type*} (b : HilbertBasis ι ℝ G) (u : G) (v : H) :
    lp (fun _ : ι ↦ H) 2 :=
  ⟨fun i ↦ ⟪b i, u⟫_ℝ • v,
    show Memℓp (fun i ↦ ⟪b i, u⟫_ℝ • v) 2 from
      (memℓp_gen_iff (by norm_num)).2 <| by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        simpa [Real.norm_eq_abs] using (b.summable_norm_sq_inner u).mul_right (‖v‖ ^ 2)⟩

/-- Definitional equality for `rankOneColumn`. -/
theorem rankOneColumn_def {ι : Type*} (b : HilbertBasis ι ℝ G) (u : G) (v : H) :
    (rankOneColumn b u v : ι → H) = fun i ↦ ⟪b i, u⟫_ℝ • v := by rfl

@[simp, grind =]
theorem rankOneColumn_apply {ι : Type*} (b : HilbertBasis ι ℝ G) (u : G) (v : H) (i : ι) :
    rankOneColumn b u v i = ⟪b i, u⟫_ℝ • v := by rfl

/-- Column identity `b.columnOperator (rankOneColumn b u v) = rankOneOp G H u v`. -/
theorem columnOperator_rankOneColumn {ι : Type*} [CompleteSpace H] (b : HilbertBasis ι ℝ G)
    (u : G) (v : H) : b.columnOperator (rankOneColumn b u v) = rankOneOp G H u v := by
  rw [b.columnOperator_eq_iff]; intro i
  rw [rankOneColumn_apply, rankOneOp_apply, real_inner_comm]

/-- Norm identity `‖rankOneColumn b u v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_rankOneColumn {ι : Type*} [CompleteSpace G] [CompleteSpace H]
    (b : HilbertBasis ι ℝ G) (u : G) (v : H) : ‖rankOneColumn b u v‖ = ‖u‖ * ‖v‖ := by
  rw [← b.hilbertSchmidtNorm_columnOperator (rankOneColumn b u v),
    columnOperator_rankOneColumn, hilbertSchmidtNorm_rankOneOp]

/-- Compatibility of `rankOneColumn` and `b.columnOperator` with weighted finite sums. -/
theorem columnOperator_sum_rankOneColumn {ι κ : Type*} [CompleteSpace H]
    (b : HilbertBasis ι ℝ G) (s : Finset κ) (w : κ → ℝ) (u : κ → G) (v : κ → H) :
    b.columnOperator (∑ k ∈ s, w k • rankOneColumn b (u k) (v k)) =
      ∑ k ∈ s, w k • rankOneOp G H (u k) (v k) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, columnOperator_rankOneColumn]

end RankOneOps

private noncomputable def rankOneBilinCLM (G H : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    G →L[ℝ] H →L[ℝ] (G →L[ℝ] H) :=
  (ContinuousLinearMap.smulRightL ℝ G H).comp (innerSL ℝ)

/-! ### Bochner Integral Hilbert--Schmidt Norm Triangle Inequality -/

section BochnerHS

variable {α G H ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma integrable_of_hilbertSchmidtNorm {T : α → G →L[ℝ] H}
    (hmeas : AEStronglyMeasurable T μ) (b : HilbertBasis ι ℝ G)
    (hfin : ∀ᵐ a ∂μ, (T a).hilbertSchmidtEnergy b ≠ ⊤)
    (hint : Integrable (fun a ↦ (T a).hilbertSchmidtNorm) μ) :
    Integrable T μ := by
  refine hint.mono' hmeas ?_
  filter_upwards [hfin] with a ha
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm (T a) b ha

omit [CompleteSpace G] [CompleteSpace H] in
private lemma exists_countable_column_support {T₀ : α → G →L[ℝ] H}
    (hT₀ : StronglyMeasurable T₀) (b : HilbertBasis ι ℝ G)
    {s : Set α} (hs : ∀ a ∈ s, (T₀ a).hilbertSchmidtEnergy b ≠ ⊤) :
    ∃ I₀ : Set ι, I₀.Countable ∧ ∀ a ∈ s, ∀ i ∉ I₀, T₀ a (b i) = 0 := by
  have : TopologicalSpace.SeparableSpace (T₀ '' s) :=
    (hT₀.isSeparable_range.mono (Set.image_subset_range _ _)).separableSpace
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset (T₀ '' s)
  let I₀ : Set ι := ⋃ A ∈ D, {i : ι | A (b i) ≠ 0}
  have hI₀_cnt : I₀.Countable := hD_cnt.biUnion fun A hA ↦ by
    obtain ⟨a, ha, rfl⟩ := hD_sub hA
    have hsum := ((T₀ a).hilbertSchmidtEnergy_ne_top_iff_summable b).mp (hs a ha)
    rw [show {i : ι | T₀ a (b i) ≠ 0} = Function.support (fun i ↦ ‖T₀ a (b i)‖ ^ 2) by
      ext i; simp [Function.mem_support]]
    exact hsum.countable_support
  refine ⟨I₀, hI₀_cnt, fun a ha i hi ↦ ?_⟩
  have hclosed : IsClosed {A : G →L[ℝ] H | A (b i) = 0} :=
    isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ H (b i)).continuous
  have hD_in : D ⊆ {A : G →L[ℝ] H | A (b i) = 0} := fun A hA ↦ by
    by_contra hne; exact hi (Set.mem_biUnion hA hne)
  exact hclosed.closure_subset_iff.mpr hD_in (hD_dense ⟨a, ha, rfl⟩)

omit [CompleteSpace G] in
private lemma exists_columnRep_ae {T : α → G →L[ℝ] H}
    (hmeas : AEStronglyMeasurable T μ) (b : HilbertBasis ι ℝ G)
    (hfin : ∀ᵐ a ∂μ, (T a).hilbertSchmidtEnergy b ≠ ⊤) :
    ∃ f : α → lp (fun _ : ι ↦ H) 2,
      AEStronglyMeasurable f μ ∧ ∀ᵐ a ∂μ, b.columnOperator (f a) = T a := by
  classical
  let T₀ := hmeas.mk T
  let s : Set α := {a | T a = T₀ a ∧ (T a).hilbertSchmidtEnergy b ≠ ⊤}
  have hs_ae : ∀ᵐ a ∂μ, a ∈ s := hmeas.ae_eq_mk.and hfin
  have hs_fin : ∀ a ∈ s, (T₀ a).hilbertSchmidtEnergy b ≠ ⊤ := fun a ha ↦ ha.1 ▸ ha.2
  obtain ⟨I₀, hI₀_cnt, hI₀_zero⟩ :=
    exists_countable_column_support hmeas.stronglyMeasurable_mk b hs_fin
  let f : α → lp (fun _ : ι ↦ H) 2 := fun a ↦
    if h : (T₀ a).hilbertSchmidtEnergy b ≠ ⊤ then
      ⟨fun i ↦ T₀ a (b i), ((T₀ a).hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp h⟩
    else 0
  have hf_eq : ∀ᵐ a ∂μ, b.columnOperator (f a) = T a := hs_ae.mono fun a ha ↦ by
    have hfin' := hs_fin a ha
    have hf_val : f a = ⟨fun i ↦ T₀ a (b i),
        ((T₀ a).hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hfin'⟩ := by simp [f, hfin']
    rw [hf_val, b.columnOperator_mk, ← ha.1]
  rcases I₀.eq_empty_or_nonempty with rfl | hI₀_ne
  · have hf0 : f =ᵐ[μ] 0 := hs_ae.mono fun a ha ↦ by
      ext i
      rw [show f a i = T₀ a (b i) by simp [f, hs_fin a ha],
        hI₀_zero a ha i (Set.notMem_empty i), Pi.zero_apply, lp.coeFn_zero, Pi.zero_apply]
    exact ⟨f, aestronglyMeasurable_const.congr hf0.symm, hf_eq⟩
  · have : Countable I₀ := hI₀_cnt.to_subtype
    have : Nonempty I₀ := hI₀_ne.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat I₀
    let S : ℕ → Finset ι := fun n ↦ (Finset.range n).image fun k ↦ (e k).1
    let fn : ℕ → α → lp (fun _ : ι ↦ H) 2 := fun n a ↦ ∑ i ∈ S n, lp.single 2 i (T₀ a (b i))
    have hfn_meas : ∀ n, StronglyMeasurable (fn n) := fun n ↦ by
      rw [show fn n = ∑ i ∈ S n, fun a ↦ lp.single (E := fun _ : ι ↦ H) 2 i (T₀ a (b i)) from
        funext fun a ↦ by simp [fn, Finset.sum_apply]]
      refine Finset.stronglyMeasurable_sum (S n) fun i _ ↦ ?_
      have hcont : Continuous fun v : H ↦ lp.single (E := fun _ : ι ↦ H) 2 i v :=
        Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε, hε, fun {w} hw ↦ by
          rw [dist_eq_norm, ← lp.single_sub, lp.norm_single (by norm_num)]
          simpa [dist_eq_norm] using hw⟩
      exact hcont.comp_stronglyMeasurable
        ((ContinuousLinearMap.apply ℝ H (b i)).continuous.comp_stronglyMeasurable
          hmeas.stronglyMeasurable_mk)
    have hf_lim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ fn n a) atTop (𝓝 (f a)) := hs_ae.mono fun a ha ↦ by
      have hsum := Metric.tendsto_nhds.mp (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (f a))
      have hfa : ∀ i : ι, f a i = T₀ a (b i) := fun i ↦ by simp [f, hs_fin a ha]
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨F₀, hF₀⟩ := eventually_atTop.mp (hsum ε hε)
      let G₀ : Finset ι := F₀.filter (fun i ↦ i ∈ I₀)
      have hG₀_sub : ∀ i ∈ G₀, ∃ k : ℕ, (e k).1 = i := fun i hi ↦ by
        obtain ⟨k, hk⟩ := he ⟨i, (Finset.mem_filter.mp hi).2⟩
        exact ⟨k, congrArg Subtype.val hk⟩
      choose idx hidx using fun i : G₀ ↦ hG₀_sub i.1 i.2
      refine eventually_atTop.mpr ⟨G₀.attach.sup (fun i ↦ idx i + 1), fun n hn ↦ ?_⟩
      have hF'_sum : ∑ i ∈ S n ∪ F₀, lp.single (E := fun _ : ι ↦ H) 2 i (f a i) = fn n a := by
        rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := S n) (s₂ := F₀))]
        have hzero : ∑ i ∈ (S n ∪ F₀) \ S n, lp.single (E := fun _ : ι ↦ H) 2 i (f a i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_sdiff] at hi
          have hiF₀ := (Finset.mem_union.mp hi.1).resolve_left hi.2
          have hiI₀ : i ∉ I₀ := fun memI₀ ↦ hi.2 <| Finset.mem_image.mpr
            ⟨idx ⟨i, Finset.mem_filter.mpr ⟨hiF₀, memI₀⟩⟩, Finset.mem_range.mpr (lt_of_lt_of_le
              (Nat.lt_succ_of_le (le_refl _)) ((Finset.le_sup (f := fun j : G₀ ↦ idx j + 1)
                (Finset.mem_attach G₀ ⟨i, Finset.mem_filter.mpr ⟨hiF₀, memI₀⟩⟩)).trans hn)),
              hidx ⟨i, Finset.mem_filter.mpr ⟨hiF₀, memI₀⟩⟩⟩
          rw [hfa i, hI₀_zero a ha i hiI₀, lp.single_zero]
        rw [hzero, zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hfa i]
      rw [← hF'_sum]; exact hF₀ (S n ∪ F₀) Finset.subset_union_right
    exact ⟨f, aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hfn_meas n).aestronglyMeasurable)
      hf_lim, hf_eq⟩

private lemma columnRep_integral_eq {T : α → G →L[ℝ] H}
    (hmeas : AEStronglyMeasurable T μ) (b : HilbertBasis ι ℝ G)
    (hfin : ∀ᵐ a ∂μ, (T a).hilbertSchmidtEnergy b ≠ ⊤)
    (hint : Integrable (fun a ↦ (T a).hilbertSchmidtNorm) μ) :
    ∃ f : α → lp (fun _ : ι ↦ H) 2, Integrable f μ ∧
      ∫ a, T a ∂μ = b.columnOperator (∫ a, f a ∂μ) ∧
      ∀ᵐ a ∂μ, ‖f a‖ = (T a).hilbertSchmidtNorm := by
  obtain ⟨f, hf_meas, hf_eq⟩ := exists_columnRep_ae hmeas b hfin
  have hnorm : ∀ᵐ a ∂μ, ‖f a‖ = (T a).hilbertSchmidtNorm := hf_eq.mono fun a ha ↦ by
    rw [← b.hilbertSchmidtNorm_columnOperator (f a), ha]
  have hf_int : Integrable f μ := hint.mono' hf_meas (hnorm.mono fun _ h ↦ h.le)
  have heq : ∫ a, T a ∂μ = b.columnOperator (∫ a, f a ∂μ) := by
    rw [← (b.columnOperator).integral_comp_comm hf_int]
    exact integral_congr_ae (hf_eq.mono fun _ h ↦ h.symm)
  exact ⟨f, hf_int, heq, hnorm⟩

/-- The Bochner integral of operators with integrable Hilbert--Schmidt norm has finite
Hilbert--Schmidt energy. -/
theorem hilbertSchmidtEnergy_integral_ne_top {T : α → G →L[ℝ] H}
    (hmeas : AEStronglyMeasurable T μ) (b : HilbertBasis ι ℝ G)
    (hfin : ∀ᵐ a ∂μ, (T a).hilbertSchmidtEnergy b ≠ ⊤)
    (hint : Integrable (fun a ↦ (T a).hilbertSchmidtNorm) μ) :
    (∫ a, T a ∂μ).hilbertSchmidtEnergy b ≠ ⊤ := by
  obtain ⟨_, _, heq, _⟩ := columnRep_integral_eq hmeas b hfin hint
  rw [heq, b.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- **Bochner integral Hilbert--Schmidt triangle inequality**:
`‖∫ a, T a ∂μ‖_HS ≤ ∫ a, ‖T a‖_HS ∂μ`. -/
theorem hilbertSchmidtNorm_integral_le {T : α → G →L[ℝ] H}
    (hmeas : AEStronglyMeasurable T μ) (b : HilbertBasis ι ℝ G)
    (hfin : ∀ᵐ a ∂μ, (T a).hilbertSchmidtEnergy b ≠ ⊤)
    (hint : Integrable (fun a ↦ (T a).hilbertSchmidtNorm) μ) :
    (∫ a, T a ∂μ).hilbertSchmidtNorm ≤ ∫ a, (T a).hilbertSchmidtNorm ∂μ := by
  obtain ⟨f, _, heq, hnorm⟩ := columnRep_integral_eq hmeas b hfin hint
  rw [heq, b.hilbertSchmidtNorm_columnOperator]
  exact (norm_integral_le_integral_norm f).trans_eq (integral_congr_ae hnorm)

/-- Specialization of `hilbertSchmidtNorm_integral_le` to `covOp G H μ`:
`‖covOp G H μ‖_HS ≤ ∫ (x, t), ‖k(·, x)‖ * ‖l(·, t)‖ dμ`. -/
theorem hilbertSchmidtNorm_covOp_le {𝒳 𝒯 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ] {μ : Measure (𝒳 × 𝒯)}
    (hG : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖) μ) :
    (∀ {κ : Type*} (b : HilbertBasis κ ℝ G), (covOp G H μ).hilbertSchmidtEnergy b ≠ ⊤) ∧
      (covOp G H μ).hilbertSchmidtNorm ≤
        ∫ xt : 𝒳 × 𝒯, ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖ ∂μ := by
  let T : 𝒳 × 𝒯 → G →L[ℝ] H := fun xt ↦
    rankOneOp G H (RKHS.kerFun G xt.1 1) (RKHS.kerFun H xt.2 1)
  have hT_meas : AEStronglyMeasurable T μ :=
    (rankOneBilinCLM G H).aestronglyMeasurable_comp₂ hG hH
  have hT_norm : (fun xt ↦ (T xt).hilbertSchmidtNorm) =
      fun xt ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖ :=
    funext fun xt ↦ hilbertSchmidtNorm_rankOneOp _ _
  have hT_int : Integrable (fun xt ↦ (T xt).hilbertSchmidtNorm) μ := by rwa [hT_norm]
  have hcov : covOp G H μ = ∫ xt, T xt ∂μ := by
    rw [covOp_def]; congr 1; ext xt f; rw [kerFun_comp_eval_eq_rankOneOp]
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ G
  have hT_fin₀ : ∀ᵐ xt ∂μ, (T xt).hilbertSchmidtEnergy b₀ ≠ ⊤ :=
    Filter.Eventually.of_forall fun xt ↦
      hilbertSchmidtEnergy_rankOneOp_ne_top b₀ (RKHS.kerFun G xt.1 1) (RKHS.kerFun H xt.2 1)
  rw [hcov]
  refine ⟨fun {κ} b ↦ ?_, ?_⟩
  · exact hilbertSchmidtEnergy_integral_ne_top hT_meas b
      (Filter.Eventually.of_forall fun xt ↦
        hilbertSchmidtEnergy_rankOneOp_ne_top b (RKHS.kerFun G xt.1 1) (RKHS.kerFun H xt.2 1))
      hT_int
  · simpa [hT_norm] using hilbertSchmidtNorm_integral_le hT_meas b₀ hT_fin₀ hT_int

end BochnerHS

/-! ### Centered vs Uncentered Covariance Decomposition and `lem:ineq` (Repaired Erratum 6a) -/

section CenteredCovariance

variable {𝒳 𝒯 : Type*} (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H 𝒯 ℝ]

/-- Centered population cross-covariance operator
`E[(k(·, X⁰) - μX) ⊗ (l(·, T⁰) - μT)] : G →L[ℝ] H`. -/
noncomputable def centeredCovOp [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    (μ : Measure (𝒳 × 𝒯)) (μX : G) (μT : H) : G →L[ℝ] H :=
  ∫ xt, rankOneOp G H (RKHS.kerFun G xt.1 1 - μX) (RKHS.kerFun H xt.2 1 - μT) ∂μ

/-- Definitional equality for `centeredCovOp`. -/
theorem centeredCovOp_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    (μ : Measure (𝒳 × 𝒯)) (μX : G) (μT : H) :
    centeredCovOp G H μ μX μT =
      ∫ xt, rankOneOp G H (RKHS.kerFun G xt.1 1 - μX) (RKHS.kerFun H xt.2 1 - μT) ∂μ := by
  rfl

/-- Centered weighted empirical cross-covariance operator
`n⁻¹ ∑ᵢ Wᵢ (Kᵢ - K̄) ⊗ (Lᵢ - L̄)` where `Kᵢ = k(·, xᵢ) - μX`, `Lᵢ = l(·, t*ᵢ) - μT`,
`K̄ = n⁻¹ ∑ⱼ Wⱼ Kⱼ`, and `L̄ = n⁻¹ ∑ⱼ Wⱼ Lⱼ`. -/
noncomputable def empCenteredCovOpTX {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯)
    (W : Fin n → ℝ) (μX : G) (μT : H) : G →L[ℝ] H :=
  let K : Fin n → G := fun i ↦ RKHS.kerFun G (x i) 1 - μX
  let L : Fin n → H := fun i ↦ RKHS.kerFun H (tStar i) 1 - μT
  let Kbar : G := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • K j
  let Lbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • L j
  (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i - Kbar) (L i - Lbar)

/-- Definitional equality for `empCenteredCovOpTX`. -/
theorem empCenteredCovOpTX_def {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯)
    (W : Fin n → ℝ) (μX : G) (μT : H) :
    empCenteredCovOpTX G H x tStar W μX μT =
      let K : Fin n → G := fun i ↦ RKHS.kerFun G (x i) 1 - μX
      let L : Fin n → H := fun i ↦ RKHS.kerFun H (tStar i) 1 - μT
      let Kbar : G := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • K j
      let Lbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • L j
      (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i - Kbar) (L i - Lbar) := by
  rfl

/-- Exact population covariance centering identity (`Chapter1.tex` line 604 population part):
`covOp G H μ = centeredCovOp G H μ μX μT + rankOneOp G H μX μT` when `μ` is a probability
measure with `μX = ∫ k(·, x) dμ` and `μT = ∫ l(·, t) dμ`. -/
theorem covOp_eq_centeredCovOp_add_rankOneOp [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    {μ : Measure (𝒳 × 𝒯)} [IsProbabilityMeasure μ] {μX : G} {μT : H}
    (hG_int : Integrable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH_int : Integrable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖) μ)
    (hμX : μX = ∫ xt : 𝒳 × 𝒯, RKHS.kerFun G xt.1 1 ∂μ)
    (hμT : μT = ∫ xt : 𝒳 × 𝒯, RKHS.kerFun H xt.2 1 ∂μ) :
    covOp G H μ = centeredCovOp G H μ μX μT + rankOneOp G H μX μT := by
  let k : 𝒳 × 𝒯 → G := fun xt ↦ RKHS.kerFun G xt.1 1
  let l : 𝒳 × 𝒯 → H := fun xt ↦ RKHS.kerFun H xt.2 1
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ G
  have hint_kl : Integrable (fun xt ↦ rankOneOp G H (k xt) (l xt)) μ :=
    integrable_of_hilbertSchmidtNorm
      ((rankOneBilinCLM G H).aestronglyMeasurable_comp₂ hG_int.aestronglyMeasurable
        hH_int.aestronglyMeasurable)
      b (Filter.Eventually.of_forall fun _ ↦ hilbertSchmidtEnergy_rankOneOp_ne_top b _ _)
      (by simpa [hilbertSchmidtNorm_rankOneOp] using hint)
  have hint_kμT : Integrable (fun xt ↦ rankOneOp G H (k xt) μT) μ :=
    ((rankOneBilinCLM G H).flip μT).integrable_comp hG_int
  have hint_μXl : Integrable (fun xt ↦ rankOneOp G H μX (l xt)) μ :=
    (rankOneBilinCLM G H μX).integrable_comp hH_int
  have hint_const : Integrable (fun _ : 𝒳 × 𝒯 ↦ rankOneOp G H μX μT) μ := integrable_const _
  have h1 : ∫ xt, rankOneOp G H (k xt) μT ∂μ = rankOneOp G H μX μT := by
    have hcomm := (((rankOneBilinCLM G H).flip μT).integral_comp_comm hG_int).symm
    change rankOneOp G H (∫ xt, k xt ∂μ) μT = ∫ xt, rankOneOp G H (k xt) μT ∂μ at hcomm
    rw [← hcomm, ← hμX]
  have h2 : ∫ xt, rankOneOp G H μX (l xt) ∂μ = rankOneOp G H μX μT := by
    have hcomm := ((rankOneBilinCLM G H μX).integral_comp_comm hH_int).symm
    change rankOneOp G H μX (∫ xt, l xt ∂μ) = ∫ xt, rankOneOp G H μX (l xt) ∂μ at hcomm
    rw [← hcomm, ← hμT]
  have h3 : ∫ _ : 𝒳 × 𝒯, rankOneOp G H μX μT ∂μ = rankOneOp G H μX μT := by simp
  have hexpand : ∀ xt : 𝒳 × 𝒯, rankOneOp G H (k xt - μX) (l xt - μT) =
      (rankOneOp G H (k xt) (l xt) - rankOneOp G H (k xt) μT) -
        (rankOneOp G H μX (l xt) - rankOneOp G H μX μT) := fun xt ↦ by
    rw [rankOneOp_sub_left, rankOneOp_sub_right, rankOneOp_sub_right]
  have hcent : centeredCovOp G H μ μX μT =
      (∫ xt, rankOneOp G H (k xt) (l xt) ∂μ) - rankOneOp G H μX μT := by
    have hsub1 : Integrable (fun xt ↦ rankOneOp G H (k xt) (l xt) - rankOneOp G H (k xt) μT) μ :=
      hint_kl.sub hint_kμT
    have hsub2 : Integrable (fun xt ↦ rankOneOp G H μX (l xt) - rankOneOp G H μX μT) μ :=
      hint_μXl.sub hint_const
    rw [centeredCovOp_def, integral_congr_ae (Filter.Eventually.of_forall hexpand),
      integral_sub hsub1 hsub2, integral_sub hint_kl hint_kμT, integral_sub hint_μXl hint_const,
      h1, h2, h3, sub_self, sub_zero]
  have hcov : covOp G H μ = ∫ xt, rankOneOp G H (k xt) (l xt) ∂μ := by
    rw [covOp_def]; congr 1; ext xt f; rw [kerFun_comp_eval_eq_rankOneOp]
  rw [hcov, hcent, sub_add_cancel]

omit [CompleteSpace G] [CompleteSpace H] in
private lemma sum_smul_rankOneOp_left {n : ℕ} (W : Fin n → ℝ) (U : Fin n → G) (v : H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (U i) v =
      rankOneOp G H ((n : ℝ)⁻¹ • ∑ i : Fin n, W i • U i) v := by
  rw [rankOneOp_smul_left]; congr 1
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sum_apply, rankOneOp_apply, sum_inner]
  simp_rw [smul_apply, rankOneOp_apply, real_inner_smul_left, smul_smul, Finset.sum_smul]

omit [CompleteSpace G] [CompleteSpace H] in
private lemma sum_smul_rankOneOp_right {n : ℕ} (W : Fin n → ℝ) (u : G) (V : Fin n → H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H u (V i) =
      rankOneOp G H u ((n : ℝ)⁻¹ • ∑ i : Fin n, W i • V i) := by
  rw [rankOneOp_smul_right]; congr 1
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sum_apply, rankOneOp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, rankOneOp_apply, smul_comm]

/-- Exact weighted empirical centering expansion (`Chapter1.tex` lines 960--962):
`empCenteredCovOpTX G H x tStar W μX μT = n⁻¹ ∑ᵢ Wᵢ Kᵢ ⊗ Lᵢ - (2 - n⁻¹ ∑ᵢ Wᵢ) K̄ ⊗ L̄`. -/
theorem empCenteredCovOpTX_eq {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯)
    (W : Fin n → ℝ) (μX : G) (μT : H) :
    let K : Fin n → G := fun i ↦ RKHS.kerFun G (x i) 1 - μX
    let L : Fin n → H := fun i ↦ RKHS.kerFun H (tStar i) 1 - μT
    let Kbar : G := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • K j
    let Lbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • L j
    empCenteredCovOpTX G H x tStar W μX μT =
      (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) -
        (2 - (n : ℝ)⁻¹ * ∑ i : Fin n, W i) • rankOneOp G H Kbar Lbar := by
  intro K L Kbar Lbar
  have hexp : ∀ i : Fin n,
      W i • rankOneOp G H (K i - Kbar) (L i - Lbar) =
        W i • rankOneOp G H (K i) (L i) - W i • rankOneOp G H (K i) Lbar -
          W i • rankOneOp G H Kbar (L i) + W i • rankOneOp G H Kbar Lbar := fun i ↦ by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [smul_apply, sub_apply, add_apply, rankOneOp_apply, inner_sub_left, sub_smul,
      smul_sub]
    abel
  change (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i - Kbar) (L i - Lbar) = _
  trans (n : ℝ)⁻¹ • ∑ i : Fin n, (W i • rankOneOp G H (K i) (L i) -
      W i • rankOneOp G H (K i) Lbar - W i • rankOneOp G H Kbar (L i) +
      W i • rankOneOp G H Kbar Lbar)
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ hexp i
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  rw [sum_smul_rankOneOp_left G H W K Lbar, sum_smul_rankOneOp_right G H W Kbar L,
    ← Finset.sum_smul, smul_smul, sub_smul, two_smul]
  change (n : ℝ)⁻¹ • ∑ i, W i • rankOneOp G H (K i) (L i) -
      rankOneOp G H Kbar Lbar - rankOneOp G H Kbar Lbar +
      ((n : ℝ)⁻¹ * ∑ i, W i) • rankOneOp G H Kbar Lbar =
    (n : ℝ)⁻¹ • ∑ i, W i • rankOneOp G H (K i) (L i) -
      (rankOneOp G H Kbar Lbar + rankOneOp G H Kbar Lbar -
        ((n : ℝ)⁻¹ * ∑ i, W i) • rankOneOp G H Kbar Lbar)
  abel

omit [CompleteSpace G] [CompleteSpace H] in
private lemma hilbertSchmidtEnergy_add_ne_top {ι : Type*} {S T : G →L[ℝ] H}
    (b : HilbertBasis ι ℝ G)
    (hS : S.hilbertSchmidtEnergy b ≠ ⊤) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) :
    (S + T).hilbertSchmidtEnergy b ≠ ⊤ := by
  have hrhs : (S + T).hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) < ⊤ :=
    (ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le S T b).trans_lt <|
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hS,
         ENNReal.rpow_lt_top_of_nonneg (by positivity) hT⟩
  intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hrhs; exact lt_irrefl ⊤ hrhs

omit [CompleteSpace G] [CompleteSpace H] in
private lemma hilbertSchmidtEnergy_finsetSum_ne_top {ι α' : Type*} (s : Finset α')
    (f : α' → G →L[ℝ] H) (b : HilbertBasis ι ℝ G)
    (hf : ∀ k ∈ s, (f k).hilbertSchmidtEnergy b ≠ ⊤) :
    (∑ k ∈ s, f k).hilbertSchmidtEnergy b ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact hilbertSchmidtEnergy_add_ne_top G H b (hf k (Finset.mem_insert_self k s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace G] [CompleteSpace H] in
private lemma hilbertSchmidtEnergy_sub_ne_top {ι : Type*} {S T : G →L[ℝ] H}
    (b : HilbertBasis ι ℝ G)
    (hS : S.hilbertSchmidtEnergy b ≠ ⊤) (hT : T.hilbertSchmidtEnergy b ≠ ⊤) :
    (S - T).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [sub_eq_add_neg]; refine hilbertSchmidtEnergy_add_ne_top G H b hS ?_
  simpa [neg_one_smul] using
    (by rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul (-1 : ℝ) T b]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hT :
      ((-1 : ℝ) • T).hilbertSchmidtEnergy b ≠ ⊤)

private lemma hilbertSchmidtEnergy_emp_ne_top {ι : Type*} {n : ℕ} (x : Fin n → 𝒳)
    (tStar : Fin n → 𝒯) (W : Fin n → ℝ) (μX : G) (μT : H) (b : HilbertBasis ι ℝ G) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n,
      W i • rankOneOp G H (RKHS.kerFun G (x i) 1 - μX)
        (RKHS.kerFun H (tStar i) 1 - μT)).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul]
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (hilbertSchmidtEnergy_finsetSum_ne_top G H Finset.univ _ b fun i _ ↦ ?_)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (hilbertSchmidtEnergy_rankOneOp_ne_top b _ _)

/-- **Centered Lemma (`lem:ineq`, `Chapter1.tex` lines 617--621, 957--967)**:
`‖empCenteredCovOpTX - centeredCovOp‖_HS ≤
  ‖n⁻¹ ∑ᵢ Wᵢ Kᵢ ⊗ Lᵢ - centeredCovOp‖_HS + |2 - n⁻¹ ∑ᵢ Wᵢ| * ‖K̄‖ * ‖L̄‖`. -/
theorem hilbertSchmidtNorm_empCenteredCovOpTX_sub_centeredCovOp_le [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒯] {ι : Type*} (b : HilbertBasis ι ℝ G) {n : ℕ}
    (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ)
    {μ : Measure (𝒳 × 𝒯)} {μX : G} {μT : H}
    (hcent_fin : (centeredCovOp G H μ μX μT).hilbertSchmidtEnergy b ≠ ⊤) :
    let K : Fin n → G := fun i ↦ RKHS.kerFun G (x i) 1 - μX
    let L : Fin n → H := fun i ↦ RKHS.kerFun H (tStar i) 1 - μT
    let Kbar : G := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • K j
    let Lbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • L j
    (empCenteredCovOpTX G H x tStar W μX μT - centeredCovOp G H μ μX μT).hilbertSchmidtNorm ≤
      ((n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) -
        centeredCovOp G H μ μX μT).hilbertSchmidtNorm +
        |2 - (n : ℝ)⁻¹ * ∑ i : Fin n, W i| * ‖Kbar‖ * ‖Lbar‖ := by
  intro K L Kbar Lbar
  let A := (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) - centeredCovOp G H μ μX μT
  let B := (-(2 - (n : ℝ)⁻¹ * ∑ i : Fin n, W i)) • rankOneOp G H Kbar Lbar
  have hsplit : empCenteredCovOpTX G H x tStar W μX μT - centeredCovOp G H μ μX μT = A + B := by
    rw [empCenteredCovOpTX_eq G H x tStar W μX μT]; dsimp [A, B]; rw [neg_smul]; abel
  have hA_fin : A.hilbertSchmidtEnergy b ≠ ⊤ :=
    hilbertSchmidtEnergy_sub_ne_top G H b (hilbertSchmidtEnergy_emp_ne_top G H x tStar W μX μT b)
      hcent_fin
  rw [hsplit]
  refine (ContinuousLinearMap.hilbertSchmidtNorm_add_le A B b hA_fin).trans_eq ?_
  congr 1; dsimp [B]
  rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, norm_neg, Real.norm_eq_abs,
    hilbertSchmidtNorm_rankOneOp, mul_assoc]

/-- **Repaired uncentered `lem:ineq` (`Chapter1.tex` lines 617--621, Erratum 6a repair)**:
`‖empCovOpTX - covOp‖_HS ≤ ‖n⁻¹ ∑ᵢ Wᵢ Kᵢ ⊗ Lᵢ - centeredCovOp‖_HS + ‖K̄‖ ‖μT‖ +
  ‖μX‖ ‖L̄‖ + |n⁻¹ ∑ᵢ Wᵢ - 1| ‖μX‖ ‖μT‖`. -/
theorem hilbertSchmidtNorm_empCovOpTX_sub_covOp_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ)
    {μ : Measure (𝒳 × 𝒯)} [IsProbabilityMeasure μ] {μX : G} {μT : H}
    (hG_int : Integrable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH_int : Integrable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖) μ)
    (hμX : μX = ∫ xt : 𝒳 × 𝒯, RKHS.kerFun G xt.1 1 ∂μ)
    (hμT : μT = ∫ xt : 𝒳 × 𝒯, RKHS.kerFun H xt.2 1 ∂μ) :
    let K : Fin n → G := fun i ↦ RKHS.kerFun G (x i) 1 - μX
    let L : Fin n → H := fun i ↦ RKHS.kerFun H (tStar i) 1 - μT
    let Kbar : G := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • K j
    let Lbar : H := (n : ℝ)⁻¹ • ∑ j : Fin n, W j • L j
    (empCovOpTX G H x tStar W - covOp G H μ).hilbertSchmidtNorm ≤
      ((n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) -
        centeredCovOp G H μ μX μT).hilbertSchmidtNorm +
        ‖Kbar‖ * ‖μT‖ + ‖μX‖ * ‖Lbar‖ +
        |(n : ℝ)⁻¹ * ∑ i : Fin n, W i - 1| * ‖μX‖ * ‖μT‖ := by
  intro K L Kbar Lbar
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ G
  have hcov := covOp_eq_centeredCovOp_add_rankOneOp G H hG_int hH_int hint hμX hμT
  have hemp : empCovOpTX G H x tStar W =
      (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) +
        rankOneOp G H Kbar μT + rankOneOp G H μX Lbar +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, W i) • rankOneOp G H μX μT := by
    have hsplit_i : ∀ i : Fin n,
        W i • rankOneOp G H (RKHS.kerFun G (x i) 1) (RKHS.kerFun H (tStar i) 1) =
          W i • rankOneOp G H (K i) (L i) + W i • rankOneOp G H (K i) μT +
            W i • rankOneOp G H μX (L i) + W i • rankOneOp G H μX μT := fun i ↦ by
      rw [show RKHS.kerFun G (x i) 1 = K i + μX by simp [K],
        show RKHS.kerFun H (tStar i) 1 = L i + μT by simp [L], rankOneOp_add_left,
        rankOneOp_add_right, rankOneOp_add_right, smul_add, smul_add, smul_add]; abel
    rw [empCovOpTX_def,
      show ∑ i : Fin n, W i • (RKHS.kerFun H (tStar i)).comp (RKHS.eval G (x i)) =
          ∑ i : Fin n, W i • rankOneOp G H (RKHS.kerFun G (x i) 1) (RKHS.kerFun H (tStar i) 1)
        from Finset.sum_congr rfl fun i _ ↦ by rw [kerFun_comp_eval_eq_rankOneOp]]
    simp_rw [hsplit_i, Finset.sum_add_distrib, smul_add]
    rw [sum_smul_rankOneOp_left G H W K μT, sum_smul_rankOneOp_right G H W μX L,
      ← Finset.sum_smul, smul_smul]
  let T₁ := (n : ℝ)⁻¹ • ∑ i : Fin n, W i • rankOneOp G H (K i) (L i) - centeredCovOp G H μ μX μT
  let T₂ := rankOneOp G H Kbar μT
  let T₃ := rankOneOp G H μX Lbar
  let T₄ := ((n : ℝ)⁻¹ * ∑ i : Fin n, W i - 1) • rankOneOp G H μX μT
  have hdiff : empCovOpTX G H x tStar W - covOp G H μ = T₁ + T₂ + T₃ + T₄ := by
    rw [hemp, hcov]; dsimp [T₁, T₂, T₃, T₄]; rw [sub_smul, one_smul]; abel
  have hcov_fin : (covOp G H μ).hilbertSchmidtEnergy b ≠ ⊤ :=
    (hilbertSchmidtNorm_covOp_le hG_int.aestronglyMeasurable hH_int.aestronglyMeasurable hint).1 b
  have hcent_fin : (centeredCovOp G H μ μX μT).hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [show centeredCovOp G H μ μX μT = covOp G H μ - rankOneOp G H μX μT by rw [hcov]; abel]
    exact hilbertSchmidtEnergy_sub_ne_top G H b hcov_fin
      (hilbertSchmidtEnergy_rankOneOp_ne_top b μX μT)
  have hT₁_fin := hilbertSchmidtEnergy_sub_ne_top G H b
    (hilbertSchmidtEnergy_emp_ne_top G H x tStar W μX μT b) hcent_fin
  have hT₂_fin := hilbertSchmidtEnergy_rankOneOp_ne_top b Kbar μT
  have hT₃_fin := hilbertSchmidtEnergy_rankOneOp_ne_top b μX Lbar
  have hT₁₂_fin := hilbertSchmidtEnergy_add_ne_top G H b hT₁_fin hT₂_fin
  have hT₁₂₃_fin := hilbertSchmidtEnergy_add_ne_top G H b hT₁₂_fin hT₃_fin
  rw [hdiff]
  calc (T₁ + T₂ + T₃ + T₄).hilbertSchmidtNorm
      ≤ (T₁ + T₂ + T₃).hilbertSchmidtNorm + T₄.hilbertSchmidtNorm :=
        ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b hT₁₂₃_fin
    _ ≤ ((T₁ + T₂).hilbertSchmidtNorm + T₃.hilbertSchmidtNorm) + T₄.hilbertSchmidtNorm := by
        gcongr; exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b hT₁₂_fin
    _ ≤ ((T₁.hilbertSchmidtNorm + T₂.hilbertSchmidtNorm) + T₃.hilbertSchmidtNorm) +
          T₄.hilbertSchmidtNorm := by
        gcongr; exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b hT₁_fin
    _ = T₁.hilbertSchmidtNorm + ‖Kbar‖ * ‖μT‖ + ‖μX‖ * ‖Lbar‖ +
          |(n : ℝ)⁻¹ * ∑ i : Fin n, W i - 1| * ‖μX‖ * ‖μT‖ := by
        dsimp [T₂, T₃, T₄]
        rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs,
          hilbertSchmidtNorm_rankOneOp, hilbertSchmidtNorm_rankOneOp,
          hilbertSchmidtNorm_rankOneOp]
        ring

/-- **Empirical centering identity (`Chapter1.tex` lines 629--632)**:
`n⁻¹ ∑ᵢ Wᵢ (k(·, xᵢ) - μ₀) = (n⁻¹ ∑ᵢ Wᵢ k(·, xᵢ) - μ₀) + (1 - n⁻¹ ∑ᵢ Wᵢ) • μ₀`. -/
theorem emp_centering_split {n : ℕ} (x : Fin n → 𝒳) (W : Fin n → ℝ) (μ₀ : G) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, W i • (RKHS.kerFun G (x i) 1 - μ₀) =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, W i • RKHS.kerFun G (x i) 1 - μ₀) +
        (1 - (n : ℝ)⁻¹ * ∑ i : Fin n, W i) • μ₀ := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, smul_smul, sub_smul,
    one_smul]
  abel

/-- Operator-norm domination `‖empCovOpTX - covOp‖ ≤ (empCovOpTX - covOp).hilbertSchmidtNorm`
(`Chapter1.tex` line 598). -/
theorem norm_empCovOpTX_sub_covOp_le_hilbertSchmidtNorm [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    {n : ℕ} (x : Fin n → 𝒳) (tStar : Fin n → 𝒯) (W : Fin n → ℝ) {μ : Measure (𝒳 × 𝒯)}
    (hG : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun G xt.1 1) μ)
    (hH : AEStronglyMeasurable (fun xt : 𝒳 × 𝒯 ↦ RKHS.kerFun H xt.2 1) μ)
    (hint : Integrable (fun xt : 𝒳 × 𝒯 ↦ ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun H xt.2 1‖) μ) :
    ‖empCovOpTX G H x tStar W - covOp G H μ‖ ≤
      (empCovOpTX G H x tStar W - covOp G H μ).hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ G
  have hemp_fin : (empCovOpTX G H x tStar W).hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [empCovOpTX_def, ContinuousLinearMap.hilbertSchmidtEnergy_smul]
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (hilbertSchmidtEnergy_finsetSum_ne_top G H Finset.univ _ b fun i _ ↦ ?_)
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul, kerFun_comp_eval_eq_rankOneOp]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (hilbertSchmidtEnergy_rankOneOp_ne_top b _ _)
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    (hilbertSchmidtEnergy_sub_ne_top G H b hemp_fin
      ((hilbertSchmidtNorm_covOp_le hG hH hint).1 b))

/-- Specialization to marginal auto-covariance (`H = G`, `tStar = x`):
`‖empCovOpXX - covOpSelf‖ ≤ (empCovOpXX - covOpSelf).hilbertSchmidtNorm`. -/
theorem norm_empCovOpXX_sub_covOpSelf_le [MeasurableSpace 𝒳] {n : ℕ} (x : Fin n → 𝒳)
    (W : Fin n → ℝ) {μX : Measure 𝒳}
    (hG : AEStronglyMeasurable (fun z : 𝒳 ↦ RKHS.kerFun G z 1) μX)
    (hint : Integrable (fun z : 𝒳 ↦ ‖RKHS.kerFun G z 1‖ ^ 2) μX) :
    ‖empCovOpXX G x W - covOpSelf G μX‖ ≤
      (empCovOpXX G x W - covOpSelf G μX).hilbertSchmidtNorm := by
  have heq1 : empCovOpXX G x W = empCovOpTX G G x x W :=
    ContinuousLinearMap.ext fun f ↦ by simp [empCovOpXX_apply, empCovOpTX_apply]
  have hdiag : Measurable (fun z : 𝒳 ↦ (z, z)) := measurable_id.prodMk measurable_id
  let μdiag := μX.map fun z ↦ (z, z)
  have hG1 : AEStronglyMeasurable (fun xt : 𝒳 × 𝒳 ↦ RKHS.kerFun G xt.1 1) μdiag := by
    have h1 : AEStronglyMeasurable (fun z : 𝒳 ↦ RKHS.kerFun G z 1) (μdiag.map Prod.fst) := by
      rwa [Measure.map_map measurable_fst hdiag,
        show Prod.fst ∘ (fun z : 𝒳 ↦ (z, z)) = id from rfl, Measure.map_id]
    exact h1.comp_measurable measurable_fst
  have hG2 : AEStronglyMeasurable (fun xt : 𝒳 × 𝒳 ↦ RKHS.kerFun G xt.2 1) μdiag := by
    have h2 : AEStronglyMeasurable (fun z : 𝒳 ↦ RKHS.kerFun G z 1) (μdiag.map Prod.snd) := by
      rwa [Measure.map_map measurable_snd hdiag,
        show Prod.snd ∘ (fun z : 𝒳 ↦ (z, z)) = id from rfl, Measure.map_id]
    exact h2.comp_measurable measurable_snd
  have hint_prod : Integrable (fun xt : 𝒳 × 𝒳 ↦
      ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun G xt.2 1‖) μdiag := by
    have hasm : AEStronglyMeasurable (fun xt : 𝒳 × 𝒳 ↦
        ‖RKHS.kerFun G xt.1 1‖ * ‖RKHS.kerFun G xt.2 1‖) μdiag := hG1.norm.mul hG2.norm
    rw [integrable_map_measure hasm hdiag.aemeasurable]
    simpa [Function.comp_def, sq] using hint
  rw [heq1, covOpSelf_eq_covOp_diag G hG]
  exact norm_empCovOpTX_sub_covOp_le_hilbertSchmidtNorm G G x x W hG1 hG2 hint_prod

end CenteredCovariance

end
end Papers.arxiv_2306_11704
