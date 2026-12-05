module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Foghem, "Banach-Saks Theorem for $L^1$
   revisited", arXiv:2311.07319, https://arxiv.org/abs/2311.07319. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachSaks
public import PaperLib.MeasureTheory.Function.DunfordPettis

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Definitions, Classical Prerequisites, and Boundary Examples

This module establishes the core definitions and classical functional-analytic prerequisites used
throughout Guy Foghem's *Banach-Saks Theorem for $L^1$ revisited* (`arXiv:2311.07319`):

1. **Banach--Saks properties** (`HasBanachSaks`, `HasWeakBanachSaks`, `HasUniformBanachSaks`,
   `HasUniformWeakBanachSaks`), their unfolding characterizations, structural implications, and
   equivalence in reflexive Banach spaces (Section 1).
2. **Uniform Banach--Saks property in Hilbert spaces** (`hilbert_uniform_banach_saks`,
   `\label{thm:banach-saks-hilbert}`).
3. **Uniform integrability, tightness, and the Dunford--Pettis weak compactness theorem** in
   `L¹(μ)` (`IsUniformlyIntegrable`, `IsTight`, `dunford_pettis`, `\label{thm:dunford-petit}`).
4. **Boundary examples in `L¹`** (Section 1 and Footnote 1): `L¹(Fin d, count)` satisfies the
   Banach--Saks property (`finite_counting_l1_hasBanachSaks`), whereas `ℓ¹(ℕ) = L¹(ℕ, count)`
   fails the Banach--Saks property (`ell1_not_hasBanachSaks`).

## Main declarations

* `Papers.arxiv_2311_07319.HasBanachSaks`, `Papers.arxiv_2311_07319.HasWeakBanachSaks`,
  `Papers.arxiv_2311_07319.HasUniformBanachSaks`,
  `Papers.arxiv_2311_07319.HasUniformWeakBanachSaks`: the four Banach--Saks properties.
* `Papers.arxiv_2311_07319.hilbert_uniform_banach_saks`: every real Hilbert space satisfies the
  uniform Banach--Saks property.
* `Papers.arxiv_2311_07319.IsUniformlyIntegrable`, `Papers.arxiv_2311_07319.IsTight`,
  `Papers.arxiv_2311_07319.dunford_pettis`: Dunford--Pettis characterization of relative weak
  compactness in `L¹(μ)`.
* `Papers.arxiv_2311_07319.finite_counting_l1_hasBanachSaks`,
  `Papers.arxiv_2311_07319.ell1_not_hasBanachSaks`: finite vs. infinite `L¹` boundary cases.

## Source correspondence

* Section 1 (`arXiv:2311.07319`, lines 161–195): `HasBanachSaks`, `HasWeakBanachSaks`,
  `HasUniformBanachSaks`, `HasUniformWeakBanachSaks`, structural implications,
  `finite_counting_l1_hasBanachSaks` (Footnote 1), and `ell1_not_hasBanachSaks`.
* Section 2, Theorem (`\label{thm:banach-saks-hilbert}`, lines 200–226):
  `hilbert_uniform_banach_saks`.
* Section 2, Definitions & Theorem (`\label{thm:dunford-petit}`, lines 230–255):
  `IsUniformlyIntegrable`, `IsTight`, `dunford_pettis`.
-/

public section

universe u v

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_07319

/-! ### Banach--Saks Properties and Structural Implications -/

/-- A real seminormed space `E` satisfies the *Banach--Saks property* if every bounded sequence in
`E` admits a subsequence whose Cesàro means converge strongly in `E`. -/
def HasBanachSaks (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] : Prop :=
  NormedSpace.HasBanachSaksProperty E

/-- A real normed space `E` satisfies the *weak Banach--Saks property* if every sequence converging
weakly to `x` in `E` admits a subsequence whose Cesàro means converge strongly to `x`. -/
def HasWeakBanachSaks (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  NormedSpace.HasWeakBanachSaksProperty E

/-- A real seminormed space `E` satisfies the *uniform Banach--Saks property* if every bounded
sequence admits a subsequence whose Cesàro means converge strongly uniformly over all further
strictly increasing reindexings. -/
def HasUniformBanachSaks (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] : Prop :=
  NormedSpace.HasUniformBanachSaksProperty E

/-- A real normed space `E` satisfies the *uniform weak Banach--Saks property* if every weakly
convergent sequence admits a subsequence whose Cesàro means converge strongly to the weak limit
uniformly over all further strictly increasing reindexings. -/
def HasUniformWeakBanachSaks (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  NormedSpace.HasUniformWeakBanachSaksProperty E

@[simp] theorem hasBanachSaks_iff (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasBanachSaks E ↔ NormedSpace.HasBanachSaksProperty E :=
  Iff.rfl

@[simp] theorem hasWeakBanachSaks_iff (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasWeakBanachSaks E ↔ NormedSpace.HasWeakBanachSaksProperty E :=
  Iff.rfl

@[simp] theorem hasUniformBanachSaks_iff (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasUniformBanachSaks E ↔ NormedSpace.HasUniformBanachSaksProperty E :=
  Iff.rfl

@[simp] theorem hasUniformWeakBanachSaks_iff
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasUniformWeakBanachSaks E ↔ NormedSpace.HasUniformWeakBanachSaksProperty E :=
  Iff.rfl

/-- The Banach--Saks property implies the weak Banach--Saks property in any real normed space. -/
theorem HasBanachSaks.hasWeakBanachSaks
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasBanachSaks E) :
    HasWeakBanachSaks E :=
  NormedSpace.HasBanachSaksProperty.hasWeakBanachSaksProperty hE

/-- The uniform Banach--Saks property implies the Banach--Saks property. -/
theorem HasUniformBanachSaks.hasBanachSaks
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasUniformBanachSaks E) :
    HasBanachSaks E :=
  NormedSpace.HasUniformBanachSaksProperty.hasBanachSaksProperty hE

/-- The uniform Banach--Saks property implies the uniform weak Banach--Saks property. -/
theorem HasUniformBanachSaks.hasUniformWeakBanachSaks
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasUniformBanachSaks E) :
    HasUniformWeakBanachSaks E :=
  NormedSpace.HasUniformBanachSaksProperty.hasUniformWeakBanachSaksProperty hE

/-- The uniform weak Banach--Saks property implies the weak Banach--Saks property. -/
theorem HasUniformWeakBanachSaks.hasWeakBanachSaks
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : HasUniformWeakBanachSaks E) :
    HasWeakBanachSaks E :=
  NormedSpace.HasUniformWeakBanachSaksProperty.hasWeakBanachSaksProperty hE

/-- In a reflexive real Banach space, the Banach--Saks property and the weak Banach--Saks
property are equivalent. -/
theorem hasBanachSaks_iff_hasWeakBanachSaks_of_reflexive
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasBanachSaks E ↔ HasWeakBanachSaks E :=
  NormedSpace.hasBanachSaksProperty_iff_hasWeakBanachSaksProperty E hrefl

/-! ### Hilbert-Space Uniform Banach--Saks Theorem -/

/-- **Uniform Banach--Saks theorem for Hilbert spaces**: every real Hilbert space satisfies the
uniform Banach--Saks property. -/
theorem hilbert_uniform_banach_saks
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    HasUniformBanachSaks H :=
  InnerProductSpace.hasUniformBanachSaksProperty

/-! ### Uniform Integrability, Tightness, and the Dunford--Pettis Theorem -/

/-- A family of measurable functions is *uniformly integrable* in `L¹(μ)` if their integrals over
measurable sets of measure `< δ` tend to `0` uniformly as `δ → 0`. -/
def IsUniformlyIntegrable {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) : Prop :=
  MeasureTheory.IsL1UniformIntegrable f μ

/-- A family of measurable functions is *tight* in `L¹(μ)` if for every `ε > 0` there is a
measurable set `E₀` of finite measure outside which the `L¹`-tail is uniformly `< ε`. -/
def IsTight {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) : Prop :=
  MeasureTheory.IsL1Tight f μ

@[simp] theorem isUniformlyIntegrable_iff {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) :
    IsUniformlyIntegrable f μ ↔ MeasureTheory.IsL1UniformIntegrable f μ :=
  Iff.rfl

@[simp] theorem isTight_iff {α : Type u} [MeasurableSpace α] {E : Type v}
    [NormedAddCommGroup E] {ι : Type*} (f : ι → α → E) (μ : Measure α) :
    IsTight f μ ↔ MeasureTheory.IsL1Tight f μ :=
  Iff.rfl

/-- **Dunford--Pettis theorem**: on an arbitrary measure space `(α, μ)`, a sequence `(uₙ)` in
`Lp ℝ 1 μ` is relatively weakly compact if and only if it is norm-bounded, uniformly integrable,
and tight. -/
theorem dunford_pettis {α : Type u} [MeasurableSpace α] {μ : Measure α} (u : ℕ → Lp ℝ 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u)) ↔
      Bornology.IsBounded (Set.range u) ∧
        IsUniformlyIntegrable (fun n x ↦ u n x) μ ∧
        IsTight (fun n x ↦ u n x) μ :=
  MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff u

/-! ### Boundary Examples in `L¹` -/

private lemma eq_of_ae_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → ℝ} (h : f =ᵐ[Measure.count] g) (x : α) : f x = g x := by
  by_contra hne
  have h0 : Measure.count {y | f y ≠ g y} = 0 := ae_iff.mp h
  have h1 : Measure.count ({x} : Set α) ≤ Measure.count {y | f y ≠ g y} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  simp [h0] at h1

private lemma coeFn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 1 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 1 μ) : α → ℝ) =ᵐ[μ] ∑ i ∈ s, (f i : α → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero ℝ 1 μ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    simp only [hx1, Pi.add_apply, hx2, Finset.sum_apply]

/-- On a finite set `Fin d` endowed with counting measure, `L¹(Fin d)` is finite-dimensional and
reflexive, hence satisfies the Banach--Saks property. -/
theorem finite_counting_l1_hasBanachSaks (d : ℕ) :
    HasBanachSaks (Lp ℝ 1 (Measure.count : Measure (Fin d))) := by
  have hfin : FiniteDimensional ℝ (Lp ℝ 1 (Measure.count : Measure (Fin d))) := by
    let lin : Lp ℝ 1 (Measure.count : Measure (Fin d)) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun f ↦ (f : Fin d → ℝ)
        map_add' := fun f g ↦ funext fun x ↦ eq_of_ae_count (Lp.coeFn_add f g) x
        map_smul' := fun c f ↦ funext fun x ↦ eq_of_ae_count (Lp.coeFn_smul c f) x }
    have hinj : Function.Injective lin := by
      intro f g hfg
      refine Lp.ext ?_
      filter_upwards with x
      exact congrFun hfg x
    exact FiniteDimensional.of_injective lin hinj
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (Measure.count : Measure (Fin d)))) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  rw [hasBanachSaks_iff_hasWeakBanachSaks_of_reflexive _ hrefl]
  intro x y hx
  have hbdd := hx.isBounded_range_of_toWeakSpace
  have hcomp : IsCompact (closure (Set.range x)) :=
    hbdd.isCompact_closure
  obtain ⟨y₀, _, φ, hφ, hnorm⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have hy_eq : y₀ = y := by
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro f
    have h1 : Tendsto (fun k ↦ f (x (φ k))) atTop (nhds (f y₀)) :=
      (f.continuous.tendsto y₀).comp hnorm
    have h2 : Tendsto (fun k ↦ f (x (φ k))) atTop (nhds (f y)) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) f).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  subst hy_eq
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm (ε / 2) (half_pos hε)
  set C : ℝ := ∑ k ∈ Finset.range N₀, ‖x (φ k) - y₀‖
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N₀ (max N₁ 1), fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have havg : (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ k)) - y₀ =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (x (φ k) - y₀) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [dist_eq_norm, havg, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hsum : ‖∑ k ∈ Finset.range n, (x (φ k) - y₀)‖ ≤ C + (n : ℝ) * (ε / 2) := by
    calc ‖∑ k ∈ Finset.range n, (x (φ k) - y₀)‖
        ≤ ∑ k ∈ Finset.range n, ‖x (φ k) - y₀‖ := norm_sum_le _ _
      _ = C + ∑ k ∈ Finset.Ico N₀ n, ‖x (φ k) - y₀‖ := by
          rw [← Finset.sum_range_add_sum_Ico _ hn₀]
      _ ≤ C + ∑ _k ∈ Finset.Ico N₀ n, (ε / 2) := by
          gcongr with k hk
          have hk' := hN₀ k (Finset.mem_Ico.mp hk).1
          rw [dist_eq_norm] at hk'; exact hk'.le
      _ = C + ((n - N₀ : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ C + (n : ℝ) * (ε / 2) := by
          gcongr; exact_mod_cast Nat.sub_le n N₀
  have hCN : C / (n : ℝ) < ε / 2 := by
    have h1 : 2 * C / ε < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn₁)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (x (φ k) - y₀)‖
      ≤ (n : ℝ)⁻¹ * (C + (n : ℝ) * (ε / 2)) := by gcongr
    _ = C / (n : ℝ) + ε / 2 := by field_simp [hn_pos.ne']
    _ < ε := by linarith

/-- The sequence space `ℓ¹(ℕ) = L¹(ℕ, count)` fails the Banach--Saks property: the standard
unit basis `(eₙ)` is norm-bounded (`‖eₙ‖ = 1`), yet for every strictly increasing subsequence `φ`,
the difference between the `(2n)`-th and `n`-th Cesàro averages has `L¹`-norm `1`. -/
theorem ell1_not_hasBanachSaks :
    ¬ HasBanachSaks (Lp ℝ 1 (Measure.count : Measure ℕ)) := by
  intro hbs
  let μ : Measure ℕ := Measure.count
  have hmem (n : ℕ) : MemLp (Set.indicator {n} (fun _ : ℕ ↦ (1 : ℝ))) 1 μ :=
    memLp_indicator_const 1 (MeasurableSingletonClass.measurableSet_singleton n).nullMeasurableSet
      (1 : ℝ) (Or.inr (by simp [μ]))
  let e : ℕ → Lp ℝ 1 μ := fun n ↦ (hmem n).toLp (Set.indicator {n} (fun _ : ℕ ↦ (1 : ℝ)))
  have he_coe (n : ℕ) (m : ℕ) : (e n : ℕ → ℝ) m = if m = n then 1 else 0 := by
    have hpt := eq_of_ae_count ((hmem n).coeFn_toLp) m
    rw [hpt]
    by_cases hmn : m = n <;> simp [hmn]
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (e n)),
      lintegral_count]
    have hterm (m : ℕ) : ‖(e n : ℕ → ℝ) m‖ₑ = if m = n then 1 else 0 := by
      rw [he_coe n m]
      by_cases hmn : m = n <;> simp [hmn]
    simp_rw [hterm]
    rw [tsum_ite_eq]
    simp
  have hbdd : Bornology.IsBounded (Set.range e) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (he_norm n).le
  obtain ⟨φ, y, hφ, hlim⟩ := hbs e hbdd
  have hcauchy : CauchySeq (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, e (φ k)) :=
    hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
  let n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_max_right N 1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdist := hN (2 * n) (by omega) n (le_max_left N 1)
  rw [dist_eq_norm] at hdist
  let diff : Lp ℝ 1 μ :=
    ((2 * n : ℕ) : ℝ)⁻¹ • (∑ k ∈ Finset.range (2 * n), e (φ k)) -
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, e (φ k)
  have hdiff_coe (m : ℕ) :
      (diff : ℕ → ℝ) m =
        ∑ k ∈ Finset.range (2 * n),
          (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
            (if m = φ k then 1 else 0) := by
    have hae : (diff : ℕ → ℝ) =ᵐ[μ]
        ((2 * n : ℕ) : ℝ)⁻¹ • (∑ k ∈ Finset.range (2 * n), (e (φ k) : ℕ → ℝ)) -
          (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (e (φ k) : ℕ → ℝ) := by
      have h1 := Lp.coeFn_sub
        (((2 * n : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (2 * n), e (φ k))
        ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, e (φ k))
      filter_upwards [h1,
        Lp.coeFn_smul (((2 * n : ℕ) : ℝ)⁻¹) (∑ k ∈ Finset.range (2 * n), e (φ k)),
        Lp.coeFn_smul ((n : ℝ)⁻¹) (∑ k ∈ Finset.range n, e (φ k)),
        coeFn_finset_sum (Finset.range (2 * n)) (fun k ↦ e (φ k)),
        coeFn_finset_sum (Finset.range n) (fun k ↦ e (φ k))] with x hx1 hx2 hx3 hx4 hx5
      simp only [diff, hx1, hx2, hx3, hx4, hx5, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply]
    rw [eq_of_ae_count hae m]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, he_coe, Nat.cast_mul,
      Nat.cast_ofNat]
    have hsplit : ∑ k ∈ Finset.range (2 * n),
        (if m = φ k then (1 : ℝ) else 0) =
        (∑ k ∈ Finset.range n, if m = φ k then (1 : ℝ) else 0) +
          ∑ k ∈ Finset.Ico n (2 * n), if m = φ k then (1 : ℝ) else 0 := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n)]
    rw [hsplit]
    have hsplit2 : ∑ k ∈ Finset.range (2 * n),
        (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
          (if m = φ k then (1 : ℝ) else 0) =
        (∑ k ∈ Finset.range n,
          (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
            (if m = φ k then (1 : ℝ) else 0)) +
        ∑ k ∈ Finset.Ico n (2 * n),
          (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
            (if m = φ k then (1 : ℝ) else 0) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n)]
    rw [hsplit2]
    have hlow : ∑ k ∈ Finset.range n,
        (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
          (if m = φ k then (1 : ℝ) else 0) =
        -(1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.range n, if m = φ k then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Finset.mem_range.mp hk)]
    have hhigh : ∑ k ∈ Finset.Ico n (2 * n),
        (if k < n then -(1 / (2 * (n : ℝ))) else 1 / (2 * (n : ℝ))) *
          (if m = φ k then (1 : ℝ) else 0) =
        (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.Ico n (2 * n), if m = φ k then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hge : ¬ k < n := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [ite_eq_right hge]
    rw [hlow, hhigh]
    field_simp [hn_ne]
    ring
  have hdiff_norm : ‖diff‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable diff),
      lintegral_count]
    have hsupp : ∀ m ∉ (Finset.range (2 * n)).image φ, ‖(diff : ℕ → ℝ) m‖ₑ = 0 := by
      intro m hm
      rw [hdiff_coe m, Finset.sum_eq_zero]
      · simp
      · intro k hk
        have hne : m ≠ φ k := fun heq ↦ hm (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩)
        simp [hne]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ hab ↦ hφ.injective hab)]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (2 * n)) :
        ‖(diff : ℕ → ℝ) (φ k)‖ₑ = ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
      rw [hdiff_coe (φ k), Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        by_cases hkn : k < n
        · rw [ite_eq_left hkn, ← ofReal_norm, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by positivity)]
        · rw [ite_eq_right hkn, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
      · intro j _ hjk
        have hne : φ k ≠ φ j := fun heq ↦ hjk (hφ.injective heq).symm
        simp [hne]
      · intro hk'; exact absurd hk hk'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    have hmul : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by field_simp [hn_ne]
    rw [hmul, ENNReal.ofReal_one, ENNReal.toReal_one]
  change ‖diff‖ < 1 at hdist
  linarith

end Papers.arxiv_2311_07319
