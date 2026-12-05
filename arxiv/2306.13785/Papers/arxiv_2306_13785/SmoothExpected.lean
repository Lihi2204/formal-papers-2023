module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2306_13785.BalanceFlatten
public import Papers.arxiv_2306_13785.BatchedContains
public import Papers.arxiv_2306_13785.BatchedInsert
public import Papers.arxiv_2306_13785.BatchedRemove
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.InterpolationIndex
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Distributions, Random Operations, and Expected `O(m log log n)` Work (Section 3.5)

This module formalizes Section 3.5 (`main.tex:421-456`) and the expected `O(m log log n)` work
bound in Theorem 2 (`main.tex:832`) of Kokorin, Aksenov, and Martsenyuk, *Parallel-batched
Interpolation Search Tree* (`arXiv:2306.13785`):

- `condDensity`, `IsSmoothDensity` (`main.tex:436`, Mehlhorn–Tsakalidis 1993), and a complete
  proof `uniform_isSmoothDensity` that the uniform density `U(a, b)` is `(α, 1)`-smooth on `[a, b]`
  for every `a < b` and `α ∈ [1/2, 1)`.
- Definition 6 (`main.tex:438-442`): `IsMuRandomInsertion` (key drawn from density `μ`) and
  `IsRandomRemoval` (uniform removal via `Cslib.Probability.PMF.uniformOfFinset`).
- Deterministic spacing lemma `rep_bucket_count_mul_le` and `ideal_expScan_work_le_bucket_div`
  relating `expScanTimed` work at an ideal-IST node to the bucket key count divided by `⌊√n⌋ - 1`.
- Level-by-level decomposition `seqSearchLevelCost` and `seqSearchWork_eq_sum_levelCost`,
  yielding unconditional expectation bounds under standard Lean axioms:
  - `expected_bucket_count_le` and `expected_ideal_node_expScan_work_le` (`O(1)` expected per-node
    interpolation scan work under smooth densities, `main.tex:454`),
  - `expected_seqSearchWork_le_loglog`, `expected_containsBatched_work_le_loglog`,
    `expected_insertBatched_amortized_work_le_loglog`, and
    `expected_removeBatched_amortized_work_le_loglog` (`O(m log log n)` expected batch work on
    ideal ISTs, `main.tex:454, 832`).
-/

namespace Papers.arxiv_2306_13785

open MeasureTheory

public section

/-! ### Smooth Probability Densities and Uniform Distribution (`main.tex:436`) -/

/-- Conditional density `μ[c₁, c₃]` restricted to `[c₁, c₃]` (Mehlhorn–Tsakalidis 1993,
cited at `main.tex:436`). -/
noncomputable def condDensity (μ : ℝ → ℝ) (c₁ c₃ x : ℝ) : ℝ :=
  if c₁ ≤ x ∧ x ≤ c₃ then μ x / ∫ t in c₁..c₃, μ t else 0

/-- Smooth probability density on `[a, b]` (Mehlhorn–Tsakalidis 1993, cited at `main.tex:436`):
a nonnegative integrable density `μ : ℝ → ℝ` supported on `[a, b]` (`a < b`) with total mass `1` is
`(α, d)`-smooth (`1/2 ≤ α < 1`, `0 ≤ d`) if for every subinterval `a ≤ c₁ < c₂ < c₃ ≤ b` of
positive mass and every `n ≥ 1`, letting `m = ⌈n^α⌉₊`, the conditional mass in the bucket
`[c₂ - (c₃ - c₁)/m, c₂]` is at most `d * n^(-1/2)`. -/
structure IsSmoothDensity (μ : ℝ → ℝ) (a b α d : ℝ) : Prop where
  /-- Non-degenerate support interval `a < b`. -/
  hab : a < b
  /-- Lower bound `1/2 ≤ α`. -/
  hα_lo : (1 / 2 : ℝ) ≤ α
  /-- Upper bound `α < 1`. -/
  hα_hi : α < 1
  /-- Smoothness constant `d ≥ 0`. -/
  hd_nonneg : 0 ≤ d
  /-- Nonnegativity of density `μ`. -/
  nonneg : ∀ x, 0 ≤ μ x
  /-- Support contained in `[a, b]`. -/
  support_subset : ∀ x, x < a ∨ b < x → μ x = 0
  /-- Interval integrability on every bounded interval. -/
  integrable_on : ∀ u v, IntervalIntegrable μ volume u v
  /-- Unit total probability mass on `[a, b]`. -/
  total_mass : ∫ x in a..b, μ x = 1
  /-- Smoothness bucket mass bound (Mehlhorn–Tsakalidis 1993, `main.tex:436`). -/
  bucket_bound : ∀ c₁ c₂ c₃ : ℝ, a ≤ c₁ → c₁ < c₂ → c₂ < c₃ → c₃ ≤ b →
    0 < ∫ t in c₁..c₃, μ t →
    ∀ n : ℕ, 1 ≤ n →
      let m : ℕ := Nat.ceil ((n : ℝ) ^ α)
      ∫ x in (c₂ - (c₃ - c₁) / (m : ℝ))..c₂, condDensity μ c₁ c₃ x ≤
        d * ((n : ℝ) ^ (-(1 / 2 : ℝ)))

/-- Uniform probability density `U(a, b)` on `[a, b]` (`main.tex:436`). -/
noncomputable def uniformDensity (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then (b - a)⁻¹ else 0

private theorem uniformDensity_eq_indicator (a b : ℝ) :
    uniformDensity a b = (Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹) := by
  ext x
  simp [uniformDensity, Set.indicator, Set.mem_Icc]

/-- The uniform distribution `U(a, b)` is `(α, 1)`-smooth on `[a, b]` for every `a < b` and
`α ∈ [1/2, 1)` (`main.tex:436`). -/
theorem uniform_isSmoothDensity {a b α : ℝ} (hab : a < b)
    (hα_lo : (1 / 2 : ℝ) ≤ α) (hα_hi : α < 1) :
    IsSmoothDensity (uniformDensity a b) a b α 1 := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hinv_nonneg : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (le_of_lt hba_pos)
  have hint_all : Integrable (uniformDensity a b) volume := by
    rw [uniformDensity_eq_indicator]
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_sub : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      ∫ x in u..v, uniformDensity a b x = (v - u) * (b - a)⁻¹ := by
    intro u v hau huv hvb
    have hcongr : ∀ x ∈ Set.uIcc u v, uniformDensity a b x = (b - a)⁻¹ := by
      intro x hx
      rw [Set.uIcc_of_le huv, Set.mem_Icc] at hx
      simp only [uniformDensity,
        show a ≤ x ∧ x ≤ b from ⟨le_trans hau hx.1, le_trans hx.2 hvb⟩, and_self, ↓reduceIte]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  refine
    { hab := hab
      hα_lo := hα_lo
      hα_hi := hα_hi
      hd_nonneg := zero_le_one
      nonneg := fun x ↦ by unfold uniformDensity; split_ifs <;> linarith
      support_subset := fun x hx ↦ by
        unfold uniformDensity
        have hnot : ¬ (a ≤ x ∧ x ≤ b) := by intro ⟨h1, h2⟩; rcases hx with h | h <;> linarith
        simp [hnot]
      integrable_on := fun u v ↦ hint_all.intervalIntegrable
      total_mass := by
        rw [hint_sub a b le_rfl (le_of_lt hab) le_rfl]
        exact mul_inv_cancel₀ (ne_of_gt hba_pos)
      bucket_bound := ?_ }
  intro c₁ c₂ c₃ hac₁ hc₁₂ hc₂₃ hc₃b _ n hn
  dsimp only
  set m : ℕ := Nat.ceil ((n : ℝ) ^ α)
  have hc₁₃ : c₁ < c₃ := lt_trans hc₁₂ hc₂₃
  have hc₃₁_pos : 0 < c₃ - c₁ := sub_pos.mpr hc₁₃
  have hmass : ∫ t in c₁..c₃, uniformDensity a b t = (c₃ - c₁) * (b - a)⁻¹ :=
    hint_sub c₁ c₃ hac₁ (le_of_lt hc₁₃) hc₃b
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_lo
  have hpow_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hm_ge : (n : ℝ) ^ α ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := le_trans hpow_le hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hpow_pos hm_ge_sqrt
  have hcond_eq : condDensity (uniformDensity a b) c₁ c₃ =
      (Set.Icc c₁ c₃).indicator (fun _ ↦ (c₃ - c₁)⁻¹) := by
    ext x
    unfold condDensity
    simp only [Set.indicator, Set.mem_Icc]
    split_ifs with hx
    · rw [hmass]
      have hxu : uniformDensity a b x = (b - a)⁻¹ := by
        simp only [uniformDensity,
          show a ≤ x ∧ x ≤ b from ⟨le_trans hac₁ hx.1, le_trans hx.2 hc₃b⟩, and_self, ↓reduceIte]
      rw [hxu, div_eq_mul_inv, mul_inv, inv_inv]
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      field_simp [hba_ne]
    · rfl
  have hcond_int : Integrable (condDensity (uniformDensity a b) c₁ c₃) volume := by
    rw [hcond_eq]
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hcond_le : ∀ x, condDensity (uniformDensity a b) c₁ c₃ x ≤ (c₃ - c₁)⁻¹ := by
    intro x
    rw [hcond_eq]
    simp only [Set.indicator, Set.mem_Icc]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (le_of_lt hc₃₁_pos)
  have hstep_pos : 0 ≤ (c₃ - c₁) / (m : ℝ) := div_nonneg (le_of_lt hc₃₁_pos) (le_of_lt hm_pos)
  have hle_end : c₂ - (c₃ - c₁) / (m : ℝ) ≤ c₂ := by linarith
  have hint_le :
      ∫ x in (c₂ - (c₃ - c₁) / (m : ℝ))..c₂, condDensity (uniformDensity a b) c₁ c₃ x ≤
      ∫ _ in (c₂ - (c₃ - c₁) / (m : ℝ))..c₂, (c₃ - c₁)⁻¹ :=
    intervalIntegral.integral_mono_on hle_end hcond_int.intervalIntegrable intervalIntegrable_const
      fun x _ ↦ hcond_le x
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hrhs_eq : (c₂ - (c₂ - (c₃ - c₁) / (m : ℝ))) * (c₃ - c₁)⁻¹ = ((m : ℝ))⁻¹ := by
    have hc_ne : c₃ - c₁ ≠ 0 := ne_of_gt hc₃₁_pos
    field_simp [hc_ne]
    ring
  rw [hrhs_eq] at hint_le
  have hinv_le : ((m : ℝ))⁻¹ ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ hpow_pos hm_ge_sqrt
  have hrpow_neg : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg (le_of_lt hn_pos) (1 / 2)).symm
  rw [one_mul, ← hrpow_neg]
  exact le_trans hint_le hinv_le

/-! ### Definition 6: `μ`-Random Insertions and Random Removals (`main.tex:438-442`) -/

/-- Definition 6(a) (`main.tex:439`): a random inserted key `X : Ω → ℝ` on a measure space
`(Ω, P)` is `μ`-random if `P` is a probability measure, `X` is measurable, and its distribution
on every closed interval `[u, v]` is given by the density `μ`. -/
def IsMuRandomInsertion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (μ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable X ∧
    ∀ u v : ℝ, u ≤ v → P {ω | X ω ∈ Set.Icc u v} = ENNReal.ofReal (∫ x in u..v, μ x)

/-- Definition 6(b) (`main.tex:441`): the uniform removal distribution on a non-empty finite set
`S`, reusing `Cslib.Probability.PMF.uniformOfFinset`. -/
noncomputable def randomRemovalPMF {K : Type*} (S : Finset K) (hS : S.Nonempty) : PMF K :=
  Cslib.Probability.PMF.uniformOfFinset S hS

/-- Definition 6(b) (`main.tex:441`): a removal distribution `ν : PMF K` is *random* on a non-empty
set `S` iff every key present in `S` is equally likely to be removed. -/
def IsRandomRemoval {K : Type*} (S : Finset K) (hS : S.Nonempty) (ν : PMF K) : Prop :=
  ν = randomRemovalPMF S hS

/-- `randomRemovalPMF S hS` satisfies `IsRandomRemoval S hS`. -/
theorem isRandomRemoval_self {K : Type*} (S : Finset K) (hS : S.Nonempty) :
    IsRandomRemoval S hS (randomRemovalPMF S hS) := by
  unfold IsRandomRemoval; rfl

/-- Under a random removal on `S`, every key `x ∈ S` has equal probability `|S|⁻¹`. -/
theorem randomRemovalPMF_apply_mem {K : Type*} {S : Finset K} (hS : S.Nonempty) {x : K}
    (hx : x ∈ S) : randomRemovalPMF S hS x = (S.card : ENNReal)⁻¹ := by
  unfold randomRemovalPMF
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  simp [hx]

/-! ### Deterministic Ideal-IST Bucket-to-`Rep` Spacing Lemma -/

private theorem idealSampleIdx_lt {n i : ℕ} (hk : (Nat.sqrt n - 1) ^ 2 < n)
    (hi : i < Nat.sqrt n - 1) : (i + 1) * (Nat.sqrt n - 1) < n := by
  have h1 : (i + 1) * (Nat.sqrt n - 1) ≤ (Nat.sqrt n - 1) * (Nat.sqrt n - 1) :=
    Nat.mul_le_mul_right _ hi
  rw [← sq] at h1
  exact lt_of_le_of_lt h1 hk

/-- Ideal-IST representative sample extracted from a sorted key list `keys` of length `n` with
stride `k = ⌊√n⌋ - 1` (`Rep[i] = keys[(i + 1) * k]`, `0 ≤ i < k`). -/
def idealSampleRep {K : Type*} (keys : List K) (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length) :
    List K :=
  List.ofFn fun i : Fin (Nat.sqrt keys.length - 1) ↦
    keys[(i.1 + 1) * (Nat.sqrt keys.length - 1)]'(idealSampleIdx_lt hk i.2)

private theorem idealSampleRep_length {K : Type*} (keys : List K)
    (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length) :
    (idealSampleRep keys hk).length = Nat.sqrt keys.length - 1 := by
  simp [idealSampleRep]

private theorem idealSampleRep_getElem {K : Type*} (keys : List K)
    (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length) (i : ℕ)
    (hi : i < (idealSampleRep keys hk).length) :
    (idealSampleRep keys hk)[i]'hi =
      keys[(i + 1) * (Nat.sqrt keys.length - 1)]'(idealSampleIdx_lt hk
        (by rwa [idealSampleRep_length] at hi)) := by
  simp [idealSampleRep]

private theorem idealSampleRep_pairwise {K : Type*} [LinearOrder K] {keys : List K}
    (hkeys : keys.Pairwise (· < ·)) (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length) :
    (idealSampleRep keys hk).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [idealSampleRep_getElem, idealSampleRep_getElem]
  have hk_pos : 0 < Nat.sqrt keys.length - 1 := by
    rw [idealSampleRep_length] at hj; omega
  exact getElem_lt_getElem_of_pairwise_lt hkeys _ _
    (Nat.mul_lt_mul_of_pos_right (by omega) hk_pos)

private theorem count_Icc_indices_le_filter_length {K : Type*} [LinearOrder K]
    (keys : List K) (lo hi : K) (a b : ℕ) (hab : a ≤ b) (hb : b < keys.length)
    (hkeys : keys.Pairwise (· < ·)) (hlo : lo ≤ keys[a]'(by omega)) (hhi : keys[b]'hb ≤ hi) :
    b - a + 1 ≤ (keys.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).length := by
  have hinj : Function.Injective (fun t : Fin (b - a + 1) ↦ keys[a + t.1]'(by omega)) := by
    intro t₁ t₂ heq
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (getElem_lt_getElem_of_pairwise_lt hkeys (by omega) (by omega) (by omega)) heq
    · exact ne_of_gt (getElem_lt_getElem_of_pairwise_lt hkeys (by omega) (by omega) (by omega)) heq
  have hsub : (Finset.univ.image fun t : Fin (b - a + 1) ↦ keys[a + t.1]'(by omega)) ⊆
      (keys.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.getElem_mem _, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨le_trans hlo (getElem_le_getElem_of_pairwise_lt hkeys (by omega) (by omega) (by omega)),
      le_trans (getElem_le_getElem_of_pairwise_lt hkeys (by omega) (by omega) (by omega)) hhi⟩
  calc b - a + 1
      = (Finset.univ : Finset (Fin (b - a + 1))).card := by simp
    _ = (Finset.univ.image fun t : Fin (b - a + 1) ↦ keys[a + t.1]'(by omega)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (keys.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (keys.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).length := List.toFinset_card_le _

/-- Key deterministic spacing lemma for ideal ISTs: if `c` representatives of `idealSampleRep keys`
fall in `[lo, hi]` and `B` total keys of `keys` fall in `[lo, hi]`, then
`(c - 1) * (⌊√n⌋ - 1) ≤ B`. -/
theorem rep_bucket_count_mul_le {K : Type*} [LinearOrder K] {keys : List K}
    (hkeys : keys.Pairwise (· < ·)) (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length)
    (lo hi : K) :
    let k := Nat.sqrt keys.length - 1
    let rep := idealSampleRep keys hk
    ((rep.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).length - 1) * k ≤
      (keys.filter fun y ↦ decide (lo ≤ y ∧ y ≤ hi)).length := by
  intro k rep
  set f := fun y : K ↦ decide (lo ≤ y ∧ y ≤ hi)
  set c := (rep.filter f).length
  by_cases hc : c ≤ 1
  · have : c - 1 = 0 := by omega
    rw [this, zero_mul]; exact Nat.zero_le _
  · have hc2 : 2 ≤ c := by omega
    have hrep_len : rep.length = k := idealSampleRep_length keys hk
    have hrep_pw : rep.Pairwise (· < ·) := idealSampleRep_pairwise hkeys hk
    set filt := rep.filter f
    have hfilt_len : filt.length = c := rfl
    have hfilt_sub : filt.Sublist rep := List.filter_sublist
    have hfilt_pw : filt.Pairwise (· < ·) := hrep_pw.sublist hfilt_sub
    have h0_mem : filt[0]'(by omega) ∈ rep := hfilt_sub.subset (List.getElem_mem (by omega))
    have hlast_mem : filt[c - 1]'(by omega) ∈ rep := hfilt_sub.subset (List.getElem_mem (by omega))
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i₀, hi₀, hget0⟩
    rcases List.mem_iff_getElem.mp hlast_mem with ⟨i₁, hi₁, hget1⟩
    have hi₀_k : i₀ < k := by omega
    have hi₁_k : i₁ < k := by omega
    have hi₀₁ : i₀ ≤ i₁ := by
      by_contra hlt
      have h1 := getElem_lt_getElem_of_pairwise_lt hrep_pw hi₁ hi₀ (by omega)
      rw [hget0, hget1] at h1
      have h2 := getElem_lt_getElem_of_pairwise_lt hfilt_pw
        (i := 0) (j := c - 1) (by omega) (by omega) (by omega)
      exact lt_asymm h1 h2
    have hc_le_span : c ≤ i₁ - i₀ + 1 := by
      have hsub_idx : filt.toFinset ⊆
          (Finset.Icc i₀ i₁).image
            (fun j ↦ if hj : j < rep.length then rep[j]'hj else filt[0]'(by omega)) := by
        intro y hy
        rw [List.mem_toFinset] at hy
        have hy_rep : y ∈ rep := hfilt_sub.subset hy
        rcases List.mem_iff_getElem.mp hy_rep with ⟨j, hj, rfl⟩
        rcases List.mem_iff_getElem.mp hy with ⟨t, ht, hgt⟩
        have hle0 : rep[i₀]'hi₀ ≤ rep[j]'hj := by
          rw [hget0, ← hgt]
          exact getElem_le_getElem_of_pairwise_lt hfilt_pw (by omega) ht (Nat.zero_le t)
        have hle1 : rep[j]'hj ≤ rep[i₁]'hi₁ := by
          rw [hget1, ← hgt]
          exact getElem_le_getElem_of_pairwise_lt hfilt_pw ht (by omega) (by omega)
        have hj0 : i₀ ≤ j := by
          by_contra hlt
          have := getElem_lt_getElem_of_pairwise_lt hrep_pw hj hi₀ (by omega)
          exact not_lt_of_ge hle0 this
        have hj1 : j ≤ i₁ := by
          by_contra hlt
          have := getElem_lt_getElem_of_pairwise_lt hrep_pw hi₁ hj (by omega)
          exact not_lt_of_ge hle1 this
        refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj0, hj1⟩, ?_⟩
        simp [hj]
      have hcard_f : filt.toFinset.card = c :=
        List.toFinset_card_of_nodup (nodup_of_pairwise_lt hfilt_pw)
      calc c = filt.toFinset.card := hcard_f.symm
        _ ≤ ((Finset.Icc i₀ i₁).image _).card := Finset.card_le_card hsub_idx
        _ ≤ (Finset.Icc i₀ i₁).card := Finset.card_image_le
        _ = i₁ + 1 - i₀ := Nat.card_Icc i₀ i₁
        _ = i₁ - i₀ + 1 := by omega
    have h0_f : f (filt[0]'(by omega)) = true :=
      (List.mem_filter.mp (List.getElem_mem (by omega))).2
    have h1_f : f (filt[c - 1]'(by omega)) = true :=
      (List.mem_filter.mp (List.getElem_mem (by omega))).2
    have hlo : lo ≤ keys[(i₀ + 1) * k]'(idealSampleIdx_lt hk hi₀_k) := by
      have hgi := idealSampleRep_getElem keys hk i₀ hi₀
      rw [← hgi, hget0]
      exact (of_decide_eq_true h0_f).1
    have hhi : keys[(i₁ + 1) * k]'(idealSampleIdx_lt hk hi₁_k) ≤ hi := by
      have hgi := idealSampleRep_getElem keys hk i₁ hi₁
      rw [← hgi, hget1]
      exact (of_decide_eq_true h1_f).2
    have hcnt := count_Icc_indices_le_filter_length keys lo hi ((i₀ + 1) * k) ((i₁ + 1) * k)
      (Nat.mul_le_mul_right k (by omega)) (idealSampleIdx_lt hk hi₁_k) hkeys hlo hhi
    have hdiff_mul : (c - 1) * k ≤ (i₁ + 1) * k - (i₀ + 1) * k := by
      have h1 : (i₁ + 1) * k - (i₀ + 1) * k = (i₁ - i₀) * k := by
        rw [← Nat.sub_mul]; congr 1; omega
      rw [h1]
      exact Nat.mul_le_mul_right k (by omega)
    dsimp only [f]
    exact le_trans hdiff_mul (by omega)

/-- Combined deterministic work bound for `expScanTimed` starting from an `ID` bucket entry on an
ideal-IST representative array (`main.tex:454`): if `B` total keys lie in `[b_lo, b_hi]` containing
`x`, then `(expScanTimed rep (elemRank rep b_lo) x).dag.work ≤ 2 * (B / k) + 14`. -/
theorem ideal_expScan_work_le_bucket_div {keys : List ℝ} (hkeys : keys.Pairwise (· < ·))
    (hk : (Nat.sqrt keys.length - 1) ^ 2 < keys.length) (hk_pos : 0 < Nat.sqrt keys.length - 1)
    {b_lo b_hi x : ℝ} (hlo : b_lo ≤ x) (hhi : x ≤ b_hi) :
    let k := Nat.sqrt keys.length - 1
    let rep := idealSampleRep keys hk
    (expScanTimed rep (elemRank rep b_lo) x).dag.work ≤
      2 * ((keys.filter fun y ↦ decide (b_lo ≤ y ∧ y ≤ b_hi)).length / k) + 14 := by
  intro k rep
  have hrep_pw : rep.Pairwise (· < ·) := idealSampleRep_pairwise hkeys hk
  have hexp := expScanTimed_work_le_linearScan hrep_pw (elemRank rep b_lo) x
  have hlin := (linearScanFrom_spec hrep_pw (elemRank rep b_lo) x).2
  have hmin : min (elemRank rep b_lo) rep.length = elemRank rep b_lo :=
    Nat.min_eq_left (elemRank_le_length rep b_lo)
  have hmono1 : elemRank rep b_lo ≤ elemRank rep x := elemRank_mono rep hlo
  have hmono2 : elemRank rep x ≤ elemRank rep b_hi := elemRank_mono rep hhi
  have hsub_eq := elemRank_sub_eq_filter_length hrep_pw (le_trans hlo hhi)
  have hsp := rep_bucket_count_mul_le hkeys hk b_lo b_hi
  set B := (keys.filter fun y ↦ decide (b_lo ≤ y ∧ y ≤ b_hi)).length
  set c := (rep.filter fun y ↦ decide (b_lo ≤ y ∧ y ≤ b_hi)).length
  have hc_div : c ≤ B / k + 1 := by
    have h1 : c - 1 ≤ B / k := (Nat.le_div_iff_mul_le hk_pos).mpr hsp
    omega
  have hle_bkt : (rep.filter fun y ↦ decide (b_lo < y ∧ y ≤ b_hi)).length ≤ c := by
    have : ∀ l : List ℝ, (l.filter fun y ↦ decide (b_lo < y ∧ y ≤ b_hi)).length ≤
        (l.filter fun y ↦ decide (b_lo ≤ y ∧ y ≤ b_hi)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filter_cons]
        by_cases h1 : b_lo < a ∧ a ≤ b_hi
        · have h2 : b_lo ≤ a ∧ a ≤ b_hi := ⟨le_of_lt h1.1, h1.2⟩
          simp [h1, h2]; omega
        · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · simp only [List.length_cons]; omega
          · exact ih
    exact this rep
  rw [hmin] at hlin
  omega

/-! ### Level-by-Level Sequential Search Decomposition -/

/-- Work spent at depth `ℓ` along the root-to-key sequential search path in `t` (returning `0`
once the path has terminated). -/
def seqSearchLevelCost {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (t : IST K) (x : K) (ℓ : ℕ) : ℕ :=
  match t with
  | .leaf entries _ _ _ =>
    if ℓ = 0 then nodeCost (entries.map Prod.fst) x + 1 else 0
  | .node first rest _ _ _ =>
    if ℓ = 0 then
      nodeCost (rest.map Prod.fst) x + 1
    else
      let r := elemRank (rest.map Prod.fst) x
      if h : 0 < r ∧ r ≤ rest.length then
        let e := rest[r - 1]'(by omega)
        if e.1 = x then 0 else seqSearchLevelCost nodeCost e.2.2 x (ℓ - 1)
      else
        seqSearchLevelCost nodeCost first x (ℓ - 1)
termination_by ℓ

private theorem seqSearchLevelCost_leaf {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (entries : List (K × Bool)) (s i m : ℕ) (x : K) (ℓ : ℕ) :
    seqSearchLevelCost nodeCost (.leaf entries s i m) x ℓ =
      if ℓ = 0 then nodeCost (entries.map Prod.fst) x + 1 else 0 := by
  unfold seqSearchLevelCost; rfl

private theorem seqSearchLevelCost_node {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (first : IST K) (rest : List (K × Bool × IST K)) (s i m : ℕ) (x : K) (ℓ : ℕ) :
    seqSearchLevelCost nodeCost (.node first rest s i m) x ℓ =
      if ℓ = 0 then
        nodeCost (rest.map Prod.fst) x + 1
      else
        let r := elemRank (rest.map Prod.fst) x
        if h : 0 < r ∧ r ≤ rest.length then
          let e := rest[r - 1]'(by omega)
          if e.1 = x then 0 else seqSearchLevelCost nodeCost e.2.2 x (ℓ - 1)
        else
          seqSearchLevelCost nodeCost first x (ℓ - 1) := by
  conv_lhs => unfold seqSearchLevelCost

/-- Exact level decomposition: for any depth budget `D ≥ t.height + 1`, the total sequential
search work equals the sum of per-level search costs across levels `0, ..., D - 1`. -/
theorem seqSearchWork_eq_sum_levelCost {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (t : IST K) (x : K) {D : ℕ} (hD : t.height + 1 ≤ D) :
    seqSearchWork nodeCost t x =
      ∑ ℓ ∈ Finset.range D, seqSearchLevelCost nodeCost t x ℓ := by
  induction t using IST.induction generalizing D with
  | hleaf entries s i m =>
    obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    rw [Finset.sum_range_succ', seqSearchWork_leaf, seqSearchLevelCost_leaf]
    have h0 : ∀ ℓ ∈ Finset.range D',
        seqSearchLevelCost nodeCost (.leaf entries s i m) x (ℓ + 1) = 0 := fun ℓ _ ↦ by
      rw [seqSearchLevelCost_leaf]; simp
    rw [Finset.sum_eq_zero h0, zero_add]
    simp
  | hnode first rest s i m ihf ihr =>
    obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    rw [Finset.sum_range_succ', seqSearchWork_node, seqSearchLevelCost_node]
    simp only [↓reduceIte]
    have htail :
        ∀ ℓ ∈ Finset.range D',
          seqSearchLevelCost nodeCost (.node first rest s i m) x (ℓ + 1) =
            let r := elemRank (rest.map Prod.fst) x
            if h : 0 < r ∧ r ≤ rest.length then
              let e := rest[r - 1]'(by omega)
              if e.1 = x then 0 else seqSearchLevelCost nodeCost e.2.2 x ℓ
            else
              seqSearchLevelCost nodeCost first x ℓ := by
      intro ℓ _
      rw [seqSearchLevelCost_node]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl htail]
    dsimp only
    split_ifs with hr hhit
    · simp
    · have hchild_mem : rest[elemRank (rest.map Prod.fst) x - 1]'(by omega) ∈ rest :=
        List.getElem_mem _
      have hht_lt : (rest[elemRank (rest.map Prod.fst) x - 1]'(by omega)).2.2.height <
          (IST.node first rest s i m).height :=
        IST.height_child_lt (by
          simp only [IST.children_node, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, hchild_mem, rfl⟩)
      rw [← ihr _ hchild_mem (by omega), add_comm]
    · have hht_lt : first.height < (IST.node first rest s i m).height :=
        IST.height_child_lt (by simp)
      rw [← ihf (by omega), add_comm]

/-! ### Expected `O(1)` Node Cost & Expected `O(m log log n)` Batch Work (`main.tex:454, 832`) -/

/-- Linearity-of-expectation bound for the bucket occupancy count of `n` random keys whose
marginals satisfy the smooth-density bucket bound `≤ d * n^(-1/2)`. -/
theorem expected_bucket_count_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (d : ℝ) (X : Fin n → Ω → ℝ) (b_lo b_hi : ℝ)
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hmarg : ∀ i : Fin n, P.real {ω | X i ω ∈ Set.Icc b_lo b_hi} ≤
      d * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    ∫ ω, ((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card : ℝ) ∂P ≤
      d * Real.sqrt (n : ℝ) := by
  have hsum_eq : ∀ ω,
      ((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card : ℝ) =
        ∑ i : Fin n, ({ω' | X i ω' ∈ Set.Icc b_lo b_hi} : Set Ω).indicator 1 ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Set.indicator]
  simp_rw [hsum_eq]
  have hint : ∀ i : Fin n,
      Integrable (({ω' | X i ω' ∈ Set.Icc b_lo b_hi} : Set Ω).indicator (1 : Ω → ℝ)) P := by
    intro i
    have hms : MeasurableSet {ω' | X i ω' ∈ Set.Icc b_lo b_hi} :=
      measurableSet_Icc.preimage (hmeas i)
    exact (integrable_const (1 : ℝ)).indicator hms
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin n,
      ∫ ω, ({ω' | X i ω' ∈ Set.Icc b_lo b_hi} : Set Ω).indicator 1 ω ∂P ≤
        d * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro i
    have hms : MeasurableSet {ω' | X i ω' ∈ Set.Icc b_lo b_hi} :=
      measurableSet_Icc.preimage (hmeas i)
    rw [MeasureTheory.integral_indicator_one hms]
    exact hmarg i
  have hsum_le :
      ∑ i : Fin n,
        ∫ ω, ({ω' | X i ω' ∈ Set.Icc b_lo b_hi} : Set Ω).indicator 1 ω ∂P ≤
      ∑ _i : Fin n, d * ((n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hsimp : (n : ℝ) * (d * (n : ℝ) ^ (-(1 / 2 : ℝ))) = d * Real.sqrt (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hn_pos)]
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    field_simp [hne]
    rw [sq, hsq]
    ring
  linarith

/-- Expected `O(1)` per-node interpolation scan work under a smooth density (`main.tex:454`):
for `n ≥ 9` keys with smooth bucket marginals (`≤ d * n^(-1/2)`), any random node cost bounded
pointwise by `2 * (B(ω) / (⌊√n⌋ - 1)) + 14` (as proved deterministically by
`ideal_expScan_work_le_bucket_div`) has expectation `≤ 4 * d + 14` — independent of `n`! -/
theorem expected_ideal_node_expScan_work_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 9 ≤ n) {d : ℝ} (hd : 0 ≤ d) (X : Fin n → Ω → ℝ) (b_lo b_hi : ℝ)
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hmarg : ∀ i : Fin n, P.real {ω | X i ω ∈ Set.Icc b_lo b_hi} ≤
      d * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
    (nodeWork : Ω → ℕ) (hint_w : Integrable (fun ω ↦ (nodeWork ω : ℝ)) P)
    (hbound : ∀ ω, nodeWork ω ≤
      2 * ((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card /
        (Nat.sqrt n - 1)) + 14) :
    ∫ ω, (nodeWork ω : ℝ) ∂P ≤ 4 * d + 14 := by
  set k := Nat.sqrt n - 1
  have hsqrt_ge3 : 3 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hk_pos : 0 < k := by omega
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hsqrt_le_2k : Real.sqrt (n : ℝ) ≤ 2 * (k : ℝ) := by
    have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n; nlinarith
    have hsq2 : (Nat.sqrt n + 1) ^ 2 ≤ (2 * k) ^ 2 := by
      have : Nat.sqrt n + 1 ≤ 2 * k := by omega
      exact Nat.pow_le_pow_left this 2
    have hn_le : (n : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      have : n ≤ (2 * k) ^ 2 := le_trans (le_of_lt hlt) hsq2
      exact_mod_cast this
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((2 * (k : ℝ)) ^ 2) := Real.sqrt_le_sqrt hn_le
      _ = 2 * (k : ℝ) := Real.sqrt_sq (by linarith)
  set B : Ω → ℝ := fun ω ↦
    ((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card : ℝ)
  have hint_B : Integrable B P := by
    have hsum_eq : B = fun ω ↦
        ∑ i : Fin n, ({ω' | X i ω' ∈ Set.Icc b_lo b_hi} : Set Ω).indicator 1 ω := by
      ext ω
      simp only [B, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Set.indicator]
    rw [hsum_eq]
    refine MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_Icc.preimage (hmeas i))
  have hpt : ∀ ω, (nodeWork ω : ℝ) ≤ (2 / (k : ℝ)) * B ω + 14 := by
    intro ω
    have h1 : (nodeWork ω : ℝ) ≤
        2 * (((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card / k : ℕ) : ℝ) +
          14 := by
      have hb := hbound ω
      exact_mod_cast hb
    have hdiv :
        (((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card / k : ℕ) : ℝ) ≤
        B ω / (k : ℝ) := by
      rw [le_div_iff₀ hk_real_pos]
      dsimp only [B]
      have hmul :
          ((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card / k) * k ≤
            (Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card :=
        Nat.div_mul_le_self _ k
      exact_mod_cast hmul
    calc (nodeWork ω : ℝ)
        ≤ 2 * (((Finset.univ.filter fun i : Fin n ↦ X i ω ∈ Set.Icc b_lo b_hi).card / k : ℕ) : ℝ) +
            14 := h1
      _ ≤ 2 * (B ω / (k : ℝ)) + 14 := by linarith
      _ = (2 / (k : ℝ)) * B ω + 14 := by ring
  have hint_rhs : Integrable (fun ω ↦ (2 / (k : ℝ)) * B ω + 14) P :=
    (hint_B.const_mul _).add (integrable_const _)
  have hint_le : ∫ ω, (nodeWork ω : ℝ) ∂P ≤ ∫ ω, ((2 / (k : ℝ)) * B ω + 14) ∂P :=
    MeasureTheory.integral_mono hint_w hint_rhs hpt
  rw [MeasureTheory.integral_add (hint_B.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, one_mul] at hint_le
  have hEB : ∫ ω, B ω ∂P ≤ d * Real.sqrt (n : ℝ) :=
    expected_bucket_count_le P (by omega) d X b_lo b_hi hmeas hmarg
  have h2k_nonneg : 0 ≤ 2 / (k : ℝ) := by positivity
  have hmul_le : (2 / (k : ℝ)) * (∫ ω, B ω ∂P) ≤ 4 * d := by
    calc (2 / (k : ℝ)) * (∫ ω, B ω ∂P)
        ≤ (2 / (k : ℝ)) * (d * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hEB h2k_nonneg
      _ ≤ (2 / (k : ℝ)) * (d * (2 * (k : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le_2k hd) h2k_nonneg
      _ = 4 * d := by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
          field_simp [hk_ne]
          ring
  linarith

/-- Expected `O(log log n)` sequential search work in a random ideal IST of size `n`
(`main.tex:454`): derived directly from `IsIdealIST.height_le` (`O(log log n)` height) and
per-level `O(1)` expected node search cost `≤ C₀ + 1`. -/
theorem expected_seqSearchWork_le_loglog {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {H n : ℕ} (hH : 3 ≤ H) {C₀ : ℝ}
    (nodeCost : List ℝ → ℝ → ℕ)
    (T : Ω → IST ℝ) (q : Ω → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (hint_level : ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ)) P)
    (hexp_level : ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      ∫ ω, (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ) ∂P ≤ C₀ + 1) :
    ∫ ω, (seqSearchWork nodeCost (T ω) (q ω) : ℝ) ∂P ≤
      ((Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6 : ℕ) : ℝ) * (C₀ + 1) := by
  set D := Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6
  have hpt : ∀ ω, (seqSearchWork nodeCost (T ω) (q ω) : ℝ) =
      ∑ ℓ ∈ Finset.range D, (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ) := by
    intro ω
    have hht : (T ω).height + 1 ≤ D := by
      have h1 := (hideal ω).1.height_le hH
      rw [(hideal ω).2] at h1
      omega
    rw [seqSearchWork_eq_sum_levelCost nodeCost (T ω) (q ω) hht, Nat.cast_sum]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum (Finset.range D)
    fun ℓ hℓ ↦ hint_level ℓ (Finset.mem_range.mp hℓ)]
  calc ∑ ℓ ∈ Finset.range D, ∫ ω, (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ) ∂P
      ≤ ∑ _ℓ ∈ Finset.range D, (C₀ + 1) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ hexp_level ℓ (Finset.mem_range.mp hℓ)
    _ = (D : ℝ) * (C₀ + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem integrable_seqSearchWork_of_ideal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {H n : ℕ} (hH : 3 ≤ H) (nodeCost : List ℝ → ℝ → ℕ)
    (T : Ω → IST ℝ) (q : Ω → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (hint_level : ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ)) P) :
    Integrable (fun ω ↦ (seqSearchWork nodeCost (T ω) (q ω) : ℝ)) P := by
  set D := Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6
  have heq : (fun ω ↦ (seqSearchWork nodeCost (T ω) (q ω) : ℝ)) =
      fun ω ↦ ∑ ℓ ∈ Finset.range D, (seqSearchLevelCost nodeCost (T ω) (q ω) ℓ : ℝ) := by
    ext ω
    have hht : (T ω).height + 1 ≤ D := by
      have h1 := (hideal ω).1.height_le hH
      rw [(hideal ω).2] at h1
      omega
    rw [seqSearchWork_eq_sum_levelCost nodeCost (T ω) (q ω) hht, Nat.cast_sum]
  rw [heq]
  exact MeasureTheory.integrable_finsetSum (Finset.range D)
    fun ℓ hℓ ↦ hint_level ℓ (Finset.mem_range.mp hℓ)

private theorem expected_batch_work_of_seq_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {H n m : ℕ} (hH : 3 ≤ H) {C₀ : ℝ} {C K : ℕ}
    (nodeCost : List ℝ → ℝ → ℕ)
    (T : Ω → IST ℝ) (Q : Ω → Fin m → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (work : Ω → ℕ) (hint_work : Integrable (fun ω ↦ (work ω : ℝ)) P)
    (hpt_nat : ∀ ω, work ω ≤
      C * ((List.ofFn (Q ω)).map (seqSearchWork nodeCost (T ω))).sum + K)
    (hint_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ)) P)
    (hexp_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      ∫ ω, (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ) ∂P ≤ C₀ + 1) :
    ∫ ω, (work ω : ℝ) ∂P ≤
      (C : ℝ) * (m : ℝ) * ((Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6 : ℕ) : ℝ) * (C₀ + 1) +
        (K : ℝ) := by
  set D := Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6
  have hint_seq : ∀ j : Fin m,
      Integrable (fun ω ↦ (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ)) P :=
    fun j ↦ integrable_seqSearchWork_of_ideal P hH nodeCost T (fun ω ↦ Q ω j) hideal
      (hint_level j)
  have hpt : ∀ ω, (work ω : ℝ) ≤
      (C : ℝ) * (∑ j : Fin m, (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ)) + (K : ℝ) := by
    intro ω
    have hw := hpt_nat ω
    have hsum_eq :
        ((List.ofFn (Q ω)).map (seqSearchWork nodeCost (T ω))).sum =
          ∑ j : Fin m, seqSearchWork nodeCost (T ω) (Q ω j) := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [hsum_eq] at hw
    have hw_r : (work ω : ℝ) ≤
        (C * (∑ j : Fin m, seqSearchWork nodeCost (T ω) (Q ω j)) + K : ℕ) := by
      exact_mod_cast hw
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hw_r
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin m, (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ)) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_seq j
  have hint_rhs :
      Integrable (fun ω ↦
        (C : ℝ) * (∑ j : Fin m, (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ)) + (K : ℝ)) P :=
    (hint_sum.const_mul _).add (integrable_const _)
  have hmono := MeasureTheory.integral_mono hint_work hint_rhs hpt
  rw [MeasureTheory.integral_add (hint_sum.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_seq j,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul] at hmono
  have hsum_le :
      ∑ j : Fin m, ∫ ω, (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ) ∂P ≤
        (m : ℝ) * ((D : ℝ) * (C₀ + 1)) := by
    calc ∑ j : Fin m, ∫ ω, (seqSearchWork nodeCost (T ω) (Q ω j) : ℝ) ∂P
        ≤ ∑ _j : Fin m, (D : ℝ) * (C₀ + 1) :=
          Finset.sum_le_sum fun j _ ↦
            expected_seqSearchWork_le_loglog P hH nodeCost T (fun ω ↦ Q ω j) hideal
              (hint_level j) (hexp_level j)
      _ = (m : ℝ) * ((D : ℝ) * (C₀ + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg C)
  linarith

/-- Expected `O(m log log n)` work of `containsBatchedTimed` on random ideal ISTs of size `n`
(`main.tex:454, 832`): derived from `IsIdealIST.height_le`, `work_containsBatchedTimed_le`, and
`O(1)` expected per-level node search cost `≤ C₀ + 1`. -/
theorem expected_containsBatched_work_le_loglog {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {H n m : ℕ} (hH : 3 ≤ H) {C₀ : ℝ}
    (approxPos : List ℝ → ℝ → ℕ) (nodeCost : List ℝ → ℝ → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    (T : Ω → IST ℝ) (Q : Ω → Fin m → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (hsorted : ∀ ω, (List.ofFn (Q ω)).Pairwise (· < ·))
    (hint_work : Integrable (fun ω ↦
      ((containsBatchedTimed approxPos (T ω) (List.ofFn (Q ω))).dag.work : ℝ)) P)
    (hint_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ)) P)
    (hexp_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      ∫ ω, (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ) ∂P ≤ C₀ + 1) :
    ∫ ω, ((containsBatchedTimed approxPos (T ω) (List.ofFn (Q ω))).dag.work : ℝ) ∂P ≤
      155 * (m : ℝ) * ((Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6 : ℕ) : ℝ) * (C₀ + 1) + 1 := by
  simpa using expected_batch_work_of_seq_bound P hH (C := 155) (K := 1) nodeCost T Q hideal
    (fun ω ↦ (containsBatchedTimed approxPos (T ω) (List.ofFn (Q ω))).dag.work) hint_work
    (fun ω ↦ work_containsBatchedTimed_le approxPos nodeCost hcost (hideal ω).1.valid (hsorted ω))
    hint_level hexp_level

/-- Expected `O(m log log n)` amortized work of `insertBatchedTimed` on random ideal ISTs of size
`n` (`main.tex:454, 832`): derived from `IsIdealIST.height_le`, `work_insertBatchedTimed_le`, and
`O(1)` expected per-level node search cost `≤ C₀ + 1`. -/
theorem expected_insertBatched_amortized_work_le_loglog {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {H p q n m : ℕ} (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q) {C₀ : ℝ}
    (approxPos : List ℝ → ℝ → ℕ) (nodeCost : List ℝ → ℝ → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    (T : Ω → IST ℝ) (Q : Ω → Fin m → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (hsorted : ∀ ω, (List.ofFn (Q ω)).Pairwise (· < ·))
    (hint_work : Integrable (fun ω ↦
      (((insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
        potentialCoeff p q *
          (insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential : ℕ) : ℝ)) P)
    (hint_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ)) P)
    (hexp_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      ∫ ω, (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ) ∂P ≤ C₀ + 1) :
    let C : ℝ := (330 * H + 480 + 2 * potentialCoeff p q : ℕ)
    ∫ ω,
      (((insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
        potentialCoeff p q *
          (insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential : ℕ) : ℝ) ∂P ≤
      C * (m : ℝ) * ((Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6 : ℕ) : ℝ) * (C₀ + 1) + 10 := by
  simpa using expected_batch_work_of_seq_bound P hH
    (C := 330 * H + 480 + 2 * potentialCoeff p q) (K := 10) nodeCost T Q hideal
    (fun ω ↦ (insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
      potentialCoeff p q *
        (insertBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential)
    hint_work (fun ω ↦ by
      have hw := work_insertBatchedTimed_le hH hp hpq approxPos nodeCost hcost
        ((hideal ω).1.isMaintained hH) (hsorted ω)
      dsimp only at hw
      rw [(hideal ω).1.potential_eq_zero, mul_zero, zero_add] at hw
      exact hw)
    hint_level hexp_level

/-- Expected `O(m log log n)` amortized work of `removeBatchedTimed` on random ideal ISTs of size
`n` (`main.tex:454, 832`): derived from `IsIdealIST.height_le`, `work_removeBatchedTimed_le`, and
`O(1)` expected per-level node search cost `≤ C₀ + 1`. -/
theorem expected_removeBatched_amortized_work_le_loglog {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {H p q n m : ℕ} (hH : 3 ≤ H) (hp : 0 < p) (hpq : p < q) {C₀ : ℝ}
    (approxPos : List ℝ → ℝ → ℕ) (nodeCost : List ℝ → ℝ → ℕ)
    (hcost : ∀ rep x, (expScanTimed rep (approxPos rep x) x).dag.work ≤ nodeCost rep x)
    (T : Ω → IST ℝ) (Q : Ω → Fin m → ℝ)
    (hideal : ∀ ω, IsIdealIST H (T ω) ∧ (T ω).liveSize = n)
    (hsorted : ∀ ω, (List.ofFn (Q ω)).Pairwise (· < ·))
    (hint_work : Integrable (fun ω ↦
      (((removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
        potentialCoeff p q *
          (removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential : ℕ) : ℝ)) P)
    (hint_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      Integrable (fun ω ↦ (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ)) P)
    (hexp_level : ∀ j : Fin m, ∀ ℓ < Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6,
      ∫ ω, (seqSearchLevelCost nodeCost (T ω) (Q ω j) ℓ : ℝ) ∂P ≤ C₀ + 1) :
    let C : ℝ := (330 * H + 480 + 2 * potentialCoeff p q : ℕ)
    ∫ ω,
      (((removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
        potentialCoeff p q *
          (removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential : ℕ) : ℝ) ∂P ≤
      C * (m : ℝ) * ((Nat.clog 2 (Nat.clog 2 (n + 2) + 1) + 6 : ℕ) : ℝ) * (C₀ + 1) + 10 := by
  simpa using expected_batch_work_of_seq_bound P hH
    (C := 330 * H + 480 + 2 * potentialCoeff p q) (K := 10) nodeCost T Q hideal
    (fun ω ↦ (removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).dag.work +
      potentialCoeff p q *
        (removeBatchedTimed H p q approxPos (T ω) (List.ofFn (Q ω))).val.potential)
    hint_work (fun ω ↦ by
      have hw := work_removeBatchedTimed_le hH hp hpq approxPos nodeCost hcost
        ((hideal ω).1.isMaintained hH) (hsorted ω)
      dsimp only at hw
      rw [(hideal ω).1.potential_eq_zero, mul_zero, zero_add] at hw
      exact hw)
    hint_level hexp_level

end

end Papers.arxiv_2306_13785
