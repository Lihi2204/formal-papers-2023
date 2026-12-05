module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2301_00367.LoebMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.MetricSpace.Basic

/-!
# Lebesgue Measure from Loeb Measure on the Hyperfinite Time Line

This module formalizes Subsection 4.6 (, Theorem 4.13) of Hrbacek and Katz
(`arXiv:2301.00367`), constructing the Lebesgue measure on `[0, 1]` as the pushforward of the Loeb
measure on the hyperfinite time line $\mathcal{T}_n = \{ k / n \mid 0 \le k \le n \}$ along the
standard part map, together with the full converse (Albeverio et al., Proposition 3.2.5).

## Main declarations

- `Papers.arxiv_2301_00367.hyperfiniteTimeLine`: internal uniform counting probability space on
  $\mathcal{T}_n = \{ k / n \mid 0 \le k \le n \} \subseteq [0, 1]$.
- `Papers.arxiv_2301_00367.loebStMap`, `Papers.arxiv_2301_00367.bulletSet`: standard part
  map `loebCarrier U hyperfiniteTimeLine → Set.Icc (0 : ℝ) 1` and preimage ${}^{\bullet}\!A$.
- `Papers.arxiv_2301_00367.loebLebesgueSet`,
  `Papers.arxiv_2301_00367.loebLebesgueMeasure`: the $\sigma$-algebra $\mathcal{L}$ and
  measure $\ell$ on `[0, 1]`.
- `Papers.arxiv_2301_00367.loebLebesgueMeasure_borel_eq_volume`: every Borel subset of `[0, 1]`
  lies in `loebLebesgueSet U hU` with `loebLebesgueMeasure U hU A = volume (Subtype.val '' A)`.
- `Papers.arxiv_2301_00367.mem_loebLebesgueSet_iff_nullMeasurableSet`,
  `Papers.arxiv_2301_00367.loebLebesgueMeasure_eq_volume`: full characterization (Theorem 4.13
  and Albeverio et al. Proposition 3.2.5) identifying `loebLebesgueSet` and `loebLebesgueMeasure`
  with Lebesgue measurable sets and Lebesgue measure on `[0, 1]`.

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Subsection 4.6 (, lines 1116–1182): Theorem 4.13 (`\cT`, `${}^{\bullet}\!A$`,
    `$\cL$`, `$\ell$`) and Albeverio et al. Proposition 3.2.5.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Function Topology Papers.arxiv_2301_00367

namespace Papers.arxiv_2301_00367

/-! ### Hyperfinite Time Line -/

private noncomputable def hyperfiniteGridPoint (n : ℕ) (k : Fin (n + 1)) : Set.Icc (0 : ℝ) 1 :=
  if hn : n = 0 then ⟨0, by norm_num, by norm_num⟩
  else ⟨(k : ℝ) / (n : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2))⟩

private lemma hyperfiniteGridPoint_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (hyperfiniteGridPoint n) := by
  intro k₁ k₂ hEq
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hval := congrArg Subtype.val hEq
  simp only [hyperfiniteGridPoint, hne, ↓reduceDIte] at hval
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hn_pos.ne').mp hval))

private def hyperfiniteGrid (n : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  if n = 0 then {⟨0, by norm_num, by norm_num⟩}
  else { x : Set.Icc (0 : ℝ) 1 | ∃ k ≤ n, (x : ℝ) = (k : ℝ) / (n : ℝ) }

private lemma hyperfiniteGrid_eq_range {n : ℕ} (hn : 1 ≤ n) :
    hyperfiniteGrid n = Set.range (hyperfiniteGridPoint n) := by
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  ext x
  simp only [hyperfiniteGrid, hne, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨k, hkn, hxk⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, Subtype.ext (by simp [hyperfiniteGridPoint, hne, hxk])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, Nat.le_of_lt_succ k.2, by simp [hyperfiniteGridPoint, hne]⟩

private lemma hyperfiniteGrid_finite (n : ℕ) : (hyperfiniteGrid n).Finite := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp [hyperfiniteGrid]
  · rw [hyperfiniteGrid_eq_range (Nat.pos_of_ne_zero hne)]
    exact Set.finite_range _

private lemma hyperfiniteGrid_ncard {n : ℕ} (hn : 1 ≤ n) :
    (hyperfiniteGrid n).ncard = n + 1 := by
  rw [hyperfiniteGrid_eq_range hn, Set.ncard_range_of_injective (hyperfiniteGridPoint_injective hn),
    Nat.card_fin]

/-- The hyperfinite time line $\mathcal{T}_n = \{ k / n \mid 0 \le k \le n \} \subseteq [0, 1]$
equipped with the discrete internal probability counting measure. -/
noncomputable def hyperfiniteTimeLine : InternalFinAddMeasure (Set.Icc (0 : ℝ) 1) ℕ where
  Ω := hyperfiniteGrid
  algebra n := { X | X ⊆ hyperfiniteGrid n }
  subset_Ω _ _ hX := hX
  empty_mem _ := Set.empty_subset _
  Ω_mem _ := Set.Subset.rfl
  inter_mem _ _ hX _ _ := Set.inter_subset_left.trans hX
  sdiff_mem _ _ _ := Set.sdiff_subset
  μ n X := (X.ncard : ℝ≥0∞) / ((hyperfiniteGrid n).ncard : ℝ≥0∞)
  μ_empty n := by simp
  μ_union n X hX Y hY hdisj := by
    have hXf := (hyperfiniteGrid_finite n).subset hX
    have hYf := (hyperfiniteGrid_finite n).subset hY
    rw [Set.ncard_union_eq hdisj hXf hYf, Nat.cast_add, ENNReal.add_div]

@[simp]
theorem hyperfiniteTimeLine_univ {n : ℕ} (hn : 1 ≤ n) :
    hyperfiniteTimeLine.μ n (hyperfiniteTimeLine.Ω n) = 1 := by
  change ((hyperfiniteGrid n).ncard : ℝ≥0∞) / ((hyperfiniteGrid n).ncard : ℝ≥0∞) = 1
  rw [hyperfiniteGrid_ncard hn]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _)

/-! ### Standard Part Map, Bullet Preimages, and Loeb Lebesgue Space -/

section LoebLebesgueDefs

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ).IsCountablyIncomplete)

private lemma mem_nearstandard_Icc (x : Filter.Germ (U : Filter ℕ) (Set.Icc (0 : ℝ) 1)) :
    x ∈ U.nearstandard (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨r, -, hr⟩ := isCompact_univ.forall_mem_starSet_exists_mem_monadSet U x (by simp)
  exact U.mem_nearstandard_of_mem_monadSet hr

private noncomputable abbrev loebMk (f : ℕ → Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ hyperfiniteTimeLine.Ω n) :
    loebCarrier U hyperfiniteTimeLine :=
  loebCarrier.mk (f : Filter.Germ (U : Filter ℕ) (Set.Icc (0 : ℝ) 1)) hf

/-- The standard part map `loebCarrier U hyperfiniteTimeLine → Set.Icc (0 : ℝ) 1`. -/
noncomputable def loebStMap (x : loebCarrier U hyperfiniteTimeLine) : Set.Icc (0 : ℝ) 1 :=
  U.st (loebCarrier.val x)

/-- Definitional unfolding of `loebStMap`. -/
lemma loebStMap_def (x : loebCarrier U hyperfiniteTimeLine) :
    loebStMap U x = U.st (loebCarrier.val x) := by
  rfl

private lemma tendsto_loebStMap {f : ℕ → Set.Icc (0 : ℝ) 1}
    (hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ hyperfiniteTimeLine.Ω n) :
    Filter.Tendsto f (U : Filter ℕ) (𝓝 (loebStMap U (loebMk U f hf))) := by
  have hval : loebCarrier.val (loebMk U f hf) =
      (f : Filter.Germ (U : Filter ℕ) (Set.Icc (0 : ℝ) 1)) :=
    loebCarrier.val_mk (f : Filter.Germ (U : Filter ℕ) (Set.Icc (0 : ℝ) 1)) hf
  rw [loebStMap_def, hval]
  exact (U.coe_mem_monadSet_iff_tendsto_nhds f).mp
    (U.st_mem_monadSet (mem_nearstandard_Icc U _))

/-- The bullet preimage ${}^{\bullet}\!A = (\mathrm{st})^{-1}(A)$ inside
`loebCarrier U hyperfiniteTimeLine`. -/
noncomputable def bulletSet (A : Set (Set.Icc (0 : ℝ) 1)) :
    Set (loebCarrier U hyperfiniteTimeLine) :=
  loebStMap U ⁻¹' A

@[simp]
lemma mem_bulletSet_iff {A : Set (Set.Icc (0 : ℝ) 1)} {x : loebCarrier U hyperfiniteTimeLine} :
    x ∈ bulletSet U A ↔ loebStMap U x ∈ A := by
  rfl

/-- The Loeb Lebesgue $\sigma$-algebra $\mathcal{L}$ on `[0, 1]`. -/
def loebLebesgueSet : Set (Set (Set.Icc (0 : ℝ) 1)) :=
  { A | MeasureTheory.NullMeasurableSet (bulletSet U A)
    (loebPreMeasure U hyperfiniteTimeLine hU) }

lemma mem_loebLebesgueSet_iff {A : Set (Set.Icc (0 : ℝ) 1)} :
    A ∈ loebLebesgueSet U hU ↔
      MeasureTheory.NullMeasurableSet (bulletSet U A)
        (loebPreMeasure U hyperfiniteTimeLine hU) := by
  rfl

/-- The Loeb Lebesgue measure $\ell(A) = \widehat{m}({}^{\bullet}\!A)$ on `[0, 1]`. -/
noncomputable def loebLebesgueMeasure (A : Set (Set.Icc (0 : ℝ) 1)) : ℝ≥0∞ :=
  loebMeasure U hyperfiniteTimeLine hU (bulletSet U A)

lemma loebLebesgueMeasure_def (A : Set (Set.Icc (0 : ℝ) 1)) :
    loebLebesgueMeasure U hU A =
      loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U A) :=
  loebMeasure_apply hU (bulletSet U A)

theorem loebPreMeasure_hyperfiniteTimeLine_univ :
    loebPreMeasure U hyperfiniteTimeLine hU Set.univ = 1 := by
  rw [loebPreMeasure_univ]
  have hge : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n :=
    (isCountablyIncomplete_nat_le_atTop hU) (Filter.mem_atTop 1)
  have hconst : ((fun n ↦ hyperfiniteTimeLine.μ n (hyperfiniteTimeLine.Ω n)) :
      Filter.Germ (U : Filter ℕ) ℝ≥0∞) = ((1 : ℝ≥0∞) : Filter.Germ (U : Filter ℕ) ℝ≥0∞) :=
    Filter.Germ.coe_eq.mpr (hge.mono fun _ hn ↦ hyperfiniteTimeLine_univ hn)
  rw [hconst]
  exact U.st_const (1 : ℝ≥0∞)

theorem loebLebesgueSet_empty : ∅ ∈ loebLebesgueSet U hU := by
  simp [loebLebesgueSet, bulletSet]

theorem loebLebesgueSet_univ : Set.univ ∈ loebLebesgueSet U hU := by
  simp [loebLebesgueSet, bulletSet]

theorem loebLebesgueSet_compl {A : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) : Aᶜ ∈ loebLebesgueSet U hU := by
  simpa only [loebLebesgueSet, Set.mem_ofPred_eq, bulletSet, Set.preimage_compl] using hA.compl

theorem loebLebesgueSet_iUnion {A : ℕ → Set (Set.Icc (0 : ℝ) 1)}
    (hA : ∀ k, A k ∈ loebLebesgueSet U hU) : (⋃ k, A k) ∈ loebLebesgueSet U hU := by
  simpa only [loebLebesgueSet, Set.mem_ofPred_eq, bulletSet, Set.preimage_iUnion] using
    MeasureTheory.NullMeasurableSet.iUnion (μ := loebPreMeasure U hyperfiniteTimeLine hU)
      fun k ↦ hA k

theorem loebLebesgueSet_union {A B : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) (hB : B ∈ loebLebesgueSet U hU) :
    A ∪ B ∈ loebLebesgueSet U hU := by
  simpa only [loebLebesgueSet, Set.mem_ofPred_eq, bulletSet, Set.preimage_union] using hA.union hB

theorem loebLebesgueSet_sdiff {A B : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) (hB : B ∈ loebLebesgueSet U hU) :
    A \ B ∈ loebLebesgueSet U hU := by
  simpa only [loebLebesgueSet, Set.mem_ofPred_eq, bulletSet, Set.preimage_sdiff] using hA.diff hB

theorem loebLebesgueMeasure_empty : loebLebesgueMeasure U hU ∅ = 0 := by
  simp [loebLebesgueMeasure_def, bulletSet]

theorem loebLebesgueMeasure_univ : loebLebesgueMeasure U hU Set.univ = 1 := by
  rw [loebLebesgueMeasure_def, bulletSet, Set.preimage_univ]
  exact loebPreMeasure_hyperfiniteTimeLine_univ U hU

theorem loebLebesgueMeasure_iUnion {A : ℕ → Set (Set.Icc (0 : ℝ) 1)}
    (hA : ∀ k, A k ∈ loebLebesgueSet U hU) (hdisj : Pairwise (Disjoint on A)) :
    loebLebesgueMeasure U hU (⋃ k, A k) = ∑' k, loebLebesgueMeasure U hU (A k) := by
  simp only [loebLebesgueMeasure_def, bulletSet, Set.preimage_iUnion]
  exact MeasureTheory.measure_iUnion₀ (μ := loebPreMeasure U hyperfiniteTimeLine hU)
    (fun i j hij ↦ ((hdisj hij).preimage _).aedisjoint) fun k ↦ hA k

theorem loebLebesgueMeasure_mono {A B : Set (Set.Icc (0 : ℝ) 1)} (hsub : A ⊆ B) :
    loebLebesgueMeasure U hU A ≤ loebLebesgueMeasure U hU B := by
  rw [loebLebesgueMeasure_def, loebLebesgueMeasure_def]
  exact MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU)
    (Set.preimage_mono hsub)

theorem loebLebesgueMeasure_union_le (A B : Set (Set.Icc (0 : ℝ) 1)) :
    loebLebesgueMeasure U hU (A ∪ B) ≤
      loebLebesgueMeasure U hU A + loebLebesgueMeasure U hU B := by
  simp only [loebLebesgueMeasure_def, bulletSet, Set.preimage_union]
  exact MeasureTheory.measure_union_le (μ := loebPreMeasure U hyperfiniteTimeLine hU) _ _

end LoebLebesgueDefs

/-! ### Measures of Open Intervals, Singletons, and Borel Sets -/

section IntervalsAndBorel

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ).IsCountablyIncomplete)

/-- Internal open interval on the hyperfinite time line $\mathcal{T}_n$. -/
noncomputable def loebGridInterval (u v : ℝ) (n : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  hyperfiniteTimeLine.Ω n ∩ { x : Set.Icc (0 : ℝ) 1 | u < (x : ℝ) ∧ (x : ℝ) < v }

lemma loebGridInterval_mem_algebra (u v : ℝ) (n : ℕ) :
    loebGridInterval u v n ∈ hyperfiniteTimeLine.algebra n :=
  Set.inter_subset_left

/-- Open interval inside `[0, 1]`. -/
def IooSub (u v : ℝ) : Set (Set.Icc (0 : ℝ) 1) :=
  { x | u < (x : ℝ) ∧ (x : ℝ) < v }

@[simp]
lemma mem_IooSub_iff {u v : ℝ} {x : Set.Icc (0 : ℝ) 1} :
    x ∈ IooSub u v ↔ u < (x : ℝ) ∧ (x : ℝ) < v := by
  rfl

private lemma tendsto_linear_div_add_one (c d : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (c * n + d) / ((n : ℝ) + 1)) Filter.atTop (𝓝 c) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) :=
      Filter.Eventually.of_forall fun n ↦ by field_simp; ring
    rw [Filter.tendsto_congr' h1]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : ∀ n : ℕ, (c * n + d) / ((n : ℝ) + 1) =
      c * ((n : ℝ) / ((n : ℝ) + 1)) + d / ((n : ℝ) + 1) := fun n ↦ by ring
  simpa [heq] using (tendsto_const_nhds.mul hratio).add hinv

private lemma exists_nat_one_div_le_ennreal {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ m : ℕ, 1 / ((m : ℝ≥0∞) + 1) ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨0, le_top⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε htop)
    refine ⟨m, ?_⟩
    have h1 : (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_natCast]
    rw [h1, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hm.le

private lemma loebGridInterval_ncard_upper {u v : ℝ} (huv : u ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    ((loebGridInterval u v n).ncard : ℝ) ≤ (v - u) * n + 1 := by
  let S : Finset ℤ := Finset.Ico (Int.floor (u * n) + 1) (Int.ceil (v * n))
  let φ : Set.Icc (0 : ℝ) 1 → ℤ := fun x ↦ Int.floor ((x : ℝ) * n)
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : φ '' loebGridInterval u v n ⊆ (S : Set ℤ) := by
    rintro z ⟨x, ⟨hxΩ, hxu, hxv⟩, rfl⟩
    simp only [hyperfiniteTimeLine, hyperfiniteGrid, hne, ↓reduceIte, Set.mem_ofPred_eq] at hxΩ
    obtain ⟨k, _, hxk⟩ := hxΩ
    have hmul : (x : ℝ) * n = (k : ℝ) := by
      rw [hxk, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne)]
    dsimp only [φ]
    rw [hmul, Int.floor_natCast, Finset.mem_coe, Finset.mem_Ico]
    have hk_gt : u * n < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < v * n := by nlinarith
    exact ⟨Int.add_one_le_iff.mpr (Int.floor_lt.mpr (by exact_mod_cast hk_gt)),
      Int.lt_ceil.mpr (by exact_mod_cast hk_lt)⟩
  have hinj : Set.InjOn φ (loebGridInterval u v n) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hΩ₁ := hx₁.1; have hΩ₂ := hx₂.1
    simp only [hyperfiniteTimeLine, hyperfiniteGrid, hne, ↓reduceIte, Set.mem_ofPred_eq] at hΩ₁ hΩ₂
    obtain ⟨k₁, _, hk₁⟩ := hΩ₁
    obtain ⟨k₂, _, hk₂⟩ := hΩ₂
    have hf₁ : φ x₁ = (k₁ : ℤ) := by
      dsimp only [φ]
      rw [hk₁, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne), Int.floor_natCast]
    have hf₂ : φ x₂ = (k₂ : ℤ) := by
      dsimp only [φ]
      rw [hk₂, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne), Int.floor_natCast]
    exact Subtype.ext (by rw [hk₁, hk₂, Int.ofNat.inj (hf₁.symm.trans (hEq.trans hf₂))])
  have hcard : (loebGridInterval u v n).ncard ≤ S.card := by
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard hsub S.finite_toSet).trans (by simp)
  have hScard : (S.card : ℝ) ≤ (v - u) * n + 1 := by
    rw [Int.card_Ico]
    have h1 : ((Int.ceil (v * n) - (Int.floor (u * n) + 1)).toNat : ℝ) ≤
        max 0 ((Int.ceil (v * n) : ℝ) - (Int.floor (u * n) + 1 : ℝ)) := by
      rcases le_total 0 (Int.ceil (v * n) - (Int.floor (u * n) + 1)) with hnn | hnp
      · have hto : ((Int.ceil (v * n) - (Int.floor (u * n) + 1)).toNat : ℤ) =
            Int.ceil (v * n) - (Int.floor (u * n) + 1) := Int.toNat_of_nonneg hnn
        have htoR : ((Int.ceil (v * n) - (Int.floor (u * n) + 1)).toNat : ℝ) =
            (Int.ceil (v * n) : ℝ) - (Int.floor (u * n) + 1 : ℝ) := by exact_mod_cast hto
        rw [htoR]; exact le_max_right _ _
      · rw [Int.toNat_of_nonpos hnp]; simp
    have hceil : (Int.ceil (v * n) : ℝ) < v * n + 1 := Int.ceil_lt_add_one _
    have hfloor : u * n < (Int.floor (u * n) : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : (Int.ceil (v * n) : ℝ) - ((Int.floor (u * n) : ℝ) + 1) ≤ (v - u) * n + 1 := by
      linarith
    have hnn' : 0 ≤ (v - u) * n + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact h1.trans (max_le hnn' (by exact_mod_cast hdiff))
  exact (Nat.cast_le.mpr hcard).trans hScard

private lemma loebGridInterval_ncard_eq_of_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (loebGridInterval a b n).ncard =
      (Finset.Ico (Nat.floor (a * n) + 1) (Nat.ceil (b * n))).card := by
  let S : Finset ℕ := Finset.Ico (Nat.floor (a * n) + 1) (Nat.ceil (b * n))
  let ψ : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
    if hk : k ≤ n then ⟨(k : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk)⟩
    else ⟨0, by norm_num, by norm_num⟩
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have himg : loebGridInterval a b n = ψ '' (S : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨hxΩ, hxa, hxb⟩
      simp only [hyperfiniteTimeLine, hyperfiniteGrid, hne, ↓reduceIte, Set.mem_ofPred_eq] at hxΩ
      obtain ⟨k, hkn, hxk⟩ := hxΩ
      refine ⟨k, ?_, Subtype.ext (by simp [ψ, hkn, hxk])⟩
      rw [Finset.mem_coe, Finset.mem_Ico]
      rw [hxk] at hxa hxb
      have hk_gt : a * n < (k : ℝ) := (lt_div_iff₀ hn_pos).mp hxa
      have hk_lt : (k : ℝ) < b * n := (div_lt_iff₀ hn_pos).mp hxb
      exact ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hk_gt), Nat.lt_ceil.mpr hk_lt⟩
    · rintro ⟨k, hkS, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Ico] at hkS
      have hka : a * n < (k : ℝ) := (Nat.floor_lt (by positivity)).mp (Nat.lt_of_succ_le hkS.1)
      have hkb : (k : ℝ) < b * n := Nat.lt_ceil.mp hkS.2
      have hkn : k ≤ n := Nat.le_of_lt (Nat.cast_lt.mp
        (hkb.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hb)))
      refine ⟨?_, ?_, ?_⟩
      · simp only [hyperfiniteTimeLine, hyperfiniteGrid, hne, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨k, hkn, by simp [ψ, hkn]⟩
      · simpa [ψ, hkn] using (lt_div_iff₀ hn_pos).mpr hka
      · simpa [ψ, hkn] using (div_lt_iff₀ hn_pos).mpr hkb
  have hinj : Set.InjOn ψ (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
    have hkn₁ : k₁ ≤ n := Nat.le_of_lt (Nat.cast_lt.mp
      ((Nat.lt_ceil.mp hk₁.2).trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hb)))
    have hkn₂ : k₂ ≤ n := Nat.le_of_lt (Nat.cast_lt.mp
      ((Nat.lt_ceil.mp hk₂.2).trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hb)))
    have hval := congrArg Subtype.val hEq
    simp only [ψ, dite_eq_left_of_eq_true (eq_true hkn₁),
      dite_eq_left_of_eq_true (eq_true hkn₂)] at hval
    exact Nat.cast_injective ((div_left_inj₀ hn_pos.ne').mp hval)
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]

theorem loebAddContent_loebGridInterval_le
    (hU : (U : Filter ℕ).IsCountablyIncomplete) {u v : ℝ} (huv : u ≤ v) :
    loebAddContent U hyperfiniteTimeLine (loebCyl U hyperfiniteTimeLine (loebGridInterval u v)) ≤
      ENNReal.ofReal (v - u) := by
  rw [loebAddContent_loebCyl (Filter.Eventually.of_forall (loebGridInterval_mem_algebra u v))]
  have hge : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n :=
    (isCountablyIncomplete_nat_le_atTop hU) (Filter.mem_atTop 1)
  let ub : ℕ → ℝ := fun n ↦ ((v - u) * n + 1) / (n + 1)
  have hle : ((fun n ↦ hyperfiniteTimeLine.μ n (loebGridInterval u v n)) :
      Filter.Germ (U : Filter ℕ) ℝ≥0∞) ≤
      ((fun n ↦ ENNReal.ofReal (ub n)) : Filter.Germ (U : Filter ℕ) ℝ≥0∞) := by
    refine Filter.Germ.coe_le.mpr (hge.mono fun n hn ↦ ?_)
    change ((loebGridInterval u v n).ncard : ℝ≥0∞) / ((hyperfiniteGrid n).ncard : ℝ≥0∞) ≤ _
    rw [hyperfiniteGrid_ncard hn, show ((loebGridInterval u v n).ncard : ℝ≥0∞) /
      ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((loebGridInterval u v n).ncard : ℝ) / (n + 1 : ℝ))
      from by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        push_cast; rfl]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (loebGridInterval_ncard_upper huv hn) (by positivity))
  have htend_ub : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ub n)) (U : Filter ℕ)
      (𝓝 (ENNReal.ofReal (v - u))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_linear_div_add_one (v - u) 1).mono_left (isCountablyIncomplete_nat_le_atTop hU))
  have hst_ub : U.st ((fun n ↦ ENNReal.ofReal (ub n)) : Filter.Germ (U : Filter ℕ) ℝ≥0∞) =
      ENNReal.ofReal (v - u) :=
    U.st_of_mem_monadSet ((U.coe_mem_monadSet_iff_tendsto_nhds _).mpr htend_ub)
  rw [← hst_ub] at htend_ub ⊢
  have htx : Filter.Tendsto (fun n ↦ hyperfiniteTimeLine.μ n (loebGridInterval u v n))
      (U : Filter ℕ)
      (𝓝 (U.st ((fun n ↦ hyperfiniteTimeLine.μ n (loebGridInterval u v n)) :
        Filter.Germ (U : Filter ℕ) ℝ≥0∞))) :=
    (U.coe_mem_monadSet_iff_tendsto_nhds _).mp (U.st_mem_monadSet (mem_nearstandard_ennreal U _))
  exact le_of_tendsto_of_tendsto htx htend_ub (Filter.Germ.coe_le.mp hle)

theorem loebAddContent_loebGridInterval_eq
    (hU : (U : Filter ℕ).IsCountablyIncomplete)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    loebAddContent U hyperfiniteTimeLine (loebCyl U hyperfiniteTimeLine (loebGridInterval a b)) =
      ENNReal.ofReal (b - a) := by
  rw [loebAddContent_loebCyl (Filter.Eventually.of_forall (loebGridInterval_mem_algebra a b))]
  have hge : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n :=
    (isCountablyIncomplete_nat_le_atTop hU) (Filter.mem_atTop 1)
  have htend : Filter.Tendsto (fun n ↦ hyperfiniteTimeLine.μ n (loebGridInterval a b n))
      (U : Filter ℕ) (𝓝 (ENNReal.ofReal (b - a))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (f := fun n ↦
      ((loebGridInterval a b n).ncard : ℝ) / ((n : ℝ) + 1)) ?_).congr' ?_
    · refine Filter.Tendsto.mono_left ?_ (isCountablyIncomplete_nat_le_atTop hU)
      have hlb : ∀ᶠ n : ℕ in Filter.atTop,
          ((b - a) * n + (-1)) / (n + 1 : ℝ) ≤
            ((loebGridInterval a b n).ncard : ℝ) / (n + 1 : ℝ) := by
        refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦
          div_le_div_of_nonneg_right ?_ (by positivity)
        rw [loebGridInterval_ncard_eq_of_Icc ha hb hn, Nat.card_Ico]
        have hceil : b * n ≤ (Nat.ceil (b * n) : ℝ) := Nat.le_ceil _
        have hfloor : (Nat.floor (a * n) : ℝ) + 1 ≤ a * n + 1 := by
          linarith [Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n))]
        rcases le_total (Nat.floor (a * n) + 1) (Nat.ceil (b * n)) with hle' | hlt'
        · rw [Nat.cast_sub hle']; push_cast; linarith
        · have hneg : (Nat.ceil (b * n) : ℝ) ≤ (Nat.floor (a * n) : ℝ) + 1 := by
            exact_mod_cast hlt'
          rw [Nat.sub_eq_zero_of_le hlt', Nat.cast_zero]; linarith
      have hub : ∀ᶠ n : ℕ in Filter.atTop,
          ((loebGridInterval a b n).ncard : ℝ) / (n + 1 : ℝ) ≤ ((b - a) * n + 1) / (n + 1 : ℝ) :=
        (Filter.eventually_ge_atTop 1).mono fun n hn ↦
          div_le_div_of_nonneg_right (loebGridInterval_ncard_upper hab hn) (by positivity)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_linear_div_add_one (b - a) (-1)) (tendsto_linear_div_add_one (b - a) 1) hlb hub
    · refine hge.mono fun n hn ↦ ?_
      change ENNReal.ofReal (((loebGridInterval a b n).ncard : ℝ) / ((n : ℝ) + 1)) =
        ((loebGridInterval a b n).ncard : ℝ≥0∞) / ((hyperfiniteGrid n).ncard : ℝ≥0∞)
      rw [hyperfiniteGrid_ncard hn, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      push_cast; rfl
  exact U.st_of_mem_monadSet ((U.coe_mem_monadSet_iff_tendsto_nhds _).mpr htend)

private lemma loebGridInterval_mono {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) (n : ℕ) :
    loebGridInterval u₂ v₂ n ⊆ loebGridInterval u₁ v₁ n :=
  fun _ ⟨hΩ, hx⟩ ↦ ⟨hΩ, hu.trans_lt hx.1, hx.2.trans_le hv⟩

private lemma bulletSet_IooSub_eq_iUnion {a b : ℝ} :
    bulletSet U (IooSub a b) =
      ⋃ m : ℕ, loebCyl U hyperfiniteTimeLine
        (loebGridInterval (a + 1 / ((m : ℝ) + 1)) (b - 1 / ((m : ℝ) + 1))) := by
  ext x
  induction x using loebCarrier.inductionOn with
  | h f hf =>
    have hval := continuous_subtype_val.continuousAt.tendsto.comp (tendsto_loebStMap U hf)
    simp only [mem_bulletSet_iff, mem_IooSub_iff, Set.mem_iUnion, mem_loebCyl_mk_iff]
    constructor
    · rintro ⟨ha, hb⟩
      have hpos : 0 < min ((loebStMap U (loebMk U f hf) : ℝ) - a)
          (b - (loebStMap U (loebMk U f hf) : ℝ)) := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨m, ?_⟩
      have hm₁ : a + 1 / ((m : ℝ) + 1) < (loebStMap U (loebMk U f hf) : ℝ) := by
        linarith [hm.trans_le (min_le_left _ _)]
      have hm₂ : (loebStMap U (loebMk U f hf) : ℝ) < b - 1 / ((m : ℝ) + 1) := by
        linarith [hm.trans_le (min_le_right _ _)]
      exact hf.and (hval.eventually (Ioo_mem_nhds hm₁ hm₂))
    · rintro ⟨m, hm⟩
      have ha' : a + 1 / ((m : ℝ) + 1) ≤ (loebStMap U (loebMk U f hf) : ℝ) :=
        ge_of_tendsto hval (hm.mono fun _ h ↦ h.2.1.le)
      have hb' : (loebStMap U (loebMk U f hf) : ℝ) ≤ b - 1 / ((m : ℝ) + 1) :=
        le_of_tendsto hval (hm.mono fun _ h ↦ h.2.2.le)
      have hinv : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩

theorem IooSub_mem_loebLebesgueSet {a b : ℝ} :
    IooSub a b ∈ loebLebesgueSet U hU := by
  rw [mem_loebLebesgueSet_iff, bulletSet_IooSub_eq_iUnion]
  exact MeasurableSet.nullMeasurableSet (MeasurableSet.iUnion fun m ↦
    measurableSet_of_mem_loebAlgebra
      (loebCyl_mem_loebAlgebra (Filter.Eventually.of_forall (loebGridInterval_mem_algebra _ _))))

theorem loebLebesgueMeasure_IooSub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    loebLebesgueMeasure U hU (IooSub a b) = ENNReal.ofReal (b - a) := by
  rw [loebLebesgueMeasure_def, bulletSet_IooSub_eq_iUnion]
  let C : ℕ → Set (loebCarrier U hyperfiniteTimeLine) := fun m ↦
    loebCyl U hyperfiniteTimeLine
      (loebGridInterval (a + 1 / ((m : ℝ) + 1)) (b - 1 / ((m : ℝ) + 1)))
  have hCmono : Monotone C := by
    intro m₁ m₂ hm
    refine (loebCyl_subset_iff (Filter.Eventually.of_forall (loebGridInterval_mem_algebra _ _))).mpr
      (Filter.Eventually.of_forall fun n ↦ loebGridInterval_mono ?_ ?_ n)
    · linarith [one_div_le_one_div_of_le (show (0 : ℝ) < (m₁ : ℝ) + 1 by positivity)
        (by gcongr : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1)]
    · linarith [one_div_le_one_div_of_le (show (0 : ℝ) < (m₁ : ℝ) + 1 by positivity)
        (by gcongr : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1)]
  rw [hCmono.measure_iUnion]
  have hCval : ∀ m : ℕ, loebPreMeasure U hyperfiniteTimeLine hU (C m) =
      ENNReal.ofReal (max 0 ((b - 1 / ((m : ℝ) + 1)) - (a + 1 / ((m : ℝ) + 1)))) := by
    intro m
    rw [loebPreMeasure_apply_eq hU (loebCyl_mem_loebAlgebra
      (Filter.Eventually.of_forall (loebGridInterval_mem_algebra _ _)))]
    by_cases hord : a + 1 / ((m : ℝ) + 1) ≤ b - 1 / ((m : ℝ) + 1)
    · have ha' : 0 ≤ a + 1 / ((m : ℝ) + 1) := by positivity
      have hb' : b - 1 / ((m : ℝ) + 1) ≤ 1 := by
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      rw [loebAddContent_loebGridInterval_eq U hU ha' hord hb',
        max_eq_right (sub_nonneg.mpr hord)]
    · have hEmpty : loebGridInterval (a + 1 / ((m : ℝ) + 1)) (b - 1 / ((m : ℝ) + 1)) =
          fun _ ↦ ∅ := by
        ext n x; simp only [loebGridInterval, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]; intro _ h1 h2; linarith [not_le.mp hord]
      rw [show loebCyl U hyperfiniteTimeLine
          (loebGridInterval (a + 1 / ((m : ℝ) + 1)) (b - 1 / ((m : ℝ) + 1))) = ∅ from by
          rw [hEmpty, loebCyl_empty],
        addContent_empty, max_eq_left (sub_nonpos.mpr (not_le.mp hord).le), ENNReal.ofReal_zero]
  simp_rw [hCval]
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal (max 0 ((b - 1 / ((m : ℝ) + 1)) - (a + 1 / ((m : ℝ) + 1)))))
      Filter.atTop (𝓝 (ENNReal.ofReal (b - a))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Filter.Tendsto
        (fun m : ℕ ↦ (b - 1 / ((m : ℝ) + 1)) - (a + 1 / ((m : ℝ) + 1)))
        Filter.atTop (𝓝 (b - a)) := by
      simpa using (tendsto_const_nhds.sub h0).sub (tendsto_const_nhds.add h0)
    have hmax := ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).max
      continuous_id).continuousAt.tendsto.comp hsub
    dsimp only [Function.comp_def, id] at hmax
    rwa [max_eq_right (sub_nonneg.mpr hab)] at hmax
  have hmono_val : Monotone (fun m : ℕ ↦
      ENNReal.ofReal (max 0 ((b - 1 / ((m : ℝ) + 1)) - (a + 1 / ((m : ℝ) + 1))))) :=
    fun m₁ m₂ hm ↦ by
      dsimp only
      rw [← hCval m₁, ← hCval m₂]
      exact MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU) (hCmono hm)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend

private lemma bulletSet_singleton_eq_iInter (c : Set.Icc (0 : ℝ) 1) :
    bulletSet U ({c} : Set (Set.Icc (0 : ℝ) 1)) =
      ⋂ m : ℕ, loebCyl U hyperfiniteTimeLine
        (loebGridInterval ((c : ℝ) - 1 / ((m : ℝ) + 1)) ((c : ℝ) + 1 / ((m : ℝ) + 1))) := by
  ext x
  induction x using loebCarrier.inductionOn with
  | h f hf =>
    have hval := continuous_subtype_val.continuousAt.tendsto.comp (tendsto_loebStMap U hf)
    simp only [mem_bulletSet_iff, Set.mem_singleton_iff, Set.mem_iInter, mem_loebCyl_mk_iff]
    constructor
    · intro hEq m
      rw [hEq] at hval
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact hf.and (hval.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
    · intro hm
      apply Subtype.ext
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
      have hlo : (c : ℝ) - 1 / ((m : ℝ) + 1) ≤ (loebStMap U (loebMk U f hf) : ℝ) :=
        ge_of_tendsto hval ((hm m).mono fun _ h ↦ h.2.1.le)
      have hhi : (loebStMap U (loebMk U f hf) : ℝ) ≤ (c : ℝ) + 1 / ((m : ℝ) + 1) :=
        le_of_tendsto hval ((hm m).mono fun _ h ↦ h.2.2.le)
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩

theorem singleton_mem_loebLebesgueSet (c : Set.Icc (0 : ℝ) 1) :
    ({c} : Set (Set.Icc (0 : ℝ) 1)) ∈ loebLebesgueSet U hU := by
  rw [mem_loebLebesgueSet_iff, bulletSet_singleton_eq_iInter]
  exact MeasurableSet.nullMeasurableSet (MeasurableSet.iInter fun m ↦
    measurableSet_of_mem_loebAlgebra
      (loebCyl_mem_loebAlgebra (Filter.Eventually.of_forall (loebGridInterval_mem_algebra _ _))))

theorem loebLebesgueMeasure_singleton (c : Set.Icc (0 : ℝ) 1) :
    loebLebesgueMeasure U hU ({c} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [loebLebesgueMeasure_def, bulletSet_singleton_eq_iInter]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨k, hk⟩ := exists_nat_one_div_le_ennreal hε.ne'
  let m : ℕ := 2 * k + 1
  have hsub : (⋂ n : ℕ, loebCyl U hyperfiniteTimeLine
      (loebGridInterval ((c : ℝ) - 1 / ((n : ℝ) + 1)) ((c : ℝ) + 1 / ((n : ℝ) + 1)))) ⊆
      loebCyl U hyperfiniteTimeLine
        (loebGridInterval ((c : ℝ) - 1 / ((m : ℝ) + 1)) ((c : ℝ) + 1 / ((m : ℝ) + 1))) :=
    Set.iInter_subset _ m
  refine (MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU) hsub).trans ?_
  rw [loebPreMeasure_apply_eq hU (loebCyl_mem_loebAlgebra
    (Filter.Eventually.of_forall (loebGridInterval_mem_algebra _ _)))]
  have huv : (c : ℝ) - 1 / ((m : ℝ) + 1) ≤ (c : ℝ) + 1 / ((m : ℝ) + 1) := by
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  refine (loebAddContent_loebGridInterval_le U hU huv).trans ?_
  have hdiff : ((c : ℝ) + 1 / ((m : ℝ) + 1)) - ((c : ℝ) - 1 / ((m : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmpos : (0 : ℝ) < 2 * (k : ℝ) + 1 + 1 := by positivity
    dsimp only [m]; push_cast; field_simp; ring
  rw [hdiff, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_natCast]
  exact hk

private lemma preimage_Ioo_rat_mem_loebLebesgueSet (q₁ q₂ : ℚ) :
    (Subtype.val ⁻¹' Set.Ioo (q₁ : ℝ) q₂ : Set (Set.Icc (0 : ℝ) 1)) ∈ loebLebesgueSet U hU := by
  let a : ℝ := max 0 (q₁ : ℝ)
  let b : ℝ := min 1 (q₂ : ℝ)
  let S₀ : Set (Set.Icc (0 : ℝ) 1) :=
    if (q₁ : ℝ) < 0 ∧ 0 < (q₂ : ℝ) then {⟨0, by norm_num, by norm_num⟩} else ∅
  let S₁ : Set (Set.Icc (0 : ℝ) 1) :=
    if (q₁ : ℝ) < 1 ∧ 1 < (q₂ : ℝ) then {⟨1, by norm_num, by norm_num⟩} else ∅
  have hEq : (Subtype.val ⁻¹' Set.Ioo (q₁ : ℝ) q₂ : Set (Set.Icc (0 : ℝ) 1)) =
      IooSub a b ∪ S₀ ∪ S₁ := by
    ext ⟨r, hr0, hr1⟩
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_union, mem_IooSub_iff, a, b]
    constructor
    · rintro ⟨hq1, hq2⟩
      by_cases h0 : r = 0
      · subst h0; exact Or.inl (Or.inr (by simp [S₀, hq1, hq2]))
      · by_cases h1 : r = 1
        · subst h1; exact Or.inr (by simp [S₁, hq1, hq2])
        · exact Or.inl (Or.inl ⟨max_lt (lt_of_le_of_ne hr0 (Ne.symm h0)) hq1,
            lt_min (lt_of_le_of_ne hr1 h1) hq2⟩)
    · rintro ((⟨h1, h2⟩ | h0) | h1)
      · exact ⟨(le_max_right _ _).trans_lt h1, h2.trans_le (min_le_right _ _)⟩
      · dsimp only [S₀] at h0; split_ifs at h0 with hq
        · obtain rfl : r = 0 := congrArg Subtype.val h0; exact hq
        · simp at h0
      · dsimp only [S₁] at h1; split_ifs at h1 with hq
        · obtain rfl : r = 1 := congrArg Subtype.val h1; exact hq
        · simp at h1
  rw [hEq]
  have hS₀ : S₀ ∈ loebLebesgueSet U hU := by
    dsimp only [S₀]; split_ifs
    · exact singleton_mem_loebLebesgueSet U hU _
    · exact loebLebesgueSet_empty U hU
  have hS₁ : S₁ ∈ loebLebesgueSet U hU := by
    dsimp only [S₁]; split_ifs
    · exact singleton_mem_loebLebesgueSet U hU _
    · exact loebLebesgueSet_empty U hU
  exact loebLebesgueSet_union U hU
    (loebLebesgueSet_union U hU (IooSub_mem_loebLebesgueSet U hU) hS₀) hS₁

theorem borel_mem_loebLebesgueSet {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    A ∈ loebLebesgueSet U hU := by
  have hA' : @MeasurableSet _ (borel (Set.Icc (0 : ℝ) 1)) A :=
    BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) 1) ▸ hA
  refine MeasurableSpace.generateFrom_induction _ (fun S _ ↦ S ∈ loebLebesgueSet U hU)
    ?_ (loebLebesgueSet_empty U hU) (fun _ _ h ↦ loebLebesgueSet_compl U hU h)
    (fun _ _ h ↦ loebLebesgueSet_iUnion U hU h) A hA'
  intro W hW _
  change IsOpen W at hW
  rw [isOpen_induced_iff] at hW
  obtain ⟨V, hVopen, rfl⟩ := hW
  obtain ⟨T, hTsub, hTcount, rfl⟩ :=
    Real.isTopologicalBasis_Ioo_rat.exists_countable_biUnion_of_isOpen hVopen
  have hEq : (Subtype.val ⁻¹' ⋃ t ∈ T, t : Set (Set.Icc (0 : ℝ) 1)) =
      ⋃ (t : T), Subtype.val ⁻¹' t.1 := by ext x; simp
  rw [hEq]
  have : Countable T := hTcount.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option T)
  have hEq' : (⋃ t : T, Subtype.val ⁻¹' t.1 : Set (Set.Icc (0 : ℝ) 1)) =
      ⋃ n : ℕ, match f n with | none => ∅ | some t => Subtype.val ⁻¹' t.1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun ⟨t, ht⟩ ↦ let ⟨n, hn⟩ := hf (some t); ⟨n, by simpa [hn] using ht⟩, ?_⟩
    rintro ⟨n, hn⟩; cases hfn : f n with
    | none => simp [hfn] at hn
    | some t => exact ⟨t, by simpa [hfn] using hn⟩
  rw [hEq']
  refine loebLebesgueSet_iUnion U hU fun n ↦ ?_
  cases hfn : f n with
  | none => exact loebLebesgueSet_empty U hU
  | some t =>
    have hmem := hTsub t.2
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hmem
    obtain ⟨q₁, q₂, _, ht⟩ := hmem
    dsimp only
    rw [ht]
    exact preimage_Ioo_rat_mem_loebLebesgueSet U hU q₁ q₂

private noncomputable def loebBorelMeasure : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.ofMeasurable (fun A _ ↦ loebLebesgueMeasure U hU A)
    (loebLebesgueMeasure_empty U hU)
    (fun _ hA hdisj ↦ loebLebesgueMeasure_iUnion U hU
      (fun k ↦ borel_mem_loebLebesgueSet U hU (hA k)) hdisj)

private lemma loebBorelMeasure_apply {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    loebBorelMeasure U hU A = loebLebesgueMeasure U hU A :=
  Measure.ofMeasurable_apply _ hA

private lemma loebBorelMeasure_map_eq_volume_restrict :
    (loebBorelMeasure U hU).map Subtype.val =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (loebBorelMeasure U hU) := ⟨by
    rw [loebBorelMeasure_apply U hU MeasurableSet.univ, loebLebesgueMeasure_univ U hU]
    exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Ioc_finite ((loebBorelMeasure U hU).map Subtype.val)
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ?_ fun a b _ ↦ ?_
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, loebBorelMeasure_apply U hU MeasurableSet.univ,
      loebLebesgueMeasure_univ U hU, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc,
    loebBorelMeasure_apply U hU (measurableSet_Ioc.preimage measurable_subtype_coe)]
  let a' : ℝ := max 0 a
  let b' : ℝ := min 1 b
  have hIoc_rhs : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 =
      if a' ≤ b' then (if 0 ≤ b ∧ a < 0 then Set.Icc 0 b' else Set.Ioc a' b') else ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, a', b']
    split_ifs with h1 h2
    · exact ⟨fun ⟨⟨_, hx2⟩, hx3, hx4⟩ ↦ ⟨hx3, le_min hx4 hx2⟩,
        fun ⟨hx3, hx4⟩ ↦ ⟨⟨h2.2.trans_le hx3, le_trans hx4 (min_le_right _ _)⟩,
          hx3, le_trans hx4 (min_le_left _ _)⟩⟩
    · refine ⟨fun ⟨⟨hx1, hx2⟩, hx3, hx4⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      · exact ⟨max_lt ((not_and_or.mp h2).elim (fun h ↦ False.elim (h (hx3.trans hx2)))
          fun ha0 ↦ (not_lt.mp ha0).trans_lt hx1) hx1, le_min hx4 hx2⟩
      · exact ⟨⟨(le_max_right _ _).trans_lt hx1, le_trans hx2 (min_le_right _ _)⟩,
          (le_max_left _ _).trans hx1.le, le_trans hx2 (min_le_left _ _)⟩
    · exact ⟨fun ⟨⟨hx1, hx2⟩, hx3, hx4⟩ ↦ h1 (max_le (le_min (hx3.trans hx4) (hx3.trans hx2))
        (le_min (hx1.le.trans hx4) (hx1.le.trans hx2))), False.elim⟩
  have hvol : MeasureTheory.volume (Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1) =
      ENNReal.ofReal (b' - a') := by
    rw [hIoc_rhs]; split_ifs with h1 h2
    · rw [Real.volume_Icc, show a' = 0 from max_eq_left h2.2.le]
    · rw [Real.volume_Ioc]
    · rw [measure_empty, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_le.mp h1).le)]
  rw [hvol]
  by_cases hle : a' ≤ b'
  · let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let p₁ : Set.Icc (0 : ℝ) 1 := ⟨b', (le_max_left 0 a).trans hle, min_le_left 1 b⟩
    have hsub₁ : IooSub a' b' ⊆ (Subtype.val ⁻¹' Set.Ioc a b : Set (Set.Icc (0 : ℝ) 1)) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨(le_max_right _ _).trans_lt h1, h2.le.trans (min_le_right _ _)⟩
    have hsub₂ : (Subtype.val ⁻¹' Set.Ioc a b : Set (Set.Icc (0 : ℝ) 1)) ⊆
        IooSub a' b' ∪ ({p₀} ∪ {p₁}) := by
      rintro ⟨r, hr0, hr1⟩ ⟨ha, hb⟩
      by_cases h0 : r = 0
      · exact Or.inr (Or.inl (Subtype.ext h0))
      · by_cases htop : r = b'
        · exact Or.inr (Or.inr (Subtype.ext htop))
        · exact Or.inl ⟨max_lt (lt_of_le_of_ne hr0 (Ne.symm h0)) ha,
            lt_of_le_of_ne (le_min hr1 hb) htop⟩
    have hle₁ := (loebLebesgueMeasure_mono U hU hsub₂).trans (loebLebesgueMeasure_union_le U hU _ _)
    have hle₂ : loebLebesgueMeasure U hU ({p₀} ∪ {p₁}) ≤ 0 := by
      refine (loebLebesgueMeasure_union_le U hU _ _).trans ?_
      rw [loebLebesgueMeasure_singleton U hU p₀, loebLebesgueMeasure_singleton U hU p₁, add_zero]
    have hge₁ := loebLebesgueMeasure_mono U hU hsub₁
    rw [loebLebesgueMeasure_IooSub U hU (le_max_left _ _) hle (min_le_left _ _)] at hle₁ hge₁
    exact le_antisymm (hle₁.trans (by simpa [a'] using add_le_add le_rfl hle₂)) hge₁
  · have hEmpty : (Subtype.val ⁻¹' Set.Ioc a b : Set (Set.Icc (0 : ℝ) 1)) = ∅ := by
      ext ⟨r, hr0, hr1⟩
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨ha, hb⟩ ↦ hle (max_le (le_min (hr0.trans hr1) (hr0.trans hb))
        (le_min (ha.le.trans hr1) (ha.le.trans hb)))
    rw [hEmpty, loebLebesgueMeasure_empty,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_le.mp hle).le)]

theorem loebLebesgueMeasure_borel_eq_volume {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    loebLebesgueMeasure U hU A = MeasureTheory.volume (Subtype.val '' A) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h1 := loebBorelMeasure_apply U hU hA
  have h2 := congrArg (fun μ ↦ μ (Subtype.val '' A)) (loebBorelMeasure_map_eq_volume_restrict U hU)
  rw [Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hA),
    Set.preimage_image_eq _ Subtype.val_injective,
    Measure.restrict_apply (hemb.measurableSet_image.mpr hA),
    Set.inter_eq_left.mpr (Set.image_subset_iff.mpr fun x _ ↦ x.2)] at h2
  exact h1.symm.trans h2

end IntervalsAndBorel

/-! ### Full Converse (Albeverio et al. Proposition 3.2.5) and Equivalence -/

section ConverseAndMainTheorem

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ).IsCountablyIncomplete)

private lemma exists_loebMk (x : loebCarrier U hyperfiniteTimeLine) :
    ∃ (f : ℕ → Set.Icc (0 : ℝ) 1) (hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ hyperfiniteTimeLine.Ω n),
      x = loebMk U f hf :=
  x.inductionOn (p := fun z ↦ ∃ (f : ℕ → Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ n in (U : Filter ℕ), f n ∈ hyperfiniteTimeLine.Ω n), z = loebMk U f hf)
    fun f hf ↦ ⟨f, hf, rfl⟩

private lemma isClosed_image_loebStMap_loebCyl
    (hU : (U : Filter ℕ).IsCountablyIncomplete)
    (X : ℕ → Set (Set.Icc (0 : ℝ) 1))
    (hX : ∀ᶠ n in (U : Filter ℕ), X n ⊆ hyperfiniteTimeLine.Ω n) :
    IsClosed (loebStMap U '' loebCyl U hyperfiniteTimeLine X) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
  rw [Metric.mem_closure_iff] at hy
  have hstep : ∀ k : ℕ, ∃ x ∈ loebCyl U hyperfiniteTimeLine X,
      dist (loebStMap U x) y < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨b, ⟨x, hx, rfl⟩, hb⟩ := hy (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, by rwa [dist_comm]⟩
  choose x hxCyl hxDist using hstep
  let R : ℕ → ℕ → Set (Set.Icc (0 : ℝ) 1) := fun k n ↦
    X n ∩ { z | dist z y < 1 / ((k : ℝ) + 1) }
  have hR : ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ z : Set.Icc (0 : ℝ) 1, ∀ j ≤ k, z ∈ R j n := by
    intro k
    obtain ⟨f, hf, hfk⟩ := exists_loebMk U (x k)
    have hCyl_f : ∀ᶠ n in (U : Filter ℕ), f n ∈ X n := by
      have hk := hxCyl k; rw [hfk] at hk; exact mem_loebCyl_mk_iff.mp hk
    have hdist_f : ∀ᶠ n in (U : Filter ℕ), dist (f n) y < 1 / ((k : ℝ) + 1) :=
      ((tendsto_loebStMap U hf).dist tendsto_const_nhds).eventually
        (Iio_mem_nhds (hfk ▸ hxDist k))
    exact (hCyl_f.and hdist_f).mono fun n ⟨hnX, hnd⟩ ↦ ⟨f n, fun j hj ↦
      ⟨hnX, hnd.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩⟩
  obtain ⟨g, hg⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
  have hgX : ∀ᶠ n in (U : Filter ℕ), g n ∈ X n := (hg 0).mono fun _ h ↦ h.1
  have hgΩ : ∀ᶠ n in (U : Filter ℕ), g n ∈ hyperfiniteTimeLine.Ω n :=
    (hgX.and hX).mono fun _ ⟨h1, h2⟩ ↦ h2 h1
  refine ⟨loebMk U g hgΩ, mem_loebCyl_mk_iff.mpr hgX, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto ((tendsto_loebStMap U hgΩ).dist tendsto_const_nhds)
    ((hg k).mono fun _ h ↦ h.2.le)).trans hk.le

private lemma image_iInter_loebCyl_isClosed
    (hU : (U : Filter ℕ).IsCountablyIncomplete)
    (X : ℕ → ℕ → Set (Set.Icc (0 : ℝ) 1))
    (hX : ∀ k, ∀ᶠ n in (U : Filter ℕ), X k n ⊆ hyperfiniteTimeLine.Ω n) :
    IsClosed (loebStMap U '' (⋂ k, loebCyl U hyperfiniteTimeLine (X k))) := by
  let Y : ℕ → ℕ → Set (Set.Icc (0 : ℝ) 1) := fun k n ↦ ⋂ j ≤ k, X j n
  have hYsub : ∀ k, ∀ᶠ n in (U : Filter ℕ), Y k n ⊆ hyperfiniteTimeLine.Ω n := fun k ↦
    (hX 0).mono fun n hn ↦ (Set.iInter₂_subset 0 (Nat.zero_le k)).trans hn
  have hYcyl : ∀ k, loebCyl U hyperfiniteTimeLine (Y k) =
      ⋂ j ≤ k, loebCyl U hyperfiniteTimeLine (X j) := by
    intro k; ext x
    obtain ⟨f, hf, rfl⟩ := exists_loebMk U x
    simp only [Set.mem_iInter, mem_loebCyl_mk_iff, Y]
    simpa [Nat.lt_succ_iff] using Filter.eventually_all_finset (Finset.range (k + 1))
      (p := fun j n ↦ f n ∈ X j n)
  have hInterEq : (⋂ k, loebCyl U hyperfiniteTimeLine (X k)) =
      ⋂ k, loebCyl U hyperfiniteTimeLine (Y k) := by
    ext x; simp only [Set.mem_iInter, hYcyl]
    exact ⟨fun h k j _ ↦ h j, fun h k ↦ h k k le_rfl⟩
  have hImg : loebStMap U '' (⋂ k, loebCyl U hyperfiniteTimeLine (Y k)) =
      ⋂ k, loebStMap U '' loebCyl U hyperfiniteTimeLine (Y k) := by
    refine Set.Subset.antisymm (Set.image_iInter_subset _ _) fun y hy ↦ ?_
    simp only [Set.mem_iInter, Set.mem_image] at hy
    choose x hxCyl hxEq using hy
    let R : ℕ → ℕ → Set (Set.Icc (0 : ℝ) 1) := fun k n ↦
      Y k n ∩ { z | dist z y < 1 / ((k : ℝ) + 1) }
    have hR : ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ z : Set.Icc (0 : ℝ) 1, ∀ j ≤ k, z ∈ R j n := by
      intro k
      obtain ⟨f, hf, hfk⟩ := exists_loebMk U (x k)
      have hCyl_f : ∀ᶠ n in (U : Filter ℕ), f n ∈ Y k n := by
        have hk := hxCyl k; rw [hfk] at hk; exact mem_loebCyl_mk_iff.mp hk
      have hlt : dist (loebStMap U (loebMk U f hf)) y < 1 / ((k : ℝ) + 1) := by
        rw [← hfk, hxEq k, dist_self]; positivity
      have hdist_f : ∀ᶠ n in (U : Filter ℕ), dist (f n) y < 1 / ((k : ℝ) + 1) :=
        ((tendsto_loebStMap U hf).dist tendsto_const_nhds).eventually (Iio_mem_nhds hlt)
      exact (hCyl_f.and hdist_f).mono fun n ⟨hnY, hnd⟩ ↦ ⟨f n, fun j hj ↦
        ⟨Set.iInter₂_mono' (fun i hi ↦ ⟨i, hi.trans hj, Set.Subset.rfl⟩) hnY,
          hnd.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩⟩
    obtain ⟨g, hg⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
    have hgY : ∀ k, ∀ᶠ n in (U : Filter ℕ), g n ∈ Y k n := fun k ↦ (hg k).mono fun _ h ↦ h.1
    have hgΩ : ∀ᶠ n in (U : Filter ℕ), g n ∈ hyperfiniteTimeLine.Ω n :=
      ((hgY 0).and (hYsub 0)).mono fun _ ⟨h1, h2⟩ ↦ h2 h1
    refine ⟨loebMk U g hgΩ, Set.mem_iInter.mpr fun k ↦ mem_loebCyl_mk_iff.mpr (hgY k),
      eq_of_forall_dist_le fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (le_of_tendsto ((tendsto_loebStMap U hgΩ).dist tendsto_const_nhds)
      ((hg k).mono fun _ h ↦ h.2.le)).trans hk.le
  rw [hInterEq, hImg]
  exact isClosed_iInter fun k ↦ isClosed_image_loebStMap_loebCyl U hU (Y k) (hYsub k)

private lemma exists_closed_subset_loebLebesgue_null {A : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) (m : ℕ) :
    ∃ F : Set (Set.Icc (0 : ℝ) 1), IsClosed F ∧ F ⊆ A ∧
      loebLebesgueMeasure U hU (A \ F) < 1 / ((m : ℝ≥0∞) + 1) := by
  have hle_univ : ∀ S : Set (loebCarrier U hyperfiniteTimeLine),
      loebPreMeasure U hyperfiniteTimeLine hU S ≤ 1 := fun S ↦ by
    have hle := MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU)
      (Set.subset_univ S)
    rwa [loebPreMeasure_hyperfiniteTimeLine_univ U hU] at hle
  have hfin : loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U Aᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle_univ _)
  have hε : (1 / ((m : ℝ≥0∞) + 1)) ≠ 0 := by
    rw [one_div, ENNReal.inv_ne_zero]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩
  obtain ⟨f, hfmem, hfsub, hflt⟩ :=
    exists_iUnion_loebAlgebra_superset_lt hU (bulletSet U Aᶜ) hfin hε
  choose X hXalg hXeq using fun k ↦ mem_loebAlgebra_iff.mp (hfmem k)
  let Xc : ℕ → ℕ → Set (Set.Icc (0 : ℝ) 1) := fun k n ↦ hyperfiniteTimeLine.Ω n \ X k n
  have hXc_sub : ∀ k, ∀ᶠ n in (U : Filter ℕ), Xc k n ⊆ hyperfiniteTimeLine.Ω n := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ Set.sdiff_subset
  let K : Set (loebCarrier U hyperfiniteTimeLine) := ⋂ k, loebCyl U hyperfiniteTimeLine (Xc k)
  have hKeq : K = (⋃ k, f k)ᶜ := by
    rw [Set.compl_iUnion]; exact Set.iInter_congr fun k ↦ by rw [hXeq k, loebCyl_sdiff]
  have hKmeas : MeasurableSet[loebSigmaAlgebra U hyperfiniteTimeLine] K :=
    MeasurableSet.iInter fun k ↦ measurableSet_of_mem_loebAlgebra (loebCyl_mem_loebAlgebra
      ((hXalg k).mono fun n hn ↦ hyperfiniteTimeLine.sdiff_mem n _ hn))
  let F : Set (Set.Icc (0 : ℝ) 1) := loebStMap U '' K
  have hKsubA : K ⊆ bulletSet U A := by
    rw [hKeq, show bulletSet U A = (bulletSet U Aᶜ)ᶜ from by simp [bulletSet, Set.preimage_compl]]
    exact Set.compl_subset_compl.mpr hfsub
  have hcompl_eq : loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U A) +
      loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U Aᶜ) = 1 := by
    rw [show bulletSet U Aᶜ = (bulletSet U A)ᶜ from by simp [bulletSet, Set.preimage_compl]]
    have hsum := MeasureTheory.measure_add_measure_compl₀
      (μ := loebPreMeasure U hyperfiniteTimeLine hU) hA
    rwa [loebPreMeasure_hyperfiniteTimeLine_univ U hU] at hsum
  have hK_eq : loebPreMeasure U hyperfiniteTimeLine hU K =
      1 - loebPreMeasure U hyperfiniteTimeLine hU (⋃ k, f k) := by
    rw [hKeq, MeasureTheory.measure_compl (μ := loebPreMeasure U hyperfiniteTimeLine hU)
      (MeasurableSet.iUnion fun k ↦ measurableSet_of_mem_loebAlgebra (hfmem k))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hle_univ _)),
      loebPreMeasure_hyperfiniteTimeLine_univ U hU]
  have hA_eq : loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U A) =
      1 - loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U Aᶜ) :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hle_univ _)) hcompl_eq
  have hdiff_lt : loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U A \ K) <
      1 / ((m : ℝ≥0∞) + 1) := by
    rw [MeasureTheory.measure_sdiff (μ := loebPreMeasure U hyperfiniteTimeLine hU)
      hKsubA hKmeas.nullMeasurableSet (ne_top_of_le_ne_top ENNReal.one_ne_top (hle_univ _)),
      hA_eq, hK_eq]
    have h_sub_le := MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU) hfsub
    rw [ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top (hle_univ (⋃ k, f k))]
    have hflt' : loebPreMeasure U hyperfiniteTimeLine hU (⋃ k, f k) <
        1 / ((m : ℝ≥0∞) + 1) + loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U Aᶜ) := by
      rwa [add_comm]
    exact ENNReal.sub_lt_of_lt_add h_sub_le hflt'
  have hsub_diff : bulletSet U (A \ F) ⊆ bulletSet U A \ K := fun x ⟨hxA, hxF⟩ ↦
    ⟨hxA, fun hxK ↦ hxF (Set.subset_preimage_image _ _ hxK)⟩
  refine ⟨F, image_iInter_loebCyl_isClosed U hU Xc hXc_sub, Set.image_subset_iff.mpr hKsubA, ?_⟩
  rw [loebLebesgueMeasure_def]
  exact (MeasureTheory.measure_mono (μ := loebPreMeasure U hyperfiniteTimeLine hU)
    hsub_diff).trans_lt hdiff_lt

private lemma exists_borel_squeeze_of_mem_loebLebesgueSet {A : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) :
    ∃ F G : Set (Set.Icc (0 : ℝ) 1), MeasurableSet F ∧ MeasurableSet G ∧ F ⊆ A ∧ A ⊆ G ∧
      loebLebesgueMeasure U hU (G \ F) = 0 := by
  classical
  choose Fm hFm_closed hFm_sub hFm_lt using
    fun m ↦ exists_closed_subset_loebLebesgue_null U hU hA m
  choose Gm' hGm'_closed hGm'_sub hGm'_lt using
    fun m ↦ exists_closed_subset_loebLebesgue_null U hU (loebLebesgueSet_compl U hU hA) m
  let F : Set (Set.Icc (0 : ℝ) 1) := ⋃ m, Fm m
  let G : Set (Set.Icc (0 : ℝ) 1) := (⋃ m, Gm' m)ᶜ
  have hFm : MeasurableSet F := MeasurableSet.iUnion fun m ↦ (hFm_closed m).measurableSet
  have hGm : MeasurableSet G := (MeasurableSet.iUnion fun m ↦ (hGm'_closed m).measurableSet).compl
  have hAF_zero : loebLebesgueMeasure U hU (A \ F) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]; obtain ⟨m, hm⟩ := exists_nat_one_div_le_ennreal hε.ne'
    exact (loebLebesgueMeasure_mono U hU (Set.sdiff_subset_sdiff_right
      (Set.subset_iUnion Fm m))).trans ((hFm_lt m).le.trans hm)
  have hGA_zero : loebLebesgueMeasure U hU (G \ A) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
    rw [zero_add]; obtain ⟨m, hm⟩ := exists_nat_one_div_le_ennreal hε.ne'
    have hsub : G \ A ⊆ Aᶜ \ Gm' m := fun _ ⟨hxG, hxA⟩ ↦
      ⟨hxA, fun hxGm ↦ hxG (Set.mem_iUnion.mpr ⟨m, hxGm⟩)⟩
    exact (loebLebesgueMeasure_mono U hU hsub).trans ((hGm'_lt m).le.trans hm)
  have hGF_zero : loebLebesgueMeasure U hU (G \ F) = 0 := by
    have hsub : G \ F ⊆ (G \ A) ∪ (A \ F) := fun x ⟨hxG, hxF⟩ ↦
      if hxA : x ∈ A then Or.inr ⟨hxA, hxF⟩ else Or.inl ⟨hxG, hxA⟩
    refine le_antisymm ((loebLebesgueMeasure_mono U hU hsub).trans ?_) bot_le
    exact (loebLebesgueMeasure_union_le U hU _ _).trans (by rw [hGA_zero, hAF_zero, add_zero])
  exact ⟨F, G, hFm, hGm, Set.iUnion_subset hFm_sub, Set.subset_compl_iff_disjoint_right.mpr
    (Set.disjoint_iUnion_right.mpr fun m ↦ Set.disjoint_left.mpr fun _ hxA hxG ↦
      hGm'_sub m hxG hxA), hGF_zero⟩

/-- **Theorem 4.13 & Albeverio et al. Proposition 3.2.5 (`main.tex:1148–1181`)**:
`A ⊆ [0, 1]` belongs to the Loeb-induced $\sigma$-algebra `loebLebesgueSet U hU` if and only if
its image in `ℝ` is Lebesgue measurable (`NullMeasurableSet` for `volume.restrict [0, 1]`). -/
theorem mem_loebLebesgueSet_iff_nullMeasurableSet {A : Set (Set.Icc (0 : ℝ) 1)} :
    A ∈ loebLebesgueSet U hU ↔
      MeasureTheory.NullMeasurableSet (Subtype.val '' A)
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  constructor
  · intro hA
    obtain ⟨F, G, hFm, hGm, hFA, hAG, hGF_zero⟩ :=
      exists_borel_squeeze_of_mem_loebLebesgueSet U hU hA
    have hvol : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
        (Subtype.val '' G \ Subtype.val '' F) = 0 := by
      rw [← Set.image_sdiff Subtype.val_injective,
        Measure.restrict_apply (hemb.measurableSet_image.mpr (hGm.diff hFm)),
        Set.inter_eq_left.mpr (Set.image_subset_iff.mpr fun x _ ↦ x.2),
        ← loebLebesgueMeasure_borel_eq_volume U hU (hGm.diff hFm)]
      exact hGF_zero
    have hnull := MeasureTheory.NullMeasurableSet.of_null (MeasureTheory.measure_mono_null
      (Set.sdiff_subset_sdiff_left (Set.image_mono hAG)) hvol)
    rw [← Set.union_sdiff_cancel (Set.image_mono hFA)]
    exact (hemb.measurableSet_image.mpr hFm).nullMeasurableSet.union hnull
  · intro hA
    have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
    obtain ⟨F₀, hF₀sub, hF₀m, hF₀ae⟩ := hA.exists_measurable_subset_ae_eq
    obtain ⟨G₀, hG₀sub, hG₀m, hG₀ae⟩ := hA.exists_measurable_superset_ae_eq
    let F : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' F₀
    let G : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' G₀
    have hFm : MeasurableSet F := hF₀m.preimage measurable_subtype_coe
    have hGm : MeasurableSet G := hG₀m.preimage measurable_subtype_coe
    have hFA : F ⊆ A := fun _ hx ↦ let ⟨_, hyA, hyEq⟩ := hF₀sub hx; (Subtype.ext hyEq) ▸ hyA
    have hAG : A ⊆ G := fun _ hx ↦ hG₀sub (Set.mem_image_of_mem _ hx)
    have hGF_vol : MeasureTheory.volume (Subtype.val '' (G \ F)) = 0 := by
      have hsub : Subtype.val '' (G \ F) ⊆ (G₀ \ F₀) ∩ Set.Icc (0 : ℝ) 1 := by
        rintro _ ⟨x, ⟨hxG, hxF⟩, rfl⟩; exact ⟨⟨hxG, hxF⟩, x.2⟩
      have hG₀F₀_zero : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (G₀ \ F₀) = 0 := by
        have hdiff_ae : (G₀ \ F₀ : Set ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
            (∅ : Set ℝ) := by
          filter_upwards [hF₀ae.trans hG₀ae.symm] with x hx; simp [hx]
        simpa using measure_congr hdiff_ae
      rw [Measure.restrict_apply (hG₀m.diff hF₀m)] at hG₀F₀_zero
      exact le_antisymm ((measure_mono hsub).trans hG₀F₀_zero.le) bot_le
    have hGF_null : loebPreMeasure U hyperfiniteTimeLine hU (bulletSet U (G \ F)) = 0 := by
      rw [← loebLebesgueMeasure_def]
      exact (loebLebesgueMeasure_borel_eq_volume U hU (hGm.diff hFm)).trans hGF_vol
    have hnull_diff : MeasureTheory.NullMeasurableSet (bulletSet U A \ bulletSet U F)
        (loebPreMeasure U hyperfiniteTimeLine hU) :=
      MeasureTheory.NullMeasurableSet.of_null (MeasureTheory.measure_mono_null
        (μ := loebPreMeasure U hyperfiniteTimeLine hU)
        (show bulletSet U A \ bulletSet U F ⊆ bulletSet U (G \ F) from
          fun x hx ↦ ⟨hAG hx.1, hx.2⟩) hGF_null)
    have hsub_bullet : bulletSet U F ⊆ bulletSet U A := Set.preimage_mono hFA
    rw [mem_loebLebesgueSet_iff, ← Set.union_sdiff_cancel hsub_bullet]
    exact (borel_mem_loebLebesgueSet U hU hFm).union hnull_diff

/-- **Theorem 4.13 (`main.tex:1148–1181`)**: for every `A ∈ loebLebesgueSet U hU`,
`loebLebesgueMeasure U hU A` agrees with Lebesgue measure `MeasureTheory.volume (Subtype.val '' A)`.
-/
theorem loebLebesgueMeasure_eq_volume {A : Set (Set.Icc (0 : ℝ) 1)}
    (hA : A ∈ loebLebesgueSet U hU) :
    loebLebesgueMeasure U hU A = MeasureTheory.volume (Subtype.val '' A) := by
  obtain ⟨F, G, hFm, hGm, hFA, hAG, hGF_zero⟩ :=
    exists_borel_squeeze_of_mem_loebLebesgueSet U hU hA
  have hGF_vol : MeasureTheory.volume (Subtype.val '' G) =
      MeasureTheory.volume (Subtype.val '' F) := by
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hvol_diff : MeasureTheory.volume (Subtype.val '' G \ Subtype.val '' F) = 0 := by
      rw [← Set.image_sdiff Subtype.val_injective,
        ← loebLebesgueMeasure_borel_eq_volume U hU (hGm.diff hFm)]
      exact hGF_zero
    have hsplit : Subtype.val '' G = Subtype.val '' F ∪ (Subtype.val '' G \ Subtype.val '' F) :=
      (Set.union_sdiff_cancel (Set.image_mono (hFA.trans hAG))).symm
    rw [hsplit, measure_union disjoint_sdiff_self_right
      ((hemb.measurableSet_image.mpr hGm).diff (hemb.measurableSet_image.mpr hFm)), hvol_diff,
      add_zero]
  have hGF_loeb : loebLebesgueMeasure U hU G = loebLebesgueMeasure U hU F := by
    rw [loebLebesgueMeasure_borel_eq_volume U hU hGm, loebLebesgueMeasure_borel_eq_volume U hU hFm]
    exact hGF_vol
  have hloeb_eq : loebLebesgueMeasure U hU A = loebLebesgueMeasure U hU F :=
    le_antisymm (hGF_loeb ▸ loebLebesgueMeasure_mono U hU hAG)
      (loebLebesgueMeasure_mono U hU hFA)
  have hvol_eq : MeasureTheory.volume (Subtype.val '' A) =
      MeasureTheory.volume (Subtype.val '' F) :=
    le_antisymm (hGF_vol ▸ measure_mono (Set.image_mono hAG))
      (measure_mono (Set.image_mono hFA))
  rw [hloeb_eq, hvol_eq, loebLebesgueMeasure_borel_eq_volume U hU hFm]

end ConverseAndMainTheorem

end Papers.arxiv_2301_00367
