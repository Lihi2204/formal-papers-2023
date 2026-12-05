module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Ure Anderson, "Intervals and Outer
   Measure on $\mathbb{R}$", arXiv:2312.12440 (v1), https://arxiv.org/abs/2312.12440. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Papers.arxiv_2312_12440.IntervalLength

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Outer Measure on $\mathbb{R}$: Definition and Basic Properties

Formalization of Section 3 (`Outer Measure`, Definition 3.1 through Theorem 3.6) of Ross Ure
Anderson, *Intervals and Outer Measure on $\mathbb{R}$* (`arXiv:2312.12440v1`).

## Main declarations

* `Papers.«arxiv-2312.12440».realOuterMeasure`: outer measure $|A| \in [0, \infty]$ defined via
  countable open interval covers of $A \subseteq \mathbb{R}$.
* `Papers.«arxiv-2312.12440».realOuterMeasure_apply`: infimum formula over countable open
  interval covers.
* `Papers.«arxiv-2312.12440».realOuterMeasure_mono`: monotonicity of outer measure.
* `Papers.«arxiv-2312.12440».realOuterMeasure_iUnion_le`: countable subadditivity of outer measure.
* `Papers.«arxiv-2312.12440».realOuterMeasure_singleton`,
  `Papers.«arxiv-2312.12440».realOuterMeasure_insert`,
  `Papers.«arxiv-2312.12440».realOuterMeasure_diff_singleton`: invariance under adding or removing
  a single point.
* `Papers.«arxiv-2312.12440».realOuterMeasure_eq_intervalLength_of_bdd`: agreement with
  `intervalLength` on bounded intervals.
* `Papers.«arxiv-2312.12440».realOuterMeasure_union_of_sSup_lt_sInf`: additivity on separated sets
  $\sup A < \inf B$.

## Source correspondence

* Definition 3.1 (`\label{defn:outer-measure}`): `realOuterMeasure`, `realOuterMeasure_apply`.
* Theorem 3.2 (`\label{thm:om-order-pres}`): `realOuterMeasure_mono`.
* Theorem 3.3 (`\label{thm:om-count-subadd}`): `realOuterMeasure_iUnion_le`.
* Theorem 3.4 (`\label{thm:om-add-remove-pt}`): `realOuterMeasure_singleton`,
  `realOuterMeasure_insert`, `realOuterMeasure_diff_singleton`.
* Theorem 3.5 (`\label{thm:om-len-bnd-interval}`): `realOuterMeasure_eq_intervalLength_of_bdd`.
* Theorem 3.6 (`\label{thm:om-separated-sets}`): `realOuterMeasure_union_of_sSup_lt_sInf`.
-/

public section

open Set MeasureTheory Function
open scoped ENNReal

namespace Papers.arxiv_2312_12440

/-! ### Definition of Outer Measure on $\mathbb{R}$ (Definition 3.1) -/

private noncomputable def openIntervalPremeasure (s : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if IsOpen s ∧ s.OrdConnected then intervalLength s else ⊤

private lemma openIntervalPremeasure_empty : openIntervalPremeasure ∅ = 0 := by
  dsimp only [openIntervalPremeasure]
  rw [ite_eq_left ⟨isOpen_empty, ordConnected_empty⟩, intervalLength_empty]

private lemma openIntervalPremeasure_eq_of_mem {s : Set ℝ} (hs : IsOpen s ∧ s.OrdConnected) :
    openIntervalPremeasure s = intervalLength s := by
  dsimp only [openIntervalPremeasure]
  exact ite_eq_left hs

private lemma openIntervalPremeasure_eq_top_of_not_mem {s : Set ℝ}
    (hs : ¬ (IsOpen s ∧ s.OrdConnected)) :
    openIntervalPremeasure s = ⊤ := by
  dsimp only [openIntervalPremeasure]
  exact ite_eq_right hs

/-- **Definition 3.1 (`defn:outer-measure`)**: The outer measure $|A| \in [0, \infty]$ of a subset
$A \subseteq \mathbb{R}$, defined as the infimum of $\sum_{k=0}^\infty l(I_k)$ over all countable
open interval covers $(I_k)$ of $A$. -/
noncomputable def realOuterMeasure : OuterMeasure ℝ :=
  OuterMeasure.ofFunction openIntervalPremeasure openIntervalPremeasure_empty

/-- Characterization of `realOuterMeasure A` as the infimum of total length over all countable
open interval covers of `A`. -/
theorem realOuterMeasure_apply (A : Set ℝ) :
    realOuterMeasure A =
      ⨅ (I : ℕ → Set ℝ) (_ : ∀ k, IsOpen (I k) ∧ (I k).OrdConnected) (_ : A ⊆ ⋃ k, I k),
        ∑' k, intervalLength (I k) := by
  unfold realOuterMeasure
  refine (OuterMeasure.ofFunction_eq_iInf_mem
    (m := openIntervalPremeasure) (m_empty := openIntervalPremeasure_empty)
    (P := fun s : Set ℝ ↦ IsOpen s ∧ s.OrdConnected)
    (fun _ hs ↦ openIntervalPremeasure_eq_top_of_not_mem hs) A).trans ?_
  refine iInf_congr fun I ↦ iInf_congr fun hI ↦ iInf_congr fun _ ↦ ?_
  refine tsum_congr fun k ↦ ?_
  exact openIntervalPremeasure_eq_of_mem (hI k)

theorem realOuterMeasure_le_intervalLength_of_open {s : Set ℝ}
    (ho : IsOpen s) (hord : s.OrdConnected) :
    realOuterMeasure s ≤ intervalLength s := by
  unfold realOuterMeasure
  exact (OuterMeasure.ofFunction_le s).trans (openIntervalPremeasure_eq_of_mem ⟨ho, hord⟩).le

theorem realOuterMeasure_le_tsum_of_open_cover {A : Set ℝ} {I : ℕ → Set ℝ}
    (hI : ∀ k, IsOpen (I k) ∧ (I k).OrdConnected) (hcov : A ⊆ ⋃ k, I k) :
    realOuterMeasure A ≤ ∑' k, intervalLength (I k) := by
  rw [realOuterMeasure_apply]
  exact iInf_le_of_le I (iInf_le_of_le hI (iInf_le_of_le hcov le_rfl))

theorem exists_open_interval_cover_tsum_lt {A : Set ℝ} (hA : realOuterMeasure A < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I : ℕ → Set ℝ,
      (∀ k, IsOpen (I k) ∧ (I k).OrdConnected) ∧
      A ⊆ ⋃ k, I k ∧
      ∑' k, intervalLength (I k) < realOuterMeasure A + ENNReal.ofReal ε := by
  have hlt : realOuterMeasure A < realOuterMeasure A + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hA.ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  rw [realOuterMeasure_apply] at hlt
  obtain ⟨I, hI⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hIopen, hIcov⟩ := iInf_lt_iff.mp hI
  obtain ⟨hsub, hsum⟩ := iInf_lt_iff.mp hIcov
  rw [← realOuterMeasure_apply] at hsum
  exact ⟨I, hIopen, hsub, hsum⟩

/-! ### Monotonicity, Countable Subadditivity & Single-Point Invariance (Theorems 3.2–3.4) -/

/-- **Theorem 3.2 (`thm:om-order-pres`, Set Order Preservation)**: If `A ⊆ B ⊆ ℝ`, then
`realOuterMeasure A ≤ realOuterMeasure B`. -/
theorem realOuterMeasure_mono {A B : Set ℝ} (hAB : A ⊆ B) :
    realOuterMeasure A ≤ realOuterMeasure B :=
  realOuterMeasure.mono hAB

/-- **Theorem 3.3 (`thm:om-count-subadd`, Countable Subadditivity)**: For any sequence `(A n)` of
subsets of `ℝ`, `realOuterMeasure (⋃ n, A n) ≤ ∑' n, realOuterMeasure (A n)`. -/
theorem realOuterMeasure_iUnion_le (A : ℕ → Set ℝ) :
    realOuterMeasure (⋃ n, A n) ≤ ∑' n, realOuterMeasure (A n) :=
  measure_iUnion_le A

/-- **Theorem 3.4(0)**: Every singleton `{x}` in `ℝ` has outer measure `0`. -/
@[simp, grind =]
theorem realOuterMeasure_singleton (x : ℝ) : realOuterMeasure {x} = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let δ : ℝ := (ε : ℝ) / 2
  have hδ : 0 < δ := half_pos (NNReal.coe_pos.mpr hε)
  let I : ℕ → Set ℝ := fun k ↦ if k = 0 then Ioo (x - δ) (x + δ) else ∅
  have hI : ∀ k, IsOpen (I k) ∧ (I k).OrdConnected := fun k ↦ by
    dsimp only [I]; split_ifs
    · exact ⟨isOpen_Ioo, ordConnected_Ioo⟩
    · exact ⟨isOpen_empty, ordConnected_empty⟩
  have hcov : ({x} : Set ℝ) ⊆ ⋃ k, I k := by
    intro y hy
    rw [mem_singleton_iff] at hy; subst hy
    refine mem_iUnion.mpr ⟨0, ?_⟩
    simp [I, hδ]
  have hsum : ∑' k, intervalLength (I k) = (ε : ℝ≥0∞) := by
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [I, hk])]
    simp only [I, ↓reduceIte, intervalLength_Ioo]
    have hsub : x + δ - (x - δ) = (ε : ℝ) := by dsimp only [δ]; ring
    rw [hsub, ENNReal.ofReal_coe_nnreal]
  calc
    realOuterMeasure {x} ≤ ∑' k, intervalLength (I k) :=
      realOuterMeasure_le_tsum_of_open_cover hI hcov
    _ = (ε : ℝ≥0∞) := hsum

/-- **Theorem 3.4(i) (`thm:om-add-remove-pt`)**: Adding a single point does not change outer
measure: `realOuterMeasure (insert x A) = realOuterMeasure A`. -/
@[simp]
theorem realOuterMeasure_insert (x : ℝ) (A : Set ℝ) :
    realOuterMeasure (insert x A) = realOuterMeasure A := by
  refine le_antisymm ?_ (realOuterMeasure_mono (subset_insert x A))
  calc
    realOuterMeasure (insert x A) = realOuterMeasure ({x} ∪ A) := by rw [singleton_union]
    _ ≤ realOuterMeasure {x} + realOuterMeasure A := measure_union_le {x} A
    _ = realOuterMeasure A := by simp

/-- **Theorem 3.4(ii) (`thm:om-add-remove-pt`)**: Removing a single point does not change outer
measure: `realOuterMeasure (A \ {x}) = realOuterMeasure A`. -/
@[simp]
theorem realOuterMeasure_diff_singleton (A : Set ℝ) (x : ℝ) :
    realOuterMeasure (A \ {x}) = realOuterMeasure A := by
  calc
    realOuterMeasure (A \ {x}) = realOuterMeasure (insert x (A \ {x})) :=
      (realOuterMeasure_insert x (A \ {x})).symm
    _ = realOuterMeasure (insert x A) := by rw [insert_sdiff_singleton]
    _ = realOuterMeasure A := realOuterMeasure_insert x A

/-! ### Outer Measure of Bounded Intervals (Theorem 3.5) -/

/-- Closed bounded intervals have outer measure equal to their length `ENNReal.ofReal (b - a)`. -/
@[simp]
theorem realOuterMeasure_Icc (a b : ℝ) :
    realOuterMeasure (Icc a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a ≤ b
  · refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let δ : ℝ := (ε : ℝ) / 2
      have hδ : 0 < δ := half_pos (NNReal.coe_pos.mpr hε)
      let I : ℕ → Set ℝ := fun k ↦ if k = 0 then Ioo (a - δ) (b + δ) else ∅
      have hI : ∀ k, IsOpen (I k) ∧ (I k).OrdConnected := fun k ↦ by
        dsimp only [I]; split_ifs
        · exact ⟨isOpen_Ioo, ordConnected_Ioo⟩
        · exact ⟨isOpen_empty, ordConnected_empty⟩
      have hcov : Icc a b ⊆ ⋃ k, I k := fun x hx ↦
        mem_iUnion.mpr ⟨0, by simp [I]; constructor <;> linarith [hx.1, hx.2]⟩
      have hsum : ∑' k, intervalLength (I k) = ENNReal.ofReal (b - a) + (ε : ℝ≥0∞) := by
        rw [tsum_eq_single 0 (fun k hk ↦ by simp [I, hk])]
        simp only [I, ↓reduceIte, intervalLength_Ioo]
        have hsub : b + δ - (a - δ) = (b - a) + (ε : ℝ) := by dsimp only [δ]; ring
        rw [hsub, ENNReal.ofReal_add (sub_nonneg.mpr hab) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact (realOuterMeasure_le_tsum_of_open_cover hI hcov).trans hsum.le
    · rw [realOuterMeasure_apply]
      refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
      obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover I (fun k ↦ (hI k).1) hcov
      let N : ℕ := s.sup id + 1
      have hcovN : Icc a b ⊆ ⋃ k : Fin N, I k.1 := by
        intro x hx
        obtain ⟨k, hks, hxk⟩ := mem_iUnion₂.mp (hs hx)
        have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hks)
        exact mem_iUnion.mpr ⟨⟨k, hkN⟩, hxk⟩
      calc
        ENNReal.ofReal (b - a) = intervalLength (Icc a b) := (intervalLength_Icc a b).symm
        _ ≤ ∑ k : Fin N, intervalLength (I k.1) :=
          intervalLength_le_sum_of_subset_iUnion ordConnected_Icc (fun k ↦ (hI k.1).2) hcovN
        _ = ∑ k ∈ Finset.range N, intervalLength (I k) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ intervalLength (I k)) N
        _ ≤ ∑' k, intervalLength (I k) := sum_le_tsum (Finset.range N)
  · have hlt : b < a := lt_of_not_ge hab
    rw [Icc_eq_empty_of_lt hlt, measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hlt.le)]

@[simp]
theorem realOuterMeasure_Ico (a b : ℝ) :
    realOuterMeasure (Ico a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a ≤ b
  · have hIco : insert b (Ico a b) = Icc a b := by
      ext x; simp only [mem_insert_iff, mem_Ico, mem_Icc]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim Or.inl (fun h ↦ Or.inr ⟨h1, h⟩)⟩
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hab, le_rfl⟩
      · exact ⟨h1, h2.le⟩
    rw [← realOuterMeasure_insert b (Ico a b), hIco, realOuterMeasure_Icc]
  · rw [Ico_eq_empty (not_lt_of_ge (le_of_not_ge hab)), measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))]

@[simp]
theorem realOuterMeasure_Ioc (a b : ℝ) :
    realOuterMeasure (Ioc a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a ≤ b
  · have hIoc : insert a (Ioc a b) = Icc a b := by
      ext x; simp only [mem_insert_iff, mem_Ioc, mem_Icc]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr ⟨h, h2⟩)⟩
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
    rw [← realOuterMeasure_insert a (Ioc a b), hIoc, realOuterMeasure_Icc]
  · rw [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hab)), measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))]

@[simp]
theorem realOuterMeasure_Ioo (a b : ℝ) :
    realOuterMeasure (Ioo a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a < b
  · have hIoo : insert a (Ioo a b) = Ico a b := by
      ext x; simp only [mem_insert_iff, mem_Ioo, mem_Ico]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr ⟨h, h2⟩)⟩
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨h1.le, h2⟩
    rw [← realOuterMeasure_insert a (Ioo a b), hIoo, realOuterMeasure_Ico]
  · rw [Ioo_eq_empty hab, measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt hab))]

/-- **Theorem 3.5 (`thm:om-len-bnd-interval`)**: For every bounded interval `I ⊆ ℝ`,
`realOuterMeasure I = intervalLength I`. -/
theorem realOuterMeasure_eq_intervalLength_of_bdd {I : Set ℝ} (hI : I.OrdConnected)
    (hlow : BddBelow I) (hhigh : BddAbove I) :
    realOuterMeasure I = intervalLength I := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · simp
  · exact absurd hlow not_bddBelow_univ
  · exact absurd hlow (not_bddBelow_Iic b)
  · exact absurd hlow (not_bddBelow_Iio b)
  · exact absurd hhigh (not_bddAbove_Ici a)
  · exact absurd hhigh (not_bddAbove_Ioi a)
  · simp
  · simp
  · simp
  · simp

/-! ### Additivity on Separated Sets (Theorem 3.6) -/

private lemma open_ordConnected_cases {J : Set ℝ} (hJopen : IsOpen J) (hJord : J.OrdConnected) :
    J = ∅ ∨ J = univ ∨ (∃ b : ℝ, J = Iio b) ∨ (∃ a : ℝ, J = Ioi a) ∨
      (∃ a b : ℝ, J = Ioo a b) := by
  rw [← hJopen.interior_eq]
  rcases ordConnected_eq_interval_cases hJord with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · exact Or.inl interior_empty
  · exact Or.inr (Or.inl interior_univ)
  · exact Or.inr (Or.inr (Or.inl ⟨b, interior_Iic⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b, interior_Iio⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, interior_Ici⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, interior_Ioi⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, interior_Icc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, interior_Ico⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, interior_Ioc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, interior_Ioo⟩)))

private lemma open_ordConnected_inter_Iio_length_add_Ioi {J : Set ℝ}
    (hJopen : IsOpen J) (hJord : J.OrdConnected) (a : ℝ) :
    intervalLength (J ∩ Iio a) + intervalLength (J ∩ Ioi a) = intervalLength J := by
  rcases open_ordConnected_cases hJopen hJord with
    rfl | rfl | ⟨b, rfl⟩ | ⟨c, rfl⟩ | ⟨c, b, rfl⟩
  · simp
  · rw [univ_inter, univ_inter, intervalLength_Iio, intervalLength_Ioi, intervalLength_univ]
    simp
  · by_cases hab : a ≤ b
    · rw [inter_eq_right.mpr (Iio_subset_Iio hab), intervalLength_Iio]
      simp
    · push Not at hab
      have hR : Iio b ∩ Ioi a = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [inter_eq_left.mpr (Iio_subset_Iio hab.le), hR, intervalLength_empty, add_zero]
  · by_cases hca : c ≤ a
    · rw [inter_eq_right.mpr (Ioi_subset_Ioi hca), intervalLength_Ioi]
      simp
    · push Not at hca
      have hL : Ioi c ∩ Iio a = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [hL, inter_eq_left.mpr (Ioi_subset_Ioi hca.le), intervalLength_empty, zero_add]
  · by_cases ha1 : a ≤ c
    · have hL : Ioo c b ∩ Iio a = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        intro hx hxa; linarith [hx.1]
      have hR : Ioo c b ∩ Ioi a = Ioo c b :=
        inter_eq_left.mpr fun x hx ↦ lt_of_le_of_lt ha1 hx.1
      rw [hL, hR, intervalLength_empty, zero_add]
    · push Not at ha1
      by_cases ha2 : b ≤ a
      · have hL : Ioo c b ∩ Iio a = Ioo c b :=
          inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le hx.2 ha2
        have hR : Ioo c b ∩ Ioi a = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
          intro hx hax; linarith [hx.2]
        rw [hL, hR, intervalLength_empty, add_zero]
      · push Not at ha2
        have hL : Ioo c b ∩ Iio a = Ioo c a := by
          ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, lt_trans h3 ha2⟩, h3⟩⟩
        have hR : Ioo c b ∩ Ioi a = Ioo a b := by
          ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h3, h2⟩ ↦ ⟨⟨lt_trans ha1 h3, h2⟩, h3⟩⟩
        rw [hL, hR, intervalLength_Ioo, intervalLength_Ioo, intervalLength_Ioo,
          ← ENNReal.ofReal_add (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr ha2.le)]
        ring_nf

/-- **Theorem 3.6 (`thm:om-separated-sets`, Additivity for 'Separated' Sets)**: If `A, B ⊆ ℝ`
are separated by a gap (`sSup A < sInf B` with `A` bounded above and `B` bounded below), then
`realOuterMeasure (A ∪ B) = realOuterMeasure A + realOuterMeasure B`. -/
theorem realOuterMeasure_union_of_sSup_lt_sInf {A B : Set ℝ}
    (hAbdd : BddAbove A) (hBbdd : BddBelow B) (hgap : sSup A < sInf B) :
    realOuterMeasure (A ∪ B) = realOuterMeasure A + realOuterMeasure B := by
  refine le_antisymm (measure_union_le A B) ?_
  rw [realOuterMeasure_apply (A ∪ B)]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
  let a : ℝ := (sSup A + sInf B) / 2
  have haA : sSup A < a := by dsimp only [a]; linarith
  have haB : a < sInf B := by dsimp only [a]; linarith
  let L : ℕ → Set ℝ := fun k ↦ I k ∩ Iio a
  let R : ℕ → Set ℝ := fun k ↦ I k ∩ Ioi a
  have hLopen : ∀ k, IsOpen (L k) ∧ (L k).OrdConnected := fun k ↦
    ⟨(hI k).1.inter isOpen_Iio, (hI k).2.inter ordConnected_Iio⟩
  have hRopen : ∀ k, IsOpen (R k) ∧ (R k).OrdConnected := fun k ↦
    ⟨(hI k).1.inter isOpen_Ioi, (hI k).2.inter ordConnected_Ioi⟩
  have hAcov : A ⊆ ⋃ k, L k := by
    intro x hxA
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov (Or.inl hxA))
    exact mem_iUnion.mpr ⟨k, hxk, lt_of_le_of_lt (le_csSup hAbdd hxA) haA⟩
  have hBcov : B ⊆ ⋃ k, R k := by
    intro x hxB
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov (Or.inr hxB))
    exact mem_iUnion.mpr ⟨k, hxk, lt_of_lt_of_le haB (csInf_le hBbdd hxB)⟩
  calc
    realOuterMeasure A + realOuterMeasure B
        ≤ ∑' k, intervalLength (L k) + ∑' k, intervalLength (R k) :=
          add_le_add (realOuterMeasure_le_tsum_of_open_cover hLopen hAcov)
            (realOuterMeasure_le_tsum_of_open_cover hRopen hBcov)
    _ = ∑' k, (intervalLength (L k) + intervalLength (R k)) := tsum_add.symm
    _ = ∑' k, intervalLength (I k) :=
          tsum_congr fun k ↦ open_ordConnected_inter_Iio_length_add_Ioi (hI k).1 (hI k).2 a

end Papers.arxiv_2312_12440
